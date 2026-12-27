import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1
import Mathlib
namespace Q7.Orbit012347
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem balance (w : List Nat) (bounds : ∀ x ∈ w, x < 64)
    (pairs : paired w) : 2 * w.countP odd6 = w.length := by
  match w with
  | [] => simp
  | [_] => exact False.elim pairs
  | x :: y :: xs =>
    have ih := balance xs (fun z hz => bounds z (by simp [hz])) pairs.2
    have f := flip x y (bounds x (by simp)) pairs.1
    cases ex : odd6 x <;> cases ey : odd6 y <;>
      simp [ex,ey] at f ⊢ <;> omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
-- true indexes odd holes (the two even ports).
def fstPort (b : Bool) : Nat := if b then 0 else 42
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [40,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [10,34,43,58]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [12,36,45,60]
def region (b : Bool) := common b ++ exclL b ++ exclR b
def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def outside (b : Bool) := (columns b).filter (fun x => !(region b).contains x)
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem balanceBoth (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w) (b : Bool) : missing w (columns b) = 8 := by
  have no : (columns b).Nodup := List.nodup_range.sublist List.filter_sublist
  have bal := balance w bounds pairs
  have cnt : w.countP (fun x => odd6 x == b) = 24 := by
    have splitCount (l : List Nat) :
        l.countP odd6 + l.countP (fun x => !odd6 x) = l.length := by
      induction l with
      | nil => simp
      | cons x xs ih => cases e : odd6 x <;> simp [e] <;> omega
    have := splitCount w
    cases b
    · simp; change w.countP (fun x => !odd6 x) = 24; omega
    · simp; change w.countP odd6 = 24; omega
  have eq : ((columns b).filter w.contains).length = w.countP (fun x => odd6 x == b) := by
    rw [List.countP_eq_length_filter]
    apply Nat.le_antisymm
    · apply List.Nodup.length_le_of_subset (no.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem] at hx ⊢
      exact ⟨hx.2,hx.1.2⟩
    · apply List.Nodup.length_le_of_subset (nd.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem,List.mem_range] at hx ⊢
      exact ⟨⟨bounds x hx.1,hx.2⟩,hx.1⟩
  have part := partition (columns b) w (fun _ => true)
  have trivialFilter (l : List Nat) : l.filter (fun _ => true) = l := by
    induction l with
    | nil => rfl
    | cons x xs ih => simp [ih]
  simp only [List.countP_eq_length_filter, trivialFilter] at part
  have total : (columns b).length = 32 := by cases b <;> decide
  unfold missing
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem missing_append (w a b : List Nat) :
    missing w (a++b) = missing w a + missing w b := by simp [missing,List.filter_append]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem demand (w ns : List Nat) (x : Nat) (nsOk : ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y)
    (degree : w.countP (adjacent x) ≤ 2) : 4 ≤ missing w ns := by
  have part := partition ns w (adjacent x)
  have all (l : List Nat) (h : ∀ y ∈ l, adjacent x y) : l.countP (adjacent x) = l.length := by
    induction l with
    | nil => rfl
    | cons y ys ih =>
      simp [h y (by simp),ih (fun z hz => h z (by simp [hz]))]
  have sub := subsetCount ns w (adjacent x) nsOk.1
  rw [all ns nsOk.2.2,all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1),
    all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at part
  rw [all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at sub
  unfold missing; omega

-- A reusable local statement. The two lists of six distinct neighbors
-- certify the decomposition directly, without choosing a cube isometry.
def neighborhood (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y
instance (x ns) : Decidable (neighborhood x ns) := by unfold neighborhood; infer_instance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem exclusive_demand (w : List Nat) (x y : Nat) (shared left right : List Nat)
    (nx : neighborhood x (shared ++ left)) (ny : neighborhood y (shared ++ right))
    (dx : w.countP (adjacent x) ≤ 2) (dy : w.countP (adjacent y) ≤ 2) :
    4 - missing w shared ≤ missing w left ∧
    4 - missing w shared ≤ missing w right := by
  have a := demand w _ x nx dx
  have c := demand w _ y ny dy
  rw [missing_append] at a c
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pair_geometry (b : Bool) :
    odd6 (fstPort b) = odd6 (sndPort b) ∧
    (List.range 6).countP (fstPort b ^^^ sndPort b).testBit = 2 ∧
    (common b).length = 2 ∧ (exclL b).length = 4 ∧ (exclR b).length = 4 ∧
    (region b).Nodup ∧
    neighborhood (fstPort b) (common b ++ exclL b) ∧
    neighborhood (sndPort b) (common b ++ exclR b) := by
  cases b <;> decide

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,42,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  obtain ⟨_,_,_,_,_,_,nx,ny⟩ := pair_geometry b
  obtain ⟨dl,dr⟩ := exclusive_demand w _ _ _ _ _ nx ny
    (degree _ (by cases b <;> decide)) (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at bound
  exact ⟨eight,dl,dr,by omega⟩
end Q7.Orbit012347
namespace Q7.Orbit012347
abbrev Path := Fin 52 → Bool × Fin 64
abbrev pack (x : Fin 64) := x.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_lt (x : Fin 64) : pack x < 64 := x.isLt
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_injective : Function.Injective pack := fun _ _ e => Fin.ext e
abbrev col (p : Path) (i : Fin 52) := pack (p i).2
abbrev Good (p : Path) := Function.Injective p ∧ ∀ i j,
  ((p i).1=(p j).1 ∧ adjacent (col p i) (col p j)) ∨ ((p i).1≠(p j).1 ∧ (p i).2=(p j).2) ↔
  i.val+1=j.val ∨ j.val+1=i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adj_pack (x y : Fin 64) : adjacent (pack x) (pack y) ↔ adjacent (pack x) (pack y) := Iff.rfl
def Ports (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47) :=
  [col p ⟨a,by omega⟩,col p ⟨a+1+b+1,by omega⟩,
   col p ⟨a+1+b+1+c,by omega⟩,col p ⟨a+1+b+1+c+1+d+1,by omega⟩]

def side (p : Path) (k l m n : Nat) (i : Nat) :=
  if i ≤ k ∨ (l < i ∧ i ≤ m) ∨ n < i then (p 0).1 else !(p 0).1


def Shape (p : Path) (a b c d e : Nat) :=
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sides (p : Path) (a b c d e : Nat) (_ : a+b+c+d+e=47) (sh : Shape p a b c d e) :
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val := sh
structure Cuts where
  k : Nat
  l : Nat
  m : Nat
  n : Nat
  kl : k+1 < l
  lm : l+1 < m
  mn : m+1 < n
  hi : n < 51

def Cuts.cross (t : Cuts) (i : Nat) := i=t.k ∨ i=t.l ∨ i=t.m ∨ i=t.n
def Cuts.rank (t : Cuts) (i : Nat) :=
  if i ≤ t.k then i else if i ≤ t.l then i-1 else if i ≤ t.m then i-2 else if i ≤ t.n then i-3 else i-4

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem step (t : Cuts) (p : Path) (ord : Good p)
    (sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val)
    (i j : Fin 52) (ij : i.val+1=j.val) :
    (t.cross i.val ∧ t.rank i.val = t.rank j.val ∧ col p i = col p j ∧ (p i).1 ≠ (p j).1) ∨
    (¬t.cross i.val ∧ t.rank i.val + 1 = t.rank j.val ∧ adjacent (col p i) (col p j)) := by
  have a := t.kl
  have b := t.lm
  have c := t.mn
  have dh : (p i).1 ≠ (p j).1 ↔ t.cross i.val := by
    rw [sh,sh]
    unfold side Cuts.cross
    split <;> split <;> simp <;> omega
  rcases (ord.2 i j).mpr (Or.inl ij) with h | h
  · have nc := mt dh.mpr (fun z => z h.1)
    refine Or.inr ⟨nc,?_,(adj_pack _ _).mpr h.2⟩
    unfold Cuts.cross at nc
    unfold Cuts.rank
    repeat' first | omega | split
  · have cr := dh.mp h.1
    refine Or.inl ⟨cr,?_,congrArg pack h.2,h.1⟩
    unfold Cuts.cross at cr
    unfold Cuts.rank
    repeat' first | omega | split

def Cuts.pick (t : Cuts) (i : Fin 48) : Fin 52 :=
  ⟨if i.val ≤ t.k then i.val else if i.val+1 ≤ t.l then i.val+1 else
    if i.val+2 ≤ t.m then i.val+2 else if i.val+3 ≤ t.n then i.val+3 else i.val+4,
    by repeat' first | omega | split⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.right (t : Cuts) (i : Fin 48) : t.rank (t.pick i) = i.val := by
  unfold pick rank
  simp only
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.bound (t : Cuts) (i : Fin 52) : t.rank i.val < 48 := by
  have := t.kl; have := t.lm; have := t.mn; have := t.hi
  unfold rank
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.fiber (t : Cuts) (i j : Fin 52) (le : i.val < j.val) :
    t.rank i.val = t.rank j.val → i.val+1=j.val := by
  have := t.kl; have := t.lm; have := t.mn
  unfold rank
  repeat' first | omega | split | intro

structure Trace (t : Cuts) (p : Path) : Prop where
  ord : Good p
  sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val

variable {t : Cuts} {p : Path}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.same (h : Trace t p) (i j : Fin 52) :
    col p i = col p j ↔ t.rank i.val = t.rank j.val := by
  have f : ∀ u v : Fin 52, u.val + 1 = v.val →
      (col p u = col p v ↔ t.rank u.val = t.rank v.val) := by
    intro u v uv
    rcases step t p h.ord h.sh u v uv with a|a
    · exact iff_of_true a.2.2.1 a.2.1
    · have ne : col p u ≠ col p v := by
        intro eq
        have ad := a.2.2
        rw [eq, adjacent,Nat.xor_self] at ad
        contradiction
      exact iff_of_false ne (by have := a.2.1; omega)
  constructor
  · intro eq
    by_cases s : (p i).1 = (p j).1
    · rw [h.ord.1 (Prod.ext s (pack_injective eq))]
    rcases (h.ord.2 i j).mp (Or.inr ⟨s,pack_injective eq⟩) with a|a
    · exact (f i j a).mp eq
    · exact ((f j i a).mp eq.symm).symm
  · intro e
    by_cases l : i.val < j.val
    · exact (f i j (t.fiber i j l e)).mpr e
    by_cases g : j.val < i.val
    · exact ((f j i (t.fiber j i g e.symm)).mpr e.symm).symm
    rw [show i=j from Fin.ext (by omega)]

def walk (t : Cuts) (p : Path) := List.ofFn fun i : Fin 48 => col p (t.pick i)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.mem (h : Trace t p) (x : Nat) : x ∈ walk t p ↔ ∃ i, col p i = x := by
  rw [walk,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩; exact ⟨_,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨⟨_,t.bound i⟩,(h.same _ _).mpr (t.right _)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.nd (h : Trace t p) : (walk t p).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt eq
  simp only [walk,List.getElem_ofFn] at eq
  have e := (h.same _ _).mp eq
  rw [t.right,t.right] at e
  exact Nat.ne_of_lt lt e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem paired_fn {n : Nat} (f : Fin n → Nat) (even : n%2 = 0)
    (adj : ∀ i j, i.val+1=j.val → adjacent (f i) (f j)) : paired (List.ofFn f) := by
  match n with
  | 0 => simp [paired]
  | 1 => omega
  | n+2 =>
    rw [List.ofFn_succ,List.ofFn_succ,paired]
    exact ⟨adj 0 (Fin.succ 0) rfl,paired_fn _ (by omega) (fun i j e =>
      adj i.succ.succ j.succ.succ (by simp; omega))⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.pairs (h : Trace t p) : paired (walk t p) := by
  apply paired_fn _ (by decide)
  intro i j ij
  have r := t.right j
  have pos : 0 < (t.pick j).val := by
    apply Classical.byContradiction; intro e
    rw [show (t.pick j).val=0 by omega] at r
    simp [Cuts.rank] at r
    omega
  let v : Fin 52 := ⟨(t.pick j).val - 1,by omega⟩
  have ev : v.val+1=(t.pick j).val := by simp [v]; omega
  rcases step t p h.ord h.sh v (t.pick j) ev with a|a
  · have ne : (t.pick j).val ≠ 0 := by omega
    have pick_first : ∀ u : Fin 52, t.rank u.val = j.val → (t.pick j).val ≤ u.val := by
      intro u
      unfold Cuts.rank Cuts.pick
      simp only
      repeat' first | omega | split | intro
    have := pick_first v (a.2.1.trans r)
    omega
  · have eq := (h.same v (t.pick i)).mpr (by rw [t.right]; have := a.2.1; omega)
    rw [← eq]
    exact a.2.2

def Double (p : Path) (x : Nat) := ∃ i j : Fin 52, i.val+1=j.val ∧
  col p i = x ∧ col p j = x ∧ (p i).1 ≠ (p j).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.doubled (h : Trace t p) (i : Fin 52) (cr : t.cross i.val) : Double p (col p i) := by
  have b : i.val < 51 := by
    have := t.kl; have := t.lm; have := t.mn; have := t.hi
    unfold Cuts.cross at cr
    omega
  let j : Fin 52 := ⟨i.val+1,by omega⟩
  rcases step t p h.ord h.sh i j rfl with a|a
  · exact ⟨i,j,rfl,rfl,a.2.2.1.symm,a.2.2.2⟩
  · exact (a.1 cr).elim

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.degree (h : Trace t p) (x : Nat) (dbl : Double p x) :
    (walk t p).countP (adjacent x) ≤ 2 := by
  obtain ⟨i,j,ij,ci,cj,ne⟩ := dbl
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(j.val+1)%52,by omega⟩
  rw [List.countP_eq_length_filter]
  suffices sub : (walk t p).filter (adjacent x) ⊆ [col p l,col p r] from
    (h.nd.sublist List.filter_sublist).length_le_of_subset sub
  intro y mem
  obtain ⟨m,a⟩ := List.mem_filter.mp mem
  obtain ⟨v,rfl⟩ := (h.mem y).mp m
  have sep : col p v ≠ x := by
    intro eq
    rw [eq,adjacent,Nat.xor_self] at a
    contradiction
  have vi : v ≠ i := fun e => sep (e ▸ ci)
  have vj : v ≠ j := fun e => sep (e ▸ cj)
  have close : ∀ u, col p u = x → (p u).1 = (p v).1 →
      u.val+1=v.val ∨ v.val+1=u.val := by
    intro u c s
    rw [← c] at a
    exact (h.ord.2 u v).mp (Or.inl ⟨s,(adj_pack _ _).mp a⟩)
  by_cases si : (p i).1 = (p v).1
  · have := close i ci si
    have eq : v = l := Fin.ext (by simp [l]; omega)
    exact List.mem_cons.mpr (Or.inl (congrArg (col p) eq))
  · have sj : (p j).1 = (p v).1 := by
      cases e : (p i).1 <;> cases f : (p j).1 <;> cases g : (p v).1 <;> simp_all
    have := close j cj sj
    have eq : v = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show j.val+1<52 by omega)]; omega)
    simp [eq]

def cutsOf (a b c d e : Nat) (len : a+b+c+d+e=47) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) :
    Cuts := ⟨a,a+b+1,a+b+c+2,a+b+c+d+3,by omega,by omega,by omega,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem port_double {a b c d e : Nat} {len : a+b+c+d+e=47} {hb : 2≤b} {hc : 2≤c} {hd : 2≤d}
    (h : Trace (cutsOf a b c d e len hb hc hd) p) (x : Nat)
    (hx : x ∈ Ports p a b c d e len) : Double p x := by
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false] at hx
  have after : ∀ i : Fin 52, i.val = a+1+b+1 ∨ i.val = a+1+b+1+c+1+d+1 → Double p (col p i) := by
    intro i e1
    let j : Fin 52 := ⟨i.val-1,by omega⟩
    have cr : (cutsOf a b c d e len hb hc hd).cross j.val := by
      simp only [Cuts.cross,cutsOf,j]
      rcases e1 with e1|e1
      · right; left; omega
      · right; right; right; omega
    rcases step _ _ h.ord h.sh j i (by simp [j]; omega) with g|g
    · rw [← g.2.2.1]; exact h.doubled j cr
    · exact (g.1 cr).elim
  rcases hx with rfl|rfl|rfl|rfl
  · exact h.doubled _ (Or.inl rfl)
  · exact after _ (Or.inl rfl)
  · apply h.doubled; right; right; left; simp [cutsOf]; omega
  · exact after _ (Or.inr rfl)

end Q7.Orbit012347
namespace Cert012347
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

def pos (i : Nat) := 2^(2*i)
def neg (i : Nat) := 2^(2*i+1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem resolve (f : Nat → Bool) (a b i : Nat) (u : Valid f a) (v : Valid f b) :
    Valid f ((a ^^^ pos i) ||| (b ^^^ neg i)) := by
  obtain ⟨x,hx,ex⟩ := u
  obtain ⟨y,hy,ey⟩ := v
  by_cases h : 2*i=x
  · by_cases g : 2*i+1=y
    · subst x y
      rw [show 2*i/2=i by omega,show 2*i%2=0 by omega] at ex
      rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega] at ey
      simp_all
    · exact ⟨y,by simp [Nat.testBit_or,Nat.testBit_xor,neg,g,hy],ey⟩
  · exact ⟨x,by simp [Nat.testBit_or,Nat.testBit_xor,pos,h,hx],ex⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem empty (f : Nat → Bool) (h : Valid f 0) : False := by
  obtain ⟨k,hk,_⟩ := h
  simp at hk
end Cert012347
namespace Cert012347
open Q7.Orbit012347
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,42,44,48]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

structure Model (f : Assignment) : Prop where
  port : ∀ x s, x ∈ ports → s < 2 → f (slot x s) = true
  sep : ∀ x, x < 64 → x ∉ ports → f (slot x 0) = true → f (slot x 1) = true → False
  upper : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 2 else 3) → f (slot x s) = true →
    (∀ y ∈ ns, f (slot y s) = true) → False
  lower : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 6 else 5) → f (slot x s) = true →
    (s = 0 ∧ f (endpoint x) = true) ∨ ∃ y ∈ ns, f (slot y s) = true
  bit : ∀ x i, x < 64 → i < 6 → f (endpoint x) = true → f (digit x i) = true
  conflict : ∀ k, k < 12 → f (193+2*k) = true → f (194+2*k) = true → False
  limit : ∀ b xs cs, xs.Nodup → cs.Nodup → xs ⊆ outside b → cs ⊆ common b →
    xs.length + cs.length = 3 → (∀ y ∈ cs, present f y) → ∃ x ∈ xs, present f x

def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

namespace Model
variable {f : Assignment} (m : Model f)
include m
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pinC (x s : Nat) (h : x ∈ ports ∧ s < 2) : Valid f (pos (slot x s)) :=
  posOk (m.port x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sepC (x : Nat) (h : x < 64 ∧ x ∉ ports) : Valid f (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : f (slot x 0)
  · exact right (negOk (m.sep x h.1 h.2 a))
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem upC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 2 else 3)) :
    Valid f (neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · apply right
    apply Classical.byContradiction
    intro no
    apply m.upper x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a
    intro y hy
    exact Classical.byContradiction (fun ne => no (anyOk (g:=fun z => neg (slot z s)) hy (negOk ne)))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem lowC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 6 else 5)) :
    Valid f (neg (slot x s) ||| (if s = 0 then pos (endpoint x) else 0) |||
      lits (fun y => pos (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · rcases m.lower x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a with ⟨rfl,b⟩|⟨y,hy,b⟩
    · exact left (right (posOk b))
    · exact right (anyOk (g:=fun z => pos (slot z s)) hy (posOk b))
  exact left (left (negOk a))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bitC (x i : Nat) (h : x < 64 ∧ i < 6) : Valid f (neg (endpoint x) ||| pos (digit x i)) := by
  by_cases a : f (endpoint x)
  · exact right (posOk (m.bit x i h.1 h.2 a))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem conC (k : Nat) (h : k < 12) : Valid f (neg (193+2*k) ||| neg (194+2*k)) := by
  by_cases a : f (193+2*k)
  · exact right (negOk (m.conflict k h a))
  exact left (negOk a)
def both (x : Nat) := pos (slot x 0) ||| pos (slot x 1)
def regionList (b : Bool) : List Nat :=
  if b then [7,11,13,14,19,21,22,25,26,28,31,35,37,38,41,47,55,59,61,62]
  else [3,5,6,9,15,17,18,20,23,24,27,29,30,33,39,51,53,54,57,63]
def which (s t x : Nat) := if x = 16 ∨ x = 40 then s else t
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem poolC (b : Bool) (xs cs : List Nat) (s t : Nat)
    (h : xs.Nodup ∧ cs.Nodup ∧ xs ⊆ regionList b ∧ cs ⊆ common b ∧
      xs.length + cs.length = 3 ∧ s<2 ∧ t<2) :
    Valid f (lits both xs ||| lits (fun y => neg (slot y (which s t y))) cs) := by
  obtain ⟨nx,nc,xo,cc,len,hs,ht⟩ := h
  have sub : regionList b ⊆ outside b := by cases b <;> decide
  by_cases a : ∀ y ∈ cs, f (slot y (which s t y)) = true
  · have pc : ∀ y ∈ cs, present f y := by
      intro y hy
      have e := a y hy
      have dy : which s t y < 2 := by unfold which; split <;> assumption
      rcases (show which s t y = 0 ∨ which s t y = 1 by omega) with g|g
      · rw [g] at e; exact Or.inl e
      · rw [g] at e; exact Or.inr e
    obtain ⟨x,hx,p⟩ := m.limit b xs cs nx nc (fun _ h => sub (xo h)) cc len pc
    apply left
    apply anyOk hx
    exact p.elim (fun u => left (posOk u)) (fun u => right (posOk u))
  · apply right
    apply Classical.byContradiction
    intro no
    apply a
    intro y hy
    exact Classical.byContradiction (fun ne =>
      no (anyOk (g:=fun z => neg (slot z (which s t z))) hy (negOk ne)))
end Model
end Cert012347
namespace Q7.Orbit012347
open Cert012347
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

structure Physical (t : Cuts) (p : Path) : Prop extends Trace t p where
  dbl : ∀ x ∈ ports, Double p x
  only : ∀ i : Fin 52, t.cross i.val → col p i ∈ ports

variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physical {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : Ports p a b c d e len = ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x (portsEq.symm ▸ hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  rw [←portsEq]
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.endLayer (h : Physical t p) : layer p 51 = 0 := by
  have e := h.sh 51
  rw [side,if_pos (by right; right; exact t.hi)] at e
  exact if_pos e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.both (h : Physical t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
    Seen p x s := by
  obtain ⟨i,j,_,a,b,c⟩ := h.dbl x hx
  have ne := mt (layer_eq p i j).mp c
  have := layer_lt p i
  have := layer_lt p j
  by_cases g : layer p i = s
  · exact ⟨i,a,g⟩
  exact ⟨j,b,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.sameCol (h : Physical t p) (i j : Fin 52) (eq : col p i = col p j) (ne : i ≠ j) :
    col p i ∈ ports := by
  have dif : (p i).1 ≠ (p j).1 := fun e => ne (h.ord.1 (Prod.ext e (pack_injective eq)))
  have cross : ∀ u v : Fin 52, u.val+1=v.val → col p u = col p v → col p u ∈ ports := by
    intro u v uv e
    rcases step _ _ h.ord h.sh u v uv with g|g
    · exact h.only u g.1
    · have := (h.toTrace.same u v).mp e
      have := g.2.1
      omega
  rcases (h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective eq⟩) with a|a
  · exact cross i j a eq
  · rw [eq]; exact cross j i a eq.symm

def color (p : Path) (i : Fin 52) : Bool := odd6 (col p i) != (p i).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flipSix (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.opp (h : Physical t p) : odd6 (col p 0) ≠ odd6 (col p 51) := by
  have flip : ∀ i j : Fin 52, i.val+1=j.val → color p j = !(color p i) := by
    intro i j ij
    unfold color
    rcases (h.ord.2 i j).mpr (Or.inl ij) with ⟨s,a⟩|⟨s,a⟩
    · have e := flipSix _ _ (col_lt p i) ((adj_pack _ _).mpr a)
      rw [s]
      revert e
      change (odd6 (col p i) != odd6 (col p j)) = true → _
      cases odd6 (col p i) <;> cases odd6 (col p j) <;> cases (p j).1 <;> decide
    · rw [show col p i = col p j from congrArg pack a,Bool.eq_not_of_ne s]
      cases odd6 (col p j) <;> cases (p j).1 <;> decide
  have parity : ∀ n (hn : n < 52), color p ⟨n,hn⟩ =
      if n%2=0 then color p 0 else !(color p 0) := by
    intro n
    induction n with
    | zero => intro; rfl
    | succ n ih =>
      intro hn
      rw [flip ⟨n,by omega⟩ ⟨n+1,hn⟩ rfl,ih]
      split <;> split <;> first | omega | simp
  have e : color p 51 = !(color p 0) := parity 51 (by decide)
  have s : (p 51).1 = (p 0).1 := (layer_eq p 51 0).mp (by rw [h.endLayer];simp [layer])
  intro eq
  unfold color at e
  rw [eq,s] at e
  exact (Bool.not_eq_self _).mp e.symm

open scoped Classical
noncomputable def assign (p : Path) (n : Nat) : Bool := by
  classical
  exact decide (if n ≤ 128 then Seen p ((n-1)%64) ((n-1)/64)
                else if n ≤ 192 then EndAt p (n-129)
                else ∃ x i, EndAt p x ∧ i < 6 ∧ digit x i = n)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,if_pos (by omega),show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem atEnd {x : Nat} (hx : x < 64) : assign p (endpoint x) = true ↔ EndAt p x := by
  unfold assign endpoint
  rw [decide_eq_true_eq,if_neg (by omega),if_pos (by omega),show 129+x-129=x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bits {x i : Nat} (hx : x < 64) (hi : i < 6) (a : assign p (endpoint x) = true) :
    assign p (digit x i) = true := by
  have lo : 192 < digit x i := by unfold digit; omega
  unfold assign
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)]
  exact ⟨x,i,(atEnd hx).mp a,hi,rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.conflict (h : Physical t p) (k : Nat) (_ : k < 12)
    (a : assign p (193+2*k) = true) (b : assign p (194+2*k) = true) : False := by
  unfold assign at a b
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)] at a b
  obtain ⟨x,i,ex,hi,dx⟩ := a
  obtain ⟨y,j,ey,hj,dy⟩ := b
  unfold digit at dx dy
  have eq : odd6 x = odd6 y ∧ i = j := by
    cases px : odd6 x <;> cases py : odd6 y <;>
      cases bx : x.testBit i <;> cases byy : y.testBit j <;>
      simp only [px,py,bx,byy,Bool.toNat_false,Bool.toNat_true] at dx dy <;> simp <;> omega
  have xy : x = y := by
    have neq := h.opp
    rcases ex with rfl|rfl <;> rcases ey with rfl|rfl <;> first | rfl | exact (neq eq.1).elim | exact (neq eq.1.symm).elim
  rw [xy,eq.2] at dx
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.present_iff (h : Physical t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ walk t p := by
  rw [present, cell hx (by decide),cell hx (by decide), h.toTrace.mem]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adjBound {x y : Nat} (bx : x < 64) (a : adjacent x y) : y < 64 := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => decide ((i.val ^^^ k) < 64)) = true := by decide
  have g := List.all_eq_true.mp (all ⟨x,bx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp [← Nat.xor_assoc] at g
  exact g

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.upper (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 2 else 3)
    (a : assign p (slot x s)) (all : ∀ y ∈ ns, assign p (slot y s) = true) : False := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have close : ∀ j : Fin 52, (i.val+1=j.val ∨ j.val+1=i.val) →
      col p j ∈ [col p l,col p r] := by
    intro j e
    rcases e with e|e
    · have g : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)]; omega)
      simp [g]
    · have g : j=l := Fin.ext (by simp [l]; omega)
      simp [g]
  have sub : ns ⊆ [col p l,col p r] := by
    intro y hy
    have adj := n.2 y hy
    obtain ⟨j,cj,lj⟩ := (cell (adjBound bx adj) bs).mp (all y hy)
    rw [← ci,← cj] at adj
    rw [← cj]
    exact close j ((h.ord.2 i j).mp (Or.inl ⟨(layer_eq p i j).mp (li.trans lj.symm),
      (adj_pack _ _).mp adj⟩))
  split at sz
  · rename_i hit
    have hp : x ∈ ports := List.contains_iff_mem.mp hit
    have xx : x ∉ ns := by
      intro hx
      have ad := n.2 x hx
      rw [adjacent,Nat.xor_self] at ad; contradiction
    have ox : x ∈ [col p l,col p r] := by
      obtain ⟨j,cj,lj⟩ := h.both x (1-s) hp (by omega)
      have dif : (p i).1 ≠ (p j).1 := by
        intro e
        have := (layer_eq p i j).mpr e
        omega
      rw [← cj]
      exact close j ((h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective (ci.trans cj.symm)⟩))
    have b := (List.nodup_cons.mpr ⟨xx,n.1⟩).length_le_of_subset (List.cons_subset.mpr ⟨ox,sub⟩)
    simp [sz] at b
  · have b := n.1.length_le_of_subset sub
    simp [sz] at b

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.lower (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 6 else 5)
    (a : assign p (slot x s)) :
    (s = 0 ∧ assign p (endpoint x) = true) ∨ ∃ y ∈ ns, assign p (slot y s) = true := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  by_cases lo : i = 0
  · subst i
    exact Or.inl ⟨by simpa [layer] using li.symm,(atEnd bx).mpr (Or.inl ci)⟩
  by_cases hi : i = 51
  · subst i
    exact Or.inl ⟨li.symm.trans h.endLayer,(atEnd bx).mpr (Or.inr ci)⟩
  right
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨i.val+1,by omega⟩
  have le : l.val+1=i.val := by simp [l]; omega
  have re : i.val+1=r.val := rfl
  have lr : col p l ≠ col p r := by
    intro eq
    have := t.fiber l r (by omega) ((h.toTrace.same l r).mp eq)
    omega
  apply Classical.byContradiction
  intro no
  have near : ∀ j : Fin 52, i.val+1=j.val ∨ j.val+1=i.val →
      (col p j = x ∧ x ∈ ports) ∨ (adjacent x (col p j) = true ∧ col p j ∉ ns) := by
    intro j ij
    rcases (h.ord.2 i j).mpr ij with ⟨sl,adj⟩|⟨dif,eq⟩
    · right
      refine ⟨ci ▸ (adj_pack _ _).mpr adj,?_⟩
      intro mem
      exact no ⟨_,mem,(cell (col_lt p j) bs).mpr ⟨j,rfl,((layer_eq p i j).mpr sl).symm.trans li⟩⟩
    · have same : col p i = col p j := congrArg pack eq
      exact Or.inl ⟨same.symm.trans ci,ci ▸ h.sameCol i j same (by omega)⟩
  have six : ∀ y, adjacent x y → y ∉ ns → ns.length ≤ 5 := by
    intro y ad ny
    have b := sixCap (x:=x) (List.nodup_cons.mpr ⟨ny,n.1⟩) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact ad
      exact n.2 _ m)
    simp at b
    omega
  have u := near l (Or.inr le)
  have v := near r (Or.inl re)
  simp only [pin,List.contains_iff_mem] at sz
  rcases u with ⟨u,hp⟩|⟨u,nu⟩ <;> rcases v with ⟨v,hq⟩|⟨v,nv⟩
  · exact lr (u.trans v.symm)
  · rw [if_pos hp] at sz; have := six _ v nv; omega
  · rw [if_pos hq] at sz; have := six _ u nu; omega
  · have nd : (col p l :: col p r :: ns).Nodup :=
      List.nodup_cons.mpr ⟨by simp [lr,nu],List.nodup_cons.mpr ⟨nv,n.1⟩⟩
    have b := sixCap (x:=x) nd (by
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl|rfl|m
      · exact u
      · exact v
      exact n.2 _ m)
    simp at b
    split at sz <;> omega
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 42 44 48 = [0,1,2,3,4,7] := by decide

-- A pair of ports has a two-column intersection. If k of these are occupied,
-- at most 2-k columns can be missing outside the two neighborhoods.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.limit (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b)
    (b : Bool) (xs cs : List Nat) (nx : xs.Nodup) (nc : cs.Nodup)
    (xo : xs ⊆ outside b) (cc : cs ⊆ common b)
    (len : xs.length + cs.length = 3) (pc : ∀ y ∈ cs, present (assign p) y) :
    ∃ x ∈ xs, present (assign p) x := by
  apply Classical.byContradiction
  intro no
  let w := walk t p
  have xm : xs.length ≤ missing w (outside b) := by
    apply nx.length_le_of_subset
    intro x hx
    have o := xo hx
    have bx := List.mem_range.mp (List.mem_filter.mp (List.mem_filter.mp o).1).1
    have nw : x ∉ w := fun yes => no ⟨x,hx,(h.present_iff bx).mpr yes⟩
    exact List.mem_filter.mpr ⟨o,by simp [nw]⟩
  let vacant := (common b).filter (fun x => !w.contains x)
  have nd : (common b).Nodup := by cases b <;> decide
  have both : (cs ++ vacant).Nodup := by
    refine List.nodup_append.mpr ⟨nc,nd.sublist List.filter_sublist,?_⟩
    intro x hx y hy e
    subst y
    have bx : x<64 := List.mem_range.mp ((show common b ⊆ List.range 64 by cases b <;> decide) (cc hx))
    have mem : x ∈ w := (h.present_iff bx).mp (pc x hx)
    have miss := (List.mem_filter.mp hy).2
    simp [mem] at miss
  have sub : cs ++ vacant ⊆ common b := by
    intro x hx
    exact (List.mem_append.mp hx).elim (fun u => cc u) (fun u => (List.mem_filter.mp u).1)
  have sum := both.length_le_of_subset sub
  rw [List.length_append,show (common b).length = 2 by cases b <;> decide] at sum
  change cs.length + missing w (common b) ≤ 2 at sum
  have bound : missing w (outside b) ≤ missing w (common b) := (cut b).outer
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.limit cut⟩
  · intro x s hx hs
    have bx : x<64 := by
      simp [ports] at hx;omega
    exact (cell bx hs).mpr (h.both x s hx hs)
  · intro x bx out a b
    obtain ⟨i,ci,li⟩ := (cell bx (by decide)).mp a
    obtain ⟨j,cj,lj⟩ := (cell bx (by decide)).mp b
    apply out
    rw [← ci]
    exact h.sameCol i j (ci.trans cj.symm) (by intro e; subst j;omega)
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physicalSet {p : Path} {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x ((portsEq x).mpr hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  apply (portsEq _).mp
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridgeSet (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,42,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012347
open Q7.Orbit012347 Cert012347



namespace ReplayFast

def Sat (f : Nat → Bool) (m : Nat) : Prop :=
  ∃ i, m.testBit i = true ∧ f (i / 2) = (i % 2 == 0)

def merge (x y k : Nat) : Nat :=
  (x ^^^ (2 ^ (2 * k))) ||| (y ^^^ (2 ^ (2 * k + 1)))

theorem merge_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) :
    Sat f (merge x y k) := by
  obtain ⟨i, h, e⟩ := a
  obtain ⟨j, g, d⟩ := b
  by_cases u : 2 * k = i
  · by_cases v : 2 * k + 1 = j
    · subst i j
      have e' : f k = true := by simpa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using e
      have d' : f k = false := by
        have h1 : (2 * k + 1) / 2 = k := by omega
        have h2 : (2 * k + 1) % 2 = 1 := by omega
        rw [h1, h2] at d
        exact d
      rw [e'] at d'; cases d'
    · refine ⟨j, ?_, d⟩
      simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, v, g]
  · refine ⟨i, ?_, e⟩
    simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, u, h]

theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) : Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i, a, _⟩ := h
  simp at a

def evenMask (n : Nat) : Nat := (4 ^ n - 1) / 3

theorem evenMask_succ (n : Nat) : evenMask (n + 1) = 1 + 4 * evenMask n := by
  have hdiv : ∀ t, 3 ∣ (4 ^ t - 1) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hgk : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      refine ⟨4 * q + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
  unfold evenMask
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMask n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMask n) / 2 = 2 * evenMask n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMask n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMask n) / 2 / 2 = evenMask n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def res (mask x y : Nat) : Nat :=
  let m := (x &&& (y >>> 1)) &&& mask
  if m != 0 then
    let p := m ^^^ (m &&& (m - 1))
    (x ^^^ p) ||| (y ^^^ (p * 2))
  else
    let m2 := ((x >>> 1) &&& y) &&& mask
    if m2 != 0 then
      let p := m2 ^^^ (m2 &&& (m2 - 1))
      (y ^^^ p) ||| (x ^^^ (p * 2))
    else
      x ||| y

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Sat f x) (b : Sat f y) :
    Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact merge_sound a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact merge_sound b a (j / 2)
    · exact or_sound a

/-- Compact sparse clause decoder: packs 13-bit literal indices (supports up to 4,096 vars). -/
def mkLits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| mkLits n (v >>> 13)

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def lf (v : Nat) : Store4 := .tip (mkLits 64 v)

def get4 : Store4 → Nat → Nat
  | .tip v, _ => v
  | .node a b c d, i =>
    let r := i % 4; let q := i / 4
    if r < 2 then if r == 0 then get4 a q else get4 b q
    else if r == 2 then get4 c q else get4 d q

def put4 : Nat → Store4 → Nat → Nat → Store4
  | 0, _, _, x => .tip x
  | n + 1, .tip v, i, x =>
    let t := Store4.tip v; let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n t q x) t t t else .node t (put4 n t q x) t t
    else
      if r == 2 then .node t t (put4 n t q x) t else .node t t t (put4 n t q x)
  | n + 1, .node a b c d, i, x =>
    let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n a q x) b c d else .node a (put4 n b q x) c d
    else
      if r == 2 then .node a b (put4 n c q x) d else .node a b c (put4 n d q x)

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Sat f x) :
    Good4 f (put4 n s i x) := by
  induction n generalizing s i with
  | zero => intro _; exact hx
  | succ n ih =>
    cases s with
    | tip v =>
      have hv : Good4 f (.tip v) := h
      have t := ih hv (i / 4)
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first | exact t (k / 4) | exact hv 0)
    | node a b c d =>
      have ha : Good4 f a := fun j => by
        have := h (4 * j); simpa [get4, show (4 * j) % 4 = 0 by omega, show (4 * j) / 4 = j by omega] using this
      have hb : Good4 f b := fun j => by
        have := h (4 * j + 1); simpa [get4, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega] using this
      have hc : Good4 f c := fun j => by
        have := h (4 * j + 2); simpa [get4, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega] using this
      have hd : Good4 f d := fun j => by
        have := h (4 * j + 3); simpa [get4, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega] using this
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first
        | exact ih ha (i / 4) (k / 4) | exact ih hb (i / 4) (k / 4)
        | exact ih hc (i / 4) (k / 4) | exact ih hd (i / 4) (k / 4)
        | exact ha (k / 4) | exact hb (k / 4) | exact hc (k / 4) | exact hd (k / 4))

def Claims4 (f : Nat → Bool) : Store4 → Prop
  | .tip m => Sat f m
  | .node a b c d => Claims4 f a ∧ Claims4 f b ∧ Claims4 f c ∧ Claims4 f d

theorem init4 {s : Store4} {f : Nat → Bool} (h : Claims4 f s) : Good4 f s := by
  induction s with
  | tip m => exact fun _ => h
  | node a b c d iha ihb ihc ihd =>
    obtain ⟨ha, hb, hc, hd⟩ := h; intro i; rw [get4]
    split <;> split
    · exact iha ha _
    · exact ihb hb _
    · exact ihc hc _
    · exact ihd hd _

inductive Prog where
  | w4 : Nat → Nat → Nat → Nat → Prog
  | seq : Prog → Prog → Prog

def stepTok (depth : Nat) (mask : Nat) (st : Store4 × Nat) (tok : Nat) : Store4 × Nat :=
  let tag := tok &&& 3
  let slot := tok >>> 2
  if tag == 0 then st
  else if tag == 1 then (st.1, get4 st.1 slot)
  else if tag == 2 then (st.1, res mask st.2 (get4 st.1 slot))
  else (put4 depth st.1 slot st.2, st.2)

def stepWord (depth : Nat) (mask : Nat) (st : Store4 × Nat) (w : Nat) : Store4 × Nat :=
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  stepTok depth mask st (w >>> 15)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Sat f (runProg depth (evenMask n) st p).2 := by
  induction p generalizing st with
  | w4 a b c d =>
    unfold runProg; dsimp only
    have h1 := stepWord_sound depth n hs ha a
    have h2 := stepWord_sound depth n h1.1 h1.2 b
    have h3 := stepWord_sound depth n h2.1 h2.2 c
    exact stepWord_sound depth n h3.1 h3.2 d
  | seq p q ihp ihq =>
    unfold runProg
    have h1 := ihp hs ha
    exact ihq h1.1 h1.2

/-- Chunked splice: transfers ONLY the changed live slots between independent kernel theorems,
    resetting Lean's WHNF cache so peak RAM stays flat across arbitrary numbers of chunks! -/
def fits4 (s : Store4) : List (Nat × Nat) → Bool
  | [] => true
  | (i, v) :: t => (get4 s i == mkLits 64 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 64 v)

theorem splice4 {f : Nat → Bool} {depth n : Nat} {s : Store4} (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth s a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hs
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

theorem finish_prog {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = 0) : False := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact refute h

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h


-- A source-format decoder only: returns the existing certified Prog, preserving each w4.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s43133 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16846266603) (lf 1062977070374420584) (lf 57349)) (node (lf 12282175639) (lf 3473751) (lf 8707746011679214305340) (lf 12282175639)) (node (lf 8929061900174174208146) (lf 810740295393411100) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 100949364644900102929465414) (lf 9371900854828492554298) (lf 100949364644900102929465414) (lf 100949364644900102929465414))) (node (node (lf 7305658333200028598407) (lf 8121147447) (lf 846764700271607820) (lf 7305658333200028598407)) (node (lf 106113677861009) (lf 864780748853870616) (lf 106113677861009) (lf 106113677861009)) (node (lf 105565331554456) (lf 7084306415907579953182) (lf 105565331554456) (lf 105565331554456)) (node (lf 134704470204565) (lf 1004384089891045384) (lf 134704470204565) (lf 134704470204565))) (node (node (lf 9731940485) (lf 3178761) (lf 8560036929110215540756) (lf 9731940485)) (node (lf 11342766245) (lf 17046683683) (lf 11342766245) (lf 11342766245)) (node (lf 1144019870952112302) (lf 7600896320263237877800) (lf 1144019870952112302) (lf 1144019870952112302)) (node (lf 1827019) (lf 1098994317085540366) (lf 1827019) (lf 1827019))) (node (node (lf 114908697043081) (lf 3260721) (lf 1099008062188847212) (lf 114908697043081)) (node (lf 61026049810471) (lf 10200776728) (lf 61026049810471) (lf 61026049810471)) (node (lf 110514274869385) (lf 8264961099116549947444) (lf 110514274869385) (lf 110514274869385)) (node (lf 1990819) (lf 950357389050527782) (lf 1990819) (lf 1990819)))) (node (node (node (lf 1204359) (lf 15906726093) (lf 7674485120582419595272) (lf 1204359)) (node (lf 10268893321) (lf 3162467) (lf 10268893321) (lf 10268893321)) (node (lf 11363716799950764670996) (lf 918833285130780700) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 8781650092566125265038) (lf 8265096213702441074752) (lf 8781650092566125265038) (lf 8781650092566125265038))) (node (node (lf 110510650499207) (lf 8255266875) (lf 8781496932788888633356) (lf 110510650499207)) (node (lf 1400995) (lf 810740302842593320) (lf 1400995) (lf 1400995)) (node (lf 12685107355) (lf 100066161770526) (lf 12685107355) (lf 12685107355)) (node (lf 1827033) (lf 1044909887320645640) (lf 1827033) (lf 1827033))) (node (node (lf 81605370723237347941498886) (lf 3408145) (lf 747687708834709540) (lf 81605370723237347941498886)) (node (lf 8560081976655523119240) (lf 6198817656675055681552) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1614019) (lf 109962437656616) (lf 1614019) (lf 1614019)) (node (lf 6241755165) (lf 1098994317488193556) (lf 6241755165) (lf 6241755165))) (node (node (lf 1812111379) (lf 3522871) (lf 9002812838871671652388) (lf 1812111379)) (node (lf 11745452175) (lf 8264952076524132401176) (lf 11745452175) (lf 11745452175)) (node (lf 8560262142083443769480) (lf 9371873829932193398836) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15638241445) (lf 950357389318963242) (lf 15638241445) (lf 15638241445)))) (node (node (node (lf 4630618117) (lf 131407143362735) (lf 6494001586253917896712) (lf 4630618117)) (node (lf 10671579283) (lf 3211631) (lf 10671579283) (lf 10671579283)) (node (lf 9002857884217955877012) (lf 102262634922012) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123709085573325) (lf 1144024264971583560) (lf 123709085573325) (lf 123709085573325))) (node (node (lf 7379454317793767399558) (lf 137455329968348) (lf 6125057700878335901710) (lf 7379454317793767399558)) (node (lf 15369281669) (lf 864793393975787578) (lf 15369281669) (lf 15369281669)) (node (lf 1423171021246464028) (lf 109961766567966) (lf 1423171021246464028) (lf 1423171021246464028)) (node (lf 5973385289) (lf 1004399483322499084) (lf 5973385289) (lf 5973385289))) (node (node (lf 7600770206283894702214) (lf 3391773) (lf 1044926383753330726) (lf 7600770206283894702214)) (node (lf 11879669901) (lf 7084333429808762830864) (lf 11879669901) (lf 11879669901)) (node (lf 117111478853765) (lf 7084360467899201519662) (lf 117111478853765) (lf 117111478853765)) (node (lf 1843297) (lf 122609506451536) (lf 1843297) (lf 1843297))) (node (node (lf 29139004465157) (lf 3547567) (lf 8560090982201348735014) (lf 29139004465157)) (node (lf 1369129474381430800) (lf 7527136356769936703512) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 59928820162573) (lf 105565330604086) (lf 59928820162573) (lf 59928820162573)) (node (lf 16577798375) (lf 1004406082808283184) (lf 16577798375) (lf 16577798375)))) (node (node (node (lf 1006706695) (lf 9224480056519836713138) (lf 9002857859474782650376) (lf 1006706695)) (node (lf 1288081172555055126) (lf 3219847) (lf 1288081172555055126) (lf 1288081172555055126)) (node (lf 16577388711) (lf 13825064988) (lf 16577388711) (lf 16577388711)) (node (lf 696403) (lf 123159530176596) (lf 696403) (lf 696403))) (node (node (lf 13624270987) (lf 8120967233) (lf 846764700808478740) (lf 13624270987)) (node (lf 8486322024707362447522) (lf 13691543628) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12953510047) (lf 6715398561528040243240) (lf 12953510047) (lf 12953510047)) (node (lf 778333) (lf 950352989393338382) (lf 778333) (lf 778333))) (node (node (lf 10035389073414974177288) (lf 3326245) (lf 846774597218435122) (lf 10035389073414974177288)) (node (lf 15906152589) (lf 7600923328666862616592) (lf 15906152589) (lf 15906152589)) (node (lf 15503777927) (lf 105564793733166) (lf 15503777927) (lf 15503777927)) (node (lf 876611) (lf 950362886474530852) (lf 876611) (lf 876611))) (node (node (lf 954862087250813074) (lf 3490125) (lf 8781496949281563050026) (lf 954862087250813074)) (node (lf 32439284424723) (lf 9371900836136794882072) (lf 32439284424723) (lf 32439284424723)) (node (lf 121510062301325) (lf 7379562422871689527354) (lf 121510062301325) (lf 121510062301325)) (node (lf 13282196222757233557544) (lf 1099000916571226162) (lf 13282196222757233557544) (lf 13282196222757233557544))))) (node (node (node (node (lf 90119) (lf 16040943819) (lf 1071986468652433516) (lf 90119)) (node (lf 12282224791) (lf 3440987) (lf 8781587031169715273788) (lf 12282224791)) (node (lf 33538661834773) (lf 11274616860) (lf 33538661834773) (lf 33538661834773)) (node (lf 100949364644899552838074382) (lf 139650460008506) (lf 100949364644899552838074382) (lf 100949364644899552838074382))) (node (node (lf 13745036271621) (lf 16577880247) (lf 6936714439023520940044) (lf 13745036271621)) (node (lf 864779649745617040) (lf 13087473688) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 1531963) (lf 8264898036627138740254) (lf 1531963) (lf 1531963)) (node (lf 9002984002601856041108) (lf 1004392885984198664) (lf 9002984002601856041108) (lf 9002984002601856041108))) (node (node (lf 1171471) (lf 3293449) (lf 8560081965106489327636) (lf 1171471)) (node (lf 128104984289447) (lf 139648916504696) (lf 128104984289447) (lf 128104984289447)) (node (lf 1144016572148727966) (lf 837761897721184296) (lf 1144016572148727966) (lf 1144016572148727966)) (node (lf 2056403) (lf 950350790772703252) (lf 2056403) (lf 2056403))) (node (node (lf 97317584773257) (lf 3195187) (lf 7674593222366639472676) (lf 97317584773257)) (node (lf 11879702699) (lf 7084261376612771282968) (lf 11879702699) (lf 11879702699)) (node (lf 128107132035269) (lf 8264979113515059462196) (lf 128107132035269) (lf 128107132035269)) (node (lf 7852597349) (lf 1004410480183771174) (lf 7852597349) (lf 7852597349)))) (node (node (node (lf 1335435) (lf 1957999) (lf 7674512142180183867400) (lf 1335435)) (node (lf 14563877013) (lf 3342691) (lf 14563877013) (lf 14563877013)) (node (lf 16443154611) (lf 837769590141796380) (lf 16443154611) (lf 16443154611)) (node (lf 53331750412365) (lf 1008911877701107776) (lf 53331750412365) (lf 53331750412365))) (node (node (lf 84122371432581) (lf 2056379) (lf 6124985643284297842702) (lf 84122371432581)) (node (lf 55528894308389) (lf 837765199141748782) (lf 55528894308389) (lf 55528894308389)) (node (lf 12550824107) (lf 7527109338470707314718) (lf 12550824107) (lf 12550824107)) (node (lf 1728711) (lf 1071972718918615048) (lf 1728711) (lf 1728711))) (node (node (lf 96216999387275) (lf 3178773) (lf 882795697656070180) (lf 96216999387275)) (node (lf 10994736881380318601250) (lf 711647914015047696) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 46734412161093) (lf 918826691014000680) (lf 46734412161093) (lf 46734412161093)) (node (lf 14832804045) (lf 122606687879206) (lf 14832804045) (lf 14832804045))) (node (node (lf 12013707411) (lf 3506491) (lf 8707709969688055742500) (lf 12013707411)) (node (lf 16040452263) (lf 8264961083723387158552) (lf 16040452263) (lf 16040452263)) (node (lf 5167996939) (lf 9371954894725486215220) (lf 5167996939) (lf 5167996939)) (node (lf 16443547845) (lf 950373881993625642) (lf 16443547845) (lf 16443547845)))) (node (node (node (lf 9463472261) (lf 1076488969238724782) (lf 6936741458422261956616) (lf 9463472261)) (node (lf 12550627467) (lf 3178869) (lf 12550627467) (lf 12550627467)) (node (lf 1396180759362289686) (lf 927847081589604380) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 123709085573265) (lf 954875279242330188) (lf 123709085573265) (lf 123709085573265))) (node (node (lf 2885787659) (lf 1126034063100707004) (lf 6936741461720796839950) (lf 2885787659)) (node (lf 30239724199943) (lf 12483584058) (lf 30239724199943) (lf 30239724199943)) (node (lf 12685107381) (lf 112160789856286) (lf 12685107381) (lf 12685107381)) (node (lf 8120967257) (lf 1004410478438940684) (lf 8120967257) (lf 8120967257))) (node (node (lf 7600842271574514024582) (lf 3522845) (lf 801734202898137130) (lf 7600842271574514024582)) (node (lf 15906201765) (lf 8264952072126085890064) (lf 15906201765) (lf 15906201765)) (node (lf 7822338331541218279556) (lf 810743598491795502) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 8302034753247350751392) (lf 129756533358700) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 83418980840614172431630340) (lf 3293509) (lf 8707709970787567370278) (lf 83418980840614172431630340)) (node (lf 12953460911) (lf 105563317338136) (lf 12953460911) (lf 12953460911)) (node (lf 100344237589254090412032012) (lf 8265060179407863906358) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040911047) (lf 1062972119417978928) (lf 16040911047) (lf 16040911047)))) (node (node (node (lf 2617434119) (lf 66528305913909) (lf 8781587002582412951560) (lf 2617434119)) (node (lf 10805829787) (lf 3408255) (lf 10805829787) (lf 10805829787)) (node (lf 12953510069) (lf 116556286296092) (lf 12953510069) (lf 12953510069)) (node (lf 1990867) (lf 139652204838996) (lf 1990867) (lf 1990867))) (node (node (lf 1155085) (lf 3195139) (lf 1062937482922655764) (lf 1155085)) (node (lf 1384489) (lf 14228676692) (lf 1384489) (lf 1384489)) (node (lf 17114341535) (lf 9371729708147047514152) (lf 17114341535) (lf 17114341535)) (node (lf 761883) (lf 950362884998135822) (lf 761883) (lf 761883))) (node (node (lf 79724190736521) (lf 3260711) (lf 882808891795603516) (lf 79724190736521)) (node (lf 1062946280492531852) (lf 9371810759746200797200) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 40136939708425) (lf 8265060175009817395246) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925349) (lf 1004417077119418404) (lf 1925349) (lf 1925349))) (node (node (lf 1237015) (lf 3457359) (lf 9002812845468741419056) (lf 1237015)) (node (lf 92487031319405306755432466) (lf 10201530392) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 130305886822541) (lf 9371810782835944980538) (lf 130305886822541) (lf 130305886822541)) (node (lf 128108541542568) (lf 1004417078730031164) (lf 128108541542568) (lf 128108541542568))))) (node (node (node (node (lf 548875) (lf 9224444023324234301610) (lf 6493884492663606050824) (lf 548875)) (node (lf 1261021641035644936) (lf 3318163) (lf 9003056046445689634876) (lf 1261021641035644936)) (node (lf 64324987412501) (lf 837765192095219740) (lf 64324987412501) (lf 64324987412501)) (node (lf 114912858267791) (lf 109964048269376) (lf 114912858267791) (lf 114912858267791))) (node (node (lf 40134926082057) (lf 1144050111280365750) (lf 8560036924712169029644) (lf 40134926082057)) (node (lf 8265006124671624741008) (lf 112161125400604) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 32439015923739) (lf 95668115193886) (lf 32439015923739) (lf 32439015923739)) (node (lf 974937) (lf 1004396184519131144) (lf 974937) (lf 974937))) (node (node (lf 25840603766799) (lf 3195149) (lf 9002812830075578630164) (lf 25840603766799)) (node (lf 11879653541) (lf 711647907975233552) (lf 11879653541) (lf 11879653541)) (node (lf 1581245) (lf 7822284270745919422504) (lf 1581245) (lf 1581245)) (node (lf 2056347) (lf 950357387842568212) (lf 2056347) (lf 2056347))) (node (node (lf 6493974569610265067656) (lf 3391797) (lf 6567833613938326896676) (lf 6493974569610265067656)) (node (lf 97318524477583) (lf 711652312061558808) (lf 97318524477583) (lf 97318524477583)) (node (lf 128107668971721) (lf 7527136372163099492404) (lf 128107668971721) (lf 128107668971721)) (node (lf 7315693637) (lf 1044957720237375526) (lf 7315693637) (lf 7315693637)))) (node (node (node (lf 7158066364012550996100) (lf 13503584176538450182190) (lf 936836692550746120) (lf 7158066364012550996100)) (node (lf 14563877001) (lf 3309929) (lf 14563877001) (lf 14563877001)) (node (lf 12685058213) (lf 100063611633692) (lf 12685058213) (lf 12685058213)) (node (lf 53331750412305) (lf 8265069196502723313736) (lf 53331750412305) (lf 53331750412305))) (node (node (lf 92919001391241) (lf 16846315707) (lf 792721504877281294) (lf 92919001391241)) (node (lf 10773348921001831055364) (lf 1008913530995081268) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1548349) (lf 837756400163045406) (lf 1548349) (lf 1548349)) (node (lf 2023647) (lf 1004380791624548364) (lf 2023647) (lf 2023647))) (node (node (lf 113809185431687) (lf 3293461) (lf 1071946882005975076) (lf 113809185431687)) (node (lf 11745452171) (lf 7527028265980833103888) (lf 11745452171) (lf 11745452171)) (node (lf 55531042086981) (lf 8265096200508301541416) (lf 55531042086981) (lf 55531042086981)) (node (lf 794719) (lf 122607358967856) (lf 794719) (lf 794719))) (node (node (lf 7748434236364146507923) (lf 3277117) (lf 9002947946860493013028) (lf 7748434236364146507923)) (node (lf 1450033) (lf 7379535382582227583000) (lf 1450033) (lf 1450033)) (node (lf 13758980235) (lf 7379535399074901999670) (lf 13758980235) (lf 13758980235)) (node (lf 7449944167) (lf 1062965521945559082) (lf 7449944167) (lf 7449944167)))) (node (node (node (lf 10000375941) (lf 1990771) (lf 8560081958509419560968) (lf 10000375941)) (node (lf 10478020865789331144716) (lf 3252619) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1499315) (lf 105561169854492) (lf 1499315) (lf 1499315)) (node (lf 123709085524113) (lf 139651667968076) (lf 123709085524113) (lf 123709085524113))) (node (node (lf 5033517067) (lf 14093884496544902529118) (lf 8560136005003482988558) (lf 5033517067)) (node (lf 88859811084653856798556166) (lf 918839888039215168) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12953559221) (lf 116558836432926) (lf 12953559221) (lf 12953559221)) (node (lf 8120901657) (lf 1099000914021089292) (lf 8120901657) (lf 8120901657))) (node (node (lf 44531361898509) (lf 3473695) (lf 1098971778305130538) (lf 44531361898509)) (node (lf 12685025445) (lf 100065222246416) (lf 12685025445) (lf 12685025445)) (node (lf 1630279) (lf 819750797746552878) (lf 1630279) (lf 1630279)) (node (lf 843877) (lf 130856850292846) (lf 843877) (lf 843877))) (node (node (lf 117108257235091) (lf 3375433) (lf 8560226090190170095654) (lf 117108257235091)) (node (lf 11879653521) (lf 900803496411463704) (lf 11879653521) (lf 11879653521)) (node (lf 114912724082885) (lf 8265096208204882935862) (lf 114912724082885) (lf 114912724082885)) (node (lf 9076870068535266164902) (lf 1004406082942500914) (lf 9076870068535266164902) (lf 9076870068535266164902)))) (node (node (node (lf 10134560903) (lf 16443662549) (lf 720657313635139596) (lf 10134560903)) (node (lf 10671546511) (lf 3277185) (lf 10671546511) (lf 10671546511)) (node (lf 12953510041) (lf 1144037459110920220) (lf 12953510041) (lf 12953510041)) (node (lf 64327135043605) (lf 1144037459111116896) (lf 64327135043605) (lf 64327135043605))) (node (node (lf 42333143965709) (lf 3260675) (lf 6493992585651732906004) (lf 42333143965709)) (node (lf 26940786663433) (lf 15033983072) (lf 26940786663433) (lf 26940786663433)) (node (lf 12550791327) (lf 8264952085320225423400) (lf 12550791327) (lf 12550791327)) (node (lf 614427) (lf 950373880114577422) (lf 614427) (lf 614427))) (node (node (lf 88520417992841) (lf 3195179) (lf 1071960076145508412) (lf 88520417992841)) (node (lf 1433647) (lf 113259361976336) (lf 1433647) (lf 1433647)) (node (lf 57729259970569) (lf 116559910174766) (lf 57729259970569) (lf 57729259970569)) (node (lf 1925351) (lf 1062972118612672548) (lf 1925351) (lf 1925351))) (node (node (lf 3691192343) (lf 3391829) (lf 8707709976285125509168) (lf 3691192343)) (node (lf 102816485367955) (lf 864777994168942620) (lf 102816485367955) (lf 102816485367955)) (node (lf 8707800064226900869260) (lf 8265060181606887161914) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 128108407095464) (lf 1062972120223285308) (lf 128108407095464) (lf 128108407095464))))) (node (node (node (node (lf 1204357) (lf 1639370194860933196) (lf 720654014831771656) (lf 1204357)) (node (lf 1261056275853262856) (lf 3473761) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 64324987297813) (lf 1008901980485435420) (lf 64324987297813) (lf 64324987297813)) (node (lf 131405532684431) (lf 918839885153534016) (lf 131405532684431) (lf 131405532684431))) (node (node (lf 79791760605869320014209030) (lf 2056315) (lf 7231970430594467725324) (lf 79791760605869320014209030)) (node (lf 352291) (lf 1597468) (lf 352291) (lf 352291)) (node (lf 11585104750433446281242) (lf 6863008537417445982238) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 581655) (lf 936823494854443016) (lf 581655) (lf 581655))) (node (node (lf 43432789794827) (lf 3326221) (lf 8560172037099036901396) (lf 43432789794827)) (node (lf 11879653513) (lf 864770297587531792) (lf 11879653513) (lf 11879653513)) (node (lf 12953460897) (lf 9371810772940340330536) (lf 12953460897) (lf 12953460897)) (node (lf 6510321741) (lf 1044951121959649300) (lf 6510321741) (lf 6510321741))) (node (node (lf 7674638256168252850312) (lf 3359031) (lf 9002803831672416895012) (lf 7674638256168252850312)) (node (lf 131403519221903) (lf 92369177608216) (lf 131403519221903) (lf 131403519221903)) (node (lf 8560262142083443769540) (lf 9371846808334429126708) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 6778560549) (lf 1071979318001647654) (lf 6778560549) (lf 6778560549)))) (node (node (node (lf 2483101701) (lf 140203773485231) (lf 6493992579054663139336) (lf 2483101701)) (node (lf 1946378259) (lf 3244397) (lf 1946378259) (lf 1946378259)) (node (lf 16443154597) (lf 918836583665713180) (lf 16443154597) (lf 16443154597)) (node (lf 53331750363153) (lf 123158724870216) (lf 53331750363153) (lf 53331750363153))) (node (node (lf 6198790635083801870468) (lf 16443613405) (lf 936836692953399310) (lf 6198790635083801870468)) (node (lf 11342749829) (lf 12214255651) (lf 11342749829) (lf 11342749829)) (node (lf 35738221977629) (lf 7822284265248361283614) (lf 35738221977629) (lf 35738221977629)) (node (lf 2023575) (lf 1004392886252634124) (lf 2023575) (lf 2023575))) (node (node (lf 113810124955787) (lf 3473689) (lf 801732003874881574) (lf 113810124955787)) (node (lf 129205167055019) (lf 756683910288834576) (lf 129205167055019) (lf 129205167055019)) (node (lf 97926681115943859833552900) (lf 9371954888128416448552) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1843423) (lf 122608164274236) (lf 1843423) (lf 1843423))) (node (node (lf 46731190509587) (lf 3408193) (lf 6936768496512700645414) (lf 46731190509587)) (node (lf 35737416572945) (lf 8264979098121896673304) (lf 35737416572945) (lf 35737416572945)) (node (lf 1679437) (lf 837769594302578742) (lf 1679437) (lf 1679437)) (node (lf 7449927751) (lf 1098994318964588586) (lf 7449927751) (lf 7449927751)))) (node (node (node (lf 13221666949) (lf 16443662515) (lf 7674692286165279014920) (lf 13221666949)) (node (lf 85837127663780156267462668) (lf 3449251) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1499303) (lf 954875276826345500) (lf 1499303) (lf 1499303)) (node (lf 1008921229322190992) (lf 123159127523406) (lf 1008921229322190992) (lf 1008921229322190992))) (node (node (lf 11476770955) (lf 1148555360443678942) (lf 747685509006147604) (lf 11476770955)) (node (lf 127005338443943) (lf 12885450816) (lf 127005338443943) (lf 127005338443943)) (node (lf 12953542831) (lf 10604183582) (lf 12953542831) (lf 12953542831)) (node (lf 15101272265) (lf 950349690858405902) (lf 15101272265) (lf 15101272265))) (node (node (lf 26939175837705) (lf 3195173) (lf 936845490254381104) (lf 26939175837705)) (node (lf 15906349233) (lf 8264979093723850162192) (lf 15906349233) (lf 15906349233)) (node (lf 15503794375) (lf 837765196256067630) (lf 15503794375) (lf 15503794375)) (node (lf 876647) (lf 1004396186398179364) (lf 876647) (lf 876647))) (node (node (lf 117110136316053) (lf 3375437) (lf 7231970447087142141994) (lf 117110136316053)) (node (lf 1466419) (lf 113259898847256) (lf 1466419) (lf 1466419)) (node (lf 112713566560397) (lf 1008906380142968886) (lf 112713566560397) (lf 112713566560397)) (node (lf 13282196222757368004648) (lf 1062972119552196658) (lf 13282196222757368004648) (lf 13282196222757368004648)))) (node (node (node (lf 11208351879) (lf 16443416757) (lf 738678309214519308) (lf 11208351879)) (node (lf 123705863954585) (lf 10939924496) (lf 123705863954585) (lf 123705863954585)) (node (lf 12148088985) (lf 6420223629252828135454) (lf 12148088985) (lf 12148088985)) (node (lf 102762974708232082422267924) (lf 1004379691844468744) (lf 102762974708232082422267924) (lf 102762974708232082422267924))) (node (node (lf 9887797112474236461060) (lf 3326211) (lf 7674584206371291693076) (lf 9887797112474236461060)) (node (lf 57727649128485) (lf 983075) (lf 57727649128485) (lf 57727649128485)) (node (lf 17114259631) (lf 8264961092519480180776) (lf 17114259631) (lf 17114259631)) (node (lf 1810643) (lf 1062965520066510862) (lf 1810643) (lf 1810643))) (node (node (lf 114909770817679) (lf 3326251) (lf 1062957274937262148) (lf 114909770817679)) (node (lf 26941189316623) (lf 139647641436176) (lf 26941189316623) (lf 26941189316623)) (node (lf 99135754527527676485877768) (lf 1008901982096457774) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1990891) (lf 1099000915631702052) (lf 1990891) (lf 1990891))) (node (node (lf 3691175943) (lf 3539285) (lf 9002857882564526833714) (lf 3691175943)) (node (lf 133603213598867) (lf 10603446300) (lf 133603213598867) (lf 133603213598867)) (node (lf 1695823) (lf 927843785873408058) (lf 1695823) (lf 1695823)) (node (lf 7449960523) (lf 1099000917242314812) (lf 7449960523) (lf 7449960523)))))) (node (node (node (node (node (lf 90117) (lf 15906726091) (lf 1071984269629177960) (lf 90117)) (node (lf 10671546515) (lf 3539287) (lf 8781532987974186729532) (lf 10671546515)) (node (lf 8929061901273685835922) (lf 837761893560287260) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 100948774286038799349235726) (lf 123157785346106) (lf 100948774286038799349235726) (lf 100948774286038799349235726))) (node (node (lf 1122313) (lf 8523800679) (lf 882793497290637324) (lf 1122313)) (node (lf 123705863905425) (lf 878307490654584856) (lf 123705863905425) (lf 123705863905425)) (node (lf 100067639099544) (lf 7379454321087469649950) (lf 100067639099544) (lf 100067639099544)) (node (lf 9003002018649834406084) (lf 87970057707528) (lf 9003002018649834406084) (lf 9003002018649834406084))) (node (node (lf 13758505101) (lf 3211529) (lf 6936741465019331723284) (lf 13758505101)) (node (lf 92919941079177) (lf 17046986878) (lf 92919941079177) (lf 92919941079177)) (node (lf 1144019870952112286) (lf 7822257249148155150376) (lf 1144019870952112286) (lf 1144019870952112286)) (node (lf 2056415) (lf 116009215361044) (lf 2056415) (lf 2056415))) (node (node (lf 97317584773261) (lf 3309873) (lf 6494001601647080685604) (lf 97317584773261)) (node (lf 61026049810447) (lf 83570937004056) (lf 61026049810447) (lf 61026049810447)) (node (lf 128107132035271) (lf 100067638165556) (lf 128107132035271) (lf 128107132035271)) (node (lf 8929278100447367282850) (lf 950362886608748582) (lf 8929278100447367282850) (lf 8929278100447367282850)))) (node (node (node (lf 1335431) (lf 15906676941) (lf 8559928836122088685576) (lf 1335431)) (node (lf 88520954912905) (lf 3195235) (lf 88520954912905) (lf 88520954912905)) (node (lf 12685058227) (lf 12080021532) (lf 12685058227) (lf 12685058227)) (node (lf 8781650092016033906830) (lf 116561118134336) (lf 8781650092016033906830) (lf 8781650092016033906830))) (node (node (lf 92919001325703) (lf 2089211) (lf 9002857861673805905932) (lf 92919001325703)) (node (lf 1466531) (lf 837761900606865448) (lf 1466531) (lf 1466531)) (node (lf 103916399648939) (lf 819742001653530654) (lf 103916399648939) (lf 103916399648939)) (node (lf 1777863) (lf 1044951121154342920) (lf 1777863) (lf 1777863))) (node (node (lf 81605370723245044590043146) (lf 3440913) (lf 792723705108496420) (lf 81605370723245044590043146)) (node (lf 1400875) (lf 6715326490739862650896) (lf 1400875) (lf 1400875)) (node (lf 1630403) (lf 7822338313941447966760) (lf 1630403) (lf 1630403)) (node (lf 15101305045) (lf 116009483894820) (lf 15101305045) (lf 15101305045))) (node (node (lf 3422724115) (lf 3359035) (lf 7231970443788607258660) (lf 3422724115)) (node (lf 16040452267) (lf 98966247473176) (lf 16040452267) (lf 16040452267)) (node (lf 8560262142083443753096) (lf 116560312827956) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16443613413) (lf 950362886877184042) (lf 16443613413) (lf 16443613413)))) (node (node (node (lf 2483200005) (lf 140203773255855) (lf 6936723444023752441864) (lf 2483200005)) (node (lf 10671579275) (lf 3285391) (lf 10671579275) (lf 10671579275)) (node (lf 1499191) (lf 1144016568389681180) (lf 1499191) (lf 1499191)) (node (lf 114912858316945) (lf 113263388508236) (lf 114912858316945) (lf 114912858316945))) (node (node (lf 7379454317793767399556) (lf 137455329968316) (lf 6936714440123032567822) (lf 7379454317793767399556)) (node (lf 8412526037914533249156) (lf 878307492936286266) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1423172670715232284) (lf 900806794946347038) (lf 1423172670715232284) (lf 1423172670715232284)) (node (lf 8120901717) (lf 1004400582834143244) (lf 8120901717) (lf 8120901717))) (node (node (lf 7600842263877932630150) (lf 3440925) (lf 1062940782262845478) (lf 7600842263877932630150)) (node (lf 15906250923) (lf 7600842263873569800208) (lf 15906250923) (lf 15906250923)) (node (lf 117111747289221) (lf 7822230230848925761582) (lf 117111747289221) (lf 117111747289221)) (node (lf 12986944728738600517712) (lf 127554087092307) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 46731190509573) (lf 3178821) (lf 7231970444888118886438) (lf 46731190509573)) (node (lf 11215908654132681310224) (lf 7600923333064909127704) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 51132458639373) (lf 864791192066850870) (lf 51132458639373) (lf 51132458639373)) (node (lf 15638257863) (lf 950367285326413872) (lf 15638257863) (lf 15638257863)))) (node (node (node (lf 2617319431) (lf 2007157) (lf 7674728314962298044424) (lf 2617319431)) (node (lf 1288081172555055118) (lf 3416479) (lf 1288081172555055118) (lf 1288081172555055118)) (node (lf 12282388647) (lf 113257751363612) (lf 12282388647) (lf 12282388647)) (node (lf 942163) (lf 1008922872817385556) (lf 942163) (lf 942163))) (node (node (lf 11476885643) (lf 1729451534196670528) (lf 882793497827508244) (lf 11476885643)) (node (lf 8486285992611741450374) (lf 13691805772) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 17114341559) (lf 7600842277067709333544) (lf 17114341559) (lf 17114341559)) (node (lf 761939) (lf 1004396184921784334) (lf 761939) (lf 761939))) (node (node (lf 10035389090457605750796) (lf 3162407) (lf 936846589766008882) (lf 10035389090457605750796)) (node (lf 15906349197) (lf 8265006115321614434320) (lf 15906349197) (lf 15906349197)) (node (lf 8486430125394151096454) (lf 864786794020339758) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 942147) (lf 1004406082002976804) (lf 942147) (lf 942147))) (node (node (lf 7822230218758660702340) (lf 3359055) (lf 9002857878166480322602) (lf 7822230218758660702340)) (node (lf 92484965266054652776169490) (lf 123155503644696) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 130306155323533) (lf 8265006138411358617658) (lf 130306155323533) (lf 130306155323533)) (node (lf 128108608430249) (lf 950367286131720252) (lf 128108608430249) (lf 128108608430249))))) (node (node (node (node (lf 155655) (lf 16040943787) (lf 1099008066416705644) (lf 155655)) (node (lf 12282159239) (lf 3473755) (lf 9002947960054632546364) (lf 12282159239)) (node (lf 64325524299827) (lf 92367030124572) (lf 64325524299827) (lf 64325524299827)) (node (lf 131405666967755) (lf 1144016568390189114) (lf 131405666967755) (lf 131405666967755))) (node (node (lf 22541666230281) (lf 17114783975) (lf 7231862344203410636812) (lf 22541666230281)) (node (lf 1008894837821472912) (lf 83570937061400) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 33539064487979) (lf 92369580261406) (lf 33539064487979) (lf 33539064487979)) (node (lf 9003002017000365523092) (lf 950350789967396872) (lf 9003002017000365523092) (lf 9003002017000365523092))) (node (node (lf 25839664226315) (lf 3326217) (lf 9002803822876323872788) (lf 25839664226315)) (node (lf 11342766217) (lf 6198790635077291409424) (lf 11342766217) (lf 11342766217)) (node (lf 1581121) (lf 9371783751342576058408) (lf 1581121) (lf 1581121)) (node (lf 1728667) (lf 950352989795991572) (lf 1728667) (lf 1728667))) (node (node (lf 114909770817673) (lf 3227955) (lf 8560036937906308562980) (lf 114909770817673)) (node (lf 97318524510351) (lf 7822131139562495524888) (lf 97318524510351) (lf 97318524510351)) (node (lf 114912455598217) (lf 102266661453876) (lf 114912455598217) (lf 114912455598217)) (node (lf 7047258181) (lf 950373881725190182) (lf 7047258181) (lf 7047258181)))) (node (node (node (lf 1597579) (lf 69826438324303) (lf 738678308946083848) (lf 1597579)) (node (lf 10805780617) (lf 3178857) (lf 10805780617) (lf 10805780617)) (node (lf 99517816152213) (lf 864791188308672540) (lf 99517816152213) (lf 99517816152213)) (node (lf 44535523155985) (lf 12885884992) (lf 44535523155985) (lf 44535523155985))) (node (node (lf 92918464454789) (lf 17114816755) (lf 738678309348737038) (lf 92918464454789)) (node (lf 55528088969221) (lf 1008913530592428078) (lf 55528088969221) (lf 55528088969221)) (node (lf 12550758555) (lf 7822257243650597011486) (lf 12550758555) (lf 12550758555)) (node (lf 2023635) (lf 1071979315988381704) (lf 2023635) (lf 2023635))) (node (node (lf 113809185431691) (lf 3195157) (lf 936838893184614436) (lf 113809185431691)) (node (lf 10994736874783047434250) (lf 6420223621556246741008) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 55530505183301) (lf 9371864816135868874792) (lf 55530505183301) (lf 55530505183301)) (node (lf 1810645) (lf 93469226459178) (lf 1810645) (lf 1810645))) (node (node (lf 10403111059) (lf 3522875) (lf 8781496945983028166692) (lf 10403111059)) (node (lf 131403384938639) (lf 100065759117336) (lf 131403384938639) (lf 131403384938639)) (node (lf 5302214667) (lf 12080578612) (lf 5302214667) (lf 5302214667)) (node (lf 16443547813) (lf 1004417077522071594) (lf 16443547813) (lf 16443547813)))) (node (node (node (lf 10000343173) (lf 1144045712696787118) (lf 7674611221371986198536) (lf 10000343173)) (node (lf 837756402512576650) (lf 3228021) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 11437512780695877238806) (lf 954868679756480540) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 123709085556937) (lf 123158993305676) (lf 123709085556937) (lf 123709085556937))) (node (node (lf 5033271307) (lf 134156258083004) (lf 6936768483318561112078) (lf 5033271307)) (node (lf 56628540203047) (lf 13087752250) (lf 56628540203047) (lf 56628540203047)) (node (lf 12685107381) (lf 918821193455861790) (lf 12685107381) (lf 12685107381)) (node (lf 6510288921) (lf 1044957718492545036) (lf 6510288921) (lf 6510288921))) (node (node (lf 1187857) (lf 3359007) (lf 846770199171924010) (lf 1187857)) (node (lf 12684976269) (lf 98965710602256) (lf 12684976269) (lf 12684976269)) (node (lf 8412634141899923931268) (lf 9371756733043346669614) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1013431976714764448) (lf 129757338665068) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 83418980840616371454885892) (lf 3342661) (lf 8781496947082539794470) (lf 83418980840616371454885892)) (node (lf 11879702673) (lf 864774699392434200) (lf 11879702673) (lf 11879702673)) (node (lf 100344827885064449117683724) (lf 112162400469046) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16040911015) (lf 1071979318672736304) (lf 16040911015) (lf 16040911015)))) (node (node (node (lf 4765048839) (lf 64328208916533) (lf 9002947931467330224136) (lf 4765048839)) (node (lf 10805829783) (lf 3441023) (lf 10805829783) (lf 10805829783)) (node (lf 12282405033) (lf 1144030862041055260) (lf 12282405033) (lf 12282405033)) (node (lf 1728659) (lf 1144030862041350228) (lf 1728659) (lf 1728659))) (node (node (lf 15944059559947) (lf 3219847) (lf 1071944682177413140) (lf 15944059559947)) (node (lf 26940786663461) (lf 15033172003) (lf 26940786663461) (lf 26940786663461)) (node (lf 12550856879) (lf 6862999535715749363752) (lf 12550856879) (lf 12550856879)) (node (lf 680011) (lf 1004406080526581774) (lf 680011) (lf 680011))) (node (node (lf 88520417992845) (lf 3309863) (lf 936852087324147772) (lf 88520417992845)) (node (lf 1062952877965000844) (lf 7527172381168909221904) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 57729259986953) (lf 112161863598126) (lf 57729259986953) (lf 57729259986953)) (node (lf 1990885) (lf 1044951123033391140) (lf 1990885) (lf 1990885))) (node (node (lf 1677910035) (lf 3539279) (lf 7231970450385677025328) (lf 1677910035)) (node (lf 92487031319406406267060242) (lf 139648178307096) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 130306960629901) (lf 109963645616186) (lf 130306960629901) (lf 130306960629901)) (node (lf 1049465172316979368) (lf 1044951124644003900) (lf 1049465172316979368) (lf 1049465172316979368))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1941613) (lf 6936606350433440595976) (lf 77978150488493595035746308)) (node (lf 10330573011789929414664) (lf 3375457) (lf 8781713131959281877052) (lf 10330573011789929414664)) (node (lf 33538661720085) (lf 900815587817930780) (lf 33538661720085) (lf 33538661720085)) (node (lf 131405666967695) (lf 900825486644019264) (lf 131405666967695) (lf 131405666967695))) (node (node (lf 79790579942186610048679940) (lf 8121147497) (lf 6936741460621285212172) (lf 79790579942186610048679940)) (node (lf 1008911880453030032) (lf 112163272884252) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 67623924949035) (lf 7084360459103108497438) (lf 67623924949035) (lf 67623924949035)) (node (lf 729111) (lf 1004399483054063624) (lf 729111) (lf 729111))) (node (node (lf 43432789811215) (lf 3244301) (lf 7674692292762348781588) (lf 43432789811215)) (node (lf 11342749833) (lf 756683904920027152) (lf 11342749833) (lf 11342749833)) (node (lf 12953559217) (lf 8265006128515753967656) (lf 12953559217) (lf 12953559217)) (node (lf 9224371956932425629850) (lf 1004400583371014164) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 7674566190327676371080) (lf 3424565) (lf 6936768495413189017636) (lf 7674566190327676371080)) (node (lf 131403519221927) (lf 9371657641756916432920) (lf 131403519221927) (lf 131403519221927)) (node (lf 119311039013001) (lf 105565196386356) (lf 119311039013001) (lf 119311039013001)) (node (lf 7315693605) (lf 1062965521677123622) (lf 7315693605) (lf 7315693605)))) (node (node (node (lf 1089541) (lf 13503516619794991923246) (lf 1044923083607834632) (lf 1089541)) (node (lf 7969714099905612644488) (lf 3342697) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12685058197) (lf 1144014369366392860) (lf 12685058197) (lf 12685058197)) (node (lf 53331750395977) (lf 113263120072776) (lf 53331750395977) (lf 53331750395977))) (node (node (lf 110511187435657) (lf 16846332141) (lf 801728704132038670) (lf 110511187435657)) (node (lf 88255274414891845003001860) (lf 12080930868) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 35738222026805) (lf 7379562407478526738462) (lf 35738222026805) (lf 35738222026805)) (node (lf 1826967) (lf 1004384090159480844) (lf 1826967) (lf 1826967))) (node (node (lf 113810124972175) (lf 3375385) (lf 1098968479770247204) (lf 113810124972175)) (node (lf 15772016811) (lf 7600815242275805528080) (lf 15772016811) (lf 15772016811)) (node (lf 46734412128261) (lf 116559507521576) (lf 46734412128261) (lf 46734412128261)) (node (lf 778319) (lf 116010423418930) (lf 778319) (lf 778319))) (node (node (lf 1220629) (lf 3309885) (lf 9003056033251550101540) (lf 1220629)) (node (lf 35737416622121) (lf 7527109335172172431384) (lf 35737416622121) (lf 35737416622121)) (node (lf 15772278987) (lf 7527109351664846848054) (lf 15772278987) (lf 15772278987)) (node (lf 7986815079) (lf 1062972119015325738) (lf 7986815079) (lf 7986815079)))) (node (node (node (lf 11074117765) (lf 8255348851) (lf 6936777487219280986120) (lf 11074117765)) (node (lf 10478164980977407000588) (lf 3375481) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12282388647) (lf 1144019866924613660) (lf 12282388647) (lf 12282388647)) (node (lf 1008921229322191048) (lf 1144026463994839116) (lf 1008921229322191048) (lf 1008921229322191048))) (node (node (lf 80396297311661228071944203) (lf 17114816759) (lf 8707709957593427836942) (lf 80396297311661228071944203)) (node (lf 88859811120682653817520134) (lf 1008913531800387648) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1581245) (lf 9371900839435329765406) (lf 1581245) (lf 1581245)) (node (lf 15101272277) (lf 950340894765252622) (lf 15101272277) (lf 15101272277))) (node (node (lf 26939175854089) (lf 3490079) (lf 801737501433020464) (lf 26939175854089)) (node (lf 11879620749) (lf 819734305072136208) (lf 11879620749) (lf 11879620749)) (node (lf 5302198343) (lf 9371765740242601426990) (lf 5302198343) (lf 5302198343)) (node (lf 876645) (lf 950350791846445092) (lf 876645) (lf 876645))) (node (node (lf 117110136283283) (lf 3408201) (lf 8781695105466144456742) (lf 117110136283283)) (node (lf 12953460881) (lf 7822338305145354944536) (lf 12953460881) (lf 12953460881)) (node (lf 130306155323595) (lf 116560447045686) (lf 130306155323595) (lf 130306155323595)) (node (lf 1908841) (lf 1004410480989077554) (lf 1908841) (lf 1908841)))) (node (node (node (lf 11208302727) (lf 16443662517) (lf 6051198665889813790732) (lf 11208302727)) (node (lf 8191075032088930599054) (lf 79169333723152) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12282306713) (lf 983068) (lf 12282306713) (lf 12282306713)) (node (lf 102762974726248130400632900) (lf 17046683768) (lf 102762974726248130400632900) (lf 102762974726248130400632900))) (node (node (lf 9887580933094851559428) (lf 3285391) (lf 6567779561946705330196) (lf 9887580933094851559428)) (node (lf 57727649128487) (lf 123153356161059) (lf 57727649128487) (lf 57727649128487)) (node (lf 17114292399) (lf 98967321215016) (lf 17114292399) (lf 17114292399)) (node (lf 1007643) (lf 1004417075643023374) (lf 1007643) (lf 1007643))) (node (node (lf 97316511015049) (lf 3244331) (lf 1098981673909780540) (lf 97316511015049)) (node (lf 26941189349415) (lf 116557896908816) (lf 26941189349415) (lf 26941189349415)) (node (lf 57729796874249) (lf 954858786567913518) (lf 57729796874249) (lf 57729796874249)) (node (lf 1990887) (lf 1071972720797663268) (lf 1990887) (lf 1990887))) (node (node (lf 3691175955) (lf 3424597) (lf 8781496952580097933360) (lf 3691175955)) (node (lf 133603213615283) (lf 900806791724777500) (lf 133603213615283) (lf 133603213615283)) (node (lf 8707854109071898132620) (lf 112162668904506) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1925227) (lf 1071972722408276028) (lf 1925227) (lf 1925227))))) (node (node (node (node (lf 1335429) (lf 200118431940684) (lf 6051171642093026263048) (lf 1335429)) (node (lf 1261056275853246472) (lf 3490145) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 11363464594523139899412) (lf 11677319196) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 8781650092566125297862) (lf 113262583201856) (lf 8781650092566125297862) (lf 8781650092566125297862))) (node (node (lf 79791760605869320014209028) (lf 8523833451) (lf 7674692288364302270476) (lf 79791760605869320014209028)) (node (lf 417827) (lf 10940039198) (lf 417827) (lf 417827)) (node (lf 11585104750433446215706) (lf 7379517371482252951582) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 974871) (lf 950373879711924232) (lf 974871) (lf 974871))) (node (node (lf 43432789794823) (lf 3162383) (lf 8560226080294565445652) (lf 43432789794823)) (node (lf 15637815465) (lf 918813493921284112) (lf 15637815465) (lf 15637815465)) (node (lf 12953460897) (lf 7527172394363048755240) (lf 12953460897) (lf 12953460897)) (node (lf 6510321693) (lf 1044957719029415956) (lf 6510321693) (lf 6510321693))) (node (node (lf 7674638256168252833928) (lf 3408183) (lf 6936777502612443775012) (lf 7674638256168252833928)) (node (lf 11745452199) (lf 95667712540696) (lf 11745452199) (lf 11745452199)) (node (lf 7969930299079227113608) (lf 7822338320538517733428) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15906709733) (lf 1098994318696153126) (lf 15906709733) (lf 15906709733)))) (node (node (node (lf 4630585349) (lf 131407411798191) (lf 6936714436824497684488) (lf 4630585349)) (node (lf 1946378251) (lf 3309933) (lf 1946378251) (lf 1946378251)) (node (lf 16443154581) (lf 927843783054671900) (lf 16443154581) (lf 16443154581)) (node (lf 12396644407632502259728) (lf 1008916275747618888) (lf 12396644407632502259728) (lf 12396644407632502259728))) (node (node (lf 7379382255801213173892) (lf 16443613373) (lf 1062937482520002574) (lf 7379382255801213173892)) (node (lf 15369314469) (lf 12215148598) (lf 15369314469) (lf 15369314469)) (node (lf 11658630518499585720348) (lf 8265006123018195828766) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 9076798002143725928598) (lf 1004393985764278284) (lf 9076798002143725928598) (lf 9076798002143725928598))) (node (node (lf 113810124955783) (lf 3490073) (lf 846768000148668454) (lf 113810124955783)) (node (lf 8633913991695749628042) (lf 9371702673355143708688) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 117111747322053) (lf 11275272232) (lf 117111747322053) (lf 117111747322053)) (node (lf 1827023) (lf 116011631378500) (lf 1827023) (lf 1827023))) (node (node (lf 29139004497941) (lf 3440961) (lf 7674638259462424887334) (lf 29139004497941)) (node (lf 11215908654132681310224) (lf 102264782405656) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 42336231399437) (lf 9371783759039157452854) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449927719) (lf 1099000916034355242) (lf 7449927719) (lf 7449927719)))) (node (node (node (lf 13221798021) (lf 16846348531) (lf 8560136001704948105224) (lf 13221798021)) (node (lf 10478164998020038557708) (lf 3506553) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 1499287) (lf 1008918473160097820) (lf 1499287) (lf 1499287)) (node (lf 1008921229322158224) (lf 1008919574282502222) (lf 1008921229322158224) (lf 1008921229322158224))) (node (node (lf 13624254603) (lf 8523817057) (lf 765699907515662356) (lf 13624254603)) (node (lf 100616656707719) (lf 13087801408) (lf 100616656707719) (lf 100616656707719)) (node (lf 12953542815) (lf 139648580960286) (lf 12953542815) (lf 12953542815)) (node (lf 15101272217) (lf 1004392886386851854) (lf 15101272217) (lf 15101272217))) (node (node (lf 44531361882121) (lf 3227941) (lf 1044931881311469616) (lf 44531361882121)) (node (lf 15906250893) (lf 102264245534736) (lf 15906250893) (lf 15906250893)) (node (lf 13490512007) (lf 9371783754641110941742) (lf 13490512007) (lf 13490512007)) (node (lf 942183) (lf 1004399484933111844) (lf 942183) (lf 942183))) (node (node (lf 117110136283269) (lf 3391821) (lf 7674692304856976687146) (lf 117110136283269)) (node (lf 32439284441139) (lf 8265096191712208519192) (lf 32439284441139) (lf 32439284441139)) (node (lf 130305886871693) (lf 9371954895824997842998) (lf 130305886871693) (lf 130305886871693)) (node (lf 13282128667113555558440) (lf 1071972721737187378) (lf 13282128667113555558440) (lf 13282128667113555558440)))) (node (node (node (lf 13355835527) (lf 1103514964915290292) (lf 747685508469276684) (lf 13355835527)) (node (lf 106113677910161) (lf 9664225296) (lf 106113677910161) (lf 106113677910161)) (node (lf 12953395353) (lf 6641584558137745408030) (lf 12953395353) (lf 12953395353)) (node (lf 134704738771141) (lf 950337595827666952) (lf 134704738771141) (lf 134704738771141))) (node (node (lf 9731940491) (lf 3350935) (lf 8560027921910960783380) (lf 9731940491)) (node (lf 57727112224777) (lf 1335416) (lf 57727112224777) (lf 57727112224777)) (node (lf 17114259615) (lf 100066832859176) (lf 17114259615) (lf 17114259615)) (node (lf 1810635) (lf 1062972117136277518) (lf 1810635) (lf 1810635))) (node (node (lf 114910844559503) (lf 3178801) (lf 1071964474192019524) (lf 114910844559503)) (node (lf 61026184060967) (lf 837753097467166744) (lf 61026184060967) (lf 61026184060967)) (node (lf 99135754527527676485861384) (lf 11677925422) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1925315) (lf 950352991003951142) (lf 1925315) (lf 1925315))) (node (node (lf 10268893331) (lf 3359063) (lf 9002947954557074407474) (lf 10268893331)) (node (lf 6863008549520194945170) (lf 86869471903772) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 61028331806795) (lf 8265096210403906191418) (lf 61028331806795) (lf 61028331806795)) (node (lf 7449960491) (lf 1062972120760156228) (lf 7449960491) (lf 7449960491)))))) (node (node (node (node (node (lf 155653) (lf 15906726059) (lf 1099005866588143720) (lf 155653)) (node (lf 12282159251) (lf 3359067) (lf 8560226102284798001212) (lf 12282159251)) (node (lf 1482805) (lf 864783491727163420) (lf 1482805) (lf 1482805)) (node (lf 100949364644900102929465358) (lf 1008908579166224442) (lf 100949364644900102929465358) (lf 100949364644900102929465358))) (node (node (lf 13745036271623) (lf 8523800631) (lf 936836692819181580) (lf 13745036271623)) (node (lf 123708011454617) (lf 1008913529116033048) (lf 123708011454617) (lf 123708011454617)) (node (lf 105565331456152) (lf 7527028273677414498334) (lf 105565331456152) (lf 105565331456152)) (node (lf 8117540287063797563540) (lf 116009215262728) (lf 8117540287063797563540) (lf 8117540287063797563540))) (node (node (lf 13758472325) (lf 3227913) (lf 6567833605142233874452) (lf 13758472325)) (node (lf 11879653543) (lf 17046683715) (lf 11879653543) (lf 11879653543)) (node (lf 1144019870952046750) (lf 8264979106917989695528) (lf 1144019870952046750) (lf 1144019870952046750)) (node (lf 1826971) (lf 122606285127700) (lf 1826971) (lf 1826971))) (node (node (lf 114909770817677) (lf 3326257) (lf 6567788577942053109796) (lf 114909770817677)) (node (lf 61026049777679) (lf 6715326495137909162008) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912455614601) (lf 819754096281436212) (lf 114912455614601) (lf 114912455614601)) (node (lf 1876069) (lf 1004406082137194534) (lf 1876069) (lf 1876069)))) (node (node (node (lf 1597575) (lf 1941733) (lf 720657313366704136) (lf 1597575)) (node (lf 10805780629) (lf 3228003) (lf 10805780629) (lf 10805780629)) (node (lf 12148170917) (lf 98964099989532) (lf 12148170917) (lf 12148170917)) (node (lf 1712209) (lf 954868682172563520) (lf 1712209) (lf 1712209))) (node (node (lf 110511187370119) (lf 2056435) (lf 9002947933666353479692) (lf 110511187370119)) (node (lf 1351717) (lf 1008913530189774888) (lf 1351717) (lf 1351717)) (node (lf 103916399648923) (lf 9371765731446508404766) (lf 103916399648923) (lf 103916399648923)) (node (lf 2023641) (lf 1044957718224109576) (lf 2023641) (lf 2023641))) (node (node (lf 81605370723245044522893318) (lf 3457297) (lf 801730904363253796) (lf 81605370723245044522893318)) (node (lf 32438747488267) (lf 7084261372214724771856) (lf 32438747488267) (lf 32438747488267)) (node (lf 1663171) (lf 8265060171711282511912) (lf 1663171) (lf 1663171)) (node (lf 15101305037) (lf 122606553661476) (lf 15101305037) (lf 15101305037))) (node (node (lf 3422773267) (lf 3391803) (lf 7674692301558441803812) (lf 3422773267)) (node (lf 131403384971407) (lf 810731503863889944) (lf 131403384971407) (lf 131403384971407)) (node (lf 1663051) (lf 123157382692916) (lf 1663051) (lf 1663051)) (node (lf 15906676933) (lf 950367284923760682) (lf 15906676933) (lf 15906676933)))) (node (node (node (lf 4630683653) (lf 1144045712696983758) (lf 7674593206973476683784) (lf 4630683653)) (node (lf 12550660251) (lf 3342703) (lf 12550660251) (lf 12550660251)) (node (lf 1396146124410372118) (lf 900825483422728220) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 123709085573321) (lf 8265096220299510841420) (lf 123709085573321) (lf 123709085573321))) (node (node (lf 1138699) (lf 137455329837244) (lf 6936723447322287325198) (lf 1138699)) (node (lf 1368103) (lf 1008913531397734458) (lf 1368103) (lf 1368103)) (node (lf 12953559227) (lf 7600977379558972555294) (lf 12953559227) (lf 12953559227)) (node (lf 5973385241) (lf 950362884863918092) (lf 5973385241) (lf 5973385241))) (node (node (lf 7600842271574581174410) (lf 3473693) (lf 1071947981517602854) (lf 7600842271574581174410)) (node (lf 12684976293) (lf 95667175669776) (lf 12684976293) (lf 12684976293)) (node (lf 125908377182341) (lf 8264952088618760306734) (lf 125908377182341) (lf 125908377182341)) (node (lf 123709890896033) (lf 127557510103144) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 46732801187861) (lf 3227973) (lf 7674692302657953431590) (lf 46732801187861)) (node (lf 1369129474381381648) (lf 7822284261949826400280) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 59928551661581) (lf 109963377180726) (lf 59928551661581) (lf 59928551661581)) (node (lf 15638257831) (lf 1004410480854859824) (lf 15638257831) (lf 15638257831)))) (node (node (node (lf 1543626759) (lf 66528306159701) (lf 8560226073697495678984) (lf 1543626759)) (node (lf 1288081172555022350) (lf 3359103) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 12282388631) (lf 1008922871206674460) (lf 12282388631) (lf 12282388631)) (node (lf 1745107) (lf 9371954912317672259668) (lf 1745107) (lf 1745107))) (node (node (lf 13624500363) (lf 3162371) (lf 936836693356052500) (lf 13624500363)) (node (lf 8486322021408760414342) (lf 13826023502) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12953444511) (lf 8264925063722461151272) (lf 12953444511) (lf 12953444511)) (node (lf 761931) (lf 1004399483456716814) (lf 761931) (lf 761931))) (node (node (lf 10035389090457605750792) (lf 3211559) (lf 1062947379332612146) (lf 10035389090457605750792)) (node (lf 846773498378748044) (lf 105562780467216) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 1646665) (lf 9371810776238875213870) (lf 1646665) (lf 1646665)) (node (lf 106994141370981130044981282) (lf 950367284521107492) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 954862087049461892) (lf 3408207) (lf 7674728333653995716650) (lf 954862087049461892)) (node (lf 92487031319406406334308386) (lf 1008889887468552216) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 130306960629957) (lf 105565599039546) (lf 130306960629957) (lf 130306960629957)) (node (lf 128108474212521) (lf 1004410481660166204) (lf 128108474212521) (lf 128108474212521))))) (node (node (node (node (lf 548871) (lf 16846250155) (lf 720652915320127496) (lf 548871)) (node (lf 6715326495144419672198) (lf 3490139) (lf 8707908141265799938108) (lf 6715326495144419672198)) (node (lf 29140480991253) (lf 1144006672784883740) (lf 29140480991253) (lf 29140480991253)) (node (lf 114912858300559) (lf 7600959383852160712768) (lf 114912858300559) (lf 114912858300559))) (node (node (lf 40133852274697) (lf 17114783927) (lf 6494001588452941152268) (lf 40133852274697)) (node (lf 1008911880453079192) (lf 83570937323544) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 33539064422427) (lf 756691606870229022) (lf 33539064422427) (lf 33539064422427)) (node (lf 778329) (lf 1004393985495842824) (lf 778329) (lf 778329))) (node (node (lf 43431850270731) (lf 3457291) (lf 6936777493816350752788) (lf 43431850270731)) (node (lf 15637749927) (lf 83572547584016) (lf 15637749927) (lf 15637749927)) (node (lf 4362575921) (lf 7527136365566029725736) (lf 4362575921) (lf 4362575921)) (node (lf 2056395) (lf 1004396185324437524) (lf 2056395) (lf 2056395))) (node (node (lf 114910844559497) (lf 3277107) (lf 9002758795676143108132) (lf 114910844559497)) (node (lf 131403519221931) (lf 8264852997332330070040) (lf 131403519221931) (lf 131403519221931)) (node (lf 128107668906181) (lf 837768494790950964) (lf 128107668906181) (lf 128107668906181)) (node (lf 7047258149) (lf 1004417077253636134) (lf 7047258149) (lf 7047258149)))) (node (node (node (lf 1335443) (lf 69826438291535) (lf 792721504474628104) (lf 1335443)) (node (lf 119307817394313) (lf 3211625) (lf 119307817394313) (lf 119307817394313)) (node (lf 134702322573477) (lf 1008906378532012060) (lf 134702322573477) (lf 134702322573477)) (node (lf 53331750412361) (lf 139650862661696) (lf 53331750412361) (lf 53331750412361))) (node (node (lf 92919001325701) (lf 17114816747) (lf 747685508603494414) (lf 92919001325701)) (node (lf 10773132748219717271556) (lf 11678277678) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 16845856939) (lf 8264979101420431556638) (lf 16845856939) (lf 16845856939)) (node (lf 1728663) (lf 1098994316682887176) (lf 1728663) (lf 1728663))) (node (node (lf 87420906365063) (lf 3227925) (lf 1044925284241702948) (lf 87420906365063)) (node (lf 10994736881380117200906) (lf 6862945479326081286160) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 42336097181701) (lf 8265069178910537269288) (lf 42336097181701) (lf 42336097181701)) (node (lf 1810637) (lf 116009886548010) (lf 1810637) (lf 1810637))) (node (node (lf 12013723795) (lf 3178813) (lf 9002857874867945439268) (lf 12013723795)) (node (lf 16040452239) (lf 819738703118647320) (lf 16040452239) (lf 16040452239)) (node (lf 13893214411) (lf 139650057355316) (lf 13893214411) (lf 13893214411)) (node (lf 15369543845) (lf 1044951123436044330) (lf 15369543845) (lf 15369543845)))) (node (node (node (lf 11074084997) (lf 1144045712428351662) (lf 6936768480020026228744) (lf 11074084997)) (node (lf 33537050976269) (lf 3277173) (lf 33537050976269) (lf 33537050976269)) (node (lf 1396180759362191382) (lf 1008911876090232860) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 114912724066449) (lf 1008918474770874444) (lf 114912724066449) (lf 114912724066449))) (node (node (lf 2885804043) (lf 2089087) (lf 7231970431693979353102) (lf 2885804043)) (node (lf 88858040197222780681601030) (lf 102265521111098) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1548475) (lf 113260301500446) (lf 1548475) (lf 1548475)) (node (lf 8120901705) (lf 1062972117002059788) (lf 8120901705) (lf 8120901705))) (node (node (lf 9346855575561) (lf 3408159) (lf 882798996190953514) (lf 9346855575561)) (node (lf 15906349227) (lf 9371756716550672252944) (lf 15906349227) (lf 15906349227)) (node (lf 8412670170696942895236) (lf 8264961095818015064110) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1013431976714698912) (lf 130852622024787) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 83418980840616371656237060) (lf 3211591) (lf 9002857875967457067046) (lf 83418980840616371656237060)) (node (lf 97318524493969) (lf 7822320290746845429784) (lf 97318524493969) (lf 97318524493969)) (node (lf 100344827939109294114947084) (lf 918834387595395126) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16577781927) (lf 1099000916437008432) (lf 16577781927) (lf 16577781927)))) (node (node (node (lf 79187223900077411688054791) (lf 13724918087124272316468) (lf 720654015100207116) (lf 79187223900077411688054791)) (node (lf 10805829775) (lf 3506559) (lf 10805829775) (lf 10805829775)) (node (lf 12282405017) (lf 15033171996) (lf 12282405017) (lf 12282405017)) (node (lf 1744981) (lf 15033368672) (lf 1744981) (lf 1744981))) (node (node (lf 42333143932939) (lf 3227907) (lf 1098966279941685268) (lf 42333143932939)) (node (lf 22542605918217) (lf 15033720928) (lf 22542605918217) (lf 22542605918217)) (node (lf 12550856863) (lf 7379508369780556333096) (lf 12550856863) (lf 12550856863)) (node (lf 679963) (lf 950367283044712462) (lf 679963) (lf 679963))) (node (node (lf 97316511015053) (lf 3326247) (lf 1044938478381236284) (lf 97316511015053)) (node (lf 1062952877562298508) (lf 109960827043856) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 57729796874309) (lf 113261375242286) (lf 57729796874309) (lf 57729796874309)) (node (lf 1876163) (lf 1044957720103157796) (lf 1876163) (lf 1876163))) (node (node (lf 2080579607) (lf 3293521) (lf 7674692308155511570480) (lf 2080579607)) (node (lf 102816619602099) (lf 1143997876692516888) (lf 102816619602099) (lf 102816619602099)) (node (lf 8707854109071898132676) (lf 900822188109135930) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1049465172316979368) (lf 1044957721713770556) (lf 1049465172316979368) (lf 1049465172316979368))))) (node (node (node (node (lf 1106053) (lf 200118431989860) (lf 7674476113383164837896) (lf 1106053)) (node (lf 1261056275853262868) (lf 3408225) (lf 9003074060844199149628) (lf 1261056275853262868)) (node (lf 64325524299813) (lf 918829986595848220) (lf 64325524299813) (lf 64325524299813)) (node (lf 131405532717255) (lf 7600977398250670227520) (lf 131405532717255) (lf 131405532717255))) (node (node (lf 79791760605864921497911300) (lf 8121131113) (lf 6936768482219049484300) (lf 79791760605864921497911300)) (node (lf 303139) (lf 123158389325852) (lf 303139) (lf 303139)) (node (lf 11584825526706189451290) (lf 8264952079822667284510) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 680007) (lf 950357387037261832) (lf 680007) (lf 680007))) (node (node (lf 43433863553039) (lf 3260685) (lf 8560136008302017871892) (lf 43433863553039)) (node (lf 15637749925) (lf 783705503086903312) (lf 15637749925) (lf 15637749925)) (node (lf 1581233) (lf 105564391079976) (lf 1581233) (lf 1581233)) (node (lf 1810525) (lf 950362885400789012) (lf 1810525) (lf 1810525))) (node (node (lf 7674638247921714299016) (lf 3506485) (lf 7674638258362913259556) (lf 7674638247921714299016)) (node (lf 11879702671) (lf 6862945483724127797272) (lf 11879702671) (lf 11879702671)) (node (lf 128107132035209) (lf 9371810779537410097204) (lf 128107132035209) (lf 128107132035209)) (node (lf 7852564549) (lf 1062972118746890278) (lf 7852564549) (lf 7852564549)))) (node (node (node (lf 872488965) (lf 13503584176538449985582) (lf 6125057697579801018376) (lf 872488965)) (node (lf 1269787) (lf 3178861) (lf 1269787) (lf 1269787)) (node (lf 16443220149) (lf 864793387331960860) (lf 16443220149) (lf 16443220149)) (node (lf 44535388905489) (lf 927851482454802504) (lf 44535388905489) (lf 44535388905489))) (node (node (lf 110512261177481) (lf 16846332093) (lf 846764700405825550) (lf 110512261177481)) (node (lf 10773348927598900822020) (lf 13087703092) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 35738222026781) (lf 7527136360068471586846) (lf 35738222026781) (lf 35738222026781)) (node (lf 2023623) (lf 116009215295500) (lf 2023623) (lf 2023623))) (node (node (lf 113811198713999) (lf 3408153) (lf 765703206855852070) (lf 113811198713999)) (node (lf 12550758539) (lf 8264898028930557345808) (lf 12550758539) (lf 12550758539)) (node (lf 97926681079912863791333380) (lf 123156577386536) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1040479) (lf 122607493185586) (lf 1040479) (lf 1040479))) (node (node (lf 15944596496403) (lf 3350935) (lf 6936741474914936373286) (lf 15944596496403)) (node (lf 26941189333009) (lf 7600896311467144855576) (lf 26941189333009) (lf 26941189333009)) (node (lf 13893197963) (lf 8264979114614571089974) (lf 13893197963) (lf 13893197963)) (node (lf 7047274567) (lf 1071972721200316458) (lf 7047274567) (lf 7047274567)))) (node (node (node (lf 13221601413) (lf 7852679219) (lf 7674647250169005228040) (lf 13221601413)) (node (lf 10478164998020038606868) (lf 3408249) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12282388631) (lf 13422362652) (lf 12282388631) (lf 12282388631)) (node (lf 8265082710607389065360) (lf 116562057658446) (lf 8265082710607389065360) (lf 8265082710607389065360))) (node (node (lf 9597722763) (lf 17114816751) (lf 8781496933888400261134) (lf 9597722763)) (node (lf 88859811120685952352403462) (lf 12885426211) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1548469) (lf 123155906297886) (lf 1548469) (lf 1548469)) (node (lf 14564368585) (lf 116009215311886) (lf 14564368585) (lf 14564368585))) (node (node (lf 44531361898505) (lf 3522847) (lf 846773497706807344) (lf 44531361898505)) (node (lf 15906250917) (lf 9371765723749927010320) (lf 15906250917) (lf 15906250917)) (node (lf 98531217785703672605851654) (lf 8264979110216524578862) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 942181) (lf 1004393987374891044) (lf 942181) (lf 942181))) (node (node (lf 99516071190661) (lf 3424585) (lf 9003056034351061729318) (lf 99516071190661)) (node (lf 106114751733905) (lf 112160387203096) (lf 106114751733905) (lf 106114751733905)) (node (lf 114912724082829) (lf 954863184614424630) (lf 114912724082829) (lf 114912724082829)) (node (lf 66527500738633) (lf 950373882530496562) (lf 66527500738633) (lf 66527500738633)))) (node (node (node (lf 13355786375) (lf 16443547861) (lf 7231790286609372577804) (lf 13355786375)) (node (lf 88521357598865) (lf 864780748316999696) (lf 88521357598865) (lf 88521357598865)) (node (lf 12953493673) (lf 17046683676) (lf 12953493673) (lf 12953493673)) (node (lf 102762089264516544363790356) (lf 116009483362340) (lf 102762089264516544363790356) (lf 102762089264516544363790356))) (node (node (lf 9887797105876965343236) (lf 3293443) (lf 6936714443421567451156) (lf 9887797105876965343236)) (node (lf 57727112241161) (lf 123153356161091) (lf 57727112241161) (lf 57727112241161)) (node (lf 17114292383) (lf 810740299956912168) (lf 17114292383) (lf 17114292383)) (node (lf 104576584825608356753915930) (lf 1044951121556996110) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 114908697059465) (lf 3260715) (lf 936856485370658884) (lf 114908697059465)) (node (lf 26941189349391) (lf 123154966773776) (lf 26941189349391) (lf 26941189349391)) (node (lf 99135754527527676485877828) (lf 9371900848231422787630) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1892547) (lf 1071979317867429924) (lf 1892547) (lf 1892547))) (node (node (lf 2080563207) (lf 3473749) (lf 9002857881465015205936) (lf 2080563207)) (node (lf 133602810945683) (lf 954849988058529820) (lf 133602810945683) (lf 133602810945683)) (node (lf 8707854107422429315212) (lf 918836586618650682) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449976939) (lf 1071979319478042684) (lf 7449976939) (lf 7449976939))))) (node (node (node (node (lf 1597573) (lf 15906726093) (lf 6124958618387998687240) (lf 1597573)) (node (lf 10268893333) (lf 3514795) (lf 10268893333) (lf 10268893333)) (node (lf 11363716799950764785700) (lf 95665565057052) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 8191291231262545068174) (lf 927847084408291392) (lf 8191291231262545068174) (lf 8191291231262545068174))) (node (node (lf 84122371432583) (lf 8523833403) (lf 8560136003903971360780) (lf 84122371432583)) (node (lf 1351843) (lf 13087522846) (lf 1351843) (lf 1351843)) (node (lf 12685107379) (lf 7822239229252087496734) (lf 12685107379) (lf 12685107379)) (node (lf 103367511432038938879508502) (lf 936823495659749384) (lf 103367511432038938879508502) (lf 103367511432038938879508502))) (node (node (lf 43433863667727) (lf 3293455) (lf 9002947938064399990804) (lf 43433863667727)) (node (lf 128104984289417) (lf 9663905808) (lf 128104984289417) (lf 128104984289417)) (node (lf 565315) (lf 7600959370658021179432) (lf 565315) (lf 565315)) (node (lf 6241820749) (lf 1062972117538930708) (lf 6241820749) (lf 6241820749))) (node (node (lf 1204243) (lf 3424567) (lf 7674647265562168016932) (lf 1204243)) (node (lf 96218744414351) (lf 6862999526919656341528) (lf 96218744414351) (lf 96218744414351)) (node (lf 8560226109437932765320) (lf 112162266251316) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16443580645) (lf 950356289807319082) (lf 16443580645) (lf 16443580645)))) (node (node (node (lf 1409392645) (lf 140203773452495) (lf 7674584199774221926408) (lf 1409392645)) (node (lf 3959660571) (lf 3342701) (lf 3959660571) (lf 3959660571)) (node (lf 134702859460773) (lf 1008908577555300380) (lf 134702859460773) (lf 134702859460773)) (node (lf 12396644407632368042000) (lf 13422755912) (lf 12396644407632368042000) (lf 12396644407632368042000))) (node (node (lf 7379454313395251101828) (lf 16443482301) (lf 1071944681774759950) (lf 7379454313395251101828)) (node (lf 12148056197) (lf 12214362166) (lf 12148056197) (lf 12148056197)) (node (lf 1423172670715281460) (lf 105563719991326) (lf 1423172670715281460) (lf 1423172670715281460)) (node (lf 1777753) (lf 950352989259120652) (lf 1777753) (lf 1777753))) (node (node (lf 113811198828687) (lf 3522841) (lf 882796797167697958) (lf 113811198828687)) (node (lf 11879669925) (lf 6641611572038928285712) (lf 11879669925) (lf 11879669925)) (node (lf 125907840344261) (lf 139649252048936) (lf 125907840344261) (lf 125907840344261)) (node (lf 2089183) (lf 122608701145156) (lf 2089183) (lf 2089183))) (node (node (lf 46731190542357) (lf 3506497) (lf 8560081975002093977638) (lf 46731190542357)) (node (lf 1369129474381430824) (lf 837753101628162072) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 59928820162629) (lf 7379562420672666271798) (lf 59928820162629) (lf 59928820162629)) (node (lf 6912794663) (lf 1004400585250062384) (lf 6912794663) (lf 6912794663)))) (node (node (node (lf 7231862348606289805445) (lf 16577880243) (lf 8707709954294892953608) (lf 7231862348606289805445)) (node (lf 1302559) (lf 3539321) (lf 1302559) (lf 1302559)) (node (lf 2023607) (lf 13690830876) (lf 2023607) (lf 2023607)) (node (lf 1008921229187940496) (lf 13825409102) (lf 1008921229187940496) (lf 1008921229187940496))) (node (node (lf 10403045515) (lf 8523817025) (lf 792721505279934484) (lf 10403045515)) (node (lf 127005338427527) (lf 13423108168) (lf 127005338427527) (lf 127005338427527)) (node (lf 17114341563) (lf 1144001175227400222) (lf 17114341563) (lf 17114341563)) (node (lf 14564270233) (lf 950350790370050062) (lf 14564270233) (lf 14564270233))) (node (node (lf 44533509398541) (lf 3260709) (lf 1071953479075741744) (lf 44533509398541)) (node (lf 12684927117) (lf 837748703581650960) (lf 12684927117) (lf 12684927117)) (node (lf 15503843527) (lf 7600923345159537033262) (lf 15503843527) (lf 15503843527)) (node (lf 843843) (lf 950357388916310052) (lf 843843) (lf 843843))) (node (node (lf 810731505810817156) (lf 3440973) (lf 8560136020396645777450) (lf 810731505810817156)) (node (lf 63225610018867) (lf 116558433779736) (lf 63225610018867) (lf 63225610018867)) (node (lf 130306155323589) (lf 12214796342) (lf 130306155323589) (lf 130306155323589)) (node (lf 108807751456828358694338600) (lf 1071979318806954034) (lf 108807751456828358694338600) (lf 108807751456828358694338600)))) (node (node (node (lf 11208417415) (lf 2023543) (lf 792721504743063564) (lf 11208417415)) (node (lf 123705863954577) (lf 13087408144) (lf 123705863954577) (lf 123705863954577)) (node (lf 864791196094234776) (lf 6715371534432717832222) (lf 864791196094234776) (lf 864791196094234776)) (node (lf 134704738771093) (lf 1004380791356112904) (lf 134704738771093) (lf 134704738771093))) (node (node (lf 112709673787531) (lf 3547567) (lf 9002749779680795328532) (lf 112709673787531)) (node (lf 57727649128457) (lf 983107) (lf 57727649128457) (lf 57727649128457)) (node (lf 17114194079) (lf 9371765736944066543656) (lf 17114194079) (lf 17114194079)) (node (lf 2056413) (lf 1071972719321268238) (lf 2056413) (lf 2056413))) (node (node (lf 88520417976457) (lf 3211569) (lf 1098986071956291652) (lf 88520417976457)) (node (lf 61026184060943) (lf 864774695634042904) (lf 61026184060943) (lf 61026184060943)) (node (lf 114912455614661) (lf 139649654702126) (lf 114912455614661) (lf 114912455614661)) (node (lf 1925283) (lf 1004396186532397094) (lf 1925283) (lf 1925283))) (node (node (lf 10671562903) (lf 3408215) (lf 7674728343549600366652) (lf 10671562903)) (node (lf 8929061901273753084066) (lf 1144001175226662940) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 61028331806735) (lf 116560715481146) (lf 61028331806735) (lf 61028331806735)) (node (lf 7181262891) (lf 1099000917779185732) (lf 7181262891) (lf 7181262891)))))) (node (node (node (node (node (lf 548869) (lf 16846282987) (lf 1099005867393450088) (lf 548869)) (node (lf 10671546503) (lf 3391835) (lf 8707800054874742849596) (lf 10671546503)) (node (lf 33538661834789) (lf 1008898681950502940) (lf 33538661834789) (lf 33538661834789)) (node (lf 100949364644900102929432590) (lf 12483231802) (lf 100949364644900102929432590) (lf 100949364644900102929432590))) (node (node (lf 40133315338247) (lf 17114783987) (lf 1098966279404814348) (lf 40133315338247)) (node (lf 123708011454609) (lf 10939990040) (lf 123708011454609) (lf 123708011454609)) (node (lf 105565197238424) (lf 7600815249972386922526) (lf 105565197238424) (lf 105565197238424)) (node (lf 9003002018649834406036) (lf 950349690455752712) (lf 9003002018649834406036) (lf 9003002018649834406036))) (node (node (lf 918813498284261508) (lf 3260681) (lf 6936768486617095995412) (lf 918813498284261508)) (node (lf 97318121824393) (lf 17047249022) (lf 97318121824393) (lf 97318121824393)) (node (lf 1144019870683611294) (lf 102265856147496) (lf 1144019870683611294) (lf 1144019870683611294)) (node (lf 1728715) (lf 950349691261059092) (lf 1728715) (lf 1728715))) (node (node (lf 114910844559501) (lf 3162419) (lf 6936723459416915230756) (lf 114910844559501)) (node (lf 97318524510375) (lf 6862900447727854010392) (lf 97318524510375) (lf 97318524510375)) (node (lf 128106595147913) (lf 7527109350565335220276) (lf 128106595147913) (lf 128106595147913)) (node (lf 7315726437) (lf 950367284655325222) (lf 7315726437) (lf 7315726437)))) (node (node (node (lf 1204363) (lf 1941709) (lf 6936642379230459625480) (lf 1204363)) (node (lf 10268876937) (lf 3309923) (lf 10268876937) (lf 10268876937)) (node (lf 12148170901) (lf 1144013269854748700) (lf 12148170901) (lf 12148170901)) (node (lf 44535523156041) (lf 123158187999296) (lf 44535523156041) (lf 44535523156041))) (node (node (lf 110512261111943) (lf 2056427) (lf 720657313769357326) (lf 110512261111943)) (node (lf 29139809902597) (lf 11275624488) (lf 29139809902597) (lf 29139809902597)) (node (lf 138001394393267) (lf 7084387480700872769566) (lf 138001394393267) (lf 138001394393267)) (node (lf 1777815) (lf 1062972116733624328) (lf 1777815) (lf 1777815))) (node (node (lf 87420906365067) (lf 3522833) (lf 846766900637040676) (lf 87420906365067)) (node (lf 10994520702000933650442) (lf 86871082516496) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1613893) (lf 112161460944936) (lf 1613893) (lf 1613893)) (node (lf 1843421) (lf 116009618112550) (lf 1843421) (lf 1843421))) (node (node (lf 10403094675) (lf 3440955) (lf 8560136017098110894116) (lf 10403094675)) (node (lf 11745419407) (lf 6863008534118911098904) (lf 11745419407) (lf 11745419407)) (node (lf 5302231115) (lf 1008905280631341108) (lf 5302231115) (lf 5302231115)) (node (lf 15906676901) (lf 1004410480452206634) (lf 15906676901) (lf 15906676901)))) (node (node (node (lf 4630814725) (lf 1144045712696983726) (lf 8560036922513145774088) (lf 4630814725)) (node (lf 12550627475) (lf 3482023) (lf 12550627475) (lf 12550627475)) (node (lf 1396180759362289702) (lf 918839882200645660) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 114912858284177) (lf 116561923440716) (lf 114912858284177) (lf 114912858284177))) (node (node (lf 1006739467) (lf 137454792966332) (lf 8781397854696597929998) (lf 1006739467)) (node (lf 30239724216359) (lf 12482723875) (lf 30239724216359) (lf 30239724216359)) (node (lf 12953559227) (lf 8265060166213724373022) (lf 12953559227) (lf 12953559227)) (node (lf 6510288969) (lf 1004406080392364044) (lf 6510288969) (lf 6510288969))) (node (node (lf 7600842271574581174406) (lf 3490077) (lf 1098969579281874982) (lf 7600842271574581174406)) (node (lf 11476967565) (lf 6862999522521609830416) (lf 11476967565) (lf 11476967565)) (node (lf 8412670172896167502018) (lf 98967723868206) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1013431976714764496) (lf 127558315409512) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 83417800140907063963435012) (lf 3260741) (lf 8560136018197622521894) (lf 83417800140907063963435012)) (node (lf 11879702697) (lf 8265006119719660945432) (lf 11879702697) (lf 11879702697)) (node (lf 100344827939109294114947140) (lf 900819989085880374) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16577847527) (lf 1044957720908464176) (lf 16577847527) (lf 16577847527)))) (node (node (node (lf 2617368583) (lf 64329148440629) (lf 8707800026287440527368) (lf 2617368583)) (node (lf 88521357615247) (lf 3383707) (lf 88521357615247) (lf 88521357615247)) (node (lf 12282290327) (lf 14227767324) (lf 12282290327) (lf 12282290327)) (node (lf 1728707) (lf 14228062292) (lf 1728707) (lf 1728707))) (node (node (lf 7453250302387237781643) (lf 3187075) (lf 1044923084413141012) (lf 7453250302387237781643)) (node (lf 8486322024707295297670) (lf 1008922877850550356) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 17114341551) (lf 95668786282536) (lf 17114341551) (lf 17114341551)) (node (lf 1007709) (lf 950357387439915022) (lf 1007709) (lf 1007709))) (node (node (lf 10035389090457605734408) (lf 3227943) (lf 1098976176351641650) (lf 10035389090457605734408)) (node (lf 1062952877965000868) (lf 864770301345923088) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 57729259987013) (lf 109962840309806) (lf 57729259987013) (lf 57729259987013)) (node (lf 1892581) (lf 950373881590972452) (lf 1892581) (lf 1892581))) (node (node (lf 954862087250813060) (lf 3440975) (lf 6936777509209513541680) (lf 954862087250813060)) (node (lf 92487031301390908245950482) (lf 9371954879332323426328) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 121509793800333) (lf 864793391090106426) (lf 121509793800333) (lf 121509793800333)) (node (lf 128108541542600) (lf 950373883201585212) (lf 128108541542600) (lf 128108541542600))))) (node (node (node (node (lf 155659) (lf 15772246187) (lf 6124949611188743929864) (lf 155659)) (node (lf 1253401) (lf 3539291) (lf 8781695117560772362300) (lf 1253401)) (node (lf 64324987412517) (lf 810743593928343580) (lf 64324987412517) (lf 64324987412517)) (node (lf 131405666967751) (lf 8265042170506912530496) (lf 131405666967751) (lf 131405666967751))) (node (node (lf 40134926016521) (lf 16577781943) (lf 6936723446222775697420) (lf 40134926016521)) (node (lf 1008911880453079184) (lf 105564055535644) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 67624059232299) (lf 7084333437505344225310) (lf 67624059232299) (lf 67624059232299)) (node (lf 729159) (lf 950352988990685192) (lf 729159) (lf 729159))) (node (node (lf 25839664226311) (lf 3178765) (lf 7674647256766074994708) (lf 25839664226311)) (node (lf 128104447402121) (lf 684626316250775568) (lf 128104447402121) (lf 128104447402121)) (node (lf 175926223011888) (lf 7600923341861002149928) (lf 175926223011888) (lf 175926223011888)) (node (lf 1663131) (lf 1004399483859370004) (lf 1663131) (lf 1663131))) (node (node (lf 114910844690577) (lf 3309875) (lf 6936741473815424745508) (lf 114910844690577)) (node (lf 11879702695) (lf 86871619387416) (lf 11879702695) (lf 11879702695)) (node (lf 128106595131529) (lf 7379562419573154644020) (lf 128106595131529) (lf 128106595131529)) (node (lf 7852630117) (lf 1044951123167608870) (lf 7852630117) (lf 7852630117)))) (node (node (node (lf 1597587) (lf 69826438094895) (lf 846764700003172360) (lf 1597587)) (node (lf 14563942553) (lf 3228009) (lf 14563942553) (lf 14563942553)) (node (lf 134702322573461) (lf 12214255644) (lf 134702322573461) (lf 134702322573461)) (node (lf 44535523123217) (lf 112163608428616) (lf 44535523123217) (lf 44535523123217))) (node (node (lf 110512261111941) (lf 17114816699) (lf 765699907113009166) (lf 110512261111941)) (node (lf 10773348927599102173218) (lf 13087653934) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 9224218816401005428890) (lf 102265185058846) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1827015) (lf 1099000913752653832) (lf 1827015) (lf 1827015))) (node (node (lf 96216999387271) (lf 3277077) (lf 1062939682751217700) (lf 96216999387271)) (node (lf 12550791339) (lf 7379454313390888255504) (lf 12550791339) (lf 12550791339)) (node (lf 46734143692805) (lf 113260972589096) (lf 46734143692805) (lf 46734143692805)) (node (lf 1826911) (lf 122606956314666) (lf 1826911) (lf 1826911))) (node (node (lf 12013756563) (lf 3244349) (lf 8560226089090658467876) (lf 12013756563)) (node (lf 8781442908838841073806) (lf 9371765728147973521432) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 15772262603) (lf 1144013269855305780) (lf 15772262603) (lf 15772262603)) (node (lf 1892455) (lf 1044957720505810986) (lf 1892455) (lf 1892455)))) (node (node (node (lf 13221568645) (lf 9372022478413690945710) (lf 7674638242969750470664) (lf 13221568645)) (node (lf 51129237020685) (lf 3309941) (lf 51129237020685) (lf 51129237020685)) (node (lf 11437512780695877238806) (lf 12885426204) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 123709085556881) (lf 13691191372) (lf 123709085556881) (lf 123709085556881))) (node (node (lf 2885902347) (lf 8523833455) (lf 7674692289463813898254) (lf 2885902347)) (node (lf 88859811120685952419553314) (lf 1144021520219095098) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 12953559221) (lf 8265096195010743402526) (lf 12953559221) (lf 12953559221)) (node (lf 5973286937) (lf 1071979316256817164) (lf 5973286937) (lf 5973286937))) (node (node (lf 26939175854093) (lf 3440927) (lf 1071950180540858410) (lf 26939175854093)) (node (lf 15906201741) (lf 7084369458605781860368) (lf 15906201741) (lf 15906201741)) (node (lf 8412670172895966150788) (lf 100067235512366) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1013431976446263456) (lf 130856044986478) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 99516071190675) (lf 3293511) (lf 8781532975879558823974) (lf 99516071190675)) (node (lf 12953460905) (lf 109961363914776) (lf 12953460905) (lf 12953460905)) (node (lf 100344827939109294114897932) (lf 113261912113206) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15503777959) (lf 950362887414054962) (lf 15503777959) (lf 15503777959)))) (node (node (node (lf 9597689991) (lf 13724904574675183108148) (lf 6936615359831718608908) (lf 9597689991)) (node (lf 10671579279) (lf 3539327) (lf 10671579279) (lf 10671579279)) (node (lf 12953510057) (lf 123153356161052) (lf 12953510057) (lf 12953510057)) (node (lf 64327672045589) (lf 139653010145376) (lf 64327672045589) (lf 64327672045589))) (node (node (lf 15944059559941) (lf 3252619) (lf 6125057704176870785044) (lf 15944059559941)) (node (lf 57727112241189) (lf 15033172035) (lf 57727112241189) (lf 57727112241189)) (node (lf 17114292407) (lf 7822230227550390878248) (lf 17114292407) (lf 17114292407)) (node (lf 1007691) (lf 1004410478573158414) (lf 1007691) (lf 1007691))) (node (node (lf 114908697059469) (lf 3162411) (lf 1062952876890751036) (lf 114908697059469)) (node (lf 1062952877964951692) (lf 112159850332176) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 44535120437257) (lf 8265096203806836424750) (lf 44535120437257) (lf 44535120437257)) (node (lf 1876131) (lf 1062965521542905892) (lf 1876131) (lf 1876131))) (node (node (lf 1677910023) (lf 3375445) (lf 8560136023695180660784) (lf 1677910023)) (node (lf 133602945179827) (lf 756691601501437980) (lf 133602945179827) (lf 133602945179827)) (node (lf 8117504253868195217548) (lf 9371846811632964010042) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 128108541313192) (lf 1062965523153518652) (lf 128108541313192) (lf 128108541313192))))) (node (node (node (node (lf 1138821) (lf 1639370194860933196) (lf 8559919828922833928200) (lf 1138821)) (node (lf 10330573011789929414664) (lf 3440993) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 64325524299797) (lf 954858784151683100) (lf 64325524299797) (lf 64325524299797)) (node (lf 131405532717199) (lf 112163071557696) (lf 131405532717199) (lf 131405532717199))) (node (node (lf 79791760605869319544422404) (lf 13872496543863466164312) (lf 8560081960708442816524) (lf 79791760605869319544422404)) (node (lf 319523) (lf 1335324) (lf 319523) (lf 319523)) (node (lf 11585104750433446281258) (lf 98966650126366) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 974919) (lf 950362884595482632) (lf 974919) (lf 974919))) (node (node (lf 25840603750411) (lf 3293453) (lf 9002857866071852417044) (lf 25840603750411)) (node (lf 128104447385737) (lf 837748699420655632) (lf 128104447385737) (lf 128104447385737)) (node (lf 1581217) (lf 864783495485456424) (lf 1581217) (lf 1581217)) (node (lf 6510321749) (lf 1004410478975811604) (lf 6510321749) (lf 6510321749))) (node (node (lf 7674638256168252850316) (lf 3522869) (lf 8560081973902582349860) (lf 7674638256168252850316)) (node (lf 16040468655) (lf 8264898033328603856920) (lf 16040468655) (lf 16040468655)) (node (lf 128107668906121) (lf 109963242962996) (lf 128107668906121) (lf 128107668906121)) (node (lf 7852564517) (lf 1071972720931880998) (lf 7852564517) (lf 7852564517)))) (node (node (node (lf 1409359877) (lf 140203773485263) (lf 6272631650169745866760) (lf 1409359877)) (node (lf 2080612379) (lf 3195245) (lf 2080612379) (lf 2080612379)) (node (lf 12148056213) (lf 900822184887795740) (lf 12148056213) (lf 12148056213)) (node (lf 53331750395921) (lf 116561655005256) (lf 53331750395921) (lf 53331750395921))) (node (node (lf 110512261243017) (lf 16846266557) (lf 882793497424855054) (lf 110512261243017)) (node (lf 12148088997) (lf 1008913531129298998) (lf 12148088997) (lf 12148088997)) (node (lf 33539064504349) (lf 7600923336363444011038) (lf 33539064504349) (lf 33539064504349)) (node (lf 1630359) (lf 122606285062156) (lf 1630359) (lf 1630359))) (node (node (lf 96217938911371) (lf 3424537) (lf 792724804620124198) (lf 96217938911371)) (node (lf 15772115115) (lf 92368640737296) (lf 15772115115) (lf 15772115115)) (node (lf 97926681115941660810297348) (lf 1008898683561574440) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 778271) (lf 116011094507580) (lf 778271) (lf 778271))) (node (node (lf 29139004465171) (lf 3375425) (lf 8560054953404329705510) (lf 29139004465171)) (node (lf 35737416622097) (lf 7822257240352062128152) (lf 35737416622097) (lf 35737416622097)) (node (lf 8634004080183119200394) (lf 102266795671606) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7047274535) (lf 1071979318270083114) (lf 7047274535) (lf 7047274535)))) (node (node (node (lf 11074183301) (lf 16577896691) (lf 7231970428395444469768) (lf 11074183301)) (node (lf 10478164998020038606860) (lf 3424633) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 16577388723) (lf 109959216431132) (lf 16577388723) (lf 16577388723)) (node (lf 941365585509941392) (lf 954876378753957966) (lf 941365585509941392) (lf 941365585509941392))) (node (node (lf 10403029131) (lf 17114783983) (lf 738678309751390228) (lf 10403029131)) (node (lf 96218610196615) (lf 12886237248) (lf 96218610196615) (lf 96218610196615)) (node (lf 12953542839) (lf 1008893186003435550) (lf 12953542839) (lf 12953542839)) (node (lf 14564368537) (lf 122606285078542) (lf 14564368537) (lf 14564368537))) (node (node (lf 44533509398543) (lf 3178789) (lf 882802294725836848) (lf 44533509398543)) (node (lf 12685025421) (lf 7084387473004291375120) (lf 12685025421) (lf 12685025421)) (node (lf 13893181639) (lf 102266258800686) (lf 13893181639) (lf 13893181639)) (node (lf 827459) (lf 950352990869733412) (lf 827459) (lf 827459))) (node (node (lf 117108257235077) (lf 3457353) (lf 6936768498711723900970) (lf 117108257235077)) (node (lf 864788446912512144) (lf 918817894920978456) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 130305886871749) (lf 123157516910646) (lf 130305886871749) (lf 130305886871749)) (node (lf 66527500509225) (lf 1044951123972915250) (lf 66527500509225) (lf 66527500509225)))) (node (node (node (lf 10134610055) (lf 16443547829) (lf 7674512144379207122956) (lf 10134610055)) (node (lf 106113677910169) (lf 9663963152) (lf 106113677910169) (lf 106113677910169)) (node (lf 12953493657) (lf 139646433427484) (lf 12953493657) (lf 12953493657)) (node (lf 102762974726248130400632852) (lf 116009886015530) (lf 102762974726248130400632852) (lf 102762974726248130400632852))) (node (node (lf 9887797112474035109892) (lf 3318163) (lf 7231862348601457147924) (lf 9887797112474035109892)) (node (lf 26940786647049) (lf 1144037463741677664) (lf 26940786647049) (lf 26940786647049)) (node (lf 12282355871) (lf 6863008542915004121128) (lf 12282355871) (lf 12282355871)) (node (lf 1827037) (lf 1044957718626762766) (lf 1827037) (lf 1827037))) (node (node (lf 97317584773263) (lf 3309867) (lf 1044942876427747396) (lf 97317584773263)) (node (lf 61026184060971) (lf 9664659472) (lf 61026184060971) (lf 61026184060971)) (node (lf 99135164195684672269221896) (lf 123156980039726) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1892515) (lf 1098994318561935396) (lf 1892515) (lf 1892515))) (node (node (lf 3691241495) (lf 3490133) (lf 8560226095687728234544) (lf 3691241495)) (node (lf 133603213631667) (lf 1008893184392282140) (lf 133603213631667) (lf 133603213631667)) (node (lf 8707854109071898083468) (lf 113262180548666) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7315742763) (lf 1098994320172548156) (lf 7315742763) (lf 7315742763))))) (node (node (node (node (lf 1138823) (lf 1941739) (lf 6936615357632695353352) (lf 1138823)) (node (lf 10805780631) (lf 3539297) (lf 10805780631) (lf 10805780631)) (node (lf 11363716799950764785684) (lf 1144009971319816220) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 8781650092566125297806) (lf 9371873836529263165504) (lf 8781650092566125297806) (lf 8781650092566125297806))) (node (node (lf 92918464454791) (lf 8255332411) (lf 8707709956493916209164) (lf 92918464454791)) (node (lf 1368227) (lf 783718705078321192) (lf 1368227) (lf 1368227)) (node (lf 12685107371) (lf 8264961087021922041886) (lf 12685107371) (lf 12685107371)) (node (lf 1777875) (lf 1004417075240370184) (lf 1777875) (lf 1777875))) (node (node (lf 81604190059559036492267526) (lf 3375377) (lf 8781695095570539806740) (lf 81604190059559036492267526)) (node (lf 15637749897) (lf 79172890492944) (lf 15637749897) (lf 15637749897)) (node (lf 581699) (lf 8265042157312772997160) (lf 581699) (lf 581699)) (node (lf 6241820701) (lf 1071972719723921428) (lf 6241820701) (lf 6241820701))) (node (node (lf 1543675923) (lf 3506487) (lf 8560090981101837107236) (lf 1543675923)) (node (lf 131403384971431) (lf 7084360455804573614104) (lf 131403384971431) (lf 131403384971431)) (node (lf 8560262138234951729288) (lf 113261777895476) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638241477) (lf 1004399485335765034) (lf 15638241477) (lf 15638241477)))) (node (node (node (lf 2483134469) (lf 140203773452463) (lf 8560027915313891016712) (lf 2483134469)) (node (lf 3959676955) (lf 3162479) (lf 3959676955) (lf 3959676955)) (node (lf 134702322458773) (lf 12482723868) (lf 134702322458773) (lf 134702322458773)) (node (lf 114912858317001) (lf 139651399532616) (lf 114912858317001) (lf 114912858317001))) (node (node (lf 7379454317793297612932) (lf 15906611389) (lf 1098966279539032078) (lf 7379454317793297612932)) (node (lf 15369412773) (lf 13087719478) (lf 15369412773) (lf 15369412773)) (node (lf 1423172670715281436) (lf 864777997927317534) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 6510288981) (lf 1004396184787566604) (lf 6510288981) (lf 6510288981))) (node (node (lf 6420178585566483398790) (lf 3375389) (lf 936839992696242214) (lf 6420178585566483398790)) (node (lf 12685025451) (lf 6862972500923845558288) (lf 12685025451) (lf 12685025451)) (node (lf 125908377215173) (lf 1144006672785539112) (lf 125908377215173) (lf 125908377215173)) (node (lf 1826975) (lf 116012436684880) (lf 1826975) (lf 1826975))) (node (node (lf 46732801155093) (lf 3522881) (lf 6936777503711955402790) (lf 46732801155093)) (node (lf 1369121227842846736) (lf 9371783742546483036184) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 44535388872717) (lf 8265006136212335362102) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040927463) (lf 950362887279837232) (lf 16040927463) (lf 16040927463)))) (node (node (node (lf 1105927) (lf 16846315699) (lf 8781496930589865377800) (lf 1105927)) (node (lf 10551960965571011592206) (lf 3187075) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12282290327) (lf 112158239719452) (lf 12282290327) (lf 12282290327)) (node (lf 1728595) (lf 139651802185806) (lf 1728595) (lf 1728595))) (node (node (lf 11476787339) (lf 8523620417) (lf 801728704534691860) (lf 11476787339)) (node (lf 6715398561535624495238) (lf 13423370312) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12953510063) (lf 6641611585233067819048) (lf 12953510063) (lf 12953510063)) (node (lf 1008925627771322520) (lf 1004393985898496014) (lf 1008925627771322520) (lf 1008925627771322520))) (node (node (lf 44533509398537) (lf 3309861) (lf 1098975076840013872) (lf 44533509398537)) (node (lf 15906349221) (lf 7527136352371890192400) (lf 15906349221) (lf 15906349221)) (node (lf 13893165191) (lf 8265006131814288850990) (lf 13893165191) (lf 13893165191)) (node (lf 942187) (lf 1004400584444756004) (lf 942187) (lf 942187))) (node (node (lf 954846693886673028) (lf 3457357) (lf 8707709972986590625834) (lf 954846693886673028)) (node (lf 32439150206995) (lf 954846691940007960) (lf 32439150206995) (lf 32439150206995)) (node (lf 114912724033677) (lf 139650191573046) (lf 114912724033677) (lf 114912724033677)) (node (lf 13282196222757367775272) (lf 1098994319501459506) (lf 13282196222757367775272) (lf 13282196222757367775272)))) (node (node (node (lf 13356032135) (lf 8523817079) (lf 801728703997820940) (lf 13356032135)) (node (lf 123708011454623) (lf 756694357796782104) (lf 123708011454623) (lf 123708011454623)) (node (lf 105565331554472) (lf 6862945487022662680606) (lf 105565331554472) (lf 105565331554472)) (node (lf 121510330671253) (lf 950340894362599432) (lf 121510330671253) (lf 121510330671253))) (node (node (lf 13758472331) (lf 3457287) (lf 6936723450620822208532) (lf 13758472331)) (node (lf 97318121824421) (lf 1597560) (lf 97318121824421) (lf 97318121824421)) (node (lf 864793395251757214) (lf 7527109343968265453608) (lf 864793395251757214) (lf 864793395251757214)) (node (lf 1810587) (lf 1071979316391034894) (lf 1810587) (lf 1810587))) (node (node (lf 97316510998665) (lf 3244337) (lf 1044949473497514064) (lf 97316510998665)) (node (lf 25841409253391) (lf 1008889885857382424) (lf 25841409253391) (lf 25841409253391)) (node (lf 128106595147973) (lf 1144009971320422446) (lf 128106595147973) (lf 128106595147973)) (node (lf 1990851) (lf 1004399485067329574) (lf 1990851) (lf 1990851))) (node (node (lf 10268893319) (lf 3424599) (lf 8560172059089269456956) (lf 10268893319)) (node (lf 8929043885775664726162) (lf 783718697226534940) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 61028197556239) (lf 954865383637680186) (lf 61028197556239) (lf 61028197556239)) (node (lf 16040960235) (lf 1071979320820219984) (lf 16040960235) (lf 16040960235)))))))
set_option maxRecDepth 524288 in
private def p43133 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12a495343eba0ce1e442e2851d0f56205c51c8a3b11de23dc4e289170a7219b40e280f70192412c1a2905908124a2482a43dda5c24b0482a82e9080a0c0418a904520ca1edc15d82b9258a0d141a4834720b2419c204840b0f0e40a483583dd07d6003428e876105a2418c4b1926511ce4abe2dc92ae87bb1d7c1ee82cf1313258c4738a3510290fae215904f062a41948338787202a0c0482287b705d23a6c74f92ed059e258c4b288e711d625ec96b898914460efc23983eb0eca053c0ce87f52042078c834845b08ba4b62976c42b209e0c5483290670f0e0c0482287b705d2110c96b88e712c628843b287f30fea41a497492eb85a2019c81052e9862a10ac14e80df07420cec25692daa58b0c548328301208a1edc97092c120aa0ba482592c525860f744b888eb12ca0b4400692e920ce1e1c51452e98602411418a90650f6e0ba4970904b258625c4475896505a20034000896f11ce4b0482a82b90856413c1af836120b24054204840b205241ac9749063104e4992974c9c3080a1e2c97485390cda40c411281e6a5d326b44bd84bf097203c41dd52e79176419a972c8ef12cd28a696787f712f21d9447d8a28a5c722ec83552e1a5824154215849f060249da96fc81725bb16e42e2926520c5127e1b884050856413c14e8301062a41141bd837920d2408440580df0676127c25682bb05720d1c82c8409081640a4835834925b7405482c904f1d363a7c96e850d25b54b7628b84dd09b6066c423813f0ee61f1c03b92d910f54b6e83388c70e5a499470b85c520c54b6633e86810d761674291807b0c321f242b152cf8fee0ca2960d2c120520ba4202842b209e4b3c8258301258a49dc22192c312de239c96bc97b077a142c81882250901200640088030e254b562319276a58b412c174842b25894b3e96090290352015c202829d09524b3c1fd52d3877a4b464b18a5f12f54b3e23981dca5831014960904b068a416420b906b0952216414e92cd88a20ff2965c97b077d4b0619182e908560c0418a927720ca4b0483387f70f0e0ca4964c96f11ce28d491752c18856413c1af836120b24054960896f11ce25ec963c50d077912fe28684bea58b0c0418a904524ee41943db82cf12ca23ac4b892c3a5820ca480a87f706c2419a960c0c9064d4afe4b292bd94c225c24c6c1a307c523ce479898ca577093406484bb064e4ae694f89aca56f148402d87ad0a954aa6290805b0f5a1532498c8f712614a7e52f896e8bef0a6c005805f07ce110c17245f18bee1bec2f8442b853a0d541a88353067a419c82c901520964aa421590630f5a4a7c18882c2a56b09b4144529f8856418c3d6835520ce0d4482c8353202a0cf482592a90fee101421b9029253e109482a52b39422245a94fc03d049a148406482990916068c196896f11ce243c49480f7039616e4336854e88570d4c80a833d209603241aa90670fee0a641a890590f22171494f842b20aa122c958d29906594abe51a88188857010428e842b085a40a4835824d0ce203dc29c92ad92264aae52889c4a53f0d4c80a804106aa419c2e287910a3a0d4482c833d20964aa406487f705320a7418882c30ed61eac8358819146a28e447388ef12de271419685390912122c3389055253e40a2954c0c90fee0a6414e80190066016c15e805720c640a428e87910b8a093407b890f1226239c477896f138a0cb429c8489091619c482a906b254f216420052a594724a8e528895aa5431e4c02182b4a53f06a4200529d921e270c07b81c50a714a6e4778a250ec94a6640b896f14be28d294bc7230da61d2294ac29900ce0dfc1685293923e4a46533894aa51f1e7c3f3528d8f4a23020a3c69d129e29644ff4145828a007c0a3528b99b22ddc0898e5ca5132164216887aa50f40f482c841320514a16943928516de189c5b8528796da38bc3158e32a50b18d43178e42a507018c3db82d0a5030394389527f8ffe14942ed8783107a16da93ec0df100a0cea93dc7cb0ffe213a939d273198149e652389d6a4ef41148278373209549d639c86d90ca21d22939cc8b0fae33623f8c7f10ece1fba938c3b7173549be39c86650da61aea81fc2f305d640fa936c7390c8216b430e52418e764902935c39f1f8949a62c6857f0d753f1640588489f873f147e186baa4cf235c42548ad8e7a141a42dc6bb0e26216c3c188ad1121168e08e8b448b3b168c351859ca4cb148434087a90a9d498e3c488950fb9498640488070e25497e2d98713100e188a92eca150fc3298c4f847df8fc21d443ef525b8e3e19d492cc25324af27cc92aca591285494e38d82530e8649464a08a631429493e25c850ea49b169c2e4524b8e7a1aec4698712a4931b6439c8645247e1bec3a352438db219142ab923f248616842d992478f7e211a922c73b0aae16b431f861ca4871ce432292418aae188291fc557247b1ce4322861ca4771ce432587250e8d48e645488c8909b202c19d484b909a1dc44255237843248d64a58a67126548ce446850494db254c50e8a6ca46308f425b8498a45f1fdc40a522d8f621fec419522b87560b9a914c79d0fcd489e40e88230f05489639b8237243d488e40f88250f0548861ed84488dc308cc058847e8d1b198434686e10ced487e0fb8260a43b035c06d8712a43706a41ff5219852a0ac290bc051020d) (q (ReplayFast.packedGroup 6 0x53c5a54b4790b241aa494c92920aa10945a392e91252415421282c1065e362a5a3c92920aa10940cf8301208a4a6494e9021058210ac8278347065e40540ca814f168d4a761a38b3ca5330a7406f83a5130f12a44264929833e0c548328301208a1edc174829d130e4a7449488e712c6283c1a38b3d25d24a644c3929d033e0ba41809045062a41943db892911ce258c50792e910160d1c59e84ad25ad4ba6215904f033e0c0482282c120d20dec6a34b3da02a0b04215904f204206540a7837916794b7e52889aea5b709b481852d7833e0c048228987253a0d241a2834705720aec14b82c125ae4ba4835885507d20674464872b03c94b5e80a905920520934611529d833e0c048228297058210e421b906b205221540d183e8925329240cf8301208a4b7c2218987062a419414b82e9058210ac82782bb05720d141a48347056e416483390150f0e24a481492d706e24a741bc837b095a0cd419b902120d24b6c835885507d221bc0ce866d03c94b7e4c3819f062a419418090450f6e0a5c17482c107ca26341f187550ebe2154814800b20d6015c169896306920d1c4739067202a28d496f4987833e0ba41809045062a41943db898711ce28d45158349068e419c80a87870fb6159440d85b90b8a4adc8314929935a24a40d1824d007a4bfe0e384bb25fb083c525c50b090109c6138813e941f0a5c1b882d100ce0e84810493d901a1c4a429ca5114710f0e96883c28bcb19b433890630baf14842e1c5e90a9d127e28e87950ce214e21f5c6d50d0d0f762f285d70e25067e24f905907d641ac1ee80190066014c80a805b20c6015c0cf90288343297c4c3419f8ce21e5412682c1053a3a7474c819f098212240d08a4f0346415421292e083430a74428885520aa109422883fe833f19c43ca851d135e23bc49689c51496072c0e685370a7221bc0cf81a10d9e170c2dd88530dea283c10c88fd91fa24f21eec49f07d60f744614a4f90de072c465c931149d0f764659029093e41641f5906b05820a743d382c30692109482583dd20aa0a64245885503460fa496192fb931629444b952f790de16e497b48cb853a10dc16187a707d6127c461c8c30dfa232a23ec22508f94be61d39020a5ef19b4338854f20c54bd6290854ea5e71efc3f552f18f7e1fa2977c51d0a7221bc4e392dd948629324e1c815077a12fe9608a36893f10c41f5906b25b2418c3ca84bf0f4e419c1ae9015068a412c1ee87f7053203242e2849e897f0fac83592d920c61e5428e829d05860d141ae835f0066015c82583dd202a419c814829901921fdc2e28671065614e44b78a5f13850fae1f584bf068a416296ac07905c54b2648892c194c225f294ec3710856413c14e837b06f241a4810929981be213247bc2df05c2007c3b8833a897f0fac1a387ab06920a7447b901520ce0b0402d82bd00ae418c2f890290b8a093461043eb8f5610ac14e83eb097e0dac02988f788720b0a25fd04b07d6419c3fb83dd053210f41ae92d9202a418c06485c50f22127e94c832a87d7412c3d5829d06be41641f584890916415421692a700320b0a1f5c43907d50f76825842b209e49dc1ba83dd00f240821f5c361202a0d7c82c904b05321eac160842b209e0a74161801500ae40a41ee850d25750f76825842b209e0a741b8927706ee0b8c3e5906885830a7420288f707ba122424f82c10586006425f906b07d64a9c1a4835f20aa412c2459058897f101424f829d05820b0c02b902900a64054019801925b2418c28e88f707ba122421587950822105c82a905907f60d141af92d52096419c96080c90b8a0cac94f929c8583127c47b83dd053a1e9c25f904b058240541ae905909164bbc82a42c1893e1e9c25f904b0856419c3d5906b25820b043c28767080a4b64831851d11ee0a7402080c90b8a205c51a8a3911ce23bc4b789c5065614e41b892770cda19c417190290042079224fc8f707ba10ac14e849f20964b7482a8301062a49dc83292ef20b20d741af901520ce03243fb878725920caa977c489080a11441fe83fb10b206a4835841720514b7624f904b11ee0f741ed848b20b20d741af901520ce03243fb92cda0960ba42158301062a411493b90650f6e0b3c95f832a893f0ae417488f707ba0d241a2834720ce416480a92cd20aa102424f840b07b640a48358301062a4b7482290650f6e0b3c3c3896d25db206c47dc8fb14794b3647b83dd0912101414e92ed035240a420b906b10b24b32976c8f707ba1224202829d25c311441fd52b194be258a47bc297208a0c0414c904b069212fe1f588f720d50f7620283dd0856413c14e92b10f4e0b0c1af83610692006402b9059202a412c814841708120934835905510b20ffc96a92c312de239c4d684bea56310141ee92d920c6147414e906707d641ac3c792c111ee412c95882c30066014c02b9015205203242e2929d253e0cb2958c3dd07d641ac47b904b2582419c3c7840525b2418c215829d0ed64ac480a835d20b2102c20b9055205248bc90d8a3525aa239c4b792c2a56303242e292b0a5b30a7402d87ad05854b162e28818a5830fac83590670fee412c47bc405053a0d1482c840b082e4154814805705861dac228921a87d7419c202829d0f560b0c00c803300a6016c02b901520c640a41f587f720960d1482c840920aa) (ReplayFast.packedGroup 6 0x255c2e19059084628bc15880330002000c0238043007e418c81490150a4206a40ee81e50452087433f84a30ed6217c42e921d0d7600c42ad854b0bb21c4c25292e0894706a4151800d207a0a5490d84010886122425182cd2096259495e8326945f003481e879720d6003481e88ef8f264b9a337c1a903c9170e006903d052a12c4246906b0852170c8338793055e0ac49438033008e06a447790628b870a8c42c8a2f0852003481e82951d363a7c3d1848f055a0ac494387990f1a486c831906508ae148402c868124d21532247c7a3001a40f40198047008600fc8319029202a148434085c2891b0a543cb8415055d01a682283d90546003481e829512c625bc2288a41080a109c2118429205241648358043055a256c5288a3925ee4c4482592e9091e1234989800d207a0a5402182ad12ba290c52687971d3a3a6498a832b0eb21d7c3fe82cf05a221b44378069110219bc22486f51336298c5035315801a40f43cb82950012032416890150eb61edc43790650ce21e6c83180550bc94c4e006903d0f2e23a2988c00d207a0a5402182ad12b6294451c87972622202c402930ea623003481e8295209e416402182ad12b629444899311202a0934983902101be0e8419d5311801a40f414a8043055a256c5288a390f2e036419d834f07464c3e8339069261b1fd440a5307818e053c07952f7801a40f414a904509124bda520d045054629041fd800d207a122414a92f7a5864ba64b7896306520c9c3ac800905a14b36244800d207a0a5496792c2948325bc151800d207a0a5400c802f033a06bc0d490290086290496683fd0ed6214442f885920d61e5c20c82b312b625745288a43147224bc52692e9260e41641a692f6a61719b433890630a9e4c262dc8816a60f003481e84190f2e4c1c97bd06725ee2062983c00d207a10640218e9b1d3e0d3c80a824d039619b43389303a0c60f742a752e9801a40f4021829508321e5c159895d148629344b7904b0656032480a92e906ce179443752e9801a40f4021829508321e5c159895b14a228e41b188e8a59b1224006903d052a0ca49614a41801a40f44b78963208a0a543ac82d10012019c8108a4109123504961c4a92095350614a83269483003481e81a9205206b401382a307fa1dac3b9885d10b241ac20c8d410642290466f4d438676412a6a0c00d207a10643f98e9b1d3e290419d904b0ff641a442486190d761f9c93486d520c619c46a14a418742412c3fd83ad20d128be2148455035a0ffa515c6d50d7528a63cd87e891df1a040f248eb8f3a1fa2474d22f20cd10ae215906291cf01fc172442b801a40f4206840f205241ac198c05924c9067e202829f001a40f482c9287080e105482a906b08a6216490d400d833e0c0400642c1865600443b2424994a228ba123c249048e00c2006c19f05d20cc48259045085649dc18a90650f6e0b0449488e7146a00341b090670f0e2052006c42b209e40c40cf82e90662412c8229277062a41943db82c11252239c4bd800d05324054064832b12e223ac4b28a4105a24a5402f902104da23a483483bf1066052c2fc814091d341140cf831520ca1edc1748331209610ac93b829905824054064832b12e223ac4b2929525864082160c33120961fec83487f720ce1d845149045033e0c5483287b7085649dc14c82e906be0d8480a80c905820eb48108067252a259498188eb033a06a447488ee858341648188a29084a0cc421592770582413c28b850d1a8128a6822819f062a41943db833120960ba482a8a2912e223ac4b29295204228ac3fd906925870eb49744a2ba08a41540cf82e90662412c14c842b24ee0c5483287b7145225c44758965252a4084168805f148225bc473897b001a413c97483ad20d20efc419814b0bf24b6c0a04a29866210ac93b833120960a649618a290916032482c835d202924a614c896312de0b44004832a9223298448848ef802600f481441379032419a006d045033e24a4198842b24ee03140069055145225cc477898b12e223ac520896512de239c515897b25d241148258299033e0ba4160904f059e0b4494a84430016408409b8315075a419483487fb10620ef4466850b0a0612241f4875511ba1f62514c33120960a64961832b09161fdc82c835f20cd00360628331085649dc822904b0532067c1748a29259a0034833836b0fee03541959021260b25cc9729294801b4b340cf82b705764ba4062802b004e005c198842b24ee4114825829905d20a7474d8e9f26060b3c16892950886003481083fb07fe038406e84891162214442c8713064e0eb4835897320d223bc3fd8a250eca1e5483183dd0e56153a981c19f056e0cc48258299053a2594475897126054b368228929033d28a60cf80c5004e0cc4215927720960a641af90670fee0cac4b888eb12ca28a422192cc94530d7c833819f056e0cc42159277208a412c174829d07f60ffc244885110b241ac3c7892905320b440068a28a6074b0c24492e0a60322a425752e9833e0adc198842b24ee0b046a352d78ff641a294cc4e3108d2cf63bc884692531edc18a906491cb23940094331853a24a4244929910160cc41d1833a86630d1c96b819f0602411419880df16794a660cf82b725314b5e15b819ea53b23a400952998856413c160834725d240541d09021032a))) (q (ReplayFast.packedGroup 6 0x1a415184a3001e03dc228840281ef003481e82950f2e101402182b512b6294451c8027003240c40c18341020e412c1ad80f687e70d04825867120c6003481e82950f2e010c15a895b14a228e41f987a511d10fce33890630cda00bc00c800d207a1e5c2a785e501ef16e483380118fee2062007c4a3001a40f414a842920d61e5c20284272052010c15a895f142227244ae8a43125e256c52889131472108c82c82a31d363a7c80a824d002219fc822800f05de41941f98403003200bc0ce81ad039619b4338906301ee1e7c2a692690f821e0a07bc76901ee16e42a743f3801a40f4214906b0f2e109c81480431d363a7c22a84570fe2159493483f28cff01a41518453080600841c782de801f405400884272052108c82c824d0946003481e8295085241ac3cb840500860ad44ad8a511226255c52f896300d20a8c74f800f0cfe1f743d787b70f764194834838d1f8a0cec2da80df0c3a155c3f747dd8546003481e82950fba0cec01380df08064084221806705a51f76006903d052a0dc41c592ea8cff40544b78963001a40f414a904b019203cc0a585c306561d6494a90210a2a0e541eb45c386e204de28a83d6801f405400884272052108c82c824d0946003481e8295085241ac3cb840500860ad44ae8a43125e256c52889af122628e44ab8a5f12de258c03487f301ee16e400780f3029604dc825832b070241a43ff836c826f130c285833307ad003e3bd8769001a40f402182a3052a002400780c90396412c33686711016418c834854f0f7600641698443080503de3f9800d207a1e5c07b80c92096201409b4011884e40a42119059049a128c006903d052a10a48358797080a010c15a895d148624bc4ad8a51122625645308a2d12ae297c510806905460ba418d830508d6419482284030f6e0064017819d039619b433890630b861da43f9854f0a9a16e42b280f70fba004443287648b8719c4831866d0f6e0934006903d052a1e5c02182b512b62944489895914c228b44ab8a5f12c6261c07b85b90a92159493144a3885241ac2028427205201a4251867f0636170a4c3c00d207a0a54062800901920b448258371067519fe2028427205210a483584a3024a170e44a9064894f156c01844a390a2003481e82950f2e010c15a895d1486293443641258ee61dac3f440698546003481e82951d363a7c827806905d20bac17c904520ca114c3e282e5004201f409283fb0806101421384290ed62174814906b00861e5c15a895f0fda28442b2926913920fce83182c18a3a19c429b4125a09e003481e806905d64114174845305460be483287c505ca01e4810807d00fe009401082e106e20a5474d8e9f091204941ff8405084e10a4814906b00861e5c160904b056a0ce44ab878314be1e6c4b792cd20cd0b0614a80cd064e25cc528895b056904963b5885d07e61aec24186dd0fd901a682782a3001a40f414a806908a60494244898706e23a7482584a30b8649dc1729059061a108c51784a720ca3a643bf885107f22164835867f12ae297c4b78a211a820b0406690690756408233fc00d207a0a5474d8e9f055e0ac420c8033008e00fc814803120c6405490e867f03c93a66006903d06e20a8c14a921b1d3240a4834804307560ac48108957019a297c4b783268b87003481e87730f961f1483490650f1a3a62251c4891d363a7c00a802100fe01f403c85c32042217442c83f30d76128c8354e9da09e01a4092839b130f122422982a3001a40f44c385c305be0b9c18687cb20ca41a43c692c31d330a8c006903d052a0ddc3fd832912e629444ad82af05621014021921b2051170e24484530546003481e802100f20ffc810842320b2170c4ab8a5f12de12a48258d4386ea03346a049878912114c1518e9b1d3e1dcc1fc885d10b20fcc173906b002a01fc03e80790d76408496184a3801a40f43cb829506ea0334193897314a2256c1578419205208a40ee412580d2114c82782a3001a40f414a84a31a86261c520833b20963a643b9885110b20b9c170906b0042017c03c830d0f2e0fec8109065080a11d406682af12ae297c4b7891b14420b0483484ff109209742fc81249d33350c151845314820cec82584a307fa100c211802120b20b7c17385c308ea1ebc3e5895720d2297c3fd8a3f106223342804a4185461dc43bc82e70042100a4c3d04f00d2114c25182a31d3a261c010807907f6408421190590b86255c52f896f14823a648254e9da09e01a422984a30546003481e82950ee61f141fe90651d3210143c6904b1d3a0aba520c0cd1481261e827806908a6128c151800d207a0a54172830d20ca1e3474c904b24ee416421183fd07f6214442c81a920d640a40218419055a255c52f896f1442261c160c7fb0f620b0293bc5c31d3b255c52f896f1482033497c4e99873601a26a1c45309460a8c006903d003e009c06283fb0806109c21187732052416417380430b86255c4ad8a5f14a225bc4898a4120960e7406c9021202a09349834a41801a40f414a832b0ff6261e1d4906889470a8c1b884a3094b007c01382e70ee6100a251c3710546128c173802100f2100c810877906ea350a251c3710ee21f2c19d906906ee412a034d04f05464114034837106f249dc1bd902120d2037c4c34069a08a0a8c006903d052a3a6c74f806914be) (q (ReplayFast.packedGroup 6 0x258e368821892b716d491f493b812a258c52f8900922f1f3c3e686ba91df202c42348eb8f1222543ec48e789462164017878290cb0a7c3e788e689830a7c23f84610d761f3c260485b8f8a1fa22bfca5b091f287449d442b8f8a23aa155c1a112ad0aa64ac8a6112fa0efa0cfc95b14a228e440a4007833e001c825419f8856003481e83890736413c1759044800f10ac006903d052a001c5288973149a413c175904507520e9c4e4400788560ba41b8800f20aa003481e829512b6259c51282a9033e0e3c1ca8397208a408483480670ff61eec16a85150886001c83582ab08fe419c202848f0569001e14a840f10aa001c15a42ab801a40f414a82aa833f0aa44c5895b08560ba4006903d052a413c175904507520e9c8349021136225e44da8a3d033e4c3a155c47f080a10ec9509028833f003c82a800d207a0a540cf906b081e215415a8005007e0fa480a848b06c641620cfc459001a40f414a848f056a10140cf851108fd0aa64c588ed08560ba40079055001a40f414a87550f2e0aa483582ab2052068c1f383e90886122c82c8511086a11fa155c00d207a1e5c835879320ce1e64831842b05561d5c3a98371052a016434092650b7217a480a80c9065625dc508891701ea15fc827838f072a41148108067002610ec0ce81e48aff10ac006903d05d6053c97c90448857003c82a800d207a0a54215904507360ea41d3904b20d240843fd89b112e625e452889b512b628f474e840f080e41ac82c88ef001e4154006903d1d3a103c835840d20520a541588033008e123c831906726124992215c371001e4154006903d052a10ac8258a0f20ce1e4c3fb8865080a1034207902920d615fc1ed885b14a225cc195800300120ac42a782cc90b70a544ad896705620004166457f801a40f43c982951d363a7c96792e912e6297c528895712ce0ac40198001008e00fc16882cd20c640543d787b7088614843d4868124ca179c832854d03ce17640f2858d0afe087401681a710b5283e9318a0f20b1498e0079055001a40f42038864941f003c82a800d207a283c432c42b2096003481e8e9d12e2255c8108a5f075a21948344007800e1d92507c40f25c510ae1d190690f76283c4b18a5f146a255c834800f20aa003481e82951d3a103c203906b20b222ec83387930fea205c15885b9008e10aa74ec00d207a0a5415682af0066011c021803f0f261e5c8319029202a419c83585e924c93a6696089589a831f2c4234b4781c61c4a526c39725ae2932252c2a309492936006903d052a0dc41ca832b019a4082517d2df12b521963fd8864939341a481089b18ff60e0c066832a930f0e443e2830925a925c6033837f052a25c416887510eb20abc3ee88e892e30a544b1896514be29844ab8971055e1d4c474496f827e01dc35d4929948626c2474c0cd06fe0caa432c3810f7624a2428c7bb1061206613684fe8cff1c8c34344c180fe0b8a22bc72b118911563fa881887e30c6c1eb40698a3a171429c400f88a2003c034849d20b101a6006903d00d2405401f83f1094641ac3cb800f09120a8c14a867f056a256c4ae8a51148626bc52684c1049a115c814866d084e486c428886e80d31154833800d207a0fc4251906b0f2e003c2448069052a0d5c1a09059209619fc3fb8865056a255c4ad8a5f14a225bc51c92cf065a20641b880c5019a16e4810816d020e005496d813e90cb115483380690682412c3fb83f1094641ac1ab90590cfe003481e8797001e122414a800300860cb4814897312de109c5288a5f12b626b415784bd05d21fbe285847e8fbb4a7c4ab45eb802a04fa251c2a3085221641ff447d9422272222bc24d205240c4213822503c111561f8800f091201a4006903d052a0d641a1835b20b2412c80a8515007e032422b84a3064e0cb43fd90690bd6419422a895b14a2244c4d7847d060a0f44822837f204219fc260824d205240c41368225051119fe151800d207a101420a8b4707fd11f6006903d007e01a423e83d7029603ca2f5c069063617963cd92f088af003481e803f052a25cc528895b08aa41942f284050852115a2f2c06906360fc4151812507fd11f612690292062109c23e454fa562255a251c00d207a0a541b8839725ae0ca222bd06b0f2e0ad222ac00d207a1e3414a82b50562067c07b43f38bb617ac38943f1801a40f40d490290086003c1f881af033a00bc00c848900d20a5474d8e9f07e64164943845520ce115c251906b0f4622a426089af14a2256c49682b503961e6433693028947003481e8043052a1e5c15a895b12ba294452189af125e4bfa22bc24d06b6405222ac1a9001a0fcc943905920520064013800f091201a481e82950f264a844ad8a51147226bc260824d206240540c18341020e412c2dc801087e7127400740f785de4112007c0690546003481e8295001e11441fe83fb0ed61dfc4288859003206a483590290f2e010c20c82b512b625745288a431472293407b9059067e0d64825906710de1fdc98540f780d21154034800d207a003c151845107fa216483583fb035240a420c82950f2e010c15a895d148624bc0ce80f709020934107901507e6072222ac51b206103de00782a3001a40f414a83fd07f621640ce81a920d640a43cb804308320ad44ae8a43125e071c1078480801f10a483584272052) (ReplayFast.packedGroup 6 0x28744a348ed94a223b2496ca51125924165288904940729845014a2194c24a72495ca611255256653089589423298451b40d3948e034a036ca4700d9277e52389de924b291c492490d94b22432506ca5914ad264e52c8992939f298c4e749db94c6276a4c8ca63132127f653389fc9347299c4d149b5936a2912505c9b51465272e4da89ca8aab28442aa49ed942227b248eca111239242650889089413290c538492f948624ba3b2ca5f0ec9239652f88e4940f297c51f491b94be246a3b2ca210ec9281651387649407288c3b246f594161bd2500ca090de927fe50686f493fb281437a49cf940e1bd234eca010d392736501869c921b27fc34e48ff93fa1a722aac9cf0aa923e64e6855481a72434069406d91fe01b2009c8f9002523c6478801291db23b400953c98f6e0b4e14b82d284c31cdc13053c78d961d0e3988742a6131b5439493088a7f1cac29f50218e7a4082991c73926454e6636e9398a5ff0a8c97f4e9b8e7a3a6a24fc045093d26c614c89b0a5ab0a7c96a527d854249f2944c7ab25114a9e15192a6a4d71f2c935484d85422132161c29d0585151e29085468a9b14842a648618cd221820d8c66b03610b9614f82e485cf0a7c173474d8e721d323a5c7390e951d2639c87488e8f1ce43a342e3853e0b8a170c29f05c10b7e14f82de8d17199434546858cca1a12344c6650d1116de29285b68a9314842a4505581ae485a2a5c5210a95187639d861c8e9f1ce43a745638a46158a19dc2a10675187e39d861e8c371cec30d46218e761882311c73b0c45236639e88d8a07b003481e400f801e4152200c2a30801100e151840287ff0a8c1ff43fb85460fea1fec2a307f9486e151921a84e71cfc13948ab910e22aa4c3c29f130d48ee36c923aa78b07ec119457b8c6a15ea9e1c71720d14f062ac86baa77f097c3788602a63b155c32385a093931b2c3988219263a27229dec5ad0be54eee9618030a773012405c53b7831603029dac1f1089914fe33288750a7d40864459020a70f06fc9c353b38e76155c35d53b1934a25329d7c2c722754b0e39f92c2a75b07c483449c5902e214e42989c493af275c5238939042127c64f88a63126a08424f0ca1d13c1498e93189daa75749942ba533fa67e225a093c127025a00c29d4d2f704214e9e39286410bd94e9639b81ed04c14e8e38f81bd25f14e860d98210a583229c452878293ab29644ea46758cc206f497c92570ce9254e4a992c10a1d4e069c0850e929327044a4539f81224e7638f81bd04224bac97c539b896223129ccc1fd04ea02cc119498b94a2262a9cbc943263608429cac89d26514c3e39f85570c8e4c3a9c9c813118d4e461da82c7226d15ee3eb808f0a5215ea993c6d7264d4e3e3308674a71b03c412b538b83da4e260dd871f270f21a483453858e3e4e0e0de9068a70325044dc537f8aa615e29bec21b123d4d3e390934ea08b1c7c822537b838a41129bcc1c504a94dde208840b04a94dd64a7899d089923d60098a1111e94c9e43c9326a6e707b410a46878cca1cac3435371811608629b7c6810b394db6119820108fd487e39b921ea6d71adc1195369928224824fbca1d13ed249e4e0892693c74c6c491421b94ce278a108c21b0d2608429b3c727266f1ce413c9336a6cb1bcc3738254a6c74c6c4dd53618cc21b0c0e288690e3e19da984c66526114d7e078862b02c5259e3328966a6bb1f5c366808f0aa618bc2bc46838e5a230229fc53f0d050fae332872b10f20faa997c6c5265d4c9e332872b264d4d6e163844ca6b306f412a5357a5d6085292ac213126f1c84078893724aa094a9aac8631189074e0ed81d300614d4e11e84b7037609529a8c72b11914d3e0788252a69b16b4389534b83a200c29a4c45308814d1e0e2871f10d241129a2c71f037a07b483453438e724cda9a0c61302894cfe3f08a54a67b02a404e8030a677266c4d2ca6313494ce633085290ce526665338998a66f1b6c3a553358aa627ee53389fb0d394cce443888b0f051a1e36b8686937f27044df49e9948e27a2998c08d0431115e43c8456a65f06f410a532d8e723a6a995c88124414ca61ed9230a64f07643435325a43a00c298bc4c7262d1b1e36386390e8519fe332867e92ab27044aa53238e4a193c3a453218e22231298fc94f0892267652c899ca63b285c98dca59126d4c6639393179152231298ac40b14ce266422452cd83e24c524a5d2cd12954c563658731047e4b9c13053138a224382455c66911562182988c38323e54c3e099861ca617199434353098a761a0a981c6650d05286e50e8a1aa5ff06a41fd52f9847a12d412a52f784aa4bae4a08934a5d308dc0f68a4d04c14b9e91a8214a5c707b493b40c38ab61aea060c0c1002a030a970c8a325bf1c9c46252db907220fc3c152d7811a15da967c1bd208b198482252cd94ce284a961c243024e09ca834c6c50cc241a24d0c9c113414b0650e89bc94cb299c5325297829a094a943c5570b4149de39b823f04c149a62bd926593e2498e53189d293e729644f950698cee0854833c9f114c624d2827c9f114c62532822c67713e629644a18254a0431efc46c4e9d943a254a4a0ca6312813a6e393874a94b708dc9128a4d84aa28f64a58a67127d289639c9296941f154c2bb49c98d961d0a158c0470561259e394853b0d09)))) (q (q (ReplayFast.packedGroup 6 0x52a62d38dcea5cf07dc973921ea857154ca154d81a9ba107a5c9d2a3122529566e888691b0115ae36494fa8ad3236c70042178cc215a44f789f90fc227ec47e8a55042e15ac44b4b8d9726236c5c64bbf9772236c5df4baf9752236c5d74dbb9b6a236c6dd4a5d83da4b9c9d249a180b24bd2346c135033119e639a8553139a268422483db1c0d15a6330868d0cf215a410b893311fa27ec52e94a88ad315a42b889fb14a6225aa15c08d285553f60fb81f1172153ee36186d117b553e638e86768b0716442c186baa9ef1f0c3e086baa9eb1c5c33b54f397be1b2c73154f186c2231c46188a50f5621eaa77d4b7258153b64ed85cca7c71c742e693e30ced53aea718daaa96f1e74a5b4a2f945e130aa74c0b50641539e99594e5934227e2a71cda511b636b2a70c73f0e7a1422a6fc1f104293fe6294938e9bb721fc4408dda9fc3457c0a790869fa322a4463834f095d328e0f68ca29ef303341ba83269ebf3d7c7fc8f63081e3f427afcf791fc210547af4f798816101c7bc54dd93ee2652a6dc1f129b30f6c44293952676112295ed2bd12f9535e836901902b242c2a6ac1bb0429534e4a08256a99307b4a6492e2a9a309544a389a8a99f252ca5241e7811608420f0c1e700320782a66c23d2751532e9489224a99348ac4a754c7a46a5102a13c01701754a5e0f682370d8a06f438f94270cee27bc4fc929112924a5c12f54c593fa24fa9e5c8632795530e4319068a09f09848278676a98348d491254bf81e203aca5ec5352977272c00954b981be00c2a5bc79b118552d6309865aa967505430354b18df61d1aa57c999126552b62928712a957047412f54a98ace225aa53c08f02c9529638b8742a94704440b254a182220992a4fc1ed037e085483489330dd24a4490f549d8fc61f943c1549b8f4652663ff8782a92f022c4e4549594da4b8aa49c3ab109150fe089943f0c09524637885cca91f044c0b0548d8226097aa45c9cb12c1522641e88370f05521e98593031182075ca42c7a50a95520e4408896a90312c49aa547f8a520714522547d838a4eaaa39c8d9105251cc3034243848604e4139547b846e0982a3cc5630d7551de33993e30b9d51d638e924d27c619caa39c9eb12aa098aa38c93f2522086ca22d44504bd51be9488262a8db1ea42a3546b8aae186aa34c0a303fe08caa33c23704a951962d389fca8c71a9435c8232a8c301542a4545f8f521532a2ec11304c5516e2a992a0a8b315343d285f2938301e44e05457a8422322a2ac8a909962322a29c94b0e85514640988c087ef0fdc43047ad8f5a4bd2a27c6370e8551364f48a18a893512433b544ba71e51263f09447942a1d0aa22c6990c05510e31492a0a7274e4c2e65441847e487aa1fc6f104bd50f62ab8658a8771c9ca1254399282094aa1bc08d042150d645488c6a8671a2c04685270aee1a644e4540f81e2503aa18c70d119150be29385c8a4d314a438e9269271d50b602a854aa85707b4089821328534c6c5305427a5d219daa12c6d90e95508e29381b30d094fde36788630d16149c9fb8576a8431c342fa541f911a4aeaa0ec5cd2837277c4a2541980de02eaa0bc8d910520994302941593d22542061c0770185504e9608712a82317b402a854ca81f1c844a089db04a6503637885c8a81727c49b054098b5e1e0a1f7c88907de2182a03c0af0a82166aa02c69d24f215e2a01c7f50f0e1f6ca00c81727ff284451653fd809602ea9fdc02703b929864a789e714c14fe64728956a7ef1a6410c53f5a4c2185c2db53f38aae18729f8d2c1118916c62d885eea7df07c410c53ed8aa6180a9f5ca71017508161058204a7d307b411b825e916f22dc38953e7947a097a9f2c69b04254f8e4ef89f4a7571c7429493ab271d4f86369932ca4c715d493185c6a7bf080c01853dd81ce00c29edc7a90a954f662d6861aa7af1c9c3a653d5a4324f4e74c83c4a7a31bc430143cd879a06629e7c203036149969328576a79b4a8c90c53cb9026230a93fc721037a49fa9e3c8f514094efe393937b8db21d1a977c79f0a954ba68338212a59f1c8c3698746a577228c46c52a18b4e180294ec71b278d4a0e02c854aa07f40fc07a527f8a524e3c4fc88fd265d497e3928746a4b707c499752538e3e4f1c50b922ba6364cba81fc8ed122529c6025804f0d09299e2ab859a840b08140184a638b8e180410d89d894c31ccc9df4a5f8e3e4dea52cc73725d1295e38f92ce94a31e5497740db81b649fa2fbc29f0bed291e14c92ba948b198492d4a438e62494a2bdc6c10af528fe442935a91cf0a8c4734a378e76497a456c73f11591b1e39886c685631e6415848f7854223da519c787261923a614b88e880d31e440344a2785e240fa4c6c29b1319288e17a9282943b0a5495042638e6e098a166c2970599270614f922a87cf0a6c1f343e585360f921f4c29b07d10f8e14d83e285a30a5c16842d5852e0b52167c297059d0cae14c832a864f0a64193432d85320cb2194c299065114d628e85348a6f147429b45398a3a14e233cc6610cf10abe14a82ae856b0a5415a46038e66180a33bc6610ced19ce330867284bf1cdc12f42658e6e0992468c73511a1182639986088c0f1ccc30346018e661802302c7330c090ace14a82b2855b0a5415649ab938226aa4cbc9c1132d27fe50e89fe928f) (q (ReplayFast.packedGroup 6 0x2dfc10b81f308f611bc2b489a709b62fda4d3cc65037e15ac4d3821512662664616932b1879269e0f88c2c8ad307cc237847b042e319461688690ad6527a10bc1f308f611d42378569046e085c2b58bad14aa13744d38b8503764b9a5c2c1f717ce2f6c38f81c517092ea69b094e52a0129564d381f713ee2ee49c48dfa934f2ea46e88a5503da06ec4d34bad88f611bc5d68bab042e236c5d68569046e11ec0fb89f704c225343f0936117c213745db4bad8ad211ec0f982170ad62d5611b8b5490cf24cc9488260842f15a411b847b08de085c433871b177e2eb46ea81ed0d96366410a93c31b7224d498d8863262e25043f08a170e5a094c9c7929d0b7e37325dfc47b0ad2219c10b8237177e1b2c9734bbf88f615a412e94fd10ce1c6c10b823717be1afc5c28bed11462efc4a68baf12821f845eb82550cee1cb4a404bbf88f6510426e8bbc975f1afc38d894d252225043f08a1304a64e3c2df8742970b08dc4429225129a253c4a087e1133a19dc9bb844890cf07cc73645698ad2336423794dd03e615a423d821710ce2e125c6c72d1357209c46348678a2e13a426d89ab10ce36e24d5c1f1135639ac7388e0b0d8a36624d5c1f1110a53646ff89a7265e26ac9894b858ad22e125c5c6bf0e3e18dc07887431486285437889db0fc217349e58676970b11ec5f44a8b81de52fa2b4c47b03e615ac2378a8b0ad213a426e8b85199e32ac64e81f11b312e1638f936113f223f44a4935324b632622b4c46f08f607cc54585170a2215aca6e8b8b09b615a438f9361170a27e447e894926a6496c6da45698ad237446d88dfa8ad306ec87084b70ad12e2e0f98b8b19a6236c6674b8b88de11ec0f98a8b26c227e447e8b8524b6327a5c2d36113f223f492d8ca495172e1454584db17192a2e545886926c207145d789f9177e265ca864b8589d213745c58b85170e36064349361038a12dc1ed8d809b8f1f6c04a8909146136ee1e28793279a25fa652d36113f2252438f935311b636ec26d8ca49b6307c46cc94d91cc936660dd871b1b0b4d5c9a94ca38c2619625e8c0d9174b01240834b918b4e1812546c8db17d52a2e5ed88db17c107ce28b81f293ef5404a7f944093574c5449949a78e3e41a233cc1f11945085e10b8c69037e2e0a10bc1bb038a2f7a103c20727bd07ce10b8c7308de11d423d821703e619e44d389ab28761b140de871f0cee27e447e93ad1b8e50dc5a949ab88de11d423d821703e6269c36281bd0cf21c7c33b89f911fa4dcc4f78661298626ac66c84e91bba07c43998e731c7a221499a49aba7ae192472e49a7842e399a33cc2171cce11bc23a847b29ba085c33c81f2932b1c94a834679837a218c39393170cf236e44338d848cf3218c6d5872719364c5c0de86791c16219e25b93128cf31c9c98b81f1284a1b1433094d91bda19e493f8df48cf350946f6888503e21d3432086791bf114be0de86c5046e4b9a0f9cbdf17062eb40f98def17062e945ef81c50e3e4cb435e84db0cee2e44a6589ee83e72e945d68bbd07b612dc11e81c50e3e19845458a8d132a218c433886b0e4e4cb4a1286bd17a2326c5f68735110a4e5444e89ab134e26a44ff8a6f13f226744a388d1271e111c22482590f761fe429781f303f2032c9e34995977a0f6c25b81c50e3e107c4ca89f70cee1af4996421788f611bc6cc82171b6251f45ee81c510d24d844fc8997177612dc20f83db175551f623d821728fa136c5c7547d842e11ec5ee8db11b324d844f7929108f6085c237922517554cee324874c979b1b0c3668bcc9bdf218c39393169b63085c34bc47b1701085e34b821718cd326e4519508842f11bc6cc869710d206fc64d8c7509d21b446178bf9110207c439b821718aa509438a906899371c9c43f87350da250946178c5503e2085a619c88110fe30ca34bcc9b0d2e366423784e91ba639a40f884db267637f264dc69719a208dc3688d9916ab06ec52e46979b3206ec368846f26c227e447e869726e6496c65046979b3211bc6d8856526c227e447e886903761b44393874d09d2136c34b8b5503e2540c10b87350e662de43248e5e96ab4d844fc894911fa27bc38f88690cc2326c5a88ddf1b6e193c3248735047a22746e594651b9d1a5e312856526c227e44a488fd10d21b4434b888110fe224c64d8b5528fa193c6e54db19b3206ec237872726c227e44cb89ef134621a4a1284e909b637146d88def2a1b0f6c25b841e9b634e546f54c9b8e3e06ec94b821126a602346d884db19354cee995933b2729542e4ea9505912a15d2a61c6d9280b19443a74d9988ea36646114da18e66154ca024d998e4e5414a6e847b08ea11bca858d8317461c7c39394250e9a11d40f881bd2986366492d9069126a362c44a8941047a439c129831b063e43740ac90249b3306f438f86c30cc236646d68da1112a19da6d0c1f11102543c4f74d9983e2220431286c30cc254349c789ef13ea49e4a878d99169a15d432485531b41543e39a89fb1b2e2d2c2a986491b3d54366cb8b4b0a52193c6ce533f8d864cfc33b54c3837a1c7c451851129862312a85d31710c6360c5d193838e3e07c49c155098a222312a83c64f0e99541623a8da2aa071b4404693eeaa0307dc99554ff9d3a267aa59d4b304bd51de38e852928ed53ee870840721ad537623d847503c1) (ReplayFast.packedGroup 6 0x55d61c795750f763d5268dcf590ff60ca494f897b258e3d8a595c73d0e7e2cac68d873d0e7e1324282556f89aa0d9aab5c73d0e7e346e68d88ac96573d6439d873d0e7e142c267956b07a60f3c0a2884b1db63dd41c18ce3165555ae7ac873b0e721cfc7ad83671a3a3dd43fd83772ad6051476d80cd2a923da60ab95191ed155ae1bb87fb0e761cfc0a580fb2a920eec00480cd12fe3b6c972814900f23d5468fc7bb05a1347639d873d1095346eab585049a1b340c75c8d0d1a3611dc68d846d1159346e39c873f2af211d468d4d0d9a0655b4abb8f711a19346e7b6873b0d5e1ce439f86a11e4a0a2c081818502fa3da42d08e890ae6347c68e86291a353dc628b8f249a1b340c75c8f7106b63d6c1b18f632ade1434686556f8e721cfc23c95789a1f0a3c7924d0d8e761ce439f8d131a1e3c941478103030a55bc68655779eda1cf439f88132aee3d8c26784c90a0611b439c873f2af30a3479255779eb212c41b383972aea1ec47ba5575871e0e5c1ca8f551eea3b6c94a92bf1361270e236828c8ea31d443ac89c2aae725f45088a32909f1cec39e880b0f96213aab8c73b0e7a202c3df884eaadf18a47b4556d9a063ae41a7834b2ad1557606f884c9a07340c1a483452ad13b0e11b871b04a534b639d87391a5a18ac6924d0388625574ab6836b087255747688ec71d7e0adc15f82bd0e0a1c0c37b86a1084a10dc2578ec31d664c2c2458d030ce2209c97a8ec8aadb0d541a89568aad71c14381956aa94b1afca52556b87da12ba671c73b0e7e31e40898ce2aad31c0c37b88c6aacf1f6cab2ca0b12d9558e0378140a0131cec39e8ec11d9e0e5c4254f95a0123e541d4846329c1558606683752a9355241dd555d86c20d74aae555f8f964b52aaec7030dee556e21c88c8aab300fc15644478e761cfc06f807902911116223869b0889555e01c9218aaab4a9440b55518f625542aa9c0c92a9555463c68bdf2a9d524e3ff87cb0c26524aaa7c03f243155362c592b6aa971fec1bb83bf2a934af4195554580ce5512aa3c3bf259203d2aa2c7b72a870de41df92d1a5a20b42aa0c7510eb2205a485c9cb121554fe064837306554c8e36d8283264554f62a9862d0c05119e35c88d90f960ea423382e68eaf01240b48756aa7754ec717862d1c8511960d6846507fd54ee31486331c65504e3969412aa73163c3cf804f0a99523e315948eaa6f19dc92b934ea8ef1b04a3b494b8d1e1a643a1894b04c154d644087d7112d54ce36b80a903ae08caa98c33b01b20dbaa97c04f0f3e163c2a5552d88061102a95cab7150a2a549c18ae6a3072ba455f8a8927062a62820c72b0e5a4bd281cc7a50f52230a81ad03905f20bcc17e9034a07340e417d82ef208140e68c190388bd717ac08355298f5610e443d55278032041aa92d22311854506819914105da44b2a91c04b017d548611381e0aa3f1ad435286470b3154764319384aa370bbc179919284cf099c06e813eaa33178c32c55178046009499950758086011c01f9074aa2b052c1e254498d7e5122a89c39f05c1533e35f94ce94bf12dc52f551181e2059aa87c6410e8d5436142932c932f21a44cb5509a96e1fa2a83c1bd171553ee0f98482a9db00dc24154e58e36534ea69894ca9bb514c12f528d8e5621d49469302a97f494412b54479282511a4cbd361038a27e44cb8420a3070bd48c1549f9b4e38141ed8dd8938308fc4e09500a90307c46ccc6cb1b3151f601381e4a8731b0c9a353df90d24cfa9e7c05103c94f3600d801d266527064cd89a50929096e3e589c084a30944374825aa7871f0444853ad961a18dc5ea4ca58b320c7c2cd4037806e11d464b8475194a36aa9c4c60526af1b943a14ca588ea39ac65288db09d236b298ac8750f4a4c0a851d0a3112a4272495c0550eaf035408345a981b2041a2aac51f0f6a155451887da8ad352ec29b411780ae016c34240d38ed2212201bc0371cd615a201bd389275a07cc9ab93151cd6329423a82e9006e13746c540378e3207dc44086c90cda4b3411f9441129e25449488a0d263626745098219089611342248743006e018c1f086370c660254480890312164ac44958a0b0396326443188970f6e288c3ed875711ca045c19280ed0b52034a9d6c47b08ea2e8a9c4c1f308ea36743959377914614444d5535788ea11bc6c1444b852e0a6c2255335a9da285298ac4751b5539ae28b8e6aa62725444f4894f0e6e044c2a9890d22c31bac3015069929a03c439094389d3b1b4410a4e6ba7c207ca6ffd223118d37be395930a9bab245c1734dcd81e218d40b049678daa259a6d8c8a90e25334e36a85a0994b11d46d24c9d86f2451264cc72b19352f9e02880550d0904be3cd8320825304a40978030813f02ac04f803097c303540a14bdf8fb6085e505896083e7085c23d847503e62e8a5edc6a70d6e167a0f9c47503e6085c6d14bad942e4a720f9c21708ea11bc6c18475042e07cc2978c2283e707cc2748475042e325a5c2c55f026218720f9c21703e615a623a94ea842f15a45c28bad10d21c5c5ed81bf275a11bc10b8c2e97b7085c34b4bd78ef221ea5dfcbbf29f610342049126977f437c8b0841322492eb610b8c66970b085c6394569842e07cc2b48c6e96ff522c29a4a5584824f3a4d3c1f72a0208fc4cf8e9d04bd15a610b81f308f6))) (q (ReplayFast.packedGroup 6 0x140a397c4cf05a61ac42028ea7000a0d3c0678d1b0e721cfc7408eaf0e5e0ef42858ec1091a255c9588eb91c61123614a82b1055a0abc24680430f1a1e4c5954ec19fe23bac3c98eb90a9e0aba74fc50b0e721cfc74f81571c6338c476b4e9f8e721cfc7a08e3184560a42397c2d3080a133c3588ea7000a0d3c0678d1b1d021cf439f872f077a0efc7188ede9d031cf439f8e7d077a0efc718c50b19c611ac283472f899e0b4c35884051d4e00141a780cf1a360ef41df84cf05a61ac4002834f019e346c397830b19c5346e202837106f60df47188d1b1df538c639d873f028a111c0b48e8c819f0d3c2028ea70e761cfc067837106f60df43978e312a2a0512718c039055a258447d8ec11df51cbe39e873f0a161cbc76f8d2d88b2141a397c73b0e7e05140b584471e51033e2028ea70e761cfc06783bf0296054c0af8ef3085f0e840a240cf880a00e4156895f08fa0d3c75380cf0aca10bc757873b0e721962217c5b90206177c01c87390e7e10bc14786558a160ef2217cf4b1e7a1e4c29a40cf8e761ce439781030cb5001620284cf05a61ac475383b11a060d9c759800512ae257c958929f140e11f4484842f1d021e6402380cf0caa34b42b78e310bc61cba718c73b0e7e3eac3fd89b106563bcc06280091a3e34347c64d2d9d661cec39f85350b721cbc1df814b02a6057c77980d50282017c03c8d1f1f1920d63fd832a8e5f1cec39c86528cab020c39d86af0e721a842b2859b0bc619640a5818502de02540308ed6819f3a04023879910263a9c32a856517be033a32ac72f0a6a3acc39d8739077e052c32a88350c5e18e472c46558e761ce42f18654906b1cec39f88348e5f3acc39d87390e7e16e41df814b0caa1cbc41acfab1d3e1fec4d8832b1de60314ab1472f8e761ce431b862b0c6a38c2068c1692ac5033e74085650a6e14d4330871d0b723acc69687fb13620ca419580d1019e1cbc1df8ec70b9a276410d89fd113a20d441887b90c053b1e39d87390c6e18ac72c4d2d9d223ebc2ca8fab077e18dc18f8d2c9d033a043fd8fa6885f001420280550bd21e942a5856517be10ba002c405055a0014157442f9d661e9402a85e90a9610bc3fd8957253e0cac06281071d5f052c1df442f9f5e3abc2174bdf8f1a1ec45ef82ae9d7f1ec43ed4eb38e761cfc1b8837706f60df47be8ee300f203540a44eaf8b123eac0af83be9d031cec39f8fa706ee26c41958eef018a002468f8f891a1b01e41d38148885f3a442c78fae800b1e5c3c687990eaa1d4c3c284050066000c0028039008634341bb832b12e6262c7408fe51e2e3ff42178fd309160fa2740c5e90a963a0419890072a5e3aba740ce810b1e3c6a753c29512fe25ec951929f05620ab415780030072010c3c287530f1a1e5c3c98b2b069e34341bb832a9a1b3e9c7868fbb0bd21a044d04b2b9d4e4002358c2d3099e3b1c2028b2b1a1a0ab44ac897d0a1a0ef41b886b09a1b1e5c768878d1d961e647648039008639e476d8eb28d631cec39f83bd0d620f12595cec7080a1cec39f82af12b225f428683bd078a0dc4358c37d0296051475842d3899e10143588d0d12ae258495888fb16560d0c1a08ecd0f260e241698ebb109e4c3476742d387120d0439d873d05a63ac475c884b1d9d3ae603383851a3d0b4e1c483410e761cf439f80df028a05241e9805f0a0e212c2218ecf0f760b4a595c405099e1ac46868957253e3afc75c8f95165625c41cb83951dfd2cae1b88b2b1e1d3e561cb8fb69657033419583270fee1224595900909160d6c7ca8fd89d730dc46868957253e4ac475c87fb13620cac0048d1f1e1f0e541c78ede9d7f1ac420284cf1a1a258447d8957253e1cec39e873f2ad60f4c28c81451d7e212c7a84ebf9d7e1fec4d88eb106b63bec3c988149d7f3afc1ad8fb31d831e4c98646b1899e340c202873b0e7e3b047e08f0f06ce3e7c358895725624a7c7e48d1d1f9626c477280d5029201e402f8f7f0702347a7e4cfc91f960ea41d68f7f12e23b927e4c3710ff626c41958ee500120e9c68f8f7e9e1f3b042678d03080a0d3c7e48793055e255c9588f0f06e20e841cd83a31dca3dfc7e58fc380ce347a787c4051f921e4c157895703421cf439f8fc30a16141c28284431e1d3f0e2028fc90f260abc4ae89291f823da42028fc90f260abc4b088fb2a621fcc40a4f0f891212a47de898d07ca3c3c42a843b1f993da624484bc9eb3019c1664f1d88d60b9a358c2950d5e1ac435986a105620ab42468fc300863f342f483311e1d343614a82b1055a0abc01c80430f1a1e5c3c98d0d1d4e0d6c7648e791d663b6c7684ea79d4e3c748058ffb1db71a04a9c4eb99d7e0d6c7d98d1b8f261fd40cf82ae9a1b40041ad8eca96573fc41ad8ec6899f340c75c956d1a1a2cac2678f751a360e5c7ad4d1b9a1e0ec4ab74d0f8f7e1cec39e87ff1089133e59583711eb21cec39c87fb1a1e142c26783c906ce3d6c68d8edb019a55240a58f689a37142c3fd83710e761cfc06a83a71eaa1eec68d814b0282017c96982d09a3755241dd800925a1343e5958f592aea3d6c68d83a71db6033439c873f1a1e552a68dcf59165655d47ad83710e7a1ce439f8f550f76346c264850308860b3c958897b077e343e0a58d0e9a371eec7ad873d0e7e3d8c68d84890a1a140c22192d3059d) (q (ReplayFast.packedGroup 6 0xb8416f87c500e6340c7b68e8985fa3a22681c2e905f20bdc6814e79807e0ad24e1ce9f0e7a1cfc283846d1d3e270c73c8f309d4f1f2c1704e9f8a2a342a748d2b313652cae06f8b2a9d1b01e416f4e819cfa3dfc74982ed1eb539f673e82eb05e23a2273ece8d05ee3d526aecd5d02262d0273cc7390e7e0a32718cf631f820bac7c244cf807a09342674d0f80e60b8a686c5171e623c9417482eb05f20bdc7948d0385c20b7c3e280731d49338e03982de891b3acc24649818f8a0b8a427c98106ce55c4427832893031cec39e8d0f24f60ca619489811eaa0be47c8498185e60bac7b643299eb63f1c1778f7e800b0ca400284d50cab1c0c37b83bb88722312194c3bb0caa0ca439d873f07a614640a28b371dae260467140058caa0ca428580050e761cfc68181450296342c68683c49a873d541bd8f749a1b10144bf92a32ab23dc2685c5171e61340e00283bb0caa0ca4202873b0e7a340c685884b1a19346e0a783c49a1b142c7ba8fcb2ab2053c9e94d0b8e761cf469e8ce7105e34ba681c5171dad30360a680610125260639d873f022a0444643465589aa195419485171e71195600284d506520f24381865501d20d9415b86f71302303412688c5085a10fc7894c0d8e7a1ce46068c0711b6302a4c0c00509aa0ca41b883c90caa03a41b28d030a1610144c0848b1e5e145c1944981897a24a44c083bc9a07142c2028fc11f3e03246818fbd09160c9c95c84bc9a071c0c37b842d1189195619483c9000a145c1d0839b07463b5c7948f511e62053c03387bb2a850eee23a83298caa0ca420283bb07961ac4792839507120e3c76b8f2f12e23ca21ddc65507760ca426a800501d21cf439f8365065e1144281465587760ca426a800501d2195426a89c3aad60d0c26a95688cab0d94254873d0e7e14121ddc65507761ce4713465587761cf471683bb11b638aa1ddc4d50caa0eec397c7390e7e270a358c7390e7e0a3a32ac7050e061cf439f85030a0e0cbc25743bb800a135479c8655077610ec22343bb9e0a09341dd465589aa3ce439e873f08d6143479883c70a0d133e95980f2865310e419484d50e0a1c0c37b8425095e10be1a488c886530adc19487391a261cf468c88db1a2d0ca626a82b7065210bc39c873f077612d44e18f38888f1c0c37b88c4885f1cf439f850287771cf439c8c0711be3032194c2b70e7a1ce468288df1a150b4e1ce8446859b018c68f42af8f960b8a067c73b0e7e05cc0a2400589aa133c68184050e761cf416983b1000a033c01c82ad12ae2564958929f12fa0abc166836f1d9e343c765872f06e2212a166cd03099e0b4c00280cf080a00e4156895725624a7c4ac897d055e2574494873b0e7e036416683710652052c1db8153028a3bfc7758f6910990ca61698005019e10142678039055a255c958895912fa340c94f82af059a0dc439d873d10960b4c00280cf080a133c01c82ad12ae4ac44ac897d1a064a7c15782cd06e20f1439e87390e7e142c7a889c30a0d0b361df873b0e7e052c0a9842f258e3baa157c3b1052a0d9c1b282af0caa1ac41668d0f06520efc0a98ef714463b7a194c3bf0296057c39f873b01aa050402f87ff0e7a1ce442287af05a23e342f18ca2859b1cec39e87390e7e3e6403182cd05a2110c3ac83290912140c28583bb0296057c73e46b18e761cfc35880d51a191ac639e873f1a363fd477f81531a860eec244848b0a163f7423185028cab1cec39e8fb71a1e3ebc5118e791ef90abe39d873f06e2195406a8149028a01e40b58f2906e63cba067c00505a60ec42678d03080a1cec39f80cf06ce0d9415783710caa035406881491d2201e41b98e8c8cab0dc439d873d091a49ec32a8ee306e63b7a32ac37506f23df2246cfb706ea3bfa157c48d1f6e3fd475586b101a23bfc4b88f9900921cf439f8e3120061e34157895712b24a7c4be8d430912122c7ee84630ca939f6a8c8ffe9c6301cc18780bd0b2a3ffc0ab8b3681a31cec39f80d0891b1cec39f8d0f091a3ebc7528e3101a23bda718cd0f12e2346c7c8448d8e761cf43c682af12b225f42468e911c6239f44b88e8d1cf30ea493d4e318e761cfc1df814b075a0512246c73b0e7e38c424680d181aa0342246c78d055e25644be848d077938c639d87390bc634b60c08658891b1e34157895912fa12341df4d1b8ffe1cec39e87cb108912360a58e9e819f001416984cf080a033c1a78ecf1cf2343c765878d055e255c958848d0e5f1cbc75d839f109d1cbe39d873f0f6e0b4402f80671d62037c1d28148891b1cec39e873f06e249ec75d83791d62037c39740cf800a0b4c1d884cf1a0610141b780d9091a25644be80cf06e2346c7558b2b1dfe0de47cc8d2d0e761cfc1e28111022a3332696c73d0e7e142c6964d1b86e23472595c73b0e7e1cbe0378148891b0abc24687931fe1033e75780ce8d6305f47a840cf877a033c39f873b0a161cf4283884b0e721cfc7188f50819f142c202873d0e7e0cbc067848d12ae3a0495883a10a060e8c77f84431eb1033e1d18ff4800b0b4c26784050e761cfc3588ea7000a0d3c0678d1b1d5e10bc20284cf05a61ac47538005069e033c68d8eaf077a1cbc1978b2b0a163a02595cec11656153c2464e818e7a1ce439f839b0a063ca4718c46d05212cae39e873f0f760b3c22186558caa) (ReplayFast.packedGroup 6 0x56d63d28366ab67247c0b255b19026172a96bc63525ad56be9609590ab5b1e943cd8598ab57191470d49039222240aad4d29302c5569639b95a4ab4f223446c55a58b4e044c315919704be1a544e7894cab4719143a355a193b6149c2e3559f8f361f9aacec5a7013524ee51180631275566e4848094ab3335dc1d98d34ab2f21dc43992daab2b21d441288c8a5cf07b4973921f08124c7aac9c6472481564646388c510e2488aac7c9e913e91bd64f486f4ab1b169c10d89fd0d2a4a82ac5c19b0c260642ac4c0910431561e0299406ab0b245c17255838eea1dfc4489046ab031db43ba87e6aaff53dc3f34f418eea148c3bd85251e8155f63b787770fd155ee3b389a0aaf30354abbc06f027d1eb602d87acaaeb14a48bb55718a522edaab7d0390a8d55b6810950893c7278c0b2556b886e55a602b82c2aac716543f8468d8c8e1a32aa5c3a124f9552606a813eaa8b53dc514407d85be0b8403e8916aa871b4c33f93db092d54f6072833aaa63156c51545cf853a0a841b245cb8b961b942e75519856e0d92977c58925dd544e25784d70352109c1ff550f8f4e0b0aa86c55b014e167aa79c6490b6d53560898602a99f01bc05c4cfd910221fc67e54bf8d861b445ee54a188c6100aa33c7a900aa4bd2a25c1ed29191a863508712826304c40cc5449a5b21672a1ec8c3280f1eac16153f5929e4c6c7d753ef9146231a9e9c73b0aae28aa9e2c6950c054eae15e836ea74f18a470d538d95762afc01853878b3e50f42ce536b822651ca99ac7a5134116d62ab85b4a5a301cc05e52c78c3e188c2ab865ca57302349fb4bd78ed22f5a2bdc9d50af549ee3198b6ca4df0444131526994e208ca928c015002e04fa8cbc5a70226097c8c5d4150c05437e38e9386a09f223c2ae926ea08f148c33386baa01731543eb8c08a0131cf4332872b11464872803c0fb020200c2801c6d703a24f12800c55f0ca53ffe35286b9111a1b827fec1fb03613fee0ff80809ff347ac8fa8671220d3f968f591ed0b7a47c27eec6a326d53f662ad80809e5f02cc7aa8f2e9fa716842cd879f25e93f36037804901793f2e36e8233016e11fa04dc6610e3a273a04cc0990002026a052c1ff014a08ca7e4c64727e504d609a88430c413f1e32487490d461a9c30e870f04e53ef638e8ff897bf0be45ef4fbb85e655124e0c3db13813ede390938c9f6707c4a6a4faf8da24dc22c0c6fb0b013eae36092689f4f1b049d542dd853e0b727cfc71728913e662b594f29f2b07dca504f918daa501a7c6c6d127dd23e638d94668a3f147c47c4f898f96544a5e6c7252a1d119e03e846685631b445e64295852a0ac2034c04100d13e1635f87172895125e36984969eff1b6ca86453f8daa14fa7bec8a90996115a515c66514553dd630a88489ee31c4c2c0c0e127e901d603a85810ac5298e2d38a629e1f18dc2e78f0f29493db6122873f11521cb43894f69848a09ca7adc5a72a793d6646d8b069eab1dd43b687e89ea3148429293a69e971b4c39193029e8f14943bd85230eea192430e8135108e186a7a0c8470c453cf638888c69e731b7c35d4f3188d221ea77dc2c3144f40d477d8a2723160bdc8234f2f8a42148c36e859e895712ac3894f299292096278dd53106cd3b7e38f8ede9de722347794f17a3d643341ba91d8950714840d981bb0d0a1b5c5414f138e3218a42d3933529493c3e4ef8a189e1b14842918eff81661b742cd4efba06a41448cb82ed23793bde38b94bf29493bce10086ba9ddf12dc11e82549dcb4a7492893529b3307b46cc4ee3a99e098276fc1c5046e413a76dc4b9038a1c7c52d4ed7a1be103c86b4ed1a7024e8a2dac12b0b6a187224bc7230d09125624b86f30929295e3628a56900f1efc40387829d9f1b6c74d4ecd9e623b5c1be8f50891b12347cf8fcb07063b922ebc0550f4a175a765c8db1c4d3b2646d8cd89d8f005400b81489d8335f46bb8ebb91b635ea75bc2a3054212ba759c8610f053ac6033954294470a5c51142ab85560fa2744c0730171358e7448d629d57085c3ec47dd8fba5562752c177072a051274fc4591cfb1f141704e7990aa0fa2686c8df1a6d342e058828c93870c3c4e146b1812a1956484895e888f1e5c73c40058caa00141cb839507920f2c26a873b0e061ce437b88c7104e0d6c32c86b11dae3d4475b8f4102a210ae2fe8b70800b001417484471a1a10e46858e7d08563a267448ea505ee3db2744c2f91d113a4e38188c48e5f1f2c172444789aa111c21c872f08d20014685851705d23c9417582f91e52270c7a34d0b9a161cba2bfc57f112d357e2ca80bc8e5f135422384390e5e3a7c6af80050e7a1cfc7498eaa9d5f313462888db18a53aae174848508b23ca41758f249d3f1cbc7984e9388da140a6b2c22505191cbe6af873d0e7e1cbc28142dd8eea0b740184d639eb63a4c17d8fc69abf1c1438184d50caa0cbc2578429088d350e3e282e49a1b13542234d0380e601bc1d74b2b8fba0ad24e1c7c500e60b92427c7f70655195626a8655109d22b663a8c6d11b631ca427c9c3076200144278d031c6222b42348b2b05d6350c286873d0e723432595c00513860ec445684691a0639f4718884f0e7a1ce47cc8b2b0a1a34366af8d6511b6358a595c37d06ee3b7c5958f7c915b00144e188ad07623432681c2e908b2))))) (q (q (q (ReplayFast.packedGroup 6 0x6642d08079145255143b994f719e20ffc7af42dd89a602cc803810101f6129c0948ffb05ba4fc29f3c23727ce3b0a098c64702615ade39f812d00fa3feab5ad2d905861e842cf56b381be0ceaa6ec2370d921c6ca6e56b19b4a269c70154478d921c6ca2388f8ad5f02cc14083d3033619440c890030dba14fc395961902524c9c26990030cca11ec161836f06ca49f406f84dd006207fc03c95452d5b34ecb55cd352d53236c69e55459d02551451356a781661b742cd859f02de1fa43e28ffaad4b09f493a490b8f1615c404c890b0a695a8ea87836aabe70a74af982c2ad430134b4fc7a105855a7602991cead3719ac33281e4916f22fc45b56998bba0daa934c6d703ae49a2b4bc85907f95a5611f81f704bd55a621f9568ad271e1c3db85730fb55a4618c968f845602e2b46d68d06de552c1b2568d80ae543c161836b0ed2037c1d0833aaa43056481750c7a6c207144fc894904a1150636a8540a183186c30f855f027d42a63c885c50082431c3fa8817147228ec95192ab256601a407a80f90cda031c86082b5080a0714a9090a8a18f1e442e290c725da2462aa3c03d049a03ca8e7c439280d431e8e790c7008244c62e290f7818e03d2845c06706f20b4283ad123226244ba839d07521ee41cc022908aa1ef00f402090f6a26344c4855912920f20df406385c52a8d5a2e89990d70ce244a2b44c88508995a1e0dd8a58a6fb169c31581150c0a4df49af56858e56228c4605683834e0772b40c63728a63e52b3fc88126b553b6a768480acdb13bc446833b101a23627e3c1331f8e09f437d86ff0c3a1adc13942658c6259b43478a1304c959f645788d8aceb1164b3a567b806a1e1c2e296798ae214d2b3bc4a9109959d61d3965186020b7ab23c3fb07fa00843b982e6ac83052cb288e2694bf08f452f553d837a2972a9bc1bd14b1529e11f826284cb099413186932c8150fe10d9291287d4e261dc94a68d1f25449c489e90d1e181aa9ac023005204faa7dd4fb09013f1e13e8fc6a9eb1b34a9a45818e1e16027e6c6bf29e93ef635f964694831b047de480f82d23f32052c6dd01491296407953c88c7118c1cd84a9094a290419d54878e3e54daa3fc72b290d4c4e3179312a4ff1b1493f545d8d8251fa9abc23f022618c4a2e894b26ad59ce2d78810ace32d9446f8b78acdf489c46356058226581430254b3822618c437486930d1e505c37894b2acdb18c4b2f53eb800e157c9f5566b86d6543c1b256698cd619a41ff5667823a2e6ab32cdcf023a353a3b2c76510d9598e2ae861cac5758ac7085661804a00ac291813f0c39597e10d92910226597613282630d324f42b2dc3b716a1596668c859c826b191c09a56578f8e2242adfc1112b7d16d632385b4a95b199ca565651aca23842b2ac7c91091594e2fa85f10b5a196ab28c63916c9593e334887aac9b16b430f564b904e2322a18c5f10be61a04a18564983da3a724e3c92f138d591e38b8672a88b18c46e742d785ae3fea9a6c73b26991bce10d92910de61bbca2245438a861a12b22c0c10fe2289a2edc5e30bb6186aa1fc113287e1a643035643847e49baa26c5ad0c7e51aa9abc951252227a450993570c051ba646c88292712098c37486f10e865134302544f8e32513ab20c6e90e8558fe2d3963d822651129c4c951252227a45099388ac7714f42f65639a0ca46bc17691d0a64b1ab40ff9324ac6f157435d4a6d94da097a04dc89d0135585e2d39616ac6b06f433b563381d2585ab18c01b005a0772b17c87928a958b6985868b0daa4adab15c62d1c3534663d292f49a27344c46d8d18ac531b5ca3486850a8600c2b13d0392859589601c87930565588e810959f24522302b10d0070321587e4da896ca7b71a149ed930aabe31cb408188272be155c6ab88bb2a8a3218ca28561d8322066c3238148ac3707dc13256198dba075c2a055fd879657f2b0bc191033604243128602ac2b21e433f561388d6096a1fbc87107ed584617882ccac1f4a4493b560d87a206621e6c0b5079904d62ab8134abc31934af0535190f24d42b05c5530c4e15dab04d00300614d6e0fb935aa6eb07dc90f82c726e9581e02881deac0b27ac4aa825ea85f169ca1756038fae3452b00c1ed246e097a9d8d3b1093557fe0378030abfb0cbc1b25459a8b217baafdc5df28c157e602581de944b193c51247658eca2922ad4d5a904c557de04e9007032d57d61db8164abe71db401855f18b5a190c2f955ef8f1a0ad2af6c335095d1d561f48755056957ae03c813eab1f14a4ac7945aabd30d94af3cbe7020d15062a08a7117ce045c02e545b8c4e516aaf2d2711619506e2d3941b0b91578e71787d71a4d5786081819aa9470edca5155df876e2d2aaeec651144951bea3789b6a9e7193ca7955db8c1e1aea20fc993083d51c608985a728e2095aaecc94913d5575e3eb8d32ab9f1b0c43495cea83b03c4a0e8fb6ab9f08dc0e284b92089563eac795ceabab14a4ae755d38b4e56eaae8c6451c21573e361871d0ce557360ff9530a783223c9e055cb8e76155c33488890d7557263d28546ab8f155c3238fd2ab8b21dc4398782ab6b1b64ad1454ba56e56d42a555c3901e16daae0c62b249956fe1db8162ab7b47f42e2909aab7718ac30155b98d56236233fc6d30cfd56de36c85570c8a166a253c523094d) (q (ReplayFast.packedGroup 6 0xa161429342954f27c45204a0984364a4411b963e938f1c8433f8f4b0366149ca0d8250934319247e348f1823a098c4a5918a8b6307fc13a812d04e503f605986dd0e5214ec4b3864d2c32166c0e884a701fa16c2465c1a30ce221540e488cb10dd238e0e489c70a711f4e338885514a11c164518f7111b119be22883fa838f068c0e346558ab2167a2adc7a92859106e99985b30c450b965a283b91ac10b762b98b6c854f38ac73688df1ce5069e08d8ecb1c59046e46e88e11cdd0466059828107a60b7423b847b0232136c26284d9023606440ce80a52c39067600b8bda8237046414083d3098a1374a61811b08f63cbc2388477154e195416e80b32bc21b740808e7103ca029410e82e50cd6069c0ce9301068e3f4437b8259944e06a6a7b9508833b5aac69b40a5802a00840f280a482370464262847b1e5e11c423b865505ba0a0405983d32bc21b7408d819d014a08cc0fd83ff0ed61dcc3bc870525b24bd41b295fd002e33920cec0b305020f4c16e865508ee11ec797811b0336191c0c88119098a136c23895e10dba06a490d876b0ee61fa44d0859f0ab6079400b80572bfa052208dc1010cde39c208cc47702322a9c14094c31b49046636e80b305020f4caf082dd08f611c432a8f2f185a39c4080847703ca008417281b3154e03a46928cdf29860464272851102361f4c6ec8e05293e31bc7248d788237372462d8df11cae35a208cc281298611c455382dd01660f4caf081191c9a372462d8cc71be22ea472241198502530c616810108ee0b7432a847b1e5e39c40f2819d03660f4c05995e1154e03a469286dd2b8e11c42858c6519ae37645798e5b15ea3814a4f8e6318de31e411f871d096e233412c893f12864a444c9969511c6106c08d811914120a9c4784c658502530c0d980e91ade333c6e88c651bf608fca808721096e09644a3899e9adf06cc6b74e7181661b74052823303f6401a6b7c8690d8653e44f789990502530c66a8e032a02375a3e9c6dd01660a0466f939903fa139427481e51bb600840d382e504e605bc6b7871d10d24cfc3e99449206935be6e88c651bf635bc72bc3db1c9312dc16391be98f337647028e7118f231ba692c6dd050211dc23d94051a62349469b8c0719e2341438e81c526c212dc11e8c599e5227e2616c47b08e211dc55383d3050202cc0c8819b021219442698e4918b202cc14083d308ee11ec0c88aa7033619442698da52d1a30b266fc3fb25fe06b41194c2d89a60f4c14080b3032211c423d84770dba029461682df19be0e7496c8364985b02cc36e8281046607ec7ee80a507a611dc23d84710322195479784d31c92066c55382dd1cae1624616836500ba52e2616c19b0ca2064408482a519aa30b4b588e6c985b37646168db51ba212dc4cb4e578b3e4b645134e4987a60a0405981912d1a4e6262ccc8918b234da172c2e52af6337a670c1a70495316667c8cf1134e3412553c2dd03e6195416e828101660f4caf08f2f154e07a40fe81fb03fe401c0cd864718b233846398cd9033618940c88109046e097c4a889e912963b8c72496171cad338605986551e5e2a9c0ff81fb200e0a041e9819b0c4a0644084820103fa07a416e88db08ee33845fc8c2f184631d44d384dd187d3386a6e8cd11942336c64b84dd26c2539c6574c598e2e1c6438d8c58954f0a0405983d30dba08cc553810100ae3384269836e99c31b740598281154e005411983d30202064402b801709a6207c670836519cb0a04059961d09b60cea670c3d307420d9266fc86505ca1f142cf4bdb81be59aa553ccdf154e1d9c14080b307a61b7416e8233036611c423b81e500420b9441284d3118640e443191cf0b3a289c3128bda99bf2a9c3cd879d09a6230a553c28108ee02cc36e823305ba0f4caf089a105862a9c2ac859f0f8a337c33581e499bf53dc39e8e812d5234ea553c4d3154d31e60fb94d8954f0a04238847701661b7411982dd03ca008417281a90cd60b0c1e995e1134206cc7978655154e0d9c96092230fd255142ce859f0c4a1ad463c4aa7850211dc05983d32bc21b7411982dd13420794013866b034e06a4553847100420b94161834f050202cc1e995e10dba08cc16e89a103663cbc32a87e9144e16742cf86250d6a11dc9608c7910f6230a63cc86110c62f6e7cf8d32954f0b0c14080b307a6578436e82dd2b8e3cbc32a836f2cd61fa4402859f0b6e1e0c35a86af114a218445c87128e0b02cc3f48bda85bb0b7432ac29d053e1ddc3b780b307a611ec3f48a27154d0b7616e847b1e5d123632a829485bb0a0405990030cca0f4caf086dd2d5e03a408080fb200e129c05281ff0366076423d84712d6a134c29f872b2d4e0cc416e96b72d760d3c6728c790e0a01e424647058e560a040ff847108f602940ec80b32006199436e8fd902de1684514877329ee0ffc3828fd129c131e666f8fd92a8a042463c8ce117fe07dc9f34cdf80fa0b843b987c507fe358c7af8cde99cb0f4c07d86dd01660a0405281d9020207fc23d96b509a61cacaf0853f2d4e0cc4b5d84712bba1994b5c93f119ca1624aa28d6300f95aee1b388c92472229c19d56b98502029405983d32bc211ec29f96a70662134c36e81d902025ad42388665069e4fc40b78ffb091b01f4753848ca7e302940ec81ff2bba02cc80186650dba) (ReplayFast.packedGroup 6 0x68c4b9897911da26d404381f510a201b220dcd4f185e4c146e0922b1b6e12d465081d91bae1b6c11b841b1b9e044cb2f94a7127e254412b825113d21b9438f87210366180c6e98dcb12ce154c6e2441b8e4e228c617823715762afc42186410c8a4aec6e58dc51bba1ad444588870e42488c12b88c1127e250c431929113e657541318dd302124a3420d5325a702095a915cca1260a37040ec8dd70db64c945a887270e8e18949155293a4de4a4cadf522b8e4e30bc722882709e648ac6e58d4f12a203c449295bea6f708dc078862b28e14de6504893ea67f1d1c3928dcaa66348ec6e5532583b2375c98cc2831d9d4c160ec86e99efe375a0eccca103b21ba48bd519bac8618dca2946e988ee4aec9828d8309ce30bc11b8abb157e20a426e8ddd0d92228c9a38dd30dae4a3498c94891b9e5994a5986e923362d4298cc72b10e2218497f930aa33718b48cd53059b0630bc25b84dd1b6d466e3148dc501fa372a0eccca11bba4c146e9918b26322d440ec9327185e1c6c11b8d8309ba466c6db894d252212dc4a08a1304ae1b1c0788dc512ce372a98ccddd11c2370498c81d9836607646c18ddd0d6a30bc11b84dd09ce235c6db84b711f2511c49f86252522098c08486212cc94c6635286b91bba23846e08281110e222c55d8abf046602cc451872b1be21444b3753059942377435a8c2f046e23846e084e711ae4c144a68a1504c6529408496650c4a1882982cc2f0fc24d8423b8d82a45730bc11b84f304c604446a7519b89ba466a90dc1bf14b947e646f8ddea3cb23746ee51ad901216da8d0c8db1bbd466e6db84e72c86353a8c5c8e11b8146069158942a2fb1c4437f89aaa2f737048bcc8e11bb945d612980e922cb209c2f9515d905e227446847178ce21b2c38b893526e632848abc4e922a7377c8a8c8db1bb91c5e33888630962149c4a08717194208dc0f68ec301d2450c6e58baf28f51c5e38b87310136453626d8db681372504293823d04a603a48a184e91b96377c2dd809aa293250447c84b1046e149c8a18dcb0b7e3b8a8a1c72d104e515a89ec5df1255331e309884a91d31eacab447eb8f1659e235bc7bb0ff60e0466346afa5624a7c94a875911d10c7635786a30d6e1aa4a7b831d0b0e1faa899c31b0fd544be897918905ea58e2897c2a505f658e2894c2d12aca1f6288bc23702265802888d1e50ae2412a886c7290a7617b287ec633294943d69f082250cfd43ce0789491148543a603c839d05bd437632c93090cb5435e265931881af035c08350bf8f6e42f63fb8c9ca17719a420050b7910207dc3668113047e42a6989825ea10f35ec1db8b76a107596c6a7507f992e32bc1ed8ca0a0fb41f40a6902c9de71cf4779507b8d764984b2a5079840207f427f507583f64c92839c1f11f6606ec25c8933126a27ec4a086ed0dc609524e6c661274625244e644038032100a838c8a32ad940d604e80b3044251e27f0c6932c1e24fa7ecc71f26f13f4630c81449f8f1cb441394548e9f09e43a74f9f89723d7e38d8a5a9d4b09b475244c1861a350a10fc22f043e1aea22fc07d08be1302797c7932a9d3ca62a986d1139a23f45d44ecb866a00c2758c04b03c93a0644093749ce326749104e63a65652bc7d94e57abb24d4a724c6690d75391645484cd118d36160dd8d849bf7254c90f4df194e24f6a553c1bf154d35a607f8105006134961de897f25ca3ae264ed30511d10aae3a9875f05560ad25a1c39d0f8a4b52598c79f0a9928762de856f0a691d3e36d874e9387110c4c648e3881a1044899475592e64a8c4c587548fa74084153c1a7054d117620c8a1c83930e541cb81c88567055c2fe8b4285530aa48ae8c9d21790aa6154837d070a44da154d0b106f642b20e4c45d13861f0418f83711a4a1444242847f041e089c1158405086210d421182b30fe21fa451485950b1e1e140e48389069641cc2f88dfb1662395c154908302ba45d2154d073055239120e4c3af1c9235a41ab80450fa6068c47182b512ba24bc0e486711be1238e022912f2d1641e42e288e29ad3435c02390a721b20ebc86d83591ad243a2724d12922f242dc871913d229a010c6b44df1a302454485f91331ad2451a3e9d1652292449489c8d6921650aa68398dfb0552053c85390bb216642fc2e287d285670c7c22e8d250a2237c424242a9a0e637ec72b8e492266421c15982a89caf39248398e4505520acc86b88cb22490ace17590a922850aa683a82a90565392689490b722f644f43dd82eb1d61391683888cb20fd2cc68c090bf226645f484391471fc217141758b309bf7455c8af9153119643726f8c0b30fe1374600f80170179105e20b90dd21ae0bac86c4417882e449c1269078882f1054126907d05d641ea20ad15505d644ea203c4171ba237c420a84072221105e6fd8417235a10448cd44178812105c8d04dfba1e643d420590fc9be33744886840f222d374620c8413081a47e26e4c15120f935be12081b09ad31e4c15a8957253e1fdc4744d25863e52dc3e087e899cb47ac8d182eb2385270e23089c299bf08c42cb80c08393068c0e445918b221fc2667c85507cd123601d848d012925b64b68979198f0b44004832a98f324ac3ab859a98cb09f4a614c5b823a586a616c65126f52f6e141934297531b3c9984af580de2f82579c24104e5))) (q (ReplayFast.packedGroup 6 0x30bc0de871f10c62d4409c8dc10276375c393827f0e9904ee2748ddf0c4a18e431b94451b8a372c2d6946b0e5a20a409d8db71152131cb25413b80da2eac617823d22ea227449f894314ca4c6c9f288d0827301b45d583dd1ba630bc09c939d1b6d04e6285809b185e01b45d583dd1ba606f43748b510476375c1498637288a372c09c813b0b5a3db43358f031d0a012c9c6423b90c6377443490d71b05026e617806d17560f746e986e910c62d4411d8dd71246026c6e0939d0e4e36dc4548921899a231204dc10910c613a46ef87350e4e377498b88691b6e360c26888c309ca49f404d816102ca0ec4982409b80da2eac3628c2f037a1c7c04d892092470f745a8806d1756022c67d892303e63702491cb5100da2eac0468dc5010a020c11d8dd707ba374c3628c2f037a1c7c3748109157a2ae484193a31b6e3f1c48f89211246086c3f0931b271e290c29387950d3207acadb8a8b1b9e4f44129508380da2eac0468dc5010a022404186c5185e06f438f8abd157224fc4a1821b263627cc521938f0d3207ac8414fc78476375c37481091f8d420e29387952b6e373c30185a70b5652f27e3cb5100da2eac0468dc5185e3f1c07893309f8f2d440b184f12105290e0368bab265e30ba11dc06d17560f746e986c5185e06f4374810916a22af455c94a51f0a501450b8a1f0f2a36dc98d89271f8e372c11d80e9148637048a1808d010a2a2c0f5932ea28757d42788d4e948730bc0368bab1b6e06f47c2852710c613148a1423b82c2290c044808d010a08e411d94bc9f8f30bc0368bab16a20f746e994a5142a25040de868981e209442588b8a87bb1ba40848863185e01b45d58b5107ba375c344813d1a9e48e494e8fc7142e287c6e089d52636249c8418abb02c603c46e552398c7218dc95c4fc780da2eac365866d185e2af455c929d142a285c50f89d52636249c55d8dcb01e2058c0b083b5011202340428cfb1f8e43760dd80369f8f276c4a0871b21e6503c9a7878f0a6e08e411d94ba9eb7272c29c468980da2eac6eb8863185e2d446e7944521ba4a7450b931b0d1206cc7ad8dcb1ed34c24a1b4f5b80da2eac617929d143e249c50a89db1426086c07885a7283656ec7ad81610a4e15446e280830daa166a344c06d175630bca22929d142e4c6c4ea8a1513b6284c10d8dcf10c62aec6e5941b1eb6149c6e286d50d112aee431806d17564c2439493f687bb1ba443186d30e4619fc1ee8abb2486370255dc4b10cca1cfc6178abb157e12d425c8db71b06091491c88a91f8e207c38980e10b6e04ec0e943dd90c63d2c33f81b30a4e1c8c36986e9021230bc5a883dd04a22514a2489251b9e04f4a388dc12106058c312874687bb218c33f81b3185e01b45d58b5101e2372c9848dc5011a4e5c4318b51185e03c46e593091b8a19fc0d986d30dd20f746db823d04aa1b949218f691b81490e13f932c87bb2d444318f4b0cfe1c8c39f824507b93da65a8806d175602340848211126624e410d89251ed204f46e7862f27d93da65a88d4f28ae57d2374c86316a21ba47b48ddd293e36dc92182450cfe06cc7a587230e7e30bc5a888a907ba4e6c128524380da2eaca4f8db70cfe06cc7a585271286512498d8dcf0422020c0468dc509ea13c492143dd8cca22a43898c2f01d203c46e584cd0ba20f74a18549f9e9619fc02c87230da630bca388dc1096a23746ef96850e8e1774a4286251b9619140789491938e373aa38c27f27c150dea1b8dc4a8af189496752d780da2eac2a885571b8a1b3c96b5449928a277c4a189d500da2eac617941b1b964c246e286cf011a18bc507541b8e4203c4ae04f698dd21c9c7b48ddca67f1cd438f8661047a4e8c44e94c49ed31ba46e98f691b8201b45d586c5185e06f438f886316a221a46c190d71b6e08f49d184b5273a23744a18083011a377c4f98dc511464e3c36c923b1182149c3a38dcb102656dc31294a928393da6431827f0e4e37744348d83265a134435388c50e2209ca374cb511bae1ba46e9944916a2375c99f94051b6e30bc0368bab0e361b2c3a18a1726360a4ca0d8f68a8934cfc6e994052299506e0f4932ea80b30bc0368bab037a1c6c3658743142a2504398823d274609546e084b101351ba66eb86e922ae37029fbcdc5011a4e849fb52b99b964c246e251f98e561c4a374cdd716a24cfc617806d17561c6c3658743142e4c6c4ea8a1512821ba46db84f523f11ba64318c2f00da2eac11e84b525f23edc0d98dcb26121ca495c8dc480db1ba403691e51bbd4cfe99f86391b891ba66e091a10dd14fc623a8cfaa7cf149c0d9940ea67f18dca2292451b95026e3f08c2f0cee4e3c431809aa60b30bc07480f11b96209c1b5522b83664d3a8d0cddd234201b6036922b09d23702915d22b22f2375a915c06d03b309e4767406d83b2375c036931916a101b60ec8dd70db601b431288518e4e1d1a036cc2f260a37049158db7096a32840ec8dd70db608dc03688511a9e497c6e5872101e2095c9bd893f1b9e4a444218263021252c430f4851985e08dc94980f1267d01b6982922b00da106e1b884fe80db30bc9828dc1245636dc25a8ca103b2375c11b88cd157a2ae420d80ef01e203ac6e5864b0c8237146e785530226597ca53893f129a25444d289e90c0e53543fc86ef0dca126c24c92f90656) (q (ReplayFast.packedGroup 6 0x1b45d58b51185e0f746e580f10a56360c25c895b83761a069cb82508a57042c6e0806d17561b4461783dd1b961c84003809b0a56084449a89410fc24be4b1a8db71efa374a295c06d175630bc0d981bd2c2a374a1eec10b1b82001c04d8c2f00da2eac5a885b92476371404683dd1ba61b4c5e68dcf1bba14ac6c18681124708440d996148d0301b45d58dc50aa62d4404686cf000e24e493c85770a4e172643c8f4a8a57154c04686cf097206ec1088935127225044c8927904a210842bb857926ba03bc3c68295291614e21eecb5100da2eac003923b1b8a0234367809b185e1c7c0de81b593e258d2085c007185e01b45d58b5102160f740da8dcf24763714046852b04fe445c650452b985e026c0368bab16a24f846e98ddd0e3e58d44fa927903e64d7467d41b58e4a1904087c09b16a201b45d58c2f259e1d346e9827f252e3282085cc2f021636dc11e8007013601b45d58b511b9605846e9810f127e4a44a3893a51941043e6178721047a01b45d5934f26a606cc0874161837a1b14a43410b8216001c0368bab09b632840f683dd036a48dc0b041b596a201b45d5808d03690f760368bab0d9e06d691d8dc482c3001c6178b5100da2eac04d92971ba61c8c369823703da523412f8dcf02120444320924524da4fac6a7410b985e2d440368bab0136136c65092971ba608dc0f680071b96042c6e286cf011a49540368bab185e06cc0dd810fac2a360a085c4db19422d446e58c2f00da2eac04d92971ba6001c39186d30216043cad18dce821f03c4504891f291d042e26d8ca102162d440368bab185e022c67d90dd00da2eac5a8808b19f6020c6e58c2f01364a5c6e980070b9203c411b934f127e28246e7864512b656dc2ab8f91020e1a0483b410b96a230bc6e580f100da2eac11b81ed0212097c4a68951128224949a781610376022c9f88d82800f30bc0368bab1bae1c6c085810f000e360c772914c800f026c0368bab185e375c38d86cb253a28543f096351ba6001c6e58729142e27545a883dd261206d46e281b328650f7604d806d175630bc6eb871b0d964a7450a87e12c6a21e46e941b5813601b45d58c2f1bae1c6c365929d142a1f84b1a8dd3000e372c50b931b1ed22d42087c0071b96026c0368bab185e375c38d86cb253a28543f096351ba62d446e081b51b06135408741b580da2eac617929d143e26fc50b931b142a250425c81bb04a208440ac850e821f37043948c2f021e12d46db88272c5d043e0368293013621e48b9410b800e372c0368bab185e375c94e8a172636284c9488b51194207b411b948d04be373c084924517523712003c09b00da2eac6178dd70e361b2c94e8a150fc258d46e9894116a203c41ee80071d8606ec43c8d82800f01b45d58c2f1bae4a7450a894116a232840038db7047a455c7db84b51b81001e0368bab185e375c38d86cb253a28545a880f113b6250400390f304a2204c2589435185e01b45d58dd7253a2854365871b01361f84b1a872b1ba5001e003809b00da2eac6178dd70e361b2c94e8a150fc258d46e981b303760fac6c1400799420f742dc806d175630bc6eb929d143e249c5a88abd1572371432e808d1b9a248c01989c90ab601240289063207a001c814852b1a9e06ec0da810b021e4fe415a49c9994201b46178dd716a216e432e80f11391248e5a88c2f01e216e432e806d1756375c94e8a1f124e37140468dcd2a22248c08389c9a10a455c149492396a201b45d58dc5011a007c00b80bb000e40546a780d906ea412a1eecb51185e03c42dc8dd7013601b45d583dd1b8a197404690a520d6012405d86e9803e041a1eec09b00da2eac617871b0d964a7450a87e12c6a374c5a886d50e564c2c9f39302813730bc0368bab16a2218c04d8ca103da08dc1ee86e9011a37144918dd70e364a745098a152522250412f814d0272094c6e981b30daa37ba491cb5100da2eac374808d1b8a020c1ee809b1942218c9988c2f046e01b45d580f10b92374c0de86c5148a04e4293893f2b6e28246e745c9985e03c4390823700da2eac0f68f4b0cfe149c0d9940f269e25344a2944904be277c6e781090b92169491f46e987ba30bc04d8ca1046e01b45d581ed10c62d443748dd31246372c39080f113923d2c33f85270366503c9a7894d13a624d44a2944904be084c4ef8dcf02121b3c2e492d71b8a169491e49c9985e248c6e5872107ba026c650806d175607b44e48dd692472d4404d8ca107ba1ba46e9806d175607b44318c2f261237143678923042606cc33f8abb1bae27545d6492396a2026c65083dd0dd2374c4319309185e08dc0368bab03da24cc98d9291142e523412f929d1b9e04240888dd724da19046a7867f0abe4ff400346e9985e08dc0368bab03da1c7c0de86c5042624cc49a931b252225043f08a17291a04e49a7938f253a373c0748dcb0a4e375c2d687250c8217ba1eecc2f0136328411b806d175607b44318b5107ba1ba46e981bd0d8a084c49989352522250412f815102711ba65a888630c4a48e49678dd687bb30bc11b806d175607b4046815b02aa371412f894d128204e46e992392612375c6e5922b0cfd04e638f81bd04a5026e5a8806d1756026c09c808d1b8a189411d93bf1bad08ee6ee813b91c2236c6e084e91bbd04e604d862500da2eac1ee8dd30d8a) (ReplayFast.packedGroup 6 0x198438e852911fe27ec34e89db13a227a41ea427b84f62654a6193e113421cd44d484e109ca490c39386bd0e9a18940368d7b1ada35c46b38d6b03e2221433085530a5223fc4fd87e113a25414aea49a9935213945cd4c1989ca13a460f88db1af926a623b84db09ca13a44d48d5b1ab2236c7bf8d549353138427284e91352354c6a88f7f11b635324d4c4e5183226a46a44c1f9d7635fa4d4c4e909ca33a44d48c1c9833139460c8c1f1efe351260fcc1909ca13a446d8d4a983333a427284e91b02307c6748d8109ca236c7bf8c1899d3138427284e926c635bc5568ce89adf354c46d8d5099d313a427284db26c633a46ad88db1ab133a66ba847b09ca138427484db04f64d8c23b8d730cca1cfc36b807d03fa560c288851525861cac9b88d4b19d20f6c25b905304664c2c99e96971add414e11392ff20a6479c17891bea6e34d8c2728eba9aeb13a42729363183e236c60e4d739aea236c6b9536389ca3dfc6bb49a99b0226a46bf535ba0760bc48c353598e5a4d329a3c2730e1e4c3a989c0f128ed49964519622821f21cc0874765821602143ca8764a32f07c49104f7193b217324ebc2451ee10f56b05808307a906d60de871f0d9a275c9bf88950369233e38f86cf24ca021211dc11304751bb6989890d0dda523234ac721046e1cd42d3862b232e5234b028695129a233c4e7533b846e4de49a7533193f627bcaea4ba9822618bc2a981ed28522ea2142c72505094b5e44092d72c354c1638f9358a5d71c84078823729a6487a96bc1f72625278e08a89e2a57309b40a2529d803658c4aa15295896e08f4a689394a4ab08dc47c8a3d04c148fe2ca865ca47b1bf4408523983e228fa91bd2a5052948ae38c9680a4371c6c11b9453243d4796a8589e6a31746049d147eb80761faa8bdc8792d0945e64e48ba884bf097c50986930e8545d68dc90cb06fe475a8abc7c90c3221228a9c3a91d4d45469d08496a29b07c45d45149846e1b14a9e51438d963eca899c1f126e144a69ad94ff1f2943ce11f8e80a1bb08a410e86baa1830b84753888b257542a6015802f049652b2201c8790e560fac345962d290a100c2205077910241da852c4b7268d26a69ca823d096e26a44a38fd89f5702440de8faaa0ef071483b508381164ea283bc71f27bd41cea37850ea0d70a1c99d5063822650fcad9504b847e5802814c71f2a6d4056390937a8e2f1b1438b4aa7811a2a9a7e6d25b25d64e8a7e3c8c7086a23027c8c23714b93db643193829ed31ccc79449e3811a278c5d44ec38d9a4c4a74ecfd9127e25044cc89a31372111424a8e7986e6143a6f7c7190e85377e1db882f26f937762a990729ba71c84b434dcf886658526e6c51727c1127624e842307f937061bf8067252a047c48e896a9b0716248994d4fa182051269fcd611aee34364708d7a9943177c9774c2f84ba047a5e9c79f28592eb61c982ae88c31aec230958497571b5c9814b5188b23a9a160c04505812af6038822101712aee0d18e7895731cf41534a518f6e44a2527c319044e121a521c04f290927d62e2867117a527c63388045034621542088a4e93a719c40228855082229424e4d3630a1d1c5e11f921a8de30e44af5460793ca2534b2e46039a1a34fa2b4c7990a6e14aea45829489a31c7c0de84b514b10fbe10386ba87bb254ca2043d58aa6169cb19924c847707dc44290a88277154c3178606821f22941f7409b8e5a209c7224085837a4e3a036c085036630bc0368bab037a374c6ee81bb1b0658546eb918b00da2eac61780850376360c26881b3037a374cb0a810f1bad02160038c2f010a375c393809b1b820a1c616932d27c21d344ca8ddd1b8a1af46e986250c92372c38f8dcf148214a42d3855313de27d47d3821b24f2277c3eb86032c16493467d8109010603a41ea8190813702146eb8727000e01b45d58c2f23ca377c6168dc50136328413e93e1132a13d46e98dcb1b6e290492b93a2813730bc11b806d175602146eb8727000e30b46e286cf14b902168bd8085127e4a4404d8db722a601b45d584e925c63282042c0851ba601b45d58c2f0e36026c6db823d26a609546c184b1021f45446ef88a308ad026e26e9152810b01b45d586cb185e1c6c042893512821f847e6938f10c6026c65081ed1d8603a48a4409ba2f237048a68c2f0e3601b45d586cb010a24d43f0938f1f9a250411e871704a902160368bab148607b411d8ca0800f2d440038625010a4b3c6eb86390c6e51146e28dcb0b5a209c88640859ba637740428dd700da2eac04d8c2f16a24a5c09d8ca0810b01b45d586c5013630bc38f81bd0cee27e44a48b51252e32840428ddd1b8223749d18ddf09ea36da085c71f2c69021639380070c4a043a003cddd16a230bc0368bab0a5602346e280851b06001c0d981bd07d6374a003c0851b0601b45d586d116a230bc1ee8dcb01e2042c6e08007013615a425a8db70e4e3df47228dd31026521c37893e28ad302146c18b5100da2eac295808d1b8a1b4461783dd1b9603c43908007013609444a189f32c6a374c967864510f25242042cb5100da2eac295808d1b8a0214044810b1b8230bc1ee8dcb01e2001c04d8abd157212e40dd90c704a2374c49f8943128a4b3c10d89932636277c32284211d3a373c34c81eb0b4e506cadd8799021a15a2295c10b1b82)))) (q (q (ReplayFast.packedGroup 6 0x12ac35d9233a46613fa8fbc29515ca4802256c7fb07020b3495f832a895712b425551e7806a056c04a4aff860e2bfa8e8cb75076e35da8ddc81327dd46be2b88536945f28bc15a519581aa05bc3098079254928ce3c387b114664ffc3ed4d7584461ba49fe42b386fa0aca16ec15f05b9242e01d890a833b03540ce4b7f808e2dfa606c0351819306636894de950b037c60c4a1d89ba35d24f8c79513e10b5e3678a848147028c16b4569808e15a2042c6c5010904c63c88a1c81430284098518983125a42008c7930021099608982648a731e6429c4b5187522d4255dc41115751276228849ca27b05bc89e518382d255e2085c6c50215337e18f8cde85831e541604e9f861a3a7a6bfc3a32ced22c62928d7e87ef22c41fb4f419e8200ba7a3cf47005d16063838580982f013460b40e581ca570a7a8cf51005d453e39496289517147454551458e5650c289ac6d114b93d66399958c9e1f1c647874db18dae51fa6bfd661005d2226365937287ef22241fb4539808e14e26b3c22b0641334e51e8fb6975b1c6c8f3485390a6206a5bfc79916fe0a5257fc07317592bde31a881695e31404003850895d301542eb85e919a65212573c3ab2abd2b963c9921895a70dd4066884e959f2b2c5c98f2e959700fc2e0815101e9150e3948542958b2b14565919505e646ba565c2ef05d647da562d1d123760be48c44ac3a75a2f8a55fc7932aad2ade1d2955c95632ac48a2837722692ac61bd8373229d2aae89d915506f645c2552c11d04c52a5636186610e66154c9984a858c5e50aa3bdc7270e9a214436d8288805f4bdc57f802f0ef613745428af08ef700bc3b6cd6715fd00be01792f70ef64e5c3938adb1efe4c5c9f0876d10c611a48c1477b805e4bdc3bd877509e63a6c42481b58d4a4aea017d2f7152a13bc55f8a9925ee13340da8aff005e4bdc54a93711b6208d490f9291136e2b94552850f110207dc4a7899d089a13cc017825d15ca1dec0158775004a05245578849023a0dec86a4aa59b6208d490f8951124a1c9c27788a90962143425c92e1118e2ad4431882709e63df48c18ae3155e2f6c08e935f14f92a569cb81b5836a2b6a542c8e115b506d657f81b511b64bdc26e8b06836b4bdc26388a9005e2bc43938f7f050e23149e88a89153229f4431929715d100be0da8acb277e2b0c5628a9d15fe13b454a8a851afe2b9c0de801d005e077c3688ab72a5622040f894df10c621a44998ab11332132c555844d08920b1c1ec8aa4958b4e3454e4ac3953a1cfc0fe8ac3158a2b3c36d84ed2b052b3e5628a9d1586136c9df8aff15ee2b4a562ca9d09ea2b0e54e93bf036a2b1436d82791d3606d45678aff1eb223745614f598e7e1b6c7ac53bfa77e2a729efc88103e227ea21fd303087e1a126bfc72b1afd4efe57f88e115b62bfc46d81b509b613a45674db18e72149433387271b614e6e11b8262955713c4555538d8e4e35fa97bc1b515954ba610f828ca1c707b411b94aa84bf1c6c11b863102261a3ca1f825e836b06d457f4adf850e4f820eec287132906d60ee848915ca2b7c0da4f558dba148429185990b3602dc7aa4d758e7a35d256fc6c911b62a64583873d09d2138c4518a9d00da42a490d872d0c522b8a0dac1dd15ca2bc47bf8a891532148400e802f27a21c9c0ef8ae929922a7413f874d284a1894ac08adf037a438c87385710369446e36a90698e56148400e802f0d0a4efc9814f5989d213849cd4d679eb22bc257bc8dd15ed077657f911b15b607749bc8a990cce148c36c90691ace2a24779938c9acf134446e8a9d160e22346b3506980da237458392f7151207c483441dd95d2446c56d8aff003a1b54290872b0d0a00bc981887903ba2374583848925d24de288dd11b27432b6c9bccaff26e32384578511b95b64e84ac0848915be2bfc9748a99047a12d4366801d005e2a249e88ae903be1c7c0de93790cea4e749b88ae30ade15c453e864f22354f46290801d005e125c7a593bf90f207729d0d39715b54e6e0fe9582a72f2bfc9c6c8dd160d4dee13e8994a6f31c842948674a6e302349d453658e4250729b1c6670a461b5c77952ff8db60a0c9964a2584fa2892750cea11b414bde24492e98e7a1c9c451936721514a961d58142a3cf514ca3d47118e2223028c5c1ed2b4941a68c58a989bdf18a46f74aa588820adc5525053846e403697b93729aff22a46bf4f3da72e4d3a772c2791d353aee36b86849aff1cfc12294ac8edb131c4548521003a1dfc017876d118a077424b887a9aeb13a445190a89ae70c5cb504d6f846e2ebc9124d678e7e08248234d5b846e41a4a3d4d598e121c0c35d48158fea1e4c40a92a52aad354e5bc8cdb0226397a6a6c6ff1e79352e38d8ee49a9353bc4634d458f461e0a674c39125a91e263c485710581307e05a960c983309b41d09576982f0c4c8e740078a2e001c27284e91d8109ee25b9329038a4d92003d43b000e13946b3400789ca13a46be8c190cc2305c13d84e109ca1cd40038b45110a35ec7bf872717361d340f88c1f1ad619047948d6c983f1a7460d4c19a7c213946b84c1789b630562728d5698271b049748a40948b10dc90b83649353053c80648ff982630542948c168d3b08f4367852901e206f452243d58e660f5213dc4e509d235f460c84e504f635da1eac6270aa6) (q (ReplayFast.packedGroup 6 0x3b84a1f87af0f6e1da47bd46099f5a3a3c01c82fb28762584505878d0c123ea432893348c1318ec747803905f650ec4b08a0b0f1a130c7ce815b02aa3af4770835b1f625a4c3044769860a33a2328cfad0c76052c747803905f650ec4af890909863e7404386511dc2018404b8f2d041e146c14946519f5a18ec0a58e8f05f6021c651946f254a3af231dce8f00720beca1d89611416257c48492b30f1a130c7ce80870c763ea43288fb50ed2025403080631dc23dec18287cb19d11da6747856527ce3af43b485b901ea031c770817b29691da62b293f10cb91946747803909863e743c682fb2876257c4848961141618ec7d487b1287d18ee2b9809500c2018c77086099ef60c1467487af0fb5130e747803905ee50ec4ab896112b24ac4505897d09863ea40af86091f6a18f41df8f7b06e23a7c7d6878d0ae63afa304ce8f09863ea40af803905ee50ec4ac897d12c2282c4af89ed121239dc32f863b1f5a15cc30487df11c20f1231dce8f09863ea40af803905ee50ec4af89090cca1efc31d93f7053e006c7bd8063012a15942b78b311f4918ee74784c31f52057c01c82f7287625644be895f121211f41d88087054a1994354869f1f620da40988fa5078a1e7c02a93e30a1615347e9820f02060a4c79644c39d1e00e417b943b12b225f41d884c30ed23eb431d86511dc2054c3d987b51ef51ece1bc83be8ca3130c31d8565010e184c328865a8c773a3c1d884c30ed23eb47da87b302a618ec77044c39d1e00e417b943b12be24241d882a527ca3b842618ebd06d2056404a80631ef62cbca49863a89873a3c17b80392876257c48493e51dc2021c0b784c328de328c31dcfad1d1e51647da44c385ee00e4a1d895f12124f94770896114161e3426140f38f6e1f6a043ce8f00720a94a0e8f9d05ee50ec4af89611212282c31d80871f5a1e343b493e501e63b841908b2f232a4cd675f8fb4965f0a9475e8369292655447da4769854a4f9ca22836881e73a3ca0e80871f5a1e347ce863b00720bdca1d89611416257c48493e51dc203cc2618ebd02b22cbc328c1791e59130e3ed87b70f623dec8ca8fb481e750747ce8e8f05ee00e4a1d895f12124f9477080870c761aa434f86510c96167c89e80391f3a0bdca1d895f12124acc15286651d7a0da40ac9335012a02645b98f0b001206f407940879f3a00e417b943b12be24244ab92b1010e4f9477084c328a63ed2261c2f7007250ec4af890927ca3b8431d847d12ba24a430994371ef6018c04a8097029605641078ebd0ed23c2c26188d328df16e42ef8b7f1f49130e2c48fa50f320b0429b8fb9037a06fc9ff84351f4614342615437861a2b9a043cf9d286e018403180871dc23dec3d9830d28932b9c7da54378aca3e7431d803905ee50ec4b088fb12be24244ab92b1286e052c0ac8153011a3af477093e31f4a1e64a248fb128b23ed43df8613232a3dec46985b92a82205c16887f306e22122a2cc03905ee50ec4ab92b128a718f47bd83a71d3d512601c82f7287625644be895725620d8c2f18fa30cae14343098fb50c7a3dec1de83711d3d50de7ce803905ee50ec4af890901261ecc7da87bf2b3e18ec1528369041e199437c869f0e9606143b48b73163a06f478547b5861a2d423d9c03905ee50ec4ac897d12ae4ac431e8f7b061a1f141df837106fa4b54770463d86f6584231dc6f90d3e1d1a304c15f05ee00e43c6857327ca1f6c3ef863b012a026431e87b10f6a1ecc36885a703de24344f38608a83b3a3ca1b941d05d20c6c1828fad1ef61edc01c943b12c2282c3c686f90d3e50fc3a354458cca15942b88fa50bba5722a1fc7090cd2199437c87db11d615942b88fb91f4a1ea4a36887b0bba3f1aa1bc6f90d3e146c3a5541d9d1e5074a1b543ba4320ab43cb878d080a3ee49ff8fac859b0dc41cc83911f6a0b347bd543787ae1c2437c9431166e4a9475e835706b6231aa19c7bf27ed50c6176838f1ef5507637c869f28394f9e33293e69d63199433584331d6146268c48f2ca8571164671542982ee3cb2a0ec74b031e1d1aa02c51b1e594ffe33486650f3a21ea9fec22b1e594fe63388f0a8837422c168841b1dc14fde33486670f3652629f8c18f1e594fae02486a90d3e02fc05c81810b314f9e2b285710ae63e94afd8fa8a7cb01840a98094a7c7199402a8b31194215947d4815f01314efe028969aa71b05f4796441b84da106a925c7070cca1be492552a5829a05647708f2d01ae3e72925d4590a91088e1118f2c9d4b0124333866b01aa57fa469c657250a3ea2111c6650cd6088c0ef47698cca19acb0346a18d3e1a823a2c7bb1d72587c4194611a56e23a498145198ece1da442344a18c7238ba133c025005604fa06bd38d04da05dc1ca851905120f5c9df80d708e6141a06bc26d072a1464752873b0c2205dc14787450d560a2436d860d0d724a9491983d70c824d04928924b1116221c469826701ae1284011802527c6488c1b653e386aa0aec4089332a77f09b40bb8395271a4d0428c93bf0a0e59f427f53bf84da0e5428c8177051211cc1eb53ada446391299cc6c126714e3613681770a324e3414752878dba02dc9435397846e56a29c6c26d0a3205dc3bd53718ef60a3a9afc021004e04fa998d6530cb9492e925860d0e8d4bde9a08746a57f13fcad38504a54b) (ReplayFast.packedGroup 6 0xbc47bd440180963d5c21b81cb8cd619a4384870b039610ac25741cb8cd219ac2008fa11f460d447ce804b1eae072c221840b1d7a11647bd841b009a015c7478f0b05e2093420482b91801106e75e83511f3a012c7ab96a30c760c4c7d68e8f02b200d4261440b88363a3c0258f5706c23ec4029844306a23e7431d84591f5a3dec17e878727ce018c3db95672791072e334866b08023e847d1804b1eae199420581cb1d7a106c0258f5700a6170c31dc3152d3d170e747804b1eae3eb49f38d970cca1aa434f859f0b42177c3d6441b80963d5c1b0804b1eae1c2437c8c171191072e1a8804b1eae03a40e58e8f009a0c4cb5141cb81d219a433584011f423e8c1a8804b1eae106c7bd81cb0602170c02b966a8b87012c7ab830106a23e747d180e91e160934600966b05fa00546a18fac8397012c7ab83010395106e01a83511f3a05647d180e90cd219ac2008fa100963d5c332841b0817102ca948fb888370d447ce82f10106012c7ab86650d521a7c2e1863b03e6106c3d692a92d32168220dcfad0f6e0d447ce82f100c63e942b8809512023cb4958841a8c773eb4041804b1eae1aa434f92d91f4a167c2b88cec8b87012c7ab86650f42170c18a93ff2ad63e9467793f91f71170e1a8804b1eae0a7433486670cca1eb495492d9293a20841b544c386a23e74178806300963d5c33293c912d6242404a85650ae24aa47d2435180963d5c188804b1eae19a43358351084a10ae22883fe86a3012c7ab835506a21c2437c955b00963d5c1a88fa31f42072c384870b095e0d547d883531d7a1c1c37c92d91f4a17d42e28d87085614546c8442b8df21c1c96c85f5096a30820e5c04b1eae10242058f0b11d23ee2043c04d0cca19ac21b822703c5012e043804b1e15021e79684c31dc2010c2158fad010e072c18c81890a36170c7bd82ef0f6e019ca1d895725620b441b883d68b87021c0c483190a360b061c783d68397021c11584c31dc2072c7dc804308563eb41528f9d05820be4024817d2876255c958854d1ef60c2c744454d8f6e422a261c1cb1f72010c2158fad010e0a94261854d1e5a08ac2e18f9d05f250ec4b08a0b058201247529419053e15940e68f7a8b87021c11582a5098601bc2158fad0632146c06093eb0aca3af41eb839907223ed47bd82ef2aa1153604381cb1f7201bc0218665009e517c2b2918908563eb43c680871f3a0be4a1d89610a9a282c7bd8ebf06165122261c17302d20b061b288bb06d1072e04381cb058205c479643f1809e3462160c1cb008610ac7d6878d08320ad44af847d010e0fc42618fa5058215b47d4818b1e59130e043870b0e0e199c335804f0a9a3dec14f8073200e4f721f8c1cb07e2021a0e5c04308563eb43c68419056a255c958808703963e942618f7b0a9a0c642e1454d88563eb43db82ef010e013c4b08a0b12ae4ac415286651f3a422c770863b0a9a15940e6463b8ede1e9475283688b8710ac7d687b705de18ec770806721160b442e18f9c8c77021c027863a8987021c027830b00e64ff405c41cd8f1a0bbc07941cb808610ac7d6878d08320ad44af847d12ba24bc4ab92b1010e0a9433486650cd619c424f82c116e615940e682e906320c2c7ce8f7b0f6e422c77084c32832012475e80f10396002c0d193c91f42110c1ff860988460d92261c08706160c6421582a51ace3cb20e6c5b90cca07345b9442b810e199418f95391f4a011c3cc84c300963c2c21582231f7219c45b98419056a257c23e8931093e0b042dc8565039b03046e8820f039a03c45d28ebc844710d49ff404b810e012c111442b8986021c18f842b1f5216549fe80c08857130c043831f054a1c1c35486250c123e741b283670ca23b8430e81570bca10ac7da4651810e0124261831f0c774ff4a6746098c4a021c33295391f4a011c3cc8fa308260ad44af847d2566130c38386f90c1218ec75e85ef049a16fc62e463b8e0e1be4024835b01aa17b408346098c4a3e9438386a90df23b8430e86091d7a0d6c7d885ed0b7a14d42b288d28c13054406395468987021c26186652a723e9479682a5010e18247858ebd0296011c0c5818902e23ea41b483651dc216fc45d80c71f7203d4956849e8c13199433582272bf1130e9c6808687e3062479642cd831a06041b440878e0e1aa437c869f1d1e182431d8fa9059a3b840aa83f1010e1e6c3cf8fb10bda3e942cd85bd0ade2daa043c6091d1e021c1768f7b0f8a130c7ce831b0fd1021e1f8863b1f523a3c1668ee102aa018435487070c3a130c7ce86090636021c01c943b16662cd44af862d2b350fc631d8fa91d1e0b34770815500c200e41f885650ca21ac4a1d46518c12130c7ce83cb1d1e0bb474f8f7a87e318242618f9d06361fc2166c4c31f3a50a4747860909863e744c38f7b05da194401c943b12ae4ac416683f08ca3130ca028f9c8c77130c7ce860906363a3c01c863b02f6261c7bd82ed2876255c95882cd280a0f5a31dc4c31f3a501430484c31f3a0c6c04387070d5219441eb863b0ed23e943ef85650f6a196a3efc7070d522dfc2dc86590f6b0e5c31147698e0e1aa42c4879f1b06196c3df86228ca3130c9f88f9c8c773a3c2618f9d0c120c6ca1883d68c13130c7ce8e8f00723eb43c682fb2876257c4b08909141618ec304857327ce02347d48ebd181a))) (q (q (ReplayFast.packedGroup 6 0xec407483c10296056473f822306c90d461d58400824f0dc41bb83751e3e1004769411f8962032419183b101d210141268365056e300c08f83b50766551c74884ba823f03241938a4712ee0ee4267400b8e121c2c19183d900ca12c425780e9091603241d8840506e60c9c4bb92b300160934523954707720d9415b8c0280171014032848b01920dcc193897313164b94005844312ee247416287090e160c8c1ec84b1095e0ec408f8f1f0c7a39fc0938f0304560b5476983af06a10b5613681710511047e08f81278a2e3c0a08fc40500ca122c1b980c9064e25cc4c592e50016110c074811f029605640a78e7f1da63c0c11592b480170f8c1f2800b0eb60b5208fc48b06e60c9c4bb891d0e121c2c19183d9096212bc1d886690cce049c7698067023e097428184ff0a1a0d9415f8ac125b5049e384870b06460f6425884af09160ec4333866b075a2aa459f84ff06ca0af4093406580ca0a9419183b101d213541b242ab8f960ea417342998cd2199ca4d424f84da1be434f92f7051d078e1818d0e80cb0324155806503c61fec043897312ee4acc064832305320ec407484050cca10c421c83011e2a3fdc01e81a3049e3f8c3d685b906d603d42ee815d1fcd093e42a898b0a3a1e5447a929b0f5e17da0f1c43106022d447f940658556078c2488493091210147b08f07086a11647bb885500ca093c1bb83751ee6096c76c424f9d3e3dac44a8d7a82471fec04387b112f226d441840659ec2144422c81a3007a39d416280c90cbe0dc41d483a71ee63b643fd8087029e25cc4bb897913164acc48e89b507ce4c1c127835d0a06097408f812300be01942ff84c113fe3dac4cf87b12d1220c21aec7092b710aae15584d51ec10b3e1798f6a8557078c24480c9080a10c421c8f151f063fdc0d1837306ba0aac221846b199e23cc4b48975109e021ca9f8fef1fe61d642f282cf05e63faa1aec5171e6d0aae2188f8306e6032419183b1055620a4043897312ee4b9448e863d06ba3cdc02683130456106c1d78ee906a313fc0a78067185d0aae1b9829d06460ec407486690cce3fcc15b82bf06d61ffca1987831fd61ebc17982ab25b6339a155c37301922bc428183ad04ba3ba40a78dc083c703241a881e3055610c421c8f151f063fdc1b98abb25f60c9a155cf531ec23c1c1b98435064e3ddc4b9898b1575078e0648405054a00fc15581a303c50d461a880c9080a078c01e81a30556102c7b08973086a262c55d8f7688170c9c7bc83711db210040438f7288031f2cb0992d485570aac3aa832c83c703242028f151e0e10d401f8f210f2e0ad44ab929f03c6021c78f435186a210c478a435181920a6401e81a306a2263c4798975065a0c9c3b0837111ea017c22c965086a3068c01e80c906460a64074840507d226343b1875f065a25cc476805f06a20c04221805f074e0b7a1aec4311d2d0d4614f870b0e0e199c33580e7057a00c20f1d29f03420cb41938f790ebe0dcc1f283e90886068c769825b1e11072e7c18f9b087a3d4a094c20f0835021e1bb88348097012c7ab8087039604a42188d728253012c7ab81cb009a021c1a88f9d0e0e19a4332866b0df23eb40f18fa502523af460b8fb91d6210c41898f0b2a1e19c47d885f50b8a348c6cd82f308223dec7d0845307fd088e02683132d1d078e0258f57010e0d74332804b1eae4aa40e5858b0f5a021c38386f906be17ca0e5c08706a23e740258f570e0e19a433286f91d1e10c40e5820f03c63eb417e812906be3af47d8815904463e943d692a90be61934a948b7716962dcc4348fb88447171448541e380963d5c04384311d1e0d447ce87070cca1be43d08223062a18ec7dc835d25b255ac00a8ebd06be3e942fa8f0b1f6217143388d231b360bc42088f7b1f42114c26041cb80963d5c04384311d1e0d447ce87070cca1be40e587a104460c5431d8fb906ba4b64ab580331d7a0d7c7d285f51e1605647d885c50ce227d424f8d9b139606ec48c80f88397012c7ab808708623a3c1a88f9d1f5a0bf40948ebd02b20d7c7d8878703963e942b8967b0b8a11f451d8a312a821f6a0e5c04b1eae1c1c332866b0df21eb4954805b0be6078c3268f0b161a2d2c0df8b728253012c7ab835d010f021c0e5804b1eae1c2437c843906c22322043c1cb1f46012c7ab87070cca1be475e8129010e109421c8f0b1f423ee412689f11f4a1eb420592a88253072c0258f57056e3a3c0258f5703960d447ce8ebd02520afc1b581590a1610047d685e510b63ed47bd863d06f60bc41e144019f463af40258f57039610dc785824d08723ee41a88f9d05fa225460541298396012c7ab82bd0cca19ac20081df0251106e0b894ce82533e8c75e8f0b049a1be40e5804b1eae1c1c332842508723e847dc89f11f4a1eb495481290817162c8b241298cca012c7ab8fa31e161c2c75e824d039610947d08709095e10e47dc89f11f4a1eb42dc92a903460a6c01e840106a23e74202829d1d1e056407c8913121e262c6678443081604a4796440b86a23e7475e8e8f02b23b8403080c711ca29cc32681948253199c335826d051204a427f440186a23e747d18ebd039610140258f570e161c24356869f041e1004785803d049a10942368fa1095e071c4978915120e4c1c77093fd1d1e08cc0ac826d2a8e13fc00483a70126) (ReplayFast.packedGroup 6 0x3e1c3c885c5065a28e451d92ab125a4acc24f81cb1f360934216930701f23e0476e8159057a071c74581291e4d0f0615a800b0692012a15ac2d505d219947a982f905ee3e3c74595391f0e0ad42df95631f150ad62028f531e1200f43cc82b512be11f429a85650fe10cb63fa92c486071fd40cf42d589aa0b54005804b06061f1419682e9075711641cd8ce286a33d8417c8fea865b0cb417c82f71d450cb674382fd1ed50c0e174830308b20b82181c2d501d2002c02583b1065a19a4335832f060654b2196c00b00960b549a480e907620c0e15086690cce0ccc6a2836e849f10e437c8709096223220d1c7070cca1be43d692a90b1217ca08fc00b00960b5408f8f0703460ba417582f71e1239fc3e5839f1a1d068e005804b05aa019408f8f0703463b4c15083b101d21014156895912fa0eac78487cb065a132419a830306dd068e20282d5023e3c1c03283511e120bac156895d1252002c0258ab709923c54244850d0979047e16a80650016012c15083b101d2101408f80df156e0e9424484c906de50cc1a881a31f063d847f582cf055a255c4af8959034224244be83e70a160f0425487671f9e26342218f370cd2199c13685072912093c0a4814b02e205e402f8e971fce15cc04a43e785420ec40748ab709920dbca198f83059e3cdc28b83a52a2a093a0d1c11f049a0b54005804b05420ec40748ab709920dbca19806509120d440d182cf0cca143460483e583e6313a167c2eb059d0f06005804b05420ec416a80e9156e13241b780df06070a646bf8440834710140d18f53055a2574494850d0975068e1748ae707c9047e16a800b0096068c258824d06060f04174811f1db23b7417b87cb073e343c73d411f85aa0194005804b076203a4983891325460dbc17482a12866047c14c87cb07cb3d4c17c8f8e823f1014220811f1ea6114c7c443c1860612c416a80650016012c40582a1076203a420286690cce0f949838913254655641e08f5287cb12c440582a1076219a43338edd07831f2c3c1836f0f46118c220430389620b54005804b05420ec4074830305aa0194005804b05420f041758405055a25644be83ab1dea1e34202850d145d0f061d880e91db24c1c48992e507823dac1f1c2f30a990f062588303a8660dba0d1c2d500ca002c025866506060a5c1e08ed91ec2108c7ae80c7029e019c1a681a31ede0f8c17882f31d0e3daca9c8f650a3a171481f43e386f2053c06392cb00ce0a5c95888e50eba422a1e0c40505d60ab44ae896112b24b7447d897d07563ba41a684c9084610d477c8ee71e021e4c42a83a3109a005c437881b10da19c42dc85c1112a3bb477892ef1de90eae0a787b286070b54032800b00960ec40748303069a13244058435065a3d4c7cd8edd1f26031c0a7845d12be4acc48480f5159616e42e28f8b1f0e0eac00b83a306750eae33292ef0a923e3c2b2858b05f24f94745432d8f960e7c426801f1e3a0b8a181c80b0542101433486671ec23e0c1b787cb073e50cc3c182991fd6047c3d284411fee257c7f1845308fa1e24170830b1d2d0b56005804b086210e438486f9085d0afe12684ba8447007c42641e3829e3eea093c0e906d1047eaf782b50f2e4012032c03f007a3c1a005c00b08460192027c6650d521a7c68c95c9009e1682032c1270017019400580c906460ec407486690cce3c4426a8fcf023e3f540ae95472566260c0f187ff06ca0afc14e878328661f2c7eb8f8106e60bcc1df41e381d20daa08fc00b1e22019426a8fcf049a00f40648323076203a408f954712260dac19183b103c63f5ca19829d06c9078e97292a3080a078caf78f5c83c71ffc3348667053a1e9c15b87830f963e041b982f30a9a2ffc1d68ee6823f052c0a78ee71e660eb4136934080cb047c218811f00ca002c06481e31fb63c447e78f81010e00f4126897312ee4b94959863d2a8e4c1c74a8f3302963b9c037822283c7109408fc06500160c8c1d880e9080a18240648fdb1f023d7404382eb0fb901960f1806500160324202803d023e109421484231fe63d847fb80870f2e2caa08fc0c91fb63f3c04389732546101421884351eba047c7ef406580160324032850b03c600f412683031fb63ccc04389772566551c98381591dce3a5411582d4860712c409341e3801603242028f111e3e021c212842912e63c1c79092a3088d047e3cb82b480cb002c06481e30f8a01947888f1f1e320ddc043929f12f60ef417c84251e0d0196064803d049a047c244830306ee021c0328977253e4acc4bd9307077a3b9c174832788b20e9c74643038cd219ac1d5411f849a00f425880c90646101438587090976047c52389af135a26cc25783ed06e20ddc1ba92a3253e4acc77e832d2a8e3a343a98159056a3aa41818f7283c71c2c258800b06461014384832703c6122425783ed148e0dc41bb837505ce01e477e43aba9423f6a0f1c24d007a12c40648323076203a40328fdb010e25dc9599547260e05647738e95074e078c1b243278962002c788812786460ec4074842506c90196334866b2941002e032848b0e1612c4384832307b212bc08f83ab1da6053c064800b1e12049c193929f12f614341e043ab80ca122c38584b10e120c8c1ec84af023e03240058f09024e0c9c781929f12f601e41d5850b08b20e9c40c43ab8646)) (q (ReplayFast.packedGroup 6 0x23d66898d1691e7238446e8d38895f22a498b86ff095d2396099850891a71b5c1138df090af235c42b8890919308c481a486f883247a242dce8d19c606422a6c3790786153241ac0630f6e371a410d0c323260dd48c7481ba3c20df486440e78df61bfc07348198c7a46d23f6c5230a4a186c01747dfa68a327a3eec87329f51f4e3c487828f6b131ca1a47b39a6232246039149172d1e9638e93388f2f1b445aa478faae22ec23c4c72b114a21c44624785846e07b48c081388edf250409c47698e66169c11e889d13f91d8e399959c8ec31d8417982f1202d1d8680782fd21211d7e808908d05ea425a3aec37923691d6e33291f883cb008400a81e48eab071438f8c5926c11d4e0e281bb176d1d2633f8ce08d5b36949f08da28d57038c139468b8e561a2a354c7ff248d1a260de8b9c8d0353dc3f645418e56150233fc01728f904f609e865a8ccf08fc9d894408cbf14a43198f848ca300840d59478836b06d4996464d8106544231dc4571a6518260f686cb175917fe53f94888bef009ca9345ef8ee62cf22e1c72d2c9515ae59b86371a4d15262028477006e03022a3ccd32449141e36e931c899f186c30e8829021229b446844c9837a24dc99744c18c6e52940e28a1512821a2225ec0f1128e2784a068fb6896712f425c84b3188112f661284b51b1912b61dc8b76885708dca1c44139e964a0c33f438ba4ae290207cc791008214d2032c06502ae057c80c4065a05a0554858404fa2b240c40ac908480231aec25e84c102ee1aec37c817b0e9205b40b987071ab200442f987a5009e016492585a106360f4c3e987e8809f05ec0b687070df217cc1aa81770df205b40bd87070be60d0c02585b902e6052c027898701f201940648f451e4610ac195c78d05f6486207cc06501923a1c73f8ea301ea244c95195ef0826106474b88bb1d59013e0bb81731d0a01940bb86f902da05ec38385f30686012c06485b90296013c195924b0aca3c9c031817702f6052c79f8f2305da03e2195c0650686012c06485b9003650cc79380631e7e3c8c7a282ed0ae603e607a890323cd013e2dc8f2700ca032407a890f253e0cac7a74011898205dc35d817b02da05cc33287ad0992006c0088e851e7e3c8c2e08f490686013c0258987286603247938f4f05da12b2008c6bb098205dc0b6817b02e6132402c8033029600441c5891301f23c0c126833f1e6d0e2e008838b02ee05b40bd8173099200cc33287ad02964a8c4828e850a0e151c3b383d125aa133a283c6650f5a16844c384cf9e4e133c79144c98cca3f4c9254011829605cc0bb86650f5a012c0bd84c90021133e03182ed012a48642b287850a8d00460648e851e463d2401a80f5123223ec00844c9819219943d68d192b92013c00d80330aca261ca1980f51226243c482929f1e4e0cac7548f7300c60bb404a432b8ff60e0419544c182ee05ec35d84c11e7d130e71c85291cc1130635d84bd02da05ec38386f90bde05cc2cd81771d0a3cec2b785bf1c5d12f60b681771d690fc641383f089771cb42f9449f806a24ea249c1ab041912460e28bae88c70a846bf8eb284e301dc138445d9a1a3582229c8c70e5a041a223c15306ea2b4c95e83be887b3e642b586bf0d8a2f9221ac1531f7510be0dd9082885b08f4526964288572e4c07a40c5818a410a214c2fb224d108e0e281bb1789106e00b93fa881716c49dd440183760f9e046868087cb06fc62543c18f3e1e74981434d847a1c847ac893f26a50cb611e90a485ab1c6c36342cf822241ca15fc14d20850ad6aef8d46818b03148e342ada67a08ca14bcc2d0511072e0dd9134838f0dfc1c191ca825f1e9c0974129a5b21a1208fd04d05ea47ba062c2fb230d01a633590ba807b19042d694112779002e03483b101d213541b784d5023e1c2435588d9080a00f4034806502520ab44ac897d12ae0684005804b018a142c2868f151fe63cdc0e382971dd1071e1d0927d04da1224254850713863f3a062c405007a01a40328129055a25644be800b009603141e28d1b029605647698e7f150a3c0a062c405007a01a40328129055a25644be895d1252002c02580c50912346c15f8ee9078a052c0ac8e97150a3cda062c4050016012c01e806900ca04a4156895912fa072c402927d0676031468d806900ca101401e8129055a257c959895912fa047c77e8ee91daa0934aa383bd02b2071c73d8517061630120e5c371077904a626a8069023e3dcc7838065007a002c02586651ec2093428681291db20f9428681cb180a3d4c23490e8852f053c127c37d077d04a60a7812883973dcc1bd8bff0a1a34941d08ed8838f0dec1be8edc82530df498392c9077d01a621887090df20eea01ec00b009601a41a48069007a0bac005804b02520d347b04129807a0b3c17582f11d0e1994a9c8f0705d203a438386f90252558c2f74129849a1994a9c8f6518ba558c2df8f6680d300f417882eb023e0ec4074866500d23c1c1678f731d0e3dbca9c8f650f2217141968a392556127c7bb843506dd01a6127803d05e60a5c08f80e908623c547f78ff31fd6109421c87f50f76068c7e78ff71fc621543c786710a3a281423e8068807b0ad416a80e90e0e199437c83c1007a1eb495481a30be63e3c2c582fd1d1500f616a83c11f260ad41528f09007a047c7cb82e9080a) (ReplayFast.packedGroup 6 0x4d403684d511462e34285845d19b2393c90d922b0c6618a45bb8e3d1cba02cc283847920e104d60368ae11cda13cc26a88a3171a2cac26a88a3171a3364727823703ee3b8c31986291c7a04d472e462d8c5a38f2570ca4d09fa39b427a88a309aa2e345708b2b96ee381c727823d096a2b8e31b80f11ded2b8613a84d50a1601b422e8e07096a2b848aa83d121824ebc69d4ae1876611e469d4acb8aa6189c7d344ad895a34ea560c8772b2e27fc4634abb8e4a2aa632093bc94ff28546f74a4d949a29ce5f48a6da2923362526c4fb09ea28c2523c71f265e419c0424a3b89f6292a518ce0700da3f345f44a2fa1c245a43389172940b1efc06992f093ff4aec40f933293eb432c98891d68aff18ac2bf49f1a26e456c17a902c93db114c1b646ab909a2adc35549eb8baa178438949e7804207eca3c49e186ce561c1b549cb95c62b84a4447798ee61de24e4c843005e4b6a4e1c3b7192126fea448144936711141b98494935713bc036470b8e1609ca4c7c2370e3e09547f090448ef31de4424498d90c61a0e41386829317193c92f49778b4e0474a398699282d25ae9c08eee92c73f34036493b8e661b44a81862f0aa624cc10d916127bd246625a89c92a05076626781cb8396388c733893b123225ac0ec896292d735c47338e2319a2258c71182370db6214439388a30c4a2f6c5b983b724de4a4c94880f1136e391c92788271f8e368a49dce67099e388c4b181cb123224ec0ec8cd09277246473384cf1c46072c49d896391ba39a249dce231cce1c9c27c88a317b601b45b9893b09e637f249dd225129a250411b84b513ee3edc6d18e4709aa26aa2d6c115027502060968080886308f425a8256877716b4a26883b1082572c3c192272c75072e48789191cce072c46e8e6909ea399c27d806d11022f740f894bf1bfa08f425a84fd1ae20eec5b983b70a1e26e44dd894126363edca81898b1c8d0eee6b884fb00da1c9cb52827d134238dc74d81b5132a39542a986a71052391c39992c328b621344f389eb133a24344df844d1cf23caa0e5c90f17ba399c48c8727099e334411b81ed11ba39a4451893b00da220490f894f03964c6c4ce8da312c6113404182c5052e38dc932950301222dcc69983d107750a5e14b942487770c8421883ba9277399c46e8e69046e13bc27c8dfd1ae212d497181cb2522368c4db850f076611ac699493189aa4b8248cc90f1cce2384730490f899e388a37ac2eb23491b3e2d98810899f133c48c86ce8dd31b7405995c6899f133c7bf8e608d9f133c3678f7f09d225da367c6cf119a133c7bf89768d9f37f42678f7f0d9e33447348d711cc2138c8d08931129e26740f98d332cfe399a367c4cf09ce3dfc4878e64899f133c63346ad802a1ba2267c6f509b6133c5ee457f81e21c842d38a091ee1133e2678e470d5a1bd449d8b7311521c9c26388c510c613740f98cd11cd234cc0f686951caa56d471b8e670d9e21fc7d795d70afd24ee39384dd050e530c83584d9127638dc72a945b1ae227ac4aa90e319a124ee73489b31ca91bd66fe86ad127609fc39394251c6e2f7437a8b73011a07cc3f880c12066575c73346f5899e391c274827f134239542d3873309ca212c11e87211cd222744d9945b1e9a1bd249dcdfd17ba24ec35684cf131a1c9c72a95b519a207b45b98e4712d6356c0dd84691b4525ae71b896b1ccd2636393906b1ca924ee6fe8bdd131a1ab439384cf1c8e1c844e18b731276263c734493b8c5603c42d3872109ce24ec49f89d91f6e173425891ba92774a4449d49c3899e391c2d38733131a1ab4390828729864cb49eb89c31cd2227466892e3129a273c0f98e371cce164469987d71e85270e14394c3099e391c0da8e371052516c4f5895525c633424d9c82f1ae126be25b9686935b1ddc3be8848931f22748c58cd0931b08dc11e8caa92ef243c7304975a58e196229bc0130f22272c29b4969a90201b2494c6fb0e1a2312356cc671cc21ab45ee890f09d2139c6688d7103da51ec4a7899d1cce01b4b3f81f31a65242e89994af24711ab64858e60899f16e449484cf050a3982267cbdd18ce25d439284cf0e9a19044ca8b73247616e449489691cce38dc72a8e69011a21fc4c681e10d5a06ec4bb9024931b1ccc046846900da07c479485491d0525a62748968899f133c4ba898ba47638da267c4cf12ea09fc66844cf931616b426789750e4a0a1c5e68b730d461af4936810917ba023445486a1046a5802267c975247638dc4ba827f050e262c32085ad179a1a8c35e926d021224bc5ee8cd116e602340f6898d131e37f411f889d099d263e43f8e66931b412c700498b92ea0a1c5b9827f17ba39545d48cd09307044c2a9862f28e525de0f980c092eb16e44948e6092d701b449892352a0525a691d87250e9a26543208b7317ba334471b8ba91ca92576128936902cd251e199967292773344b218d70926f268c994493180da510466849299c8e24a4497890f921e39a2497c72d26ed24b608293aa9253388c4708e66923b188c0174919921e1374734491589de0a9a485c90b121f236c733490b89c639a2483c5df06dd240ea608f8c8c2302cc283443f887e1842479c0e5095510fe95b843e8c23045c30894072c5914e698a84128a5714ac29c442387fe101a1f2c42307ca2df2301c8f30c05)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x29b49bc8e0715f64c9c451823d1cda36ac38d8a731a7e286c66c8af92b4e14044148e5d11e22a9408e82651c9e1a3c5bb80fd0c592be628584fe90fb253c43e8e70943729b4703850b026a07644b486d7264e36ac5398d3f1cda1c6c25a823d09f601b44d981b30dc2421c5bb850f264a03c44de8e4f1436259c16a8e3c93670f6c25a89b30dcd29ce736813503b2228c946872b15f613f427c8cd900da07dc9128f9f129e06cc4ce930b244221c443e89c92575140645195a7111a080436b928d0cca4ecca4488710a011b860fe82750dc129b609a81d912d21b5c28588af14e613d466c9379122a4a3411b872b00da2bec2798d3f1cda36ac38d8f9f03664c2c438809b1c8a27fc727948911e239724b4c50b054e25a457c8a6d09663364736871b17d25a1c6d54af98a1604d40ec8915154f3df424049698a160a9c5398e6d09ea381c27d8be912d236aa539c50b054e29b609a81d914af228c524c4d508ad28c61e89620939b1c84806495392a64e92130cbe304c239ba49bc62727d9150e0eb8542910712c4a92486da9b601b242ad6550d751ff613c93e087cf38fc07883e68dcf143c4b589b70dce24da3dcce09290236b23b2c8ab1391141613e93e08a031a0c6d8426180da3694a6d8e02847301b46bb82c71a69069630e802e8343142c2804135826a0684130850b0a0a2cf428581a1034a4bfc3bd862504c2421c6bd8cd916ee044411b95a901e2026c72741a597d229b40d0c765167a04d49b381a51ce628c42218261210e381c57c8afd17d22ddc0de82390341069659e93670e4e1d94130809b17ba35ec7278be916ee377c0d28e5d154e56d471e4765967a268413e89950eca2cf409a93671ce6381c72e8e4f17d2169c99f4765967a1266122827d0e721c9c454932d0e9a1a7c35386a1258653cc4008e4487d312d480a426184c22cf438f8bff14e61b6c9b3885116a618947038cd916ee12d41f48dab038a3f6449f89432522597c4f98b6b24ed0fa61308e07096a2ffc5bb8b3d14e64d9c66c8b5307d2393c2a3846d00d90fa65ee82611c0e227425a8bff16ee2cf4539936719b21b6c428862516a61c7c91d86411c7a3974945965f0c0e247c49f89a5271210c426a849b07d234ea0d0d33f113a08f425a93a3127e268c24d87fd14ae126442a894313e6299438f86c50cea1e5439a886d0eca292444181a111a2333c3dc81eb13992ffe59e872717b629ce1308a3109ee29ca130cb3d0e3e1c9c5ff81c50972300436d84f117b6214466c8b770c4a08dc7ec893f12864a44b2f89f304c22dae72e8693179a19149c78b6b1c9d30065f4914909e233625ffcbdd11522cf43938dab0996435c4638863102606945f486db09e22f6c4288cd916ee18945988e4f0afe03c472e94770c8a38f20d2d149034a33645f2c4ed00d92f7609a8e72978b494497a43e981d20c8c1f44bb789da12025cec73328c92e5e37f932096d714a471e4b53846e08f465841a59f9a069259ec135158f142c153438b81e20e2a4c7c5c52385193631b864c8a3b18d4047951087170e2c128444ba40a469417791c4834b1cd43628661270607c492d8885148e24cc49a931b13f614743ca899914ca1f84b44844b034a11224b5c4b512d521ae64b8b4b046e4a4c078809b1b3908e625c871f0a1e26e44dd89410fc24c6c9d18fd904a2042c042932f04222b1c11c886b03de263a490c8a90e4e4e0c431892096674f0491141a58f7a0692595c1c5037a2e8a268cbeb19b613447044a6799aa45245f14a4d8e3e32bc64b81c525f1280625a84b91b11226e109815b027114f691385f10be614f4a04403d8e4a00f23fcc64127b10fa61e39518834b215436287350e3e19843b2886d1136292446881a10ff20fa40d28a00931f0234545420b8416081412395ec828f221439a922503ee051a22ec1f124fd04d6599813514ce12cc4c7845d046e3f644a089b9149a13e4843850e949b2ccc59e845d949a11749b38cd894cf2ccc25c898f09de299c11b8edb1fb22d4c49f929124de13cc6a84a6789ea33624c7ca4d2632117622e8b6b166612e473681c514ce228c66c8e07165626344c74a6794ce117459984b916d6071435f88a3149a1c7c66c8e071db623e452f806d127e250c4a0925510c6569c10d89f3142a1a643418829271e1d0c72794430a4e18943198e5d1c7a155c77f4b6b966611745b54b7d8b5e21225b5c50b19b2245459ecedb00d9299e22e81351146293438f8da719ae071425c8edb046e37647ec893f12864a444f98b3d1c0a263c93b88630d2613e46bc8aa51cb6299c3418e4c967b04d46d3845d19ae3b6c2778dd888bb39b427d8b3309fa13d4285806d1c0e11741ed8b3c967f07f413a92c304e61bfc12088c511824cf41ac8190967b08f425c8e9c93673bbc49f8999134626ca599cdab026b2934236813494cf29049c78a671c7523c62d3862911e12cbe6bd83b31a75299e29386dd0166191c533413580da04d45268ecf04f20a0c5978b3311462cf45988cd925d6393a59eca4d1d9e2cd61418b769667228c39e8727215212c425a92e1118e2b346588b5d171a21dc439881313fe37d42bf94891bf12cc626a8b8c965f04d452686db10a21894767828304f2026c5bb8cd91c9e13cc11b80f1252635ea570c9532449141e1bf914a826b29345708e6d0d7e) (q (ReplayFast.packedGroup 6 0x3f41f68afd07cf23741f34afd897206ec07e86d109ea13ec03688811f6624cc49a89991282465c1288b5b01e237ca1f3c4b9037639441f38b78946f2e8c13c8a3715fa03f436987230a162e3c5f58bcf046e228c3a386250c922f642a98b2f177627dc036888d09f2599ca394b2f89de120257ec6d30a160a2474d8afc946f1b4c51b8a4b84fa4cb251bc3ed253a4f4436987230cca2bf44518e9b0e8e4a3432b841310e2522446c86b5266609a41368a3687db48ec369898b0a161b4c1f68b2e944b09e45bc43ed944a292c5a58b331496289458686d3179a13ec285806d07da2b32599c0fd144a292c46e8b78949748ec369850b02962cbc52584fb16662cf613c8dac9667292c07e8b330da213ec2dc86d30e4619b40dd84b90e8e2f3431288dd166a397c0468553042224d449c899124f24d742bb937f0a5622542104b3584f238fa599ca4b09f62bf2597c28926592b360f880fd11021b447d98933133248846fb8acd1bd52c262588b8c95fb03f457cc8dd17d52b3e43c8480959b1ccc6ee4aa78c564cea542c0491ae929b638c919a9107421c7154045808a220a42bc7c710ad29663c591ae818f031c5674a4582f6328a33ac71f0ce9286e17a9692941318ac504432b80720caa07cc5c501f126f60b88a84810b1c7c0424131807604c24d4c0792ce925aeae780fc92bb133c62545438dae150a380c055194116063808580923f238407e491d873205ec9a0443388662912382c73d0e091ace359907491970de469248838f2a232a362c6d127bd19d6362867490fb020c89747458f62500a347d4d720fa054c4d4462da43a579a2e8c11706c913ae2fe83850e8912b64f4891c84f3237407e4135a47656d472890151cbd03f609a80fd03b1076e0fb931f244903f60ed80fd27c21a3c44184ad04f24c9c2598e070a3a13ac2e88e4e8a3b3364912894d134a39cc9ca8daa89d703f43698bcd2476076c347888327c212b413c932716a6381c4518cd91c7a39746d581f7244a21f44c144ad91061a3c0ed80fd259e1894391851d123e21e4b0a8f4b0366149c4a98e4f281e24d431695b51cba13ac256495390f224c228ec0fd259e147448f488381fa4f8459a80fd27c2220c4a9827d16ed254e0ed84eb12b9220e07e92cf0c9e2dda328c3b7097918b65f4914d1c79076e07e93e11106194413c81db00da336404d8e4f0c5a4baa48fc1db1495220e07e93e1166a194225ec72101e212f4287468f83b601b2328c1db0d1d0fb627a83ec8ba3076c03692eb19b1082e967887922f617747a541db826a07640ed84f70415147643c96151e96177421988c28417082c07e87230da6142c3a393e1131648ec5e6862519b20a245538e5d022638f4b2f891f271211cc69d420b83b613dc10544eb896a381a256c0f101fa1b4c39187470c4a271c43c8e730b4e03c43908e0717d236ac536823d113a10c449f896b2752086c5ce81532789082e285820b01fa4f84144862d01fa082c28593e105121c8c07e8aa719b208dc72790151f6e39744a295b5124a38f423984ad0a3a34ea25ec9b9137a250425e942304a1082e07e872317b6076c4ae84b509d6381a0edc13503b2174407e86d31106082c0ed43ed9d36262c144420b81fa262c50d41db9106194407e86d30ba241a433287270e72142c4a984b1096a2be443c9615021e076c5398f4b1612382c1f6820b28a9254e44186510ba203f428589532c2a06cc5398cdd1ca61c8452c8bec94e721e47a5961503b61c9c8bd82972909254e2e8888317d2254c6d54a1b81fa1c9c28582890e95254e7278dd319b1220e32884fb1ce519462e888831436254c25884b9104e19446d5495381fa1b4c07e8cd917d208dc4a9898b210d286e6bd8883143612c44138651013612ca50dc0fd0da6220c512908701fa2ddc28789b724762f3410d8a728417082ca42488381fa174444186d320d2257425884b50972286a105c8a904162cca50dc6d30cca1ce457d8e071b5622a41fb88792c2a076c1f693511e96082c599948492bb03f47278cd917d21c8452c81b32c2a29b2441ca1b01fa220cb0a85d10da6052c8438d7b01fa1c9c4ae84b91b5525764ae8a6d97d206ec6d548839106286e07e86d30e4e2ddc13e874a910717440a590871af606cc10480fd0da61994393873912ba29b49e080fd096a12c436990690e4e1e244419631143529b607e87270da606cc4ae814b01fa12d425882090da641a439387470f12195c8278a6d110721e42768acd110529b625887890da641a4393929d14374eb4259495d81fa393c5f480f11bbe39743a395b50c4a38f4046895c8ca321e446145d181fa1b4c5368a1b12ce2bf49b384970e4e1d1c5e685d11ce6158e36986650e4e1ce427788a3111a3bccad387130f9219442b1801f04952bf607e8a1b26ce1b4c5368967154e03f499180fd179a35ec66c8e3d2516397411b8263105e505409d4a6d81fa4d9c5364af9897212cc2778dae94e738f42d68e5c94db29b407e8a73154f4bfc5bb4a7381fa515c6bd8e4f19b20444078939694db11cc5974a1b81fa1b4c112932c8b5b20bc2d6496994aa0ab249bc73b111e58da48ec5a7126d0ab60fe827525860ab2478d14b06e644ea347c50b154d03f628580fd054d18b609a81d909724c9c6d542658a46149448e40fd826a07644b486d70a16) (ReplayFast.packedGroup 6 0x94407e808903b24d844fc894910d21b0c2028a5f149a101470484fb29f50946044840504a2336c27794fa84a310142858bb6826b03f446e8135097203f4128856307d21b0c43490c714be03c49b38ca88ac704d425c80fd07d2431c078820b1ca10fa604481d884a304d407e84b901120764361886926c2431c52f89f901e223f4728820b176632a47d984fb1b65082e27a8cc8826b03f446e872501fa022409a81d90d8621a452f809b266e32ba09ac0fd080a022428581d90d8621a49b08a5f13f2252404d84811c1213ec526408981fa2374044872304162f6c09a8251264e158cada923b1b162d2c6ce83e91b3d158e3918089264e04d45ed8b4b0da61c8c0449327026a1d1c07e820b17b608dc1288d8b097a158c55a8ab31b5a140432b456381fa1b4c0449327026a082c11b82511b1612f425a8d9d25d601b225ecbcd1b2e36b46cf88a3095b42dc4c1888d00d9082e09a8089264e04ee9b38c96826b03f446e80fd01121c8c1058bdb046e09443698665027604d445187472b6a48ec31284ad16b62dc44fb806d1de6223427c85510b4651ca256c6d30e461d1c31288a3046e12e412880890cca12b40368ef3111a13e42a8936b1c8619446b644ad8972158c07e413582760224391820b17b612e409a8b78827703f4044872304162f6c12886d30cca04ec4518747095a12f42e680fd011209443918bdb095a0ce45ad44bd914609743698665179a2d6c4fb84bc895b1b4c3918747114602245ed8665095a16ac2e6cef32b4e183c32b45ab895a12e412880fd00da158e4fb92eb1be512b6451825d04a202243698665179a12b425ec06d1de6158c27c85cc895b03f444089f7244a07dc6fb8ec31bd504ee044872317b604ec51243e7954a04742568950827704ec72880890ffa12e436987231c7e18d425e83b908e634f209dc0890e46082c5ed82510da60f9c7048e3f179a03f4366823704ba12e472f8d530c5e154ca53860720e6597c4a88941134a0edc4e889e929aa04ec37786e50b56126c12b812302b24dfa3fec0fd04160944704833993ee01b2105c33901121c8c105853797b62c9a1fbd337164d0ce639183392b6a022419c923b04a21b4c39187fd199a33246578cdb0e4203c474d8431128a277c29b941a867303f425c825101124c9c369872306722f341058a9d199233046578cdb15361c8407888a31d36499421885011b6224fc4a1894100da41fc4318999132628344dc8445083a53d428782c5054a322c1d88d668673052c044850b06721ff432b877a867300bc04486d30cca0ce41058cdb07ee228c77985630b9b569c3e48b7c867300bc12880890e460ce499b83f78da6336c54d88a3251a1a0c43889c911b2222c9999227128d0ce6285933709fd094610588a901124c9c36987230cca03f404d88dd0e8e1d2c5ed928d0c4a094403684ef07ee08045838dad16062de466d8e51097208dc07881351f6e4a4c32b89451afa24dc4ef8783067216cc41d88111026172c29bc527044a1a12128c09b01fa237436987230e8e1894454928d01122f6c1059327110209445b78b27169629e453e8b790e4208dc91281f7097237ec2798a5b129e25445a281b3133a27a4985844d1c8a21c41bc837b13fe2e44a448b7084a3026c07e88dd0da61c8c3a3862501122f6c105932704a214dc2e6886b90d613cc6a345cd81124c9c04d80fd11ba094429b8237097237ec97583b709e635aa29bcdad1ca212e4975425181fa026c46e86d30e461d1c312820b01124c9c64b8cc904a212e44e184bc87db50bc24b43e781124c8c512425189e6336a105c7fd011309e407e83e70da20224b0a81b30a16082c1f68f9119b5082e04486d312a6082c5258b7884170f9c04496150366082c4a98e510e423df470492f9128a277c11e84b527521c8c36988792606149c046941b166a56d472f420b8da6262c044820b0a6e382425a8879261238fc1f380fd0da21c8c36993030a4e58540d98b79011a084449a8939128249e412884d5104e03a48a28aa90c4a283c72f45379efa02221f6c20b14e50f9e04480fd12a62be2044c7230a160f9c14b872307ce5a9404483ed1b3a2d2c39080f10a6e362c59e84b5047a13f415a93248a6f2734044c3e70e46142c14b872307ce5a9407e83ed123228dc51d88dd0111043627d8480811306ec07e86d10972159436987230cda2c145808e5116f2382439080f1047a4d4c6c293a9127e251434c81eb03de022410d89df0e8e56d43128e5f0b4e574cae085cd021a14da51bc91901fa1c8c1f396a507da13d446e81bb01fa1b4425c8e5116f203c4128894326363ecc5f249198e460f9cb5280fd09720fb45868bd50e4203c448c8af9177613f411e95e52649246607e84f515f10f9e1f38a3707da1b4c391850b1b3a365c48c8c9704f236b44518e9b0e8e0a243248d9f165e362c971895113d2516c41495a729d924661f38d97146e03f43698acd167a362c74d84fb09fa09f403682b512322d2a566c3e7139b03f427a88dd1b590f9e57e84b9146e06ec07e83ed07ce23744e643e787ce2bf451b80fd0da20fb436987230e8e192459988a3159a01b4ad3882916aa33246608ccd195e1c845b5ce5728b52cce2858b2e939b03f43688cdb1ca208dc4e643e795fa28dc1f686d301fa142c1448e9b07cd2bf63698a4b146e))) (q (ReplayFast.packedGroup 6 0x47fa1fbc0ed07d211e4035806d2b322b821f4c3e909e60fda1f4c0fd00d603b403683e911461cf403580fd0a1622040fb922515c2253c69f93791b4a2674576896b0136133422681d90f120dcc33286d70e564a34722881f244627fc99994890f92087c479914a883b01ac66a43f780da03f403583e99c0627dc6d243e1928e4cca09ac06b026a33521eec4b900d636921e0c02f02663d02192d04d029a432a167c06b1cdd04d609a84fd02750b2e37f85b085931fec03187bb07020b44b0f8830856b54ccb04429ba87207620fcd48506dd070e39f85230a4a00bc82381330383235c31141b78cca54c480086ba826b247c09a81a189f604ea0b3c3c10fd104d6076813502ce06dc13a84d500d6380c25a81a108f2430411c913a836f01b407e81fd04ea4b0c035850b036e1fbc05883d126f234fc6d28aed1b02076436b953320061b8401881b3025a26cc0c887210206392a0dcd58f23ca516a0dbc06b1c05059e09a813b00da03f4035850b110234fc8e88b751c062bbc57584b5047a228c28789b7137226ec4cc89a31282264450680891f6e392c59886831b4a218c1ed86e726564ca420e8445092a06dc0e086931142227c165832529061e349e3413b80d62b1a09ac06b01fa13d408d408985920222087c5830fcd03b603580fd11c22f8a044c1f9089901ae07e88dd011204ec0ec9149021e022407e872700d62f6c0ec8727185a13545f58a8715122f3c45192e11662231c431887710e62f5407689fe821f022409d872700d62f6c1f440ed90525224ac78bd880d703f446e8167027604d4044810f16e606e48a4806b169611b4586406b82760974285877b0c4a1c9c39c88a3215202245b9871f01fa1b0c33082370e6e04d45ad806d169629ec53b8a79096a220491281db03ee0f7452d894d129e25441f0890d038625043f08a0d133a27a412b844d0f7a01ac14d8b6f01da288426a896525c2231c431887713fe1e9433988971052147c2dd83e30c090a6e91d864116da154c5b841b996f2043e0b3813b046e097428581b90536228c27c877b0c4a043c25a8b091aae12646f9410f827609743938739114642a427c82b5114613e409d825d0a161decad38b31021e02240ec862526821c9c26a92e1118e218c43b8813059e522492489cb26262b72167c50b0cae11b414b42b5827608dc09a8d47056a0b3a14dc13b02ce06e4303825d0112076423684d0837304ec12e850b07ee1dec31281670e4e1ce445190a9046e1cdc04480fd08ba13540ec806d25c2231c33086c30e3e220491281db03ee218c43b8873129a253c14d89410fc228344ce890d0cee19cc44b844d00d606e43c5856715164a4c2188d57159227244ff445d80da059c09d8135244a25344a0845d0e4203c42188d8a88bb04ec07e8167046e04d404481d91b1636748a4923b17461b6c25e43f782760974285850302cf04d41fb816708ba13bc2368b4c88bb059c07e83f7027608dc22e8b7900da13cc4408b4526ea11e459b416787ee059c277846d0c0d1266078929282cf0fdc36d88510c4a04ec11b8737011203f422e90d710c6076403686610d861c7c440922503b607dc4a6894f12a20a6c4a087e1141a267448689250cee19cc44b844d00d606e43c585671516095c28695a902ce044c17a855488bb0fdc36d88510c4a04ec12e813510d636b21fbc3f70112076409d8b0d16f214bc4d543f787ee142c09d825d051202240ec88a9046e1c9c8a4829721ae21dc439932d0d4a2a1c5448beb036a52245ec8983179d0fde09d808907d3076409a9149174509e640f9223293a195209dc2790275082e1db8ce682771c9c09d8bdb07d21c9c09d8c2d041602240ec8135192e33045c7939f1f9a322c235806c87d3082c1f4808903b204d46578c97171e13bc86b8f6d00d90fa666d820b8e4e04ecb5289a104160fa445184fb04fa26540da88290e9a189404481d90e3e1c9c07e806d1f9a2f3c5ec8bd50aa614a4ac7945114c50fa639396a5011207649bd8e5117d638fc2948674841704ec10584fb09ea1c9cb52827d132a02240ec8bbb00da37ac22e8df28417382424c813b8e4e082c1f484f107ee082c1f488a30e4e1ce427893672152158c09d8a9b09aa168a2b1c08904160fa42b184b5047a076438f84f126ce228c4e1813b264a03c45988cc882770fa410584f1026a04ea2b1c3e90416158a2d1cac125c1158e2789367195d13c6278856309f62c9a2b1c56309e202240ec89631619158e5ad84f181120764278856309f2258c27e8b8e8ac713c425a808903b2158c27d89c31da22e3a2b1c08903b2258c11e84b50112076438f88a3026a49c45d1932501e22cc45ea44f189e213ec65744f18112076409a8d8b09e2218c49844f197764e0c03643e98b562de404481d9041604d47048dad17d63f349ce806d011611ac69e420b841613cc10584f119b5082e1f4820b0ac61732105c8a90e4e04d42d193670b560fdc64b8c910996435c43988c710ee2a6c54e809b244627fc105883d10524df466645aba6ce336a2d1c5ab07d2168c490806c8c0f04d46d645cd91521c9c26688c510c6168c9c1806d0b5713bc2768cda8b472e3c27a8bea8ac7158c39384f513860fda2b1cb79076e35f229bd5f703310946740806c826b022409a896b03b104d613c872704a204d49b3853684a3) (q (ReplayFast.packedGroup 6 0x15cc7b18f61235240ec8d187f50f22205c51a88fb2562261425585eb21860df475c83bd230e142c1cd86ee8bd70e842f595768ae700cc1b785df0b7201841b387f3181221ac185857321a61ef48e4486b98120c2c2b991c906f60e8460d45738ae628d451c92b125460a5457291c3000220ee1bd8d1e8fe7417482b92370ae500ce030836706de0364019905f033f01240c08106806701841b78033030a0604817403380c20d9c1b780d9020e00cc0248055207641748fb87f50f26067a3f5c37b06fa43123f3c7b10f76471a3ded2010a9f3ae42a782948dcf0e6c74f46e591b21f34173424f9d4a3a5a030c061049e1b9a280d0cb2c9a1402127c24f00c20dbc372920902be040c58e46e5849e01841b785b902062c740af91a50dca481a127c24f00c21b9e8f985b9232647c4372c7f50c5b1e4caaa8abe849f0184316836f0bc217542ef85b90206093c90791ab240615c45bf462d80c20dbc2f085d50bbe16e41b380d90206093c90991ab0f262afc4ab8961256223ecaa088170fe61b9c8e5862d0dca0c3458946e79fe63fd403182d106e212ac19d462d901a0d9a127c36706de03643738f631ec246a48d187f50f22205c51a88fb2562261431e824f230e18b486146e786ce0dbc06c803923ee255c4b08959256223ec4be863d049e1b9c2b98fef1fe24724316c615073a12ac2f5c26f088915ce3c9845480c301843f585eb0c5a484c904920f23561e4c55f815f0ae600e44af896112b220d44848a0b12fa472c04a87db077e017c3d783710ceb1164173462d8c5a46a48d391a50ae628ca316c815240e48342b9878d0656085c75f4615873a57aa2f5c0610fd6020c2f582c5064230222f5c06106de17ac30a90d502a645c40c28b1c8c2b18548d490d3241a093c74c832a8c2b18548d390c32ae6093a30acabf12b225f412786148bd701841b3836f02de17ac90791ab23960e7489e8c090dde480c2b885690cda07ca2f5c06106de18b42f5920d0f1a1ec4195896114163afc47585650ae248542ad92008c5b0dbc3f383668bd70dbc0b783670f262afc4b08a0b0c5a0e7460486ef08f613c42b28ebf0bd645b2030c36f0f7a19d403047efa40e46a40af8039012a15942b78bd3240119d61b787eb08fb018c33a9213241246ac0af8039157e257c23e890902620254901856517a519d631e837b12ca4ac44ac897b077e057c8d28abf240d01861b787bd06ce19d48c991f1237200e48f68abf12be11f4484813123d62f4c2b2880d219601840aa80948ceb1fbc33a830d181120c60af8153219d20361868b428fdf0dbc3de8c09061a47140af8b1d02d644ea3dec7bd0e020d9c32a919323e600e48fb895725623ae486585eb22a919563fe87ef101a43548d583790caa00e474c91f6901b18f44b292b112b225ec55f824f21851ff690991a90c7a00e42a791f68fdf1fbc8d191ab0f221fd44c4863c8fdf0d9c01c91f712ae4ac431e85eb22e11ef63de8c088fd7464c8f8881523e51ef63de830d0ce91f9e2f591268f7b0d9c186862c8f334b0422946ef963a306c1db8c4e8dcb00e48fb896111f61b9c0a991eb23e21b948f946e7a19a435486986e58f32115233ad1b9230e47248e590c5157e3a64127465582a60efa328d1f1261a47ca2d4c5a906cd18b689d85eb874205bc06c826d0bd5185686a881521a5181e00a82e6871b0e3448e84f5198d17463e5880b073e3c6c17384ef108d1736175879308aa0dec51a8a3925624a8c68f800115c916ee11395228b5727143f545a384560a4a2c2c589256d021e04380032431140e2ca850288c32af405e85850b2611822b3c0490302357a2b1c5bd16fd143628684a18c6e12822aac3730f6e1f6c505896c849f054c12741cd85de073410b8f2e8a3f1abc4ab82948a1b49ec5b74503831a1972280c5fd18c113c658e8c55011a2e021d9c50b07660b921eac6c107a9130e2618e4a8447088c15544d18e4e4fba25ec80d2d6512e625c8d5d022204745b044b9964a32dc08a8c8e896b27241cb85ce89332014252845d968e0cea1fbc5a707ed11161b38f1b0863129449e441d808a38aa1fbc737139e25344f2963c87d3011459280f119690f7670885291c2d0f662e8966a8717199431642cfaa424202128ce1b105e358208dc1bd071503f630a86ba80d70ccc1b64045923e03f426a804500d6142c08d914903b2115c45182a68237046c20e41a1a2e20e048a540fd81fa01ac4708da50236011407e86d100d62d5466a411b8342046a09dc2f9224d046e03680fd11c2011409d806b1f9a09440ec811b14ae3692128c04503e203f40edc6d11cc504ee02280fd00d6238409d88a303b6135422b81d92292380c27a8cd483b74bf40224135852644ea022c91f01fa237402240eda09a47b42b791ea808b011409d80ed096a01ac2798e0281db04d4076804508f20f7209ac13b008a03b409a846d00d613bc5004135826a01ac07e82371aee094469a404581da011409a82cf08e613e4076806b03b607644b5846d1b49076e03593271b4a01acacc8237249e26dc9488d77154a39649b18aed0a010116076813502760fa423c83f707d213cc03680ed264e1014451806b01fa22040fb922515c2076c4a6894f07b22504506899d089a076469a8e030d861c7c17992f9112e06cc431804509aa2cc422090710f5a) (ReplayFast.packedGroup 6 0x31843f389950e961d342788e6b0b22402c060905a8fcf0a1c13f87bd963a1ec65d48bf88e8b1fe430ac6a31799140646d8c75049f1cb49f740f98002068c07c824f000218542808c0918ba16a43a28c6d15be0a1ca6187ad099e064462a89a90a5213ac82b4745918623a421c8c7311b631d427192bb0a2e518c24145018c2a03e4127836b18122c741da85e118360e7428046158b52093c1b5861518e61d1463688db18ea1cf426e84e711463534252875b03e51d1656f81f2812b00d404a4651a1420dec84746158b52093c1b5832300022c7462e8c730bc218546368727118e1ed425e8c3f056e11bc2728c2300da27045fc461591b61b2463a84dd09ce13a461f8c1b14da2fe22c6c0df0c29074e70b8e231c22197c71340f981f200040d1cc171185049638688c681f3000412787a1024a194462e8a9918120dac14e87f10fd215943e287c101f21eb496c85890b1a068c002819501be030c0e983ea81f303e4178908f131e4722005c00b1d8916a62d48c4e8dcf4aec153412580021e8432887452ad604943d683eb25b1049632887450aca049412780f90f6200043d0824f0fd22cdc3e286e68f63056428b90808e8b19443f846e785e2423c8e491c30b8a2c6a333d1cd238619c487f41258ca200043d081250fe21adc373956b0ccd1b9e3d68589259d1ade83882a681f3404c82e905f20ae03e43fa85c50f222712333c4972a52230a328c315000118c6809905d0b8a415a2f5d01302ba00322f3c37b11fd17862f09013029e407a2f0c15302b241ba2ecc15920bd15b639d83a10c1a12acb59424f8002014c2b6824f06260002127c00100a6093c2b685a9189e07cc56f872b18e631b49f785cd91b631d22d4cc7311c2237463684d118e915b68e788c2849f00040298347049e041c06a83af01a2306a280c4eb20b60bcc82144eb85fa0bc48e3446180ee0502223cb7516ee236c5bc43b984da0a421becff71fc619c478a432fa092417c8218373077a25fc4bd92e5253e1ada187c63d06f64b4a127c00100a6093c083801f01aa0cbc1878b1d06060ee428b8c4e865f0ba422c8d42861f407c17e90d08607054c817424f98120c04000419fa0924174569901e81a3206c1bb837521a9019e8ee905b241a111c868400180020ba4068819f00ce0c3c18191b92a3647bc66f824f23da497c58e8c6d0c7218c462a944d18c1093e2ca824f01810c3e0cf80d100660dba181c19f00e60dbc02480d100020ba405c824f84564552033c19f01a20dbc019836f00ce067e068904d01a20d9c8c9800105da46e417d86e723dd03461b3836f000203440818323163a0ed41dc8c1b189e0cbc00384e7187e137c5fc8c75113a199c03640d180020d9c1b780d901a2093c8d48303230e546c8d3952f2346067c1be91a48607034412791ab1ec23d8c1b7804900020ba40398303234a1d5c86185fd02ae0c3c22ac17d224d093e000836706de036417c82eb049e471c8e4952f2386067c8e2837d8b7a3172127c36f00021d5c17c804905d201cc127920f21a20d447f6920d060648142fe8c5d18c216f4310861f248247fc35186fb28c216ec9ed430f817a49045b8430380e601240c08460849f000417483670f8a0e6c6874121824240ec17e91a682430be417b905a81a30004021836701a240ec17e86e7234d0346000804306ce0be417b86e720b5018658e83b51835010e9ad82f705d6410a019c17d22a9000600091f123e6464c3c987f500c241341b7803323da010c2dc8103102e28e4951829523d617642f3850106de3efc7e0836701b20482021d1f123e61fd48c9836f0eae432c27591b9008647bca97830f23d616f46934043a3e247cc3c987b10ada47ac0218a2d11d63afc8fa85650ab5010e8f8879314221942019c36f00c20004826804923e247cc3fa919306ce03640c0810700071e4c2dc85df102e48dc8f5400186de0d9c03080330006010c02485b90206302458e8001235246ac8d28157224e430c037831f0456469c05d85650e890006019800306de040c58e836700c2010c000920902ae45c44de90d4800300cc001836f02062c74604836700c2010c2dc80d1049e1e4c22a8a3514724ac49518ae5000220ec18590c502ae4712127d20702ae434a068c36f020616e41b380d90542093c068886b0bb2179c090c4ab0bd5010e2dc80d92076416482e905f0b9a410c0818b1d02ae40bc80f826d0c29000e019806106de0d9c00191a92356469481d87f517a205a48618c0909d60c2c8c3400380660dbc001837d0086484c90490d5024205f48b8412182ae2cdc5b785bd240654bc9078fbb0616472a021c03300060df4090814b18ba302405a8c5506160c7c3f587e7077e25fc4bd92e5140e010c8e48fc321a5010e3f587f50086189c419412186de019e02485a880871e4c3f591c5219e019c181829515ca47f4021952f02410df63ab836e824348148e2911314a20cc444a920a800700cc030905920ba417c2f0901f06fa055c2fe83bf12fe25ec951891b15ca000400181208bc301841b785e102d640ba2f0c0610066416482e905f0ae6410c1b78367101a416c2b6892b20ad15b62b685628ae71e4c3fa837b06062b9400089891a3d00ce1b780330b72177c2b992132356480c3c9829525da25822b9c36f006617842ea85df0b7201841b380d90206)))) (q (q (ReplayFast.packedGroup 6 0x34ecb5686c909c6139c27493ef00da339c645872b0e5a07dc90d925503b215ac55581bd05022e620d4d1b9239206a48c34793834641c4b564455a57617120d4c0391b75068e07c8a01035246e40d181a9239228043f895630b1e20348e184550f4235cc60b956b084a473487f89d3237d11568e487910fe215948c3804710a506a650080f9035211540d1c1a305c911568f781a32a3506a650081a3140203e41b78e310f260bac22a87f10b2e3d840248abd03511e4e8c991f10f261fc4ab185650b1e47b48f580470b7a214e4298534940303e450091b9208613ac35b8a078a2e44ea500c0f91402047e08f82f305e2416a500ca0705e228048174a07a2aa280628b86b69243010c4909192812b018c04a49cd843e0a4a4e5ca2f099d271648f88ad01e2111a4e1c6230cb5270681789bda102056c8b549bba5b221e43d640f98a2a03e24b1c96d1719247e7278e4b11b6394237ec6fd28410f961f28b9e91ff01145c043a598ba385c48f8e4a831b394470b88df1c9503e64b188ff054e1adc45188c70df61cac39687ad01f226ec0c685a9008a385c1d28d1493770f5c32c8843072a4b1a07cc0f9137326ac62e496392c626ce35b880710d526ae0228e16900f03140c4c189100d25b638684ba91ff25b41e9896d02fe060c1a988ff132334540228c08931f389c4c4c04518d9261628d880692db14541a9896392da21ac35b896292db25b4435c86b12df011468a496d8d6e03124b5c0c512c7168c40349538f963e24171801f09de213248ec91d09c63a9a48ec7bf1096211c28c880927e64bca47fd13b205e0bb489348f787de25ba47ad1cb23560bb482f4381a0920e0482f4841a1860bb48624631a0b2404c0a8901e8beb17d482f403d807a480401e863080b7016c420815121a20bbc8614841a1120bbc84e481b842e1edc3a59012818f48348d380c72139201e893913b05de45b23ecc04b1dd20dfc7c14603a31e461c1bf90c28b8b180c47a4383a142424c1c1906e874b0e942e2881b23911ebe01587ab81ae068207cc03d240e03e484f46318b7e427a2e2c3a50c620bd490685c5213914060a6903a866f23dc16f82e1066e59f43b39516842f1edc3c687d9042e553a062c50101890e16907838521a1140628082ef05ea40ea3a5c78d05f63aac19545f5a09226c480f45c1a092417c1c1901e87030e048214501a34e416c17691c6874b47fc82b82f5238506860d0913a838f1a9403e40f98b7e480202dd08f02a2431201ed5bd0b8216f484c402b8056472c8da8383218900ae01581c707024352015d1e1070a4322000c501005600040ee85a8800323fc00088a10a021c9c463802b1ea225b48f788a3007a35347df8fc10e1a230c4c287ab28262104630923b18aa20a458e862f23da03e42fa805b28be4f844a985a881f3177c3a591ea8057000447f85010e4e231c45288a3118647c445089850f5600ac8f78c5d01f230b462a92b723d616f42b885c523da41340c0909481f323fc00085010e4e231c46189850f5622848f888a3114a00ac8f78a9925821f2c8dc87af18ba2c7407c86d92b6a21444258963212a0dac2e283a523d6432caa6891c81f3317462a92b723d614a42b885c518ce413484a93e10da62a146f8402b900e00ac549896b01f242524c2c0010a021c9c46388a906ce0e8c418496d914a52dc403496b803a3d1c083496380a6256417491ce92b3014c1a3810723ae03543fb8c9d2195254e58e923b050a09fc278906317f125261469154928f0c54838493d89ba22b2480c6af120124c628b915492430bb48264325864a425248ec14d2099246eb4e88c29233055486548ff8a021c9c46388a3115222640008829187e31d42d48c7310fe3dfc5c088ff181224642728bf9292a234248ccc1b10960ed48358b1c91ff140473585a88a0331b446188a1000216a463988ad09d2137427193ef09ce14045fc8831187e01b43958c5d0f56319c0fb823f153227dc7718c230c5221cca448c6091e752dc3df831503e611ec1b7872b0daa446c5f380d90f3123ae75788eb11c2237c63b48eb98de237463848a1853a0a841b3489f8f1207ca2dac80b1f8a16d419d486b981630144708c06907745bc8b485bd22d520c61b3880b1e3520be00f8017017d206e2e2908e88bb0394479845c86fb0df426745eb89c6120a1d9c15f0bd50b9617282eb05e6469a172d18705f2471a01ed23b1096146432092cf0079082e10583b305ca0ed45b2420b966e082c68a480da38a16f48e147f9a3b60dcc8e247f389de2ada3f5d16d22763eec85a47e9a3fe43347dd91c287df1cfc1f747e78fd2053c3f347e9a13a0bcc84747e7a1a20bcc862475da2da0bcc89d437586ea43241b990c48aab434486490d3218a1fdc3c3855486eb0dd43ae47bda03e0dd4824415f82be056484d4303906241640ab901e81830c0c85a4001818247cc00087e70e4a1d1463088c7114631d441787bc8e9715c43a547bda47631542d4828503ba001c3de8b808fcf0004639850118d91d2e60b904c8b0b01347444001800216a42c28c6d11861c9c46388a50a2e4f84a944585818247c46398a9918ba000414e88db18ea228c46192bb27de1eac99986fb0e5620443d6834723d6171484a40f98b8a17048f5858523d9030607c85a918e61404636872524760a1462a8b810e8a) (q (ReplayFast.packedGroup 6 0x25f41248a11001a0c3c0318517033204161d6872b27de1ed4033c8e51095018e90792091436484a004c0030a62025c07c80090206061418a80630e02052c000804505d245541e2865512fe4a8c1a0406386ce1efc1d1885311dd002607c83150011014e1e2897f12f64b9494f819f00c60b441c2875923be0de486940098006052c298809701f207cc08183670002011445082e9026214843cf942d0aca002423e880b0f125272004d1f12326413401c8abf00c61ac2001c531012e000402280f905d2000c19085ab00a60d1c0f985b900ce002408285df029a0c3c18d84bf06e20dcc30992b9229504162dc8001008a041429d812506360dcc8ee82dd23b504968f891ef23da475c3c38a1b0fee5002001c0f9062a000a082c72d0249000e2988097114203e4174836701b207cc2378475006e0cf408283ef0e02000c3df88c311e648a2211d1930a5647aa001c7290006000402288c71c8a229c78d8371077a25fc95192e50682018c1c287fc87df1ca41f787bf0846049609285ec884714ec94743ef8e5222843f68931024a17b4886928f0f86186c94787c10f8619944619265118e19ec2238d5907de1184181433d86ce0364083801900a2108c19e85410cb90cf602a82e9067a15cc23e44238ed61e74211457386ce202c3df801d11421f4a23ec47d20be41742b9903a800747c48c991f30fea000a25fd213240647843c883730fee0ef425f88168b570d1c029810701aa019a2d4c7130956038c42645318a62155604b836f054e228c463872b0002076446182a5008a16a41164531812e000402282a71146230c463872d0e56519c2aa8531030205f441d8e168a63025c00082a71146231c39581d91186011407c8531064208b415285a98872265c6c945318aaa025c00082a71146231c39581d90e5a230ca3386fb01f20ba481092290a62158e6a688a3118e0d1c39588c325124c0400081d901d201141168de5047a1d5415b8d928a670dd43c9453190c600040a580e9008a263c70b86bf0ac618940c286471c3651d42988533224e4f548aa456381d2158c0b5883a8ac71afc2b2814b1f92386c314947520b24694031848c8aab0a9c45188c70e5a025c000872b03b203e4283c045131e385c2b584c11716364c0de84791791078e28380450fd20f14020897f12fa241448881e3012a15c4906913121a1078e82d81e3203d141e84e909f2026274c84c43c38ca20f0c809863d214110d60a790b487631b74149438d81f20c541b743858ea20b42006d05d2092415c00687f70f2216f440b4131867a0f144bf92a3255624141a080630fde2afc8d2813123450d064b7903a867b47c48c9904d23da47ac2b785628637018c1de897f12fa4b945088a2305a25504906414da3e2475c8f791eb0f0e1fdc2d5406780a600241ba806723e2432c8eb91ef029a1e1c35787f7255d019e3d08066829b05348f841cd80ce10d42aa414d92b21edc8f7414391b259cc9994009a09a41748248373077a25fc4bd897d25ca4a7c508819f109e0354004810705a216e4aa040c7923247b2060c0c122a9025e07c83cf01f20f4404b913b052603e41128479054e16a487f88a3118e01143958d93038a388a04bc0f907a203e41e78097063603e4174856b131e0d0419e80c7241a427c8d48217034e23842d483110709031e07c831901f20c6c04b8341018e28d419e856b131e050c55b838d029a035c4de414da02640ec82c86390399050e19e82e90a0e035c893881522e1031e1a0856b012e0c6c07c83b10f260cf40638319029a050a1c2c0f11c2d08b620e85a8829b15ac07c814d10620a4c147847308f201b415385a909ea228c46380451bca1cac7158d931b02388a0a6c56b05d2404c81d8631103607340d38565114624aa063c2e91fd63fb4868909d070a031c8b6814d240a0a4c147905b016e07f4116865b0c1e1aec3e388d711dd0ec61e380f886830d0404bc0f9012e28ca188c8a31719050e84f90d3029a417204bc0f9079e025c51280f90636025c06a810901d20ec42b583c70f26263c1888625227a058c4928a19294a1eac309865b0286543436a81d90b510c461a982e90632141c06b862c812f03e404b90d3079e477c1bf83c70f25025e07c83cf01f20c4418d80f905d228dc4ab87b70f0e0f1c3c98603157e1d2c01c895f12c2069c48488fb1416228c04b87db171a26ec2b2865c92af47748688957234d28de1748a370f6e0c6482490bd203d28de18c905a946b035c8b64a3386220db218dc31b01f1289606b916e94432d040228b149377476c86791a512af1abc4ab8abe92df0a5482b492b971a1972418d081029a42d20aac15521360534867415582b60554837462da24e452c3fb862d0b7224ac41d450781ae40ba04bc063078e0f3c3c983d105d2141c149820f0126025c0aa8af70fee4322283c50721691e4e60d80451ac115ae58e804516c90de60a9956083470de496983e281f31e4c0d180f9000201144b7856b2d5a283c46184dd182e20c24b7c96f00010dd61ba91748f2703e40d187930ad634d400080451a2a34ecb568a0f0d92230c27184dd09d24fbc036883119161cb44dd921b1a4e1894319859d1a41283e68a8a0d89ce5ab2500d1f1209a47bc8f589d38f0e15c401d883490a7137441847a1a5a6288a2b5c1a31a6a03e400080451a2a) (ReplayFast.packedGroup 6 0x45ac0388abd0442116c1358019041900e61ad814b0f36041418e80390a0616542e989c28073052c31080391c363fa47f3811319be072465e86bb04d645aa082c14b005604dc09a81050a02422209ac2bf211d04163dd82ed209217d43fd8979136a20cc2fc88270cb1021e00082650f360f2c53a8b6313fe59c2029c595276d00e62fe8e1a806b0ddc1de897f12f64a8c94f8086801301cc110847104625612001c39b0445000600080030602000c4618001026a000c1cd800111860024001836b06025a72000c00906de0d9c06c8001000600d401c81f308de139c02984dd1099014e1b388a309ce1cf41b780d909ba236425287cd09d20b9c010824b0eb500e6273819e806b00241b38001000606a46a68035030e014a01ad6ad02620eac09040018002000c180800111860a9c45188c70df2000c39e80092d3a0dac0bf86e72b4e0e6c0e34001820a0ba4004836f06ce0a9c00080451c4e00d40a58003045a230c6a688a30d92218c46386fb0e5a1caca3381d902da1f2c2e8926b029a017c03982db170a3f240c29229007105b60228e171146119c0748e270dce569c1cd86a50d6a1f3403682e700f201cc3118e1b0c5251d490d83dd197a166c0c28272820b000c0048367054e05fc00080451a2a1adc373812107361f3468740358012000c01a836b06de04140b681e30602067e0bf819e83c70414273816c82ff0e7c4a9416d8012000408288a3118e1cac0ec80350e5a01147138b651c2e03c45719081047a0a3c27a8de4820b0024001803506de0c040048003006a0dac1b7844707363b04b5683b51f823efc84a89c512c6026c5c68105097a00f201ac003006a0c040b6817f0012000c1b3839f0ba2036442686ad115e2e320b6c00302fe00d4004816d03531f2c1cf88ee82ff00d4001830102fd034606889f482ff00240d4817f006a3534029c1f30cca1cac0298445039b1c0c46341a9806a000c1808009054e05fc001836701b259b437388a30f9a181c229418785b20a7c1ce826503e61cac46188c710ea4b020bfc003006a00241cd816c806b000c01a818702fe3a9c2718003006a1f2c0bf82e3004a007c00a829f0a321e620c3c003006a1f2c0bf82e30d5a0c44153417f800600d4004839f12360d9a092cec12d5a111c1da89f481f3145c060403592360024001836701f2061c01a819f02fe01cc09293b8833f138c19b4035830e00241b38003053e1f145a1898104ca00d4356418780120d9c1cd800282ff5ab4090c1212326413417d91ee81f300241b380030d6e0e6c22c820b19c6464c82680f923dd00e60aa83c512fe4a8c482834102fe083c049803b0072468a0bfc481080a45bcb12912682ab464c82691eb02aa12320b6c30106cd05568f5857123dd031e18180c7209905363f9825a827b20c4817413782aa18c2004c009060a000a004c00300120e1c09b87cb12a623ba09bc00308b204dc1e9800300120e1c19b82a6826f000c0048387026d04c63e29508820b01cc2c2804d020a02f2004c003001204c41e5836d11860bfc09ad1cf002a116416f41318262000c004836d05fe04da098c38f000504962388ce2820b343c67182010b26245a07cc2fb0b8a1154079c88d218100d63968d48801314540048003006a2bfc079818307a226441a98097812e40ba079c003006a0e4c18283d6806b00240018305000600d40bf82c0806b264401a816d03060f2c69f83530b82025e214916c806b0b0400140098006002401a8309130e0e4c7538981123a061c35684e30a32212c92292f2806b00241a980030612261c3e2829f04ca0f4c1e48981002a007ca5b92c113d9002600183090d6d000e0018a07012e03e4004803506260dba01ac0090006472404b8001008a03e415388a31186231c396872b1c2e0764a3391c3101a0f740c080b7026900262aa80032086025c000804501f20ba415388a3118e1cac2b1872d03b206a40a585068007025c001836f01f20c4c04b800306d614c407c81f300120e8439588c700a612f2004c0970a62000c004800d8a2e0642004c09700060dbc07c8313006a025c001836f06d614c407c81f308f624c4004800d07660b3c14587290f6a231c37e84bd0a7604f2004c0970a62000c1b789310002145c167800880a71cac3da403580a6025c001836f000203e4189836f007a003401a40638a2e1faa01ac04505d200f401a81e3256e15941e2897f04922414079809520de3eec84e4035a3e241348f7909514021e1c01a92b70aca20d2029c09700060e3201ec5e106490036127844680132ddc5ba844716de1b2427184e927de01b4593872b24361eb4312803c800714c40018009012e020c00080f908f600dc074895b17c62fa446d892f17d5002600180f90626025c07c853100060c7c3ab8001008a0ba41b380d903e62e94336814b016a0604b138009078a1fa44bf92a3052a469c7dd90c280133f942114003812e000c006816f01f20024190814b00020114174834706ea014c8f891ef23ae42fc865400d8006040c07c8531012e002423781f30642000c0a58001008a0ba41a382bb001a50b42b28125078a25fc12480f3061e0734082806281e7417482d878701e504968f8904d23de47b48eb8787143628b4508922e801b14c404b800901f20c841a3846f03e6000c0a58001008a0ba450083c512fe))) (q (ReplayFast.packedGroup 6 0x21849114067805600042f282a72d5a080c02180c90f4e078c1a481410446305c2348425075a12bc0334223800200ac2f296ad0406010c3d382a706c205040648827182e55ac28b81972a9a1a2c2678ff90cce0bcc8ff91150ce248420a0c00100561794b56820300861e9c064804d03c60d84153844702820a9c3f3822d2129080eb5682a70bca0d544c2415ba34e0a548ff406380aa0f143f4897f25460a548c391a70a9a430a01cc03902b6018a0d1d16d216a45540d1913a83c7010c064804d058506960b8875d22a9047e84a908f023e42720d0c0c9237242548f7849f2099056684c91c32346085c8ff413584062bca083c5230a4a069201cc1e320dd00ae000802b007204d426e810709ce49f20a8c26500a504d601c800100560a840ac41078072000401582650542014a055c80505424cccb3e954a80c7432c0a891ec8073000401583490072041c0158223064204d403183a102e22aac760406380020a9c11181070072209c1908135015602d4a42814b0086018c0d0413580020a9c111810700720c840158447026a037c1d0927d09b655da09ac001054e041c015834f0a1604d4116c51702bd088e01c810700865ab20f1d09502ae426a0e4c1572169071e00f9426834346e48c991f32196153c8f5415f886a4552038c0710eb5047e2a6906e80e318340724039805600041a48039063e00044138001005600e4083834f2a5e558cb56891f023e01c42df8ce480ab464c02a90cb23d600fc14a8b9321ed056e0ae814f219d04d684a90a1211e047c465906e823f425484782eb211100e6000802b100a0a84153810700725ab40f986650f121cac08f8135104e056c0af8517031315b40c8415f805e5274329415b8e5619940008805088e19642b6803c826b041422381238a2e066a08fc001069e00aa083c001068600aa082c105020e47b40af9058820f056c0ae904c820b42540af90128193047c09191b8817f55ac5174055a3d616fc8f6402b80560324189800100560414064813503120d8402a8107009a5a8c23b804d0f4e0a7495d881f00a6545c290802f2a3e02fa09ac10500aa062401581350001062602a802b0002061e14e8159a742014a02ac02b0192013408280010f4e0a9c02a806f06c205640b88313182e55acb518477017e0fac1f889ca82b300ac0648313000200ac08280c9054e01541b08188820f0324015831720e2032401583170fe2163c6b98001009a04143d382a700aa05040b88c172ad600d2005c00b1f7d0326064814b030e04140d088cd039200ac14e800106c2041c9bc8052819304140d0802b0002032409ac4e7053a13a40e38aaf00a503260c38105034223340e48123005600041b08087026a08b40ac83812092032482d41c9a372475c8f9904d023e0b220d0c187020a00ac00082a70a1606840a581e306c2041e09181c9020d048e08f81228343041400081a10055061e01589470056061c18a96ac830f0924000802b020a0a9c1118361049e061c760424f85d21e9cab587f109be145c0cd85890232120c21c83eb099e199c1789057204e19c48304249820a078a0e3c1c706e908b62ec90a0844700ac18a8105000200ac83881a186c20a9c22381a103c724c4153412389d6410a064c0c9024507261e2832f12fe4b940e491cb23c2483c1b98a228393554c40c41a18a2e0b3a0c4c04d299e11dcb51414188ee533a09ad0a1211e424c1649012820f42541e1908e820b00041aa802a806b1a2c4e5402b826a00d4015405586ea0ebc760402b820e04d41b2802b00020414153816f02d605a439e835d11464aec190812f2b4e1a9435c86b52afe166c2eb85e900aa410422b88c509020cc47e541078342041c273800109d206240a041c784ce014a0a0c1a12576222c4438135020e139c000837504ca2ab4911410783420d7439e813506ca000408280d511464aec35a8107103a208c1f985db2a2e09bc0a04107826a0d94082802b020e1d5c19041a9880a45b48b8912717be4552083c0010f36068495d813506ca041406a881f279a041a0d0c2a7026a00d601585170069067e4138000830f145c55840358a160ba48aa91712276449c8a5830f006a40bc3c6831f22d904d601583cf026a1ebc69f416dace22dd209ac3c70055021e5b28b7711c22dd2015c13502da0d940158187010e339a015c16d026a00ac000818719ce0dd4b5684e90313099ca9a8052830f04d4506802a82db14540154135830e0d9401c816d030e0d9401c8049008600ac0008abd026a010c01c8e312afa28a4ab181890f8601c47528ee91f7e3fcc31082b2826b340c2b38134831328a43f8859729ed061e015898520e2061c3d78ec0830f0f24015417f951a2fa20b6c17d082a449a09ac3af09ca340c06a880f0282165c2c3944d18f100ae435802b0d6e010a082c375075e34fa062c3751a7d021e1ba816b034101c68f686f52389010e17291b92a3647ba01cc921008646e2015c02b00721eac69f4053904a27fa01cc395005700ac69f800110d600e477590c51dd2430c42082ef203e43443f88a29054e165ca7b84f90442121201cc0530072201a029c96b007300e44c7804511be41c463a4039807203140c4896a807300043cd808706b600e447a90a1063a054403891710456014a01cc0010072021a038c14b1fd23f9c66f81c90d76) (q (ReplayFast.packedGroup 6 0xba4005800100561ffc0a58077012a209c02a88490f7e0c8405a8a43017e47b48e29205234a426c8fe878b007e085c9ea88e1131d01560158049107a02541b282a100021ffc39e88a30112209c03b800b1a7e209407c86690efe221c3c480550256185c23188b90b5101560a582e9032a02d4521831f00aa018c3f4809911c2130a04ac0770112002c69f800100561ffc04a88490f7e1f244138349014202fc05a859d0b421b543d640bfaa7638e472586271cb102863fc91ec812b00ac00080490112002c69f8077107a092430c8133053a1cf407c8669110e0c4c974819a80ef0224000802b0ffe028442487bf012a00ac00087ff01120284424800b1a7e012445187c706920dd40ba87c90eee1dcc3b3802f0e7a209c15c82b70ca6160405f95290eb628ac13780dd00ee052205fc8c50e56410413c86dd03c202fc08fc1d918cd0286044800b1a7e01241748001005620f432186130c8e0dd4acf83490642062c52180a081f34e8491140a180164e84000800b1a7e0dd41a482a12b3e488c3c4898f013223840d140999c9e399c0ac8e3c812b0c8405a88270ca502260058049005600044218089010e209c32c83ad0071022601580490016022427e83ad032e342c0ca40898056047c015804910860dc40058001075a0e8c27c814b05d2209c15b86530aca02d418a81a10902083c04491c723ba427482d90d112020252044c3bf12fe4b9448280990459002e28a819f0015015602a90948017000401580f90bca02240d6804909d2138c036800b0086339c59b8d3b1a6a349c64586c92455002e024802b11ae002c0d6808909d222c400080f90ffe0a743d38361069202840a29251107a0b0416140f985d206b428580490e7a000445184e909ba03e40ef832103e6145c33281aa83bf012401588d7001606b404484e91162138c00087ff0f7e567c424847b03e61e249e9949d00460a2a07cc0490056002c0d6808909d222c4000829d0f4e0d241b080a1028a227ca4440a186ea00e45a24089801606b4024802b0002052c05085e501f2010c6738d3b1a6a349c27488d509ba138c36487191916341c03688810a2e45b444a81710212269cb4a8cf3129a253c23b84570fc24c6c4ce8b991a6619cc3d28f8d01121234893417186ea0d3c0cb40f9800217943d383610692228c27484dd09c601b407c819b2ad6305c02688c5193241044e540f9850203e40b880c91a6a30246458d0717325204814863b19e503e61ba81951af6355c5cd8c910106531c7c6406386ea0d3c03140a1814201240d6800b01f207cc332832105d2142c39e8001114613a426e851703571cac24c83652306068a07cc00106c2145c189819a8143002c0d68049000200ac3ff87bf2b3e212408c84e909c6235c0f985170cca4f4c3958c1f014208340d58704817f3fe4333837323b2440c33891e280170004413800b000200ac02481ad01f2142c65180bf0086145c0d140bf809200ac46b802b001619643078049107a328c32e80bf035a1cf4000829d06c20d241ba8b45155e00f4911804d157a164c72440bf8002209c05f40c38e7a23542d440bf801600040158049035a03e432c865d1946182c0f986d5017e0c842c586650e7a228c395875b0b521a1482a8364817f0c4c159400b8002209c015804909ba02fc11181ad0002012401580f90406194c08c87ff10921f243e380c3017e010c67384e309d2228c26e873d06ea0d3c072884d003e005c01380e3041a1d6c28b84830322164c0ef800b0d7502fe0008049005606b407c82030ca604643ff88490f921f1c06184e911461d9c1a480bf06ea05e476382c3239e55ac22b84cf0f5a28ba05fc00100561ffc0d6820310921d9c02480f90ca604643e487c70186228c67380c903c6062c026858b08ae473c05f84ce8187138c274873d016a0c841b081f30a2e199436a872b1456064438280c30925080e000802b009206b407c873d107a184c3078647057e0b24021820319ce235c26e8375069e213400f8017290a145c0c8882f0b76088411886bb0cca0a641be42cfa4461d6c3348f38859300040158049035a03e415f8613107a1ffc14e87a706920dd455788d719ce078c160d5c5084a050215fc613107a1cf415f8321030207cc1b2866511aa13743958498857f0a741a48375155e0aee44f922281f31cf43ff87bf1452567c42485950c26191c45184dd01f207cc5a286650e5612641ba42b386920d841ba803d1689088e0b78ab706c9080e1508375153d06b6273804881af06b41fd406781ae2702024c067000200ac3ff82a70406088c1598d1d0d52212c42386190c2e1dd43bb87c700920aec0f9872b057e0c4c28b958a857f07cc332836509562ada15dc00100ce0a9c1018223056600ac68e86a9109618643ff88470eea1ddc3e38049198e111c082831306ca07cc55b80df0cca1cac41388a913ae55da024c04902d202ee1b083208093035423d81f306c21994190806f009202ec36a88f68567088c1d6802a851700b4106411f87460d92031c063023d093e3b6878284470a9c033820304460ba428b82a70a16068a111c223063e019a111c203054e019c015800104460c841b0803d001a111a124c34906e908b680f83e32085088e3ff86a90f7e2114acf82a701f2111c28b868c84070a9c1e7806682b314a40ac4141a582) (ReplayFast.packedGroup 6 0x401a805f0a16139c507800d088e010c037803907360d9201cc03900e6000402692d1157a543c26f8593000a209c023958480df01cc1cf872f06ca11c42c2405f80160c2c006800b053e000402f82a7010e031c01e85e30cb2210c0a8405f80160b64006829f0002139c22380c7007a178c32e81f30f1214fc40f824e80b73fb47e082f91ec5012611e9364808f1c1c4ba4043807a0d840904035806a000402f800a806b0c3400540338bc61972006c001006a0d6c006800b0066012404c80330002003401a836100161ffc3e58d0f008e0484021886a809300d40008033069e002c7a0804900b500ce000800d006a0d84019802b8e7a002c27388a308ce00ac1ae84f9257621ac35b86a5024201ccac24033806a0004081800d06c2002c01581310066137c43296ad024205f40c0806f0aca04640d4848280671714090803302fa04ec8b640478f9628a201ac047001a002c01a8095071e026204ac095054d0286716804518e902561e98035808e00340058035012a026607992ba806b00d4023800b000202541cd818706c9025601a82a680df01bc31080be806b00340058035012a138c28b885a812b00d4023800d00160004b568ec101a20d240988093a856048201ac001104e00d203fc17f17c500d6005839b006901be8f691a505f2481202fc7c5145100d6006800106ca1e9c28b956b032e0644aa68c170069011e005800d16a1010e3e5915307524a62006c00b060a003201dd2a325560d040ad832b234600ec52c400d801a010c132800b053e014c000404380161f2c00087ff001a1cf414f88a308ce010c01588490616011c1a78191032a2094323860b0c1e4e8407c93330cd200fc10f86ff059d011e005830b06020c34006804300560ba469f800b1146119c39e814b11ae1164155805f00fe20841b2800b0f96000414f80f90cd21e2435d85d71e2e055402382950f7a257c24689090aca024c10786de80cf0f74711404380161f2c00087ff001a0a7c27384e310920aac01281f30f121caca4487a319350036000800b00863d04024800d069e016e0688ec0801b0a9c005830b0019012e180836480930a7c3ff87cb0a3217bc3c14043854e00ac00582d904ca0004005829f057500ae1d4800a80470c04005c0230016000401583610d6e21ac1ad804280570124011800b00560004025835500ce0f5c435884320e20e644138659010e016c22540678002002c011804b06aa26ca025c0491146008c005800100561ffc02586b710d6010c06487a7009a078c22b882706921eb403383ad194601bca6780bd0dba455c2cc4067810e00e41ba8659108634fa025c02300161adc43580c9034a008c00586b710d6010c00087a701920d240f1829d00960124451802b020e065c1ba8d3f09fa12d4acb88ab118a0a341fa80e72679012e011800b0092000401586b710d6010c06481750316209c1a483751a7e210c27e865301661d744a4403f8cd2030a011c00100460d6c011800b0056000401f8067104e291418c804a807f008c18c803f0016019c09b856a807f008c18c802b000200fc011800b00ce209c32c860f00920d0c39e8d3f010e1f6409e88d713990226715804518e5019e1e880228097019c043403f80460e5c01540238092002c000802b007e008c3df883d107e0d3c3c98375017605a457a40238002209c000803f06c202541a7802306421d5c00585328047000401587ff012a212401f808900160124011804b2b3e34fc000834f0132186406a88d704e20ee49e9822f0bae329204cd13b22aa0dcc8a5404b812a002c01f804b000102560448001007e0d8404a83210eae008c0058049010e13f404c8d6705210256015804910860224000800b007e0d84011834f075a0ba427e8095010e031c05b8291013345ac0e49154812b2f4c94291c523fa4694867851f23b50226000800b007e0d840118089012a0c840be816902e21e4a04ac00100561ffc0448849007e0d3c005802302021e4c1ba816b02d204ccacf80951e1a1b74ae387892446263c57d88e115ad02564788948811300040158049007e0d84011884301120c8405a817d017e45aa044c02b0092000400580232b3e0eb41e684f309fa13e4146847900ef263c0368055008a018e4708c7280ab38ac65e8de513ee364a011c03f0092000401585e306c2008c3df883d1a5a0c82011c001007e178c00580490056008c32c8ca31086012e1a780c48047000401f800b02de0d3c1ba8793007e00042f1802b06c20604190834f01f604bc0b7804911460ba4005873d108646b427984fd11ae13e402a802d0f02092c3ad8023118a1c4c43d8f831ec23ba4025840512e1008e01682a300461be445c810f041a11e410e8407156501562f188430ca6159401781010e0206141b088a30e7a50cc08780551172565c359848080ab0ba40a080d7084e28bc8b48569224d00fe03183650056022402a803f00ee2adc06f800b0092021c08284f52aed01de02a803f001600e4043406380aa00fc044800b0002209c1a48793074a15ac4c786370141015601f80890092228c005873d000200ac02a8365104e0a8432c8ca30cba20f43058087007a48fc05780a700c6231414c84990e2603e43bf824680c7021c01e88b90b46057c84a90a31105015601f80890016000401588270692328c062403f8112))))) (q (q (q (ReplayFast.packedGroup 6 0x27544f981d91c221b0c1ee947b0f4a1a64a8240af8c8a32f480a8e1a8093022404a8bc9015e025426684b109aa313c07880bb121e01246c984011c2101269678625017603c439087270aca56d40248d951bd2387c0dd9353047a271c4a18945085e218c4c989df084215a4926404981e21c846c98de51c3606ec9a9895b113a169c4e3834d1286022c02488631326205421040bb81e2431c6c940b99bca1da470d40af812a029e0098e16812b002c044401380260a1404480130db62f3439287470c4a0a145ed923b012a011405380af046e228c2b58e111c3602e408984ef012e01b205cc56b1c22386c2568de4815f025402280130e4a4cdc1428cbc8157209c45189c907c24aea053c09524761c940098bdb050a4cdc36d8bcd00f208dc02287470c4a15ac7168e111c361b3411d806d2cbe27449ae84731a2902560098285012a313a04cc23f1869025e2a986cd0e6e07dc44086ed14c1025639280130db62f3499b828517b648ec00488a30ad62fe462a8c61012601b444684ef130608fc61f40938d9a044c96b407388562e7a009c013012601cc4ca82870095024e5c08073802601cc4ca8287011101ce009864f259e024c26a801313161a944ca827d0c9e4b3c91d809b104e040c2f8896d09764aa434185af0f5221ec3b98097012a243c3308072812b237404a4097820657c441392bb10920f2c1d18368812b310c6358bfd0e2e309a049c1d9132a0a1c13e84b1205201e60228cbc80e7265413e828717e207b439b923b188a30d44c586bd18a64b8c43f889d129e25544868a6f0aa6234462488290e8901be30a926c80bf2e04025c0451791004e2698725002619045e6874d26e21a8c136926c8027017c0228bc900be0114009828927c2243c91d81bd0096017c022801305124f84487923b008a15ac03c8e108027017c0228bc90ad6017c0228e2b00be01cc27d806f008a386c03687330c5e154c03c8881002501be03988a309f6017c022923b1b7a07c4049890f00de37846e781db1b1d024e4c6938280e748ec02f8073008a38b470d873510fe18bc2a980790027011456c8ad5011a1b442dc84b10136379411e84d51b2606ec4ad8211275203ac077893312721b8c4fd927903d607bc2bc857700261f547ad4079811a01140de80792816364a03cc1bd0e3e023402284b1099653346f24073808a384202fcc4f1702017c91d8b1d18aa1ec4630405f97022c7402f808924764b3c62a8625001613ec630806d09fa07c437789e30f2501be27d84cb0901017e5c08b1d00be01bc044407183e245e2037c08d001613ec6308c6700da1ccc2a986610d8a24cc7c6405fa476315202dc553011a18bc467404b96ce384c70e82d7197d011e0f888811ed1010e5688045152100f665c804517e900ee5928045162100e6659804517e500d611b8ca68067238c8b38419224900ae0488c12804740b48ad82fb2245003644093b480170114004c8dd18e9000e811901d05de406a000c00b000600241c8800d02e60c1c1eb800b00060024006817307220c1c68787cf19c62bfc00084e10722051437880e10c3500060058003001200340b98391060e0004413807919c6008c68787cd0f9e1dcc3b380cf0cb219742c98a2b1ab224dc37c8f311189008e104820124a202e2006c02b001a002c00180090722261c0118ae707ae02640bb80970b8900ae00680030012002c1c8898700462b9c04c802b2d59008e004830500150026005800300120c9a006c00b1352000a004c00b06160024005800300f200cc01a9549001a0a9c45184fb007100360058009000601e40118033006a552423782e70f9a1f3c3ba81f30cca00dc23a873f17c20354000829f09d2003439585db0076197430d89290a2e09c426d89172c8e19f45df403ba7a61b545f38206806b00d415380090016000c03c88a308b200e612d86e4806b000c019816f02960024000802305d2002c03c850b061a11bc0f982e70cda1f3c574803b12fe0f148c980ed0ad247aa019c0230012000c005800106ca49f4019858d006a13d4153403580060004004802306ca49f400580330b1a0914454882705a61374223810500e207ca019c00300020024011836524fa002c03c8825006a0a9c48a814d006602aa01ac00300160004011836501be002493e880500f2136c0a481f30cca1cac0918179031100ce3ba82e6804b011462a400d8ffe3502004c00b074e000e0058003004a0c1c0048aff01320004006835b0686209c76089c507050096005800300e600240068001004a343c4c087cb01325ab4092834901250096005830b00070024006800b0002000c012803306b6000400680090006002c0988025006600e40218ea72d5a138c4354033807a04f428d83d6804b021c22384e32181000e005830500120004001800d00160a7c01c87ff0f96212468e8025108e021c45184670182031c019860f006900e60048001069e002c14f826501a2014c760402580120004005829f0ffe1f2c42384e30556009415d403581f219a444383b10d75000e0058305001a002c14f8001007a111c0a8800b001a00f4043844709c61374001804a8013002c1c780088057146c04b40098012017c0058001054e00ac1d481868013142c02f8035001a002c00084e7141e111c021807300720d849dc805b00120d447df40398016) (q (ReplayFast.packedGroup 6 0x1b5c946872b0cca08f40fe873f0e36284c50a89a312823bbc12b80e101d213f424a83230286522432d85f30b5e215c42a412d82421d0407c812f020e228c27d800d0dae4a340fe873f008a364c04384b704ea4b0c0e195330dc200040e8822708fe00c41e8812d0b6214dc0c8870f02060d8c1a581b72666235c408412f820e4c9c0064107820e03e4022812109f604bc0ec806d1b02364a090c74101f20a9a083c12f020e052c36484d501f200343a08045034e07641888e1701e2513c50a8a1f13b61f8449381210dba11e483881371186218c0988fbc826f003436e863701e203e40a587411026172c098c4fd0a4e082c3269386824338441ee87a527963c3a083c12f0e82135407c800d008a069c0838b6503b20c44ab7827507ba11e43f8812522ed041e3a0808703fa09d4083802f054e13f4090412f81f20222091c4d51259048605993990dba07f413a92c308f207540e7846d0242048a095c55f03821aea092d6031c21048e01884a70101041e099934681f313a4006847709b61d042888104818f03e40774057801a11ec083800d0246015c05984e5078209dc26d82270462031c1568b0311b62bea02bc3d30e82003426d8123020e01b4b5684e504ee134c08c87f1000e0b1c0008125144e015c087876103225a3412690d8824b07f416f82e1024216c43b387730dae21ec5cb4105820a03ba08dc4b70001043e1b095871185015e02b80192a1e50f202bc1fd25860494114810f00ae040c08d412583fa08cc36b89f11352216c13986ff29e1048e23b800c82431cfc746870b00f9031e0fe873f0482295413983fd02661dcc42e80c682374f3caf982cb087d043eb468190820f11c40064105800203e625b80c481df1d04a75400d801a03bc08684e901df1d0407782a681e701146c98fb300d903be0bf84e1001a136c03687b909c200340bf84db00da236c6d594810189012e41388c2801b003402580f309aa1d04022805f010e228c1888a491c2e541c0ec404b81f2012c45184fb149207640368f6d008a003402580f909aa0c444518a4903b206f407784fb15ae230c494881f261e00bc02984fd109240843e58485056e0f44a7440f9801a03ce3a082a681df1d040e940eda56e07e2025c04b001b13a43a084e5001903ae9a78df28187189c06140e785e20c3a070c0451505029e31380a681bf13e4b36407390ea01ca06ec4d50881035e26a93be81ab002497040d18c7e0eea064c4d50805031e33589e681771d843af4079898e12ba01dc09b123d00360bf86cb080a11a4760806d03e200dcb5682c700f239cc006899f091e4cbc10a803b017501e60f886cb11b628fc057899f1c7a123c99780790429031670488db1c0d02ee71f807983660fac26740738a8a1a2a01eca6922b900ee3689588807301145fc401391020122004c4d30e4e031c00484d51146011400984b100724d9c5ed803b007a01cc02ac05500d901ce01c80c7001212c43938bdb00f2034403940798072031c9b3807880e7004c4d580c6807b199436d88510c4a1c9c5ed80450e72223427c95a71de620a42a8860f0f92195c25c88490afa498424b8235036600f43908255127e4a4410d939b254232da01ecb5f196a4dac70a403b808a076401d8237083a50e46c9403b808a32fc1f4803c80731c9c063800909aa004c258803b185a01cc96793e10c9209f424088a3008a13bcad3882901760314390804b2d0e329c01c8b6b196d03160228bc11c321e5c65a40bb808a364a039c727185a076408680c90562120405d84ef00e621a4022904514be00d2039c045192640a45cf403b89aa031c0228009002612c4062828927c2076401d80c9205201ca062c4d50189034611b84ef0ad6151c036403b8076011465a82891712046c01c86d91d35033e92d806c819b08dc7ec8a3d273503260228cbf20522f2a063c4d3019a002406384d5002603243938bdb090103263938c2d17b613ec27c8c2317f2317461f8b8118aa306c11f81ed01920f9c967864918c1033600480c70e4e2f6c26a8b2e81932e0404490df18cd031e63984d30ad6313c258800909aa133406380c918462fe419c8c3e819313e4377850f136e4a445fc8c1b2c8630fa063c4d526ce03160868008818714a436085530371029e294871d014d030608a862b1f1a24cc49c8999043624940068b9106f6059205cc0451b262f244368de4815f024491c94af043101262d385530c4e27ec4ec85c68017259475c400989a60224269872700120114009800b17b601240ec93e104fa385c390804509622f2465e86d109aa02bc6c94049801600240228013135638b438f86610e4e30b45ed804500262f241ee808513de13546c9938b197a268402480b8817719b402281bd07c9002e005856a815f06ec8294009801231ca053c55314c500262698008809309f499686a725861c9c3a693e1048a22a435094f317ae200c46040098012313a005c4d30112002c716800b00921b6c258887f26ce214431280bb264e313c05380af197a405411b8d931f6e24fc4a19291134629944ea926f099a379456c8ad51c222274918849b28f6098c46886cd07be03344d8869903ea25cc4bc88ed136a14b49168574814f002c053403d9926431c01e40bb80921b6c428862526ce002c00984b1189e385c0578cbd046e3edc49f89432522) (ReplayFast.packedGroup 6 0x1445480b5098a170c26c93171252230c52486f902623a9c6718e7d05be3a3403e801512ea596436f413180f611dc4548a49087a131446184db0a2e13642e184dd016a04c403c834901ba06cc09dc8ad00fe3e4401d8cd4826312a4212836502761ab40988ec0825305446bb407b89ae136428a80b500f613742418f7f2d5901ee26d807a814b230c8e7836e80f7131405a8129033a056404d92511d1a55dc03d81450e7613742418f7f0a2e02943f8816302c9029636e80a52b9a5ad43c493c3144d0596abb92510fe219745138d4f239e24a20b1c5191df504a626d812882770d941b386ad0d524ee451341298136145c26e8f41115202d4262848302ca347475385ef0a32595c978813b10f6199436b872b071639142e792230f921aec110821d0252289a09dc0b509ba146497885ef2cae3a9c68e8483115213145cb88c31d6e488c3e4816300f20d2409d4165816a120c7bf809b0a2e13740b28f7f19c60b7c356868f088d05961548ec0827702d42418f7f09ba131498b88c30dee1be41a7813b082e08a410e822704b104ee077813a82c759a41ff801903f60b0c35d8231144d057e2ee890682b72c2c8a48b2082b3067409f4151876a2dd20a1c2e105be1dcc01083fe827b1c6431b9496827731dc6188b1f17f63074442912881a3194c05f80d0826f008c17c82f7206502d673580b5127903be2e68c6c816b39ac07780b509b63352077c0b508f600dc23784c5046e1374735800117c639b46ed8dd70da24b9a05ac4dd01f2041c0f9872b1c8a207c98b8875013613143c4851709b222a426e83cf08f600dc23a846f01de41a405a829d062a305c15c83490f0604dc9ed85590b4205fc3128608826f11ec23a96832a2502d607c8741026e2efc05a84a30952009caf44137836605fc097c6cb1f2102d63328bbf094611944738021004e00649ed80b50fc64c74190884b029237547668ec081df1af45aa817e81a345fc89f82f322b101063eb8dea8077010426780f9029a00ec27380ef020e08dc26c80c728722bec739874101de130448f81c501f2041c35f871b018e031447c9029252a4d5c4a0817f00da397450a80d10d8e38f2068c63f1eaa0804068403b829a0104267803b09ba138c097806d027608dc0fb921f1dc6253431b87e126c204da09dc0f9027632ba097c03b09c613740a684cf025e04f403681431b5504be07c8cd88077053402084cf01f21d040778107098200ec434891f013604ba01dc04101f2041c3a08ec1046e133c0a680ef038a1c6c01d8e07018e10b201dc4dd0e823b0408386bf24de4a44509944f0075053623b812081a31b7406841218082052c267814d046e04840a84155904e247a0a8c74102fe138c4978ac31dc607dc036414d81f2010426a84cf171e06f45c58107125e3322097c237038a1afc38d8a5f0cee27bc948926f1aad048611b86bf03da4e9430481bd129a253c4a0931b11350336312921a8083133c09781c500821afc26e88a9098e2e340908237019a053403681f7243e3b7c5d788691ca505360e280cd09ba11c40bf938b1ce5033626388a9171a137435f874111b6247c6b7806d08e205fc9b981ed126a494c4a087e10199048626e8120825f04bc02084dd01dd04be02084cf025e11dc26e80f9029a2fac234852f00d9053626e8cda825f135402084cf0d7e198407c871b119a236c4548cd9046e11a40368147244a252c4a689410fc211dc066c0f919b208dc0bf80cd025e042a0a1c1c5096e3d7a098d5490551032e87e925d0f49010626786bf01f2010406584e3026232bc09e8db71b1607dc4348ede827b08dc2718d8d1b72071490f8baf125e37d2098c0410196138c26780f9026201b409d944109ce25344a78941134a267413d8dab1a8e59fc23d8cf28277325c6c08cd88263010406584e3099e2cac0368131288207dc4a79255263612dc6d58c19174504de4978d9c826303e464b9481171d032e23b80cb099e03e46579149177504be3969354819711dc11e8041099e1afc23480cb09ce24bc036944103ee25344a78bad12821f8498d899d019a496c5cd967f08ea2e62066cbe91c9e04e42df8084819703e4267892f171e33640368cc9037a07c460c9253148e24d42df876e80830314267823d0082032c6d684b7287239ca065c121047a198438d8731113a236c6d580c7038a3bbc0669255127e2504084869b14ca27f450a88d10b4a529441485fb0c4a187c72e4041847a133c26a8121019606f4020934510c6230c4138e51175e510407ac46900d9032e23b817e8083227411e86bf0cc21c6c39881bd25c607b4304894d129e2ebc4a087e1139e4c6c09c80850196084c020856f01ea244c955810b0f2a14d2090c0f9020f3b2466d40d18e5a034207cc12109ea003600680f9020d04b60e2865e820f01146f240e183fa09d4205400d808a003407c8ad6801b04b40a581210e8203e409784fb047a01146c9806d096e0f6c0068e1701e218dc7db893f128a25044cc89a3124a2854a2786930d221b2427e8d3f1106058c24a837f089d003602280f9025e048408388a309f6364c03683db096e1c6c3418863001a259c0d98eef083e250a006c12d0e8203e438d80452c82003416a87430d92384a006c04501f204b43a08121025e228c27d8683020e21c44138d9300da0f6c25b814b001a))) (q (ReplayFast.packedGroup 6 0x842698061006e11ec08d8bba80f333dc2388b9480c300540108015000a341c67984d30235008634b8c08802b0084234806d016a0054054802100c201e403e808b018e336492186bd0175031e9129149129e133c98d8922816b0084234806d0042018400a8079015201f4368808b000a240c0f89133121624cc49a8999128202d411e9689058a0294003847709a60ba464883c91992209c91d81231186473cb2240a5a69e132405240b5982a32ba03ec47717d211a4036872708ee0ba405a8b8f04fe490c9eb94250b2215245e787d7011e01f205ac47705d207dc05a87f10a922f3c04787d70a2e40ca05ad23b2b6a2f5434a8bd881532ddc010846900c2005403c806d08ee2c34368887f0e4e0ba40f880a9164e09fc92193d727c250943128591099e15245b687d701223eac7508b6f0c822dc203cc02100c201e4739802108d201b4002802100c2005403c80b5018e3824045872705d207c4068827f24864f5c9f094250b22133c2a49385112a40ca068c08b1f1a24cc948944119b5031e010806100f211dc5f540b580f22de2054cf910a5e02960d99615099d0056030802108ee001458e8b81187e31cc045872705d200545fc827f24864f5ca1285910a92402c03ec515000e0ed482840798e4e11a423b82e909ce145c86080d50a2a509421c964480c30184010846909a6001403c807d014a02a411e8447011602d40638dd901a2133c43c87891186209c0648e4d03663cf2068c1f127061324431804b1c99031e36880151bae335405dc90b000d02d6234847709a60014006812110f2236c33c813d02aa230a054c0c51c05029623b807e80fb0014010806100f211a423b8e0900fe2de40458e6f001a1b2c66d81ed0432531c036407988d20ba427388a30a2e430428a8a49029a04a411c913680c300842698061115901be36586d118dd018623482e909ce145c8388515218201848ad913705de01b489182c70872307444a915e80431454010404d813a0002011c8db1c11008626982e9000a008c010804d1efe120c270806f1b563dfc03c84b705d2120c49883b509be35ea03cc4b705d23dfc24184e116522c3c8148dcd099d01be5a98d8d16ba2ef465881bb03ce24cc49a92911282512c9f4934f1bf204240378df4809b008401184d3000a381c08d8daa80430ba403e8483004213840118005009a01e45a58ba3002a325a03cc2e9090612dc28b872705d24f84a1284cf08b2265c1529644809b362c174848309c232bc5dd8b5b046e022c36881ed271606ec88b8219099e37dc49a86d3179a25040754021804600842698005014a01f4011802109a6001405a80a911b6000403c804d096e00545d040a9820a02a205ace0911b6380a03ec0230042134c0028f7f00f902a600084b71b51029607c807b80f6000204ec4b729c501f600080c700f7538c25b8e0280f3000425b8c94809b000425b8b48804731cc1748023090613840028b81163a30fc00a8bf880473dfc45680218a2a145c26982e9000a17ac7678021009a008c01d8001096e3692026c92f1146139c39e84d30cca1cac36b838b27de12641ec4023800a145c28a82e90bd6008427384e309d20ba48608bf900c244dc03682c7183a27dc60740219d9e139c17484e3218224bc451873d09a60084011803b0cca1cac36b8789071628749f7928d0b9e41c4029849929120344b0c966a80472d646da93911aa9008658b8c11272230a200ad2e303da4fd2002c4d7000a008403c8863016a120c43c84cf09b630245cc9345191500160108079002a0f4c45480b5098a120c002843909b2026c0268727050e49d48358e45265a1d343f8881f0d3e11741b281810045013601080b5090601e443c886309b6133c26e88ad007601fc9a28cd48047008c09b902b05fa44b2010c4dd016a3dfcb568015016a04643f882811efe11c423b807907a61374262850b09b2008408791cf11d2013442d80010322066c66380bb00f622b2010c09b0fe201f414f82e119c60b7c74687cd0ece1dcc3ba8d63004207fc29b887b0dae06da03ec09b0fe222a41948a27044e02a404e82310442560c06e807d10f61cac469407d81521d9c4128891118e278405286f90df605a40c0807d119103763c08859048e3ff4765930080f709344f890eb204a039c86c407980f6131498b872b0e4e230c26b801509ba02d424180dd084a0d2403c40dd89b603b406e81b3087a04ea076c4cf09b60f4c26284a906ca03a4456807f00761e1466a407ba62e1c9c26288c30a2e135c26c801507a6137405a847702321fc407696ad00f6043c1a4950f009a06440cd8cc71d822ac44f840ed898a230c1e9885b02860d3c03c407b802a02d408c87f1115213145cb8eb7262e1c9c37b88c31252135c2e183d309ba289c113809d04620884ac1807b00f23ff419a933c80f7289c254836502d2401c0c083f9158a01ec911407d8c3a187c2ae88ee80f7598c05f405980b203b200ac51500f611a423b88a9016a005439384db01364c5c52488630872133c26c8517284a152403e8b9918124d149c18c7c80fb591416f8e8d0d5a1a3c58e8b0d268a4e0c5914015802a137405a96ac802b01ec234847709ba02d400a886310f210e426c84db0a2e01f46718e7d00463b041da844680fb133c7608447115a01fc9c8803b0fbd005603d846908ee) (q (ReplayFast.packedGroup 6 0x1c67e8d271a4229044f78a651a5e457469e402b990a320c9398acb190d008e03e8013801a005456f84cf0026008c020804d037a00ec11e8469050e1c9c0ee802f24ea41ac8a48e4f00da07c40158cc31c8238d4003889d110a1d8c01e404d807611dc5f4403b847a11a423b8661050e2b7c00486c30e4e077499693d7005e49d4ab786250b2201348a4803b00ae1f5c7d540578e4e0a1c93a8dc50cc21b0c01d872720d60a1c93a8057113a38cc6608763000e266c91c4057850e1c9c93a8e3e80770a1c393927503ba38bc6e5809103ba0a1c39392752bc64cb49eb85910c4a1a9c835800907a6001444081f1007636842728cc4809b2f545e787d72ae90106011846908ee003400a8adf099e0a1c1e98041170630c40f8872703ba00bc93a906b18be31dc62b8c63110a0f52020c02308d211dc006801515be133c33082870d861c9c9eb927520d618948058b81005e30cc03681f118aa02446d08c6080771424578884b25860b1c226899914a6225c43188c3172e207c139833b1d1a46dc8e98377237900be143932d27ae164434f872708d2002439c83d3000a139c45180d521824fbc21c8499144e06041b240238026003400a8adf099e0a1c1e98023090600bc01d872703ba4f5c93a84e10c4a2fa48a4927319863eac665403b808200bc2418adf03c2133c1438009265a4f5c2708591229200ec64b4041805e2b7c26781e1050e002499693d70b222e8c01dc4b7038a265c88382f9222900be639848315be07845c08adf099e138c14380090e4e077499693d724ea41acab784df08b21644805884b005e06fc611402fa212446488085e7223d008e7bf80148027003400a8adf099e0a1c1e98005004611dc234803b00262ef46dc81bd03e21c9c0ee92751bea00ac6f6401388d211dc1438adf000a1c9c0ee932d27ae49d483585910082004c5dd81bd229200bc21d90e6805f1c9c835802f050e4cb49eb85910d4e1a94351800907a600144618b97118a229465784e504e6212c746816f0fa2173c911401380121c9c361871f08d211dc33084e901aa4fbc21d881321ce06f45c38ba717661e3c5d88bb50e6e07dc009403b95be133c1438c4116f630a444081f10e4e077493a906b187230dc1ea8c3a8047003400a8adf099e0a1c00280611efe120c0f08727265a4f5c93a84e10b22008c873804124e645245de40238ea61a2200ac06f2d5a008c736802300de005400684d300ae01e401d804d08d2376c6eb807f09ca07c43688ec1058e11344ce8a6b1cde22748ae88d11cb220a40999593015e38e203cc4d3000a11dc03d4057804601bc00a805719aa134c0028e03009a11a411e8dd700fe14bc36884cf14ba21e4045405780de005426984770002027401dc023000a380a011c06f2d5a005401d800d00de015c00280790046029423480c5020e1c6c6d589af17d1029624180c500da53f40839441129e4c6c5f486cb259a08640d9809107d638f2011c00d002a01bc03c803b00ae134c00280a508d2008c46d8dad19b636645f540a5890621e446d8cdb17d604bc045c1b30f12230c41380c880f3015c002847708e201e4062851d00d901e6062806d020e236c4fb8dac80df005400284e909c601bc267803b00f2341467c87b308ee33c46c08d3680f30054037803b099e138c274800d09a6299c0028477023201e4045811b1b4d022e6d28d8100d901e66c48db51c0a010483b406f89ce138c8608517125e228c274873d002a003426983d3000a19943958a490f1228749f784990bd641c408c86d711a610fc801800106ca289c804824b0eb601bc55184b7154101be41280db00a501860028c3e802b22b427384e309d200146048c3f00da306c63990f317f100360068e6b00de03d40068061002a022c03c86d32486322c69d86d116aa33ca03cc4cf00c21c7c006808b00f23dfc00a848309c2029467a89af1919029611e94c918f612dca1c408b801a3dfc00a8b9880f300340378061002a00145968cf700f233ac27081bb1a1231fc368938b046e4dcc2678933126a4b3c948894128964d3c680864119fd01be0068e6b00c2003400480151efe01bc04580b50da64b3cb0a85c927c2490c0d984370a36057c5cc81f1191608f49718f91129a1b444a08b39014a34a205ac0b501160184037823d001a1c9c7bf8009002a001426780bb03e206f4063888501a209fc92193d70a2a509435384e527064cbc4318933126a230c5cb89991282209c40f827308924c1432b96b30916090c21990da81a345240f8815b27061324431804b1909031e59d93850992218c0258d2a81773dfc5cc40b5811600343938f7f00c20054451892f0a2e03540da8a1d14924f5ca12886310ee21cc2678657270617fa045c00d1efe110c241407d800a341a037c005002a341a030c00d1cd60182010c9f717f1003603e846f00da01f401b802109a60014037800d0236380a006c00d29021b2c5aa8cae80df01f401b800500de30f4637808b015313a4456408b93ee2fda037c02100fa01bc01b8005187e2c7404588ad09d2139c4978bfb183a48ac62f408b93ee03bc2748bf880fb008400a807d011611a467d408b841e120c27196ac80fb0084107801508860184241808b2d5a01f427487b2811700ec03eca572d59018600a8c0880430054010847508ee2e62010c005002a) (ReplayFast.packedGroup 6 0x2e470b8723266e4b3c312805f0c9638443208e1b0016023406980d90186274206cc5530da24b3c31285770a4e4542069c9330187086c2d684f71ac1002e2a9808d0da22b6456a806d2a0624ec0f88047126624e437586631332086c93c860126ba4dfc416882b0faa5a24501800a81730324391933700be022436880090f124b3c31286d30cca313c01e873901a6384405c83eb10f229240d98f4b00f6149c06d940f00da24d460c40b98e4203c499b80090e72036406d80b901e622a412289350e26276c06140db84124f0206cc009005d034e2dc80c900121e243919337259e1b4c332803d0296159432b841310f212041048937005d0326004903910ea3d2a061c5a50e1a4e4a042c005018a03242b580a101a2021465e8505018d0216330873501a2313c65e827d134231944ca8e1b1c220f7470b855301124d9c061805f04a2021427b89ef0d8a01b2068c8dd01110326050856b0192031c044872711ba2f6c6278bc929924e2c0f68de500c2547486b40c984ba002439192cf17b60a5c02f86d30c9e022446e8c4f019221e429c88c281931e5c03040c78396319a062c005131d02fe38988010b6d02ce36e80b326d901364058072805701340154037809a00da017c04d005d02f602680e08157013405540bb809a050205ac04d056902be0268a308153013459f4053809a014a04fc04d013d029602695c4813b01341034091809a565a047c04d229d022e026820480ff0134a4e407d809a522203dc04d258101e6026933280eb01349134073809a1e0a018c04d006101be00492de80430084035c00515ad018e3b380d280c300146c980451845016639395b4809b001454c804515b500b68c89199082243c2015c26f01c100a633286d71de6223400c802b09f213bc27d873d114600b4014824b0eb61df47ba92ba805722349b186d7003200ac451872b0012231c3c4928d29324aea015d36300321b5c395847302ce138c4c893270056022402c804509f632f46c988a30cca3bcc4468e27283e245494684591bca13e401b84b70f2601340d98227044a511c51391410c4a0d64092936f1181013636b88a3251a20a40228cbd1c4e08dc395816713224c9c01585510d0e1a1443894891c36013403a811d28e64db451386252c5618a40c1853d1c2d0166271805900c6313a02cc01926c6228c271872b131e2a5c004959080af379c0228c40809b263c2b58cbd04be386a020c72b2b2900f656b8021808a2a5a00ec62f1c21006623886650dae080400c80412781006623884730042006400e800907ae13e4153401d88b211c4993872b08e600ac01080190dae19941008937111e1ddc3ba801700b20e5c27c83890fe21f442b0801d00ae00f402682a680af196c32b804d00ad00f605e93270e5600ac1b68d69250a00f44c8401d8e56005c10086d700390166238847300420f5c00c40579ad20db2026c6d7104e195c428402188e21cac36b866517b60a9c4478ef30f924aea00dcc81008a2fba00cc2010cca1b5c447801b0d761f24238801900121b9a00dc4710032002455c401980321cac0e680170cca1b5c10093c1111e1aec2b080190eee1dd4395801b06de0d9c06c8031003b07449ed845122fa06c200dd3270e56006a00cd3270e56006400dc47300550066413801704021b5c395866500320d3c00e8bab0036152a00ec019104e223c3bb8775002e080436b872b0cca22cc00e921d27821aec9ed856103a2401c90b401d800a010200cc827000a005c3958365003a22cc0208018803b209c10086d70e5619943438bab00b2006e74993c080331b5c3328201126e039444787770eea4f0435d871327b61584071934a802f080436b872b0cca006c00e847108e6013400b801900ae018444786bb0f9201ac010805300dd01ae36b8057003211c4239806b07ae13e4037c8510b8901ae10080190e5611c42399269050621aa030c01b03ae01cc3438871003a1cac00b802e80af005c0eb868710e201cc395801d003600bc33286d704021cac93496190a8624dc32982830cad006633293270dae080400d801d0e562f9c08b81d700e611c4239868710e2013400b80572c321a0453892690a860064513803d031e00bc49b865680af117c48b8783244601aa01ec87d2c7203dc81e4019802e075c039872b2c32199410086d70d0e21c42a1801d003618940178851126e02fa00bc1d7001201cc39596190cca080436b8473009a1a042388be714e249a42a18017051e13ec56388eb031a17140b680f901e238a4707808f0fae405a00bc01903ae1a1c99384cd254e22d4004804d10e2080423880730a86007400d80170dae19944b4824b0eb600f43c188092b4e0a9a026c47100831cf439c82a6807b1dc449b85b6807720f48d64013802614345ba40378e5656ba017d2c11bfd00ae36b92d9022e501c5d540238e3e4d840e292588043045c5f3836e802712840094015aa6a099c4df40139c7218d4725400d88620cea003c1ed10ce3eba002c00d000e07cc56f847b006e11d4237800509a6004c00a80f909d2098200ac015023632b470287971771005608d8db7195e07dca3d894f2636450c5dd4013801a001c0f98adf0152001c01b846f00c231cc010806c800f004c69d8013001a005456f84cf050e008c05d8c09037a1c9c0ee927520d6452401584e909c2)))) (q (q (ReplayFast.packedGroup 6 0x133400284d508fe13e442684510cfe01a43df85b50fe1004e451803f0d0600ec086800d068a13340698ab710160d2c00284d50042012c00481fd09f611fc0548273074608944268027026222ac03f8012807f034c40588a3099a008445e879d00f200fa099c0d3101600ec01080732d09034e26680051146034c95f8005021f002404080df818a03e462740d389aa228cad384cd000a002427e8076801b003426a800b09f6025e0028480801b133426a809708360784670800b0e56133401d802111465a1400688750666043a04bc09708a2001426a8480812f001426a848100760014004828d099a0d1404e833f0096025c01988bd116a042c06f80d31099037e01d800500120a342668345013a0cfc0258097006622f445a810b01be002a006c73d001a21341ae413189aa19ba097c0810246313a06ec5d501b9027602584d50139025628984d5090e11fc04a8513001213ec2778029025302040448035009900461128227045219fc0f28193002218640a4412189f6002a034c04b001201a2086c6ff0e2101ce438887500e502168909139081e451a02fc373215900b6016805f010a0bcc086405f80be0be417581208233002408c4123838a0762090d101238210448ea410da36643ec208919e81331994b27404d809612c414d8c4e806b013411e8034809b02645f8403fa576043402684a5007d046e0588ba4823301d45e3410ba43a042c1b4411780ea2d92089cc69008a3892078c62b01e1043e03c810d87462362085c0e32501041602280f900a9038607c8045197e3d7c6e140cf819e043200ec01d1c35005e082801701c22c649b3810a802f0384369801716d2043c7728018821f043c27d8b4e821f03841078443159e0352085cb73010e006406a8863021627bc9489383169e13bc27d8b5725c62c92078c72101e22a9c50481b313b20fb2086c5611ff5041e37d923c820b005c5b440f780121342063ccbd003245240634049a4c6224c024409fa58604d404f40f5800a3ffa040c50b01010136150804c80931ccc02440f3874616a2077c0050dc103b6706808d178503ae709804518ad034606880eb20da057485840eb82ae3722032c06522b242e40a9903081cf314407c8e28809b1efc02640e59b7e03e461540e196c603e458c40dd8c1646b2067c21d0452245a05fc0792cf9028605090aa817702fc8954069851e00ca016c02d00bf017c882840f2215017e206886e8027197400980ce806700cc76b90ec809f01d4602403b899a22ec0258009000a00ec027801900d202040448cbd0f2e313a027c687018e002406286bf009602040448de5065a313a01dc827001200141d280c500be0d8c1ac803b044a089c0cd80870c6e013a01dc4d50042209440f800b00f2014c39e8827099a22ec00281e108361994240806908a2338405d803b116d017e02f800b05d21354002848709aa0084412881f00f20ba40298b51104e22ec1af83590012001423f85e508a2289c05d8227045620f432980b30cb1020604080c480bf01d4004805f018901a626a8009021a0a9a02fc4cd0c4a209c06d8069000a1c64627804b096203e402f81bb0d96352c8298ca680bf03e4004886b09fe11cc02f40db800a26e206cc73b2bb501a64138068817f4394206916280d3008403488bb001620943b2805280d3135401084cd00d2034c1fd83fd004e06bc42f88bf017e002a069c4f9001502fe39e8053108602fa067c0cf2362467420890f8819f033c8fd840d223903468ac9085029e42e2067c40f0832443a064c0c50c6e2d92061c009018a4e9c70b40a1a14e1034859409d80d23c8c781840d1e65025e7928f05081a3cd204ac009054d02168c690ef0822461203ac50b00ea0206470808880f7011461f40758012262202dc6bf0ec629fa025c4d500c100f66f18045187900c604e80810061008e188800a803323fc0028bc8802f2334005c005012a028471588db000a0314042800b0142034412e814b00121dec31280171c2e190470d965f13de012c0a5825d0ef6190470d8113247638443128727007a002401180c727c21e240648289011201ec04b88c700da006403a402390c6313c2a986610e3e4a5c3608147179219dc03681c508da018200bc14b001609743bd86250e4e02840688c4f046e00f400480f10e42008c431805b0db6005c06386610186204c46387091132229c1fb8e1b0c8a3844a2e87a500c227bc0529291244a51ec03681e9126d030e07886250afe51dcae88e1a802f0974627823710c6016c0a5877b0e4e00f400480c900f6231c40980170afe56aa03dd327115201ec00c8054802f0974627823710c6016c39385b92686052c3bd86db01e2189440982250d0a550c29380170b9601b4a6589d880b7052c02f828902c2016a011c14b04ba1dec6278237001201bc46188a9102637942bf8e1b0c8a3844011805f05121a7402dd3e1018d008e0a580890012230c409877b0c4a384462780f10b7243d4063802307ba01842e5847913ba15ec4c8400b814203440048c4f197a002c9b3805f018603a40788e1724762e344138e1115761bf470d852700b5030e0048c4f0e4e4d9c02f80cf037a1c7c12980c31285033e11e8de511522314431810b13f223f427680ce8187313c0de8089263627cc06781e726c2264405cc46b00c1002e06380a10112) (q (ReplayFast.packedGroup 6 0x7640338e111c2e43f432f80cb0c662854126886313b656c4004401b8016228c52480c5010200040308003800a228c0108c4f1c2e12dc07c8de5197a13bc11b80332522284c2488e23004e1cac0018089003600b43648053107a37bc70d4033a44a01b2001c003008100be0018036805b000c017402b800624a2014c0030621009e00187888047000c9f7401f8006231200dc003118d005600190588027000c01140118c4e169c2a986610e3a14a4024400d808a3182000c0030001002646180038016001404480090102313c01580090102133400184d500a9000e00180090102313c0258029001a1b2400c8b5519790036025800919761e5c08c40038012020462781d90112000c152804b0962265a001c00b000a0024009801b09f213bc446835700761cf4006804b09aa4aec27d845908b6114400a8a4f1aca34fc00f8473005208a41eb886b002205ec0138a050ef2018c43d802d010a0bd4177800306fe40da016c013003600ec44684ef000a002427c84d509f6116c00a801f00524aec22c8a4f08e608a41eb83570e7a00440138a0510d635948a04027800a01d462781d9001221ac02584b101b257c432380b50fe204944cb8ea305da3e3a00fd2bb11461cf426a81e108361994395968519c21c4c33e80fd20f50056009801b09de001426a84fb00ea00d444684512576002427c803b009600b4243801f051a0f44019804d10ea21c400a802709720282016c013003611cc04a401b800a006c1e384cd021e13fa013c8a3001a008403f807d00f24aea009c4d50026133400280090102313c08280c480271354006803b06d2004c45180d700a21cf4010888d09f2569c22d802703c25a0c395968510e219f443a802c804f0014006803b06d2004c26a84fb00ea00246b284ef11461164ad384f9111a035c39e822721ba00a433f8749007a485c7e8802713d60194510403d801a00ec1b4801309de00a400284fb00ea00d402880e9020601d401e86e9009a02d201ec075009a02b2013c0d7001a485c7e89359097242c402f90ae802700240408013000a002401380df051d00ae07c80c4804f1334002804b0026013c5b2802b09aa003401d83690012009c0fe80e501ce3f2c01f85f7026200cc43188bd0ab63aec01e8c4d188e25740658c44807f002400280e701ca006c26a88a300421a0c07f969714aa023c0514027800a006c4518013001a00ec1b48021004e1a0c02b86a5110e518ca34830b00e655240558875007d01ce002800d11ae0ebc91940579146008446c84ff007e20fc41c8072804f02744518013001a00ec1b4873d009617dc0988033117a042c08d824b28c61c4c382802711b1013e01584ef005213ec00280a8805713544518013001a00ec1b480050e7a0084025800909020a4c27c84ef09f6569c04e804f006a114400f810b1182021c0158057014212e441e807f00e6013202bd35f028a092c9a6402b974a17dc356824b027e1c4c013c0dd00c9004e00284d50026120427784fb00ea00d400f804d0096002426a803b001a228c0028013090213ec243828d111a114401984ef013a01d40108369020203ec04584592b4e040c39e887510e201f406180bb059a194c2c18320803f01d4025800900ae007c65f8e291b322f2a009c03b001a0da408180e9001201dc04080b3099a001400484b10026039c02b801f197e00ac6e18b5329ca5102009c0050166006c0588fdd09aa03d426688a30012004c01380e50147313c01ec04b001203e401e8d811c41004e05888a311b2001401084ff006a313c1d680a3002602bc80181d88167135400284fb005211cc0598075016a313c266800500ea00d400981d8816b01d4025801f0056044c70c812d01d501de266800504ea01dc01480a8815b12c400f802b1c3a044c70c86291ded02a60048128807f00240408035015200fa03bc4d5099a001413a800900ed00fe026803e8153012c004812e80ff20dc367406980f241ea027c04b09aa22f439680330bee19ba01fc009096238a4070801e805b01f483d402b801238a2013c00509aa12040fe82752586006c1e884fd0e7e00ec006802100121994b4286d7200654cc05a80ef017a00ac067870f0322066403988110256040c93381b6803f01d4628401b89aa11fa009c03b001a012c25889970eaa0a94093400d801600342668345067e001426a80d30026007c00d81fd09f601fc1d186aa8037007c013876702661dac00984cd01a6228c39e800d068a0cfc002804b09aa00fc00d8a2708fe08ac11384f9094a127401688bd013a03ca01fc01f004e1d9c099876b002613340698ab7001a0d1401d834b067e001426a800908e6359c19083fd015a089c05880b700d2045ca2f88bd2662034200fc0270ece1334069839f109a007c33a4027899a034c1d1884d003e009c157803f0555009e0068005099a034c1d1907900260d1419f84d5004e013c27f86ab00ff359c23f404f899a034c1d1884d094a228c39e80e30eb613ec01f801a804f013c26a84cd01a60e8c42684a511461cf4071875b0cfe009c0098345067e012c098802c809f133406983a3109a228c39e834500760cfc26a88bd0132042a00dc005009612c400d804f00ea08dc68b94391a2100fe239800c8027034c00684cd000a004c01f8473074613fa01fc013007e034c3df8133068a) (ReplayFast.packedGroup 5 0x29243d2811e800b006401c802d000a1e5c43c8060808300dc0058727007e00e45ed8019185a009406a8863002a004c06d8041126627bcb2487a50366047cb0a8096808301b40058727007e00e45ed801901ee03543d188a300424a449d28c5b046a00340018837107a029404b40398072006a006c00d006100feb528008800b0014063403d800a015201dc0050ad500de0028792806b00143bd4033800a0a22018c0051c3500b60028c4e803b00146b0401b800a32f200bc00509fd00560028088801f2a9c078812280130004002802d01aa03dc3d1872726ce13ec451873d001209f44d084fd26f63a6c0da881f28da1a7c35186a7135a1de442492c310f61f2c8d68713048209bc007809f0909003e961803102020af421d805c801300140049367005a243c0198025002e00dc27e80350052001400e80f710261c9c932936701aa228c244873d004a51b432b88510e9a1a7c3528499257609a44148713003646b40e3800f20ca00542459110806f00145408a8f00261a74021403581aa03dc3d193670e4e13ec45187dd00fa06d41348002805b035407b87a327c24b3c01380210059002606a80f70f46008400493e1259e009c016c02900a609f4016400989f64d9c08f94fb0cc2035407b87a3004a218c0048021008a4d9c27d8873003201b40f88881006a2c740238c6100fa014a01ac9a126f6318454a8c5c806713d403d84f5005700146f24009808a00940048c6f09f603dc9b38c3110262e0c27a84fd183a00ac58f827d132a26840da93e118be318c41480a718d100ae06a8863008a0edc8a68071126a12cc3f0802910f2317c3d28c68804b0094015402d80fa195a015c0051c21007e00289908037001404680ed014e2f02004c7410003004c040800080071cf41ae88d9100201e2000c0051c56001400588a3003600046278009018a2b5c364871b01f2385c0018cbd00c208dc524887310ee07640158d3f006601f4ad3802d00da033400f4033800a4e9c70d874300b604743798a12805b001495f402b90ee21cc00588a301222364445807900a600b41998106803f21cc43b807d28d616cc05f4009818a0014627800b1146007c39581d90056002400d800101f2385c0018cbd00c208dc0198625274e0324a358fc9021200d400c81bd175e4fa201ac5570dba1844ad6847925e100ce00280f9197a08dc56b88a3003e1cac0ec86c30e2a1be400488130e86284c50a8a172522086c4a0931b006609340298825103e20a403c888900321b74a3d894b03d2510c9d98e1a8067001407c8cbd046e04e478980191c361b742ab8ef3243601b200dc00500020204062801b189e))) (q (q (ReplayFast.packedGroup 4 0x262007c00f001900ae0048045001613bc015402f82420022007c001001e002400580f709f6004c409857f0071003e005802901b50026000806d0026002c0188015001e009400480930071003e0368015005e00c401982371d02007c007923b01b5003e009800f08f20182019c02f008a4d9c00d4031805e0114019802500620004322874f000200bc01980250dba01140188645002a01b40028371007208dc740801f016e4a1cadb87e524922f349678bc48067002c01780010db615940228009002a004c036803100722204088823703ee586c4a6894f12821f844ce803300c211240208bcd01b501069a784091f6d00ce01480d5264e036c43187a503b100be005801900020014036804327c200cc00480f701aa1e8c36c932d0cca0084017826b0ab20102021c1f1008a03544319385121d010639e888b0d7500fe2cf802480071b4c391873f0cca002407b88a31d3614fc27e826904d6200402c8069000500ee36c8024802700ec002c001001603543938015007e2f6c002800b008213e401b84ef0e4e30b40128bdb003200fc01c80d510c6004c06d8045187e08fc97183e7129a00343f086490f4a4b3c08f404180161c9c616802517b6006401f803901aa218c00a88a30026036c0368005008a01042798c3f25c627dc4a680610fc2) (ReplayFast.packedGroup 3 0x43938045007200840028013001600d461f88a3005203dc0048625047e036c41288d7002e13e401b964312ee254463089252b6a01f430794a309e219a436d8ef2802f000400580150042035401c8045003630fc393806d002e27dc0078060803700043938045007222a4722809b00de20944318021000a004c005803509e6036c27780090c4a00dc03688291f2a04444a689510fc227a45c88c612b6a01f401280270f4a319a007c0910013014c01140078002002c0078015005608f40178009008a006c0098019000e1e5c05c801e801f002444682010db6003c01088a301aa03dc42888d9104a207c41e80d9014a)) (q (ReplayFast.packedGroup 2 0x1400584fd001600540108013000a00dc39384fb01aa03dc0018029001201b4409881f104a047c06d882903e21c7486f806110e6029403e87bf0f92003408a862b000e03042d386050076020c4f295a1007d001e3608010800b002c002802d000e0074000800500d61c9c06a84f309f2003c01e40058036) (ReplayFast.packedGroup 0 0x1000a000c9b380188007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43133 : (runProg 6 (evenMask 217) (s43133,get4 s43133 0) p43133).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z1999 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [17] [40, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 15] [40] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 51] [40] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 39] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6241 := (m.poolC false [15, 20] [40] 0 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6273 := (m.poolC false [15, 51] [40] 0 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6281 := (m.poolC false [15, 54] [40] 0 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 54] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  intro h16 h56 h64 h78 h86 h92 h95 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u22 := (R u86 Z1095 86)
  have u28 := (R u92 Z1413 92)
  have u31 := (R u95 Z1572 95)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s43133 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u113 Z2712 113),Z6676,(R u1 Z3 1)⟩,⟨(R u107 Z548 107),Z3721,Z7778,(R u107 Z548 107)⟩,⟨Z1305,(R Z5075 u78 78),Z1305,Z1305⟩,⟨Z2017,Z5742,Z2017,Z2017⟩⟩,⟨⟨Z139,(R u43 Z3009 43),(R Z6923 u16 16),Z139⟩,⟨Z820,Z4082,Z820,Z820⟩,⟨(R (R u92 Z1462 92) u124 124),Z5198,(R (R u92 Z1462 92) u124 124),(R (R u92 Z1462 92) u124 124)⟩,⟨Z2201,Z5964,Z2201,Z2201⟩⟩,⟨⟨(R u86 Z285 86),Z3351,Z7210,(R u86 Z285 86)⟩,⟨(R u92 Z1017 92),(R (R Z4717 u56 56) u120 120),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨(R u95 Z1620 95),Z5366,(R u95 Z1620 95),(R u95 Z1620 95)⟩,⟨(R u109 Z2319 109),Z6162,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z392,Z3548,(R Z7393 u16 16),Z392⟩,⟨Z1161,(R (R (R Z4917 u56 56) u78 78) u120 120),Z1161,Z1161⟩,⟨Z1867,Z5593,Z1867,Z1867⟩,⟨(R u113 Z2519 113),Z6358,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u86 Z2770 86),Z6742,(R u65 Z25 65)⟩,⟨(R u92 Z599 92),Z3765,(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R Z1333 u28 28),(R Z5119 u78 78),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2047,Z5774,Z2047,Z2047⟩⟩,⟨⟨Z174,(R u45 Z3125 45),Z7006,Z174⟩,⟨(R u113 (R u65 Z875 65) 113),Z4262,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u95 Z1495 95),(R (R Z5254 u56 56) u120 120),(R u95 Z1495 95),(R u95 Z1495 95)⟩,⟨(R u107 Z2227 107),Z6009,(R u107 Z2227 107),(R u107 Z2227 107)⟩⟩,⟨⟨Z323,Z3393,(R Z7293 u16 16),Z323⟩,⟨Z1038,Z4768,Z1038,Z1038⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5386 u56 56) u120 120),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u45 Z2338 45),Z6226,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u1 Z411 1),Z3579,Z7442,(R u1 Z411 1)⟩,⟨(R u95 Z1188 95),Z4986,(R u95 Z1188 95),(R u95 Z1188 95)⟩,⟨Z1888,Z5637,Z1888,Z1888⟩,⟨(R u113 Z2552 113),Z6406,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z2832,Z6794,(R u1 Z42 1)⟩,⟨(R u109 Z657 109),Z3820,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1358,(R (R Z5145 u78 78) u124 124),Z1358,Z1358⟩,⟨Z2077,(R Z5815 u124 124),Z2077,Z2077⟩⟩,⟨⟨Z192,(R (R u126 Z3205 126) u128 128),Z7068,Z192⟩,⟨(R u86 Z928 86),Z4514,(R u86 Z928 86),(R u86 Z928 86)⟩,⟨(R (R Z1544 u22 22) u62 62),(R (R Z5281 u56 56) u120 120),(R (R Z1544 u22 22) u62 62),(R (R Z1544 u22 22) u62 62)⟩,⟨(R u43 Z2244 43),Z6056,(R u43 Z2244 43),(R u43 Z2244 43)⟩⟩,⟨⟨Z348,Z3452,(R Z7315 u16 16),Z348⟩,⟨(R u86 Z1124 86),Z4816,(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z1772,Z5511,Z1772,Z1772⟩,⟨Z2435,(R Z6272 u16 16),Z2435,Z2435⟩⟩,⟨⟨Z476,Z3620,Z7517,Z476⟩,⟨(R (R Z1225 u22 22) u56 56),Z5013,(R (R Z1225 u22 22) u56 56),(R (R Z1225 u22 22) u56 56)⟩,⟨Z1959,(R (R Z5668 u56 56) u120 120),Z1959,Z1959⟩,⟨(R u113 Z2603 113),Z6460,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z2942,Z6854,(R u1 Z89 1)⟩,⟨(R (R Z747 u16 16) u31 31),Z3868,(R (R Z747 u16 16) u31 31),(R (R Z747 u16 16) u31 31)⟩,⟨(R u92 Z1395 92),(R (R (R Z5174 u56 56) u78 78) u120 120),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z5853 u56 56) u120 120),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩⟩,⟨⟨(R u65 Z233 65),(R u64 Z3283 64),(R Z7179 u16 16),(R u65 Z233 65)⟩,⟨Z984,(R (R Z4634 u56 56) u120 120),Z984,Z984⟩,⟨(R u95 Z1604 95),Z5328,(R u95 Z1604 95),(R u95 Z1604 95)⟩,⟨(R u45 Z2297 45),Z6118,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨(R Z375 u16 16),Z3496,(R Z7344 u16 16),(R Z375 u16 16)⟩,⟨(R u86 Z1140 86),Z4861,(R u86 Z1140 86),(R u86 Z1140 86)⟩,⟨(R u107 Z1830 107),(R (R Z5547 u56 56) u120 120),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2500 49),Z6314,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨(R Z508 u78 78),Z3677,Z7602,(R Z508 u78 78)⟩,⟨Z1266,Z5046,Z1266,Z1266⟩,⟨Z1984,Z5708,Z1984,Z1984⟩,⟨(R Z2654 u56 56),Z6528,(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u113 Z2719 113),Z6692,(R u1 Z8 1)⟩,⟨(R u107 Z557 107),Z3737,Z7784,(R u107 Z557 107)⟩,⟨Z1313,(R (R (R Z5084 u56 56) u78 78) u120 120),Z1313,Z1313⟩,⟨Z2022,(R (R Z5749 u56 56) u120 120),Z2022,Z2022⟩⟩,⟨⟨Z152,(R u107 Z3041 107),Z6937,Z152⟩,⟨(R Z824 u78 78),(R (R Z4108 u56 56) u120 120),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1466,Z5203,Z1466,Z1466⟩,⟨Z2205,Z5972,Z2205,Z2205⟩⟩,⟨⟨Z300,Z3357,Z7233,Z300⟩,⟨Z1022,(R Z4726 u124 124),Z1022,Z1022⟩,⟨(R u95 Z1624 95),(R Z5370 u124 124),(R u95 Z1624 95),(R u95 Z1624 95)⟩,⟨(R u109 Z2323 109),Z6178,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z396,Z3555,Z7405,Z396⟩,⟨(R u95 Z1176 95),Z4927,(R u95 Z1176 95),(R u95 Z1176 95)⟩,⟨Z1875,Z5603,Z1875,Z1875⟩,⟨(R u49 Z2524 49),Z6376,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z2787,Z6758,(R u65 Z29 65)⟩,⟨(R u92 Z607 92),Z3774,(R u92 Z607 92),(R u92 Z607 92)⟩,⟨(R u92 Z1337 92),(R Z5127 u78 78),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨Z2051,(R Z5780 u124 124),Z2051,Z2051⟩⟩,⟨⟨Z178,(R u126 (R u109 Z3141 109) 126),Z7039,Z178⟩,⟨Z898,Z4378,Z898,Z898⟩,⟨(R u95 Z1503 95),Z5260,(R u95 Z1503 95),(R u95 Z1503 95)⟩,⟨(R u107 Z2232 107),Z6018,(R u107 Z2232 107),(R u107 Z2232 107)⟩⟩,⟨⟨Z329,Z3412,(R Z7300 u16 16),Z329⟩,⟨(R Z1064 u22 22),(R Z4781 u124 124),(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨Z1742,(R Z5394 u124 124),Z1742,Z1742⟩,⟨(R u109 Z2360 109),(R Z6240 u16 16),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u65 Z440 65),Z3595,Z7457,(R u65 Z440 65)⟩,⟨(R u95 Z1192 95),Z4997,(R u95 Z1192 95),(R u95 Z1192 95)⟩,⟨(R u45 Z1899 45),Z5646,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u113 Z2556 113),Z6426,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z2836 u120 120),Z6809,(R u65 Z62 65)⟩,⟨(R u109 Z664 109),Z3842,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R (R Z1383 u28 28) u31 31),(R Z5150 u78 78),(R (R Z1383 u28 28) u31 31),(R (R Z1383 u28 28) u31 31)⟩,⟨Z2084,(R Z5825 u124 124),Z2084,Z2084⟩⟩,⟨⟨(R u1 Z200 1),(R u126 Z3209 126),Z7098,(R u1 Z200 1)⟩,⟨Z953,(R (R Z4538 u56 56) u120 120),Z953,Z953⟩,⟨(R u86 Z1550 86),(R (R Z5288 u56 56) u120 120),(R u86 Z1550 86),(R u86 Z1550 86)⟩,⟨(R u43 Z2248 43),Z6076,(R u43 Z2248 43),(R u43 Z2248 43)⟩⟩,⟨⟨Z352,Z3458,(R Z7321 u16 16),Z352⟩,⟨(R u86 Z1128 86),Z4833,(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z1779,(R Z5518 u124 124),Z1779,Z1779⟩,⟨Z2483,(R Z6278 u16 16),Z2483,Z2483⟩⟩,⟨⟨Z483,Z3639,Z7535,Z483⟩,⟨(R u86 Z1229 86),(R (R Z5017 u56 56) u120 120),(R u86 Z1229 86),(R u86 Z1229 86)⟩,⟨Z1965,Z5682,Z1965,Z1965⟩,⟨(R u113 Z2613 113),Z6480,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z2962,Z6871,(R u1 Z102 1)⟩,⟨(R u95 Z753 95),Z3882,(R u95 Z753 95),(R u95 Z753 95)⟩,⟨(R u92 Z1440 92),(R (R Z5180 u78 78) u124 124),(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z5859 u56 56) u120 120),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩⟩,⟨⟨Z247,Z3319,(R Z7184 u16 16),Z247⟩,⟨Z989,(R (R Z4680 u56 56) u120 120),Z989,Z989⟩,⟨(R u95 Z1608 95),Z5339,(R u95 Z1608 95),(R u95 Z1608 95)⟩,⟨(R u45 Z2301 45),Z6134,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z380,Z3503,(R Z7363 u16 16),Z380⟩,⟨(R u86 Z1144 86),Z4867,(R u86 Z1144 86),(R u86 Z1144 86)⟩,⟨Z1841,Z5561,Z1841,Z1841⟩,⟨(R u113 Z2507 113),Z6328,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z512,Z3684,Z7641,Z512⟩,⟨Z1279,(R (R (R Z5051 u56 56) u120 120) u124 124),Z1279,Z1279⟩,⟨Z1988,Z5716,Z1988,Z1988⟩,⟨(R (R Z2676 u120 120) u124 124),Z6580,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z2731,Z6719,(R u1 Z14 1)⟩,⟨(R (R Z586 u16 16) u28 28),Z3756,Z7789,(R (R Z586 u16 16) u28 28)⟩,⟨Z1317,(R Z5104 u78 78),Z1317,Z1317⟩,⟨Z2029,(R (R Z5757 u56 56) u120 120),Z2029,Z2029⟩⟩,⟨⟨Z161,(R Z3047 u124 124),Z6954,Z161⟩,⟨Z828,(R Z4158 u78 78),Z828,Z828⟩,⟨Z1483,(R (R Z5231 u56 56) u120 120),Z1483,Z1483⟩,⟨(R u43 Z2213 43),Z5980,(R u43 Z2213 43),(R u43 Z2213 43)⟩⟩,⟨⟨Z308,Z3373,Z7246,Z308⟩,⟨(R u92 Z1026 92),(R Z4751 u78 78),(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨(R u95 (R u92 Z1652 92) 95),Z5376,(R u95 (R u92 Z1652 92) 95),(R u95 (R u92 Z1652 92) 95)⟩,⟨(R u109 Z2327 109),Z6190,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z400,Z3564,Z7423,Z400⟩,⟨Z1180,(R Z4934 u124 124),Z1180,Z1180⟩,⟨Z1880,Z5609,Z1880,Z1880⟩,⟨(R u49 Z2528 49),Z6384,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z2809 u56 56),(R Z6773 u16 16),(R u65 Z34 65)⟩,⟨(R u92 Z611 92),Z3799,(R u92 Z611 92),(R u92 Z611 92)⟩,⟨(R u92 Z1344 92),(R (R Z5135 u78 78) u124 124),(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨Z2058,Z5797,Z2058,Z2058⟩⟩,⟨⟨Z184,(R u109 Z3150 109),(R Z7056 u16 16),Z184⟩,⟨(R Z906 u22 22),Z4452,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1519,(R Z5265 u124 124),Z1519,Z1519⟩,⟨(R u107 Z2236 107),Z6032,(R u107 Z2236 107),(R u107 Z2236 107)⟩⟩,⟨⟨Z333,Z3418,(R Z7304 u16 16),Z333⟩,⟨(R u86 Z1071 86),Z4791,(R u86 Z1071 86),(R u86 Z1071 86)⟩,⟨Z1748,Z5403,Z1748,Z1748⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6248 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z455,Z3602,Z7477,Z455⟩,⟨Z1201,Z5003,Z1201,Z1201⟩,⟨(R u109 Z1925 109),Z5654,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u49 Z2576 49),Z6434,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z2893,Z6824,(R u65 Z66 65)⟩,⟨(R Z692 u16 16),Z3854,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u95 (R u92 Z1387 92) 95),(R (R Z5154 u78 78) u124 124),(R u95 (R u92 Z1387 92) 95),(R u95 (R u92 Z1387 92) 95)⟩,⟨Z2093,(R (R Z5834 u56 56) u120 120),Z2093,Z2093⟩⟩,⟨⟨(R u1 Z213 1),(R Z3237 u31 31),Z7140,(R u1 Z213 1)⟩,⟨Z959,Z4558,Z959,Z959⟩,⟨(R u126 Z1558 126),(R (R Z5299 u56 56) u120 120),(R u126 Z1558 126),(R u126 Z1558 126)⟩,⟨(R u43 Z2252 43),Z6096,(R u43 Z2252 43),(R u43 Z2252 43)⟩⟩,⟨⟨Z357,Z3464,(R Z7330 u16 16),Z357⟩,⟨(R u86 Z1132 86),(R (R Z4845 u56 56) u120 120),(R u86 Z1132 86),(R u86 Z1132 86)⟩,⟨Z1784,(R Z5529 u124 124),Z1784,Z1784⟩,⟨(R u49 Z2490 49),(R Z6284 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z489,Z3652,Z7552,Z489⟩,⟨(R u86 Z1239 86),(R Z5026 u124 124),(R u86 Z1239 86),(R u86 Z1239 86)⟩,⟨Z1970,Z5693,Z1970,Z1970⟩,⟨Z2626,Z6500,Z2626,Z2626⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u126 Z2978 126),(R Z6901 u16 16),(R u65 Z116 65)⟩,⟨(R u95 Z767 95),Z3890,(R u95 Z767 95),(R u95 Z767 95)⟩,⟨(R u92 Z1445 92),(R Z5186 u78 78),(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨Z2175,(R Z5867 u124 124),Z2175,Z2175⟩⟩,⟨⟨Z262,Z3323,Z7190,Z262⟩,⟨Z995,(R (R Z4696 u56 56) u120 120),Z995,Z995⟩,⟨(R u95 Z1612 95),Z5347,(R u95 Z1612 95),(R u95 Z1612 95)⟩,⟨(R u45 Z2310 45),Z6146,(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z384,Z3519,(R Z7367 u16 16),Z384⟩,⟨Z1148,(R (R Z4885 u56 56) u120 120),Z1148,Z1148⟩,⟨Z1853,(R (R Z5573 u56 56) u120 120),Z1853,Z1853⟩,⟨(R u113 Z2511 113),Z6336,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u43 Z522 43),Z3708,Z7656,(R u43 Z522 43)⟩,⟨Z1286,(R Z5063 u78 78),Z1286,Z1286⟩,⟨Z1992,Z5727,Z1992,Z1992⟩,⟨(R (R Z2680 u120 120) u124 124),Z6588,(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z2759 u22 22) u62 62),(R Z6732 u16 16),(R u65 Z21 65)⟩,⟨(R (R Z590 u16 16) u28 28),Z3761,(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1327,(R Z5110 u78 78),Z1327,Z1327⟩,⟨Z2041,(R Z5765 u124 124),Z2041,Z2041⟩⟩,⟨⟨Z166,Z3105,Z7002,Z166⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z4176 u56 56) u78 78) u120 120),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1489 u31 31),Z5247,(R Z1489 u31 31),(R Z1489 u31 31)⟩,⟨(R u43 Z2223 43),Z6005,(R u43 Z2223 43),(R u43 Z2223 43)⟩⟩,⟨⟨Z315,Z3380,Z7273,Z315⟩,⟨(R u92 Z1032 92),(R Z4758 u78 78),(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨(R u95 Z1659 95),Z5381,(R u95 Z1659 95),(R u95 Z1659 95)⟩,⟨(R u45 Z2331 45),Z6214,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z404,Z3572,Z7432,Z404⟩,⟨Z1184,(R (R Z4948 u56 56) u120 120),Z1184,Z1184⟩,⟨Z1884,Z5624,Z1884,Z1884⟩,⟨(R u49 Z2532 49),Z6392,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z2828,Z6781,(R u1 Z38 1)⟩,⟨(R u45 Z625 45),Z3813,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R u92 Z1348 92),(R Z5140 u78 78),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨Z2067,(R (R Z5807 u56 56) u120 120),Z2067,Z2067⟩⟩,⟨⟨Z188,(R u126 Z3201 126),(R Z7062 u16 16),Z188⟩,⟨(R u86 Z921 86),(R (R Z4497 u56 56) u120 120),(R u86 Z921 86),(R u86 Z921 86)⟩,⟨Z1531,Z5271,Z1531,Z1531⟩,⟨(R u107 Z2240 107),Z6044,(R u107 Z2240 107),(R u107 Z2240 107)⟩⟩,⟨⟨Z341,Z3436,(R Z7309 u16 16),Z341⟩,⟨Z1083,(R Z4796 u124 124),Z1083,Z1083⟩,⟨Z1756,Z5411,Z1756,Z1756⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6260 u16 16),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z466,Z3615,Z7503,Z466⟩,⟨Z1218,Z5007,Z1218,Z1218⟩,⟨Z1943,(R Z5660 u124 124),Z1943,Z1943⟩,⟨(R u49 Z2587 49),Z6442,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u113 Z2928 113),Z6850,(R u65 Z70 65)⟩,⟨Z696,Z3861,Z696,Z696⟩,⟨(R u95 (R u92 Z1391 92) 95),(R Z5166 u78 78),(R u95 (R u92 Z1391 92) 95),(R u95 (R u92 Z1391 92) 95)⟩,⟨(R Z2099 u120 120),(R (R Z5843 u56 56) u120 120),(R Z2099 u120 120),(R Z2099 u120 120)⟩⟩,⟨⟨(R u65 Z226 65),(R Z3258 u128 128),(R Z7174 u16 16),(R u65 Z226 65)⟩,⟨Z969,(R (R Z4575 u56 56) u120 120),Z969,Z969⟩,⟨(R u95 Z1600 95),(R (R (R Z5307 u56 56) u120 120) u124 124),(R u95 Z1600 95),(R u95 Z1600 95)⟩,⟨(R u107 Z2273 107),Z6110,(R u107 Z2273 107),(R u107 Z2273 107)⟩⟩,⟨⟨Z365,Z3489,(R Z7337 u16 16),Z365⟩,⟨(R u86 Z1136 86),Z4854,(R u86 Z1136 86),(R u86 Z1136 86)⟩,⟨(R u107 Z1818 107),(R Z5539 u124 124),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2495 49),Z6300,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z501,Z3671,Z7598,Z501⟩,⟨Z1254,(R (R Z5038 u56 56) u120 120),Z1254,Z1254⟩,⟨Z1976,(R Z5699 u124 124),Z1976,Z1976⟩,⟨(R Z2650 u56 56),Z6520,(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u126 Z2991 126),(R Z6917 u16 16),(R u65 Z126 65)⟩,⟨Z810,(R (R Z4034 u56 56) u120 120),Z810,Z810⟩,⟨(R u92 Z1453 92),Z5194,(R u92 Z1453 92),(R u92 Z1453 92)⟩,⟨Z2179,Z5956,Z2179,Z2179⟩⟩,⟨⟨(R Z273 u22 22),Z3327,Z7196,(R Z273 u22 22)⟩,⟨Z1002,(R (R (R Z4709 u56 56) u120 120) u124 124),Z1002,Z1002⟩,⟨(R u95 Z1616 95),Z5358,(R u95 Z1616 95),(R u95 Z1616 95)⟩,⟨(R u109 Z2314 109),Z6154,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z388,Z3525,(R Z7379 u16 16),Z388⟩,⟨Z1154,(R (R Z4900 u56 56) u120 120),Z1154,Z1154⟩,⟨Z1862,(R Z5578 u124 124),Z1862,Z1862⟩,⟨(R u113 Z2515 113),Z6344,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u43 Z532 43),Z3715,Z7703,(R u43 Z532 43)⟩,⟨Z1299,(R (R (R Z5069 u56 56) u78 78) u120 120),Z1299,Z1299⟩,⟨Z1996,(R Z5735 u124 124),Z1996,Z1996⟩,⟨(R u49 Z2693 49),Z6596,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u113 Z2713 113),Z6680,(R u1 Z4 1)⟩,⟨(R u107 Z551 107),Z3724,Z7779,(R u107 Z551 107)⟩,⟨Z1306,(R Z5077 u78 78),Z1306,Z1306⟩,⟨Z2018,(R (R Z5743 u56 56) u120 120),Z2018,Z2018⟩⟩,⟨⟨Z141,(R u43 Z3016 43),(R Z6925 u16 16),Z141⟩,⟨Z821,Z4084,Z821,Z821⟩,⟨(R (R u92 Z1463 92) u124 124),Z5199,(R (R u92 Z1463 92) u124 124),(R (R u92 Z1463 92) u124 124)⟩,⟨Z2202,(R Z5965 u16 16),Z2202,Z2202⟩⟩,⟨⟨(R u86 Z289 86),Z3352,Z7218,(R u86 Z289 86)⟩,⟨Z1018,(R (R Z4718 u56 56) u120 120),Z1018,Z1018⟩,⟨(R u95 Z1621 95),Z5367,(R u95 Z1621 95),(R u95 Z1621 95)⟩,⟨(R u109 Z2320 109),(R Z6170 u16 16),(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z393,Z3550,Z7399,Z393⟩,⟨Z1164,(R (R Z4918 u78 78) u124 124),Z1164,Z1164⟩,⟨Z1869,(R (R Z5594 u56 56) u120 120),Z1869,Z1869⟩,⟨(R u113 Z2521 113),Z6366,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u126 Z2777 126),Z6743,(R u65 Z26 65)⟩,⟨Z602,Z3767,Z602,Z602⟩,⟨(R u92 Z1334 92),(R (R (R Z5123 u56 56) u78 78) u120 120),(R u92 Z1334 92),(R u92 Z1334 92)⟩,⟨Z2048,(R (R Z5775 u56 56) u120 120),Z2048,Z2048⟩⟩,⟨⟨Z175,(R u126 (R u109 Z3134 109) 126),Z7007,Z175⟩,⟨(R u113 (R u65 Z876 65) 113),Z4270,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1497,(R Z5255 u124 124),Z1497,Z1497⟩,⟨(R u107 Z2228 107),Z6010,(R u107 Z2228 107),(R u107 Z2228 107)⟩⟩,⟨⟨Z324,Z3394,(R Z7295 u16 16),Z324⟩,⟨Z1042,Z4772,Z1042,Z1042⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5391,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u109 Z2356 109),(R Z6234 u16 16),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u1 Z414 1),Z3589,Z7454,(R u1 Z414 1)⟩,⟨(R u95 Z1189 95),(R (R Z4987 u56 56) u120 120),(R u95 Z1189 95),(R u95 Z1189 95)⟩,⟨Z1889,(R (R Z5639 u56 56) u120 120),Z1889,Z1889⟩,⟨(R u113 Z2553 113),Z6414,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z2833,Z6797,(R u1 Z43 1)⟩,⟨(R u109 Z659 109),Z3823,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1360,(R Z5147 u78 78),Z1360,Z1360⟩,⟨Z2079,(R (R Z5819 u56 56) u120 120),Z2079,Z2079⟩⟩,⟨⟨Z193,(R (R u126 Z3206 126) u128 128),Z7073,Z193⟩,⟨Z933,Z4516,Z933,Z933⟩,⟨(R (R Z1545 u22 22) u62 62),(R Z5282 u124 124),(R (R Z1545 u22 22) u62 62),(R (R Z1545 u22 22) u62 62)⟩,⟨(R u43 Z2245 43),Z6060,(R u43 Z2245 43),(R u43 Z2245 43)⟩⟩,⟨⟨Z349,Z3454,(R Z7316 u16 16),Z349⟩,⟨(R u86 Z1125 86),Z4819,(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z1775,Z5515,Z1775,Z1775⟩,⟨(R Z2457 u16 16),(R Z6273 u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z477,Z3632,Z7532,Z477⟩,⟨(R Z1226 u56 56),Z5014,(R Z1226 u56 56),(R Z1226 u56 56)⟩,⟨Z1961,(R Z5669 u124 124),Z1961,Z1961⟩,⟨(R u113 Z2604 113),Z6466,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z2946,Z6863,(R u1 Z91 1)⟩,⟨(R (R Z748 u16 16) u31 31),Z3875,(R (R Z748 u16 16) u31 31),(R (R Z748 u16 16) u31 31)⟩,⟨(R u95 Z1397 95),(R (R Z5175 u78 78) u124 124),(R u95 Z1397 95),(R u95 Z1397 95)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z5854 u124 124),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩⟩,⟨⟨(R u65 Z237 65),(R u64 (R Z3287 u62 62) 64),(R Z7181 u16 16),(R u65 Z237 65)⟩,⟨Z985,(R (R Z4636 u56 56) u120 120),Z985,Z985⟩,⟨(R u95 Z1605 95),Z5333,(R u95 Z1605 95),(R u95 Z1605 95)⟩,⟨(R u45 Z2298 45),Z6120,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨(R Z377 u16 16),Z3498,(R Z7347 u16 16),(R Z377 u16 16)⟩,⟨(R u86 Z1141 86),Z4863,(R u86 Z1141 86),(R u86 Z1141 86)⟩,⟨Z1833,(R Z5548 u124 124),Z1833,Z1833⟩,⟨(R u49 Z2502 49),Z6316,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z509,Z3680,Z7603,Z509⟩,⟨Z1275,(R (R Z5047 u56 56) u120 120),Z1275,Z1275⟩,⟨Z1985,Z5712,Z1985,Z1985⟩,⟨Z2664,Z6574,Z2664,Z2664⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u113 Z2720 113),Z6696,(R u1 Z9 1)⟩,⟨(R u107 Z558 107),Z3738,Z7785,(R u107 Z558 107)⟩,⟨Z1314,(R (R Z5085 u78 78) u124 124),Z1314,Z1314⟩,⟨Z2025,(R Z5751 u124 124),Z2025,Z2025⟩⟩,⟨⟨Z158,(R u107 Z3042 107),Z6939,Z158⟩,⟨(R Z825 u78 78),(R Z4109 u124 124),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1471,(R (R Z5204 u56 56) u120 120),Z1471,Z1471⟩,⟨Z2206,Z5974,Z2206,Z2206⟩⟩,⟨⟨Z303,Z3359,Z7236,Z303⟩,⟨(R u92 Z1023 92),Z4735,(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z1625,Z5372,Z1625,Z1625⟩,⟨(R u109 Z2324 109),Z6182,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z397,Z3557,Z7406,Z397⟩,⟨Z1177,Z4931,Z1177,Z1177⟩,⟨Z1876,(R (R Z5604 u56 56) u120 120),Z1876,Z1876⟩,⟨(R u49 Z2525 49),Z6378,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z2801,(R Z6764 u16 16),(R u65 Z30 65)⟩,⟨(R u92 Z608 92),Z3793,(R u92 Z608 92),(R u92 Z608 92)⟩,⟨Z1341,(R Z5128 u78 78),Z1341,Z1341⟩,⟨Z2053,(R (R (R Z5783 u56 56) u120 120) u124 124),Z2053,Z2053⟩⟩,⟨⟨Z179,(R u109 Z3143 109),(R Z7053 u16 16),Z179⟩,⟨Z899,Z4404,Z899,Z899⟩,⟨(R u95 Z1506 95),Z5262,(R u95 Z1506 95),(R u95 Z1506 95)⟩,⟨(R u107 Z2233 107),Z6020,(R u107 Z2233 107),(R u107 Z2233 107)⟩⟩,⟨⟨Z330,Z3413,(R Z7301 u16 16),Z330⟩,⟨(R Z1065 u22 22),Z4785,(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1743,Z5396,Z1743,Z1743⟩,⟨(R u126 (R u109 Z2361 109) 126),(R Z6241 u16 16),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩⟩,⟨⟨(R u65 Z443 65),Z3596,Z7458,(R u65 Z443 65)⟩,⟨Z1193,(R (R Z4998 u56 56) u120 120),Z1193,Z1193⟩,⟨(R u45 Z1905 45),(R (R (R Z5647 u56 56) u120 120) u124 124),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u113 Z2557 113),Z6428,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z2837 u120 120),Z6812,(R u65 Z63 65)⟩,⟨(R Z665 u78 78),Z3845,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R Z1384 u28 28),(R Z5151 u78 78),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2086,(R (R Z5828 u56 56) u120 120),Z2086,Z2086⟩⟩,⟨⟨(R u1 Z201 1),(R (R u126 Z3210 126) u128 128),Z7109,(R u1 Z201 1)⟩,⟨Z954,(R (R Z4540 u56 56) u120 120),Z954,Z954⟩,⟨(R u126 Z1552 126),(R Z5289 u124 124),(R u126 Z1552 126),(R u126 Z1552 126)⟩,⟨(R u43 Z2249 43),Z6084,(R u43 Z2249 43),(R u43 Z2249 43)⟩⟩,⟨⟨Z353,Z3460,(R Z7323 u16 16),Z353⟩,⟨(R u86 Z1129 86),(R (R Z4834 u56 56) u120 120),(R u86 Z1129 86),(R u86 Z1129 86)⟩,⟨Z1780,Z5520,Z1780,Z1780⟩,⟨(R Z2484 u128 128),(R Z6280 u16 16),(R Z2484 u128 128),(R Z2484 u128 128)⟩⟩,⟨⟨Z484,Z3641,Z7536,Z484⟩,⟨(R u86 Z1230 86),(R Z5018 u124 124),(R u86 Z1230 86),(R u86 Z1230 86)⟩,⟨Z1966,(R (R Z5683 u56 56) u120 120),Z1966,Z1966⟩,⟨(R u113 Z2614 113),Z6484,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z2966,Z6872,(R u1 Z104 1)⟩,⟨(R u95 Z756 95),Z3883,(R u95 Z756 95),(R u95 Z756 95)⟩,⟨(R u92 Z1441 92),(R Z5182 u78 78),(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5861 u124 124),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩⟩,⟨⟨Z249,Z3320,(R Z7185 u16 16),Z249⟩,⟨Z990,(R (R Z4693 u56 56) u120 120),Z990,Z990⟩,⟨(R u95 Z1609 95),Z5341,(R u95 Z1609 95),(R u95 Z1609 95)⟩,⟨(R u45 Z2306 45),Z6136,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z381,Z3505,(R Z7364 u16 16),Z381⟩,⟨(R u86 Z1145 86),Z4868,(R u86 Z1145 86),(R u86 Z1145 86)⟩,⟨Z1847,(R (R Z5562 u56 56) u120 120),Z1847,Z1847⟩,⟨(R u113 Z2508 113),Z6330,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u43 Z516 43),Z3688,Z7653,(R u43 Z516 43)⟩,⟨Z1280,(R (R Z5053 u56 56) u120 120),Z1280,Z1280⟩,⟨Z1989,(R (R Z5721 u56 56) u120 120),Z1989,Z1989⟩,⟨(R Z2677 u120 120),Z6582,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z2734,Z6722,(R u1 Z18 1)⟩,⟨(R Z587 u16 16),Z3758,Z7791,(R Z587 u16 16)⟩,⟨Z1324,(R Z5106 u78 78),Z1324,Z1324⟩,⟨Z2032,(R Z5758 u124 124),Z2032,Z2032⟩⟩,⟨⟨Z162,(R u64 Z3057 64),Z6962,Z162⟩,⟨(R Z829 u78 78),(R Z4160 u78 78),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1484,Z5237,Z1484,Z1484⟩,⟨(R u43 Z2214 43),Z5984,(R u43 Z2214 43),(R u43 Z2214 43)⟩⟩,⟨⟨Z309,Z3375,Z7259,Z309⟩,⟨(R u92 Z1029 92),(R Z4752 u78 78),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨(R u95 Z1653 95),Z5377,(R u95 Z1653 95),(R u95 Z1653 95)⟩,⟨(R u109 Z2328 109),Z6192,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z401,Z3566,Z7425,Z401⟩,⟨Z1181,Z4936,Z1181,Z1181⟩,⟨Z1881,(R (R Z5613 u56 56) u120 120),Z1881,Z1881⟩,⟨(R u49 Z2529 49),Z6386,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩⟩,⟨⟨⟨Z35,(R Z2810 u56 56),(R Z6774 u16 16),Z35⟩,⟨Z613,Z3800,Z613,Z613⟩,⟨(R u92 Z1345 92),(R Z5137 u78 78),(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨Z2060,(R (R Z5798 u56 56) u120 120),Z2060,Z2060⟩⟩,⟨⟨Z185,(R u126 Z3189 126),(R Z7057 u16 16),Z185⟩,⟨Z907,(R (R Z4454 u56 56) u120 120),Z907,Z907⟩,⟨Z1520,Z5268,Z1520,Z1520⟩,⟨(R u107 Z2237 107),Z6036,(R u107 Z2237 107),(R u107 Z2237 107)⟩⟩,⟨⟨Z335,Z3432,(R Z7305 u16 16),Z335⟩,⟨(R u86 Z1072 86),Z4792,(R u86 Z1072 86),(R u86 Z1072 86)⟩,⟨Z1749,(R (R Z5404 u56 56) u120 120),Z1749,Z1749⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6250 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z459,Z3603,Z7481,Z459⟩,⟨Z1206,Z5004,Z1206,Z1206⟩,⟨(R u109 Z1930 109),Z5655,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u49 Z2577 49),Z6436,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u49 Z2898 49),Z6830,(R u65 Z67 65)⟩,⟨(R Z693 u16 16),Z3858,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u92 Z1388 92),(R Z5156 u78 78),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R Z2096 u120 120),(R Z5836 u124 124),(R Z2096 u120 120),(R Z2096 u120 120)⟩⟩,⟨⟨Z218,(R u95 Z3250 95),Z7141,Z218⟩,⟨Z960,Z4572,Z960,Z960⟩,⟨(R u126 (R u86 Z1560 86) 126),Z5302,(R u126 (R u86 Z1560 86) 126),(R u126 (R u86 Z1560 86) 126)⟩,⟨(R u107 Z2269 107),Z6102,(R u107 Z2269 107),(R u107 Z2269 107)⟩⟩,⟨⟨Z359,Z3465,(R Z7332 u16 16),Z359⟩,⟨(R u86 Z1133 86),(R Z4846 u124 124),(R u86 Z1133 86),(R u86 Z1133 86)⟩,⟨(R u43 Z1789 43),Z5531,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2491 49),Z6294,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z495,Z3653,Z7558,Z495⟩,⟨(R u86 Z1241 86),Z5030,(R u86 Z1241 86),(R u86 Z1241 86)⟩,⟨Z1972,(R (R Z5694 u56 56) u120 120),Z1972,Z1972⟩,⟨Z2628,Z6508,Z2628,Z2628⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u126 Z2979 126),Z6902,(R u65 Z117 65)⟩,⟨Z772,(R Z3979 u78 78),Z772,Z772⟩,⟨(R u92 Z1447 92),(R (R (R (R Z5187 u56 56) u78 78) u120 120) u124 124),(R u92 Z1447 92),(R u92 Z1447 92)⟩,⟨Z2176,(R (R (R Z5870 u56 56) u120 120) u124 124),Z2176,Z2176⟩⟩,⟨⟨(R Z268 u22 22),Z3324,Z7191,(R Z268 u22 22)⟩,⟨Z996,(R Z4697 u124 124),Z996,Z996⟩,⟨(R u95 Z1613 95),(R (R Z5348 u56 56) u120 120),(R u95 Z1613 95),(R u95 Z1613 95)⟩,⟨(R u45 Z2311 45),Z6148,(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨Z385,Z3521,(R Z7368 u16 16),Z385⟩,⟨Z1149,(R (R Z4890 u56 56) u120 120),Z1149,Z1149⟩,⟨Z1856,(R Z5574 u124 124),Z1856,Z1856⟩,⟨(R u113 Z2512 113),Z6338,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u43 Z528 43),Z3710,Z7657,(R u43 Z528 43)⟩,⟨Z1287,(R Z5064 u78 78),Z1287,Z1287⟩,⟨Z1993,(R (R Z5728 u56 56) u120 120),Z1993,Z1993⟩,⟨Z2681,Z6590,Z2681,Z2681⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z2760 u22 22) u56 56) u62 62),Z6733,(R u65 Z22 65)⟩,⟨(R (R Z591 u16 16) u28 28),Z3762,(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R Z1328 u28 28),(R (R (R Z5111 u56 56) u78 78) u120 120),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2043,(R (R Z5770 u56 56) u120 120),Z2043,Z2043⟩⟩,⟨⟨Z167,(R u45 Z3119 45),Z7003,Z167⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4238 u56 56) u120 120),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1490 u31 31),Z5249,(R Z1490 u31 31),(R Z1490 u31 31)⟩,⟨(R u43 Z2224 43),Z6006,(R u43 Z2224 43),(R u43 Z2224 43)⟩⟩,⟨⟨Z318,Z3382,Z7278,Z318⟩,⟨(R u92 Z1033 92),(R Z4760 u78 78),(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨(R u92 Z1668 92),Z5382,(R u92 Z1668 92),(R u92 Z1668 92)⟩,⟨(R u45 Z2333 45),Z6216,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z405,Z3574,Z7435,Z405⟩,⟨(R u95 Z1185 95),(R (R Z4975 u56 56) u120 120),(R u95 Z1185 95),(R u95 Z1185 95)⟩,⟨Z1885,Z5626,Z1885,Z1885⟩,⟨(R u113 Z2549 113),Z6394,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z2829,Z6784,(R u1 Z39 1)⟩,⟨(R u45 Z627 45),Z3816,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R u92 Z1349 92),(R Z5141 u78 78),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨(R Z2074 u56 56),(R Z5808 u124 124),(R Z2074 u56 56),(R Z2074 u56 56)⟩⟩,⟨⟨Z189,(R u126 Z3202 126),(R Z7064 u16 16),Z189⟩,⟨(R u86 Z922 86),(R (R Z4498 u56 56) u120 120),(R u86 Z922 86),(R u86 Z922 86)⟩,⟨(R Z1540 u22 22),Z5272,(R Z1540 u22 22),(R Z1540 u22 22)⟩,⟨(R u107 Z2241 107),Z6048,(R u107 Z2241 107),(R u107 Z2241 107)⟩⟩,⟨⟨Z344,Z3437,(R Z7311 u16 16),Z344⟩,⟨Z1094,Z4798,Z1094,Z1094⟩,⟨Z1768,(R (R (R Z5412 u56 56) u120 120) u124 124),Z1768,Z1768⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6266 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z471,Z3616,Z7506,Z471⟩,⟨(R Z1222 u22 22),(R (R Z5008 u56 56) u120 120),(R Z1222 u22 22),(R Z1222 u22 22)⟩,⟨Z1950,Z5662,Z1950,Z1950⟩,⟨(R u49 Z2588 49),Z6444,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u113 Z2930 113),Z6851,(R u65 Z71 65)⟩,⟨(R Z697 u16 16),Z3863,(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R u95 (R u92 Z1392 92) 95),(R Z5167 u78 78),(R u95 (R u92 Z1392 92) 95),(R u95 (R u92 Z1392 92) 95)⟩,⟨(R Z2100 u120 120),(R Z5844 u124 124),(R Z2100 u120 120),(R Z2100 u120 120)⟩⟩,⟨⟨(R u65 Z227 65),(R u64 Z3270 64),(R Z7175 u16 16),(R u65 Z227 65)⟩,⟨Z970,(R (R Z4576 u56 56) u120 120),Z970,Z970⟩,⟨(R u95 Z1601 95),(R (R Z5309 u56 56) u120 120),(R u95 Z1601 95),(R u95 Z1601 95)⟩,⟨(R u107 Z2275 107),Z6112,(R u107 Z2275 107),(R u107 Z2275 107)⟩⟩,⟨⟨Z366,Z3491,(R Z7338 u16 16),Z366⟩,⟨(R u86 Z1137 86),(R (R Z4855 u56 56) u120 120),(R u86 Z1137 86),(R u86 Z1137 86)⟩,⟨(R u107 Z1819 107),Z5541,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2496 49),Z6304,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z505,Z3672,Z7599,Z505⟩,⟨Z1255,Z5042,Z1255,Z1255⟩,⟨Z1979,Z5701,Z1979,Z1979⟩,⟨(R Z2651 u56 56),Z6522,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z2996 u124 124),(R Z6918 u16 16),(R u65 Z127 65)⟩,⟨Z811,(R (R Z4035 u56 56) u120 120),Z811,Z811⟩,⟨(R u92 Z1456 92),Z5195,(R u92 Z1456 92),(R u92 Z1456 92)⟩,⟨Z2195,Z5958,Z2195,Z2195⟩⟩,⟨⟨(R u86 Z276 86),Z3328,Z7197,(R u86 Z276 86)⟩,⟨Z1005,(R (R (R Z4710 u56 56) u120 120) u124 124),Z1005,Z1005⟩,⟨(R u95 Z1617 95),(R (R Z5359 u56 56) u120 120),(R u95 Z1617 95),(R u95 Z1617 95)⟩,⟨(R u109 Z2315 109),Z6156,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z389,Z3545,(R Z7380 u16 16),Z389⟩,⟨Z1155,(R Z4910 u78 78),Z1155,Z1155⟩,⟨Z1863,(R (R (R Z5581 u56 56) u120 120) u124 124),Z1863,Z1863⟩,⟨(R u113 Z2516 113),Z6350,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u107 Z542 107),Z3716,Z7721,(R u107 Z542 107)⟩,⟨Z1301,(R (R Z5070 u78 78) u124 124),Z1301,Z1301⟩,⟨Z1999,Z5738,Z1999,Z1999⟩,⟨(R u49 Z2694 49),Z6640,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u113 Z2714 113),Z6682,(R u1 Z5 1)⟩,⟨(R u107 Z554 107),Z3733,Z7782,(R u107 Z554 107)⟩,⟨Z1307,(R Z5078 u78 78),Z1307,Z1307⟩,⟨Z2020,(R Z5744 u124 124),Z2020,Z2020⟩⟩,⟨⟨Z146,(R u43 Z3018 43),(R Z6926 u16 16),Z146⟩,⟨Z822,Z4104,Z822,Z822⟩,⟨(R (R u92 Z1464 92) u124 124),Z5200,(R (R u92 Z1464 92) u124 124),(R (R u92 Z1464 92) u124 124)⟩,⟨Z2203,(R Z5966 u16 16),Z2203,Z2203⟩⟩,⟨⟨(R u86 Z292 86),Z3353,Z7227,(R u86 Z292 86)⟩,⟨(R u92 Z1020 92),(R (R Z4719 u56 56) u120 120),(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨(R u95 Z1622 95),Z5368,(R u95 Z1622 95),(R u95 Z1622 95)⟩,⟨(R u109 Z2321 109),(R Z6172 u16 16),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z394,Z3551,Z7400,Z394⟩,⟨Z1167,Z4925,Z1167,Z1167⟩,⟨Z1870,(R Z5595 u124 124),Z1870,Z1870⟩,⟨Z2522,Z6368,Z2522,Z2522⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u126 (R u86 Z2778 86) 126),(R Z6748 u16 16),(R u65 Z27 65)⟩,⟨(R u92 Z603 92),Z3769,(R u92 Z603 92),(R u92 Z603 92)⟩,⟨(R u92 Z1335 92),(R (R Z5124 u78 78) u124 124),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨Z2049,(R Z5776 u124 124),Z2049,Z2049⟩⟩,⟨⟨Z176,(R u126 (R u109 Z3137 109) 126),Z7025,Z176⟩,⟨Z883,Z4296,Z883,Z883⟩,⟨Z1498,Z5257,Z1498,Z1498⟩,⟨(R u107 Z2229 107),Z6012,(R u107 Z2229 107),(R u107 Z2229 107)⟩⟩,⟨⟨Z326,Z3395,(R Z7296 u16 16),Z326⟩,⟨Z1056,Z4774,Z1056,Z1056⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5392,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u109 Z2357 109),(R Z6236 u16 16),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u1 Z423 1),Z3591,Z7455,(R u1 Z423 1)⟩,⟨Z1190,(R Z4988 u124 124),Z1190,Z1190⟩,⟨Z1890,(R (R Z5643 u56 56) u120 120),Z1890,Z1890⟩,⟨(R u113 Z2554 113),Z6422,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z2834 u120 120),Z6800,(R u1 Z44 1)⟩,⟨(R u109 Z660 109),Z3825,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R (R Z1381 u28 28) u31 31),(R Z5148 u78 78),(R (R Z1381 u28 28) u31 31),(R (R Z1381 u28 28) u31 31)⟩,⟨Z2080,Z5823,Z2080,Z2080⟩⟩,⟨⟨Z194,(R (R u126 Z3207 126) u128 128),Z7086,Z194⟩,⟨Z936,Z4536,Z936,Z936⟩,⟨(R u86 Z1547 86),Z5285,(R u86 Z1547 86),(R u86 Z1547 86)⟩,⟨(R u43 Z2246 43),Z6066,(R u43 Z2246 43),(R u43 Z2246 43)⟩⟩,⟨⟨Z350,Z3455,(R Z7317 u16 16),Z350⟩,⟨(R u86 Z1126 86),(R (R Z4822 u56 56) u120 120),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z1777,Z5516,Z1777,Z1777⟩,⟨Z2476,(R Z6274 u16 16),Z2476,Z2476⟩⟩,⟨⟨Z478,Z3635,Z7533,Z478⟩,⟨(R (R Z1227 u22 22) u56 56),Z5015,(R (R Z1227 u22 22) u56 56),(R (R Z1227 u22 22) u56 56)⟩,⟨Z1962,(R (R Z5676 u56 56) u120 120),Z1962,Z1962⟩,⟨(R u113 Z2605 113),Z6468,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z2949,Z6869,(R u1 Z99 1)⟩,⟨(R (R Z749 u16 16) u31 31),Z3880,(R (R Z749 u16 16) u31 31),(R (R Z749 u16 16) u31 31)⟩,⟨(R u95 Z1398 95),(R Z5178 u78 78),(R u95 Z1398 95),(R u95 Z1398 95)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5856,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩⟩,⟨⟨(R u65 Z239 65),Z3317,(R Z7182 u16 16),(R u65 Z239 65)⟩,⟨Z986,(R (R Z4660 u56 56) u120 120),Z986,Z986⟩,⟨(R u95 Z1606 95),Z5335,(R u95 Z1606 95),(R u95 Z1606 95)⟩,⟨(R u45 Z2299 45),Z6124,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨(R Z378 u16 16),Z3500,(R Z7349 u16 16),(R Z378 u16 16)⟩,⟨(R u86 Z1142 86),(R (R Z4864 u56 56) u120 120),(R u86 Z1142 86),(R u86 Z1142 86)⟩,⟨Z1837,Z5550,Z1837,Z1837⟩,⟨(R u49 Z2505 49),Z6322,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z510 u78 78),Z3682,Z7612,(R Z510 u78 78)⟩,⟨Z1276,(R Z5048 u124 124),Z1276,Z1276⟩,⟨Z1986,(R (R Z5713 u56 56) u120 120),Z1986,Z1986⟩,⟨Z2670,Z6576,Z2670,Z2670⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u113 Z2725 113),(R Z6715 u16 16),(R u1 Z11 1)⟩,⟨Z559,Z3739,Z7787,Z559⟩,⟨Z1315,(R Z5087 u78 78),Z1315,Z1315⟩,⟨Z2026,Z5754,Z2026,Z2026⟩⟩,⟨⟨Z159,(R u107 Z3044 107),Z6947,Z159⟩,⟨(R Z826 u78 78),(R Z4111 u124 124),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1474,(R Z5205 u124 124),Z1474,Z1474⟩,⟨(R u43 Z2211 43),Z5976,(R u43 Z2211 43),(R u43 Z2211 43)⟩⟩,⟨⟨Z304,Z3366,Z7239,Z304⟩,⟨(R u92 Z1024 92),(R (R Z4747 u56 56) u120 120),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨(R u64 Z1640 64),Z5374,(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R u109 Z2325 109),Z6184,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z398,Z3559,Z7409,Z398⟩,⟨Z1178,Z4932,Z1178,Z1178⟩,⟨Z1877,(R Z5605 u124 124),Z1877,Z1877⟩,⟨(R u49 Z2526 49),Z6380,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z2804,(R Z6767 u16 16),(R u65 Z31 65)⟩,⟨Z609,Z3794,Z609,Z609⟩,⟨Z1342,(R Z5133 u78 78),Z1342,Z1342⟩,⟨Z2054,(R (R Z5785 u56 56) u120 120),Z2054,Z2054⟩⟩,⟨⟨Z181,(R u109 Z3145 109),(R Z7054 u16 16),Z181⟩,⟨(R Z904 u22 22),(R (R Z4406 u56 56) u120 120),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R u95 Z1507 95),Z5263,(R u95 Z1507 95),(R u95 Z1507 95)⟩,⟨(R u107 Z2234 107),Z6022,(R u107 Z2234 107),(R u107 Z2234 107)⟩⟩,⟨⟨Z331,Z3415,(R Z7302 u16 16),Z331⟩,⟨(R Z1067 u22 22),Z4788,(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z1744,Z5398,Z1744,Z1744⟩,⟨(R u126 (R u109 Z2363 109) 126),(R Z6242 u16 16),(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩⟩,⟨⟨(R u65 Z446 65),Z3598,Z7459,(R u65 Z446 65)⟩,⟨(R u95 Z1194 95),(R Z4999 u124 124),(R u95 Z1194 95),(R u95 Z1194 95)⟩,⟨(R u109 Z1918 109),(R (R Z5649 u56 56) u120 120),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2558 113),Z6430,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z2838 u120 120),Z6820,(R u65 Z64 65)⟩,⟨Z688,Z3847,Z688,Z688⟩,⟨(R (R Z1385 u28 28) u31 31),(R Z5152 u78 78),(R (R Z1385 u28 28) u31 31),(R (R Z1385 u28 28) u31 31)⟩,⟨Z2088,(R Z5829 u124 124),Z2088,Z2088⟩⟩,⟨⟨(R u1 Z206 1),Z3211,Z7138,(R u1 Z206 1)⟩,⟨Z957,(R Z4542 u124 124),Z957,Z957⟩,⟨(R u126 (R u86 Z1554 86) 126),(R (R Z5294 u56 56) u120 120),(R u126 (R u86 Z1554 86) 126),(R u126 (R u86 Z1554 86) 126)⟩,⟨(R u43 Z2250 43),Z6088,(R u43 Z2250 43),(R u43 Z2250 43)⟩⟩,⟨⟨Z354,Z3462,(R Z7325 u16 16),Z354⟩,⟨(R u86 Z1130 86),Z4837,(R u86 Z1130 86),(R u86 Z1130 86)⟩,⟨Z1781,Z5527,Z1781,Z1781⟩,⟨(R Z2485 u128 128),(R Z6281 u16 16),(R Z2485 u128 128),(R Z2485 u128 128)⟩⟩,⟨⟨Z485,Z3644,Z7537,Z485⟩,⟨Z1233,Z5023,Z1233,Z1233⟩,⟨Z1967,(R Z5684 u124 124),Z1967,Z1967⟩,⟨(R u113 Z2616 113),Z6488,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩⟩,⟨⟨⟨Z113,(R Z2968 u62 62),(R Z6885 u16 16),Z113⟩,⟨(R u95 Z758 95),Z3885,(R u95 Z758 95),(R u95 Z758 95)⟩,⟨(R u92 Z1442 92),(R (R (R Z5183 u56 56) u78 78) u120 120),(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨Z2155,(R (R (R Z5863 u56 56) u120 120) u124 124),Z2155,Z2155⟩⟩,⟨⟨Z256,Z3321,(R Z7186 u16 16),Z256⟩,⟨Z992,(R (R Z4694 u56 56) u120 120),Z992,Z992⟩,⟨(R u95 Z1610 95),Z5343,(R u95 Z1610 95),(R u95 Z1610 95)⟩,⟨(R u45 Z2308 45),Z6142,(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨Z382,Z3506,(R Z7365 u16 16),Z382⟩,⟨(R u86 Z1146 86),(R (R Z4872 u56 56) u120 120),(R u86 Z1146 86),(R u86 Z1146 86)⟩,⟨Z1849,(R (R Z5568 u56 56) u120 120),Z1849,Z1849⟩,⟨(R u113 Z2509 113),Z6332,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u43 Z519 43),Z3694,Z7654,(R u43 Z519 43)⟩,⟨Z1281,(R Z5055 u124 124),Z1281,Z1281⟩,⟨Z1990,(R Z5722 u124 124),Z1990,Z1990⟩,⟨(R Z2678 u124 124),Z6584,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z2756 u22 22) u56 56) u62 62),Z6725,(R u65 Z19 65)⟩,⟨(R (R Z588 u16 16) u28 28),Z3759,Z7792,(R (R Z588 u16 16) u28 28)⟩,⟨Z1325,(R Z5107 u78 78),Z1325,Z1325⟩,⟨Z2034,Z5761,Z2034,Z2034⟩⟩,⟨⟨Z164,(R u64 Z3063 64),Z6973,Z164⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4172 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1487 u31 31),Z5242,(R Z1487 u31 31),(R Z1487 u31 31)⟩,⟨(R u43 Z2216 43),Z5986,(R u43 Z2216 43),(R u43 Z2216 43)⟩⟩,⟨⟨Z310,Z3376,Z7260,Z310⟩,⟨(R u92 Z1030 92),(R Z4754 u78 78),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨(R u95 (R u92 Z1656 92) 95),(R (R Z5378 u56 56) u120 120),(R u95 (R u92 Z1656 92) 95),(R u95 (R u92 Z1656 92) 95)⟩,⟨Z2329,Z6198,Z2329,Z2329⟩⟩,⟨⟨Z402,Z3569,Z7428,Z402⟩,⟨(R u95 Z1182 95),Z4941,(R u95 Z1182 95),(R u95 Z1182 95)⟩,⟨Z1882,Z5616,Z1882,Z1882⟩,⟨(R u49 Z2530 49),Z6388,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z2811 u56 56),Z6779,(R u1 Z36 1)⟩,⟨Z618,Z3810,Z618,Z618⟩,⟨(R u92 Z1346 92),(R Z5138 u78 78),(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨Z2062,(R Z5799 u124 124),Z2062,Z2062⟩⟩,⟨⟨Z186,(R u126 Z3191 126),(R Z7059 u16 16),Z186⟩,⟨(R Z908 u22 22),(R (R Z4456 u56 56) u120 120),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1522,Z5269,Z1522,Z1522⟩,⟨(R u107 Z2238 107),(R Z6038 u16 16),(R u107 Z2238 107),(R u107 Z2238 107)⟩⟩,⟨⟨Z336,Z3433,(R Z7307 u16 16),Z336⟩,⟨(R u86 Z1076 86),Z4794,(R u86 Z1076 86),(R u86 Z1076 86)⟩,⟨Z1754,(R (R Z5408 u56 56) u120 120),Z1754,Z1754⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6252 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z460,Z3613,Z7492,Z460⟩,⟨Z1207,Z5005,Z1207,Z1207⟩,⟨(R u109 Z1931 109),Z5658,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u49 Z2578 49),Z6438,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u49 Z2902 49),Z6833,(R u65 Z68 65)⟩,⟨(R Z694 u16 16),Z3859,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u92 Z1389 92),(R (R (R Z5161 u56 56) u78 78) u120 120),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨Z2097,(R (R Z5839 u56 56) u120 120),Z2097,Z2097⟩⟩,⟨⟨(R u65 Z221 65),(R u95 Z3252 95),Z7142,(R u65 Z221 65)⟩,⟨Z962,(R (R Z4573 u56 56) u120 120),Z962,Z962⟩,⟨(R u126 (R u86 Z1563 86) 126),(R (R Z5303 u56 56) u120 120),(R u126 (R u86 Z1563 86) 126),(R u126 (R u86 Z1563 86) 126)⟩,⟨(R u107 Z2270 107),(R Z6106 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨Z360,Z3467,(R Z7334 u16 16),Z360⟩,⟨(R u86 Z1134 86),Z4848,(R u86 Z1134 86),(R u86 Z1134 86)⟩,⟨Z1807,Z5537,Z1807,Z1807⟩,⟨(R u49 Z2492 49),Z6296,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z499,Z3654,Z7559,Z499⟩,⟨Z1244,(R (R Z5032 u56 56) u120 120),Z1244,Z1244⟩,⟨Z1973,(R Z5695 u124 124),Z1973,Z1973⟩,⟨Z2642,Z6510,Z2642,Z2642⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u126 Z2989 126),Z6910,(R u65 Z118 65)⟩,⟨Z808,Z4010,Z808,Z808⟩,⟨(R u92 Z1450 92),(R (R (R Z5189 u56 56) u78 78) u120 120),(R u92 Z1450 92),(R u92 Z1450 92)⟩,⟨Z2177,Z5895,Z2177,Z2177⟩⟩,⟨⟨(R Z270 u22 22),Z3325,Z7193,(R Z270 u22 22)⟩,⟨Z999,(R Z4699 u124 124),Z999,Z999⟩,⟨(R u95 Z1614 95),(R Z5349 u124 124),(R u95 Z1614 95),(R u95 Z1614 95)⟩,⟨(R u45 Z2312 45),Z6150,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z386,Z3522,(R Z7377 u16 16),Z386⟩,⟨Z1151,(R (R Z4894 u56 56) u120 120),Z1151,Z1151⟩,⟨Z1858,Z5576,Z1858,Z1858⟩,⟨(R u113 Z2513 113),Z6340,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u43 Z530 43),Z3712,Z7658,(R u43 Z530 43)⟩,⟨Z1290,(R Z5067 u78 78),Z1290,Z1290⟩,⟨Z1994,(R Z5729 u124 124),Z1994,Z1994⟩,⟨(R u49 Z2682 49),Z6592,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u126 Z2768 126),Z6734,(R u65 Z23 65)⟩,⟨(R u92 Z594 92),Z3763,(R u92 Z594 92),(R u92 Z594 92)⟩,⟨(R Z1329 u28 28),(R (R Z5112 u78 78) u124 124),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨Z2044,(R Z5771 u124 124),Z2044,Z2044⟩⟩,⟨⟨Z172,(R u45 Z3121 45),Z7004,Z172⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4240 u56 56) u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u95 Z1493 95),Z5252,(R u95 Z1493 95),(R u95 Z1493 95)⟩,⟨(R u43 Z2225 43),Z6007,(R u43 Z2225 43),(R u43 Z2225 43)⟩⟩,⟨⟨Z320,Z3388,Z7281,Z320⟩,⟨Z1034,(R (R (R Z4764 u56 56) u78 78) u120 120),Z1034,Z1034⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5383,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u45 Z2334 45),Z6220,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z406,Z3575,Z7438,Z406⟩,⟨Z1186,Z4980,Z1186,Z1186⟩,⟨Z1886,(R (R Z5628 u56 56) u120 120),Z1886,Z1886⟩,⟨(R u113 Z2550 113),Z6402,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z2830,Z6787,(R u1 Z40 1)⟩,⟨(R u45 Z628 45),Z3817,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1351,(R Z5143 u78 78),Z1351,Z1351⟩,⟨(R Z2075 u56 56),(R (R (R Z5811 u56 56) u120 120) u124 124),(R Z2075 u56 56),(R Z2075 u56 56)⟩⟩,⟨⟨Z190,(R u126 Z3203 126),(R Z7065 u16 16),Z190⟩,⟨(R u86 Z926 86),(R (R Z4499 u56 56) u120 120),(R u86 Z926 86),(R u86 Z926 86)⟩,⟨(R (R Z1541 u22 22) u62 62),(R (R Z5273 u56 56) u120 120),(R (R Z1541 u22 22) u62 62),(R (R Z1541 u22 22) u62 62)⟩,⟨Z2242,Z6050,Z2242,Z2242⟩⟩,⟨⟨Z346,Z3439,(R Z7313 u16 16),Z346⟩,⟨(R u86 Z1122 86),Z4813,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z1769,(R (R Z5414 u56 56) u120 120),Z1769,Z1769⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6268 u16 16),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z472,Z3618,Z7507,Z472⟩,⟨(R (R Z1223 u22 22) u56 56),(R Z5009 u124 124),(R (R Z1223 u22 22) u56 56),(R (R Z1223 u22 22) u56 56)⟩,⟨Z1955,Z5663,Z1955,Z1955⟩,⟨(R u49 Z2591 49),Z6452,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩⟩,⟨⟨⟨Z87,(R u113 Z2934 113),Z6852,Z87⟩,⟨Z724,Z3864,Z724,Z724⟩,⟨(R u95 (R u92 Z1393 92) 95),(R (R (R Z5168 u56 56) u78 78) u120 120),(R u95 (R u92 Z1393 92) 95),(R u95 (R u92 Z1393 92) 95)⟩,⟨(R Z2101 u120 120),(R (R (R Z5847 u56 56) u120 120) u124 124),(R Z2101 u120 120),(R Z2101 u120 120)⟩⟩,⟨⟨(R u65 Z231 65),(R u64 Z3271 64),(R Z7176 u16 16),(R u65 Z231 65)⟩,⟨Z981,(R (R Z4606 u56 56) u120 120),Z981,Z981⟩,⟨(R u95 Z1602 95),(R Z5311 u124 124),(R u95 Z1602 95),(R u95 Z1602 95)⟩,⟨(R u107 Z2277 107),Z6114,(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨Z369,Z3493,(R Z7340 u16 16),Z369⟩,⟨(R u86 Z1138 86),(R Z4856 u124 124),(R u86 Z1138 86),(R u86 Z1138 86)⟩,⟨(R u107 Z1827 107),Z5544,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2497 49),Z6306,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R Z506 u78 78),Z3674,Z7600,(R Z506 u78 78)⟩,⟨Z1258,(R (R Z5043 u56 56) u120 120),Z1258,Z1258⟩,⟨Z1981,(R (R (R Z5702 u56 56) u120 120) u124 124),Z1981,Z1981⟩,⟨Z2652,Z6524,Z2652,Z2652⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z2999,(R Z6920 u16 16),(R u65 Z128 65)⟩,⟨Z812,(R (R Z4036 u56 56) u120 120),Z812,Z812⟩,⟨(R u92 Z1460 92),Z5196,(R u92 Z1460 92),(R u92 Z1460 92)⟩,⟨Z2197,Z5960,Z2197,Z2197⟩⟩,⟨⟨Z277,Z3339,Z7200,Z277⟩,⟨Z1008,(R (R (R Z4711 u56 56) u120 120) u124 124),Z1008,Z1008⟩,⟨(R u95 Z1618 95),Z5362,(R u95 Z1618 95),(R u95 Z1618 95)⟩,⟨(R u109 Z2316 109),Z6158,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z390,Z3546,(R Z7381 u16 16),Z390⟩,⟨Z1158,(R Z4911 u78 78),Z1158,Z1158⟩,⟨Z1864,(R (R Z5583 u56 56) u120 120),Z1864,Z1864⟩,⟨(R u113 Z2517 113),Z6352,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u107 Z545 107),Z3718,Z7776,(R u107 Z545 107)⟩,⟨Z1302,(R Z5072 u78 78),Z1302,Z1302⟩,⟨Z2006,(R (R Z5739 u56 56) u120 120),Z2006,Z2006⟩,⟨(R u49 Z2700 49),Z6648,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u113 Z2718 113),Z6684,(R u1 Z7 1)⟩,⟨(R u107 Z556 107),Z3735,Z7783,(R u107 Z556 107)⟩,⟨Z1312,(R Z5083 u78 78),Z1312,Z1312⟩,⟨Z2021,(R (R (R Z5747 u56 56) u120 120) u124 124),Z2021,Z2021⟩⟩,⟨⟨Z148,(R u107 Z3037 107),(R Z6930 u16 16),Z148⟩,⟨Z823,(R (R Z4106 u56 56) u120 120),Z823,Z823⟩,⟨(R (R u92 Z1465 92) u124 124),Z5201,(R (R u92 Z1465 92) u124 124),(R (R u92 Z1465 92) u124 124)⟩,⟨Z2204,Z5970,Z2204,Z2204⟩⟩,⟨⟨(R Z295 u78 78),Z3355,Z7229,(R Z295 u78 78)⟩,⟨Z1021,(R (R Z4720 u56 56) u120 120),Z1021,Z1021⟩,⟨(R u95 Z1623 95),(R (R Z5369 u56 56) u120 120),(R u95 Z1623 95),(R u95 Z1623 95)⟩,⟨(R u109 Z2322 109),Z6174,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z395,Z3553,Z7402,Z395⟩,⟨Z1175,Z4926,Z1175,Z1175⟩,⟨Z1873,Z5600,Z1873,Z1873⟩,⟨(R u49 Z2523 49),Z6374,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u126 (R u86 Z2780 86) 126),Z6755,(R u65 Z28 65)⟩,⟨(R u92 Z605 92),Z3773,(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R u92 Z1336 92),(R Z5126 u78 78),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨Z2050,(R (R Z5779 u56 56) u120 120),Z2050,Z2050⟩⟩,⟨⟨Z177,(R u126 (R u109 Z3139 109) 126),(R Z7037 u16 16),Z177⟩,⟨Z897,(R (R Z4298 u56 56) u120 120),Z897,Z897⟩,⟨Z1499,Z5258,Z1499,Z1499⟩,⟨(R u107 Z2230 107),Z6016,(R u107 Z2230 107),(R u107 Z2230 107)⟩⟩,⟨⟨Z328,Z3399,(R Z7298 u16 16),Z328⟩,⟨(R Z1063 u22 22),(R (R Z4780 u56 56) u120 120),(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨Z1731,(R (R Z5393 u56 56) u120 120),Z1731,Z1731⟩,⟨(R u126 (R u109 Z2358 109) 126),(R Z6238 u16 16),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨(R u65 Z437 65),Z3593,Z7456,(R u65 Z437 65)⟩,⟨(R u95 Z1191 95),Z4991,(R u95 Z1191 95),(R u95 Z1191 95)⟩,⟨(R u45 Z1892 45),(R Z5644 u124 124),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2555 113),Z6424,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z2835 u120 120),Z6801,(R u1 Z45 1)⟩,⟨(R u109 Z663 109),Z3830,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R (R Z1382 u28 28) u31 31),(R Z5149 u78 78),(R (R Z1382 u28 28) u31 31),(R (R Z1382 u28 28) u31 31)⟩,⟨Z2082,(R (R Z5824 u56 56) u120 120),Z2082,Z2082⟩⟩,⟨⟨(R u1 Z195 1),(R (R u126 Z3208 126) u128 128),Z7092,(R u1 Z195 1)⟩,⟨Z941,(R (R Z4537 u56 56) u120 120),Z941,Z941⟩,⟨(R u126 Z1549 126),Z5287,(R u126 Z1549 126),(R u126 Z1549 126)⟩,⟨(R u43 Z2247 43),Z6068,(R u43 Z2247 43),(R u43 Z2247 43)⟩⟩,⟨⟨Z351,Z3456,(R Z7318 u16 16),Z351⟩,⟨(R u86 Z1127 86),Z4827,(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z1778,(R (R Z5517 u56 56) u120 120),Z1778,Z1778⟩,⟨(R Z2482 u128 128),(R Z6276 u16 16),(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨Z480,Z3637,Z7534,Z480⟩,⟨(R u86 Z1228 86),Z5016,(R u86 Z1228 86),(R u86 Z1228 86)⟩,⟨Z1964,(R Z5677 u124 124),Z1964,Z1964⟩,⟨(R u113 Z2612 113),Z6476,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z2956,Z6870,(R u1 Z100 1)⟩,⟨Z752,Z3881,Z752,Z752⟩,⟨(R u95 Z1403 95),(R (R (R Z5179 u56 56) u78 78) u120 120),(R u95 Z1403 95),(R u95 Z1403 95)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R (R Z5857 u56 56) u120 120) u124 124),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩⟩,⟨⟨Z244,Z3318,(R Z7183 u16 16),Z244⟩,⟨Z988,Z4676,Z988,Z988⟩,⟨(R u95 Z1607 95),(R (R Z5336 u56 56) u120 120),(R u95 Z1607 95),(R u95 Z1607 95)⟩,⟨(R u45 Z2300 45),Z6126,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨(R Z379 u16 16),Z3501,(R Z7351 u16 16),(R Z379 u16 16)⟩,⟨(R u86 Z1143 86),(R Z4865 u124 124),(R u86 Z1143 86),(R u86 Z1143 86)⟩,⟨Z1840,(R (R Z5555 u56 56) u120 120),Z1840,Z1840⟩,⟨(R u113 Z2506 113),Z6326,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z511 u78 78),Z3683,Z7634,(R Z511 u78 78)⟩,⟨Z1278,Z5050,Z1278,Z1278⟩,⟨Z1987,(R Z5714 u124 124),Z1987,Z1987⟩,⟨(R (R Z2675 u120 120) u124 124),Z6578,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u113 Z2726 113),Z6717,(R u1 Z12 1)⟩,⟨Z565,Z3741,Z7788,Z565⟩,⟨Z1316,(R Z5102 u78 78),Z1316,Z1316⟩,⟨Z2028,Z5756,Z2028,Z2028⟩⟩,⟨⟨Z160,(R u107 Z3045 107),Z6950,Z160⟩,⟨(R Z827 u78 78),(R Z4150 u78 78),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1475,Z5225,Z1475,Z1475⟩,⟨(R u43 Z2212 43),Z5978,(R u43 Z2212 43),(R u43 Z2212 43)⟩⟩,⟨⟨Z306,Z3372,Z7242,Z306⟩,⟨Z1025,(R Z4748 u124 124),Z1025,Z1025⟩,⟨(R (R (R Z1646 u16 16) u28 28) u31 31),Z5375,(R (R (R Z1646 u16 16) u28 28) u31 31),(R (R (R Z1646 u16 16) u28 28) u31 31)⟩,⟨(R u109 Z2326 109),Z6188,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z399,Z3560,Z7414,Z399⟩,⟨(R u95 Z1179 95),(R (R Z4933 u56 56) u120 120),(R u95 Z1179 95),(R u95 Z1179 95)⟩,⟨Z1879,Z5608,Z1879,Z1879⟩,⟨(R u49 Z2527 49),Z6382,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z2807,(R Z6770 u16 16),(R u65 Z32 65)⟩,⟨(R u92 Z610 92),Z3795,(R u92 Z610 92),(R u92 Z610 92)⟩,⟨Z1343,(R (R (R Z5134 u56 56) u78 78) u120 120),Z1343,Z1343⟩,⟨Z2056,(R (R Z5792 u56 56) u120 120),Z2056,Z2056⟩⟩,⟨⟨Z183,(R u109 Z3147 109),(R Z7055 u16 16),Z183⟩,⟨(R Z905 u22 22),(R (R Z4408 u56 56) u120 120),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1517,(R (R Z5264 u56 56) u120 120),Z1517,Z1517⟩,⟨(R u107 Z2235 107),Z6024,(R u107 Z2235 107),(R u107 Z2235 107)⟩⟩,⟨⟨Z332,Z3417,(R Z7303 u16 16),Z332⟩,⟨(R u86 Z1070 86),Z4790,(R u86 Z1070 86),(R u86 Z1070 86)⟩,⟨Z1746,(R (R Z5399 u56 56) u120 120),Z1746,Z1746⟩,⟨Z2382,(R Z6244 u16 16),Z2382,Z2382⟩⟩,⟨⟨(R u65 Z449 65),Z3601,Z7474,(R u65 Z449 65)⟩,⟨Z1197,Z5001,Z1197,Z1197⟩,⟨(R u109 Z1924 109),(R Z5651 u124 124),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2575,Z6432,Z2575,Z2575⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z2839,Z6823,(R u65 Z65 65)⟩,⟨Z689,Z3848,Z689,Z689⟩,⟨(R Z1386 u31 31),(R (R (R Z5153 u56 56) u78 78) u120 120),(R Z1386 u31 31),(R Z1386 u31 31)⟩,⟨Z2090,(R (R (R Z5832 u56 56) u120 120) u124 124),Z2090,Z2090⟩⟩,⟨⟨(R u1 Z211 1),(R u64 Z3213 64),Z7139,(R u1 Z211 1)⟩,⟨Z958,Z4552,Z958,Z958⟩,⟨(R u86 Z1556 86),Z5298,(R u86 Z1556 86),(R u86 Z1556 86)⟩,⟨(R u43 Z2251 43),Z6092,(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩,⟨⟨Z356,Z3463,(R Z7329 u16 16),Z356⟩,⟨(R u86 Z1131 86),Z4839,(R u86 Z1131 86),(R u86 Z1131 86)⟩,⟨Z1782,(R (R Z5528 u56 56) u120 120),Z1782,Z1782⟩,⟨(R Z2486 u128 128),(R Z6282 u16 16),(R Z2486 u128 128),(R Z2486 u128 128)⟩⟩,⟨⟨Z488,Z3649,Z7549,Z488⟩,⟨(R u86 Z1238 86),(R (R Z5025 u56 56) u120 120),(R u86 Z1238 86),(R u86 Z1238 86)⟩,⟨Z1969,(R (R Z5689 u56 56) u120 120),Z1969,Z1969⟩,⟨(R u113 Z2617 113),Z6498,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z2971 u62 62),Z6892,(R u65 Z115 65)⟩,⟨(R u95 Z764 95),Z3886,(R u95 Z764 95),(R u95 Z764 95)⟩,⟨(R u92 Z1444 92),(R (R Z5184 u78 78) u124 124),(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨Z2174,(R (R Z5865 u56 56) u120 120),Z2174,Z2174⟩⟩,⟨⟨Z258,Z3322,Z7188,Z258⟩,⟨Z993,(R (R Z4695 u56 56) u120 120),Z993,Z993⟩,⟨(R u95 Z1611 95),Z5346,(R u95 Z1611 95),(R u95 Z1611 95)⟩,⟨(R u45 Z2309 45),Z6144,(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z383,Z3517,(R Z7366 u16 16),Z383⟩,⟨(R u86 Z1147 86),(R (R Z4879 u56 56) u120 120),(R u86 Z1147 86),(R u86 Z1147 86)⟩,⟨Z1850,Z5572,Z1850,Z1850⟩,⟨(R u113 Z2510 113),Z6334,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u43 Z521 43),Z3707,Z7655,(R u43 Z521 43)⟩,⟨Z1284,(R Z5057 u78 78),Z1284,Z1284⟩,⟨Z1991,Z5724,Z1991,Z1991⟩,⟨(R (R Z2679 u120 120) u124 124),Z6586,(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z2757 u22 22) u56 56),Z6726,(R u65 Z20 65)⟩,⟨(R Z589 u28 28),Z3760,(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1326,(R Z5109 u78 78),Z1326,Z1326⟩,⟨Z2038,(R (R Z5764 u56 56) u120 120),Z2038,Z2038⟩⟩,⟨⟨Z165,(R Z3076 u28 28),Z6977,Z165⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4174 u56 56) u78 78) u120 120),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1488 u31 31),(R (R Z5243 u56 56) u120 120),(R Z1488 u31 31),(R Z1488 u31 31)⟩,⟨(R u43 Z2222 43),Z5994,(R u43 Z2222 43),(R u43 Z2222 43)⟩⟩,⟨⟨Z314,Z3378,Z7263,Z314⟩,⟨Z1031,(R Z4757 u78 78),Z1031,Z1031⟩,⟨(R u95 (R u92 Z1657 92) 95),(R Z5379 u124 124),(R u95 (R u92 Z1657 92) 95),(R u95 (R u92 Z1657 92) 95)⟩,⟨(R u45 Z2330 45),Z6208,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z403,Z3570,Z7429,Z403⟩,⟨(R u95 Z1183 95),Z4947,(R u95 Z1183 95),(R u95 Z1183 95)⟩,⟨Z1883,(R (R Z5621 u56 56) u120 120),Z1883,Z1883⟩,⟨(R u49 Z2531 49),Z6390,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z2827,Z6780,(R u1 Z37 1)⟩,⟨(R u45 Z622 45),Z3811,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u92 Z1347 92),(R Z5139 u78 78),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨Z2064,(R (R Z5803 u56 56) u120 120),Z2064,Z2064⟩⟩,⟨⟨Z187,(R u126 Z3193 126),(R Z7061 u16 16),Z187⟩,⟨(R u86 Z920 86),Z4496,(R u86 Z920 86),(R u86 Z920 86)⟩,⟨Z1525,Z5270,Z1525,Z1525⟩,⟨(R u107 Z2239 107),(R Z6040 u16 16),(R u107 Z2239 107),(R u107 Z2239 107)⟩⟩,⟨⟨Z340,Z3434,(R Z7308 u16 16),Z340⟩,⟨(R u86 Z1077 86),(R (R Z4795 u56 56) u120 120),(R u86 Z1077 86),(R u86 Z1077 86)⟩,⟨Z1755,(R Z5409 u124 124),Z1755,Z1755⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6258 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z465,Z3614,Z7496,Z465⟩,⟨Z1209,Z5006,Z1209,Z1209⟩,⟨Z1939,(R (R Z5659 u56 56) u120 120),Z1939,Z1939⟩,⟨(R u49 Z2579 49),Z6440,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u113 Z2921 113),Z6849,(R u65 Z69 65)⟩,⟨(R Z695 u16 16),Z3860,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u92 Z1390 92),(R (R Z5162 u78 78) u124 124),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R Z2098 u120 120),(R Z5840 u124 124),(R Z2098 u120 120),(R Z2098 u120 120)⟩⟩,⟨⟨(R u65 Z225 65),(R u95 Z3255 95),(R Z7173 u16 16),(R u65 Z225 65)⟩,⟨Z968,(R (R Z4574 u56 56) u120 120),Z968,Z968⟩,⟨(R u95 Z1599 95),(R Z5304 u124 124),(R u95 Z1599 95),(R u95 Z1599 95)⟩,⟨(R u107 Z2272 107),(R Z6108 u16 16),(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨Z363,Z3488,(R Z7336 u16 16),Z363⟩,⟨(R u86 Z1135 86),Z4849,(R u86 Z1135 86),(R u86 Z1135 86)⟩,⟨(R u107 Z1815 107),(R (R Z5538 u56 56) u120 120),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2493 49),Z6298,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z500,Z3656,Z7569,Z500⟩,⟨(R Z1252 u120 120),(R Z5033 u124 124),(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨Z1975,(R (R Z5698 u56 56) u120 120),Z1975,Z1975⟩,⟨Z2648,Z6514,Z2648,Z2648⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u126 Z2990 126),Z6911,(R u65 Z125 65)⟩,⟨Z809,(R (R Z4033 u56 56) u120 120),Z809,Z809⟩,⟨(R u92 Z1451 92),(R (R Z5191 u78 78) u124 124),(R u92 Z1451 92),(R u92 Z1451 92)⟩,⟨Z2178,Z5903,Z2178,Z2178⟩⟩,⟨⟨(R Z272 u22 22),Z3326,Z7195,(R Z272 u22 22)⟩,⟨Z1001,Z4708,Z1001,Z1001⟩,⟨(R u95 Z1615 95),Z5352,(R u95 Z1615 95),(R u95 Z1615 95)⟩,⟨(R u109 Z2313 109),Z6152,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z387,Z3524,(R Z7378 u16 16),Z387⟩,⟨Z1152,(R (R (R Z4898 u56 56) u120 120) u124 124),Z1152,Z1152⟩,⟨Z1859,(R (R Z5577 u56 56) u120 120),Z1859,Z1859⟩,⟨(R u113 Z2514 113),Z6342,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u43 Z531 43),Z3713,Z7673,(R u43 Z531 43)⟩,⟨Z1293,(R Z5068 u78 78),Z1293,Z1293⟩,⟨Z1995,(R (R Z5734 u56 56) u120 120),Z1995,Z1995⟩,⟨(R u49 Z2688 49),Z6594,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u126 (R u86 Z2769 86) 126),Z6739,(R u65 Z24 65)⟩,⟨(R u92 Z597 92),Z3764,(R u92 Z597 92),(R u92 Z597 92)⟩,⟨(R Z1330 u28 28),(R Z5114 u78 78),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2046,Z5773,Z2046,Z2046⟩⟩,⟨⟨Z173,(R u45 Z3124 45),Z7005,Z173⟩,⟨(R u113 (R u65 Z872 65) 113),Z4258,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u95 Z1494 95),Z5253,(R u95 Z1494 95),(R u95 Z1494 95)⟩,⟨(R u107 Z2226 107),Z6008,(R u107 Z2226 107),(R u107 Z2226 107)⟩⟩,⟨⟨Z321,Z3392,Z7284,Z321⟩,⟨(R u92 Z1035 92),(R (R Z4765 u78 78) u124 124),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5385,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u45 Z2336 45),Z6222,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u1 Z408 1),Z3578,Z7439,(R u1 Z408 1)⟩,⟨Z1187,Z4981,Z1187,Z1187⟩,⟨Z1887,(R (R Z5634 u56 56) u120 120),Z1887,Z1887⟩,⟨(R u113 Z2551 113),Z6404,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z2831,Z6788,(R u1 Z41 1)⟩,⟨(R u45 Z634 45),Z3818,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1353,(R (R (R Z5144 u56 56) u78 78) u120 120),Z1353,Z1353⟩,⟨Z2076,(R (R Z5813 u56 56) u120 120),Z2076,Z2076⟩⟩,⟨⟨Z191,(R u126 Z3204 126),(R Z7066 u16 16),Z191⟩,⟨(R u86 Z927 86),(R (R Z4500 u56 56) u120 120),(R u86 Z927 86),(R u86 Z927 86)⟩,⟨(R (R Z1543 u22 22) u62 62),(R Z5274 u124 124),(R (R Z1543 u22 22) u62 62),(R (R Z1543 u22 22) u62 62)⟩,⟨(R u43 Z2243 43),Z6052,(R u43 Z2243 43),(R u43 Z2243 43)⟩⟩,⟨⟨Z347,Z3451,(R Z7314 u16 16),Z347⟩,⟨(R u86 Z1123 86),Z4815,(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨Z1771,(R Z5416 u124 124),Z1771,Z1771⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6270 u16 16),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z475,Z3619,Z7513,Z475⟩,⟨(R (R Z1224 u22 22) u56 56),Z5011,(R (R Z1224 u22 22) u56 56),(R (R Z1224 u22 22) u56 56)⟩,⟨Z1956,Z5667,Z1956,Z1956⟩,⟨(R u113 Z2602 113),Z6458,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩⟩,⟨⟨⟨Z88,(R u113 Z2937 113),Z6853,Z88⟩,⟨(R Z746 u16 16),Z3866,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u92 Z1394 92),(R (R Z5169 u78 78) u124 124),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨Z2102,(R (R Z5849 u56 56) u120 120),Z2102,Z2102⟩⟩,⟨⟨(R u65 Z232 65),(R u64 Z3274 64),(R Z7177 u16 16),(R u65 Z232 65)⟩,⟨Z983,(R (R Z4608 u56 56) u120 120),Z983,Z983⟩,⟨(R u95 Z1603 95),Z5327,(R u95 Z1603 95),(R u95 Z1603 95)⟩,⟨(R Z2294 u124 124),Z6116,(R Z2294 u124 124),(R Z2294 u124 124)⟩⟩,⟨⟨Z372,Z3495,(R Z7341 u16 16),Z372⟩,⟨(R u86 Z1139 86),Z4860,(R u86 Z1139 86),(R u86 Z1139 86)⟩,⟨(R u107 Z1828 107),Z5546,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2499 49),Z6308,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R Z507 u78 78),Z3675,Z7601,(R Z507 u78 78)⟩,⟨Z1260,(R Z5044 u124 124),Z1260,Z1260⟩,⟨Z1982,(R (R Z5704 u56 56) u120 120),Z1982,Z1982⟩,⟨(R Z2653 u56 56),Z6526,(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u43 Z3005 43),(R Z6921 u16 16),(R u65 Z130 65)⟩,⟨Z813,Z4058,Z813,Z813⟩,⟨(R (R u92 Z1461 92) u124 124),Z5197,(R (R u92 Z1461 92) u124 124),(R (R u92 Z1461 92) u124 124)⟩,⟨Z2199,Z5962,Z2199,Z2199⟩⟩,⟨⟨(R u86 Z283 86),Z3345,Z7206,(R u86 Z283 86)⟩,⟨Z1016,(R (R (R Z4712 u56 56) u120 120) u124 124),Z1016,Z1016⟩,⟨(R u95 Z1619 95),Z5365,(R u95 Z1619 95),(R u95 Z1619 95)⟩,⟨(R u109 Z2317 109),Z6160,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z391,Z3547,(R Z7383 u16 16),Z391⟩,⟨Z1160,(R Z4916 u78 78),Z1160,Z1160⟩,⟨Z1866,(R Z5585 u124 124),Z1866,Z1866⟩,⟨(R u113 Z2518 113),Z6356,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u107 Z547 107),Z3719,Z7777,(R u107 Z547 107)⟩,⟨Z1304,(R Z5074 u78 78),Z1304,Z1304⟩,⟨Z2012,(R Z5740 u124 124),Z2012,Z2012⟩,⟨(R u113 Z2708 113),Z6664,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43133 ok43133)

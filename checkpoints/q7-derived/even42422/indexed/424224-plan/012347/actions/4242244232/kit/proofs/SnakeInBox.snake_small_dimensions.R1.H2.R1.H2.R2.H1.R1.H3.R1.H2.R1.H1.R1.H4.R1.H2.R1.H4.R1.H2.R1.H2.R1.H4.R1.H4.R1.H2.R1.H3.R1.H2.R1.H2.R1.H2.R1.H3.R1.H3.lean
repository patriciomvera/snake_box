import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 511)) ||| mkLits n (v >>> 9)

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
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  stepTok depth mask st (w >>> 14)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 16383)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 14) &&& 16383)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 14) >>> 14) &&& 16383)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 14) >>> 14) >>> 14)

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
    let mask : Nat := 72057594037927935
    .w4 (x &&& mask) ((x >>> 56) &&& mask)
      ((x >>> 112) &&& mask) (x >>> 168)
  | d + 1, x =>
    let n := 224 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s31579 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 199973) (lf 11288800413708) (lf 3589)) (node (lf 30781297317) (lf 10464719286288) (lf 30781297317) (lf 30781297317)) (node (lf 10890807817) (lf 13768878748700) (lf 10890807817) (lf 10890807817)) (node (lf 124651) (lf 8949636525487156) (lf 124651) (lf 124651))) (node (node (lf 4758337232222555140) (lf 217431) (lf 11289874155540) (lf 4758337232222555140)) (node (lf 6051088909) (lf 8456638163871760) (lf 6051088909) (lf 6051088909)) (node (lf 14919441935) (lf 7893690085304350) (lf 14919441935) (lf 14919441935)) (node (lf 62248619) (lf 8953348182564922) (lf 62248619) (lf 62248619))) (node (node (lf 27824824975) (lf 26212317208) (lf 11429460593700) (lf 27824824975)) (node (lf 6556824359486610) (lf 7470652178059288) (lf 6556824359486610) (lf 6556824359486610)) (node (lf 43603) (lf 12392085874728) (lf 43603) (lf 43603)) (node (lf 29678185) (lf 28356665356) (lf 29678185) (lf 29678185))) (node (node (lf 8139287) (lf 26219704372) (lf 16248963387440) (lf 8139287)) (node (lf 16021045) (lf 11978407427100) (lf 16021045) (lf 16021045)) (node (lf 63069) (lf 7895478670761004) (lf 63069) (lf 63069)) (node (lf 63037) (lf 16798749354088) (lf 63037) (lf 63037)))) (node (node (node (lf 99979) (lf 198961) (lf 14312462645260) (lf 99979)) (node (lf 8104935923207842) (lf 5921851526102032) (lf 8104935923207842) (lf 8104935923207842)) (node (lf 31329718921) (lf 14595931543580) (lf 31329718921) (lf 31329718921)) (node (lf 64344805) (lf 8458842018981940) (lf 64344805) (lf 64344805))) (node (node (lf 71179) (lf 199017) (lf 8599300335509524) (lf 71179)) (node (lf 23264578189) (lf 13763254194192) (lf 23264578189) (lf 23264578189)) (node (lf 8389164117101710) (lf 8949633572697118) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 31871310509) (lf 17481623728200) (lf 31871310509) (lf 31871310509))) (node (node (lf 10876100105) (lf 27431573532) (lf 12254094320676) (lf 10876100105)) (node (lf 10844766129644564) (lf 11977621527576) (lf 10844766129644564) (lf 10844766129644564)) (node (lf 8600134121530516) (lf 12804402738216) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 32408983760) (lf 48700) (lf 32408983760) (lf 32408983760))) (node (node (lf 19253271211016) (lf 26221277242) (lf 16383181627452) (lf 19253271211016)) (node (lf 89759) (lf 12804386476060) (lf 89759) (lf 89759)) (node (lf 128723) (lf 7260373530470446) (lf 128723) (lf 128723)) (node (lf 65121) (lf 35682312) (lf 65121) (lf 65121)))) (node (node (node (lf 43324037) (lf 220475) (lf 31175790606) (lf 43324037)) (node (lf 44388005) (lf 6555857423192080) (lf 44388005) (lf 44388005)) (node (lf 105037) (lf 17484844941340) (lf 105037) (lf 105037)) (node (lf 61198023) (lf 14043232376886) (lf 61198023) (lf 61198023))) (node (node (lf 6047408653) (lf 213369) (lf 44589098) (lf 6047408653)) (node (lf 6319525391) (lf 8953342545420304) (lf 6319525391) (lf 6319525391)) (node (lf 13040392721) (lf 8952244912832542) (lf 13040392721) (lf 13040392721)) (node (lf 6597710796861000782) (lf 16520354783310) (lf 6597710796861000782) (lf 6597710796861000782))) (node (node (lf 27955371148) (lf 15415081746462) (lf 7330603762476070) (lf 27955371148)) (node (lf 93875) (lf 8456776676568088) (lf 93875) (lf 93875)) (node (lf 111303) (lf 8951421621282856) (lf 111303) (lf 111303)) (node (lf 32943483573) (lf 15347303863334) (lf 32943483573) (lf 32943483573))) (node (node (lf 49100435) (lf 15420862808142) (lf 49100435) (lf 49100435)) (node (lf 100933) (lf 16515789248540) (lf 100933) (lf 100933)) (node (lf 59095757) (lf 12805208044590) (lf 59095757) (lf 59095757)) (node (lf 198921) (lf 11700580406280) (lf 198921) (lf 198921)))) (node (node (node (lf 52236935) (lf 216397) (lf 16236883769358) (lf 52236935)) (node (lf 23533541003) (lf 6556269740055568) (lf 23533541003) (lf 23533541003)) (node (lf 31864494789) (lf 6133921711937566) (lf 31864494789) (lf 31864494789)) (node (lf 32407670441) (lf 8458018190561338) (lf 32407670441) (lf 32407670441))) (node (node (lf 14041895736452) (lf 217471) (lf 60870716) (lf 14041895736452)) (node (lf 6589012497) (lf 6555171302161432) (lf 6589012497) (lf 6589012497)) (node (lf 30253882057) (lf 6556272961281064) (lf 30253882057) (lf 30253882057)) (node (lf 34288279215) (lf 35700232) (lf 34288279215) (lf 34288279215))) (node (node (lf 11416121877) (lf 14594747181102) (lf 14316489177130) (lf 11416121877)) (node (lf 95803) (lf 14039205845016) (lf 95803) (lf 95803)) (node (lf 31765077) (lf 7190004517333036) (lf 31765077) (lf 31765077)) (node (lf 17487962426550) (lf 29977245746) (lf 17487962426550) (lf 17487962426550))) (node (node (lf 41758351) (lf 17484854656096) (lf 41758351) (lf 41758351)) (node (lf 8036632797480068) (lf 14042952394780) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 30257297624) (lf 8459665847402542) (lf 30257297624) (lf 30257297624)) (node (lf 217369) (lf 10189285632012) (lf 217369) (lf 217369))))) (node (node (node (node (lf 4650039322884967428) (lf 208165) (lf 11426239368204) (lf 4650039322884967428)) (node (lf 6345029317903492) (lf 11976528377872) (lf 6345029317903492) (lf 6345029317903492)) (node (lf 5911824443228325896) (lf 15418152481820) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 124579) (lf 13768086032436) (lf 124579) (lf 124579))) (node (node (lf 20573393541) (lf 212315) (lf 11702191019028) (lf 20573393541)) (node (lf 14641550861) (lf 7471613176998928) (lf 14641550861) (lf 14641550861)) (node (lf 6020685853485730830) (lf 6556821374921758) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 65918635) (lf 8458294947518536) (lf 65918635) (lf 65918635))) (node (node (lf 27829018247) (lf 14182424550424) (lf 11704335356964) (lf 27829018247)) (node (lf 8527424342803602) (lf 8948395816800280) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 124627) (lf 7190141419416616) (lf 124627) (lf 124627)) (node (lf 29678129) (lf 19080706062) (lf 29678129) (lf 29678129))) (node (node (lf 41759383) (lf 15419383005238) (lf 16241715607602) (lf 41759383)) (node (lf 8201198109) (lf 13765120637980) (lf 8201198109) (lf 8201198109)) (node (lf 63051) (lf 14591646017580) (lf 63051) (lf 63051)) (node (lf 55869) (lf 7327988395808776) (lf 55869) (lf 55869)))) (node (node (node (lf 68101) (lf 207155) (lf 16786373244940) (lf 68101)) (node (lf 86569) (lf 6555170228419600) (lf 86569) (lf 86569)) (node (lf 8177644761352328) (lf 17482160576540) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 62245573) (lf 15417353486388) (lf 62245573) (lf 62245573))) (node (node (lf 4794436536768141323) (lf 209257) (lf 23933772836) (lf 4794436536768141323)) (node (lf 23264315532) (lf 8458287431325712) (lf 23264315532) (lf 23264315532)) (node (lf 15187877453) (lf 8950595645378590) (lf 15187877453) (lf 15187877453)) (node (lf 16524545476812) (lf 8951426453121100) (lf 16524545476812) (lf 16524545476812))) (node (node (lf 10884489741) (lf 30107549724) (lf 15964957603876) (lf 10884489741)) (node (lf 64318131) (lf 7049264343574552) (lf 64318131) (lf 64318131)) (node (lf 48729) (lf 13766475419688) (lf 48729) (lf 48729)) (node (lf 64875251) (lf 54568528) (lf 64875251) (lf 64875251))) (node (node (lf 40185481) (lf 14595423774792) (lf 16798721298492) (lf 40185481)) (node (lf 49114783) (lf 15415736553500) (lf 49114783) (lf 49114783)) (node (lf 113245) (lf 12392891181102) (lf 113245) (lf 113245)) (node (lf 62065) (lf 31711090696) (lf 62065) (lf 62065)))) (node (node (node (lf 51714693) (lf 200005) (lf 11289065703438) (lf 51714693)) (node (lf 61166247) (lf 11564230922256) (lf 61166247) (lf 61166247)) (node (lf 10891856397) (lf 6063278089326622) (lf 10891856397) (lf 10891856397)) (node (lf 64868007) (lf 14180671331382) (lf 64868007) (lf 64868007))) (node (node (lf 4830534739116168196) (lf 219513) (lf 31988440106) (lf 4830534739116168196)) (node (lf 45962919) (lf 12389920552984) (lf 45962919) (lf 45962919)) (node (lf 15187874321) (lf 6345029288220712) (lf 15187874321) (lf 15187874321)) (node (lf 32409245391) (lf 15421648453716) (lf 32409245391) (lf 32409245391))) (node (node (lf 13380115) (lf 26213937182) (lf 16240104994854) (lf 13380115)) (node (lf 64843431) (lf 7190414149841944) (lf 64843431) (lf 64843431)) (node (lf 126675) (lf 16515254509608) (lf 126675) (lf 126675)) (node (lf 16868812368052) (lf 29974100006) (lf 16868812368052) (lf 16868812368052))) (node (node (lf 9996488740972556) (lf 17482447125582) (lf 9996488740972556) (lf 9996488740972556)) (node (lf 5840189336398889988) (lf 12805191785500) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 48719) (lf 7473129032030254) (lf 48719) (lf 48719)) (node (lf 216331) (lf 16236078456840) (lf 216331) (lf 216331)))) (node (node (node (lf 43855495) (lf 216399) (lf 8599299530203150) (lf 43855495)) (node (lf 31590274699) (lf 7471063421180944) (lf 31590274699) (lf 31590274699)) (node (lf 31864494733) (lf 8456090287101982) (lf 31864494733) (lf 31864494733)) (node (lf 16524007557320) (lf 14043769247802) (lf 16524007557320) (lf 16524007557320))) (node (node (lf 10611335695) (lf 26210220048) (lf 27968708676) (lf 10611335695)) (node (lf 15179472401) (lf 7892177451498520) (lf 15179472401) (lf 15179472401)) (node (lf 30253882001) (lf 7893279110618152) (lf 30253882001) (lf 30253882001)) (node (lf 8953355324464302) (lf 29966229512) (lf 8953355324464302) (lf 8953355324464302))) (node (node (lf 4974931403244577796) (lf 26218131502) (lf 16790399776810) (lf 4974931403244577796)) (node (lf 11056284680610842) (lf 8951007156935704) (lf 11056284680610842) (lf 11056284680610842)) (node (lf 25473561) (lf 7190141956287532) (lf 25473561) (lf 25473561)) (node (lf 128635) (lf 28374507580) (lf 128635) (lf 128635))) (node (node (lf 22051) (lf 34124394563) (lf 22051) (lf 22051)) (node (lf 54366919) (lf 16516862994460) (lf 54366919) (lf 54366919)) (node (lf 54885) (lf 8953346571952174) (lf 54885) (lf 54885)) (node (lf 212253) (lf 22316862476) (lf 212253) (lf 212253))))) (node (node (node (node (lf 83589) (lf 207143) (lf 8596687921632268) (lf 83589)) (node (lf 8034429470852228) (lf 13763241588752) (lf 8034429470852228) (lf 8034429470852228)) (node (lf 28104298121) (lf 14045636759580) (lf 28104298121) (lf 28104298121)) (node (lf 28627557) (lf 14042963941428) (lf 28627557) (lf 28627557))) (node (node (lf 27017945737) (lf 211297) (lf 12251946837012) (lf 27017945737)) (node (lf 8200149517) (lf 7894100523119632) (lf 8200149517) (lf 8200149517)) (node (lf 28105870991) (lf 12528182651934) (lf 28105870991) (lf 28105870991)) (node (lf 29678157) (lf 8458432386473032) (lf 29678157) (lf 29678157))) (node (node (lf 7259959083474570) (lf 26212364312) (lf 8315216164049956) (lf 7259959083474570)) (node (lf 15719492147) (lf 8456089481795608) (lf 15719492147) (lf 15719492147)) (node (lf 6128983214411523140) (lf 12529524829224) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 29663793) (lf 15346762271764) (lf 29663793) (lf 29663793))) (node (node (lf 41758343) (lf 13770116599866) (lf 8601228507404338) (lf 41758343)) (node (lf 11122461266434076) (lf 15414394371100) (lf 11122461266434076) (lf 11122461266434076)) (node (lf 114397) (lf 8952246791880748) (lf 114397) (lf 114397)) (node (lf 33355375) (lf 8172550771186696) (lf 33355375) (lf 33355375)))) (node (node (node (lf 18092549) (lf 210231) (lf 10189557213198) (lf 18092549)) (node (lf 6587436553) (lf 7469963909544976) (lf 6587436553) (lf 6587436553)) (node (lf 20748875) (lf 27680349212) (lf 20748875) (lf 20748875)) (node (lf 60132005) (lf 17478939373620) (lf 60132005) (lf 60132005))) (node (node (lf 53287563) (lf 209261) (lf 31718430756) (lf 53287563)) (node (lf 31720818828) (lf 8951006083193872) (lf 31720818828) (lf 31720818828)) (node (lf 10892382737) (lf 7473264323501086) (lf 10892382737) (lf 10892382737)) (node (lf 16317982808236) (lf 16520086347852) (lf 16317982808236) (lf 16317982808236))) (node (node (lf 9575653213215752) (lf 51179548) (lf 8319476771639332) (lf 9575653213215752)) (node (lf 64318101) (lf 8456639237613592) (lf 64318101) (lf 64318101)) (node (lf 61011) (lf 8458290652551208) (lf 61011) (lf 61011)) (node (lf 125557) (lf 28362956836) (lf 125557) (lf 125557))) (node (node (lf 79387) (lf 14183643782220) (lf 8599306777960516) (lf 79387)) (node (lf 66942623) (lf 11980286482460) (lf 66942623) (lf 66942623)) (node (lf 25475613) (lf 7893829671742510) (lf 25475613) (lf 25475613)) (node (lf 197891) (lf 11288263542792) (lf 197891) (lf 197891)))) (node (node (node (lf 6907426824589445) (lf 197959) (lf 8596413312158734) (lf 6907426824589445)) (node (lf 31317117577) (lf 7048713514014736) (lf 31317117577) (lf 31317117577)) (node (lf 5984022775292528652) (lf 6555859302240286) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 16267922985) (lf 8951423500331062) (lf 16267922985) (lf 16267922985))) (node (node (lf 23257750149) (lf 212349) (lf 60870704) (lf 23257750149)) (node (lf 62742187) (lf 14039194286104) (lf 62742187) (lf 62742187)) (node (lf 32401366733) (lf 7189454224644136) (lf 32401366733) (lf 32401366733)) (node (lf 32409243311) (lf 17483234340948) (lf 32409243311) (lf 32409243311))) (node (node (lf 47001235) (lf 15419379335208) (lf 22832767018) (lf 47001235)) (node (lf 48058007) (lf 8457051554477080) (lf 48058007) (lf 48058007)) (node (lf 114327) (lf 7189592200469548) (lf 114327) (lf 114327)) (node (lf 33354359) (lf 16797526452262) (lf 33354359) (lf 33354359))) (node (node (lf 5119330265992800268) (lf 28485658659) (lf 5119330265992800268) (lf 5119330265992800268)) (node (lf 30791799493) (lf 14591904996380) (lf 30791799493) (lf 30791799493)) (node (lf 114383) (lf 8950872670771246) (lf 114383) (lf 114383)) (node (lf 215313) (lf 15961199507464) (lf 215313) (lf 215313)))) (node (node (node (lf 3359904263) (lf 212309) (lf 23929578516) (lf 3359904263)) (node (lf 8245948021818506) (lf 8948807059921936) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 8318658068976836) (lf 6556271619103774) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 16524007018664) (lf 7895892866672698) (lf 16524007018664) (lf 16524007018664))) (node (node (lf 10615537167) (lf 13425300239376) (lf 31729965136) (lf 10615537167)) (node (lf 10703752285149224) (lf 6063277284020248) (lf 10703752285149224) (lf 10703752285149224)) (node (lf 32401363601) (lf 6415947788740648) (lf 32401363601) (lf 32401363601)) (node (lf 15195757161) (lf 15972884860936) (lf 15195757161) (lf 15195757161))) (node (node (lf 28635902613) (lf 14594748753972) (lf 27938289712) (lf 28635902613)) (node (lf 65894067) (lf 8951419473799192) (lf 65894067) (lf 65894067)) (node (lf 59093717) (lf 7894104281216044) (lf 59093717) (lf 59093717)) (node (lf 33355323) (lf 31733897276) (lf 33355323) (lf 33355323))) (node (node (lf 87715) (lf 6132545443344400) (lf 87715) (lf 87715)) (node (lf 54365831) (lf 13768341875740) (lf 54365831) (lf 54365831)) (node (lf 120549) (lf 7893830477048884) (lf 120549) (lf 120549)) (node (lf 220445) (lf 36730892) (lf 220445) (lf 220445))))) (node (node (node (node (lf 83591) (lf 199979) (lf 16236615327756) (lf 83591)) (node (lf 13838868007) (lf 15412515321872) (lf 13838868007) (lf 13838868007)) (node (lf 31325522569) (lf 16519547359260) (lf 31325522569) (lf 31325522569)) (node (lf 28625477) (lf 8458429702118452) (lf 28625477) (lf 28625477))) (node (node (lf 7048438653193348) (lf 221537) (lf 16237689075732) (lf 7048438653193348)) (node (lf 14645746213) (lf 7261743893483536) (lf 14645746213) (lf 14645746213)) (node (lf 8389164252632262) (lf 7471889933956126) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 28613165) (lf 14595404113992) (lf 28613165) (lf 28613165))) (node (node (lf 2285640201) (lf 26213891100) (lf 14315683864612) (lf 2285640201)) (node (lf 8201194005) (lf 6556270813797400) (lf 8201194005) (lf 8201194005)) (node (lf 32941386437) (lf 7260785042027560) (lf 32941386437) (lf 32941386437)) (node (lf 32408720081) (lf 42544) (lf 32408720081) (lf 32408720081))) (node (node (lf 19244814706696) (lf 15418170064954) (lf 16381571008572) (lf 19244814706696)) (node (lf 130747) (lf 11842310131740) (lf 130747) (lf 130747)) (node (lf 113307) (lf 6415948594047022) (lf 113307) (lf 113307)) (node (lf 66973423) (lf 22315813896) (lf 66973423) (lf 66973423)))) (node (node (node (lf 18098693) (lf 220471) (lf 37249038) (lf 18098693)) (node (lf 14105727525) (lf 6063276210278416) (lf 14105727525) (lf 14105727525)) (node (lf 53843595) (lf 28485658652) (lf 53843595) (lf 53843595)) (node (lf 27577895) (lf 8949636793922614) (lf 27577895) (lf 27577895))) (node (node (lf 44906123) (lf 209263) (lf 27960844326) (lf 44906123)) (node (lf 14911036971) (lf 8459661820870672) (lf 14911036971) (lf 14911036971)) (node (lf 13040392777) (lf 14589766969374) (lf 13040392777) (lf 13040392777)) (node (lf 15195741743) (lf 8458845508642894) (lf 15195741743) (lf 15195741743))) (node (node (lf 28089589385) (lf 13770109259806) (lf 14315952300070) (lf 28089589385)) (node (lf 21310432889878) (lf 7049401782529048) (lf 21310432889878) (lf 21310432889878)) (node (lf 60951) (lf 14178792283176) (lf 60951) (lf 60951)) (node (lf 31779381) (lf 29973575716) (lf 31779381) (lf 31779381))) (node (node (lf 8140299) (lf 27423207500) (lf 8601373730987116) (lf 8140299)) (node (lf 35395) (lf 14041878648860) (lf 35395) (lf 35395)) (node (lf 47693) (lf 7049679613228078) (lf 47693) (lf 47693)) (node (lf 208131) (lf 11425702497288) (lf 208131) (lf 208131)))) (node (node (node (lf 10231303) (lf 214345) (lf 12251141530638) (lf 10231303)) (node (lf 7931189803) (lf 11839108831248) (lf 7931189803) (lf 7931189803)) (node (lf 31864494795) (lf 7892865451577374) (lf 31864494795) (lf 31864494795)) (node (lf 16267907625) (lf 16517133557814) (lf 16267907625) (lf 16267907625))) (node (node (lf 11839114384516) (lf 210303) (lf 46692402) (lf 11839114384516)) (node (lf 32123997839) (lf 16513104885784) (lf 32123997839) (lf 32123997839)) (node (lf 28105872017) (lf 11842330056744) (lf 28105872017) (lf 28105872017)) (node (lf 34288293583) (lf 17486992437360) (lf 34288293583) (lf 34288293583))) (node (node (lf 3898878483) (lf 14044990838828) (lf 16240641859626) (lf 3898878483)) (node (lf 92841) (lf 8458013627158552) (lf 92841) (lf 92841)) (node (lf 8670640303869078) (lf 8456229605104684) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 66973427) (lf 58488880) (lf 66973427) (lf 66973427))) (node (node (lf 19666394952726) (lf 17483252431956) (lf 19666394952726) (lf 19666394952726)) (node (lf 8036632798268098) (lf 17478134029340) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 12391577405141072) (lf 7895891256059950) (lf 12391577405141072) (lf 12391577405141072)) (node (lf 205077) (lf 19095624716) (lf 205077) (lf 205077)))) (node (node (node (lf 9804456457) (lf 221525) (lf 31177363476) (lf 9804456457)) (node (lf 8200149547) (lf 7190000759236624) (lf 8200149547) (lf 8200149547)) (node (lf 8318657665534092) (lf 6556683935967262) (lf 8318657665534092) (lf 8318657665534092)) (node (lf 29152811) (lf 8459667458015290) (lf 29152811) (lf 29152811))) (node (node (lf 21378702983) (lf 15419373043728) (lf 32810002536) (lf 21378702983)) (node (lf 91699) (lf 6555858496933912) (lf 91699) (lf 91699)) (node (lf 8458639374389392) (lf 7260372725164072) (lf 8458639374389392) (lf 8458639374389392)) (node (lf 29679209) (lf 36742668) (lf 29679209) (lf 29679209))) (node (node (lf 14592728181394) (lf 15419382480948) (lf 32779565104) (lf 14592728181394)) (node (lf 33737762475) (lf 16513107025944) (lf 33737762475) (lf 33737762475)) (node (lf 59093657) (lf 13767012290604) (lf 59093657) (lf 59093657)) (node (lf 65922747) (lf 32807643196) (lf 65922747) (lf 65922747))) (node (node (lf 5263726381306497570) (lf 7258445358575632) (lf 5263726381306497570) (lf 5263726381306497570)) (node (lf 9816541705) (lf 15417615608860) (lf 9816541705) (lf 9816541705)) (node (lf 120551) (lf 7471892886746164) (lf 120551) (lf 120551)) (node (lf 217375) (lf 31712139276) (lf 217375) (lf 217375)))))) (node (node (node (node (node (lf 5637) (lf 202021) (lf 8174063136557068) (lf 5637)) (node (lf 24338844293) (lf 8947295231422480) (lf 24338844293) (lf 24338844293)) (node (lf 14112033289) (lf 14043757704220) (lf 14112033289) (lf 14112033289)) (node (lf 120515) (lf 7472854959427636) (lf 120515) (lf 120515))) (node (node (lf 20573393543) (lf 218455) (lf 8596276678510612) (lf 20573393543)) (node (lf 14641550885) (lf 12388864649232) (lf 14641550885) (lf 14641550885)) (node (lf 6020685853485732934) (lf 8456640042919966) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 65920747) (lf 17479744679994) (lf 65920747) (lf 65920747))) (node (node (lf 27829019279) (lf 13421544225816) (lf 7329778860313636) (lf 27829019279)) (node (lf 8527424343074466) (lf 7892864646271000) (lf 8527424343074466) (lf 8527424343074466)) (node (lf 58963) (lf 8949222598010920) (lf 58963) (lf 58963)) (node (lf 15195230801) (lf 28356671500) (lf 15195230801) (lf 15195230801))) (node (node (lf 14430743) (lf 14044993460278) (lf 16798721298480) (lf 14430743)) (node (lf 8202770973) (lf 12390725860380) (lf 8202770973) (lf 8202770973)) (node (lf 47643) (lf 8458428628376620) (lf 47643) (lf 47643)) (node (lf 32299581) (lf 16799286225004) (lf 32299581) (lf 32299581)))) (node (node (node (lf 83603) (lf 201009) (lf 15961736378380) (lf 83603)) (node (lf 8104385361822854) (lf 6132957760207888) (lf 8104385361822854) (lf 8104385361822854)) (node (lf 8177645701663940) (lf 15420568410140) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 61196997) (lf 14592719759412) (lf 61196997) (lf 61196997))) (node (node (lf 3938827) (lf 201065) (lf 8600949602963476) (lf 3938827)) (node (lf 31855040165) (lf 8950593766330384) (lf 31855040165) (lf 31855040165)) (node (lf 107089) (lf 7472852006637598) (lf 107089) (lf 107089)) (node (lf 32408718029) (lf 8458432923343948) (lf 32408718029) (lf 32408718029))) (node (node (lf 10884489743) (lf 27700010012) (lf 8597240898675748) (lf 10884489743)) (node (lf 10844766129637396) (lf 8948808133663768) (lf 10844766129637396) (lf 10844766129637396)) (node (lf 8599858840176788) (lf 8949634914874408) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 32408981712) (lf 114236) (lf 32408981712) (lf 32408981712))) (node (node (lf 19253271209992) (lf 17480968371258) (lf 16795500060732) (lf 19253271209992)) (node (lf 130735) (lf 13766462820380) (lf 130735) (lf 130735)) (node (lf 128715) (lf 7471479764576302) (lf 128715) (lf 128715)) (node (lf 33354353) (lf 26342361096) (lf 33354353) (lf 33354353)))) (node (node (node (lf 51712645) (lf 198973) (lf 31712663566) (lf 51712645)) (node (lf 22726658697) (lf 7470651104317456) (lf 22726658697) (lf 22726658697)) (node (lf 10891859469) (lf 32243769372) (lf 10891859469) (lf 10891859469)) (node (lf 61197991) (lf 8950873744513078) (lf 61197991) (lf 61197991))) (node (node (lf 10342375949) (lf 214393) (lf 44595242) (lf 10342375949)) (node (lf 14910510631) (lf 17474107535376) (lf 14910510631) (lf 14910510631)) (node (lf 15187876369) (lf 16513912332318) (lf 15187876369) (lf 15187876369)) (node (lf 6597710796861000750) (lf 8953350866919502) (lf 6597710796861000750) (lf 6597710796861000750))) (node (node (lf 27955371144) (lf 15419376713758) (lf 13491315439654) (lf 27955371144)) (node (lf 48064167) (lf 12527377345560) (lf 48064167) (lf 48064167)) (node (lf 126681) (lf 8459665042096168) (lf 126681) (lf 126681)) (node (lf 32946899156) (lf 29974093862) (lf 32946899156) (lf 32946899156))) (node (node (lf 49100427) (lf 16520374444110) (lf 49100427) (lf 49100427)) (node (lf 11428729413) (lf 23116929052) (lf 11428729413) (lf 11428729413)) (node (lf 58043085) (lf 8949635720180782) (lf 58043085) (lf 58043085)) (node (lf 201993) (lf 18269364232) (lf 201993) (lf 201993)))) (node (node (node (lf 39657095) (lf 210255) (lf 16374323247118) (lf 39657095)) (node (lf 31587130027) (lf 7048850952969232) (lf 31587130027) (lf 31587130027)) (node (lf 28105345677) (lf 7048715393062942) (lf 28105345677) (lf 28105345677)) (node (lf 32407669449) (lf 13768891338810) (lf 32407669449) (lf 32407669449))) (node (node (lf 14041896524420) (lf 219519) (lf 61921340) (lf 14041896524420)) (node (lf 15179472429) (lf 7047752515075096) (lf 15179472429) (lf 15179472429)) (node (lf 32401365705) (lf 7048854174194728) (lf 32401365705) (lf 32401365705)) (node (lf 8953355324476622) (lf 15346490689544) (lf 8953355324476622) (lf 8953355324476622))) (node (node (lf 11422413333) (lf 15416559452206) (lf 15965762910250) (lf 11422413333)) (node (lf 8202774059) (lf 8950869717981208) (lf 8202774059) (lf 8202774059)) (node (lf 23374361) (lf 7893691964352556) (lf 23374361) (lf 23374361)) (node (lf 31779433) (lf 16797529598002) (lf 31779433) (lf 31779433))) (node (node (lf 15277104901262) (lf 17484863044704) (lf 15277104901262) (lf 15277104901262)) (node (lf 101959) (lf 14180391872540) (lf 101959) (lf 101959)) (node (lf 30257297616) (lf 15416548180014) (lf 30257297616) (lf 30257297616)) (node (lf 218393) (lf 10189288777740) (lf 218393) (lf 218393))))) (node (node (node (node (lf 69253) (lf 197927) (lf 11701114131468) (lf 69253)) (node (lf 8034429471640226) (lf 12388846811152) (lf 8034429471640226) (lf 8034429471640226)) (node (lf 5912387943877872648) (lf 16517668303900) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 100003) (lf 7473129837336628) (lf 100003) (lf 100003))) (node (node (lf 22720877189) (lf 215387) (lf 19879976980) (lf 22720877189)) (node (lf 8200149541) (lf 12526303603728) (lf 8200149541) (lf 8200149541)) (node (lf 6020685853350202382) (lf 7471615056047134) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 61707947) (lf 14045648296008) (lf 61707947) (lf 61707947))) (node (node (lf 6132957785691270) (lf 14594741413912) (lf 11704338502692) (lf 6132957785691270)) (node (lf 92725) (lf 6133920906631192) (lf 92725) (lf 92725)) (node (lf 108179) (lf 7260510164118568) (lf 108179) (lf 108179)) (node (lf 29676113) (lf 28357195790) (lf 29676113) (lf 29676113))) (node (node (lf 40185479) (lf 16518894641206) (lf 16379155085362) (lf 40185479)) (node (lf 16017965) (lf 14039999593500) (lf 16017965) (lf 16017965)) (node (lf 38427) (lf 8951422158153772) (lf 38427) (lf 38427)) (node (lf 30726717) (lf 19094576136) (lf 30726717) (lf 30726717)))) (node (node (node (lf 3412485) (lf 211253) (lf 8316999649232908) (lf 3412485)) (node (lf 6587436581) (lf 7047751441333264) (lf 6587436581) (lf 6587436581)) (node (lf 8177645701663880) (lf 14596199980060) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 62245541) (lf 8952247865622580) (lf 62245541) (lf 62245541))) (node (node (lf 37558923) (lf 199021) (lf 43022372) (lf 37558923)) (node (lf 31720821924) (lf 14038132103184) (lf 31720821924) (lf 31720821924)) (node (lf 10892384785) (lf 7473126884546590) (lf 10892384785) (lf 10892384785)) (node (lf 16524545476780) (lf 8459669873934412) (lf 16524545476780) (lf 16524545476780))) (node (node (lf 10884489737) (lf 30115938332) (lf 16239836559396) (lf 10884489737)) (node (lf 32930883237) (lf 7190001832978456) (lf 32930883237) (lf 32930883237)) (node (lf 61017) (lf 8950596987555880) (lf 61017) (lf 61017)) (node (lf 65923827) (lf 60931688) (lf 65923827) (lf 65923827))) (node (node (lf 40184457) (lf 15420057501768) (lf 16386939738172) (lf 40184457)) (node (lf 66942647) (lf 16515252375580) (lf 66942647) (lf 66942647)) (node (lf 25475669) (lf 8949223403317294) (lf 25475669) (lf 25475669)) (node (lf 62049) (lf 32784836616) (lf 62049) (lf 62049)))) (node (node (node (lf 43330181) (lf 202053) (lf 11289068849166) (lf 43330181)) (node (lf 31317118601) (lf 8948394743058448) (lf 31317118601) (lf 31317118601)) (node (lf 14651005453) (lf 6133646834028574) (lf 14651005453) (lf 14651005453)) (node (lf 60657319) (lf 7895892329801782) (lf 60657319) (lf 60657319))) (node (node (lf 4830535838627795972) (lf 199555) (lf 30768) (lf 4830535838627795972)) (node (lf 23533014671) (lf 12527360030744) (lf 23533014671) (lf 23533014671)) (node (lf 15192072721) (lf 6415398032922664) (lf 15192072721) (lf 15192072721)) (node (lf 32409245359) (lf 8952252160589908) (lf 32409245359) (lf 32409245359))) (node (node (lf 39660179) (lf 17480961031198) (lf 16377544472614) (lf 39660179)) (node (lf 48064167) (lf 7260782894543896) (lf 48064167) (lf 48064167)) (node (lf 108183) (lf 8953345766645800) (lf 108183) (lf 108183)) (node (lf 16868812368052) (lf 15965226051110) (lf 16868812368052) (lf 16868812368052))) (node (node (lf 9998687764228108) (lf 15421659725908) (lf 9998687764228108) (lf 9998687764228108)) (node (lf 5840189336935760900) (lf 13767268129820) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 65119) (lf 7895341500241966) (lf 65119) (lf 65119)) (node (lf 199949) (lf 12250336224264) (lf 199949) (lf 199949)))) (node (node (node (lf 52252295) (lf 218447) (lf 22050523156) (lf 52252295)) (node (lf 6556273527833738) (lf 7893275889392656) (lf 6556273527833738) (lf 6556273527833738)) (node (lf 29715958413) (lf 11840987879454) (lf 29715958413) (lf 29715958413)) (node (lf 16524007557288) (lf 7473268081597498) (lf 16524007557288) (lf 16524007557288))) (node (node (lf 10615529999) (lf 13421542128656) (lf 31189946436) (lf 10615529999)) (node (lf 15179471401) (lf 8455127409114136) (lf 15179471401) (lf 15179471401)) (node (lf 32401365649) (lf 8456229068233768) (lf 32401365649) (lf 32401365649)) (node (lf 8953355323415726) (lf 15348369744904) (lf 8953355323415726) (lf 8953355323415726))) (node (node (lf 4974933053048890372) (lf 13770115026996) (lf 8601227433662506) (lf 4974933053048890372)) (node (lf 11056284680606746) (lf 7895888303269912) (lf 11056284680606746) (lf 11056284680606746)) (node (lf 31765065) (lf 7471616935095340) (lf 31765065) (lf 31765065)) (node (lf 65147) (lf 31193878588) (lf 65147) (lf 65147))) (node (node (lf 26147) (lf 34142485624) (lf 26147) (lf 26147)) (node (lf 60658375) (lf 24190674972) (lf 60658375) (lf 60658375)) (node (lf 54887) (lf 17478134067246) (lf 54887) (lf 54887)) (node (lf 215325) (lf 22853735436) (lf 215325) (lf 215325))))) (node (node (node (node (lf 99973) (lf 208167) (lf 18806235148) (lf 99973)) (node (lf 85543) (lf 14038120544272) (lf 85543) (lf 85543)) (node (lf 31325523593) (lf 14183076237340) (lf 31325523593) (lf 31325523593)) (node (lf 30724709) (lf 8950873476077620) (lf 30724709) (lf 30724709))) (node (node (lf 27022140041) (lf 213345) (lf 8597238751192084) (lf 27022140041)) (node (lf 14645748269) (lf 12801181512720) (lf 14645748269) (lf 14645748269)) (node (lf 32132931215) (lf 8949358694788126) (lf 32132931215) (lf 32132931215)) (node (lf 29678125) (lf 14183087250504) (lf 29678125) (lf 29678125))) (node (node (lf 7259959083474566) (lf 17475181233688) (lf 12254091698212) (lf 7259959083474566)) (node (lf 7126927893) (lf 11840182573080) (lf 7126927893) (lf 7126927893)) (node (lf 6128138514200037396) (lf 8949360036965416) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 32409246441) (lf 28358768660) (lf 32409246441) (lf 32409246441))) (node (node (lf 48049799) (lf 14044994508858) (lf 14319978842172) (lf 48049799)) (node (lf 95927) (lf 16513910193180) (lf 95927) (lf 95927)) (node (lf 113363) (lf 16515791380524) (lf 113363) (lf 113363)) (node (lf 13449173917031518) (lf 19899885576) (lf 13449173917031518) (lf 13449173917031518)))) (node (node (node (lf 9705989) (lf 213303) (lf 22048950286) (lf 9705989)) (node (lf 14105727527) (lf 8455126335372304) (lf 14105727527) (lf 14105727527)) (node (lf 20223499) (lf 17482429013020) (lf 20223499) (lf 20223499)) (node (lf 8601235784829092) (lf 7894105623393334) (lf 8601235784829092) (lf 8601235784829092))) (node (node (lf 40705675) (lf 197999) (lf 32792176676) (lf 40705675)) (node (lf 89647) (lf 7895887229528080) (lf 89647) (lf 89647)) (node (lf 15192072783) (lf 14177450105886) (lf 15192072783) (lf 15192072783)) (node (lf 16524543891628) (lf 8953350598484044) (lf 16524543891628) (lf 16524543891628))) (node (node (lf 9575653213214728) (lf 34142485532) (lf 11704603792422) (lf 9575653213214728)) (node (lf 32930876053) (lf 12389938391064) (lf 32930876053) (lf 32930876053)) (node (lf 42519) (lf 14041353328680) (lf 42519) (lf 42519)) (node (lf 30729781) (lf 29973569572) (lf 30729781) (lf 30729781))) (node (node (lf 8141339) (lf 14595960645708) (lf 8601230923323460) (lf 8141339)) (node (lf 66940591) (lf 12392604915740) (lf 66940591) (lf 66940591)) (node (lf 24422989) (lf 8456779629358126) (lf 24422989) (lf 24422989)) (node (lf 203659) (lf 8174062599686152) (lf 203659) (lf 203659)))) (node (node (node (lf 3936775) (lf 209223) (lf 11701385712654) (lf 3936775)) (node (lf 61166217) (lf 7189451003418640) (lf 61166217) (lf 61166217)) (node (lf 5984586550283113484) (lf 7048440515153950) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 16270021193) (lf 8459666921144374) (lf 16270021193) (lf 16270021193))) (node (node (lf 27552717445) (lf 213919) (lf 61921328) (lf 27552717445)) (node (lf 32123999887) (lf 14176633763864) (lf 32123999887) (lf 32123999887)) (node (lf 28105874065) (lf 7470929203451944) (lf 28105874065) (lf 28105874065)) (node (lf 34288819919) (lf 16522770702432) (lf 34288819919) (lf 34288819919))) (node (node (lf 47003283) (lf 16515265781800) (lf 13491852304426) (lf 47003283)) (node (lf 93877) (lf 12802255254552) (lf 93877) (lf 93877)) (node (lf 126663) (lf 7259960945171500) (lf 126663) (lf 126663)) (node (lf 31780407) (lf 29975142442) (lf 31780407) (lf 31780407))) (node (node (lf 9998691925764108) (lf 28496949332) (lf 9998691925764108) (lf 9998691925764108)) (node (lf 28641168005) (lf 15416541862940) (lf 28641168005) (lf 28641168005)) (node (lf 130783) (lf 7473266470984750) (lf 130783) (lf 130783)) (node (lf 216337) (lf 16236078462984) (lf 216337) (lf 216337)))) (node (node (node (lf 5509485063) (lf 214357) (lf 38828052) (lf 5509485063)) (node (lf 8245948290253962) (lf 6415944567515152) (lf 8245948290253962) (lf 8245948290253962)) (node (lf 7754883078391948) (lf 7471065300229150) (lf 7754883078391948) (lf 7754883078391948)) (node (lf 120427) (lf 8458842824288314) (lf 120427) (lf 120427))) (node (node (lf 21378702987) (lf 13770105589776) (lf 32803711056) (lf 21378702987)) (node (lf 5480321169996402704) (lf 6133646028722200) (lf 5480321169996402704) (lf 5480321169996402704)) (node (lf 32405562001) (lf 6556685278144552) (lf 32405562001) (lf 32405562001)) (node (lf 29679213) (lf 16247762769928) (lf 29679213) (lf 29679213))) (node (node (lf 28635900549) (lf 15417347172387) (lf 31165806640) (lf 28635900549)) (node (lf 49108635) (lf 8459662894612504) (lf 49108635) (lf 49108635)) (node (lf 56994505) (lf 12804939609132) (lf 56994505) (lf 56994505)) (node (lf 66975475) (lf 31999188028) (lf 66975475) (lf 66975475))) (node (node (lf 91811) (lf 6343651677450256) (lf 91811) (lf 91811)) (node (lf 8106588688450694) (lf 14043220831260) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 124645) (lf 8456780434664500) (lf 124645) (lf 124645)) (node (lf 210207) (lf 26343409676) (lf 210207) (lf 210207))))) (node (node (node (node (lf 99975) (lf 203051) (lf 16786373238796) (lf 99975)) (node (lf 5299825134215644166) (lf 16512031143952) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 31329723081) (lf 26875039772) (lf 31329723081) (lf 31329723081)) (node (lf 28625445) (lf 14180402895924) (lf 28625445) (lf 28625445))) (node (node (lf 7048439726935172) (lf 197987) (lf 16787446986772) (lf 7048439726935172)) (node (lf 14641547789) (lf 7472850127589392) (lf 14641547789) (lf 14641547789)) (node (lf 7825252091006094) (lf 7894102402167838) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 6561189211801688108) (lf 8951425916250184) (lf 6561189211801688108) (lf 6561189211801688108))) (node (node (lf 6581132813) (lf 24201947164) (lf 15964957597732) (lf 6581132813)) (node (lf 15719492133) (lf 7048852026711064) (lf 15719492133) (lf 15719492133)) (node (lf 32939281045) (lf 7471891276133416) (lf 32939281045) (lf 32939281045)) (node (lf 16593399697616) (lf 48688) (lf 16593399697616) (lf 16593399697616))) (node (node (lf 9857674860046344) (lf 15419384053818) (lf 16793889441852) (lf 9857674860046344)) (node (lf 93871) (lf 11979749609500) (lf 93871) (lf 93871)) (node (lf 114379) (lf 6556686083450926) (lf 114379) (lf 114379)) (node (lf 17557085609182) (lf 22852686856) (lf 17557085609182) (lf 17557085609182)))) (node (node (node (lf 18106885) (lf 210235) (lf 37255182) (lf 18106885)) (node (lf 14103628297) (lf 6133644954980368) (lf 14103628297) (lf 14103628297)) (node (lf 61710027) (lf 17483234322460) (lf 61710027) (lf 61710027)) (node (lf 29150759) (lf 13768354467894) (lf 29150759) (lf 29150759))) (node (node (lf 53302923) (lf 218023) (lf 31718955046) (lf 53302923)) (node (lf 6589009423) (lf 15412521648144) (lf 6589009423) (lf 6589009423)) (node (lf 15187876425) (lf 8951420279105566) (lf 15187876425) (lf 15187876425)) (node (lf 17074804303) (lf 14596209420366) (lf 17074804303) (lf 17074804303))) (node (node (lf 28089588361) (lf 14044987168798) (lf 15965226033190) (lf 28089588361)) (node (lf 21318889923622) (lf 7190139271932952) (lf 21318889923622) (lf 21318889923622)) (node (lf 6165082517612825622) (lf 7895890450753576) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 16271059509) (lf 15972892200996) (lf 16271059509) (lf 16271059509))) (node (node (lf 15482395) (lf 27431596108) (lf 15482395) (lf 15482395)) (node (lf 101059) (lf 14179318126620) (lf 101059) (lf 101059)) (node (lf 24418845) (lf 7190417102631982) (lf 24418845) (lf 24418845)) (node (lf 209815) (lf 7329775102217224) (lf 209815) (lf 209815)))) (node (node (node (lf 37556871) (lf 216393) (lf 13488094214158) (lf 37556871)) (node (lf 5370334616419582986) (lf 8948669620967440) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 28105348749) (lf 8455815409192990) (lf 28105348749) (lf 28105348749)) (node (lf 6489413298765219880) (lf 8953347645694006) (lf 6489413298765219880) (lf 6489413298765219880))) (node (node (lf 14038137640068) (lf 211867) (lf 32795846706) (lf 14038137640068)) (node (lf 62742159) (lf 20432566296) (lf 62742159) (lf 62742159)) (node (lf 32405562063) (lf 8948672842192936) (lf 32405562063) (lf 32405562063)) (node (lf 34288293551) (lf 15343269451784) (lf 34288293551) (lf 34288293551))) (node (node (lf 11416119827) (lf 15419380383788) (lf 16790399770666) (lf 11416119827)) (node (lf 92825) (lf 13764327936024) (lf 92825) (lf 92825)) (node (lf 111193) (lf 11980305882156) (lf 111193) (lf 111193)) (node (lf 64874167) (lf 31197024304) (lf 64874167) (lf 64874167))) (node (node (lf 19666394952718) (lf 16522790363232) (lf 19666394952718) (lf 19666394952718)) (node (lf 7473132551373956) (lf 12531118139420) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 30257033937) (lf 8458841213675566) (lf 30257033937) (lf 30257033937)) (node (lf 211225) (lf 9776971914252) (lf 211225) (lf 211225)))) (node (node (node (lf 9808650761) (lf 210263) (lf 32787982356) (lf 9808650761)) (node (lf 6588487181) (lf 7260369503938576) (lf 6588487181) (lf 6588487181)) (node (lf 8318658068973708) (lf 7049265148880926) (lf 8318658068973708) (lf 8318658068973708)) (node (lf 62773995) (lf 15418158792762) (lf 62773995) (lf 62773995))) (node (node (lf 23526186631) (lf 16518884679696) (lf 32005741676) (lf 23526186631)) (node (lf 7933291059) (lf 7048439709847576) (lf 7933291059) (lf 7933291059)) (node (lf 8459670569719952) (lf 7471478959269928) (lf 8459670569719952) (lf 8459670569719952)) (node (lf 15195755089) (lf 58529804) (lf 15195755089) (lf 15195755089))) (node (node (lf 14592727393412) (lf 24190674979) (lf 15969252575280) (lf 14592727393412)) (node (lf 17205014647962) (lf 8953343619162136) (lf 17205014647962) (lf 17205014647962)) (node (lf 56988313) (lf 8950597524426796) (lf 56988313) (lf 56988313)) (node (lf 65918651) (lf 16793889455684) (lf 65918651) (lf 65918651))) (node (node (lf 5263725831013024772) (lf 7469551592681488) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 14114132551) (lf 16517131430940) (lf 14114132551) (lf 14114132551)) (node (lf 124647) (lf 7894105354957876) (lf 124647) (lf 124647)) (node (lf 218399) (lf 32785885196) (lf 218399) (lf 218399)))))) (node (node (node (node (node (lf 34309) (lf 204069) (lf 8314800625960972) (lf 34309)) (node (lf 30783396517) (lf 10877012555792) (lf 30783396517) (lf 30783396517)) (node (lf 14114132489) (lf 14181197181980) (lf 14114132489) (lf 14114132489)) (node (lf 120483) (lf 7895067427639348) (lf 120483) (lf 120483))) (node (node (lf 27017941639) (lf 221527) (lf 11427313110036) (lf 27017941639)) (node (lf 8199099917) (lf 8949219376785424) (lf 8199099917) (lf 8199099917)) (node (lf 6020121941324106766) (lf 12390743697438) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 62772939) (lf 7262026287585352) (lf 62772939) (lf 62772939))) (node (node (lf 27824823947) (lf 13770107686936) (lf 8174203796737060) (lf 27824823947)) (node (lf 8527149196461202) (lf 8455814603886616) (lf 8527149196461202) (lf 8527149196461202)) (node (lf 109267) (lf 6556822717099048) (lf 109267) (lf 109267)) (node (lf 15195230769) (lf 11701391741966) (lf 15195230769) (lf 15195230769))) (node (node (lf 14433815) (lf 14182432414774) (lf 16386939738160) (lf 14433815)) (node (lf 16021037) (lf 12528165338140) (lf 16021037) (lf 16021037)) (node (lf 42571) (lf 14179329154092) (lf 42571) (lf 42571)) (node (lf 60013) (lf 18826139656) (lf 60013) (lf 60013)))) (node (node (node (lf 99987) (lf 203057) (lf 16236615333900) (lf 99987)) (node (lf 8104935117636742) (lf 6344063994313744) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 7614145052117128) (lf 16520084232220) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 61196965) (lf 8951423231895604) (lf 61196965) (lf 61196965))) (node (node (lf 11278859) (lf 202089) (lf 22860026916) (lf 11278859)) (node (lf 31855040141) (lf 7262018771392528) (lf 31855040141) (lf 31855040141)) (node (lf 10892384841) (lf 8458014432464926) (lf 10892384841) (lf 10892384841)) (node (lf 32408717997) (lf 7895895282591820) (lf 32408717997) (lf 32408717997))) (node (node (lf 6581131785) (lf 28496930844) (lf 13491047004196) (lf 6581131785)) (node (lf 47539877) (lf 6415945641256984) (lf 47539877) (lf 47539877)) (node (lf 8600133718083732) (lf 7191378370007080) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 32408457424) (lf 51422788) (lf 32408457424) (lf 32408457424))) (node (node (lf 20574972553) (lf 14045667956808) (lf 16248963387452) (lf 20574972553)) (node (lf 130719) (lf 14041341775900) (lf 130719) (lf 130719)) (node (lf 104091) (lf 7893692232788014) (lf 104091) (lf 104091)) (node (lf 33354337) (lf 27952979976) (lf 33354337) (lf 33354337)))) (node (node (node (lf 39131781) (lf 209815) (lf 31981100046) (lf 39131781)) (node (lf 31317118629) (lf 7892863572529168) (lf 31317118629) (lf 31317118629)) (node (lf 10354461197) (lf 17486992433180) (lf 10354461197) (lf 10354461197)) (node (lf 64872167) (lf 7473267544726582) (lf 64872167) (lf 64872167))) (node (node (lf 10346570253) (lf 215971) (lf 27961892906) (lf 10346570253)) (node (lf 14910510607) (lf 10878086297624) (lf 14910510607) (lf 14910510607)) (node (lf 15192072777) (lf 8953344424468510) (lf 15192072777) (lf 15192072777)) (node (lf 6597218146260130862) (lf 17482429034574) (lf 6597218146260130862) (lf 6597218146260130862))) (node (node (lf 27955370120) (lf 16518888349726) (lf 14315952306214) (lf 27955370120)) (node (lf 48064151) (lf 8949357889481752) (lf 48064151) (lf 48064151)) (node (lf 111255) (lf 15415742873640) (lf 111255) (lf 111255)) (node (lf 32946899124) (lf 15348377609254) (lf 32946899124) (lf 32946899124))) (node (node (lf 12803069781130) (lf 27691642958) (lf 12803069781130) (lf 12803069781130)) (node (lf 5839625836689654788) (lf 12392873352220) (lf 5839625836689654788) (lf 5839625836689654788)) (node (lf 30122813644) (lf 13767280726062) (lf 30122813644) (lf 30122813644)) (node (lf 206089) (lf 13487288901640) (lf 206089) (lf 206089)))) (node (node (node (lf 43851399) (lf 213327) (lf 16786641680398) (lf 43851399)) (node (lf 31590275755) (lf 7189588442373136) (lf 31590275755) (lf 31590275755)) (node (lf 31867642573) (lf 7470927861274654) (lf 31867642573) (lf 31867642573)) (node (lf 32407669417) (lf 8950599403475002) (lf 32407669417) (lf 32407669417))) (node (node (lf 73231) (lf 221567) (lf 62446652) (lf 73231)) (node (lf 6589010449) (lf 7188490004479000) (lf 6589010449) (lf 6589010449)) (node (lf 28105347729) (lf 7189591663598632) (lf 28105347729) (lf 28105347729)) (node (lf 8953355324476590) (lf 15346759126024) (lf 8953355324476590) (lf 8953355324476590))) (node (node (lf 11416119813) (lf 15419380908078) (lf 16240641865770) (lf 11416119813)) (node (lf 8202774043) (lf 7473263518194712) (lf 8202774043) (lf 8202774043)) (node (lf 25473609) (lf 8456641921968172) (lf 25473609) (lf 25473609)) (node (lf 31773273) (lf 28371355708) (lf 31773273) (lf 31773273))) (node (node (lf 18979) (lf 32263434352) (lf 18979) (lf 18979)) (node (lf 20746823) (lf 14592710305820) (lf 20746823) (lf 20746823)) (node (lf 30257295568) (lf 8952247060316206) (lf 30257295568) (lf 30257295568)) (node (lf 220441) (lf 8313701114325004) (lf 220441) (lf 220441))))) (node (node (node (node (lf 71301) (lf 200999) (lf 11701117277196) (lf 71301)) (node (lf 8033879178167428) (lf 12526286288912) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 5912387943877871624) (lf 24995984412) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 8530729332999330) (lf 7895342305548340) (lf 8530729332999330) (lf 8530729332999330))) (node (node (lf 27017941637) (lf 218459) (lf 15962810114068) (lf 27017941637)) (node (lf 6588484109) (lf 8949356815739920) (lf 6588484109) (lf 6588484109)) (node (lf 28105873039) (lf 7893827524258846) (lf 28105873039) (lf 28105873039)) (node (lf 8812479994762410) (lf 8950876160432200) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 7258857692533894) (lf 15419375140888) (lf 7330053738222628) (lf 7258857692533894)) (node (lf 8201201189) (lf 7048714587756568) (lf 8201201189) (lf 8201201189)) (node (lf 109141) (lf 7471616398224424) (lf 109141) (lf 109141)) (node (lf 29676081) (lf 29967808526) (lf 29676081) (lf 29676081))) (node (node (lf 48050839) (lf 24470417462) (lf 16791473518642) (lf 48050839)) (node (lf 16017949) (lf 14177439071260) (lf 16017949) (lf 16017949)) (node (lf 63003) (lf 8459665578967084) (lf 63003) (lf 63003)) (node (lf 13378460767533116) (lf 5850382196022280) (lf 13378460767533116) (lf 13378460767533116)))) (node (node (node (lf 5509637) (lf 219445) (lf 8319473550413836) (lf 5509637)) (node (lf 5513169417) (lf 7188488930737168) (lf 5513169417) (lf 5513169417)) (node (lf 8177645701662856) (lf 15420836846620) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 64342725) (lf 16516865122356) (lf 64342725) (lf 64342725))) (node (node (lf 40704651) (lf 200045) (lf 27960320036) (lf 40704651)) (node (lf 16241060825228) (lf 8950868644239376) (lf 16241060825228) (lf 16241060825228)) (node (lf 13040393801) (lf 7895339352758302) (lf 13040393801) (lf 13040393801)) (node (lf 8460567284127916) (lf 15420574711884) (lf 8460567284127916) (lf 8460567284127916))) (node (node (lf 9575649051678728) (lf 32263430172) (lf 16377276037156) (lf 9575649051678728)) (node (lf 47532693) (lf 7471476811786264) (lf 47532693) (lf 47532693)) (node (lf 45591) (lf 7473128226723880) (lf 45591) (lf 45591)) (node (lf 64349875) (lf 15346766466084) (lf 64349875) (lf 64349875))) (node (node (lf 56963721) (lf 16519569137736) (lf 16799258171452) (lf 56963721)) (node (lf 49110687) (lf 22580056092) (lf 49110687) (lf 49110687)) (node (lf 25475661) (lf 6556823522405422) (lf 25475661) (lf 25475661)) (node (lf 57953) (lf 5851894024521736) (lf 57953) (lf 57953)))) (node (node (node (lf 51718789) (lf 206149) (lf 11426507803662) (lf 51718789)) (node (lf 44386953) (lf 6133919832889360) (lf 44386953) (lf 44386953)) (node (lf 14649952781) (lf 6344753068134430) (lf 14649952781) (lf 14649952781)) (node (lf 8671741968485542) (lf 8458842287417398) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 23257750155) (lf 201607) (lf 51415088) (lf 23257750155)) (node (lf 32123999911) (lf 12802238986264) (lf 32123999911) (lf 32123999911)) (node (lf 28105874121) (lf 6556135522326568) (lf 28105874121) (lf 28105874121)) (node (lf 34288819943) (lf 16521160089684) (lf 34288819943) (lf 34288819943))) (node (node (lf 40708755) (lf 13423427475496) (lf 16789862905894) (lf 40708755)) (node (lf 48064151) (lf 7471889128649752) (lf 48064151) (lf 48064151)) (node (lf 114375) (lf 17477328760872) (lf 114375) (lf 114375)) (node (lf 32943220916) (lf 15972892725286) (lf 32943220916) (lf 32943220916))) (node (node (lf 9998691925767188) (lf 15421668114516) (lf 9998691925767188) (lf 9998691925767188)) (node (lf 28642218693) (lf 14042147085340) (lf 28642218693) (lf 28642218693)) (node (lf 48671) (lf 8458291457857582) (lf 48671) (lf 48671)) (node (lf 203021) (lf 13487288907784) (lf 203021) (lf 203021)))) (node (node (node (lf 6977933276680327) (lf 221519) (lf 22318959636) (lf 6977933276680327)) (node (lf 8245948290520738) (lf 8456225847008272) (lf 8245948290520738) (lf 8245948290520738)) (node (lf 31863442061) (lf 8948671500015646) (lf 31863442061) (lf 31863442061)) (node (lf 16042568028328) (lf 14181208202298) (lf 16042568028328) (lf 16042568028328))) (node (node (lf 6316367371) (lf 13423689620496) (lf 31726819396) (lf 6316367371)) (node (lf 15179471377) (lf 10878109891608) (lf 15179471377) (lf 15179471377)) (node (lf 32405562057) (lf 11979769011240) (lf 32405562057) (lf 32405562057)) (node (lf 8953285932850350) (lf 28355622920) (lf 8953285932850350) (lf 8953285932850350))) (node (node (lf 28628560531) (lf 14044992935988) (lf 23906509872) (lf 28628560531)) (node (lf 49112747) (lf 8458838260885528) (lf 49112747) (lf 49112747)) (node (lf 23368217) (lf 7893829403307052) (lf 23368217) (lf 23368217)) (node (lf 63035) (lf 31197024316) (lf 63035) (lf 63035))) (node (node (lf 84643) (lf 5569595485728784) (lf 84643) (lf 84643)) (node (lf 52792967) (lf 17478939338780) (lf 52792967) (lf 52792967)) (node (lf 6381115388755739682) (lf 6556824327711796) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 217373) (lf 36724748) (lf 217373) (lf 217373))))) (node (node (node (node (lf 71303) (lf 216361) (lf 13487825772556) (lf 71303)) (node (lf 7394316839) (lf 14175560022032) (lf 7394316839) (lf 7394316839)) (node (lf 31327621829) (lf 14595394670620) (lf 31327621829) (lf 31327621829)) (node (lf 27576901) (lf 7473267276291124) (lf 27576901) (lf 27576901))) (node (node (lf 5921439234722948) (lf 215393) (lf 13488899520532) (lf 5921439234722948)) (node (lf 14642600461) (lf 8949631693648912) (lf 14642600461) (lf 14642600461)) (node (lf 32132404879) (lf 7049677465744414) (lf 32132404879) (lf 32132404879)) (node (lf 15195216429) (lf 7895894745720904) (lf 15195216429) (lf 15195216429))) (node (node (lf 7259959083209862) (lf 17475181250072) (lf 22027460644) (lf 7259959083209862)) (node (lf 15717393957) (lf 8948670694709272) (lf 15717393957) (lf 15717393957)) (node (lf 6128983214411523092) (lf 7049678807921704) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 32409246417) (lf 58542116) (lf 32409246417) (lf 32409246417))) (node (node (lf 6414433838244998) (lf 14182433463354) (lf 15969252575292) (lf 6414433838244998)) (node (lf 95919) (lf 21237873692) (lf 95919) (lf 95919)) (node (lf 113355) (lf 8953346303516716) (lf 113355) (lf 113355)) (node (lf 66975479) (lf 10188751906824) (lf 66975479) (lf 66975479)))) (node (node (node (lf 18094597) (lf 214327) (lf 22317386766) (lf 18094597)) (node (lf 14103629321) (lf 10877036149776) (lf 14103629321) (lf 14103629321)) (node (lf 54368971) (lf 15421642156060) (lf 54368971) (lf 54368971)) (node (lf 118375) (lf 8457055581008950) (lf 118375) (lf 118375))) (node (node (lf 44899979) (lf 201071) (lf 43540518) (lf 44899979)) (node (lf 6589011495) (lf 14587887921168) (lf 6589011495) (lf 6589011495)) (node (lf 13040393745) (lf 7895889108576286) (lf 13040393745) (lf 13040393745)) (node (lf 122479) (lf 17482160599116) (lf 122479) (lf 122479))) (node (node (lf 19499129481) (lf 13424498599966) (lf 11704606938150) (lf 19499129481)) (node (lf 16791892478100) (lf 8949220450527256) (lf 16791892478100) (lf 16791892478100)) (node (lf 48711) (lf 8950871865464872) (lf 48711) (lf 48711)) (node (lf 15733664309) (lf 15348377084964) (lf 15733664309) (lf 15733664309))) (node (node (lf 15481371) (lf 15420594372684) (lf 8601235755161704) (lf 15481371)) (node (lf 66940575) (lf 12530044393500) (lf 66940575) (lf 66940575)) (node (lf 47701) (lf 12530330135598) (lf 47701) (lf 47701)) (node (lf 204035) (lf 8314800089090056) (lf 204035) (lf 204035)))) (node (node (node (lf 10228231) (lf 211273) (lf 19074670606) (lf 10228231)) (node (lf 15965644998792) (lf 7893138450438160) (lf 15965644998792) (lf 15965644998792)) (node (lf 5984586549879670796) (lf 7259546749259806) (lf 5984586549879670796) (lf 5984586549879670796)) (node (lf 16270021161) (lf 15417621921846) (lf 16270021161) (lf 16270021161))) (node (node (lf 27560059533) (lf 215421) (lf 62446640) (lf 27560059533)) (node (lf 45960847) (lf 14588952197144) (lf 45960847) (lf 45960847)) (node (lf 30253883081) (lf 7893141671663656) (lf 30253883081) (lf 30253883081)) (node (lf 34288819887) (lf 8953353282838624) (lf 34288819887) (lf 34288819887))) (node (node (lf 7400970914441363) (lf 22591369256) (lf 14316489170986) (lf 7400970914441363)) (node (lf 93865) (lf 8949632767390744) (lf 93865) (lf 93865)) (node (lf 102039) (lf 7471067179277356) (lf 102039) (lf 102039)) (node (lf 31254071) (lf 29975148586) (lf 31254071) (lf 31254071))) (node (node (lf 81439) (lf 28485658691) (lf 81439) (lf 81439)) (node (lf 30791801541) (lf 16516057685020) (lf 30791801541) (lf 30791801541)) (node (lf 114335) (lf 14179597589550) (lf 114335) (lf 114335)) (node (lf 218385) (lf 16373517940744) (lf 218385) (lf 218385)))) (node (node (node (lf 3359904261) (lf 217429) (lf 26345506836) (lf 3359904261)) (node (lf 88621) (lf 6556682056919056) (lf 88621) (lf 88621)) (node (lf 8317833031813260) (lf 7893277768440862) (lf 8317833031813260) (lf 8317833031813260)) (node (lf 29153899) (lf 14593525065786) (lf 29153899) (lf 29153899))) (node (node (lf 23526186635) (lf 14044983498768) (lf 31736256616) (lf 23526186635)) (node (lf 10703752285147152) (lf 6344752262828056) (lf 10703752285147152) (lf 10703752285147152)) (node (lf 8459670569720008) (lf 7049266491058216) (lf 8459670569720008) (lf 8459670569720008)) (node (lf 15195757137) (lf 16797518587912) (lf 15195757137) (lf 15195757137))) (node (node (lf 12389946041476) (lf 15417364758580) (lf 31703726128) (lf 12389946041476)) (node (lf 65894059) (lf 15413595389976) (lf 65894059) (lf 65894059)) (node (lf 56994457) (lf 7472853885685804) (lf 56994457) (lf 56994457)) (node (lf 66975467) (lf 32002333756) (lf 66975467) (lf 66975467))) (node (node (lf 84517) (lf 6414020422152208) (lf 84517) (lf 84517)) (node (lf 102985) (lf 14180660309020) (lf 102985) (lf 102985)) (node (lf 117443) (lf 12531135441972) (lf 117443) (lf 117443)) (node (lf 213279) (lf 27954028556) (lf 213279) (lf 213279))))) (node (node (node (node (lf 75403) (lf 208171) (lf 8597237677450252) (lf 75403)) (node (lf 31050256007) (lf 19358824464) (lf 31050256007) (lf 31050256007)) (node (lf 29180138121) (lf 17481623703580) (lf 29180138121) (lf 29180138121)) (node (lf 26511909) (lf 8951010915032116) (lf 26511909) (lf 26511909))) (node (node (lf 7048439728771718) (lf 200035) (lf 7331838297147412) (lf 7048439728771718)) (node (lf 14645746189) (lf 7895062595801104) (lf 14645746189) (lf 14645746189)) (node (lf 8389164252632206) (lf 8457052359783454) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 32408721101) (lf 16519549476936) (lf 32408721101) (lf 32408721101))) (node (node (lf 10876100109) (lf 26221245468) (lf 16239836553252) (lf 10876100109)) (node (lf 15719492117) (lf 7471064494922776) (lf 15719492117) (lf 15719492117)) (node (lf 8600134121530564) (lf 7894103744345128) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 32408983784) (lf 114224) (lf 32408983784) (lf 32408983784))) (node (node (lf 19253271211028) (lf 16518895689786) (lf 15970863194172) (lf 19253271211028)) (node (lf 93855) (lf 12392068042780) (lf 93855) (lf 93855)) (node (lf 128735) (lf 7049267296364590) (lf 128735) (lf 128735)) (node (lf 65145) (lf 35676168) (lf 65145) (lf 65145)))) (node (node (node (lf 37032581) (lf 212283) (lf 26343933966) (lf 37032581)) (node (lf 14105727497) (lf 6344751189086224) (lf 14105727497) (lf 14105727497)) (node (lf 54367883) (lf 16522768597020) (lf 54367883) (lf 54367883)) (node (lf 62771943) (lf 7473130105772086) (lf 62771943) (lf 62771943))) (node (node (lf 7118946179815563) (lf 203659) (lf 31987391526) (lf 7118946179815563)) (node (lf 14911036967) (lf 8952243033784336) (lf 14911036967) (lf 14911036967)) (node (lf 10891858449) (lf 8459663699918878) (lf 10891858449) (lf 10891858449)) (node (lf 17074802255) (lf 8951426721556558) (lf 17074802255) (lf 17074802255))) (node (node (lf 19498866824) (lf 14182426123294) (lf 16789862899750) (lf 19498866824)) (node (lf 21318889923606) (lf 7471614250740760) (lf 21318889923606) (lf 21318889923606)) (node (lf 111315) (lf 8458840408369192) (lf 111315) (lf 111315)) (node (lf 30714421) (lf 16247770109988) (lf 30714421) (lf 30714421))) (node (node (lf 41760395) (lf 17482178690124) (lf 41760395) (lf 41760395)) (node (lf 102083) (lf 14591636559900) (lf 102083) (lf 102083)) (node (lf 47645) (lf 7471892081439790) (lf 47645) (lf 47645)) (node (lf 220075) (lf 8174200038640648) (lf 220075) (lf 220075)))) (node (node (node (lf 39654023) (lf 211277) (lf 14312731080718) (lf 39654023)) (node (lf 5372023466279846922) (lf 6345163505949712) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 27567950477) (lf 11566109970462) (lf 27567950477) (lf 27567950477)) (node (lf 6489131342348980264) (lf 17479207809078) (lf 6489131342348980264) (lf 6489131342348980264))) (node (node (lf 7189451020506244) (lf 213375) (lf 51415100) (lf 7189451020506244)) (node (lf 16378768215182) (lf 17475181230104) (lf 16378768215182) (lf 16378768215182)) (node (lf 30253883025) (lf 6345166727175208) (lf 30253883025) (lf 30253883025)) (node (lf 34288291535) (lf 15344343197704) (lf 34288291535) (lf 34288291535))) (node (node (lf 3898878469) (lf 16518892019756) (lf 12254899627050) (lf 3898878469)) (node (lf 86681) (lf 8950594840072216) (lf 86681) (lf 86681)) (node (lf 25473621) (lf 8948810818018348) (lf 25473621) (lf 25473621)) (node (lf 66973415) (lf 31733897264) (lf 66973415) (lf 66973415))) (node (node (lf 19666394950670) (lf 30107562080) (lf 19666394950670) (lf 19666394950670)) (node (lf 8036082504795268) (lf 12805997094940) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 15491736383696) (lf 14591914453038) (lf 15491736383696) (lf 15491736383696)) (node (lf 213273) (lf 19900934156) (lf 213273) (lf 213273)))) (node (node (node (lf 9808654857) (lf 213335) (lf 11289871009812) (lf 9808654857)) (node (lf 14642600491) (lf 7471475738044432) (lf 14642600491) (lf 14642600491)) (node (lf 106063) (lf 7190002638284830) (lf 106063) (lf 106063)) (node (lf 65919723) (lf 8952248670928954) (lf 65919723) (lf 65919723))) (node (node (lf 27821153927) (lf 26210267152) (lf 5992772710976548) (lf 27821153927)) (node (lf 5516420955041973266) (lf 7189177199251480) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 8459670569717904) (lf 7893691427481640) (lf 8459670569717904) (lf 8459670569717904)) (node (lf 15195755057) (lf 14521858017292) (lf 15195755057) (lf 15195755057))) (node (node (lf 14592728181380) (lf 24201982004) (lf 16244131530800) (lf 14592728181380)) (node (lf 8202775085) (lf 17475181277208) (lf 8202775085) (lf 8202775085)) (node (lf 48733) (lf 8458291189422124) (lf 48733) (lf 48733)) (node (lf 17488499299514) (lf 15972903735376) (lf 17488499299514) (lf 17488499299514))) (node (node (lf 5263726380768838660) (lf 7891764060893200) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 10890808841) (lf 24459111452) (lf 10890808841) (lf 10890808841)) (node (lf 118467) (lf 8457055312573492) (lf 118467) (lf 118467)) (node (lf 220447) (lf 5992632050796556) (lf 220447) (lf 220447)))))) (node (node (node (node (node (lf 5639) (lf 207141) (lf 8596275604768780) (lf 5639)) (node (lf 30781295237) (lf 11564209944592) (lf 30781295237) (lf 30781295237)) (node (lf 5912387943877872708) (lf 14593515615260) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 124611) (lf 8458017385254964) (lf 124611) (lf 124611))) (node (node (lf 27022135943) (lf 210267) (lf 11702187873300) (lf 27022135943)) (node (lf 14645746219) (lf 6556819495873552) (lf 14645746219) (lf 14645746219)) (node (lf 6020685853485732878) (lf 8949221255833630) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 62772907) (lf 7895344989902920) (lf 62772907) (lf 62772907))) (node (node (lf 27824823943) (lf 14044985595928) (lf 8596416264948772) (lf 27824823943)) (node (lf 8527424074368146) (lf 11565304664088) (lf 8527424074368146) (lf 8527424074368146)) (node (lf 108227) (lf 7049403930012712) (lf 108227) (lf 108227)) (node (lf 29678161) (lf 19080699918) (lf 29678161) (lf 29678161))) (node (node (lf 40185491) (lf 15417633194038) (lf 16799258171440) (lf 40185491)) (node (lf 16021021) (lf 12803044293660) (lf 16021021) (lf 16021021)) (node (lf 42523) (lf 8458840945240108) (lf 42523) (lf 42523)) (node (lf 59965) (lf 9638996088840) (lf 59965) (lf 59965)))) (node (node (node (lf 6836920372497540) (lf 208177) (lf 16374054811660) (lf 6836920372497540)) (node (lf 8104935922943110) (lf 6414432739015696) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 8177095005538440) (lf 27411912732) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 64346853) (lf 8459666652708916) (lf 64346853) (lf 64346853))) (node (node (lf 11279883) (lf 207209) (lf 43016228) (lf 11279883)) (node (lf 31855037069) (lf 7895337473710096) (lf 31855037069) (lf 31855037069)) (node (lf 13040393805) (lf 13765133242398) (lf 13040393805) (lf 13040393805)) (node (lf 32408705709) (lf 14595940984908) (lf 32408705709) (lf 32408705709))) (node (node (lf 10876099081) (lf 28505319452) (lf 14315683870756) (lf 10876099081)) (node (lf 47539861) (lf 6556683130660888) (lf 47539861) (lf 47539861)) (node (lf 45651) (lf 7472853348814888) (lf 45651) (lf 45651)) (node (lf 124531) (lf 51428932) (lf 124531) (lf 124531))) (node (node (lf 40185493) (lf 14183106911304) (lf 16386402865212) (lf 40185493)) (node (lf 49114799) (lf 14178781253660) (lf 49114799) (lf 49114799)) (node (lf 8811378329097370) (lf 8456642190403630) (lf 8811378329097370) (lf 8811378329097370)) (node (lf 33350241) (lf 31174217736) (lf 33350241) (lf 33350241)))) (node (node (node (lf 43326085) (lf 222127) (lf 32786409486) (lf 43326085)) (node (lf 44387977) (lf 8455813530144784) (lf 44387977) (lf 44387977)) (node (lf 14651005509) (lf 34124394524) (lf 14651005509) (lf 14651005509)) (node (lf 62770855) (lf 7895480012938294) (lf 62770855) (lf 62770855))) (node (node (lf 10346576397) (lf 217465) (lf 31720003626) (lf 10346576397)) (node (lf 14910508559) (lf 11565283686424) (lf 14910508559) (lf 14910508559)) (node (lf 13040390673) (lf 17475986583582) (lf 13040390673) (lf 13040390673)) (node (lf 34288819947) (lf 8459670947676244) (lf 34288819947) (lf 34288819947))) (node (node (lf 75283) (lf 21918969886) (lf 15965226039334) (lf 75283)) (node (lf 93863) (lf 7049676660438040) (lf 93863) (lf 93863)) (node (lf 108231) (lf 8952246255009832) (lf 108231) (lf 108231)) (node (lf 32946890932) (lf 28363487270) (lf 32946890932) (lf 32946890932))) (node (node (lf 8194894349) (lf 27700031566) (lf 8194894349) (lf 8194894349)) (node (lf 5840188786643076100) (lf 12530312829980) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 49759) (lf 8950597792862254) (lf 49759) (lf 49759)) (node (lf 208137) (lf 15961199501320) (lf 208137) (lf 208137)))) (node (node (node (lf 52240007) (lf 215375) (lf 8388193296097294) (lf 52240007)) (node (lf 31590276779) (lf 7259957187075088) (lf 31590276779) (lf 31590276779)) (node (lf 29717011085) (lf 7893140329486366) (lf 29717011085) (lf 29717011085)) (node (lf 32407655081) (lf 7895343110854714) (lf 32407655081) (lf 32407655081))) (node (node (lf 6316368399) (lf 13420736819216) (lf 64022588) (lf 6316368399)) (node (lf 15179472425) (lf 7469964983286808) (lf 15179472425) (lf 15179472425)) (node (lf 32405562061) (lf 7259960408300584) (lf 32405562061) (lf 32405562061)) (node (lf 8460704723606702) (lf 15347295998984) (lf 8460704723606702) (lf 8460704723606702))) (node (node (lf 11422415381) (lf 23396675630) (lf 16378081343530) (lf 11422415381)) (node (lf 16524801587) (lf 14176644799512) (lf 16524801587) (lf 16524801587)) (node (lf 31769177) (lf 12392622745644) (lf 31769177) (lf 31769177)) (node (lf 13237654830239832) (lf 27939086396) (lf 13237654830239832) (lf 13237654830239832))) (node (node (lf 20003) (lf 34124394531) (lf 20003) (lf 20003)) (node (lf 5876288089845695494) (lf 15417347172380) (lf 5876288089845695494) (lf 5876288089845695494)) (node (lf 52837) (lf 16516059815982) (lf 52837) (lf 52837)) (node (lf 211229) (lf 22048425996) (lf 211229) (lf 211229))))) (node (node (node (node (lf 75397) (lf 202023) (lf 6907838048785420) (lf 75397)) (node (lf 8034428933981316) (lf 12801165244432) (lf 8034428933981316) (lf 8034428933981316)) (node (lf 31327621831) (lf 17479744648220) (lf 31327621831) (lf 31327621831)) (node (lf 117349) (lf 8458292263163956) (lf 117349) (lf 117349))) (node (node (lf 22722978441) (lf 207763) (lf 16237689069588) (lf 22722978441)) (node (lf 14642600485) (lf 7471888054907920) (lf 14642600485) (lf 14642600485)) (node (lf 32132931271) (lf 8456777481874462) (lf 32132931271) (lf 32132931271)) (node (lf 121453) (lf 7473269960645704) (lf 121453) (lf 121453))) (node (node (lf 7259957204161670) (lf 16518886776856) (lf 8174478674646052) (lf 7259957204161670)) (node (lf 8201201173) (lf 7189452077160472) (lf 8201201173) (lf 8201201173)) (node (lf 15725791765) (lf 7893828866436136) (lf 15725791765) (lf 15725791765)) (node (lf 15194169905) (lf 38839828) (lf 15194169905) (lf 15194169905))) (node (node (lf 41758355) (lf 26220228662) (lf 8598479728314418) (lf 41758355)) (node (lf 16013853) (lf 14589757504540) (lf 16013853) (lf 16013853)) (node (lf 6237280849675981850) (lf 15416279744556) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 130687) (lf 9776435043336) (lf 130687) (lf 130687)))) (node (node (node (lf 9703941) (lf 220469) (lf 8601223407130636) (lf 9703941)) (node (lf 14103629349) (lf 7258857675439120) (lf 14103629349) (lf 14103629349)) (node (lf 104011) (lf 16520352668700) (lf 104011) (lf 104011)) (node (lf 64342693) (lf 8953347377258548) (lf 64342693) (lf 64342693))) (node (node (lf 44898955) (lf 203117) (lf 31181557796) (lf 44898955)) (node (lf 31720821900) (lf 8458424870280208) (lf 31720821900) (lf 31720821900)) (node (lf 15187877449) (lf 14040011151390) (lf 15187877449) (lf 15187877449)) (node (lf 16524545464492) (lf 8952251086848076) (lf 16524545464492) (lf 16524545464492))) (node (node (lf 9575653213215756) (lf 42790940) (lf 16789594470436) (lf 9575653213215756)) (node (lf 64318117) (lf 7893689279997976) (lf 64318117) (lf 64318117)) (node (lf 42567) (lf 7895340694935592) (lf 42567) (lf 42567)) (node (lf 8813030826419378) (lf 15347303339044) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 14863981684872) (lf 26894725192) (lf 16799526607932) (lf 14863981684872)) (node (lf 66942639) (lf 17477328719900) (lf 66942639) (lf 66942639)) (node (lf 49757) (lf 7471617203530798) (lf 49757) (lf 49757)) (node (lf 31777377) (lf 11288260397064) (lf 31777377) (lf 31777377)))) (node (node (node (lf 51726981) (lf 209221) (lf 8174200843947022) (lf 51726981)) (node (lf 61166245) (lf 6415394811697168) (lf 61166245) (lf 61166245)) (node (lf 5984586550283113540) (lf 6415121812836382) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 119401) (lf 14592988194870) (lf 119401) (lf 119401))) (node (node (lf 27552717451) (lf 211325) (lf 54566960) (lf 27552717451)) (node (lf 45962895) (lf 13764315330584) (lf 45962895) (lf 45962895)) (node (lf 30253883085) (lf 7048716735240232) (lf 30253883085) (lf 30253883085)) (node (lf 32409243343) (lf 8953351672225876) (lf 32409243343) (lf 32409243343))) (node (node (lf 47000211) (lf 15415754145832) (lf 8599302751428646) (lf 47000211)) (node (lf 64843443) (lf 7894101596861464) (lf 64843443) (lf 64843443)) (node (lf 126687) (lf 7048854711065644) (lf 126687) (lf 126687)) (node (lf 126583) (lf 16247770634278) (lf 126583) (lf 126583))) (node (node (lf 9998691925767180) (lf 16521179750484) (lf 9998691925767180) (lf 9998691925767180)) (node (lf 30789702341) (lf 14179586563100) (lf 30789702341) (lf 30789702341)) (node (lf 115423) (lf 14042158635054) (lf 115423) (lf 115423)) (node (lf 211217) (lf 14311925774344) (lf 211217) (lf 211217)))) (node (node (node (lf 70153) (lf 211285) (lf 38821908) (lf 70153)) (node (lf 8245123388097674) (lf 11976547785744) (lf 8245123388097674) (lf 8245123388097674)) (node (lf 31867640461) (lf 6345165384997918) (lf 31867640461) (lf 31867640461)) (node (lf 16524007542952) (lf 8951011720338490) (lf 16524007542952) (lf 16524007542952))) (node (node (lf 6316367367) (lf 13424763366416) (lf 32800565316) (lf 6316367367)) (node (lf 15179469329) (lf 8947708622027800) (lf 15179469329) (lf 15179469329)) (node (lf 30253879953) (lf 8948810281147432) (lf 30253879953) (lf 30253879953)) (node (lf 123505) (lf 29966235656) (lf 123505) (lf 123505))) (node (node (lf 28628560517) (lf 14182431890484) (lf 26324531248) (lf 28628560517)) (node (lf 49112731) (lf 14588961663000) (lf 49112731) (lf 49112731)) (node (lf 31765017) (lf 12530061700140) (lf 31765017) (lf 31765017)) (node (lf 33355379) (lf 31730751548) (lf 33355379) (lf 33355379))) (node (node (lf 85667) (lf 5921439209238544) (lf 85667) (lf 85667)) (node (lf 60661447) (lf 12806265531420) (lf 60661447) (lf 60661447)) (node (lf 118501) (lf 7471618008837172) (lf 118501) (lf 118501)) (node (lf 218397) (lf 23927481356) (lf 218397) (lf 218397))))) (node (node (node (node (lf 75399) (lf 197931) (lf 15961736372236) (lf 75399)) (node (lf 7394315783) (lf 14587878455312) (lf 7394315783) (lf 7394315783)) (node (lf 28104297097) (lf 15420031537180) (lf 28104297097) (lf 28104297097)) (node (lf 27576869) (lf 7895479744502836) (lf 27576869) (lf 27576869))) (node (node (lf 7047339141565572) (lf 220075) (lf 14313536387092) (lf 7047339141565572)) (node (lf 8199096845) (lf 7191375148781584) (lf 8199096845) (lf 8199096845)) (node (lf 32132402831) (lf 7260783699850270) (lf 32132402831) (lf 32132402831)) (node (lf 28625485) (lf 8458844703336520) (lf 28625485) (lf 28625485))) (node (node (lf 74257) (lf 17480959458328) (lf 13491046998052) (lf 74257)) (node (lf 15717393941) (lf 6345164579691544) (lf 15717393941) (lf 15717393941)) (node (lf 32941388501) (lf 7190416297325608) (lf 32941388501) (lf 32941388501)) (node (lf 32409244369) (lf 58543142) (lf 32409244369) (lf 32409244369))) (node (node (lf 78361) (lf 14594750326842) (lf 16244131530812) (lf 78361)) (node (lf 95903) (lf 17475986537500) (lf 95903) (lf 95903)) (node (lf 128733) (lf 17477865631788) (lf 128733) (lf 128733)) (node (lf 66975471) (lf 22047377416) (lf 66975471) (lf 66975471)))) (node (node (node (lf 9710085) (lf 219447) (lf 22854259726) (lf 9710085)) (node (lf 6587435529) (lf 8947707548285968) (lf 6587435529) (lf 6587435529)) (node (lf 61709003) (lf 16521157978140) (lf 61709003) (lf 61709003)) (node (lf 29151847) (lf 12806281786422) (lf 29151847) (lf 29151847))) (node (node (lf 53288587) (lf 205711) (lf 43546662) (lf 53288587)) (node (lf 6589011471) (lf 8951418400057360) (lf 6589011471) (lf 6589011471)) (node (lf 15187877393) (lf 8458839066191902) (lf 15187877393) (lf 15187877393)) (node (lf 17075330639) (lf 7895895551027278) (lf 17075330639) (lf 17075330639))) (node (node (lf 28089589389) (lf 13425303909406) (lf 22295896102) (lf 28089589389)) (node (lf 93751) (lf 6556820569615384) (lf 93751) (lf 93751)) (node (lf 36375) (lf 7473265665678376) (lf 36375) (lf 36375)) (node (lf 31779413) (lf 28362962980) (lf 31779413) (lf 31779413))) (node (node (lf 8140307) (lf 16520106008652) (lf 8601373194116200) (lf 8140307)) (node (lf 17479759387806) (lf 13766999693340) (lf 17479759387806) (lf 17479759387806)) (node (lf 24422941) (lf 8949360842271790) (lf 24422941) (lf 24422941)) (node (lf 206083) (lf 11425699351560) (lf 206083) (lf 206083)))) (node (node (node (lf 18616839) (lf 213321) (lf 16786641674254) (lf 18616839)) (node (lf 87595) (lf 8456088408053776) (lf 87595) (lf 87595)) (node (lf 5984586550283110412) (lf 7470652983365662) (lf 5984586550283110412) (lf 5984586550283110412)) (node (lf 15194165801) (lf 8952248134058038) (lf 15194165801) (lf 15194165801))) (node (node (lf 27560057477) (lf 219517) (lf 64022576) (lf 27560057477)) (node (lf 62742183) (lf 15413589063704) (lf 62742183) (lf 62742183)) (node (lf 32401366729) (lf 8456091629279272) (lf 32401366729) (lf 32401366729)) (node (lf 32409231023) (lf 17484844953696) (lf 32409231023) (lf 32409231023))) (node (node (lf 76309) (lf 26216558632) (lf 15965762904106) (lf 76309)) (node (lf 93849) (lf 7472851201331224) (lf 93849) (lf 93849)) (node (lf 126615) (lf 7893279647489068) (lf 126615) (lf 126615)) (node (lf 33353271) (lf 55343152) (lf 33353271) (lf 33353271))) (node (node (lf 10069194215795726) (lf 28505337940) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 28642216581) (lf 23385365532) (lf 28642216581) (lf 28642216581)) (node (lf 115297) (lf 8951010109725742) (lf 115297) (lf 115297)) (node (lf 198933) (lf 16785836374024) (lf 198933) (lf 198933)))) (node (node (node (lf 5509489161) (lf 218453) (lf 27956125716) (lf 5509489161)) (node (lf 6588487205) (lf 7049263269832720) (lf 6588487205) (lf 6588487205)) (node (lf 8318658068976780) (lf 11978426833950) (lf 8318658068976780) (lf 8318658068976780)) (node (lf 28628523) (lf 8951424037201978) (lf 28628523) (lf 28628523))) (node (node (lf 27821153931) (lf 14182422453264) (lf 32004693096) (lf 27821153931)) (node (lf 10703752284622864) (lf 6415121007530008) (lf 10703752284622864) (lf 10703752284622864)) (node (lf 7895689420968080) (lf 7190003980462120) (lf 7895689420968080) (lf 7895689420968080)) (node (lf 15195757105) (lf 9776977943564) (lf 15195757105) (lf 15195757105))) (node (node (lf 14588969297028) (lf 15417347180084) (lf 31972685872) (lf 14588969297028)) (node (lf 25145726619) (lf 8952244107526168) (lf 25145726619) (lf 25145726619)) (node (lf 59093705) (lf 8458016311513132) (lf 59093705) (lf 59093705)) (node (lf 66975419) (lf 32804497468) (lf 66975419) (lf 66975419))) (node (node (lf 7125357093) (lf 6554757911556112) (lf 7125357093) (lf 7125357093)) (node (lf 10890808901) (lf 14592978742300) (lf 10890808901) (lf 10890808901)) (node (lf 117411) (lf 7190417907938356) (lf 117411) (lf 117411)) (node (lf 215327) (lf 31175266316) (lf 215327) (lf 215327))))) (node (node (node (node (lf 83595) (lf 219437) (lf 13487825778700) (lf 83595)) (node (lf 6415535501558918) (lf 17474107488272) (lf 6415535501558918) (lf 6415535501558918)) (node (lf 31327621769) (lf 14183613110300) (lf 31327621769) (lf 31327621769)) (node (lf 62247653) (lf 7895892061366324) (lf 62247653) (lf 62247653))) (node (node (lf 7048439728771716) (lf 209251) (lf 8598475701782548) (lf 7048439728771716)) (node (lf 5408123594653062156) (lf 8458012553416720) (lf 5408123594653062156) (lf 5408123594653062156)) (node (lf 8389164252630158) (lf 12803060560926) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 32408721069) (lf 8953350061613128) (lf 32408721069) (lf 32408721069))) (node (node (lf 6581132809) (lf 26894700572) (lf 16789594464292) (lf 6581132809)) (node (lf 15717386773) (lf 8456226920750104) (lf 15717386773) (lf 15717386773)) (node (lf 7755433910044820) (lf 8457053701960744) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 16593399697616) (lf 42556) (lf 16593399697616) (lf 16593399697616))) (node (node (lf 9857674860046344) (lf 25007288378) (lf 16245742149692) (lf 9857674860046344)) (node (lf 130743) (lf 12529507520540) (lf 130743) (lf 130743)) (node (lf 114331) (lf 7190004785768494) (lf 114331) (lf 114331)) (node (lf 65137) (lf 23926432776) (lf 65137) (lf 65137)))) (node (node (node (lf 39129733) (lf 219451) (lf 27954552846) (lf 39129733)) (node (lf 10421727417093128) (lf 6415119933788176) (lf 10421727417093128) (lf 10421727417093128)) (node (lf 8247326714725514) (lf 30096277532) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 64869095) (lf 7895342573983798) (lf 64869095) (lf 64869095))) (node (node (lf 72205) (lf 211321) (lf 32792700966) (lf 72205)) (node (lf 14911036943) (lf 16512033284112) (lf 14911036943) (lf 14911036943)) (node (lf 15192072781) (lf 15414400696350) (lf 15192072781) (lf 15192072781)) (node (lf 17074789935) (lf 15420843147342) (lf 17074789935) (lf 17074789935))) (node (node (lf 14313150027912) (lf 14594742986782) (lf 12254362756134) (lf 14313150027912)) (node (lf 21318889917462) (lf 7893826718952472) (lf 21318889917462) (lf 21318889917462)) (node (lf 114393) (lf 14591109146664) (lf 114393) (lf 114393)) (node (lf 32947153589) (lf 16797525927972) (lf 32947153589) (lf 32947153589))) (node (node (lf 49102491) (lf 14596229081166) (lf 49102491) (lf 49102491)) (node (lf 104131) (lf 15416273426460) (lf 104131) (lf 104131)) (node (lf 59095765) (lf 7894104549651502) (lf 59095765) (lf 59095765)) (node (lf 222127) (lf 8596412506852360) (lf 222127) (lf 222127)))) (node (node (node (lf 43848327) (lf 212301) (lf 15962004813838) (lf 43848327)) (node (lf 25144679083) (lf 6415532250651664) (lf 25144679083) (lf 25144679083)) (node (lf 31863445133) (lf 8948396622106654) (lf 31863445133) (lf 31863445133)) (node (lf 32407670473) (lf 7472855764734010) (lf 32407670473) (lf 32407670473))) (node (node (lf 14041896524426) (lf 215423) (lf 54566972) (lf 14041896524426)) (node (lf 6589012521) (lf 5921852599843864) (lf 6589012521) (lf 6589012521)) (node (lf 32401366673) (lf 6415535471877160) (lf 32401366673) (lf 32401366673)) (node (lf 34288291503) (lf 35694088) (lf 34288291503) (lf 34288291503))) (node (node (lf 7121154581) (lf 26217607212) (lf 13491852310570) (lf 7121154581)) (node (lf 24474898584) (lf 8458288505067544) (lf 24474898584) (lf 24474898584)) (node (lf 23374409) (lf 7049267027929132) (lf 23374409) (lf 23374409)) (node (lf 66973367) (lf 32807643184) (lf 66973367) (lf 66973367))) (node (node (lf 41760399) (lf 30115950688) (lf 41760399) (lf 41760399)) (node (lf 8036632260609156) (lf 13768073439260) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 15491736383696) (lf 8951422426589230) (lf 15491736383696) (lf 15491736383696)) (node (lf 214297) (lf 5991532539160588) (lf 214297) (lf 214297)))) (node (node (node (lf 4757210232804084740) (lf 214359) (lf 6274108103346196) (lf 4757210232804084740)) (node (lf 8199099941) (lf 7893688206256144) (lf 8199099941) (lf 8199099941)) (node (lf 10892383759) (lf 7471477617092638) (lf 10892383759) (lf 10892383759)) (node (lf 62248651) (lf 16517670428730) (lf 62248651) (lf 62248651))) (node (node (lf 23529857679) (lf 17480957361168) (lf 11429457447972) (lf 23529857679)) (node (lf 32664021683) (lf 7259545943953432) (lf 32664021683) (lf 32664021683)) (node (lf 8459670569193616) (lf 8456641385097256) (lf 8459670569193616) (lf 8459670569193616)) (node (lf 29679153) (lf 15346760174604) (lf 29679153) (lf 29679153))) (node (node (lf 77335) (lf 24190682676) (lf 16793889441840) (lf 77335)) (node (lf 8202775069) (lf 11566088993820) (lf 8202775069) (lf 8202775069)) (node (lf 47691) (lf 14041890199596) (lf 47691) (lf 47691)) (node (lf 63085) (lf 16795500062288) (lf 63085) (lf 63085))) (node (node (lf 24338846373) (lf 8454714018508816) (lf 24338846373) (lf 24338846373)) (node (lf 14114132549) (lf 17479207775260) (lf 14114132549) (lf 14114132549)) (node (lf 118435) (lf 12806013350964) (lf 118435) (lf 118435)) (node (lf 198949) (lf 11288797267980) (lf 198949) (lf 198949)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x66dcb9e66d659f3298d2287a659b2498221959cb9e95965978f29181964c112041804d963c376961658b3b6a58719ea5831b4a57f419907b469907995eca021e18a21418d1b641859b72bc8bc166bc7ca43dd1b643d8a75668ceb23ae8c19667cb9e2768aee2ee599747090d345d90d1624c0f20d054735cc999666c99b6624830a51ca56a66a8af22b895e295b99a5557c2c20ce547395a99aa4a6cb9e5cc99b24a68f522f08bca66b8b7e2e089e627699a666881be51c999e39b81861e19ff65579fe595dc1867fc638f3a9a38d95cc30695bcb6e0b08e6e93865672798bc566de5661d299b595acf5666c65673ce99b18e5c5f68e565633298d228d2655f357a1a5956ca122d3655726f893d954cb822738bb9953c2be1c68399952c0f20cd61d31e1a1d1951cc4a10565432b2898e2ec648b282a4893fed08e3fe4bbf2e089d22ef506b462906994fd12a3efd18a3ef653b39ea4e194dca763ed91b643d65073698931940cb8e0dd8bb244891b60c0a5013f9e5063f965333ba8ee6306652f02282ea94ac03a07065272848ee6397458b162a2ed290ca0a2e18a41948ca0a2904a3b1e68a39947ca0a28e651b0a78601945c39a944cfd23ee4dbf0d9830293383b104fe39a0ce413b04e801604f4db736d8dbe306650f0b0a4db280a4d93a5cc423a5650b3638d9a306650746d9121940cfe60ec64e32b18a029385073423907193fcd0213751b346d91b193ec2320e564f70dd8eda2e6830a17d86d241e91a63fa83b193cc7d221551a346991a193bc5f619064eb06180f27c2481b206a4e743890af46990ad439d18a43964e328a833a937d0e24698fb9936ca2a439918a3f58399935cc7a3cd64d307482613fdd12e3fd4fd34698fd1933c39a932cfe646d8fcd359cb9e35964c72b48bb10fdc0760fd64c32e1879a28f63eb057859a8fa501704090164658f8192fcc963248ab192ecd0e37264b73098ec632d644b0f78c9691264b302281c192bc6623a24fc744b8fc592ac15e06c4a373168a35929cc3e33564a33108cd5927c4ea355649b340815e15284e1906e41a40064973138d61915c1722d341c70f9a45506fc1be00681c5924cc5a3a264873d199dd40cccf2162814e12e4bd302c85820f28bd210d8bce2f583f2921a48d2f4c3ca405901a465919a3ff90320fc8bd2923c14e16084b9922cb7e290648740b8ffd920c01608546530f986523968609426d11e426647f30f8d5191ee4123ff64772f98c023586473070a46f22f88de2d3646b02282e9919c7da01364631dc8a1e1e4645f0f98bf2300844e00b8611916d00290685e1915c02a00e844e2fd8611914c29e0bd644f2b98ab1912c0d61124d0b0268d09452d17a452438733d8d550e0c3860e0804d3e5d19a3e5644740d8f668db64431cf8dc93d8cf62004643f16580ca1378bf2113643b3158d5590dc3c208564333448b4d90bd17a4574fcb42185e91f0c77623687c13dfcf7e3f2642b1dd87c1909c0d62ac642331e8cd5907c0ca111641b4669045905c43e110802a2fc84e5458cc5e0f6865e1054f773dd9161904d196405640f0f6809e318841d407c8824558d3528dca363a64f673d9901d44fd03a2f68f7644f640b178908740591964104723466903112dc38e052850a1c884b640b9085901c7760278c621ee64031dd809e31887bd40bd19640b48f73408d5923ac8f62ca88e98ffcf9a8fed17a42563f70f6809e31884198fcd15e401d17a40163ef345817613863eb34384dd359cb7e2b88bbd357cd5e2f88d658dbc3d202c858210d5d473e79d2346d8fe5742cc46334555f31687b154cc3ba089ca763fb918a43f4223088802a089552f54c9d4654b8976252955d54cdd0a54b953e2549531742dd0a74489567485d0b261896e742636b8daa36d8dcd50639e9569751c99225e8962751636b8dc8de68da636f8dca36d552d50659980f2704552f5529552257952d8f9c0aa31c84358f8d9b232b9af18dcce0237ca371652c16a34084e5338cce2629994e32a99498f7d17642d58b72e78aee2778bbd338cce262e8ca662d4ce332b8cb26614cdf3388bde33763db2e78a0a2b88ab17d9c4661159f658f5cb9e267886a24d63b32e8a3b18f4c3ce0f283d287e63cf3438dcd3bdcef63bc8c19216c7d61f6844d213c85a2a0884d342c77628d8c5a1f04d073428d062d363cb46990e18f1cb6e28983968f0d0e64628fd58efcb620e58bb28eecfd246991258edcd2272950d721888a13cacba62ac8f2a2d34f7b3de90d58ebcaee2e789aa8eb8b2a2ee499b2e887d221a899a24d63b31f4893d8ebc7d22e789aa24d63ab2e789c22e08bb98e9c86a23863a31ae98b9375cd0e1394dd33758bf2374639f0d0a39b3f991b63ed63970da86fe1b445b316c844d8e4cc42334638f17d86798e2c3060b1833d37dd3024be8c192becdf637aa349294ca022948afa28a63870c283b1058c15a0588b4d8e0cc0a2f88096108637f0a786098dec3ca0fd637702281b5) (ReplayFast.packedGroup 6 0xeb66e30dda3859b7c7d227d51a72b891a59b6caee2768bc99b5c79a46d481b1e18b662068a259b4c0921ee66cf3efa695205c7ca07488169a566cb9418a29205d0b220566c72bb8bc19b0cb6a0b18e7a28a66bf229a6bb4308fd99adc3022c5c1d22c566b304ba6af00b82e99aad0d23fc66a702281b1364c87636489319a8cd3644691459a7c03a0ba669b2fd8e85939e4e628866973fb90ce2c566936688f35341cd0624a887d9a3c872239668b0c183419a1c7ca242668302187b599fc156070667b0c083660eb66774489d220eb667393283ad665d996241666f1e18a26227a66b43090e9999c42612a66272d987869898a25998cc5a1ee665f3478f1984ec78684e4e9b21a89313a3ce9a2f98e8d955e37a90685ed1b3c6ce422555f2dd82c2557654f31187b9950cde2241650f2b782c2664a50793783353ebc15e0704f633d88fad940c09e3188421936c862241648f2d8a65990fc09a1ee555f1e18a2643c8f7e557641722c8b4d8f9c30655763c72dba65a44aa3bf3ef955d8e2cd1e38e5f6731187b146dc7d221151a72df8bc1466c07e0218a3d0c9c326465c0c22ac4b172e48b15462cb6e9364dbf2e68dbd12dcb6e94343d30f484b5461ca028f1517b2e3a3bd45dceae95a51732b4a50145bcb7a95351672b1a389456c9ae94151532e8a55544ecb8e95043f730e83f544dc3e2905512f0f8a43d447c3ce923508f1189f6517ec46a8f943b72e683b516cc3de16c43d70f585f910dc3ce10d44bb0f484b91e3c7721e347931dc87911e2c7721e247971dc87950fcc3ca0fc490b2e4890928aca0228a4a232808a210ebcb9a0eb43bb2e683b93c9cb963c949172e48915244cb9224449072e48905243cb9224343fb0f283f9420d08e420505f423905d441d12e44150a344b90a13ead12e3ea4fdf44b8fdd3e1d17a3e1510b4669109424d19a42450034669001446d19a456415345d8151430d1764304fa745d8fa540ad17640a50a746290a5440d18a46150ff46990fd42fd1a642f508b46d910141dd1b641d4f734228f71445d08a45c51134229151427d08a4274f8b4478f893ecd16e3ec4bdb4658bd91f3d1961f34f634658f61443d1964594bdb44d8bd9442d13a2f64b1f4458b1d441d11a2c751034438b1d43fd1122c74a774408a7543ed10a29d50a743f8a75428d10629d4f9343e8a751f3d0a21f34f7342987cd054cf9205440133dc80113dacf6a00443b32e683b1996cad22eccb8e2ec468b0a8868a1824a3b2b98b8628e64d72e9a4d52efcb9e2ef65f72bda5f5946c3e694650330f49031907c3de90763eb0f8a3e9652c3e2652485b0f78859375c3e237544230f68421107c3da10747b31dd87b11efc7761ef4e5f2848e5d0aaca160aa44170f68415106c3da10644130f68411112c3de112444f0f7844d135c3e21354bc72e78bc52f0cb9e2f04bbb2e78bb9111c3de11144430f7844110fc3de10f4a4b2828a4928fca0a28f4a472828a4521fc77e21f47b71dd87b5995c15a8dd47bb1dd87b924dcba224d4bcb2e78bc91f9c77a1f944e70f884e5136c3e213644e30f884e1137c3e2137493b2e8893924ccba224c493f2e8893d250cba22504f372e98f35183c3e618346130f98611182c3e618246030f98601181c3e6181637f0f9a37d0f1cbaa0f165273aca525926c3e292663ef0f8a3ed8eacaee8ea66530c3835d993c2068f54b170eb8b16242653f0c1a4c72b48b8e0d0a53e931664b21a88ed991c07a04a66433108e8698fcbf6335663b0c1867d935ceba935663731f8cd998cdf0e804846a811662f41e8fe990bc306938509734da42e425662b2de836a1c3839942dd0b645d8fc20cc50e343891a63ee8331986ce7a98665532e7a55142bc7ca435881242b90bd989e4e620366232b78e6e664a61f9658ecd664cade2de9991986cb7a1c6a4d9985e5160cc661321aa60f2e0899e238660b2e683020ec65470f6a545981c42a89b6603208813997fc9a623850b346290b13f8d08e3f865fb03e94a197dc312048835d97ccfd63ef833197bcee28e565eb0619fe9979c1a60134a272808a25978c1860e765df0b0a4e16bbccaa32c9aed976c7ca20564db0b3a4d9975c2ce0e650533fb906a19f4f6f41480124478f6d974c3020ce65cf04889e20a165cb03b83418e1cb9a8e165071f4a505971caf6048828a0a181560708092022884a970caaa0d750ef44b90ed431d1b643165bf01f812996ec0ee03d961993fc07a06c43470f8a4fd0ccc346296833196dca022b082ce39d8b6e28a4a3b2828a3996cc186255825d930ca0a93065a732c8ad603d87ca2588815557cac6557656b10a867d66cc9ae8ec59ab0b08399669cb7a0afa54e666e5120ce599328082c296957330da86fe0af8399578c86a2d354730b38b6e39da4d94a6d73295a999a51c86a666486fe1ab95e20da99aa66c929a9688ae266965af2db82c20c0a4e195ac72651c59ab95a99a996aca02969ce6e28a65a32de8ade39ba50d)) (q (ReplayFast.packedGroup 6 0x3918da69c368071d2a70f3ce95b966bc6ba2418f5256c49079c399ae2418f5261b570b0c183025c264e39b18b529384ea33a98ea25ff670fa01a70e241874aa34cf523ce9d9da33c3662b7830266968079c3964a2418adea01a8cb0c0836666968073d4996d9f9c2be9cd670f5928e760afa8961ac8e8e9cd5eff3ce95833d49581558cb962e49561433c2be596490759289060afa8961ac90ce5965ef784f9f668515e1f0c182be9f59e1e94d50cf39c9649241d64a1ac86aa66b97ee9f98b2a2cb8e8e39ca6da60a89061f187ca61589b69c349070c18ea69b6982aa2d98422b79ef650b89e62f28a822a1a70e6158b9225288627bf90a63ce90ce61d890635a8f357bde6daa2d98427bd985626d8bca2a0a70f3ce893236998757bdd82a03c897a218a70e4339ef6242670f2b7a70d9f9e6da60aa8b66108ade2f1a5667b1894650b985603c87ca2189ef624290ce9c3cfbe9a25ef707581d25e887425c759af59282c639d97c3a2586b2596ce8e83d564b1ae86b21aa965a2808ac29f9a6daa2d964a5f097b656497be2d987863a983063a38e6e28890de8f291823b38f3a32797daa329ef643d87ca1fda8065f1564b596a8961ac964a0b08e8e9c356572e499ad592d65a2dba7e6a2da6da2b086ba1ac86aa59296523a996561e18e8e39b8a228f291823b38c9e3ce966a877a8cb1eda4061ec801602184aa2f78c521138daa38e68b72e0a8099f9d65aa2586ba1ac8e8e705a7e6a2d68c783c84a67c968bf3a9a6219f9c2c29c3ce6e83d661f2bb9c2b2778bc9705cf525f45c072b0a61e28a5bdf2db8306977565b1ac965a6fc87329f957cb0d9a609596c6b21ae965a5f286aa6f7a8be3ef8f52710870e377a6da701a8ba53ea5662798b2e2e08bca7058a863cea70e70a894a86f68bf1ac86ba59697ca3fb836aa2fa7e5a30c9d22f168bf1d2a60a63f68bb2b780f29a268b73d496618e3c30a8e368b341b87ca42868af3d49bf9a2ac87e2d368a73fd906da28c1e2a27e7b60eb48af2d9878622b689b839861a83568971ae86b20bc68933d59919a23cb6a938413f0c2813e8e1680f28a8643a038641a22d0063e6688333389e2213601739c8e6e70f5ffb3ce8f5673e45037fea882140a2a214ba015a20c4ee1468516806450313f85028095ffb7fea22a7ff850a8845ffba209ffa148a215a21c4ee14785168b2450713f85068ba688313d84f280042970a583298ade2f280d850a8ad687f025a87b317842171adc723d19c69a1ddb4e6fe84b26b2685b2b3a859a1cc30204fa609a1bc09a90a686b0818285a19c0f293168633ab9685a17c30a0c195d9a16cac22b796d5a15cb6628a685320d881e2ac68173208c7e2ac481b25d881986dd6de2b49d917b0e1b67b08622a05684b315a849a13d07243c684b15384219c3dc4a9c39c41a11e8463d78f4a71768477138f46715681b0c1833986de1cea06a1b5a10c786289683f3a88ea6728683b3a88ea65a268373a88ea672b6833074a7e1a0bdd923ce9d95a0ac01a137682743991aa3c668230c09921a07c7869d4681b186a165a05c6368545ec37b0a1b17b1c9b62f15ec318aa15579ade6a7bc9e7218a9ec179ae8167b1863679a6817188861a79f68131528345a03d0ee416680b2738bc593bc70293b680726da361a00ce6e6fa67ff5b7a7fb3ce96e19fdd6aa3ce96a59fcc30695fc5f63aba5ee95f86791c8c72241163e7599a3e66fa67ef0daa7eb2de870e0e767e77118f3a71267e37ec9f16092a0719f7c7d226b88559f6cace45e67a79e988459f5c2be0ce42fb3f9a7950bcc2fa00782f197ec0ee97e653b0c1a5399f4c9d609f67cf8e6a6e19b2c01a04b64fb0c083662b182c22dba6ca28a90de43c9d223f8a4fa0eb67cb2afa66d9f1cf0e94567879e18fcd9f0c08e06c67bf05a804d44bc16a44b643b340a4399eec9b636b8e459ede6aa24467b32ca8bb99ebcfbe0cd67ab05784dd9e9c08690a67a31df8b4d6cbd77e3d597856c8db2e6c8679f3178e856c8db223ce9b1d6cbcf563d09b2d9e6c86a45667972d58bb19e4cda624c678f748912244e678b1e1a3259e1dd229b8678307383b99dfe5323cd677b0dd83b53dcc08e10840133dc80119ddcc4e33d8c199dcc1d2096676f07483ad9dac376982653f03ba53d9d9d09e4044db336e8db2306676331487b99d7cea63b367473cd8d6a9d189119d6c3668e167570d983b11f9c7e62ac666b074a68522bca2299a88ad9d4cb66435a66a288674f42290b99d2ceda42267474368ffa0ed67433a3a73f39ea73b0b3a7371c6a1359cccfce74890c629bca6e0eb672f96c8dee229672b310a3929c9cbf63a2672331687b19c7cac29864e573958e899c6c1d281f671705581b19c4c3660e663cf169a3cd9c3cda63cd670b21890899c1c0921ed67030248c5a1ef66ff1f2a4d99bec7be31488ed16cc0ca16c4b171f28b158e9c9a28e966f73f98bb19bccc6290a66ef28aa3ca9bad1262ec4a6f29b89099b9c1e2) (ReplayFast.packedGroup 6 0xce867a64082ae17c81f20f083be0aa804d1fee19678c9e3620287fa4289192792cf0e3b3553378c9e360c18ea62b780de12981269a2a1a27028fb61fd90f534ac4de3438d0239047ef045805200685661ac86ba59786aa6f883067148ea62b789062868452a4081a602381a20249c1a6b18d2a0a181ca81985c6713a0e2702a07a2529c2e08087ee6409e4e7d19e4a1fe95311fbc3063a98ade20087ee9a29dc276fa53581ee15a14784ee878a81286260677cea19e853a19a2008c3a1e4a7660fe4d2b0689ac60699c1a024808e045801a005826ea43a0662789c4e34a85c695760676b1856670289ea81984aa1138c8e8208bf2137a07a8219f3a201a19981edf16201a079821c56e15fa191820e082868857e87b60671248e3238ba912a45a066147a085a45c57e85ec57685e691381ca16a163a1a9a43dac67069c5226c89be7029c4e3298d2a171a1a68688c3e3568bf233469030068016159827a0a2a90208a89bea42cf5271369071d29c55a40c74aa3fcf3a7155997022809228f51c335f87ca21899963c941e70c192f24ba81ca07c820207983c20ef9c2e0138d7e3c991be4708fbe41a90d219e85f20aa82ae0cf80de0a28946a3f891221887ca70689ca70268ff251890e2428d721f29c4e2789c09a3ecd7e26f9c2da26c2861298e45a12d1ba46f907a41a86d619f856a160a0a9977c36a3b8817e4bc92ea05581f208083c20ef804e70b8d7e3c991ba3f4907a1b486d617c84b20aa9ac60ab81aa0e88b76706653b30f84a98f1c1ea07d804d294c08ea12490729489061aca3c694e9c5270f86aa6f88b6a39b830697797cda25c15608763c729486b23d5a3c68f9cf4271863c794e86b229486aa3d59bea0c19c468f9a3c65f563e729486b23d5a3e6541a7969e6cf5a716679725186b24be93029e59c12256897270d9c22369886a39189323308cca2a9a77d9e5c9461ac81268388ccea208e4a70d894e70888da0a263e72e98f5629486b28f98996263898225a9c5a7049c229e69c358f9e53a1ac8a523d59c461aa8ad29e5912a3ef86ba8f997d5a19c98ea19688326b8da63916667444901194ec6b229489061ae96663d5965d3e0ca8a2aa88511f3c7ce3e0810186cc7e207e8935854c3063ef906a0d0867e037a665838c126a2057c35f0a89a189861e85557c3838a1b218ca151294ca523d5a895294d7c2294987193dc70293d4a531ae97c256d86aa5fe8a52a258b5694e68f73d096f9a3cc5f664f68975f08906a25987da3be7661e368eb2788289a39cf3a62068e30c2a38e0dd906e3fd83ada25d7c224186ba56b97c224186aa61a8e765b483065fc684f96da84e8e357c3a2597c21ae8a521c6a0e5a36ce7696d82ce1bf85f619068c732e8102a23cf8a45364e33ce9cad666c2be2d8999a5cc57c324186ba5f09ef61aca8961c6a4e1a08c92627d680b057a7c701e81b599bc86224364e30af8e8e39ca1357bdcf565b55e1f0d9a71d66be38ea29a6e15b4c2c6a2355a73ce97d9459cf465f650cf3ce96693eec306a084a5329498722bfc2c656d4a530af82ce5b749071aa86b21aea89624195a643398725f597fa39e98725f582c62b18a5250ea8c2987984e60d8b66a1590de43c90c63df91662bf8fba25189e626ea626621a5426184fbb66b8e8e7bd4aff98798361f287fa7879861294c30661c97d60b18ac6280a4e260d80f20cf8fb63ee8f7e431a3ca2948a2aa158b522bf984e2f1894626798621f290fa2428eae07496d1938d8725f582c693856d3623965b1d29729433c6b21aea89624195a65b490ce0b096597bdc7862029ef5950c976218a54299b50cf5b486b21aea89624190ce5695e1f26e99ad433d0ce71156d31ac86baa25890656996d271182be7878b828eaa80aa309d32766956a03ca8c6386a0dd787c6aa1ac86baa25890656996d2727830671182be7538b76787956a061a0dea3683660e58fce3f59d223ef83ae08f8331787cb76a3882be26e89de75d9d321f28ada7879da21d2a7c665c5e1f75d8b923ab9e1da38c3060af8bca2ada7c6a36d9721d2872e768a57e73a56d31aa86b21aea89624195a62db8ac60b096d20c18e7a9f1990a1d2a8da71868c32e0a8c1a36cac63cf9c5a9b6a8b6704955e70867c70d9a7c697456d339e9be9592c2c22b1836604f55a75b7966639e95b659996de0b39659241c6b23a395a659286aa1ae89065b4a8da39da8969ce68df1e1a13d9d4c786061a751a36d69a59e86fe0da8edaa36a80717da5828e356d324186ba5b4a806a36d5ce1d2a7fd5b4d6d224186baa018f525b668d726e8bc5a01d5a659297c30b38e725f056d35698906592a8961ae86b21aa8f3a1cc96d1850cac22b596ad5b4e83a9b68b9a5a296e25ae830a2808ac239d8b6e0b3a5b670190de43d87ca1fd96d226d99af3a3a141569c90659286ba1aa95aa5658a022b08e763a999ae9b6a8b656795a22d9878628890de8f291823b38c9ea01958a2e6830a43d87ca56989b6))) (q (q (ReplayFast.packedGroup 6 0x32c8ecd9bacaea04482de0d766d7809a22a14da2e9982c4da139815e15861f70218c4620c87b987bcd0231585463564e0b87da1aa382a1ed977c54202381c14c5d39e4c5921e6f792594a9cf5e4a9655f60c8caa5d15f6f5d58ca65d15f5b67f8ca667a553354c8472119847a7d6553354c84761179f6d54cd5327d7648388f852e80d62af92081b5887e21e8b1a25213ba2e5887e2ae13c851688762af88d84fe8ab63e3343a7a980be02e894a046146a2e580be3e280b851680163e314b852288d5b9b53681866e65aef4a69aee8f89b2594dc07e04d64c7006803a0bb64c3005802e0bb6193117846688a6153389a4a5821c03200d99a1820cc56106607b2aea6ed819c59a11042fb2ae82f9793c99e2ee5e4b3178415666ce766665e37023841178cc9061af5c1b02b86bd702c236094a6f60eb5b672b091896d8e3ba0e75ac73f4a6e9666e5b60b390f24178645597cd0e136553311aa1fd51cd90aa3c99214bfdc5273d85f672a52f70c192ef2b499994b9c03a0bd51cb0b39c0546cc16266581b1464db663d79b613f0cac251c4f7b39d9c053dacc5610545b32dd818e0e843a732385b10e4c3922c183a53b7cc7e3b04b0b3c7a83aa1840e321184a621240af038842e02b86b22c28b133d599092c2cb0a1ac842e02b874a8f94b0b10b8f5602b49973d59be9262c09225fc15606d491305781b5216ce4a2498e390dcc096292436f025809e28f433b2fe8c06373413f2f88dcd038c42e02b8f5603840eb1c7839d038c42e02b86b21ae96661aa9bea24180ea04f82ae9829d224488372038833a71640e3038842e02b86b21ae966603aa60a74891220db837392397d50dbe7968f9433b262897e7048152708413f2b4813d03ac6b20d997d5038c42e02b86b21ae96662b486aa0ea8fba4bd92fe6fa89062869506244885a2658b0a8e18b060dc836e2eca4c644a80ea0388fbe3da833a3ec82d52c2cae62b48fee7488fbe448833a99682ae2d6a4c270849975998ad2552a4c60d08b0619e8fb5244c9462608996263896a7089c5a7049c363338ae69b5485b10b86ba0d980ae2d886b25998ad21aa9bea1fdcbb2448867b748a38514fcff24348fee2e681d21f290a62c2890910bd1a624144271768d2614f43bb3138e89079c4be15540af1ac80ae6d29c521d1a8fd02bc6b21ae965e1aa9be20c19c523a98ade24180ae53f87f67028ae610985d27138cce0ee8fb60ce83420ab80de079a7de70b43bb748906246ca78219f990215e83b9079c1d62b9a4c210b9c1a218867a471906e19f857a07990da3fea78264083bb1d2872e71583ba3c9467b0758ff63dea782243990235fa905109c9061ac87f67028ae602b94fe15986ba59786aa6f883067148ea6109867e85a906e124848e2168ff63ea88529e0879a6408912706442786589061ac87f67028ae602b86ba59786aa6f883067148ea62b7867a45f8f9e3ed833a0d082ae037a4c270684263279e49109d4fe159842686a891264081ce81c82221f4892621549131d2a8469f79c2e075a5b25f34427868856635a8df21618426713a1829f78e3a088872e652467b86586b21fd9c0a02b94fe15986ba59786aa6f883067148ea6748906246ca78219e99021d2872e715a8466fd83ba33386c63c9a18235a84266528e391fdc6b202b94fe1ae965e1aa9be20c19c523a98ade03ca68a3ed8fc2748906246c8fa69e0867e640874a1cb9c560ee8b963c9857a1639e327ce826243d84a61fda1a121ec9fa05489f51fecd4e15747ef1c39bf51f3c87a01341e7244890e1f28862079442f2558962079dc1a70281532b9a4c102bc0ae1ac86ba59786aa6f883067148ea605499020799c561cc9bf69b883763fa8fee41e906a19f83ba10b8433865856a1b5442f1c397cd0eeceda6fd41e76409be23b58f1e0ee91c63fda75a5f3415302b89461fb86b21ae965e1aa9be20c19c523a98ade1d2872e7159bf63b88152079842e09e97ce0eea84a1c19ac606a9c1aa1189e226f9c0a4709c2d109c42635a857aa4443bb7158ea60ee442f7158ea62b7849a129a15246f83bba11a8fa3c941e709b81e502bc7ee1ac86ba59786aa6f89c523a98ade02b99021d2872e7159bf63b883ba079872e6fd874a71597ce1c3a5dd0eedc563a98ade0a1849a129a15246fa8463c98d6aa2641530da97cd02bc0ae1ac9c521aa9be23a986ba5978ade054828612684a68548fee5f297cd054dbe20c18ea62b792ee4b981ca0ee8fea3fb8ff23fe8fbe41a91ca0ce834219f867a01680de10b857a15a82920a2817e10c86c21cc9c563c98b1a2c48ede0548f6e0f544333f49bf60dd97ce6fd817e9fa43c32b9885502bc6b21ae965e71486aa6f880ae0a2953286740af1fb822e1ac86ba59786aa6f883067148ea62b792ee241845278d9e3286795320a19f3a05587fa7028ae60f087c602b885621284921278cce1e6a16a8539c4e706843201789521f343c307283064bc92ea42990fa3fb8f7e41c83ba) (ReplayFast.packedGroup 6 0x34c92b94acd36e34992b17bcc7761dfa60d7afcae22dfa51d7a2c77e301877a2fe89ba7a289357aec7761df8b8227488e17aac7761de8bfa2fa8aee277884621281263355ea71e18d328155ea32e08bc17a7c9ca7915e931dd8c0e2fa8aea28fa51e0b88e897a2c206372893177fc9e2791508f54c9dfe423a20a11b9f797a0c7761de8af62145e7f38c827654ca21d79ec6e62d35e773f883a1799e60a1555e5f2e98a0e1de9deb3af9de9795e2de82d856e8af534f795894e25c934d795d3622569349791c7761de9e3b0488af62125e2f26f9e2178ac94a9e25e231df877a9e45dff54c9f8e88d845a89d5de73d69de577ac31a2ac5733923a3ba5cc42fb0be83b1779cc1a3d493bd46dc7ca2dd8ada1e182c2289a62643790c695049af26b91b5778cb7e28f44b72b184b5427c16a343909d76ddde276d9eaa1459e5d76dc4f276d5de37ac9e6613f9ea5777c15ea04872a9265dcb772817a2e98b9e6c852674999dde14585327ae5ddf799852679e47c30248c521f04da33688d963064d4313584da0068d41775dda676ccf4276c5dd3057a811773ce5e3065dcb78e9e461459e2917ec3ce17e5dc702f81292cdcb367745dbb0f884e2301804d76dc4ee79c552f00881c1499dee27ac851e79c4f17023a081350cbe21064b3f05784d52a7cc4a023841929fc68e27acc8611044c731284a20208419130c496a64443b04083d33e2900d07acbf2356414b13d814905ee95e05e865e07a9e3a77284521a98b36321844a032802a0058c42335a96216485561548d4e38c828606d417b7af81eaa58a95e499817a1548592772417b49981ea1a9a962a5784522cf8b3a2a78aa22c88a7e0f68406102864a1968e5e0aaa52205e9dde118847a7a49eda10e8c86130855d05ecb3e2c892661968a7e9488aa219282aa2a78b3a397840a10183da07a86a6a588566a57845218583d210e855e13085aa05e44c31148ba22a68b9e29f844a00d80ca3068d3e350a4a690a885209e89ea54b9f4a11e9ef910ec4c6130843a77143d30f485463c584627a743d3778846276d9dce77583d276e5de37a09dfe7a283d278852674999ef1771e94e1124f1777a8f16779526707a86a6a5784522ce8a9e2c88a7e1539dca0f78b363218c3e1128cd60058036a678d3e3538c1a90a8e5e193a5212cdcb36778846e79d4b3711c9dc507ae9aa7afa9aa1ad86a62cfa9621caa95e1148aa27a88b367bc9e7ea4b83da101864a19685460aaa9a6a66812a07a804e4999e462e98b9e1c39ffa4d052672e98b9e4958f424994b37a578452a6a9e2e1a980be112a96216a9f027a89ef279f865a05ec3dea588b3e2cd8aa2101864a15382aa05e843978be95e78b84667955f03a58a95e1649e9a1519ef17a8e9aaa5784727c0a95e1a983ea11ca96e115a9aa114a9923c39ea1a5bc452a5ba9927b669ab19786a6a579e3a1149e2a115847278ba9927955eb720f813110ecbfa10e804d774de6677484767ad5e7f79c8f0e79f69a7a4ba99a16ea9a33218449a67ca9a29f8c8638c884a336699b02f80b616e69970daa5a1a64cc86a63c0be112698b33b84b9a61c2360e39411771c47a771698332384417a1c0ca10f5e5b7729e86774845a7995dcb77284561189dc5772ddca11b9e59a5fccea34d6977a5d9bcaa5ecf566f569773d0a9733ce9bc5a5bde727ac84567a45e9f7a78f167a8696b02f8445a58e962a5786a678e9e2a114845611c846e78b844210f8c8602f9de1a59c0be10f69632cf8b3a2e98baaa5886a619286f61db43d31b183d1a58c546a585f0732184457bcdf067bc8f0a7b86963a589ee23c2865e7bc69631979f073c48f0e7c15ebf7af9eb17c0deda3c39f017a6e962a599e5a11c9e99a59c4661159e75a58de667ad845e7a15ebf3c39ebda57c6b2a56cb9ea578f423ce9a89a45e95aa4540ff08c80a603f695f2e98b9e6a38f566a6695b2e88baa62ac1d607398a9a55da8a3d09a99a54da263ce9a211b3e47aa4d46cb1b286cda53c036306694b02aa92919ccba22ea815619c6927166a925a51c59e088694333c84b919cc26a19c693f37ea93b31b8cb9a4dc0b2163a929a4cc0b2a4a692f31e8ba22e98cf63898dc5a4acc7610d69272e88ba63438c8e37669232e88ba63438c7a376691f05a8dd5a46c3662d88395a45cba22ea989607499cda44d4963d09489a43cf864124677444902519cc0b6086434b19d8a7219c42970d282958ffc16a16584dd064c06a1e3a3fe0646907017a379a40c0d60328935a26e3f234d414b052a899a3ec0668de68f320ba405a26ccf215c85e61c884b9421c0b2421509f16984dd421cc7215d85e642184352f3cbce2f58d353e3c1024278f8da18ceda2de83668e18fea3f4907a468839e1b585123c6684b2bc8bbd2abc7ca2568909259cd72259890d1a8caae3cd8c8e16b86a211367eb396860925fc07a09a897d9f7cd9e1f789319eacb8621a89a2351a7971ea88e19dcc9569dc48af2af88ad9bbcea6)) (q (ReplayFast.packedGroup 6 0x21a89a29f7a3a63518d3a9566bcf04e8cde4236bcb23488be24c6ae342491450edc3760ed67ab25a8b5a2ec912274890c6af14d939eaaae11e7c9a221aa7de2e887d2364a55a351879e8e9655b3068ef69566bc72188a6f0748a6daf0cc9e81e679321a89a29e443b707383b5aefc86a4566bbb26fa791aede8163356bb3949a509aebc2c228a6b9305fab91aeac1620706ba79488a4a2b9a405ae8d07a1b56b9f314a429445d116409666328fa6629486b9b025841145ad11a45a6a7fa9f9691ae5c27a0a289b208a6b9309e828a07289462426b8f1018551a52c462a526b8b5f682c661d6b23272ab21ae1c20636b9151ae0cd4e15848131f2894a2046b7f032844995ac30a95a6b7b3148c4e94750530c2a38610a9051436c08a0bb4ffb4368ffa0eb6b6f25787ca078ab6d794de522c76b77054866228e6b732fc8d55adbcd72a276b6b0c0a39e0eb6b6798b86d5ad8c0b60136b5f068a841ad6c9e22126b572758289ad4c4be1546b4f0d991859bec7e28f561d79be88e583cccde87ca1c283c838e2879fee87588c69c16b4b2748d65ad1cb76063839d097c25e0ed6b4327588e91eac7aa2926b3f2758281acec89686f6b37060839daccd82a2529855acbc0ca0856ab31e1aab27446b2b66581b5ac9c7a646699960db80a19bfdec636989b62ca8b2e24ca5ab2a98f35744c94a9bf48a3218a6ba2285a632daa5a9692da4a7448cb26985a4b32a8ca66926b2306a8289ac7c9de3596b1b1ea9ebdac5c1560a26b133a38b462cb8e561ea8c4e2386b0f0c096d1924ca3e924a521ac2c3020eb6b072788e499ccc1d2218a7320e76aff2798bc99afc1869afa5e1aaceab2abf6b031e1aafdab7c862ab75cc368a8caa7306aff2b08b662886afb150a9e9abdcc521ec6af31f489b2a106aef26d8d659d1c1e29d16acb2bbaac9abacd1621f6ae725590d5ab8cef62d36adf255890999ac97a218a6692a4ca923cd69af39c8e6e6d1648b2b8a489919c77a91967a72b89996a965d4726a87d22bba7a6a6b425f751825dab5cb9aab56adb3af8f35ab5c8620748956a6a83ae297aad343f8fe9ab3c9ba86c6acb26a8bb9ab1cc3e3346ac3218a4e5405c5fa02a9015aafc9b28ec666f25481e299b6abb12b8551aadc95207883ae9aaa66daacd0d243a64db21890c64228a5e93669d7369a9d5aabc28a24982799c9cbde9c96aab74883b1aa9cbea3038e89aa8c44e1f78c8e2506a9f92f8449aa6cab2a808ec2a89cbdea89655f2fe8c0e3b0a55daa5cbea2fe8cd1aa4cbdea1b6a8f15086f5aa2d9ae7256a8702d8215a3ac122a3a560358080f64fd66f3027a6f1aa0cd021396a7f1e19699a9ec8621f28b1f4298b1da9dcbe22fc8cd5a9cc65a025841da1ac9b2a1a6a6f1679949a9ac1560856a672f88be63be6a63a05a4a5a97c43e11080d292f6a5b2b8a48a9989de11eec82e46687b9a95cade0c0833da94c1761396a4f1f68d05a92cd021386a471b68555a90c3fe1586a3f3778caa7d6654f20aa54d96acac296a6a3b1b68551a8dcc561076a333408d51a8bcc429c98cd5a8acc3e334aa272fc8d51043c7da0438851a88c0fa0cf6a1f2f88c023a26a1ba8083b9a85c0b604a6a135b887865ae6a0f2f88c023a16a0ba80a9d11a7c3029db469b1a7869a2ac6a07396a9b5a80cbe63008d519d2cb9a9d269ff2b08ad674a69fb66b9a39a7dcd0213669f33158421a7bc1fa0a169eb05781b9a79d0e62c769e3903884da77cc5e10769db0fb8645a75c9be24e69d33138e8521dcda621d67cf9f3a60da73cdae08189399a4c7caa6a638b327a38921dd15aa208b4621d8cc69a469cb25390d5a71cd3e30669c334c818a22966df214a6de21369bf1f0884da6ec0be04c69b73178e89a6cce6e39c9c4112cc4b21b5666f35ca66da6bcaee26aa4f1a6ac86207483ae9aa8909a69ccc2332a5318ace23a141a2b1957c77a2838ab17dbe55e32c9f6da67c19a068804d994caea0b6a651a64e4a630f81e980dca7a2a5835d7f0e0362879fc1a5bcbe22fc8cd9a58c30e0aa695f8b7a22e14ca2f9036c316036694f26fa869a4be2de8bc8a1e845687f8b7a2e2223a2e9970ca829705f031f680d97a0c1227c09e81a10c8562128c4690a681302d807a04c64e72808b6643f524b492924e013480f939880d9d2c3769d268070c5810a0d767d73ce95199e2c9ba2ee8a822a289362d283c59c4cb66a1066c332a8ca657d508711990855b4ce7a5b4668b0dda805978cb7697866270c1a7d5983cade972481b2af881905bcb2a05b65df2afa62581ecade9d74b572d5a079141c4ee14161b7a16a1b5950c30a9e0644f2b7a6898eecb629c4615331ea151819cc8e8195e4f2e09e4d1a8c0d21a8429702e8295882c15e97761432b7a141820cac69b0515b2e991590fdc3ca0fd5de32b89de17e3c666a1f47cf24f893a1f887cd341ca0a913416f05b8d057dec37e0f15f032fe8bea3369dfe3355efb27588e54aee3368d6889a81452b34ac8d22) (ReplayFast.packedGroup 6 0x1ad8c1230283de2ff8bee0f9872e1d082023d5931a37d933e4aa93724e292ce17d894e10aa2811e8c78297381ca03686ba0f783e6ac793ba4a792521ad86ae4ba930e1e892821cb87424cc92c63bfc6fe17d8e9f10aa27d1e8e8e20d9830a4cc87321ca93c20eb92c6a2991751e0c12203686baac787820f683de2ff8bee4a78cd6423478303683da0f78bfe2fb81221ae8cd642392a64aa40db03686ba7a043d34cd93124ef92f266b928507ec3d20fd40db048a6521e8a99e1ab86ba91782e2068819a919ab1eac88af607e80da3a78f561e097f25f3975266b8e72604872a5e9ac9e10a89e2973884a0328d0a8a7478304887a2994a99e07e80da068819a9198e9e3d583661ab86baac78122ac8878271f9a5e3a990523ce9b961d19d5d1e0c3660489f021aba45e0ab817eac78b760e58fce3f69d22430a3860488af6723886243588a61e0ab5a8ed4e9f03681fa048a6521e8a99e7c08af691782e2068819a91983161aeaca21ab82ae05fab1eac889460a1885621281ca8f180ca1e08d0a3d58e9d3b3c36699ca9193a7ce9e68799fa5d4830a0d98b7a1c683ae93283a13a7cc9e2e69e5aa938e9e45e97f27239be271f83662de871a2188e720e88fce3f58fda44090c23b388aa2938efe422517b45e97a66d2871a39ca29a7eb84628bc517b0c2ac2e41b8ff60eb8f3a0d998821ccac8d036c1fa048a6521e8a99e2bda45e0b881a2066a4661aeaca21abab1e282ab2245e80da7dd89460a1884a0328d0a3d5991a64098ea62c842a39ca27a883846e7df5f77048a45e2bdac92278a5ce21280ca3428f56646990263a98b239c842a8a75f0326ca9ed45ec1221d0a3c60a1a5ce277ac9107ecaf6048a6521e8a99e91782e2068819a91986bab2882aeac881fa1d0a86a8f182869738946277acaa05f917a75f987e7569c5276983662de88621c68d22229a6ba0e8517b45e99673d6988545ec17e0d98b37a46917a3f38a5aaaa4b077249cda93d9c35228da923d69a8907ec6ae1aea45e0b882ae05f8a0a0488af6036996607ea982032aa5e110aabe2c88b9e321a7269478b361e088a107ec31691782e20ab817e0488af67c081ca09b81fa2128d661e088a27dd9e5aaf78b057dddc8272a9c92253a15a867846e7d24b070c28b067dd48a36809a6669c975a6a28b72253871a228a3b97dddbc65eb9b520d9871a99ca3b92c1c30a95a906641b90be3fd83ae2c18366618987ea72984d036cbaa07caa5e03659670c586ae1ae8a0a0488af68e8992265798ee10a9966a9784423218b35659df0209b81fa359996665f894e7dda20611ba2711e8c122994ab222bda8ea09e86b61aea6ea1e86cab65faca73d699851e8ebfa05aa466b2885623408d521e8aa269298851b28e40e1078c4a2146c9f3d49879a8bc16a13966eb0488af61e9a6ea0b78a46a8b8f81b26cf563d49ca5b25c366aad6c933d58f5265e6c8f5f3a8e26044f4f3d39a99b22ec866a38f466a16c873d28f5e6a56a63796aa624235dab3d58f3a3d49da9b20ea361578411b1fcac22b39c3d9e6e79a7146c7b020ac77312841db1cc0ae67e6c6f1d28f3a3d59c55b1ac16a1356a3f03285aa10f5f5ba8f9f5a32c9c0db19c3760c283ad6b1cb720619ac69fb6c633088c722028e0632e6c5f30a85fab16c78e4249019a9bec5a158aa6e1546c5b025aa36107855e2f8816a16784e5b15c24a7d0600b006821d7ffe00a7ff6c5339b8ecdb13c74a3ce9ab9ac9cae6ac96c4b6ab8f566ad6c4734484e1b10c93224e87e208569df197a9dda3ec472a3e6c3f226abf705181959b5c0b215d843580cc0be1218135802e00a80c8516146a04980ce00a80c852e9b5600b14c8536147a0257ffe00aafd9ffe14ea6d5afdc526afd600b88ea00a148a25592fe4be1f96c3b34484d93d8c2be36f42d33d882d1b0dcb922d6a709a84ea125b16c330a682e9b0bcea695a4ebf1d58ebe1398d123cd678b080a78a2ca8b3224d8aaa0f16c2b30f8cd9b09cdaeaf6672f21889560748b7606183660eb890e3fa8ff242f8fa69cb6c233bb8f35b05c68eb056c1f201878db06c6da3756c1716a848210f6c13180860600b8bf61136c0f35aaab1345cd161376c0b0b0a871b01e6dab00cf526ac6bff06fa575a94c2c236f69ff00a84e500cc03200f8215a18dde64f266ef2b5a6ed05bcb4a05b68132b3a9fd9c4cabe9c4680709aa811917caf6a014697345aa51071c69616486da071a45e13951b328291b1669c71ea18453f258853d470c94a470555f0c199a52c5c9622c551b72b1955d42bc94a42b495325491b53fecf5a73f4d1b21b8d19243c1d23fe890dafec55ea8d8551afdc52a8006bf352180f269347aba1e87aa1086bef1df877623c6beb52480f26946be33d6957d76ccf5a76c4d5b31583fe3564cc7331abe1af9c08eabe6be332f8c199e8ca0e9e86bdf3a7aa4daf6c206269abd721a8939211ccce2114d932828ba221a89a29f78d91578cba257847af1eb8a3daf4cba2)))) (q (q (q (ReplayFast.packedGroup 6 0x9c4487f072a9d5214cf3e6a447a3438a7111e0c2c6438a081156d0c67488366af1440f26ea7890f9c68218042a3010802606e429f316a6d10a6cc423a2420300b803a08740db387880a54f40a304880da1ad86ba028872e1ca820209e82260a7ab95089c01a304420302887321caa61e08082261cb86ba7a086ae1ad816e0f980da048ab222bd81a20668e9eabc82f60a7834e08a8a160a6a5ce10382a21bd8b3a3a3855a65f9caa75f9d5a61f9bc6769830ab25455b805ac9e1c68ecd0a8c4ca1baa20a21f8b8a0a8440fb229a890a8cb4e3a39e690a7c01600b82f6917420302886ba7a086ae1ad83e60368122ac88af60a8829e917835e0c3860a2f98bf63008202903a42a154ab5200687a10a7c12203683e61ad86ba7a082a20a289b209ea8ea028872e1abab222bd829e8df8be62fd8cd6a1b88521f682f60068096ad482290a8c1a29148e9d089c0a21cb86ae1ae86b605b80da048ab222bda61e67e9be27149c3eb1f99021ca87323a98a022e6830a6d2ac2e41b90a21f1a846278ab5ea3a40a31ad816e0a8a61e71480a2b1b9901028c6b60a8816e048ab2203680a2068a61e1ab9be27148ea6b1fa90a6f8830a70f8a020488af6abc9c2e2e489e2973a84207287c608985590a8caf6048ab2203686ba1ab83e67a080a23a781a21ad82f600b87820ab816e05f840e0a8a61e32f87423bf8aa272a9cf64bf987e2779bc53bfdc7e6119cce3bf9b9532fe61e1ab816e0368122ac88cbe7569c7e611995a733a84e7524cbf98780a206886b603683e61ae9e823a782ae048ab2205b817e1038af6abc86ae32f997e75f9cf6764987e0dd88622808b661bf83a29d28fcd32fe61e0ab817e32f996a725986a73883768e38b761bf83a23f7906d32fc122ac881a20ab819a32f4e9f0488af6917835e0c3a99d32fce762b0a8568f2918243790c64188b6698781222bdaaf20bd802e1e08e9e1d1a8367018c9e32a953232faa36ac14e9f08aa5ce32f8caa9d7991a723a66e4644cbf65e9cf28e39ca52a8caf604882a297d83121d0874a0bda83600b829a1e083c609b8aa22d98e767018c9ea7895312a8dc9661a9ce23bf9bb1277c6fe3a7440f2bd86b61ae9c2a69d9a5e6a2975267e9a3a2d982ce96d86fe0da9e7643c42a3180a51a0a8835d028c1220a289b2277827a072a8ea1ae9e821ab86b605b83e6036ab222bd8f2a97da45e970835e80d8b8a2a8830e32f80a2903aca2103801a080838aae58bf22fd887e2d387463be455b6f8ac666fd40a3028908e112843e165aa2615640a320a8b36028a7be1564cbf62c8cbe6a24f4f6a18f526a24f2b04886b609e86baa9b4edf2cd85611e0c44aaa487813b3deee7eba2f211e84628d4a29aa05844933ec29a0e24cbf68799faa389a392aacf524ed416f03689060f980da048ab227a0816e0c38316a67a8ea09e828a26c83120c681ca2e38f562d79db2b2987323d69d9a73f9cb27609d6228083763b681e7b198862ab4416f0368122ac88af60d786b61ab816e005801a00781a2025809aa3a827a0a289b22aa81e61808f563a38f5a7169d9a73f9cb275885f639ea31e80e889a8c84aab048816e068a8eaac88aaa2cdea269294aab2bd81221ab816e005835e0268782068a8ea025908e207cf562aa47a3048ab961cb84e51e0e44a1128c86214416f1ab86b60368122ac88af605b87822078b36ae7aa3635288522a3a44aa9887a1304c16aafe4b372078782ac18c11207c78205b8be22f781222bd80da0d782ae1ab86b60bd802e00e8a16112881e3d58cbeac1aca676c8aaa0d9908e903884e2518746ae5817e2cd4cbfa8d8d4aa988aa9207c29a1cb83c6207aa6e09ba9bd207c29a00e872e1d083c6a9b84e609ba9e215547831ad86ae0488af60d7816e2f98be22f7ab22036aaf23128c3e0bd802e00e8a160a6844a21f878232f881e0a181e60a1887e2eb8b8a2d38cfa3be4df72eb8cffb269cb1079c72e079822933ec74a1d1822932fcaf60d7829a28586ae2eb8ab23b78b8a3ca4c133d599652aacf5a6a44783796a95905bc6b60488af60d780daac8a86e107816e1f588523218cbe1e08a160bd4783a058ba6796ac863d39a9105bc6b6107816e1559e820f981222bd835e03682f60a6829eac8a86e2858bae2e28e8e1e08d3e306a5262aa4bff3d0988d2aacf563a39ec28f94a9b3d0998d1e0ccd6354885233f8cfa2a68b4d05bc6b6048ab222bd835e03682f600e8a160a687821ab802e112841e7a08bae0f9854a2aa89e2973a8422a68b8a3908d0e16d816e95684e52aac17e048ab222bd835e036a86e0ab8bae335908e213894609b83c61e888a22ebac920d9a7d91e8d75a3d797551e0c41e048ab22a3a8562a8cabf90f9c0da048ab222bd8bee2ff802201186ba90a86b608082f60d742030488af62aa8f82ad68cd5036c7a21e0a5ce072a8ea05f89e204880da1aeab221ad86ae0808f563048c0a0f68bfe2fb83e64c68df64a3925e0c28ece0ab97c1080c6ae) (ReplayFast.packedGroup 6 0x3e82c29418a256c2c9e626d94b26c2818603d90ad6c3db0e86acf525885b0f97e9f4d5dedb123d49b0d5dbdade5dacf5233f562b1e09ae24a697865da91a65de962a39ba6daa2d976e5dca17b9bba596ac058db6b78f566b65767260a53d58acf525e054b703ba6153decb6e3de478385e8bae1e0873638147831ab87825898f3a1cf96291e0e17a1a99ae24a6976652d9ace52c80ee46987826c454b75d9873a636873e0c09ae24a694b69838fb6635dd229e0576785e86a61ce91a66359766636cf3a1cf98d95d9e61e46986a66b8929a3cea1aa39ba5ae5db80fa5d982c6820a4dea9558d76b39b126358e7a96b978586ac73e6c5615b03ba15952dcf3a52d617b1cf9b21856c376ada612b2738d65849cb6ea945b075e094ae6be9b06848cb766ac610717da58d5dfc3665df5ae302b86aa10b9b221cc874a6b89ade6b9a4f66355ae33d59ae183fc366a1c60df0c095795fdcd7e5fd60d7295a58580ecb5a2ec5ae36b698ce66b9ae180dcc3e3898d557f4ec420885f7b231a54d7ddcc469b45f032ac8692aa75ec31a3a9817a0de8213e850e8655e8386185268605e7701ca46179ac096196841102ec0ba0d4812972cc16206c45131449cb1796cc7219d4087021a761554d552063943577ade5a060818a6135d5f7569dea7575e5b555818e50e5deb75f8522760c4f68615d7f7f884f27f55d5f756a1827f6850a8655d5b13a81bd144dd5a14a85128605d5b86384f68695cb37f69ff213e9fd5726c17e1585b9730e8792647e7660fd57f7756a7110dcc09e0dc50d71f28862ae490d55a0e9ae6d44df7218a9c1289c2c22894cff72c9b9633f9c9a5fd8df65a08e6e1d2a5ae6475d5b43790c674451b70c091b5752c2be97c8391438d0e2aeb5ccf061855a3e7a77133fd1a633f5cb701e812e729c02a06d5c8f2e0899e23943972db82c20e55c7f35f8f2570acb76061aae5701dd229d55be70c49f796e5cf3a72d4df737d9cb63ce9cb16aecad639ba81d37dc74a37d5ab30d98186255a73137dcdf672997f664783664699c9a1ad9be69c79cb16abc3b6932a7ed03ac18203a5aab14a9fa5547c3025475aa78ef8fd56a8cd7e3b88f25262c8c62625a9f312abb5697cc2ab0744bb31d8cf216184b9447e41240ba36e2f5911d19dc43619d8cb5660c366074ab69656cb861e688e163fd5863d0957563dc0ca165843d5d8d8ce3d598d5056c15a06d556f5d8956d63ad8f61e198fd630cad6074837614f83ad624d90a5d8ce7239e9971585dfda08c9f3955bce6e63f556b2e99de9465c31646541932268191559cbdeadc55378dc8e6e4fd549ba6c9c5a39e9d9943ac82204c4e076ab8e0658590ea8ea8b826a78ada54d9ab2a308bc6526894626780f26ad9aa632987ca97690aa74890c69adac4e6305537a2d90eb6ad91a66aa9aa254da6da6a7878638196162b18f3a6ae8e6eac090de43a90c68f7956a2cb95662f28a863cd8d6a3699d126a9556726d956555ad1a66aa9aa254da6da6a7878638196162b18bc67b195672799aa652680f22045537b009ab5381dab6b008af22f08af22df9aaa39b8ac25d8a5526a89282b01894626d89e66a79aa69d494992bece062bea33a378a33d381e3428d38e068d5450754da886141a2a154de22a89584fa885551f03b8ac68e7a769206c0fa206551304181220d487e5534cb6e9755487124a9a1518c57a36253f74ee87324fd542f1c7ab454eed3ba4fdd56e3ce95694f0c36a1c3a7ee1b5817eaae53bb24193ba2cb873e1d194864f0a9821108eba3cd53c31cf9512547942e1c38746534842a85b53bb4ee874653453bb4f0956666d93f61d294624ee951e1ac94869da8fee41a956a4eeac2e54d56ef3a99051580e7ee1b5817e12b855d55ec7caa28553f9daa62e12c55371a9951153ed07a4e253c33d595694eed3ba55a8f3a1cf956d4eed3ba518956a1d28f3a55b53bb544951e53e99ae55a44b30da870612c538b3b6870a12c46d33b6870e0da86d14dccd463065333178904a3d9a9354bfc4de1ca84e14bae44644752cf1658c8690752c74b1abf203e80ee54d52c758096ad1efcc461ef52a722388021e352832bc8bc923acd4e23a52530d9905120cc8322a846cf6768f5667443fb1b383f9464d19286aa17a8225193464857e163a169464e07215ea06918dc02a006813118cc546131462f18ba0de8358456836462f18ba1560e39fcd18bc6220e39fda1159fd1188e196115a16d186c62218c863e18d861a84946231889192897862e8905193187863a891462383fa102188a10518fc632848862a84d463318f8632189a31945ed97e3ce998140ed6ee3ce96e9409cf56a3d4f833d58f3a55e4f2b00a801a04a4eff37ba97d3b3cdeaa5f4e9f3a7806e01da1293a7e10201ca24932fc35a210813920dc83633741fb01881fa0404c5b30b83f9304d02640e84bb10d800e12e4b3b262897e212416f05ba5c52a8cc4633649df2b69891042caf6919804e042884926cd0de)) (q (ReplayFast.packedGroup 6 0xf6864a10186c60aa804e42f91d90dec556389908d0c7d9da3ce99dd056c65a8dd8551026ca7610ba6da2048742558813a469a8b6377873a1d2809a2cc837a0ef8bc24b18ab652f815a7ce9f1699582ff08d9f09056d2c604e9aee6b99f3a0568016023843e7cb99c67cc84560c199bd026ca7610ba6da2048742558813a469a8b6377873a1d28baa6bd83c62a282fe2a5831e2f0aa5e4b18b5202699c600687b604e86be1859f3a7cc9af27c581be05784ea1b19f361929f2e1158bd1026c2ae0bc809a0bb864e0229aee5329f0a76f9dc27d083327d19f3e3ed888a1b259c74b1813a6719f0a7ce9f427c9a9867c559c706f81b613a808e671a1426bb8ac66ee59c74b1813a6bb9f3a7cc9f160d09f2e3ed845643199ca67199ce4cc9d116bdca7610ba6da2048742558813a469a8b61ce874a4b19afa6bd801a05587b66bc5af76bd821d6bec202930a00a0bb5af746980161ed813a93081b64b19af37d19f0a7d09f260e39aeb5e5979a1e197a16b9df0a7d09f260e39ae36ba97ad1b1df367cf86c67d052c742f92c64f88ac652f5563469a6da0c4928266d8af21ad89b62cc83c608094ce0d794e30bd801680254cf02d863608754cb6e88f3a6e754bf52f94e250493e24fd94c6532956253383063b88eae0da8a022dbaa7942fd0be57980f267150bf03b80f658d50ab7d48f0a7d54a771d0874aa5d48131d09ae62049bc61d287426b988123ce9bc9204dae21ce87421d2840e29d90aa6da83066f389e69b6a8b66f59baa4698bca6e29b9e2e58eae6ee8ab620450ab1039ae21ce87421d290aa3ce9b6d42acade0c18ea6469a61ea308f3a6eb9bbe6e39ba23e4cb922044a771d0874a3d48f3e6f5481325287ca2808b661e18f9243d8a7642f90aa43488116b8c74a1d09ae26bbd6463ce96416b9c7421d29ae56b8c6b61cb87421d29ae26e18f3a6e05ae31ce87421d29ae26db8f3a6da5ae31d09aee6d4874a1d09bd66b88f7a5eb5aef1d0874a6bb8f3a6d55aef6b887421d2a8da6bacf3a5ec5ae31d287426b89ae73d0a9796b8c7421d29ae2a5c9bc96b8c7421d291a66b7dbba3ce9bbd6b6df62118a201466c5ce89d43270c9919a04a491f2478dd16b5c9567335ad342e88a56b2e47aa4150e3022a52a0bb50d726d8bc9204c81203790d542dc2c22db8ad642da5da3b190e16b0ced66afceae47050a71f28d6e074a7b69db453f14f90a62c3a76d26cc86242289b13c8cb0e429490f2dd83662e58862255a9aa9db890e2978fea3c890fd6adcada9525a5f43d90deac058db07489621f283029b389dd3c4cb72218895615681866ac90ba3c458d30619ab9079c37607958cf0c2a89d632cb8266d58c70619fb15e1c9ba4a0577f0dba879205c0f220546a31a8a42692f480f2af878625287ca203577b08babfd5dbc1866ab425f0d981ce0974f133c488a512dc36612d57630d9a3ba93283b144fc30a44f562b1cda969589ce4a9dd8e450cde5120cd51770c1917501fc07e9ac464396d86fe0b38641588e3f20fd47f72d883661fd561f0189a5d097c5d2061825d586c9d6358458389ba0aa160a2a142bc78642b54b316ba981026c09a1ed54a70d98ac6b02549f2b4a625454c3069724d932e18d9144fc5f60dd870296150332de871a3d84ecb44f90311e0ceca6c887465298eca6b8929a5279b1e32a9b1a1e09ada381961a633830ab0b906e3fd94b2454977e0eb561b1d294b33b29b21529ceca5299b2105bc9e205b54a73d594a552ae5820d254a71d197866b88782527929a6b79ab610a87326b9870e85ba196a59847a7d0515307281ce07894aa6c08da6a7591522d1a5a9527d49e52954af3fda6e1529ceca6cb549f3b29b221d187823b298da6c89ae21cc874ab1297624a6842a0d990523a99ae61c3a16e27aa1c1494c042012838a9e851cb3a992513dee5ee0da86fe41f8fde5344ecb58a94b24728eca46987826b8929a3ce8f7a6b59b163a991a61d298ca0d98bae1d190523814f7ba2da6da4698e6e52789e64a68f7a52b94a2529a1e60a29ff69a0889287754af87c8e4aa83a495529ca9e528a16686b845611ba17e1309f55527d29a06f949e3de81867fb9ff6528cc423a18bf63364f7b6b48ea66f78f7a58786b66b0549f52794a685e94a13b2e6da4699ae24a68eca32c8ec66ba8f3a6bd874a631836696b961a1ada61a6af51cb52c962a46987826b8929a5db977a5898d5e6b2a61e2bb81be2f289aa4728caa6be94ae3ce81866ca874a6349b063c49ff1472cea63d4a62247286b65885acb52c87825db8ea6469977a58a9ae26bb9af21ad91c93dec2ce3de51cb2db8f5239b91ca6b25af36b89aee52c87825db8ea6469977a58aa62286a56274a68b828eaa8c266d8cde6bb813a6c354b36b8929a589a8b62e0a3aaa3099b63379aee52c813a96e9f4d589d62a2de87826b79ae24a69afe5899b263578d226bca61e06fa57652c5af33379aee87a56274699b129b69af22af87866c292825898306) (ReplayFast.packedGroup 6 0x218836a2e48eda1c3a7ee9af8fce3f58d1e936908a3ef8d6a2998e3a9838cce4a846cb47c921a009803604b89ee4d580f27c4469b2588f56495836a0d8921a1b0888a3b68b7a1c3a5a24e6869a4a183023ce93c69da8fea3f4a7ee05f84b24da88621d1891512cc7761df84b11a6c74a3be44b32e19ef90d8cf560d889621b0888a49584b21ab86b60f444b31ab87424b2874a4c48ea677f93561dd93c63b89aa247091ba4da907a23a84b21e043630d8804200d89623d591f21d2869a1d0821d1a6c6c22228c060108bfa00d87421398dda4b2873a075844e1a643632588f5649583624da91f2222804200d821a4a181d21b24efb3ce93c52b3d9ca4a846cb3038bea532939a3a1870e39ba0c91a6e06a81b85868224363258888a0d88af61a683761b28ace3d2a7aa46291fe4489e5e47746cb49591f22dd9ab21bf86b64bc469b25891ea0d88af6258869a1b292851a6c3622bd8026010888206d888a2188b923038a0e012877a2b38b5a46291224498fd21a692321b2cbaa47b469b1b0836a061a5e277d9df21b29fde1a68611242c6b649a4363220896227b888a1dd804200d91d20d883aa086930647c91e6253a1d10d8c962474888a4b0888227b91ea2558a1a21886c22e48c063038bea2e28e864808eda3be8baa9e8836293990ca242804e0758e6e834490b258888a072890a1f28f564d552c322291ea255874a48051eb3d591f1474c88225889ee22292c247a888a01080360ea821a4c191d247c8b622b3894e3d28bb247f912253091df748a6e24775307255a71947ac88a25891e94b0c026010888206d939a49393f6253a5e947ad1ea7a48aea2c891d649c92862558ad66b192312c8cb2247bc74a4c151eba04939a49393f62539ac5258c88a00980422589282469a8b69b689e606d91ea4b0924e4fd836a3b6870e47b53071ce97314b0d2822518af22e7888a1ab92c2480874a5cc52c3222886201080360ea821a4b0921248f52c321892de48491e5480d23247598d249c51eb469936649086ae4c1a8da1ad92d9258c88a3038bea4ee8962987a8c295989e64698b523a191ea48092761d2922f3ce9379480d20249f93521d287421ce8eda4ec92c2a0f91c1480c8622e48a02473923e3b699920daa9e5473c77647351eb1dd920e4829216473c94a39b87868d849634ee888a2e488464d889624809206483920a473836a2dd874a218922e4698ee24858a021e1937d258c846009936201081b6222896242dc02600d812e1dd804a01091a60bb90b648f924a474878603c9f4542dd0b64fda4ea4d450b71dd82c283a9fba1e181864794963490934a47a80f225891a642d9365677d24e4fd935203c9ad54eed9de009804a46982ee9b6a8b60ea86c2222877601080366bb821a04ba83247491ce47a91e64ee87860b0a0e96bbd9de9b691a60098036279828a2418135677c026469a6daa2d83aa01081b627999dd6b9c90633659df00980422fe8bea00d89063368136391828616d8229673ce6e87c49170ea888a2e48c060108036139822a4b281e20eb8fea3fc90fe4348a5e7829e0e15c8915672c6aa4c459c739b939d193cf3a19359bf8b0a2aa145a219631cd72822484b47d9eaa4ed48471dd80261de80362bb884627688495ccc31295755632dda6bd23ac9d606a88e9532cb867a454c3283877a2ba9569212c12a21254bf2718d4e65653932b7a1594e3c17e9fb53877789f8e7af53830ddab6d4dfe74e70a48471dd877a2bb89da21153631dd80261df80422e0a5528ea89ce2b8a1d62388d4e06c534f0da8b6292381821c19b614cac3761a7530b9bda7554b7c1d2631527b6a9a629491c302ab552132dc8a021e18abe9d290ba437889e3c28a2147bc22e2e488822188b76978818606d8fce77c9089462c94e80e4e070d9a516974488b4e38e06491938e009804a47b9212222918a4b7aaa60ba8e729cd518b462927a1c9930949ec77649e92c777886627af527b47b92120c1938e95b937d47bc6b64768c0e2fa8e864e3937e39b802601292de0bda739476cb7e7a4518b4e3932a4918b7a1c3918a49e8f564e091ee476921147bc88a36f51db4e38f524e192463d593820098c0e0108bea46999b62bc937e3a18b82abf8e6e4d891ee06d81867fd518b4e38f3a1d29391381cf564e04bd3128ac792a5cabe39e918929dc946791934d222c7760ab82c2778937d12dce6e12d48131c1ab351b1cb625cc464f3d593c50c7c18e06095590b8cd4aa7142ab309880679d420f126a9dd082c2e2054409b2e488624229ad1013c7421d2809a6f587421d2804e0268f526f4409b01387423cf8f3a6f3404f29d842e0138a76204872e1d099c2026956258c409b204872e1d0804e5308a769b69b7203d91a66dea8b66dd873a6d68306026815b2afa5069c4409b0b09791013ca76a2da6da2eb88121cb873a1d0874a10b956204e809a7b189b62ca8b322f2a7de1af8a822a2844224d8932082820e3759d5e381815a0c7837a))) (q (q (ReplayFast.packedGroup 6 0x3d492590d8c33a0d8890a3d59335242c90a0ce83622228c0e2faa6da4c88952469a8c2279932e4c98e86473495324285c60d8888a478923a1d48f124c9490b0d8933a3d48339171c90a0d8833a171874a3ce9345245c946634490b1cb85c523fcea60c190f5199e51e1998a3d212ce6e4d9484739b93511d6cf560ce45c70ce85c63d59285171c5c649f869b1dd9ebe7788c0e2faa4ad171c5c61a687532e0a5664d8469b0ce8f524a245c728692320d8926e0ce888a0098c0630380422fa92761a6875249ca6da4a29eaa47581b60618d521718e8639ba05d1d4ce6eaac469b1cc929635b869a4a2a6da49c469b25287ca35a88622db8d6e4a2869a0b082ce24292051a6e7ca8e2a5dd12cdeba1a684b11d3de8286945c734892750cec74e21187763018c0e3058bfa2fa833a23a81aa4f29de612cc7761df89d22e088e50cec3624d0884a4a488461d3833a12ca8c24ef44b31d6804230184de4af80362fe875211392d20df8baa7a084b2863a17615aa1a512cca0e23fa46d0cec8460d8934221292921d6804230184de00d8bfa1d4844e4c792d21d392621df888a1dd8026012833a27584b223993ae2e093be171895a2aa935e48882ee83882c24ab842a83645c785ca18a15aa19d0cec3624d0884a4a4875a30192be4b4888a2fa93ca355833a35c8d26171a309212d26221292220c0874e2118776009877e012836624593be2748bbe2e0ab4a8ea8ab623993ae0bb935e05f82c2461839683b8fd6200a7ad245c36226c9341212c8461d3a84a4ef9e9e4d78aca498836653293ae98689151d3c8460d893423018c0e3058bfa2fa874e21289521d69292270935e77fa861270c952222874e21293761d193be4f58aca1f28b92462912244a9d221ab931e0c28eae3c8a385254c74e21183624d087324f58f3e25993c9212c74e4dd88460d8934222289524ef8b9e2bc89c24d7894a21292920c487521d8a55d212c84622283624d092d22128c060108bfa00d83aa08aa07e27993ca37398c5270ddfe7aa49672799281254d2620d893421cb92920d9888a0d8934221193761d392d21cb929229d884a21886ae4b48bfa00d931e113a3869aa8965212c1ca0789be64a4474f222937621183624d0922221293be25392629239122748874e4b489522c849671dd8aae259935e4f289e2838a17210a92ad254c3020d9a6e51d3d2621d692921d3931e4dd894e9239122748a759212d262488937621293ca7aa935e25491a64eb484b279a6da469935e25292221dd802601293ae0bb82c284e484721292222b3802601089c24d888464dd81b642d49c300d8042270821a1d293d63cf93c9270c88a0d8934247e8ace3be884a48892621cb92920c083660eb8ff243490a627087324f550a747e9362211937699a935d270cf1e498836621292220c091fa2b3888a3018bfa4f28dc625ba72e35b90a683389c24dd4efb0748b231cb929123fceee23f4acf0d893422b392921d4931e4ef9262212922222291fa25aa48e44a8fbe5278b6294f80ae4ab4acf47e884a48893be222896a0748302498836699da48d212c3624d0884a4ef89b31cc88fd212c88a26c929200d804208698ca49891fa00980422129375270c9c24d749b30d8872e4d049171ad930123fcf424f5484b06d92dd0d8c36224593ca498870e2de836a222884a23f922226c91fa46993be3d093d61d292922b3937612c817e0e78fce748a7692b3c94e45c49b326c91a64ef49b32de87761df8ad225a934e9969ac64af91264dd8d4e3f48b864e388f123fc84a0d889164f292621c3836a3b6888a009804200d91da53293be4dd8f424f587464b488fe47e81b6087a5e206181d677bac363f348ff47693be2aa8b7a77f874a4d792922b288fd212c36224593ca498870e2de836a3b6888a4eb89b24ef8aba3d093d62128aaa23f874a4a44aab25a895a47e9dfe4d748ff2ec9122748a6e21ab931d212cf424f593ae28092622de8b92488884a3f38fd2748908a449a48e23f874aac2929126cca022de836a3b68b922aa92220b0a8b69b6937626c935d2aad9b62bc8b822c8a6da4a093764a4935e251886248449170d892622de836a3b6888a2e48c063038a0e305877a2fe8bea7798f3e4f5874a4a491a64eb8a02245922266d8af22e0956a4dd931e218aad29b849172808b7a0da8eda2e482c298a8fce748908a4ca886247ea8c24dd43633d58361212cb6266a43630d8888a245884a3d4925a487836a1c3a5a2469939d212caf246999b64a08b822c889463d4925a4e7936e4a288623c492122129359258cfde98a49170d88aa91b2ce6e4e6469b06a8d550d8c3622588f56495888a00980421a686ca4da891606c891605f91f2486836a1df870e968a7ee4e68fd652f90b23ef9356969a8ba2b3491747c836a4868776009877e00d870e968939a2e188e6afb89c6353812e4d592b603c81827c246cb3d589621a691f24958362486888a0098042220818625581b61b289560618b76) (ReplayFast.packedGroup 6 0x5a6439b39c871a2de8eee2cb874a66d99360d9839a6d99ce10e6ceee1d28b2e66d99363b992da0ab86ae71983660e6867a3f34a2b3bb8b2e5a999b673d48972bf934a1c6889628a8f563b98eee2cb8b565a983664b682ae8ee86ae3f3867a71b4a2b4d28afe3bb8ad23d5a8ca28a53531cf86bd4d3c77a0868e0a4818da62504b573bb8a2b1d2993d225d34a2bf8ed23d5871a2de8eee2d18b2e4d38e7a0b38aba28a8b5643c90e62518fe246a83923c6817e347889623b9cd14d3ceee73a534b3bb8b2e6ff934a59399b64d3534b3bb9bfe4d29bf2469934f3d59bf54d2ceee6ff93466fe8afe2cb8e6e3d59bf61d2a56663ca4fa53a53473bb93463d49bfd4d1cafe3bb8b2e3d6934666d8f5273d53473d68f5245b51f71d295c145bceee5a99cf61d2993e0d9916e3f590e682091a673a4aff3bb91f62bf98123bb933b3d598194c8e4f65ca53171aa958d2bfcafe47d93225f34aff4c591f693d8afe4cdd7fa3d597f12bfc6ae2bf532f62193273d598794c5c74a47d97223d597292bfcafe47d95ae3d595b547dcafe2cb99b656d8afe3bb8b2e66d959a564874a56299ae1cf95952bfcafe4c997ce5f58b2e705874a5c1999e9bfa5665ef97c663694152bfc74a2bf93263bb981261f972266b873e5fc4aff3bb91a62bf980eac3970d2bfd1a63a3832e0bc87022bf8e7247d93165c751f72cb830247d96d24fd8f5261b999e9bf982a636985547dce7295998b6a35a8c23d4890661b984a60c985e7db880d2bfc7024698e8e0cb987247d8afd4cacf5260553274c88f561cf8eee60697fa93d96594c8cf565f5531f1c093170b1a1354b0e3168b6857215f92c14c4cc46310a51d41fd07e8e5530b00781314c1cb6244e467702c8c7215d86752bfca1a0bca1360b38afd4bcd5da3d595d14b8cae292452df3d598694b6caea92452d789b858e8bb52d315485021e05133315a539420d08244c52cb15585061e052c382caa2e8ae507f52b907d4afcd225dc52b7167ac694a9c596b1a529720ba6814a4c57e179528b15187814a1cdee33a889a34d527f79b84727b55277119923149cc482434526f00a8dd549ac68ea8f525b32385ae1134a932d08a91495c6b6a85524f15ca941490c71e1e0523f39b986d48ec68ea68523331ca6d5488cc7232e521f15ea949477c806477521b5f482c27105217029823e0404a0f01e8a0e2858156ad852132e188ed483cc76a4d9116362520b2f78be2372520700d804208552032afa5793f9cfe60ed49872a98f3224c425f261825d47fcb2a24c51f739e9871242d7d62429c5a7089b52541825e64251ef0fd895e8cb51eb1ba9e79479e19e866a1a28539fda22487fe27051e37f0a0291e4c8061e440db09580d9477c062b1742270558225476cac2b1451d72609ac5270c07627040ff01580fd474cadea0648172dc8815203cb662034b5b2d69765473c0766e54a272b18a2545ccc324a9512b146a8f92c8cc3a2c8495313e8951449c54690e50d316b9ec142dccf680d498b09b898932fc4a632f4e53020a03129fc49229f429b394829942cc5a2b0650a77a28219083c0820834f171538f153c8c176aba4d1705d8d153bede220864e0b78b821937edef20864df7165a41e2fca3fd35ccb9293647ab2e187a935bc1aaae04ca72dfa7a52c8c0761e54b03932a5e12b3cc86125962a1304aaf2d8930903ac36603a4aab01ea71529dd66a0b097d927edffe158878127cc07a057827606c49c330ea8ee0fd47c3013876d0f0c0921f088da0f0a761257cc368de495315b814ea62490b7089c5a26195051ebcb861eb488b27c9ea227e484b10584122f8801a138484730da905205c95637d475b382875a37b8dfa87a475b8698de28684663169a91d171d73a10a97b50d8cbe698f433b3d59c9d0bbc6fe17d83760c28f6283f8b02835421b0ce821a19387320d8421b3038bea0868e8a1dd86623a1421b222833a17182ee1d680360ea80429b69eaa0868e6e20581d282348173d491f51d6e6da1dd9ebe25442ef1dd9ebe0d8833a0bb8f3a1cc93b10bbc33a171875a22282ee1dd88162b0836639ba61a87787861ad98ca4b648172b0836698686b64b542ef1dd9ebe009804a0bb881648288462aa9351205c7767af890a27088161d48849205e1426718ca62578e6e4d992160c084b220593f512ccc062fa84b1270c9c22ab875229d4aaf00987767af804a0bb920e2aac2c283d4a7700987767af804a0bbaa963d4921e0c082c2943a13e201a145270c7767af93661d489533d4939d242c7767af894a2428952485a8ce67792e21a9a1e62798f524c549531dd8786877490b39b894a2208c062fa9216677890a35499c6aa5a59d242c9e63c3a1bd1d6c33a1dd875a495890a3988e6e7af924d242c90a48f89521d6925649087760098c0e01280422fa80362709ebe877878649249c33a18e8a198c662778490b1d692560cea6da24249b32b08a022e487ca69749530ce89523d59255254c33a1d4890b)) (q (ReplayFast.packedGroup 6 0x91c547f00e801e06c52e700692e54f1c376ad9a6e14eecc5e3dc53b302084114e7e1ea87687fe87853932f7a6994e3c39ab0ca8a94e2cf161ac8a514dfc6b210644bf12f87814decc4a33553670c08ad22ab536303c98a54d6cdd24829d454abcf5652452ab5238f4652552a30c2aab54a7d1a60bd51a369a8d226a54eef2f9841d3aec4b66a58f526a64e7369f8f3a6a04e5f675a4866764b5f6758f5a67448a3228881e3bb4b032079a85293c6161ad80ae04e4a432d18f2e25045ff17f8e5d214cb029d645f362b9a1a4fd9a4e6969a6e0c2a69112dcf3a21442fb0be98b23d598b90bec2fa68e8f5669042fb4d6830a0ea8eda0dd82fa4a792a25d49a8a1c384b63a98f523ce9a866a38a420ab86b6581a76a8498fea69da5863f4907a46885f29fb86d605f84ae2938e629498b5e4a693c2157840a35382e2942aba63ae8b2e3cd4b5f0dd938a1d199d1293c70e2de8eda2934a431c38b7a36f86b658142fb2078b5e4d683763b6830a2e68a4239c8a023d5975a1c3a6e23d082fa3fa9a9a3f4907a43f839e1b5888605f84ae6998746676938a1fe929939ccf5669f4a432d78eda0c28f429b88fea74891a24488f565d69a9a1c38a423988a4f9978e71290c70e5d882ae3d58b5e0dd8eda2e68a4e2ab92aa6998a3a2909a522a0895a9e49a714aacf564aa92ae462897269c88766944a4f2ad8a4e2b2a52229090fe6948b2a699915a2189a714d6da1e3d59a2139cc70e3b683669b899a63fa929a3f4907a58046433d0975d12dc4b64d8936512dc642626973a67999e20dd830a1c38ea646984b667d8af239b99b62e08bca67b8e724d6a5e2932a75539ce61e26e99ea26c99f1245cf3a681464319098a25d083661c691a63f09a35190c6425cf989ea3395ee2bc8f523ce8cfe68991a6a2d89669bfa6da2f29a1a684935a6858916683464339c99ae17d96fe19091a662b53674d999f94d8cf564d85367687a9fa62c536362e9a02690a4f6688535b520947e51e949266b9441484cd4e23a81aa2758d6e157a4021a5921120cce423928d9a20c420308094e14d2c86a97f53477afa43e92253138f0a7114c3c5a602d892609c93051e3cc3201a878d4c1c16a08752f34bc82460959f154bcdf3a090a0714bbe19e7d2824a7fa52db30b84768de41eb2f781e94b0c46a1619017015901547dc3e242c9dcd45bcb8699240c7031a4351c8cf566d444fb13e823e15b89521c885e5416c70ea6550573a0a5212aee1b6a168aba2b196e93f9cb462cba7953bbcf526a14ed33b496d92c3cf5a2c34ed33d496dd2d5d5d63d495d92d0e1c63c2a1cd2c4dfae3c29fa52bfd1a63a34a2b3d68cfd0ccc74a0cc49639c58016a2543b73f38a5a70143331cf83b678c91a60ed873e706873e0ed83322bf89620af8a2aa3382ee0c092ee72a4a2b28aa8926484a2b1c3836a3b485f64bd830665f8ea696149634bca4f65a18f5659f48ff17d88fd23bc23e42144b767d989a68084b657a4897005a6ad181def65b743eb07393910f4c2be52d43b71ab8afe0cc870e0fa88960f488ee17d8eee3b986060ed8f561d2874663b8eea3cb92c123fc42a52a48ef0ed874a45b43b71c3836a2de8ee63b48b2e41f8f5619e9c9e4b682ae8ee8fce74883b61d19b690edceee2d183b69de951607281e2a758b05191cfe64c143eb2bf83321d288960f486ae2c48b8e1c3836a2de8ee62d18ed22cb89969b8830a3d58fea5d88fd241e82ae9fb92da05f9c4628082fa43f89462219c2223b87463539b524e29acd0f4c7460f48b2e66d9c521d299022258afe0cc870e2de8b466d283ea0ab86ae6f883b653f8646b198fee41aac2eb1c43b70daa4ce0ed464707281e2a759c2d0fac3321d28b2e66d83d26409c522bf870e0da8ee63b492da3a3a0161ab8f2e6f89b4a8bc80ae67ea35eb0b8572ae890650f4cb2e66d874a0cc8afe3b983d20ab82ce4b686ae47d43d30cc8afe0f48b2e66d874a65f83ea1ab99190face723b4a4ee41590768e543d30cca4f61ab8b2e66d8afe0cc870e72a8e720f488fe28a9c961918b2e66d8ee64b683ea1ae9a1d23fc96241643eb1148aea2d08ba60fa8746a97835642343d32cb99b672a930e3bb874a0f48a2a23f9c9528ac70e0da8fc123fcee62d08b2e2e98aea4b6931294c834ea0548970cc88962d588fe2cb99b61d286ae28a51f7764aa8a65a48ff2cb99b61d286ae23f4b57225874a0cc8b563d68f56661516f3d599212d5e4f63d686ae33f4b0f3d59c592a5cf565414a2b3d4997e93d9ca923fdda633f99ae65e48972cb99b69e68f56a42467b2aea6190e6c01a9a743330cc8eee4d1839a73c8f5673f439b4d18eee0cc934a2bf8b2e1d299b664e96a2a339cfd0ccc8962bf934a3bb839a0cb916ea338b7a1c682be0cc874a64d43332b78eee2cb874a959999e9bf945264a992e03c8b921f2a6160cc8b0e3ed88fe1cf99110e6c71a2de8eee2cb8a2a0e6969e47da566667a6fe0d993ee5a396966ac8a965a4a12a) (ReplayFast.packedGroup 6 0x9e1a7ed5b5c1864f08b7664c9cd62188956491a1221568f066b4556b722a6e265853c30d9836a64c4f633ce8f627114aaf6ab9bb5181c6061dada7261a4607181876a55a8aae1d898412abd56a4f0833a22a8ad24e9984268683022ab8f5620c556b4e587694f0d9566bd476b0ce88aa1da91064e998426559a063d5987220ca48e4489d224f086c671153c361091061a9874a6a148334eb89722539d3221d9d751dac33a22a986a5b59d923ce9d9620c9c3ea33996a1da9e3120cdd923ce9d967389afa3ce9d961a99c963b6836a9b88fea3fb8fd241e906a50b87824f083fe69dac2e1d19bb10cec8820ce8832632939620c98ca55a59d71ab9c9555ac8820ce9ce27648f3a7659afa220833a20c86ae72599ae2a9c6b670f48332a9a8b620c953f1cc9ac520ccaa6a3093f6a2da3aa6b1874a6ac8f5220c4aa7220833a2a993976bc9d912a9c8820ce96d62a99d2a220833a61a8e367639d923ce9d96aef87466be9bb275b9d923ce9d96738870e3b68e3676383aaa33953e0789c3e1e0956a088a07538dcf527644aa7220833a61a9af6764939a4e58f3a76599d621a8da69e489a29f78aa63cd8b2e3b9a5324dca3a63118e35675dd923ce9d965b59af675b99d66bec74a65a59d77648f3a7659ce23b6a8ce6369c3e4fd956a1e087466755af77648f527635af33ce87327655aef3ce9d916b3dd363ce9d316b1e8d27688f3e766483373a8ed274c99722b6873e7278aba3fb8fbe4549a7e1ac88316ace3aa2e08bc6a30a8b626793f65b6996e74b98da75c5aa772587666ec59d754f9bb153ed9760eccf3a65c433b69c833a67583b222a4833727a4f671143b365598421d286b6610873e1b098426a18fea3f4870e3a38b6224188324fd94fa0ec87816a1cf562ae54fb353870e2d048331d1883206a81a62cf878210497b520cc9d60a0ab5620c8782b1a93b214048332758d4e20c88e92aedc9e9b89971204ccfe9b8996d0ecc36a204439f0c1a60d0cec33a1d198410cec33a1cf98410ced95667588aa0e798420ce8f5668183066ee874a1c38bae2ae93f60da8b626869aae702a1950e7cbae2ae836a1b09a066109e3255a87821d29a1a0c083b20e78fea53e9b5d4e9cf564e9439f0c187821c1836a2d8a6e23fa8fee3f48fbe0e7817e2758342037828955ac9d635388ea06aaa42157883255a5a733d598714dccd3a4dc5a5f3ab9051696c9420865a4f9008d6d692c1aeae35a371cc9841686cf5665c58433d09841685c19e9795a0f2318561681cf565b759f73d0874a61059d73d098421cc9105655cf5a3d59d99610cf5676851073d59ce922ad106655874a22a51072419a5a7538f3a75498421cf87460d99c7a5bb9b9129aceda4f048ab7548f3a75348a72299d52a2d9d9e3d49da1229dda222188a67b188a9221c88622acf5276748872189d7a217a6da26d9d362f28a8224d81ca22a888625ea7ee4fd8fce1039d2267548ab1c3a1bd229cb82754836a1c38eda2de9da22299b1668199f629a8a5e441908a3d491ae3f39d9e3c6839e26dab39229dda22b7836a2de8d32063942e3f58fda3d48fbe4309d9e22988aa9b69d3625e88024fd8342103830265d5a072e09d521c38ade67d99de6839e421a99a067285a0f0cb8e8e71282f29f95a070da870e3b68b7a0c199fb78f8b1d67dcb2a1c38f523c28ec6767a6da871a1c22419d363528e32336a1be9f7894a75e59df61da83e1ce9976a3386a671259d799e997514dd9d614da25214ea00514dc53214da045676cd323499a4a75859d7816a26214ba349674cf2247a591f2bc83120d755e32e095e12c8d91e2c859cb77888c635959bf18286194a6c502154929966ac08eb1d59a70a1807a0a0597b2cc86f55f9d7e665e8516146a05165ee4828bc57e7897a23e148a00d18ee0fa18ea23d13bd9be5f984fe13b57e75f9a24d544c35a544593b7a1a96609e523315d8fca48c590311298d3005802a0704c2702a8c72a3146773098ec619d58c78b3857e829562b1df962962ddf828b398b3487a269629df0e813921e80457eb1228c86adf57e766f84f288c44ef8b084ee8b857c75ed97bf5ef84fe145a1815efe14e13ca1495ede15686184ee865577f1de877e24c8219143c782141c5065df850e13c8526888450f88e850e884577f141a88614ca2b12a7c49e2a75773144878152ac15e52a44e305784e15d9c9324278dae3458935203d7e65f897ea20397ed5d8c15e4bf52032d99201368cda23905733a9f968d5c1ce4231e8e49596e1fa87f84f2880564f593a26a13ba26d593c51613fa26558ac77a52b8219368cdae0868da10e5c3660c09aa60e5552f00f952d581cb92ab0560325c8aad564e2b6564a05213da2d1564c52213ca021562d58a827847a7c6558b11984627c8556b09f866239054e300e801e07054c315da26952dc08209e54af26f89350bbc2be0bb42f700b80160bd54ab01e81c1527de82863548f6d1978a0b0962d520d77e94742a700782a6))))) (q (q (ReplayFast.packedGroup 6 0x6038eda19f97ee3a992de07d818617c971e0ce88aa1d2a6da61d928260a804e26d91c261545f317c818618145f3061980e17c93f60ec818661c867e5fb830a3a98f563ce986a61da6da9bf982a630985519fc18661c8f3a1cf987517cc18607d83b225987690ecc67e061c18668d881607d88329b6928226d89e61ab83b2061872e53e833a4fd81861cb89760889ade073890681c85ca17c49771ca818520cd39606148170ec9ac51d9c91215546d7ac582850ecc732061c3b267d81850ecc1f60ec81861d283121b5a82e9b6928266d89b62cc83c627989061ad8202533991d1b5c56601341870ec81f60ce88aa06199324419ce24a089e626d93f63c49cd5061c3b24f086d6061833a22a81f653e870e4a089e64fd89b63c486ae2149c89061c1f64a089e64fd89b6251a6da0ce88aa1d182220618b761c38eda2059aae65199622e48862075a6864329e1243f46d74f0833a22a81f61b593f61d998421c3996a21499d51d9c6d64fd833a22a818620c9a1a3d5833a22a81869fb8fce7489aae6a187666ee48339fb8fce748996a6aba6e26a946d71b588323d09aed221c9bea7348336109d951b5c6d668699691b5c1f60ec88863d581f61ab833a22a93a605b9c9e74c88321b548873b6870e1ab9c96764a68a2a94817639a1226e946d72b287f50ecc6d60ec833a22a81f620593f62219ce664c825e6de488722a81862218aae65b488722a86ae25d81860979a066d748170ec9ac607d8ba6205996e6ed8b9a6559d8e2bca61e66d86ba74b9d9a2c992821ab9a7a3378ad6a9789ba33f8cb210aac2e75c830a3a99e96a2c481707d93c20ce88aa20592821ab89ba22189773d49971221cf526ee9d764a89c9d205d95638d43b31d19ac507dc1f60ec874a22143b307d83b260386071cc88850ecc1f65c783763b6833a22a8b7256a860620593f649198560ec986e9bf888761d8f3a61c43b307d83b1205c1f65c7837656a8302181833a22a881695989e69b68bca2cb987260a8a863ce98769bf87463cd9856acc97a235a9579205c1f619fd86e0eccf5261c41f70ec81f65b787329fe43b307d872e205867e181a6da07d833a1cc93f622a9ace25e80f222189b60ec8975205ca5e181867e2798bca2a0a5662ca8a0652b81ca07d872624caace4968ab61cca6da205833a22a9ade2418aba25fa53604d808218b98ae0d9ab692aec28a7ce9f4a7cca70615a9f467cd888e7779f51297c67e181a6da07d87322419ace03e8e71281c1f61c9860619f89e62f28ab61cca6da205833a22a8a5e0c097ca3fb8fbe0d0833a22a89062814a5f65d994665898e66b09915281dade6b380fa6a09a6e62b8d7e252836683745f322a93f629798ae0d985f10ecca066b583b1297c95625e9d1d281cf3a75d49ab0059ca525dcb7665d9d7a0d98956491a1223c188a70618b76218855a6b448171ca81f5204c9aa2f2467f54f81f5096cff23e9825907dc1f61d286d619f9cee3ce9ce919fc74a9ff86060ce88aa2048f3a3b6836a181a6da0ce88aa4e893aa74c88164fd897a03c867e75d89b6221e5ea72d9f49205e6da74c840e75d873a1d09c9e6af9bb9204e6da1d29d362299d7a25288622e487ca3b6870e0da8b7676888124fda5e23f39e3e42248139b6874a74d8ada279873aa0f9ca20c18ab91b5c74a6b144332418cdd07dc6060ce88aa07d843119fc70e9788fda4308fce43190763b58b962dd88622558ed22058d7635e95624228d2e2978a061b58ecaab741f719f8f3a3b593c22dd9cea5b799721c3a76a3d88fea3fb8fd241e906a24186a6978a7ee50b86d669f9c9e4fd817e1e084ae45d89e698782820a29bba07d8136020855119fcf1e6b144334f086060ce88aa20484324f0969a64c9cee9bf96d673593f6959a61eabf8b2e72f8a861d187ca252a7466de443310c93f619f95ce5b88f129bf96c919fc70e9788fce748867e9da997519fc70e9788fce74881863b6a6fe19f956a65887666ab9ba519fe5e23f591023f38b7621892462558ed2558997235a8d1e3c2873e38eabc2645443395989e69878b2e2f28a8610c95ce5b896ae9bf87461cf8f365b2963a59e8d6a1f2894a07898cd10cc9e62f28ab69878eda2dd843265d88a66b39da22e6830275e87ca25288866779e5110cc9e62f28ab69878eda1c3a6fe1d1873e25d9d7655a99627229ba63fa8fee0c08ea641e906a10c867d25dceda1c38b762e4886225d997264599460c18ea61f2894a2aedece2c749772188b923b6870e2dda76a3fa9e3e43f48132049ce63d49ce9204c70e4f0833a22a89764fda5e23f39d224e08aba3d488114e0c73e6b14ed32558d7125ddac63b4870e181833a22aa61e1cf99fa4e09a727669d7625d89ba86f5a733d4996e75c8cfe26ea8d69b88bca2cb8fea3fb8a863cd8fd23efa7ee913817e037aaad4e0cb76218938167edd2e3d49d314e0cb926b18ada1f299fa76699723ee93821d19bb967eceda1c38f5265b8cfe0c08ea667e5a07) (ReplayFast.packedGroup 1 0xb830e1f9450f155850d19fc77e4d34607383a2e117ce60a4b243b3370821a36d433b36c822107dcb320f141870ec818661c85f25c7872e)) (ReplayFast.packedGroup 0 0x7e715599aa157476b)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(4,246989877151181639122422788),(12,11979107934351),(19,81454),(31,7049264363806857),(33,16313948932745),(38,577126495305366597022732),(40,27023192721),(43,86580),(46,11565176787588),(49,11977493651082),(54,4330502426412212745),(56,7614145052117161),(58,9998689913027089),(63,9291426235685385),(66,984109663875323186975876),(67,8177644760814215),(78,13766483845257),(79,8460704186473646),(82,2021521471400058893),(84,28642218644),(86,1533938089839831048),(88,8811378329066123),(91,8493479464608353),(94,58550957),(97,108628),(100,1007151529888315349514),(111,27425579149),(113,47011495),(121,295422652465552198423297550),(122,16524544678060),(125,29703875726),(126,665327331016819347974),(128,3826312857559310479),(130,14664815962777),(131,64309897),(134,105667),(136,14179607584911),(137,12392769592971),(150,10103414633011208),(151,3981131762121233),(165,12528190827145),(166,33216123572),(167,16863704746637),(168,14044990873741),(169,1182781566487657039338122),(170,11407790846519817),(180,203411527983025379720301572),(184,4367980190405057186),(187,2079664646142489),(188,28501422229),(189,28501420679),(190,7894105642318888),(191,4935164522405384),(199,4582844745842440717),(201,305071053644831502460243746953),(204,66975412),(205,10033596720490504),(206,617697189192352748854124687),(209,16309915047562),(210,41621939238),(216,32677941928),(219,15147331832453),(220,16797136145029),(222,2227144200726772781097),(224,6838640511356036),(225,16524814698668),(228,19524392069132),(229,5845323887116),(230,24199113355),(231,9859946634293777),(233,32125832847),(235,19657937923086),(236,8988677133917858),(237,38275399197),(238,32946903732),(240,4277589541349825160),(241,21381065870),(244,849632958894326690321),(245,10774259677816338),(249,25011775122),(250,2181821332927033873),(252,10280715588489253),(253,20075359784997),(254,1025597568283200200196),(259,30253334161),(260,12392635386500),(261,15692245061797),(262,15691170269828),(263,15692244011652),(264,15692245060228),(265,5408299516110053900),(267,115369),(268,32273443016),(269,10351220965264902),(270,5280754788997532676),(271,12530342776454),(272,15829952975015),(273,15828877659782),(274,15829951401606),(275,15829952974470),(300,16522927244945),(301,32256359976),(302,5378642594998538279),(303,25144677932),(304,31320526473),(305,31317904009),(309,12805221734026),(310,16105367754923),(311,16103756617354),(312,16105367230093),(313,16105367754378),(315,14316511207469),(318,2021451102655880713),(320,22860077101),(321,31720032301),(323,61953188),(324,31720020013),(333,8319476780027949),(335,1018473647945519507741355025),(342,7442766773364734481),(352,5992769762910255),(354,8378010180539919),(364,5118802502559740948),(369,3284965267565465116),(380,8319617180715068),(382,20217631100425),(383,8813030826407605),(384,12806297577106),(385,14308846368816),(386,16654588274322),(387,16655125145234),(388,16655125669522),(390,16791486146613),(392,22295892517),(395,5851895661875741),(396,16317833628297),(397,13766481745545),(398,4401293652019929124),(399,8597238736513573),(400,17477321117724),(401,1749969175347739153),(403,34150123129),(404,32931145362),(408,32126883471),(409,7755433906367141),(412,29968112265),(413,2111632497415573007),(414,6677211658778),(415,17555864247454),(418,32527967895),(421,27295046827),(422,59091651),(423,10068163423646225),(424,1206513735508808806535335),(433,3418389583510041),(434,7895894081202784),(435,15416560737320),(436,42159858717),(437,27955369608),(456,12392885151790),(467,31719972909),(468,32405560003),(470,32005804145),(473,4258587570662873732),(474,1163827537165161588667027),(480,88108),(482,11405519212284420),(483,11407237199202829),(484,5840366359381545476),(485,11406619798702596),(487,1140123200426818990326938),(488,2995972831717384),(490,3844292071432464516),(491,14872049166469),(492,15696548434117),(493,14595962014340),(494,2106899606564699736713),(495,16040144767620),(496,17479759387694),(499,2198916836179791387780),(505,8319547655673000),(507,4041781941739218973),(509,3418942158421533),(510,16588953965708),(515,1003045390994649762524188),(516,30255718089),(518,1044117533582411706900),(519,32256344616),(525,16524004139688),(529,10281332988987913),(530,6556685844697253),(531,15970888681608),(532,1389223531295028241),(534,16593130200719),(541,8988604112405666),(542,4331351606977702032),(543,8988604112642575),(545,16589230005905),(546,8459120813904016),(549,24199113351),(552,32271061032),(553,1948375227972729361),(554,28507678796),(555,2093475991198667276),(570,16588959996561),(571,2021310365301480969),(573,8460566472513707),(575,1126334332071501910554),(577,108713),(578,2217290571306489671732),(579,2290613471667301393),(580,14041762306692),(581,8949222596700200),(583,8953355317907118),(588,16383207118022),(589,14321487285390),(590,16383207117966),(591,16383207115918),(592,16383071587470),(596,20493046666767),(599,10281332988987908),(600,7259960962522765),(601,32405533329),(607,27417975433),(609,17556672978634),(610,28103220877),(613,12531129412660),(614,27836912270),(618,27418237575),(619,8495405637407428),(620,1118157802722487996950),(624,2678969353654309),(631,19251257945105),(634,16036111405223),(636,14385500985993),(638,61950092),(643,14521590422153),(648,11970670340647492),(649,11969020128410137),(650,32260014646),(653,32935078037),(654,32805067465),(655,15147331848340),(656,17557209582734),(657,16796599290004),(658,16797136160916),(659,26891067529),(660,31856872077),(666,11067432429975069),(667,3085761198471752987665),(669,4582000870678620181),(671,61168807),(676,66968787),(677,12388858619920),(678,17475984998942),(679,31317904013),(680,16042560686760),(682,11839114910345),(691,61165193),(702,8390129546748476),(703,64340660),(704,16522783285288),(705,3717522917297265695),(706,12527379213848),(707,32259490356),(708,16799263389704),(709,6026877271229082641),(712,2960719208271909),(717,16524545202344),(718,1996002546301737705101),(719,12805221734029),(720,64084028),(725,16513920678936),(726,3418182885061137),(727,8459665862057000),(748,24202299093072),(750,30256771280),(751,30255717009),(752,59095256),(753,59095248),(754,59093200),(755,12814822678501420),(756,31320001161),(758,7011619336587609122),(767,34122809884),(772,3746602165178009931815),(777,529875304121149771747844),(790,10281059184822788),(809,7931148401453197),(815,31329689737),(817,4367979984651125922),(823,32273436840),(824,8458015786717726),(830,12803069782666),(831,32260022326),(833,8670639898856598),(834,32936921749),(837,27291900075),(838,8812479994763946),(842,8493750723630730),(848,6556273527836837),(854,4331810446246236837),(855,32274487468),(857,59091664),(859,16588953962641),(860,3811454284453059009050),(868,2226677025043123094682),(872,4367980121420816034),(879,3241089569141268),(884,17487022103726),(885,16448965138058),(893,11842745355919),(894,31734471363),(897,1660425014953128468),(898,34288797329),(916,13766353039497),(917,33752991924),(919,8953346582928424),(931,64334004),(933,16868813678772),(934,16383207119558),(935,13491067975685),(936,17479206497820),(942,34154303528),(943,8988394725660298),(947,6561154026619312172),(951,4331667643009419404),(955,16723036162692),(957,8847113526539938),(958,34288804035),(959,6561154026617987628),(965,31853726349),(968,27702433451),(969,26267917806702),(970,11565311006345),(973,34291182830),(979,16522783277096),(985,203559),(986,16310720352421),(987,5532744849849584644),(988,15692245060237),(989,208749),(990,4474264344095261),(991,221977),(992,17484849672720),(993,203529),(994,207625),(995,5857215541300956164),(996,1339517746444584129046),(997,201485),(1002,219921),(1003,14041903602308),(1004,204565),(1006,12528182637079),(1007,215833),(1008,4263158245243418),(1009,219929),(1010,10387092936347664),(1012,213789),(1015,219933),(1016,221981),(1017,8847525982609613),(1021,219935),(1022,16517670421050),(1024,201509),(1025,203557),(1029,969752721797568010761),(1031,6996807129196185644),(1033,34131198488),(1034,217897),(1035,199467),(1036,7121680921),(1038,17484851757080),(1044,4155541796699674),(1045,8072368540183188),(1046,8326480673305),(1047,222005),(1048,211767),(1050,215863),(1052,222007),(1054,213819),(1055,4296555239849501),(1056,181051),(1057,2021310365301481487),(1059,15965241806889),(1060,201541),(1061,5858627669931890732),(1062,207685),(1063,32123213455),(1064,7732335187937758230),(1065,17487018428049),(1066,32811061256),(1067,850138490570293909512),(1068,32125048458),(1069,32140284588),(1071,3609013347925107209),(1073,211791),(1075,8949220449216536),(1076,62738599),(1077,32405565647),(1078,14588969297037),(1080,7473128781458061),(1081,215893),(1082,3772022542762839172),(1083,219989),(1085,7444104811786046486),(1086,7786378383466204182),(1087,7516303143849202714),(1088,215929),(1090,7083676930625537058),(1091,199535),(1092,208745),(1093,188199),(1094,201581),(1095,13689750181400079),(1097,32274470565),(1098,10281065629633037),(1099,12530075127439),(1100,16317296233608),(1101,6556823552086183),(1102,24202299085329),(1103,4300610226383391),(1106,203625),(1108,9857678891561489),(1110,17555867407561),(1112,32928518309),(1113,8949216286369820),(1114,188269),(1115,8318177033165452),(1116,11407237869474308),(1117,10915890115400217),(1118,17484853329950),(1121,1588262417285523468),(1122,24202298039885),(1124,31987407919),(1125,4439367835569164935),(1126,4185188839238423078),(1128,4584115512064662056),(1129,115413),(1132,2309849961116699009165),(1133,2995972833294873),(1136,2292129223620727343),(1138,4261094912966173),(1139,2960444330364965),(1140,19257708261908),(1141,3418941756815889),(1142,25854794584149),(1143,3699591022661129),(1144,4402419562538360844),(1145,2143576214866006923304),(1146,7826077127374507),(1147,2697482933075846384132),(1149,605626866778567735608170122),(1151,16384952213190),(1152,23380213668425),(1153,13423693340815),(1154,17487022115502),(1155,1035021001272032513551),(1156,4348696605968915089),(1157,4758337853920645636),(1158,4330927113710350869),(1159,20218437193225),(1160,6489131342073188391),(1163,17482178687564),(1164,2021310364764610575),(1166,31316856454),(1167,8458834101461020),(1168,45120029),(1170,3824198903642761244),(1171,10492577332614666),(1172,8811378325157022),(1173,6379935585079940),(1174,32125832838),(1177,31733925933),(1178,44125839),(1179,16448965138055),(1180,62738085),(1181,20217631886863),(1182,2994729975557140),(1183,8177296161661481),(1184,59089049),(1185,3359310861627470141453),(1186,31854512684),(1188,2805926620675386122255),(1189,14596634151561),(1190,11704902686760),(1191,15486080590980),(1192,2038411895760502298),(1193,12804953034383),(1194,4584113034940928016),(1195,11564224892944),(1196,16520106039405),(1197,25009673871),(1198,4403830235964938812),(1199,7189446851319836),(1200,1025688344169342310921),(1201,30254926005),(1202,31720032316),(1203,16034633436815),(1204,44648588),(1205,8385296055950863),(1206,10281058110280196),(1208,8530109511592084),(1209,28501420683),(1210,1913118077396995599),(1211,14312477335569),(1212,19094610449),(1213,3416945937627673),(1215,31452124810),(1217,7259960828305030),(1218,7048439057683078),(1219,16452051345033),(1220,19596479599124),(1221,12596075837464),(1223,4400728506266053145),(1224,5567385060534812),(1225,16522770964508),(1226,16517670663196),(1227,32271032348),(1228,1035018993563531759119),(1229,30112508956),(1230,24989955100),(1233,8600685085300936),(1234,8318657934755985),(1236,34272792728),(1238,1201699009557243511280302),(1240,1847706388204150333961),(1241,6676534802969),(1244,4367980190407951522),(1246,16524007526565),(1247,15692379277956),(1249,15490522110117),(1250,62212749),(1251,310051837503216046058445548164),(1252,64343764),(1255,8319482700290121),(1260,12392635386505),(1262,16860476164749),(1265,4296624496727071),(1277,28491950096),(1304,3377775690885187002919),(1308,3357094069227513374),(1311,23124058253),(1312,3970782160059717797),(1313,31320526470),(1315,3825397648589872149),(1318,16521175820912),(1319,31719971370),(1320,16867600208040),(1321,11416648217),(1322,14041903602313),(1324,32125833383),(1325,11358212528261),(1327,8494098489643693),(1328,3068292482136298511),(1330,28642215577),(1332,9998210895723034),(1336,27425580685),(1348,2273100658112838574729),(1351,2994731587744273),(1355,27425588877),(1356,11429480550953),(1357,14592726067728),(1362,3609223353591687177),(1364,4330643164830638093),(1367,3100011436192793),(1369,32274501292),(1371,7471477626825246),(1376,8953342545424912),(1378,4185190836398739982),(1380,16790406096941),(1385,17478938028060),(1400,8811583144565402),(1408,1750498181369313814),(1409,14680278366460442),(1413,9638992945679),(1414,4349824847984285841),(1415,22279223282185),(1416,25091881586725),(1417,2264094128876231427234),(1418,32397664910),(1426,5848545638937),(1427,11704603003941),(1429,7444104398663094806),(1430,5992772711762980),(1431,16448965138603),(1440,7471479773227054),(1460,11422413334),(1467,4261094912966170),(1473,32408456912),(1474,12528158519831),(1484,1959036858785806447640),(1496,31452124813),(1497,4348802642275293355),(1498,32260026934),(1499,2713257416342033),(1500,31720559756),(1502,4258587494409583121),(1503,62496963),(1505,30253331089),(1517,22860036141),(1519,22860036653),(1520,23933823029),(1521,44648493),(1522,38394411545),(1529,16789600790573),(1530,16036109568655),(1533,2290824721524350484),(1572,7471477626563102),(1577,2715964655925323653644),(1578,3716887931460264463),(1580,2714739674823610618889),(1581,2715964798449518404138),(1585,4293417954743442986),(1586,59087513),(1588,27425577607),(1589,28387460262929),(1590,5438644695569),(1594,1958964095570115061790),(1597,12529940123279),(1599,17484849672208),(1600,4150501799161319053),(1607,15483263068296),(1614,6415535501550220),(1618,16311526184591),(1622,8318177032639689),(1625,32243761692),(1630,17209580414122),(1632,1588048768432087560),(1636,23380884732441),(1637,15147331820165),(1638,4263158245247005),(1639,32405567689),(1640,8989020060222626),(1641,27955371141),(1642,16035841395341),(1643,8322989976095),(1644,16593392079502),(1645,59095193),(1647,2254868677379136496693),(1649,8458844034624112),(1650,15490524457101),(1651,16798722609237),(1652,4006951489757083307),(1654,4330647020654350893),(1667,8317901749967524),(1669,3699788614818142854),(1682,14111831577733),(1683,4348943242055998097),(1686,16382399448718),(1687,4472201145499162),(1688,45665790484),(1703,2217814469500096039574),(1704,13449173369910831),(1706,4256187252598905352),(1709,9856644067895313),(1710,2182738399456432652),(1714,10386267629963785),(1718,2996169743511343652),(1720,34136939548),(1721,16042568034504),(1722,3826243863183645724),(1766,2217290358132473084429),(1797,16516865353756),(1798,24474890292),(1818,4584114276991792182),(1823,13449173917015599),(1827,7930736219359372),(1830,31720818701),(1836,2309849960698871880324),(1840,2217218724401391112250),(1858,16524007542981),(1864,211743),(1874,2114708356470792),(1878,27418237485),(1887,11701114395148),(1888,11690376976909),(1898,34154332281),(1900,34154279009),(1901,29975201837),(1902,3356741605425482884),(1905,5922471102452356),(1906,58550948),(1908,31855302285),(1909,17487018127472),(1911,62215821),(1912,30254925972),(1913,4367733418503521393),(1914,14038132087309),(1927,8326479101469),(1930,3753896878680609340),(1932,28501960856),(1933,12392635386509),(1934,7332188635869841),(1938,16860476166309),(1939,30255718093),(1941,6907838317230127),(1942,1108825958292836601350),(1945,8319617180719780),(1946,23129574037),(1951,583823376663746712643590697),(1952,44620333),(1953,12530342776463),(1958,15972892756009),(1961,2180251554469187443212),(1962,16522926196369),(1965,4204719950711295108),(1967,32808217284),(1969,32405567695),(1983,17486997156368),(1984,2051487104606995819654),(1985,16035036089990),(2006,4330504908779606580),(2009,16040145817797),(2011,8458015777018396),(2013,16039071025805),(2014,16039741299332),(2036,2198916658883004014218),(2046,17484860682810),(2047,31718447149),(2059,15964967063597),(2073,16448427479207),(2078,13237654558633497),(2081,17556679805063),(2108,591091127054757292983495197),(2111,6051482317332),(2113,1127379202644571864598),(2120,2784864855931409),(2121,5849216727577),(2132,32140284584),(2142,2183829458319076905),(2148,11284102795815),(2156,14321487258247),(2171,16524537583269),(2173,31326309001),(2178,27425327757),(2183,15965778661421),(2219,3681070253720017546),(2266,8601373761398897),(2269,14038809516682),(2270,10280714513697284),(2272,16173281397397),(2273,38400704026),(2276,16868545252552),(2278,147225),(2280,10878244114462),(2281,8495681052187332),(2282,59087561),(2283,30253355662),(2284,16383207117454),(2290,213845),(2291,8460704180426383),(2292,22860613667),(2293,15489719176334),(2294,16935246204054),(2296,16447354001037),(2297,17478937788980),(2298,16447085301389),(2299,27295045803),(2301,26486067365),(2302,203589),(2303,16103487917711),(2304,28506688165),(2305,27432946341),(2306,10387092936349736),(2307,26488164517),(2308,199463),(2309,2310120247737570400922),(2310,156453),(2312,16524813650088),(2314,15696548432516),(2315,4087720777101844),(2316,4241209726855632538),(2320,8460704723594926),(2322,26757124263),(2325,4511425704497862283),(2326,10316724192172072),(2330,12389946041485),(2331,4511953607518925965),(2333,32677140652),(2334,151333),(2335,16524545479372),(2338,32808217236),(2342,31858448013),(2343,16524545476653),(2344,16868545252520),(2345,16524545215656),(2346,11842739051140),(2348,14041897835146),(2349,12674429190720552),(2350,8953355323399339),(2352,28494080647),(2353,28494080651),(2356,4902736579635454472),(2357,34291176167),(2360,8952248132747318),(2364,8177645703238280),(2365,7933291039),(2367,11839114384521),(2368,26488166565),(2372,146201),(2375,16797136956100),(2379,7190004537305741),(2380,8989294401258658),(2381,7048439730082438),(2384,19661164658193),(2385,16035842445477),(2389,1034820835041950834692),(2392,4259569152805868092),(2393,32405567633),(2394,10915271640109599),(2395,8326472806934),(2396,8326479624729),(2399,4472477100292630),(2402,2127814148288427030),(2404,3500503712831706249),(2406,8423450695245967),(2408,4263158238950425),(2411,7982875949593),(2412,4902701257823887886),(2415,5921439907648134),(2416,26749511816),(2424,9997661133616145),(2432,7367231530934409),(2433,5844736329932329),(2436,16248049867460),(2437,1659437721558722568),(2438,6058736368154),(2439,59085457),(2442,38133316116),(2444,4185190698962670092),(2445,17005043355816),(2446,21318889917465),(2448,16868545243304),(2449,5921439235773062),(2450,8318658069502604),(2451,7930736218300049),(2456,3970782161138690180),(2457,185125),(2463,14041896262276),(2464,14595962014345),(2467,7754883076790411),(2469,7568867561991580686),(2472,6507146016273242156),(2473,11839786261130),(2480,3608801138037805592),(2481,59095241),(2482,7047339142091398),(2484,15695473642125),(2486,63292105),(2487,1135511821040401456898184),(2488,38401764895),(2491,13237654550507049),(2492,28507736741),(2494,15489719147655),(2495,34288812751),(2496,16864778488461),(2497,14595962014349),(2498,3811453721503374023194),(2499,17475179919384),(2500,23376050819604),(2501,11839114910340),(2503,8326479100442),(2504,16864779538629),(2505,64343732),(2506,16868545237172),(2511,16787438856733),(2512,7471476275178013),(2513,1206513730503194569358874),(2514,14537478889829919),(2517,38394411542),(2518,38400704029),(2520,16313948932740),(2522,38401752601),(2526,38401752590),(2527,4602343361617167522),(2529,38267547167),(2531,19735533097489),(2532,17555867409094),(2535,32946890917),(2540,30255718603),(2542,16592591494831),(2544,11841933744778),(2545,14038137640073),(2547,1117092803933618056209),(2548,8493540665006216),(2549,8949356814429200),(2551,16592452820682),(2552,9776991838734),(2554,16860746704530),(2555,38133316108),(2556,4472477100292633),(2557,17479751463960),(2560,6415940951764020),(2561,13766481484425),(2562,14041762306697),(2563,1071571583011992658964),(2565,8213862748890262),(2568,4331880128472752271),(2569,12006270256068668),(2570,16103756617349),(2573,8952248132759136),(2574,8949357888204312),(2578,30252806801),(2580,4439755275993715350),(2583,10878109904407),(2585,3419216088935441),(2589,2216966312135189620779),(2591,8317831791015984),(2592,17555873963721),(2594,150285),(2595,185097),(2597,7259957204163206),(2598,5282166917628467244),(2603,8457055314932788),(2605,63292109),(2607,4264467271268889),(2608,59087505),(2611,8322178365977),(2614,4263158111562269),(2615,2254038814370380943892),(2617,17484843630620),(2620,14389802781321),(2623,8952247864311860),(2624,14321487269511),(2625,10280714513697289),(2627,156425),(2628,8952246259699728),(2629,7858094723834383),(2632,16455286217899),(2633,32136582823),(2634,10351839440555526),(2635,8598475693652016),(2636,10351839440555535),(2637,20218434833935),(2638,6489131755068493864),(2639,6489096157701104168),(2641,14179204931727),(2643,16589222912648),(2644,17479218785320),(2645,17484855963688),(2646,58544168),(2647,8317002859962413),(2648,12252776573075),(2649,12530342776457),(2650,15828877659785),(2651,31602348200),(2653,34150112302),(2655,6561189349643294764),(2656,16448428265639),(2658,10492439491008010),(2659,15829951401609),(2660,8460567143602344),(2662,16378768200327),(2664,16036109831814),(2665,4602519490029769378),(2669,32946874533),(2670,7048441742037636),(2676,32946903764),(2678,5552520258376716820),(2679,32927468164),(2682,7189454645172868),(2684,16310720350852),(2685,16311526185131),(2687,16105367754375),(2688,32677944012),(2689,32930621093),(2690,16868546291916),(2691,64345812),(2692,2346562741221358864920),(2693,5921439236297348),(2694,16868546287796),(2695,64345780),(2696,5047132829430066196),(2697,32274501324),(2698,16524545202376),(2699,16105367754383),(2701,16310719302276),(2702,12874612557964),(2705,16242942237348),(2706,16311525660298),(2707,8670639898832007),(2710,7931148401453188),(2711,4006810749039628455),(2713,34157218490),(2714,6132957785692806),(2716,30645766805),(2717,32273978024),(2720,16311526184586),(2721,6132957785691273),(2723,4510191360280966285),(2726,615269874266103822182608022),(2727,2051487103507484191878),(2728,3736100264967216262),(2732,2183831177381321289),(2737,16524545215688),(2738,30256766665),(2739,15489718362759),(2742,34291178679),(2744,185157),(2747,32405564111),(2749,16315023724741),(2750,7189385120389764),(2751,32405565585),(2753,16593130197649),(2756,17281526635188),(2758,16798347274957),(2760,14114515919496),(2761,15146926024837),(2762,3970782161124006538),(2763,6133578140294794),(2767,16588946611340),(2768,8495679036007052),(2770,30254930577),(2771,1588262417554745356),(2773,16588946610312),(2781,28642218677),(2782,16317309628629),(2785,16589228957329),(2786,4583128694715855381),(2790,12392635386517),(2794,2309849960703174187652),(2796,2356363878522562372770),(2798,8988604112669841),(2802,8390194910039181),(2803,2217218090951038279721),(2804,1140123200426475392943258),(2805,16383207119502),(2806,16383072362129),(2808,16512033276432),(2809,14041767813261),(2810,3608800588128596489),(2813,4830535838628321796),(2819,4309706535677499977),(2820,6556824359492775),(2821,22457687686),(2824,34290130107),(2825,16589230792337),(2826,16317849112744),(2827,10915477798539807),(2828,12390349482628),(2829,7444245754626742810),(2830,17273598859435),(2831,2473829706062095981060),(2833,17273598334602),(2837,9353914753549),(2838,10386271933336068),(2840,6489025786398395913),(2841,19661703626254),(2848,6344891878938756),(2855,16522770956316),(2856,1995876232958808756356)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s31579,get4 s31579 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s31579 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x27e815e1a48e425de89823b3a2e28baa2ee37a98f93b3c9fa1a4977a260878202a8e4261597ee48790223e299321478cea8938ff23b3a09564ce33e895825601781021fa88027dda32d3b3c57a4b28d8316797a9260c0aa39089fa13a99168b8a22a8baa2ee37a805e2118cea30d8c763ff900e4048f0a443909a3e28f768bc91723b38c428b780927dda42a1fa8d6604089822558d823ce9da5645c0aa61598ea8d5a34289682560178846403909a3e29172040a3321fa9f7563ad21e15e901a904900241085e6095a24e211a33d5dec9fa1a48e424b2815e5dea2e288aa2ea8bba26e37a98ea13a98fb070984a024888e8b758eb017a2e2211900e4268f8a45ca2de7dd87ea633a0aa029824204058e71249755636c25608fa0b9633c4924b3577b61589fa1a48e425de9755630cf3a62158af4b58c1e61d57ef8d5851e89646931a497ee624d8768654ef70f88ef6b1158778718782147a155445c7824b298768d59116339859e1375877147a25a61accea44557ef4b5a196307c4ea5fb8e1230757ef8d5a256487805e91e91ed307c4ea307a25a5e0d21e15ea409307c4ea01791ee3ffa412487a1c91a4c69230797828baa2ee37997555e0d85630786925d54c1f30787821248def5fba201307c69213a977a5e08c1e3218dee8ba8f0a928a2f137bd8565d54c1f89ba2928a58dee30758573848dfe8d54693855869286598431e0982b147a1c5603e0aa147a0c15fbe26e147a2911a4cdde13a977a5e086923074c3b01791ee4048f765b7823e8b7a2ea8bb8c3aa5f56df82da0aa831a0c230e8efd307e26e880a2928a5a09a211a41a4a446934b285921a4a22a896a09615f97351a4c4ea37792ca01786923078c425e796de5fb469327a86923218446034815e3af982a6038cda27689e2a44580f08fa9167ab980d60ade1a785980fa148cd95fbe2ea5e8cf0a8bc579f8308f0a832491324492c95e0d2ca4b3a16d5dec49285b56df08fa55501dcc3a01d845a02a8802b16a929368c236421482702d96dd0c6c0be1258c86130a96a04c812a20988420c68ab23358eb636857773238d0e8fa859a799844e1d58dc95c7c4561478c363b3857a455915e9049006a4a800225756e30d5a535125c0be12596e1587d61eab88de15c5d096587524f20aa405001d24e001a37930ac06230a9216a23a93d20ec0ba04c882220e9f015b8c07a09d9eb53e3c88e2704cbb0188f8e45c4c1315a8c7232e9112304511748791164c4529308f9291378cde2a4e56df09c81315b5cc529b456cb240985d5abd79a60f81e25c5569b062984959ed41250a8d7e50f5677509974a03d9821571d43660c80f256c4f932af8f91531e3ca480526f249a3cd496c1d660f818a5dd4a0749b9259204cda628143132bb881107dc31207d4d13344aa2d4d8d36257180f656f547753180fa51d53f34f881e24fc536303b936159ccf3a613563b9c395b5585d40e563974e6369745578d5ce50a81e250455cf07381d25e755cb5c597121e1971d2ddd95e2dd997156ad8521e1983955ecd021a5956f91584e555ad5ca57387865714a6f2188a6d4afd2be5e08d3261252bf34992bd558c556799869690c553f3498d3275950db7ee9fe62879ff5432d47e4364a6f2e690fe3fa90ca29b54fb7a0a1c521bc86e4bf54cf146a15539cc0f239c54af3ce946923dc4ea23d546334c913d50bcd2634c96bd23ddffe140ab7a23d42db0b782d922bcd3222b53c306aab3d4eaec567f84fc33f081854e9e1ca161a1853f3c86a269a1b23f353a37e1a2e2200a2dd08cdf8608ca0a933cccf202a8c76161939710d911636151b306f8b8646c538706aab554e0d6721e1967507dc1f666d534f2b88b7e94793469018c4612a533303c80f65844ca72b88b7e66581b60e68ca54c4cc7651852df55b98911f3d77e1f3479330a87914b6c46ab18455b25585593bcc05e4b6478f226878d17fcef217f4aab09a8aa9195c656a814a272db8a2545cc06245c512b032ac152bacc2e44a42df2ba82dd4b5c0927de52473668d8e369821a306520f286a0f144fc8825de51073b6913d430c5764cc508b2529ab903acb7a03a42ff9f8961608f82fd41dcb7e2b88562155815eaca4ff3240858e4834fdb94093853f5c5621548d3e1394fcf685827d3e9d13a73142db271995a042c872054879a27182da0424f631de877e6964d7b35e838257849af1e689ad1ebc21a26f977d0b7c2de1eb4f131668dd90c9ca0a0c947a71e98a453c1c64a17c4ed36f69b3610a99e53b2c8ea8ea9a4d39cc9920994b932e4a7090e4c18e0b0839138dc89a8a143934c48391383c02a1134db763a98f936cc99e3a64d7b084a6f929dc2ce29d4d77333ab0534bcda666c4b771e1994d2c7cb82267a6492aec4de00684192abc0b64c14aa7839a1ba287a1cd297c80286e413f31e813e9084a072908f35162e0aa162a2a125ed2d682a4977626947a67b99f2229c956229483385aa1a211a9f39205c07a18d81b5) (ReplayFast.packedGroup 6 0x17297a901bdada11b84567dc4003865807661581c6390806e7d080025fb83be893837eaf596ca82543bf00097ee01d81c6390806e7d09856147a33e0dfabd65b2980d0dfc4ea2aa89f9000e15687281c6390985601b89fa1e081aa50d975601d9f42220837e0ef8c363bf9156457a412401895e0008496123a09a091a2890efe33e091a0c10dfc9fa1e081aa22092ca05783e20df867226088ba23591ea0ef406f01b982a855406f0718e42615807627e92ca01ba256896a24e7d88ceaa02826a82597563fc848e880406f87281c60f2857e39098560fc822e6129756049983212384a6258895a179904a4108f66443806e8a4a932830406f2588cea01b894a36243f327e807a244406f30d89628a2a0ba02ca45a0fd895e8c9806e87d83f115fc97e27e43f38cea28a84b9e5a3428ec68d143cb01d9f410a7cc3633a83ca31d857a5c7a45a223895e0fc9f9a000800a01ba92a7ca901a342910a3999fad071e1ca27e80764b281c613a829e27c9f610a7c4ea27e92ca14789f27e941c727e81c623388b6231888261580764b2815e1e081aa0a79e7279ba2567d8a24a33a8c3234d8f7641391ea0efa09615f85e10efc59e0efaa850a7c1c627e88c6220985601d92ca0a782d65d5898212387be83087968a449835d5848e1efa29215e8d811efc982455915e90490060fd895e8a18002125c57aa4a42d722089fa231829e6158e3a27184960b5896285b87be260a45a45583f6904a93682d42d7129a8050a7dfa67e6962226041c701d92ca27e815e0719faa0a4c07a09d81b5071c07627e81c609d9f41071d85601d92ca27e815e28384ea06d8052022807a0249f627e99f2a7e691ee30d900a40490023ec8f764449046260829e7dc81c67e586260a482d61e18de22bec3fa7e84a0f1e0a9ea01e898b7d8851e7e9496315e857e826495b31b8c768a347bf83087978cb862ba4da47a0fd43fb1648a7d0dfca0e776429f15e85e101de1960df8e420a789fa61580768d097ee095878206a943501dd8560df8e420a789fa4b283fa1e0862a01da2568938cea5d58492880857a3fc97aa167a09501dd2ca27e829e0df8e4261583fa1e0862a220805e147a33e09587960699756124a29202a921e15e807640897aa8cb8f8aaf6810261787ea25687be35998791e5c37e27e829e39098560fe8782147a33e09594350fec88213a81aa50d8256893a33e33a86910dfc29e22089fa231837e88aa2ea8bba2de30d83fa8b9880658743fb0df89fa0a788b6233a2ee220a22a8ba8cea3798692262a0aa231a2de1dc8c3601783ca258a26e31da9360fe901a185909244287963938e6a2868e968bc49634b289fa0a788b6233837e7ac9eae220a22a8baa2ee33a8de61a484ea1648961270c77a696498b13a9eae7ac92ca27e859e258d1ea2cf469330da89a211437f0a789fa23388b6231896226287820df97ee270a252892869282549c3147980e8d286928cb498b27e88ce22d88c622084ea06a898a8d3a25a8cc88062704963615829e27e88ce22d8afa1e097ee0df9842825823e15f89628808c2b3f2921d258cc5a27598e50dfc78249998564b289fa057826e30a9e6e0df89628804c2b1e0926661592ca27e815e1479ede0dfa292258d11623e859e258437f4a9a3fe32d837e90c4afb615829e27e88ce22d88c622092ca05784ea06a898a8d5a25a30d88463ff90129048f762f38d363398c2a8a58afa30e8c5b124940d30adee67ba80aa10d856647a84e52bed8ce4b2498b13a98564b289fa0578afa79c9e6e895a24a33a8c3234d91563dda412413921e4a4a202262a0952bec4ea61592ca27e815e01791ee3ff9012400a4123dd904648792925b789827b79ee28a4898b32d859647a83bf0ef9561260cc363bf429f0a7989118acafa5fb862a895a2528938cea3088c6e202a93e450a412443921e37b8982825857e2408d89260c68e44b462b017851e8cfa34a095880a30ba93e30991464538dee4008f8a3169216185980e8ff912e1a1a312a87862a8d646932018c290a7c69238e89fa4b284ea0a79856260898a8d5a3428968c36095805e955498b61584ea63a898a361a256894a24e3088256202a93e444904e17b4d8761584ea361a33e8d2880a30b8ef2999a93d361c4ea0578c3621190124448d8616580ca630988a3af844e2fc8c92b0884e5361e28e8a2880a3784cb7165ab2d260c69213a89820a7c9fa88aa2ea8bba2e630d88463c290128bc911237887ea201829e8b7498313a869227e8982872898b615898a895a0c28d292929068ef1262d85633a898a894a0963088c6e15f92924129042452910e32d8f3a361498b6158c3621190124009112411929282f979e37887ea201829e82d498361584ea1a48e3a27e89828d3a25a26297568cc88064738a1a241498361584ea1a48e3a27ea156260a34a30b8c6e3bc9012444a93e92d87ea201a35a0a7a32d260c9fa09b84ea30d884640491125d586ba57187eaa4fa1c11a4d2ca)) (q (ReplayFast.packedGroup 6 0x8e44e4f3938456119a251393e20211ca28d38dc7321984e131d187bd37bc5ae34d4deb3848e228cf4c8b312a4212eace12386a3490c8e1c285b908681d410f34385a64c18de237683220438baa322aa4e9bc4d8b362a329378c5a69664d8b82d90868a14d87150a3e1360cda60868d9a36399a247d46a3369821a3668d8e2e99246668a53228486a11d8c2221d8866134de1c2119a16d344eca22bd86bd335ccd6829856a8264c1382fa0a6830a09a33b8c223044cd715b94c132ddf1e15b9f81326c256092a041320cc7a3128cd931de09682c86268184c6f6369f9e0919f1d13ec4fa81d4c5b49da251195cd0e3238f11163c082771417b197a9b5000c58e05ea2ea000a2ee37998863c28f3a8bc988a195873e1cca2da33f981617d865e5f44bff7588f56755458f0008e3a3128e4205ea2ee2ff89ce26889c6275849e3368c8689b88fa1d1874a088a0aa1638c3b5c095ce5044bff38e8e4205ea2ea0008c3a493a2de2ffa0262268c5a61189e627696767e18a4e2f44c5b3d5984d30ec0021278e392ffc08ea7797a120dcc764e5417b2ff817a61598863d5987a2e0a3aa632a8c22f08bc6571842e20d9f6e04e9fa130ccdb22a09e4d2ffc00238e8c4a05e8e4227589c626889ce1278cda32188fa1d1874a08889522c4d7a62becf565eb4aab7bf957d256ccda9358495244d4de3d594d505ec00205e878f0838b41165c30a841417b1e38e3a05e9856000895a1659756612891261e91a6987a6f2061827a60c912a1e189027e649136158f566214597256878e38e817a15798565d59436172823e5ea8596244495b1e38959040c0560404983813857a804496394caad9257ca822a1883b326a77d204c16a32d478f05e9856000878e87d881261284a23128cde6218842083aa724ae8a4648f4813000878e2f484a2020817a1578e4220f881227986b623e8136a5b87321d1a9fd204c83e293478f2049856000817a312895e61297563378cd662187ea321878e28393251e3c78e118a01238da291204c95e204800205e855e39089e22798c4a336a96e23e8c861cc87469358d42a8b8332101895220e9735254c9628a5857683148fb23e8bfe61f48fb3d5a8e5204c002615881223e882a2838e424cb48fb25788121fa817a15798561e389820fe895250348130008c4a257aa72901817a1578cde336a6363908bf63208c8623e881227b9de24fda79e28b8b12118940d204c9b6204a9122549f0e7e99f9a226954e5558f4a5564953118a0128a4a286226942523ee406615895223e89ee778a79e2608b11254c9527c39fa67ea87ce7e69f7233a8c324c4916a4a14a2f8a6a286287a109283e6f220a8d651e3df0e7e99faa1f39f9a1e38cea2268c3242549830929fe1204cf36204ac221678d11257c49e00049577c382527d24953092a04e812986a804423f08f9f0e08d9f1d246d43a3d594310c6cba205a8922167831a0318a2e2ac455f15797711f3daaa7c344973e098fd08fc23e0929fb50c6cba2167891a47aaa2d05ed856000849605e8e3a0c6826a882837e5ea8746121d8c2622431b05e8e3a12580020239856abe81b625f802a0df97aa16e84863ca87361128bde1ad841d05ec4966158002131854205e827609a8e420df97aaa6685ba1a3948505ec49600084c62f4817a1508c4a128808e61583da06d897e205803a0df883e1f38e42617943661297aa25585ba7b48319125c00202398561258e3a2569756a7789522c4847a8d4495b38e985624191a64cb49532c48f0a11ea349125c496000808e615a20a254849e5d5883a00089521278c4a3218cd5254c0020238e4209b837e127895220e85ba5cd495339089e20008c4a3218cd9125c0020239856abe849606d815616e837e5ea8e3a20e849e5cd49132409fa21199f71240c47a118a28d20ec45220ea9de2c4483b11484628a4a9de3c2a2991efdbc23d59bcd1e5ddaa775467355c8f5655f46237bb9eca2879e2512edf827ea9f7215a85e241290423d9902e12e4497000808e615849606d802a055862238e857e13e9435188c45248e457f7c7847a82f44fb08f9f41125c002023985606d802a125975648e8e39125c48200043cb7e09fa62549f1d0dfd8c615c856e831412b8b19fa28d284fa82f4003865800204a837e11492ca855845612583ca37b449711c8293147a34904ad85600089fa4b287820a481aa06b837e04a83f3188a15504ac45202f812a0fc8e3a50d85ca16497a90fcc6ae13042930dfa15661580024b289fa057847211583f28a3a29287da2860a48e428a2888e61243f327e8002615897e11c807a11480be0fc8e3a8d3a0be49f9eda8d284968ce8902612985e223893e24ea3b28ca8a822caa7065b8a661125c0be01e827620e43f300084524b283cb3218592a5a43bf0ef9f6211ea2510efc47211b9fa10dfc00201b84520df83be8959f6211ea2523218f0a928a25d0efc00201b92ca11c846e2be437f38e800201b81c70fe92c901dd436) (ReplayFast.packedGroup 6 0x6f1489b5378f5e535488f8a2a2c2161a3411ffc86aa4047d31f487fd0aadf820aa9fa91edc7b61ec80162f78445202d0be51d93e11ffc80a7e647d31ff88027e846a3110843e2f7801610643fb813a012161a0190dbcf36b08ac39030c9ee04c80c229042ab1619f71064d3a685b4163023a20a06f81b68a884ea0558cee4baa0a9000c0020fea2ea3c2a2f206481431978afd000c19205881420fea2ea00092ca0aaa2e63808efe12142ab8ea8c7a8e497a1058c3fa8ba81628b98e0205081924af92ca00098860aaa61e46989067db42ab27e815e06d9076005807a24197764238f49058c00231e81624b28d0e05082aa1688dcd0aac0023708e95058c3fa050a2ea1218d223224143000814236a81921f48e4a26d89ce27689e60fea2ea3cc82aa2e2a4068b78162809855e226876260f979a50981d682a416327689ce901a2de36689b6086a53236a89e67ab9eb2023a20a06d815605891a62ed9aea1a885810aacd9a36aa2e64b289fa3c1a3e2057875641d81b69c1801601ea2de1139f8612a908e2019745050c1921f48e4a27389b627689e60fea2ea8b980022238b8a901a2de322889a809808e06fa20a06d84ea8a881422468566365a98a0dbaa72a779036205a1168bca3fa0aa9f85246cc9a6b8808e361908a06d488f4b289fa3fc86563af881654c47d30008192223891a0008ece1f4488f00083fa06487d238b8d668b8a2ea3338a0e90084a28b79f862238802a2d9821283cf323328e2e3be8ccea69845236aa2e28ba92ca27ea22a0578d828f8a70213aa2de3e388021299f851f4c0020fe81928ba8a0e4b285a21f44a0f38b8d668b88c62320a3aa283a2de2238c8b6138f3a6144c6333384a29009f868b7880260e8b3b3ce98351f4c0020fe819238b8d6631e92ca27e842e3438dda318a3aa2bba61e8eb87d22ce4c638ba94a25e84b132e0a3a5064cb1200083fa064a2ea4cb8e028b9849e3224b1300092ca1689019116c45a7e14603380a2e5064c002408819108cc232809419306483fa00088fa39a8b121cfa98289b842a4cd4193000902200088fa369904e0fe9eae8ba9eb23cc8b123dda0261578fb21d8a0aa4028e4a06486022e2cc5e5e84603369821a3668d8e94c873e1cc84e61a5965e00e81720ff86022d3abb22e18e8d064cda61d8a0aa402a2e6308814627b87ea2e28c62100a2de49681912e2cda60868d9a3639eae7aca5321cf87321d28622139965e5ab8b8a00e83fe22686028b78a32aec500b3698e2e8b8874a08e940a07894293ddc49e3928f7612090093ddcd863dd8482160508b00a815682a858257381d6323844e1ce9719413c002406902336a88f9406c0023c190131cc88f9402cd8609b8581090c24282a4627189a115400dd0e3d59d153fcd2ca27e8656057a7c612a4f8b4b984e53ccc3da0f892c93c8e1c686e888e86f4f074b28d0e17c4def901916e9004ca7192abb1188cf22674956d15fd6165bf43fb00083fa15f86223228f4a2ea9886121932e3299436469a8c2987986e900984a60c9f6e1e1a329329c5ca1d197a9188c42e15f83fa4cb849e2ea457f0fe8002329857e18889e6392891b9b68c81188c57e32983fa00088fa39a8ba63638daa3698d9a2c485be1e0891a1578f321cc8662139827a0a093c200a801a083a8f227881365b895120d68a461888185246ce0a36a8d8e0f6808e361a9de1cfa9821cc8cd609b8e4a31299aa3c1abb115fcca60fe8002246857e36a8ebe9b68c8237b457f0008ca62468dde0fe8f8a3638da61d2822215f855ea2d873e469a6daa6081869008c821cc84e6597863613a823e36294221e1942515fc74a0008da60888d86a2d873e9b68816a608c82335973630e857d3e2cebe32685ca6b8491b23e8e6a36a8b121728919329c3fa0008ca636b8daa36588fa0dbcb9e120849e12689061ae86b23928a0a2df8ae23f689da273836e100934e3e2aa593e0cf3a50f4ca70fe8002329855e3e08fb210b88f93ecc49a1cc866209e4f830008ca61578d0e0fe8f822e7849e24186ba1ac8e4a2828b7e2b8836e3f689b627689ce100a6624d18f8b395938d326d43e3ce9439255cc9a2554f830008ca615783fa23e8da61d8849a08f8919329c3fa0008d863298f8210b8b113e0c4821278cd609b8e49329c0020fe8d8632988fa120849e3928b123358f771d2a599329c3fa12789061ae86b239289da2738ca53d2d7563d497590fec3fa0008f134b28eff1688e974b28d0e3a54ecf4b28d0e36a8e971cc85f139ad75a3d597510fec0024b28d0e27e88fa0fe84862ea8dea31e92d649b8dc639aa3ae7af84310fed2ca00085a200088fa10b8ebe4b28d0e27ea3e23a5a56627981a24a08b2a39297069b68dda0feaace04d806d3a5c00227e92ca8f888fa10b8ebe0578d0e3a58e4a5c18dda3b381b68ea8b822a8a3a53b3c01601e844601b4ebf5d68f3a5d74e9705f89ce27689b641d8816195818601b974a5d69746422974d39acc7a371a3ae))) (q (q (ReplayFast.packedGroup 6 0x7e1a2e68b8a2a23088c724b68cee3099142002805a2f6a1163998d0a8bc416301f805e1808f222ff412b8d3a3424b6a355036c08e99f80a9017c00e01f878e017826e127812a36580da04bc1aa02a40db127812a36580ae1ac86aa4b5822e11480da13aa19617b8c1e412900632f412b4b28c7a1688e9692e40db4b2815e538a4b24bf8c021829876189405f1e3849e01740ab1e581ae1cc87462cf8581017c00e08b807e1e392ca24186b201781aa2e187960cca4d622e88e2345875e8fb405f181845203684ea33a8c469b487ea04ba2ea88a9f86017884602a8439036d2ca05786061148782070898a02480aa0a786925fb857a30a400f01f878e114812a18084aa058808e0f289061ae86b222087ce13a800e03688c62f340db22086020a6879a0c6843615aa2c6036a2c10c6e2ea8b9a2e28a88c224b68cee9a8429b220860230484360c6867104ac78e127812906bce121e5412b01f878e11492ca24186ba1ac8a0a04a84ea0a68b8606b85764b588b620087962e983323a58b4e370ac3221e49f388a8b228b7480322d8b8628292ca05787962e983323cd87322d38a861d28cfa28f45772e192ca181857631e88ba20088e221aa3ce31b867122ec79a74245771818b868658576238995a7428c7e1e586530cc8f3515dc86a1e586721d287460888c6d0a6d2ca04a84ea05781b6024808a15d89feac98ae62cb8a461e5829a3c48f3515dc0921148606200812f04b829f3c4879504bd9167ea9fa67e7829e7d8412b05781be06ca6a62e18092ac9a72a292407f1e3812a01f82761298e4901fc78e04a82d63928e3a126807a37784524b2815e27c930e24186ba1aa86b202ba7c613a8b8627188c604b807e00b8e9e29286521898c7615d85e241290063d991ee31642d7129878d04ac78e114812a22082d639284aa27588c602389061ae86b21f384ea1508dde2f3800d1f3c08e51f82ea1ea42d71e3849e0b546938baa2e28b793a232e43cb05785429f0431b09587cd0b5c78e04a92ca05782d606a89d639085a234a42d72418b862828a1a1ac92ca2208dde114831a13a81ae1a483ca38b92d60b597828cc8b2289643cb4b28cc21148e420f288ba3c4849631b85a6198a92247a46931a49f850f2d2ca3908d0e8e988023c4849637685a631b431b05781b29a98092292aa1e4bf412b377878e114831a39284aa882816208b8d7609ba4061608f5e17a812a41290423d9902e17e83c9058e20a02381be06d84ea05581610c6c78e1278319332caca5804bd7a698f350c6c78e11492ca057831a3328e2e37a84ea0688bd5332c31a08b878e4b28cce7dd8dde1148e423438cca39584ea17b904a401a3fa32f80aa3358de5395d2ca3439761332e87e4e890010c6c78e02b86b224192ca0578cce33281b6007808a3fc8e2e27b831a18686da0f9431b2828e56a87829a3cd84960c684f93fcd2ca057878e39080ae1ac86aa4b28ff242c86193fce7ea5f04f9712786013cccb4e47a817237547cf15aa2c101acf321f38d8a17b806a41290463e18f963fc8102201a34ab0fa0bd3fcdfa23689f1d1f3c7ce14a818e8d2a0c28cb85764774f33811a04a7c38f3280f4fcb2608fca7c3921e8134f8f08da0753bfc78e12789f920dc0aa20d4ceb20085ee41290068fe8f8632f80aa64c8cd7211a24e45ca24932fccbe7d848038baa22a7e1a2e28b788023e34bd73908bd633a8cd67d84bd788a8bd67e14deb1e084522628cea8654bcf304843615aa18510dc0aa178904a4118f6644685fa10d8bce8d24c138baa2a28b9a2de3088cee5c54163023800e1608c128baa0aa8a8a2e60588c224478cee4074c133bf8129058c1628ba48ef04a88ee30441630588c728b94d1b3cd8d1a668400f7e19fa67e0856a178904a41090463d9902e44683caa62815600381b610d88822f34243090a2e1189e2da189a229335cdde38b92d67ea9f9a15ea45a0fd44fb13ea195262c98a7e14cbf0fd9f992eac576902927525eccbe02ea815181cdea181a2e9160ccd616049532548979180cbaa180a2e91e3c78e3c28f771cf874a1cc82f93d7e2ea7e1a2e68b78f3330888060188c253c2e9563d58c353bfe40a17e4ecf1ca87360be4d976158d968ba4e034ab9489379c22e0578dde4bf938613a9932a4385ed33ac9fa62b8e4130dcf3a6a34bd78ba8c368bb8e42275826e070a0aa13a9acaa4d46938baa22a30d80aa7ab9eb227e92ca0578dde06d81b222084ea1a4a9062f58cea3ff900e8bba4124268e2e10da2e215991723c1a2de22e88d647a42d77d88e420b59fa9365cde68bb478f85b8d961e38e01383e9629644e0386584627d04d978558456865445b01b845a88a410302a8101361c74a0884d8311aa16d322ca46318caa60614a0f10584122f8a82911ae1c211a9f41246c91a1ef479728387952e2cc9238384d51d5cc8e819844600a87563754a435bc8f565b94a0f3d49db23cf9dad270cc0e1df83b227049db3d4abe255d491b3d48f5a) (ReplayFast.packedGroup 6 0x1e0874a19f819d0aac46a0efa29689aa26e15c891108cc5820038911033c1920528746000800631583da38c977e0938232244874a160822221d80ce2d18959064c0024e28005052cdde001836e08b82aa0df8e4609b827227889d690183fa114819201f810217b84ba4128f66052a2968b3a34e15a85f901fe26e8a8a2ee7e1a2e601f92c10fecd823c2437f0db82aa0008006315837e0fe84a202084c62f480b635386b687d8136a9c820e2108c89100dfc680f8a1e81443fb38c8289052c14a62c410304085ea4128f6662984f662d437f1538a9d0dbc0060df849a0db43cf06088f90dbc36e04b84950dfc36e00182aa0df8f0a12583be020aa161adac810efc46a98c9f72092a26d0dfc00200182aa0db8e32125824e02092562f4424f2559f86809824e8b8436f0008006153808e9c582a90b5cd3e668865108fc1fe07e8782358810213d8ce608f42331148f1e3778c560f684a208c81fa3398d3e1e0810207f84f608fe26a8b388367e041ff813a0128068cf27c341fb08fa26d067cc560f68d4e34f99a20908f36248a5321f589ed040c1020fe84f60b541938098fca80440cf24c89861f7a77d001c1fa1d18006031c19224640471608919001c0c64b480ce07e86b21d287322a48ba600087ae07f80062758d3a22f819e2378e4608c83322d380460e2400700080c64b480ce07f8dde07e873e1ae86b202b80060d641ff44c8c3e09d8e4507ec79603381fe07e42d789a857a8b341fb0b581f90d6d2d23588c02a87831b94b94e266f42d74b480ce0aa872a03180ae1ac86aa1ae800209a91323778006358a52e5388c02a87861218642ab16085baa5d41ff35b81c5033c0ce07f92d200087460aa88be234891a16081561d29fd10aac1fe1d180ce4b4891a16081561d2a2ad0a7c89a536429b25f84a9090d9a220e423f8a8a2ee33c9f8508cd9a22f541ff033879507ec192a5d40cf00080ce35381c75ed8781033c0c64b48dde06f800713a8452865a1ca85ba15686197820019f4230b84a687040c703183f203381921b340cf16e81fe3b340c703183f222840c74b483f2071800207e878234f8d4a38086ce3c2a95a16081022a481561d2aa8608580c619f80320aa80ce8218ab2095895e38c888d07ec6ce04085c238041c70fc819b1ca8736159804e0be41630bc8c61040e26e8a885868bb40db393a26e864a2e501bc45a01ba26d001c572178904a410900640b8005002c0be0d486ae0d6aa9d000c00200281620368d961808c8e1229379036c1620008102066848203641c31648a0506bcb8a0db419b058800a000927244a812a06b41977a1a98204a41634b2800204080da1ae86aa1ac80ae1d18e960cc87461cc8f3617cac123248eb22f8844e2258e8a18641471cc873e44d412f4eaa19504ac37e162410f1ac8331040c00a1e540570efa22a7e184768b9400b015800a000810212092ca166849239289be3a58655015c0020158482040c0024348009015c0020028c8e27e92ca166a9263c18056392810224186aa282844e26a88b623391e9040c59a32384461d589aa2688655015ce2e124859a7c1875626a87fe195400b0008e3a3908c86040848a312805600289e2336405712292ce5fa855e1a999a9002c00238e8e420408056312848a043800a0f2800e125410f38e810231280021228c86390855e66a86a6a688cda27189a9040ce3a0718001036c7321cf874644d40ab88a9f868b781fa01fe2de201a2e501accb67e1405b31b82427e14057122883e020a9b9002d2ce3d88c860f7a532ab6859227a400385b800a27e878e1268056002855e1e3807e1808002016a1961e581ae1cc857a198a1c9016c00a09e8055000c6b2180822e27e855e00084523928e3a27589be343805a02a85a64278fb213a8dda17b8c6a9c9904a452a1c292da1cd015c00a27e878e3e5800a27e878e126800a015a1964ea8671015c07e002855e3928e3a0158de21cb8661015c00a27e878e126807e036888200289fa000878e114800e1ac80ae015806a94084ea0c840ff0139445015c00e27e9f868b9a0263d7a0aa31c8056940814613a81963e6914a3e1a4b603fa2f20af8a3684540db002855e01f8e3a39289fa1e380da21685a627b87622418ae604340db01f800a27e80021e3849a016c45200386b202a806a901a5021fa84ea17b904a4528f8601681027ed908681140ab8ba9f868b9a0263d78c22015a4061fa8c2501fc00a3bf400f08f8231002c07e002800e18080de000878e1ae80ae017c17e7528a41003c2d6002c07e003805e180800a09b812e003800a09b878e01784aa180807e882858206b400b1e3805e1ac890612a808e180800e01f800a06a87aa2e18f724eea5028e0934a1e58bde3f9a51e2a18f3637385b602a400b1e3805e02b890612a8602003822e01f845288280da13a819a10081629b487ea2b9885693c87da00285ee412914a016978223b812a16d87961d28229016dfa67e88c22488400b0f3a2ea)) (q (ReplayFast.packedGroup 6 0x8006059812e03388b223288d207f874a9668046036929a2d7823e01f8b021749ead033c12e0598002001805227d8dba033420f13a813105ec20e000412f05980020018052064817a23488ca22c8906282812e4b4823f2e98f2e3cc412f126812e01f4047449804505ec1660008006014819207f8cf627fa8221ac86ba2418ae605e84aa20baa0224683ba1608a460e681fb1cc8dd505ec49a07e4167000800606481fe059817a067c0da228417b05980060008cf6064819e2698dce2fd8bde23288c207faa72449817a2468a4a160818609ca92e360823e2c041670148006000819206789a61cc88b223288d22e989062828f2e55e8b4e4b4874a126827a059822a00b838908fce1a8a3856a8b1419f00080060648cf60678002001805206481fe36e823e033c0ce000820e001423f08384aa047811609d86b202b92d21cc8dd600e83e60baaa0208ec3ba186420f33d8c5635441ff33d8c7aab18dce249899a91f41fb356a1ee2948582003829d067ea2637341931d18051043ce1a87040e3ab1892e2b980e1019c086019810d04cc1928708e1a86540870218e22385a2e5021e2e2386a339014c79604c8002014800638a819e07e81fe02180c31268289021c1fe08b8002001805204c819e07e845235384ea38a8e2637784aa04989060218a1a03085ee412900608382362baa15508de2520fda329083e0020fda03d030c0c227c41ff0008006014813206781fa38a8496093849a06780020018e2a014813207e849609380b615485a6198816a1cb821507ecd4e389854e0a6406701985ee362904a40183f6880a25248ca09501bc06e07f8239067c132114800201484ea0018e263778193870a0768658baa85b413300080063898f0a040cd36865405300080520408c56020937ea7c410f809a012067a045040c782000800638a810e140909e0a08132000800638989061ae87820438502427805238a8dde33d81022e1819234584de239879a08d419300187821688501040c4961e08d6231383ce040410f000810e1e04133000800638981f9043ddde5ed40531e080020018e2a3898dde33d810e315938a0938d62220813212586b2241a7d2108a5022868b860dc909e01488e69c9892a376856606493a208387d28b084f6810420f8b184f68114193360819217a904a3d9a3fa1e29f9a8a185fa8ca4193360a26e809a2e64059f8504cc0020018e260fe410f000800638984aa0fe40c3030a025040c0da064a02d01bc20e7ed400700080060408732043806d033c8a292980d901bc06e0408952033406f0018002040873201b810f1d1994901bc0020018d02040873208f8d4a0f88f626688f3604380020018d0204087320f8823e3528f621d184e6006802a6688f363b9874a151a49a1cf806e03682f901bcf6238c8cc60a0813201b800e380423f1d184d908ee0aa08ea2e1083e026091a041064c23e5f941031e58102000800634081923158546391961a0408e46000800634081921518c560838d622348496126812d083c10200180020648546315841a02083f9064c102000800634081923538e4627589c608384aa1ae92fe08dc02a9b2419337781020008e46036820e12a823613a819208b89e209c80860c8a26e88aa2ee82a862a8b741930008236001854a13a810208384aa37784960018002064824205a859e652872eaa142433e3a195064c1928098982167a97508dc236083423f809a01219d9fb508dc0060008d023588c4e2f986b21ae80ae1aa92fe006803a18282ea186420f04081fb0368f09067d2327ed41030008006040819e449800218c85463408e324e2824e125a7d205a92fd067c00600081021518c3e067410304084a607e406788a80c282aa2de01983f6a22abf507fc25208da0b9064e026813a01206490c27ed41fb0fc8f09067cd023584193809a012115a001052de6e7ab851a78141031e580020018e32040854a093828a125410300180020409dde0a2410300080061258d0277792fe05a800d031c10205240c38b788928b84007030874600180c5052e2ee37ca2e5040cdfe386a34d033c74624640c3001879501fc9da19c4007000800631583da052874603087ae01f80ce391895e09c89d6160a8f2126820ea9c86ce2918186870a1961198a2d033c00601f80820f6814a0008c5603087ae38c84a21318bd23c58d3e1ad99a23cd8ee6331813602d828101fc0060f6814a0008c5603087ae3c78dde0338e46275807e11486b229482d608f407f03080ce39189e200189d6901814a000874a08b873e1cc8f160bea63211a807e2409f71033c0020018e32127800600080c23c58289030c002001814a03381021268e460208c560f6841a3538d3e0308826067a88208640c33d899a20908f3620880c1040c0822a48ba631583da38c84a2131977e34f99a23cd897a94c40cf064814a1d18f1e37780ce0aa81fe07e81020929f8213d84b9040cdde0528f1e1d18002001819203382aa07e82323918102) (ReplayFast.packedGroup 6 0xa8006000806a4b4826e018406b032994a05a872e08a89be018c4921aa83a6391405f017800600a80ca0148062a2580021aa844e32583a6af2aa25018c02a017826e08b80520009dd2011845200180ca12486aa24180861138a1a32583c25ed806241285ee88a93a2473a2dd017c046014802a00092d2652805b1cc8795014c00616a802b001802a0298052a5a8c8ea59805e000873ea5d8f0a125812a1729dd2090a025014c006123802b014802a029800201f806a003805a7748f1638c812a045406b000805e029805202a802a001806a24440aba5d80aa125407f014802a0298006246879601ac14604a40672f78101014c02a029805e0018002323a9821cf805100ac0a6017800200a9dd2019812a13e8911019c0a6000802a774805e0018cf632380663898e2a016891201a80c21aa844e03583c22139e56201953a3d59541019c07e01688d20198d5291f8c529b78ae6241405333d8dca1258e2a016402b029805e00183de000800e0148f62125807e244873e1cc8ba604a80be1a58d0206b84e63918d4a353802a00e99a2aa8844e1d286ba24189ee325832a3414053003805e00184961cf87320708051030c0c28b940bf321848a11392d200aaa8102ac00e7748129029c0da029805e001800203380be0498f1601ea646a6e80ba2bd87461cd8f0a02a8132aa7412700180ce036805e000812616380821adaa3504cd27e7ab412f315854e35840db001848e033c05e1d184fa12540ab7b69eb211c9e71029c0020298e32001805e1d184962b38059029c0020298006321a4a5029c492001406723489fd017c00201980aa3c580a601780da774812a0338e4609d811701586cd033c0da01780a658a806600183de0008c8630f89ea258805e02a80020369dd203340db01780a6000806602a8f160368e4609d805606640db1cd80a6000800638c84c20a1405f029800201980aa3c580063238e26017a982a5a80561cf8f09029c00202a80da77480a604a8919040cbf235840ab001806602a868e64e40cf04aa97502ac0ce04080aa0198006000811639189d60498c563da841a35886a60058bf211240cf04080aa0198006000811639189e2033812716492d1033c54603386b63948279045ce322b3827d040c06600180da1e5873e64e40e334085463158ab9036c7461e540cf4b494b6b2040c78ca847289240ab01980060008c8e0298e2a09f80bea5a844a16692d231580821a9841d029c006019800233d8c8e52c85ae9104067029806602a80061248e46275848200086aa1ac86ba02b80c677780da0d640a713a806602a80061248e4627889d61238482377845208b80022418a1a031854a5b5812a02940c7001848e09e40ab01980060008e2a1238285029c06241285e682a9f8602980a9018d0068fe8cbe08d8ef289280621e440c382f856e8b1406700180021e58066124848e03187461ef812a7748279019c006000848e1208c8e33d83de1ac86ba02b86aa0178dce113802e00d8fcea80aa1a1828896186405f16b8005014c4824b44047120800701480060118da636a80660178d85019c00201180660308006033805236a9dd207140db2f98c4e3518319033c006011800213a8e2603080da04c40c301480060118002019805e38a8efa3668ba633d83da315808e153924694c8d6228488de72c4067017805200180463698daa03081024b48aae000800601181024b4805236a8cf60198732136406700180020118e2604080da4b48e2a01b80e20f880523be8d9a3698daa2e98cf613a8d4a35380ce94c86224b483e23be806e0368daa1cc86b224180663758a3200e83e6aec4103017804601480063698daa361805200180460008c5638a80c2020805e36a806e040841a1518582244410312680c301180020018e2a389824e36080c212a80e30178e01030c006011805e0148da636a8d86001800201180520178daa1cc8232151965d017c05200180460008e26030805e3c580da3dd405f03880c20118052000800638a8efa01783da3158082a778ca610740e3014800601180020308e263608f75030c45200180020118e26030938a12a826a00080060118e264e2805236a9dd208381c5030c04601480020018e2a030805d033de8e7859eae7819ed63868da1017c17a4b440470178046000800685480860408b01017c0ce01181920148006000891a04b807e04581661ae80ae241812623680e202184aa037805e4cb40e333d8c7a0388dcd059c00233d8c56355854e126824d04bc12e0599dd205ece360a0416716092d209a81aa42d84a904bccf63158d5606a80c1033c046000800633d80ce85480863548b0231580d9033c0ce011819201480020018cf6354891a01f8c5644c811625f812738d92d1045c582774806d033c00600080ce854817a06740cf08b80460648052000800633d8452033817a12a8116049a762a898d5e2468dce13a812e09a81ee07e92d104bc5827748065033c0020018cf691f40470648052)))) (q (q (q (ReplayFast.packedGroup 6 0x11142435018f3a500423f83da1ce0e39ff5082c44610e40e77d69a027168cae704405b1ad805a12e8109016cbae0df86b20c0805a1a9810a1298b622eb8f563d080023c0872a0398496a198732750ab760f340e70c08ad2185836604286c21298b622eb8b8e0ff87329d5a0fe120a9763c293d24f39d6a3fa8fee0ae82b2414842a3ef906a2988eaa0d0834a43f80e60f588663db405b0428bae016416f15485621328d51054c21a08184a9042c3a60f084a204281520908f560b683320e2a4f612287466da816e5db951505bc2420b68f560e2a4f6054820a122810a0cc82723b683662d8816e08f8aca25c8cca2ec8a66448a74ab0d9d222178b0621fa7790e2c10a05482423d582da0cc820a09c870e0d989969b8830a3fa8cca3f4823e978816e2a54333708a4f672042db1ab827309082723d582da93d83d10b6c242054820a3d58272042843a4be89967089302599830a4d98cca253823e21d8b0509cc1521cf902640c8439090c1520d9810a12382423d583ba6ff9cd21cf871a71b830a9d68cca3fa9cc63f4816e9789525090c1520d98f5613641531ad8bae0db83be04286a60e281520908ad20c08f564cf934271b87f6332894e731887673641533d59cd101ac06a709410b0f084a62e182722e983fa0cc9252054810a0fd8b622eb837e3d5848e1cf8d4e4cf9bfe71b87466e09032950824274882da4488fa509cc3ba054c10a0fe83f61298bae3b6837e3d5820a353815253282721d1873e146907e4c69b6a0b6864671d451b4be9b520b6864608f42733b6843a41f86ae12241530fe810a0828f563b683f612982721d1873e054907e0f4d0325a141531c38b625999b5236f86460ab815208f42730fe83f610e83d2409420b3b68bae1e58b0e41f873e28a410b0f084a20fe83f608b84a60f08b620828f5a3d5849e4a399862e9873e0429472653827244e420b0fe83c2127873e08243fb0fd838a2eb80020f084a62d8837e3d08f561c3933e4d09d0664f86a61d19c6e6e083fa950a78e73144e732c9cc1136dbfe0ee96a61cf8ad25579c6d0fdc38a0fd8bae0008f561c395250ffc9d635b8d4e23a83fe39297061e68aa10fdcbae00084a60df870e0fd87460ee423f08f9c1100bc02e4c2449b126800112ec73240944a706184ba13684a60f0873212744db0d9867912ec4a61cc84ba10e44971cc849512ec4a606186b61cc84b9130d64258390525a144bb2eb80020f0902612e849d12acbea27044a706183a612984aa0d9867a3d59bfd12ecf0e96b44ab06183a612986b62eb80023d58f0e96b96a5129c3c2128cf5664f420b3d58209127cf562a6449b1c48781082c3c264295da4bd9921042c20a2bd89c62e1879a28e810a239ab1252f91b1124c766158448f3d58ff90eecbae0ee448b3d584833d09cb911fe7d6545447710aa29911ad5263ce9529116dc6e3ce9c71115c73e70643d31c68f563d08ad22d88bae741836a1b191d619e83d2263896a75a81863c29d427628cce2b989ad113c6fe00043bb7fe83b9111c71a000443b3d5a3e510dceae71f43fb3538a3a52f8e7e3a08b461a5924634643f723a879a48443e72f8840a3529e650f7e98227a8e390f3d5866a69cba2d69d690f0c72e1d283bf2eb80023d58f421c39d050eecf42741439f6e099c20e79b590e9cbae0db419744d81950e2cf5a2eb80023d5870e73f437f49080010b5c5d20b5436f1c380010d6cbae1e5400b1ae80090cdc87221b410b1df81090b7c7ba4a542a723696d500ec03a0a9410b0b781090caca161da4323ad28ec90c6d64e59642eb3109ae50b9cb7e4b842d717795e50aac706000429f2e8ac26ae189be22182062a38b2a2d18282669aba90a6d1ba6a8427f26fab86081a94e66987e204d427716f842a11f427342086d109be11e8be8a1e8c3426b2879f4508cc23298a424b34c8b723c640eb9e180e9091c2e62b987a5090cf565a9423f93d9c7506dcea606d42373d4940108ce512474422b3a9830a26c420f70597d507fd1a606141fb3d4943907bcb9a61c95b661898362808b662b183021e181b5071cfd203a41c37d9aaf639241b721887ca25290f642e889d018cabe01841af7508f3e74e419f3cf9d61066dc5e26d9c39064c366214417b06288ad059c7ca2b58b9a0c28ea614fa695056c15a0518f3e5be415b05196f1036c0da66141570c180a5051cf523ce96f504ccf3e55f412b5268e7a049cf3e71841176618f3e66341033ce8f5276140db3ce9989035d8863cf988d033c96e93440c32b182c20cda62902fc0fa05640ab7cea1a211da14d029c2c249e40873a9a63901fce6e22a406b93d9c85018cb6642b405f0608395014c05203b80f65ad405355080fa500404760d80fa56d402bafa960d001d3326954003001802a49a800612380620178046014800600a80ca000806a05584921aa86b202b83a61138e462fd88d29c981b6007808a66f406b0188046014800600a80024b4994a1cb8811018c05e0118052) (ReplayFast.packedGroup 6 0x2c28f3a13040130d98b9a28096fa591922a489968aa0e8e6e2b0a56a0c2906641b906241c90fa8f28ff645f9a620eb91da9bb82ca0ad81e207781da328801109ac05a1cc91a62e782721af8e8e02889662bc8cde09880e609a99ce3cf9c5909adc5e3d49c61098c71a39ea73e7bba2f28d48356a97846611e9f7d035c0d61ab9639035d1a6061963a1ad80a2259a84a0838e7a0358b6a2b080d2460a3ca28882573ce95a9094d50aa33958508fcc9a08f972e3ce972908fc23e0618d662519ae20c080ee17281ce09898d63e7420b17281ce7ce820a81c423f0c096d2040402f1c9802d059c16607ec1860bca741059d66a04fcf3a599411b3af821652998ba3ce98bd03fc2d6172963d034cea24768caa12140bb2309a0d00bc05a09c8732469818600b86b6034865a197864a10280ba03fa6da900813e059811a2a185fe07e82c252993627c941fb07e82175838f3a58441fb9b683da07e8216088920626d885a3918d9e0b842170bf854e0f7883242a85ca42f41fb9b68a7e3208cda07e822226d9ec62caa7dd07ec2fe464854e20290a9046cbc2435811905bd5de3ce95d9059c2420b08aa63c3a0f504fd63a04f8ebd03fd1a606187320bd91a658e8ebe03fa6f204fcc9a03b9f2609a9f55046c2222cb8b32aa382fd03fcb822f183f626780ee08882fe15390a902ec02e0348406192865e19686b601691a606187322e782722938f2aa59aa1602ea6da8ea83129b18aee9f1a6f23748b262cb8b326a786f615183d20c48dd28ea82961d697a9034c02e1ad805a46981861cc8272046813e0ab80d2930a4c608581669b6a8b68dd816e158824207e832a529908e03fa15246441fb3af9422509970a02f4167469a4c693081660f5816e423832a3af416f085a3760bf41678ea8b823378bc6423899e3af823e0888dd2464413f46981861cc8b9e04fa6daa2d816629e8a820c381fa05b823e0c586da19aa722528832a0948bb626d99d1094c4ea392854a47992ee09482567c2432b4f794a65104317154855605f89aaa9a919238a8bc62ca89360c592f262aa07d0c5d3de0e5944105bc30e423862e52889aa19aaa6a1b6837a05b41fb469830e07e8ebd0c3c44210f939226aaa3a19a41fb469908e528866a1b685520de89aaa9a816f0fc91923c3880a7d5416704fa6da46981861cc8b9e2f28bc24358b26088aa5e059908e3af823e4648e2a15584ca1b68dda4e48669059ce32528816504fd1a6061873204f81fa0c3844210f8bde26a816d0c3d08e3af82f703694a6056429746983124d68222464423f62594a657941fb9908b36059ea4619a413f46981861cc8b9e8ea8b823378bc22f18a7a2678222374813e19a8e624e48442423857e464989696b95e504fc6e21b786da2d388b6154411b1ad805a46987322e782722938f2a9b6a3aa9b18aee9f18b262f28552158a6021b6aa02a89aa0a19a8ec20a58ab100bc05a46987322e782721af8e8e2bc99b64a098ca2c9802e046813e0d392e60bda376a9c80960e982fe2f78be63158c4a4a795363b08ab2059a6da4358329059c91e8da8aa904fc2720168b9e1cc86be2bc928266d8b2600b811a2cc8b2e2ca98ca4698e8e061835e0c5830e0e9813e9b690d607e82fe54d823e05941fb150808e0d286f5059d536508942659e943aaac942904fc6be97092822bc91a63a3813e07e888a250920a059841d07ec6be97091a63a38d12059c08e0bf953608f413f1af92822bc813e22281fa25082fe482808e107413f344808e0bf83f5046c6be0d480821078bde2f98ec246590ea2ac402f09c805a1af8af22e799b62c9aa5e63292824698e8e061873200ba6da4358222046813e4b9a3760bf856238c908e5248f3a525413f08889463a3813e3afa73e67c99e2680989a51e99ea074816504fce8e4238e3238b87e61b6861a4649b563ce9b51046c356205855215886da347861a040862e25d410356997d500bc6be2bc8b9ea9791a600b83564b982f68dd83d60e982fe42392aa524402f1af8af22e7aa5e4a091a63a3802e0d783160e9811a04080da39784b65259a960979a69040d1a63a3908e33783620c4868a04f861a24280da7bf810207491925a0a08d046cebe3a3908e0d8868a18683bd00bc6be0d4811a205802e0e283cd046c11a208aa9a12443ff12183fb3cf8f5262341fb07e94350fddefe50e40d3110843e9128c9293080d28f643d7337a3aa8dd8edd0f4d1921d69b9a43643cf039920e08343bf5f491665f543a708982150e2c562186aa02182434b3bb8609082cf2aaa1405b1cb872a1cc8272016820a3c280020d286a645ea9760d983a63ce9a5e72a420b01687320e2405b4048732082805a127438f2b4a5428e691510d2c38e3ce8349082c73208288f90e9c36672b9bca5bb9dad0e3c71a715438ba39987d0d2c71a71442db02a847211b9f4d0aed7f25c8ac2e5e9427310b82710acd99e3ef89de60d427309c9011045cf56b2740db0368f52045427302b842e)) (q (ReplayFast.packedGroup 6 0x663406b28089463b6870e0da8b7a01aa1968738a6e1778e7a06641cf63291a61d0818611681ce3ce9bfe64f9cd21c68191073dd067009e1e650416711a870e4698e8e54da1cd03fc02e2de80c20828b9e114801203f86a61ab81960da870e1ce81ce05980ee98582ae0b081862b88b7e35982e67788c023ada40e799832602eaa0238c8055059d1a605941cf09081ce3ce950640c9469073c25251b419746981fa7008f3a6ff40ff030802e082801203f86b606581ce1c387c2172a195075d68a3ce9685073cb7a1f091a617281869fd82c28658f0e90b8459065c0fe1ad845211a870e1f091a6065818609082c211f842a89ba10a196a4c2880846e96f9f7103fcb9e11486be2bc99b64698b260618e8e1f0aa5e03f870e3b681ce172a26e8bc842a39ea801073c36a11f88fe08a40ff116842a11a85ca89e8f0e89b40c31cf874607386b6082874a00b8012030a6fe08880fe1c391a6a2da6da0618a4e13e81d651393da51a945e51694560c18ea639b89b1075c45252993e24fa93f2065842a82640ff1d2a6fe08880fe638945264b85ca075a07103fc74a0d991a60618202529823e59b40c31ad82261c3874a469818603f82362d5905a3ee80ee0304237519944e4f6946a32aa8bd03fc452849823603fa19508dc2364ff42271d2822607f423f114a3863fb8fbe41a823e0e79152295905108fd6a6b0b9631089c22608f836659296a65bb963108fd93e95c95c1089ccfe3d49c6d080d4524fb964a54341cf114820a2e786be2bc99b62c9aa5e4698e8e0619282632874a00b8012080a6fe9b6822208981ce1c3822a13e83569a08aa508ace8e53994ba54d8475073d8f26ff8ed26cd94ea39b81ce828422711486be098a73e38ca96e3e287e5080c4521af8076242820239b870e8a68f5233f842a6d3420363c9b3653a9bfa0979bed01dc4521c68e7a098a29a8bc8cde20f84627eb402f082801200b83fa12180761ad86a608097fa606943a56d830608987425ca951e9da81863fb8b7e0ac422750e86b656d80ee00483e65eb85caa2d91a69b6984e0618a4e60d87b21e19f89080c0761a986b600b80120bd82261d08201089c02e3e080761a986b60fe848608280120f9a8b6469a6da06187c229387b258e85ca03b82567e242033ce834a5cb407700b845200480761d082021cd86bd080c6ae0c4810208097fa623972a3ab9105080cea23b68f3a1c097fe165972d01dc02e082845201d823e1ce86bd01dc02e0828b9e11480121ab8af266d91a62c981863a3876ea9781f601d8226435821e08080b6647402f1d1820a1d28452004822a1ad82965eb943a56d802e5ca42970a58012082822a1ad874a3d482b69bf83e60b283161a9822211491a69b681862938e6e82393920ba844256243175788c3a17294090b2e6fe1d286a6114a8b6469a6da0618a4e1ec8e6e0b2865e4e482ea110908d0b2c2228bf832a82b42b750d95b25c983ea5ea4297004820a08a86b61d2831508ac74a2e784521cf86be2bc98ca66d91a62c981863a3aa5e01da6fe9b682b608a97d66068e7a0a5422b08a8e6e0a542b70b282b50a5e27a8bc82961c085c508ad7de5c39806602980239b822901dc0760d383525f597fa5eb8702981435339b8f5289e8cfe10a97a90d3d32a606434b50f97fe56e830a9f3432b57895c90c5c452566941e5e4802e5c3431360682f73ce981d08fc23e58e42dba3f9c51082c2f60b68012082830f0db82690bdc8fa082c74608242db004820a1d1810a23e420b004820a0bd82da1a981dd0bdc01208282da61f873ea3942db042873e23e420b0b68012082800207686b60bd870e6df42f70c3874a0bd430f1c384525a7993600b95210bdc70e09adcfa3ce9cf5082c45250c97a661f800209a86b656b8f3a03b98821d2820a5c842db004800204288fa4ce874a0b586b60b682e33d597f90b6cf565eb943a56d838e5ca42d73d587025f542cb0b285ca5e4978a5c099ae5eb42cb502943a50799ae50542b750685ca5e342975e487025e2427361e8f3e6204117045996509ad8121c097cd07bc11661f41df076800104fd7225fc98125f399ae61f407704f8075076c71a1fb416f5fe984e6238eae07b40ab02a82da7cb847a857413f17385de50440131ca8011046c4b66a6405b3ce8f5271781fa62240131cb801100bc0ee0824013016827200b873200491a604f81860cb811904fc2162598eb9004c726016802e4698186004873203482c22b18a0204f8b965298f3a3ee992263b8eae45d906641ba3ca3f190a29878a260cf87f2653413f5299926663a8be32ca61e65440d35c291a606180d23b58b9646981862b18a023ce97fa5eb8eae45d906e41a8f3e42891be62187c610d8f2695989e66188d6a47f40d362397b25cb97fe39bac2e418917e034a6ee9b69839004c72600440d707e813d004c272016802e1cc91a6004816e1ad80a22598e8e4b78ce2337a1f1004c272016802e1cc80d60d991a6061826a1ad8012) (ReplayFast.packedGroup 6 0xb804646980a21af873e03f805a061873a03581fa040d4a664240d703596f9016c0fe46982f21af818604082c2016a8c2279a6da3a3873a070811652992de36da13d016c6be1cf91a601641171bf8e7684d410303f86be1cf91a60bc81863a3868243386fe18f999903fc6be1cf91a60bc818603f95b65f582c60ffa8c2279a6da3a3984e070983639ea8dd03fc6be1cf91a60bc81869c38e8e0408e764c740a301d802e01191a606180a22598e8e03f836a04581563a3870e04aa1cd055d1a63a38966337a84a2bc86ae2e7874a5e18746098990a6fa9c5a7089c364a89b51045d1a63a38966337811639b870e8d48f3a051cf5232c9d3d045d1a63a389662bc86ae2e787463378e6e1c38262039a35103fccde08380fe621983639e870232ba35103fdf6e39d87028d440c3531918101dc02e01191a6061801201d86b61a980fe03096a671b82c20c181460459cfd051e8c29b69cd202f9cc5045c0120458f3e74141171d294a664f40c31a986b60048116030a6da9fd845a3cea8be32c9cc9030e61e0308146a2f9c69051cf3a5aa41172b08b6e1a986b628091a6004874a987a8c21d1811695989e69bfaafe0f98b2e2a18f363668cda3928d1e05194a6644992a32ca8bd051d5c259b96925cc968e5a58b9a0c281b5045c0c204594a6a2f9911045cf525a840ff56697de0c1981a3a991a60618e6e0d3a566a3089e69b68b2a6018bca60089b22a08312aee980901dc02e01191a6061801203f80761af873e0654077469801202889663378e8e01d81167418f3e73f411703099cd01dd1a63a38af225986ae2e799b64a08b261d1aa5e04580766ff411701da8ad03fc046004981a03f86be1cf82f503fc01200b89660d340df5eb9836621842a32b9199029c0fa03f4047004804602980dd03fc94a2b68d7e4708d7229c8fb60cf40df042830d029c012029874a1cf82f9029c74a02986a6004804604280fe000870e1d180dd03fc36e73d40df71999364729b7d029c012011810a077404701188f901ac01a10181a23f540471d288fa02986a600482fa1ad806a0008f0e011987e07b87465c897f25e982ba41b90623fd917eb19a6ee07281e2051404700b81163d58e0a49795b65fe972a03f970a9b88fee7488fbe4488342037804621d9862462ab22613414760b8d2e61640a723e935223e874a01a80121ab813e0b880121ab813e0518f565f5972a3b687020dd88fe1d18af901ac01260480124ce402f066842e01a802e05580a61a9a951029c19a4698156082819a00b801201a80a61c381920cb81860bc82c28498e8e1afa1361ce92dd064c1921ad86a657b4193469820207e86ae0648f3a6894157082801200b819a01a80a60da874a1cf989e1c3815657ba12607f41571ad81924698fc267840a7682873e08c406b066842e082819a00b822601a80a61ad815607f42171ad8215055c15608540a707f806f01b9a023de9a9901be8da245406b089820a066806a0c180a607f406b066874a08282260da802e01a86b64f795be583870e9b88fea3d48fd2582a7ee978a6fe1d1817e57e8222273806d01ac19a1d2820a089836a19b802e1af91a663281861d18236a3686fe01aa3a108dd47a62699ee5db99b9089c02e004822608cda463ce9a41089c01200b819a082874a6288366089830a690a56e07f422757c9a421ad91a6679a71e061420b066842e00b820a5cf873e3af420b00b80125d081ce3d28ebe066802e1d2a6fe5bfa6da58541cf1ad973a5d699ae5bf874a3af419b00b819a073820a08980121aa9c6611380ad089da1e1cf8c366a2420b08281cf066802e07397521aa97f1073c19a07386aa0b841cf066802e5cf873e190419b00b80120668226073836e68e4227066820b0048109066c02e004820a5d480ae604987e08a8199082c20a1ac8012089422b1d288f9089d33a0b58001082c02e004866e0be874a190420357a86ae67841cf1ac81dd066d9ae5c841931ab9a21059cf5604f41471ae8e6904cc6ae4c540ff2b48ade61f40c311484e502ec0ba3ce813102ed582561406b98683b6534402f03f873603f802e2de80c2082801201a8166066836a1c3874205180ee98582ae0b081862b88b7e35992c6922905619780ba0b79076015882a38caa29051c70e1ad81463ce815a5769686064a8b65b041473b6870e0da96fa5a295de9b893c63fa84ae0518fd29fba5e205f87fa5b1419b0598012082802e03080fe01a86b61d0a7f60668f3a71b993ea17a75a5298fee3cf81863ef9cfe2df89de6679cc5066c0ee7419c726508ade0c2998295b8f527378186abb9d01059c012082802e03080fe01a846a1d0819a52b870e1ad8b7a3ce94025298dbe05997c9066c70e0da86b6561951a501946e96882329b8816706182ae3faa48a3f4907a1978a6901acb7a11486be05981ce1c398ca46992821d081863a3806a3ce819a648990a4b7947295f82ce296a80d066c70e873833239e8192a00406b01a9926643a8da))) (q (q (ReplayFast.packedGroup 6 0xcc8820628d3235781be812402708680261df8c06012877a0108bea00d807e3d58f5200c93b6193801204340331a6803101fc0323018c0e3058bfa2fa807e4f291a6779407f004821a009877e301804a1de80422fa803601f93be3d093d6043ebba9e482a2358873276e855d01fc032abb821900cc032043813e3d480121e0813e3498c062fa8d5604c821a1dd8bfa01f89ba7aa8cd24e7935d01fc13237e807e00487820a891fa0628f0e812410f04c875200c8c0e2fa8e8630181460048782358871e2d040330458132043812a00c93763d4936d00cc13212c874a00c412b04c810e3018bea04a80123558df9043c21a00980429bf801204a810e054e8c206c412b48b9375045c1323038bea3a1821a1df8c061de888204589b60048782358976634ca2d604aa359045cbea2208c063548c0e3a1804200487824aca35a04584de8b5812b13ca30d045cbea2208c063548132305811605490a5045c0122208bea00982a204a811501fc07e4dd4147009804a01080364988e6e492413f67193c904cc0121e08c0e2fa8c063058bfa779813200487820868776009877e301877a0108bea3d58f424eb93ca4f5abba456a79247e935e06e9376358818a7a941332fe8c163038bea3019de6086877e1de93be4e686ca4ed864eaee915a9e48efa47c93564da894605e40330868c0e305877a2fa8db28f583b200c412b4df8421035c0d653e41177ff8781043c21a1dd877e723410b1528fad03fc4f27ef8a1e80740df148850a8438a1e8a940d71d384f252740c38bda11a287a30502fc0be145853286940bf853852685840b71c483ee85540a77f69fe21459fcd028dffe2cf8505021c7161c297b901dc31e814406f7ffa4aa141406b8fd8665016e5025204007001949500cc0324818339011c0463d08271011d8823d6988900bc3ba09a4013004802e24186aa1ac80ae1ae91a6011810a2de81da016874a09a903a01a9caa9fc9dad01ac36aa0da4e217d8075016c10a076806a0da806e0af805a2b78e0664685f63a980770c1a58901bd5d259f99ae5ba406b64d9cf6a33969d011d1a608a8045016dcaa0bb997d011c13e4ce81664c897f900bc02e01191a60618012016806a5d69a42469870e865806e699807625989e69b6960e070a1be69482c229787a101dda666a48d228718b36043406f0c889d28ea8cde6a4a1be387a1c101ac02e011805a01a807601b91a6061a8c298794a602189e60454087469818698780863ce91a203f40871d2873e03740779879746469818639ba8c25d28f525d5a5662798b2a2cb8bca2a08a863afabba3cdac0e5d3406f01d91a60618086064821601b408701da61e46981861d2873ea30808602886b657d95be57b8f520c28ea65828f929bf95fd028c6be25980a2a369769028cf5267f408768495faa3686b667b407704c973e073958d01ac05a00b80464698186004974201a95f20b0a61ea309a2a68b91b6628874a103804e69197f668c406b2598f5268f405b00b80464698186004807601686b61a980862db836a02880c20b080b6959a8c2279a6da2cc8bca2a294a602f874a103874201383c601a9e8607c813604a80d672e9c767248ee2029412b7209d161c3842a03e9f7102fcfba65380be65740d70c180be6539d42749804e3b88eae581829902dc0c202886a61ada61e02d80d604a82c20da8b6e2808eda06b80be9c48fba0c190de1038b92724412b0679d69035c2c21d294a6653995e338881a66140c302886a61ad91a600480c2a3089e69b696c207096b61c39e2a5b3a6fe03540c31ad80a25bc86a6469870e9878cde5ad80b632b96c234887868d2aaf68ca40a302880c2279a6da045c2c20da8b6e664870e03f90f23478fe23928e420e88c8272640ff2db999239b8eda1c3a825030c0a21a980fe98780c102dc9d206a82820a280b65b881361019a4a63d862d030cf3a05180c103fc74a98794a6037cce203040d30c180bd030e8be5da40a31a986b64698012028a566a3089e69b68b2e0708bca2a180c203440d709f840e1db40d339b870e3ceaa125aea33632c94a28ca40c31d287463cd83e63668cda3928d1e2b08b6e39b8eda1c38f1a46791ae46a906243b9102288956a4e0ac2e9bb9635028e61ea30976a39b8f525aca17a5af408701686a61ad807600b804602195b65fe83064698186028a566a3089e69b68bca2cb984e60d8a86030988e3ab8f92618827e10380d1030c74a9bf87465ca98625eb83761f2894a9d140a30ff98864698186987a8c23379836613874632b87865eb80de17387b68bd408701686a61ad807600b8046469818602880c2a30a6da0218e6e3ce97fe614a17a60e40879598b529b6a8c246981861d2a6fe1d18a0239b8eda0218cb25f898225c498265e58b9a07881e5021cac2203a07a45f9182418a3ca0218a2210a9ae9030c0a24698186987a8c27db8e6e3d48cfe6129832030a079028d1a6061959639b8f5256ca8c29b695a285e959d016c076) (ReplayFast.packedGroup 6 0xa410306180ff04080fe1488526815a05e2879fc9037d592037a92e10084f68448a1e8af40ff09b853a47840df03780fe47841130088f09040e92e100852a84ca32e287a359012c04a1cc811d012c0ae0128746047404b00480a22838049034c0be871a156147a195031c02276b80223cf9da500dcf3a00d4027009895d02dc0263bd40b30098d7902ac0264dc4087009abd101fc0261e740730098d91018c0260e040430098c1900dcf56008803a62040234698186280800a0048782241803600895ba5d78ac662380421a98ea25ff8306018a61e60e80fa32ca6ee45f918246396568f2902a619920209d98525ec8bbe2a0a64d018c02200d988e4698e6e061404300d802262391a6241975e00295ba06180121e082f25f6ab8a0fb8e76010a102792a135010c03600897da469800a78c80121e086fa1c9981d008c03646989063afa61e00d91a6241800a0048782010a8b6279802258e806216f8f3a013a8b6469800a004878261397ae5ca8d320a7873605b406300981862ce81c200480623278cb2392984e019a4761e196268b78f0e8bf406306180fa018878659c406300487828bd9f8a04f84c6a57404300d80424698906337a1a200d80121e085d61214037469818600280121e0871e00d807ea30808639b806229d82c21a9968a5b1a61e85e96b9018ce6e2b080121e0871e69890f2439905e3df8fe246aa9da01896c670986a672180723d49d1a9b69d65021d1a6061800a00487825be9d6a0b0a126063998e1d09bd616fa116438a02501fc0121e091a6241818600296120b09a9a39b999243c90e63f891aa018a8c269a40631c785b22c6824900dc0121e0871e4698906061800a3cea61ea3080365839a520e49a6500dd1a60618f3a241800a00d86a61ce81fa040966500de8c298780121e08f3a00280360759c8271d94a603e818e64880621039c9100de8c29878f3e0048f3a3b591a60028eae00d89e62f281c22ad807e4718f2635a8e4204f8e4501fc0121e0871e3f78fc643b807e5ad9d1652982c22898b7616c872e0da9cc501fc71e01c96c20638d321e1a32e8b7a03e04f8f1603140730b08306a8840375bc81ae75882c2034400b1ae807200d800a207407300d800a3d286b602191a63a381860048036a128d5e9878cde002878202a99ea67b807e01c9a0102accde1c48e7a8d699da8d4408700d800a3d340731c7a56100dc036259803b004837d00dc96639a800b0218452004800a337812200d8072a6489ca0a2403700480361ad8452002a5461e09ffe021aa76051400b00d86b61148012002884a1ca8a0d002c02600d86b6032808611480121e080b2057803a49980aa048a592285800a04180e60fb80b6864a201041c10689482928b94107041851614ca301041e262149a23502dc452039871201040b300d86b60218452004878280b80b24238df609e40b3114812203980b6010c4527db988632b983500ec02600d86b603286ae0218012926815e0108106044a5920e08a1604a86f202c9e9a00e40b31ab80861148012559a98d010c452004908e37d828623481ea64040371ad80861148012012850e35784521ad80120128782140850e76d803602c86ae234804216a828502cc0261ad80ca1ab80861148012041800aa638a1668581e900dc0121e084521ad804a02185021438072887831a119803501ce4a6a648cde1f588da2349e3900dc4521ad801201287820c6a3d214385021ab80860cba21e423845e86481220d58036a01a2121c482a683e8132824a22e187807231380b20538772889a7ea396828e3a48a1a0b441470049761010e96601040871ad80861cc8966004811e12688f904fc066b0a413318ea22904ac0260d58e0d021c9660048782000871e02140a300480a21e0411f10e82d9045c012357410f55481825a640cb00880121e080ca00fc7160004023004878230283e20f6802200f8bee14085060548d61032c0121e08c0a0f883da2fb80ca1418d62a30837e48d40cb00487820f883da008803e06c8501026cb0e71391a6004878201fc07e59897d20bc921a1c7a0e501fc07e6418b0e71397d263281f600487821cb9c1e4ad87423578d321c7a8768b2407f01f9c5e2c39c4e5f4836602696620c080ca540810e2df8116703aaca8ea9c322439c1d045c10e2c39c4e5f48d662518ae22df801201687820d9809a59880ca540818203c811670c9e4e06f88f5045c1d2096869d043d7d200487820d9809a59880ca54081820e59c41032d7d200487822c39c4e469a61e710921aa309c0e2b19c1e1e1818e461409b0d980121e0807e7178b0e71399b64a091a66328d5e2d489467109c1e34c8ed6280818e44f809a540978670c407f2c39c4e01f950200487825f484566328d5e5189c1d01fcb0e71380121e091a69879c42a309c0e70787863578e8e52680ae34ca3660398cde9c1a40214d404b3da8412023855d010c43e64e86a203298d214188d20a14037048811e4ec80e6337a21d)) (q (ReplayFast.packedGroup 6 0x6791a61a981f6042844a01c811100bc8fa1c1802d044d38a004828679f811101cd38a004874a1cc82fa79f86d5010c116054801208c9d5a4e281f201c816a010812f004938a5f14043004806607a81521a9844a75680f608c938a07b8d021cc804230f812d05ac0f600286be1cf800e0048167000871223e415300482324e29d5a00281f21ac80ae1aa81a21828239051c4ee385a21d01cc1461a98071051c00e183861904bd08e3c240df037818503fcc56025817902cc0120089d5901add5a7ff406307091ea01a404f469a8b60048906054804e279802295989662f2873e1cc8b2e4d48a863cd874606c8d8e02081f2080806219a861208c850d018c12e0798e49013c04e46981860548906a2d801275680621cc874639b97e606d959101dd7e63b1a02d018c01275681863268e6e1c78f3a01d404f054a8b6004822e75680621d0a8b6033872e051804d018e8b6004822e75691a60618152241a6da01886b60038e7602c97e607581ae03f4063a2d801208b9d5a05491a6059806202041679b6822e469890604ea8b60049d5a033a9460bf4153469a8b60508012a8381521439ffea2d801275680f608f415308ca9d1051c01201681869bc890607580fe047cd0203ccc56053405b0048ae22df81fe1ac8059033e8b64b4855e31581420208b7e6679345020d2d200481869bc890607580dd01ac1c2072a456059401b089aac5003c01200380ae06b816e064822a0068be202d8511003c04aa2d8012003822e756800e012a6da08b92d227e80ae01a816a18d82fd01acd0202d404b000804a00480d601a852214584f28528a527f5406b860850a13f9fda294a14d012c04a02b801206b8d02051807e004404f00481ba028400f003804e0028456047404f0028456008400f004800ea2d91a653c941675693f69b6818e53b878634c871e812aaf680f400f003944a53f83c2505400f0038746013400f2a594fea2d94f20049416756871e063800e9bf804f5428f3a541400f00383aa53d82220789fb500cc16a07e400f00c962e003800a52e403300394ba0cb87226d2801246980226d1874a2b198de987a8c26ce9b3e1e1978a523818ead3400f004800e01398dd003c03202685da054800e05f806a8ea98ca6ce962e26480f20c082660338fa26d08fbe7939ab62b8948d01ac00e08b9d5900cc152003822ea2d9d59003d78a00c9b361c1800e6cf818a7f8400f0039b3600cc726071400f01a9b4a00c855e4b481be0208016006800e1c19789003c22e093800e267821d054c7226d240335e28032026804e054403300c85da1c89b4a06084ae1c78426632a3aa40f962e6ce8faa39c403301381525e280326cf41531c89b4a637978aa2d80626cf81526d041c701398de6cc830a5e2804e637a7560718fe901acbae0aa9789016c06a01641cf083801103dc73200840b7073801102ceaf69bca70627e40a72cb9979024c13a1c780920b096664f995ea5948e6e03d9fad024df2a84d8e6e552406301889b600481c20778a82435406326d8dae0188259021c09202980867d740a714785267d840937e49f6a1459fa5021c5327e1407f02480a614894cd018c20601880120218d0236b807e30fa7b9024c0a6865852e85340877ff806e75680922c4407f26d8c320538e4101cc61219a406305a8dae26d806239081da4a2406326d8dae01f8206084816a12f84ce018807205389b636b8e4101fcc5609440730f88e9a2e08b1e21a8a8e1f78c5623980b602780b1018c3e2023abe60188b8201c807e9008085096c93e24e8a829ec40cf0338f9e74890c62c54257232a41504ac12a00442533128e3d03ac0ea57582521d296f503ac0ea4ff801256c871e29091a6a30a61e5b696be055942e5ac818e1e1a04a9c1a32d03ac2525bd80ea1cf8cfd03ac2525bd801256c80ea1cc96a1094cf1e092c35a00e403313a8031090c4ea458423f13a84e108dc4ea0e1423313aa47508ac4ea78d413f13a813d01ac4ea01a405b13a805901bc4ea01b40130048781019c4ea019422713a9565086c4ea93f421713a94a9083c4ea0cd420b13aab9902dc4ea02d420313a90e107fc4ea3f641fb13a834507dc4ea99f41f313a94e107bc4ea54b41eb13a98d1079c4ea2a741df13a9765076c4eaa9241d713a9e69074c4ea94041cf13a92fd072c4eab0e41c313a8d1506fc4eaa7c41bb13aa9f506dc4ea35041b313a965d06bc4ea3da41ab13a8d29068c4ea94b419f13aa4b1066c4ea8fd419713a8421064c4ea105417b13a841905bc4ea104416713a84d5055c4ea357414f13a8d61043c4ea137403308b80321e0403b00e8022004814e06f87820438156357a04a34c953e3ce9d61055c0121e0871e0ff40331c78031054c55a229a1220748f9e149a5b1053d8ca05680121e083fe0538182632802246981860b0871e83990ca7f8414f00880b900ec03a61e4133196865e291412b1ac890602b84ea3f6803d048d4921769a91014dfda1499ff100ac052) (ReplayFast.packedGroup 5 0x2418191007cd02927401b004801a07f801e2418209007c05a0068c5e3158012008801e7568095007c05a2eb801e00e801a3178c56312801207481fe2f88bde9848dc68da818639e8e6e049401f0068c5e00481fe0168022a2d804e00380120748906082822a0619dea1c58401006c01e0058c4eac698ca0069e31007c0720168022004806a2e0a8b6007407301680220048afe31989fa75688d62318bc5007d1a69b18431006cbe62f780ca313809e0058c3e314ab1a00598ca01680221aaa3aa04e8b822eb803a0048b9e0068bba05180720bc818629e81da024861a1a186ee022abce0078119024c0e602480c21769415027c0aa00540632f880b605c8176004806247a8b4e1d1aa65025e48a0258102004406f004871e1c2806d026c09a0278522142a181027dd82865409b75f9fd9014c052871a1a61489ff1014c09a14e8051026e19614a9fe1025e6f28eaa401022e49a1bca46d01cc15e9a3406f60683120168f5660440670038099001c006019954603b96b9019c0064cc80fa019405b004808a0168906075806e9bc814201c8102022806e01c808e2f8807a00480f6025408b01b807227e807a03d8746028407b756801101bc0721d280ae027808e01ea8c202b809e023807201b801101ec17e8eaa8b66328012069807a022808667281862418cde00a81067db8ce20e5a6c203a408f02380f102be3aa2e0807227e855e016a40207388f1027cbe201c80121cc809708f80d5015cb822f1401b004801a00588d200797e600a8f0e01581227e14073005a8b60048b822f08bc629e8a86234807231580122e9874601892d1020c02a42a40776329d5901ce49e08d8eea3cd4027009814a148852e79840675008f523d580ea01393f9010cf1e3d1804e00e4027009814900bc01205980ad009de021459df9007c07600440170058d02004814e315804201f4017010801201c8c5604a80f206b819a03f824200582460374017004806601c801e04a81ae1a98c5603c8016112824206683da0278116010813e03380820008132009802d01cc072004401f00480421408042004823231580f200780961978e89007cc5603c801e004864a18286aa06b4097029809503cc01206586b205e409f33d804200480f24b440974b480120dc809e02580dd01cc502010c0120558012010807a756821600281ea4e2815204da6da5ef8001010c0120108c4e0538d0204b404304581520048066756800a07c81ea010820291a808a))))) (q (q (ReplayFast.packedGroup 4 0x2801a013a9763c285be1d3401f002804e00b401b4e28003000800b001805a0084003004802a1ca800a0009dd25f1400300480be000400b00a872a0029dca00180124b4802627e86e61ba803200582560a0400b00a8012012801a5f1872a001800a00481fa1b6839a5f0401b0348011001c0420048006006872a00aa8b60058069006c01e469818600686b601680060048742015401f01980070048006010807d001c0420018012017800277480bd001c05e010801200686b21ad801e774803a0018085007cb9e0178042004806e005a8b62e0801e009806101bc04227e405f01097c6004405702e83fe036805e056404301080560268011010c05604a8042014c0520044043004804203880671ca8029015c3ca004812a3c580d5013c05a1cc802900fc64a003c012000804e00f800e2c3403f00f8011013c7161c797cd010c11ea2d912500ac06e0004007001807600440070049d5a0168bae8ea8006010807a632a3aa00a403b3ca8219006c01a019805a3d48125006c0121c591a600691a63a3803a0058b822f188c263291a6058403b0049ffe469803a2bf8906013805a008a3aa632813a42a80823ce8005013c05a02c403b00588d2015401b0068012) (ReplayFast.packedGroup 2 0x6803e004819a03880a62394023002802a1ca804e006800200180121578022066801e27581aa3908d765c184d237b8dd9007c04e00180360928f5a0074023002801a013800600dab4200788f22e184a6011401b002802a1ca8002004801a057810e2f8808d007c0c6001401b004801e)) (ReplayFast.packedGroup 1 0x80160068051000c00a000803e00a80062d18b4a07386f5001c01e002800e00189d61ac8022002802a1ca8002)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  have zu := m.upC
  have zp := m.poolC
  have zl := m.lowC
  have zb := m.bitC
  let f := assign z
  dsimp only
  have Z18:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have Z34:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Z35:=m.sepC 1 (by decide)
  have Z87:=zl 1 1 [3,5,9,17,33] (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z146:=zu 3 0 [2,7,11] (by decide)
  have Z149:=zu 3 0 [2,11,19] (by decide)
  have Z152:=zu 3 0 [1,7,11] (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z218:=zl 4 0 [5,6,12,20,36] (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z276:=zu 5 1 [4,7,21] (by decide)
  have Z277:=zu 5 1 [4,7,37] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z286:=zu 5 1 [7,1,37] (by decide)
  have Z289:=zu 5 1 [7,21,37] (by decide)
  have Z292:=zu 5 1 [1,21,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z314:=zu 6 0 [4,14,22] (by decide)
  have Z317:=zu 6 0 [2,14,22] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z369:=zu 7 0 [5,23,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z375:=zl 7 0 [6,5,3,15,39] (by decide)
  have Z377:=zl 7 0 [6,5,15,23,39] (by decide)
  have Z378:=zl 7 0 [6,3,15,23,39] (by decide)
  have Z379:=zl 7 0 [5,3,15,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z460:=zu 9 0 [8,11,13] (by decide)
  have Z466:=zu 9 0 [8,13,41] (by decide)
  have Z470:=zu 9 0 [11,13,1] (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z477:=zu 9 0 [13,1,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z481:=zl 9 0 [8,11,13,1,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z594:=zu 11 1 [10,9,27] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z611:=zu 11 1 [3,27,43] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z692:=zl 13 0 [12,15,9,5,29] (by decide)
  have Z693:=zl 13 0 [12,15,9,5,45] (by decide)
  have Z694:=zl 13 0 [12,15,9,29,45] (by decide)
  have Z695:=zl 13 0 [12,15,5,29,45] (by decide)
  have Z696:=zl 13 0 [12,9,5,29,45] (by decide)
  have Z697:=zl 13 0 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z920:=zu 17 1 [19,21,25] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z928:=zu 17 1 [21,1,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z953:=zu 18 0 [22,26,2] (by decide)
  have Z954:=zu 18 0 [22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z981:=zu 18 1 [22,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1014:=zl 19 0 [18,23,27,3,51] (by decide)
  have Z1017:=zu 19 1 [18,17,27] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1023:=zu 19 1 [18,27,3] (by decide)
  have Z1024:=zu 19 1 [18,27,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1029:=zu 19 1 [17,27,3] (by decide)
  have Z1030:=zu 19 1 [17,27,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1035:=zu 19 1 [27,3,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1071:=zu 20 1 [21,22,4] (by decide)
  have Z1072:=zu 20 1 [21,22,52] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1088:=zu 20 1 [28,4,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1109:=zu 21 0 [23,29,5] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1111:=zu 21 0 [23,5,53] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
  have Z1119:=zl 21 0 [20,23,29,5,53] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1185:=zu 22 1 [20,18,30] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1189:=zu 22 1 [20,30,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1191:=zu 22 1 [18,30,6] (by decide)
  have Z1192:=zu 22 1 [18,30,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1194:=zu 22 1 [30,6,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1202:=zu 23 0 [22,21,19] (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1205:=zu 23 0 [22,21,55] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1208:=zu 23 0 [22,19,55] (by decide)
  have Z1211:=zu 23 0 [22,7,55] (by decide)
  have Z1214:=zu 23 0 [21,19,55] (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1220:=zu 23 0 [19,7,55] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1307:=m.sepC 25 (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1335:=zu 25 1 [24,27,17] (by decide)
  have Z1336:=zu 25 1 [24,27,9] (by decide)
  have Z1337:=zu 25 1 [24,27,57] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1347:=zu 25 1 [27,17,9] (by decide)
  have Z1348:=zu 25 1 [27,17,57] (by decide)
  have Z1349:=zu 25 1 [27,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1389:=zu 26 1 [27,24,10] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1398:=zu 26 1 [24,30,10] (by decide)
  have Z1399:=zu 26 1 [24,30,58] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1440:=zu 27 1 [26,25,31] (by decide)
  have Z1444:=zu 27 1 [26,31,19] (by decide)
  have Z1445:=zu 27 1 [26,31,11] (by decide)
  have Z1450:=zu 27 1 [25,31,19] (by decide)
  have Z1451:=zu 27 1 [25,31,11] (by decide)
  have Z1456:=zu 27 1 [31,19,11] (by decide)
  have Z1463:=zl 27 1 [26,25,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1472:=zu 28 0 [29,24,12] (by decide)
  have Z1473:=zu 28 0 [29,24,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1504:=zu 28 1 [30,24,12] (by decide)
  have Z1505:=zu 28 1 [30,24,60] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1524:=zu 29 0 [28,25,21] (by decide)
  have Z1525:=zu 29 0 [28,25,13] (by decide)
  have Z1526:=zu 29 0 [28,25,61] (by decide)
  have Z1527:=zu 29 0 [28,21,13] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1529:=zu 29 0 [28,13,61] (by decide)
  have Z1536:=zu 29 0 [25,21,13] (by decide)
  have Z1537:=zu 29 0 [25,21,61] (by decide)
  have Z1538:=zu 29 0 [25,13,61] (by decide)
  have Z1539:=zu 29 0 [21,13,61] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1600:=zu 30 1 [31,28,22] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1602:=zu 30 1 [31,28,62] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1607:=zu 30 1 [31,22,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1609:=zu 30 1 [28,26,22] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1612:=zu 30 1 [28,22,14] (by decide)
  have Z1613:=zu 30 1 [28,22,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1753:=zl 33 0 [32,35,37,41,1] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1807:=zl 34 0 [35,32,38,50,2] (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1838:=zu 35 0 [34,33,39] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1843:=zu 35 0 [34,39,51] (by decide)
  have Z1844:=zu 35 0 [34,39,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1881:=zu 35 1 [39,43,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1883:=zu 35 1 [43,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1947:=zu 37 0 [36,39,5] (by decide)
  have Z1950:=zu 37 0 [36,33,5] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1968:=zl 37 0 [36,33,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1983:=zu 37 1 [39,45,53] (by decide)
  have Z1984:=zu 37 1 [39,45,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1987:=zu 37 1 [33,45,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2000:=zu 38 0 [39,36,6] (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2069:=zu 39 0 [47,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2083:=zu 39 1 [38,47,55] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2085:=zu 39 1 [38,55,7] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2089:=zu 39 1 [37,47,55] (by decide)
  have Z2090:=zu 39 1 [37,47,7] (by decide)
  have Z2091:=zu 39 1 [37,55,7] (by decide)
  have Z2092:=zu 39 1 [35,47,55] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2094:=zu 39 1 [35,55,7] (by decide)
  have Z2095:=zu 39 1 [47,55,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2193:=zu 41 1 [43,45,57] (by decide)
  have Z2198:=zu 41 1 [45,33,57] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2381:=zl 45 1 [47,41,37,61,13] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2457:=zl 47 0 [46,45,43,39,15] (by decide)
  have Z2472:=zu 47 1 [45,43,39] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2574:=zl 49 1 [51,53,57,33,17] (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2637:=zu 51 0 [50,59,19] (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2661:=zu 51 1 [50,55,19] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2667:=zu 51 1 [49,55,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2748:=zu 53 0 [55,61,37] (by decide)
  have Z2749:=zu 53 0 [55,61,21] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2751:=zu 53 0 [49,61,37] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2763:=zu 53 1 [52,55,37] (by decide)
  have Z2764:=zu 53 1 [52,55,21] (by decide)
  have Z2770:=zu 53 1 [52,37,21] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2773:=zu 53 1 [55,49,21] (by decide)
  have Z2776:=zu 53 1 [55,37,21] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2801:=zu 54 0 [52,62,38] (by decide)
  have Z2804:=zu 54 0 [50,62,38] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2808:=zl 54 0 [55,52,50,62,38] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2817:=zu 54 1 [55,52,22] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2820:=zu 54 1 [55,50,22] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2822:=zu 54 1 [55,62,22] (by decide)
  have Z2823:=zu 54 1 [55,38,22] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2840:=m.sepC 55 (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2842:=zu 55 0 [54,53,63] (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2845:=zu 55 0 [54,51,63] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2849:=zu 55 0 [54,63,23] (by decide)
  have Z2851:=zu 55 0 [53,51,63] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2853:=zu 55 0 [53,51,23] (by decide)
  have Z2854:=zu 55 0 [53,63,39] (by decide)
  have Z2855:=zu 55 0 [53,63,23] (by decide)
  have Z2857:=zu 55 0 [51,63,39] (by decide)
  have Z2858:=zu 55 0 [51,63,23] (by decide)
  have Z2859:=zu 55 0 [51,39,23] (by decide)
  have Z2860:=zu 55 0 [63,39,23] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2878:=zu 55 1 [53,51,39] (by decide)
  have Z2887:=zl 55 1 [54,53,51,63,39] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2889:=zl 55 1 [54,53,51,39,23] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2892:=zl 55 1 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2953:=zu 57 0 [56,61,25] (by decide)
  have Z2956:=zu 57 0 [56,41,25] (by decide)
  have Z2958:=zu 57 0 [59,61,41] (by decide)
  have Z2959:=zu 57 0 [59,61,25] (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2965:=zu 57 0 [61,41,25] (by decide)
  have Z2982:=zu 57 1 [56,41,25] (by decide)
  have Z2992:=zu 57 1 [49,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2994:=zl 57 1 [56,59,61,49,25] (by decide)
  have Z2995:=zl 57 1 [56,59,61,41,25] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z2998:=zl 57 1 [59,61,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3069:=zu 59 0 [63,51,43] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3153:=zl 60 1 [61,62,56,52,28] (by decide)
  have Z3160:=zu 61 0 [60,63,53] (by decide)
  have Z3162:=zu 61 0 [60,63,29] (by decide)
  have Z3167:=zu 61 0 [60,53,29] (by decide)
  have Z3169:=zu 61 0 [63,57,53] (by decide)
  have Z3171:=zu 61 0 [63,57,29] (by decide)
  have Z3173:=zu 61 0 [63,53,29] (by decide)
  have Z3176:=zu 61 0 [57,53,29] (by decide)
  have Z3183:=zl 61 0 [60,57,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3213:=zu 62 0 [63,60,54] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3250:=zu 62 1 [60,58,30] (by decide)
  have Z3252:=zu 62 1 [60,54,30] (by decide)
  have Z3255:=zu 62 1 [58,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3265:=zu 63 0 [62,61,59] (by decide)
  have Z3266:=zu 63 0 [62,61,55] (by decide)
  have Z3267:=zu 63 0 [62,61,47] (by decide)
  have Z3269:=zu 63 0 [62,59,55] (by decide)
  have Z3270:=zu 63 0 [62,59,47] (by decide)
  have Z3272:=zu 63 0 [62,55,47] (by decide)
  have Z3275:=zu 63 0 [61,59,55] (by decide)
  have Z3276:=zu 63 0 [61,59,47] (by decide)
  have Z3278:=zu 63 0 [61,55,47] (by decide)
  have Z3281:=zu 63 0 [59,55,47] (by decide)
  have Z3317:=zb 0 0 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3323:=zb 0 3 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3327:=zb 0 5 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3337:=m.conC 10 (by decide)
  have Z3339:=m.conC 11 (by decide)
  have Z3351:=zb 3 0 (by decide)
  have Z3353:=zb 3 2 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3359:=zb 3 5 (by decide)
  have Z3366:=zb 4 3 (by decide)
  have Z3373:=zb 5 1 (by decide)
  have Z3375:=zb 5 2 (by decide)
  have Z3392:=zb 7 0 (by decide)
  have Z3394:=zb 7 2 (by decide)
  have Z3395:=zb 7 3 (by decide)
  have Z3397:=zb 7 4 (by decide)
  have Z3412:=zb 9 0 (by decide)
  have Z3417:=zb 9 3 (by decide)
  have Z3432:=zb 11 0 (by decide)
  have Z3433:=zb 11 1 (by decide)
  have Z3434:=zb 11 2 (by decide)
  have Z3436:=zb 11 3 (by decide)
  have Z3437:=zb 11 4 (by decide)
  have Z3439:=zb 11 5 (by decide)
  have Z3451:=zb 13 0 (by decide)
  have Z3452:=zb 13 1 (by decide)
  have Z3454:=zb 13 2 (by decide)
  have Z3455:=zb 13 3 (by decide)
  have Z3456:=zb 13 4 (by decide)
  have Z3458:=zb 13 5 (by decide)
  have Z3460:=zb 14 0 (by decide)
  have Z3462:=zb 14 1 (by decide)
  have Z3463:=zb 14 2 (by decide)
  have Z3464:=zb 14 3 (by decide)
  have Z3465:=zb 14 4 (by decide)
  have Z3467:=zb 14 5 (by decide)
  have Z3488:=zb 17 0 (by decide)
  intro h16 h62 h64 h78 h92 h95 h96 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u28 := (R u92 (m.sepC 27 (by decide)) 92)
  have u31 := (R u95 (m.sepC 30 (by decide)) 95)
  have u32 := (R u96 (m.sepC 31 (by decide)) 96)
  have u94 := (R u96 (R u95 (R u92 (zu 31 1 [30,29,27] (by decide)) 92) 95) 96)
  have u88 := (R u96 (R u95 (R u92 (zu 31 1 [30,27,23] (by decide)) 92) 95) 96)
  have u80 := (R u96 (R u95 (R u92 (zu 31 1 [30,27,15] (by decide)) 92) 95) 96)
  have u128 := (R u96 (R u95 (R u92 (zu 31 1 [30,27,63] (by decide)) 92) 95) 96)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s31579 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 17 1 (by decide)),(R (zp false [5,17,29] [] 0 0 (by decide)) u94 94),bk1.1.1.1.1.2.1⟩,⟨Z922,(R (zp true [7,11,59] [] 0 0 (by decide)) u124 124),Z922,Z922⟩,⟨Z1850,(R (zp true [13,28,35] [] 0 0 (by decide)) u78 78),Z1850,Z1850⟩,⟨bk113.1.2.1.1.1,(zp true [25,28,62] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩⟩,⟨⟨Z164,(zb 42 3 (by decide)),(R (zp false [9,17,29] [] 0 0 (by decide)) u94 94),Z164⟩,⟨Z1101,(zp true [7,25,55] [] 0 0 (by decide)),Z1101,Z1101⟩,⟨Z2006,(zp true [14,25,47] [] 0 0 (by decide)),Z2006,Z2006⟩,⟨bk113.2.2.1.1.1,(zp true [28,55,62] [] 0 0 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨Z335,(R (zp true [11,13] [32] 0 1 (by decide)) u78 78),(R (zp false [17,18,29] [] 0 0 (by decide)) u94 94),Z335⟩,⟨Z1301,(zp true [11,19,41] [] 0 0 (by decide)),Z1301,Z1301⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (zp true [19,25,59] [] 0 0 (by decide)) u124 124),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨(R u64 Z2851 64),(R (zp false [5,23] [40] 1 0 (by decide)) u88 88),(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨bk43.1.1.1.1.1,(R (zp true [25,59] [32] 0 1 (by decide)) u124 124),(R (zp false [23,51,53] [] 0 0 (by decide)) u88 88),bk43.1.1.1.1.1⟩,⟨(R u62 Z1526 62),(R (zp true [13,14,22] [] 0 0 (by decide)) u78 78),(R u62 Z1526 62),(R u62 Z1526 62)⟩,⟨bk45.2.1.1.1.1,(zp true [21,38,47] [] 0 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨(R u64 (R u62 Z3162 62) 64),(zp false [51,57] [46] 0 1 (by decide)),(R u64 (R u62 Z3162 62) 64),(R u64 (R u62 Z3162 62) 64)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 23 0 (by decide)),(R (zp false [5,29,39] [] 0 0 (by decide)) u94 94),bk65.1.1.2.2.1.2⟩,⟨Z984,(zp true [7,14,19] [] 0 0 (by decide)),Z984,Z984⟩,⟨Z1883,(R (zp true [13,37,41] [] 0 0 (by decide)) u78 78),Z1883,Z1883⟩,⟨bk113.1.2.2.1.2.1,(zp true [25,41,55] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨Z194,(zb 51 0 (by decide)),(zp false [9,39,57] [] 0 0 (by decide)),Z194⟩,⟨Z1127,(R (zp true [7,35,59] [] 0 0 (by decide)) u124 124),Z1127,Z1127⟩,⟨Z2048,(zp true [14,28,62] [] 0 0 (by decide)),Z2048,Z2048⟩,⟨Z2770,(R (zp true [35,59,62] [] 0 0 (by decide)) u124 124),Z2770,Z2770⟩⟩,⟨⟨Z360,(R (zp true [13,37] [32] 0 1 (by decide)) u78 78),(R (zp false [17,24,29] [] 0 0 (by decide)) u94 94),Z360⟩,⟨(R Z1330 u28 28),(R (zp true [11,22,59] [] 0 0 (by decide)) u124 124),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2204,(R (zp true [19,28,59] [] 0 0 (by decide)) u124 124),Z2204,Z2204⟩,⟨(R (R Z2890 u88 88) u128 128),(R (R (R (zp false [15,29] [46] 0 0 (by decide)) u16 16) u80 80) u94 94),(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R (zp true [28,59] [32] 0 1 (by decide)) u124 124),(R (zp false [29,39,54] [] 0 0 (by decide)) u94 94),(R (R Z590 u16 16) u28 28)⟩,⟨(R u96 (R u95 Z1606 95) 96),(R (zp true [13,19,28] [] 0 0 (by decide)) u78 78),(R u96 (R u95 Z1606 95) 96),(R u96 (R u95 Z1606 95) 96)⟩,⟨bk109.1.2.2.1.1,(zp true [22,25,38] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨(R u64 (R u62 Z3267 62) 64),(R (R (R (zp false [3,15,29] [] 0 0 (by decide)) u16 16) u80 80) u94 94),(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 28 5 (by decide)),(R (R (zp false [6,15,51] [] 0 0 (by decide)) u16 16) u80 80),bk65.1.2.1.1.2.2⟩,⟨(R u92 Z1017 92),(zp true [7,19,28] [] 0 0 (by decide)),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1943,(R (zp true [13,47,62] [] 0 0 (by decide)) u78 78),Z1943,Z1943⟩,⟨bk113.2.1.2.1.2.1,(R (zp true [26,37,59] [] 0 0 (by decide)) u124 124),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨Z261,(zb 59 1 (by decide)),(R (R (R (zp false [15,20,23] [] 0 0 (by decide)) u16 16) u80 80) u88 88),Z261⟩,⟨Z1160,(zp true [7,55,62] [] 0 0 (by decide)),Z1160,Z1160⟩,⟨Z2064,(zp true [14,47,62] [] 0 0 (by decide)),Z2064,Z2064⟩,⟨Z2808,(R (zp true [38,55,59] [] 0 0 (by decide)) u124 124),Z2808,Z2808⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),(zp true [14,47] [16] 1 0 (by decide)),(zp false [18,24,39] [] 0 0 (by decide)),(R (R Z403 u80 80) u88 88)⟩,⟨(R u95 (R u92 Z1387 92) 95),(zp true [11,26,55] [] 0 0 (by decide)),(R u95 (R u92 Z1387 92) 95),(R u95 (R u92 Z1387 92) 95)⟩,⟨bk107.1.2.2.2.1.2,(zp true [19,41,62] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨Z2992,(zp false [18,20] [46] 0 1 (by decide)),Z2992,Z2992⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(zp true [38,47] [32] 0 1 (by decide)),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1731,(R (zp true [13,21,55] [] 0 0 (by decide)) u78 78),Z1731,Z1731⟩,⟨bk109.2.1.2.2.2.2,(R (zp true [22,28,59] [] 0 0 (by decide)) u124 124),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩,⟨Z3351,(R (zp false [3,20,29] [] 0 0 (by decide)) u94 94),Z3351,Z3351⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 37 3 (by decide)),(R (zp false [6,29,53] [] 0 0 (by decide)) u94 94),bk65.2.1.2.1.2.1⟩,⟨Z1071,(zp true [7,22,28] [] 0 0 (by decide)),Z1071,Z1071⟩,⟨Z1981,(zp true [14,21,22] [] 0 0 (by decide)),Z1981,Z1981⟩,⟨Z2661,(zp true [28,35,55] [] 0 0 (by decide)),Z2661,Z2661⟩⟩,⟨⟨(R Z298 u78 78),(zb 62 3 (by decide)),(R (R (R (zp false [15,29,51] [] 0 0 (by decide)) u16 16) u80 80) u94 94),(R Z298 u78 78)⟩,⟨Z1204,(zp true [11,14,28] [] 0 0 (by decide)),Z1204,Z1204⟩,⟨Z2086,(zp true [19,22,28] [] 0 0 (by decide)),Z2086,Z2086⟩,⟨Z2833,(R (R (zp false [3,15] [46] 0 0 (by decide)) u16 16) u80 80),Z2833,Z2833⟩⟩,⟨⟨Z472,(zp true [22,41] [32] 0 1 (by decide)),(R (zp false [20,29,39] [] 0 0 (by decide)) u94 94),Z472⟩,⟨Z1466,(R (zp true [11,37,59] [] 0 0 (by decide)) u124 124),Z1466,Z1466⟩,⟨bk43.2.1.2.2.1.1,(zp true [21,25,37] [] 0 0 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨(R Z3047 u124 124),(R (zp false [24,29] [46] 0 1 (by decide)) u94 94),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u95 Z767 95),(zp true [47,62] [16] 1 0 (by decide)),(R u95 Z767 95),(R u95 Z767 95)⟩,⟨Z1782,(R (zp true [13,25,37] [] 0 0 (by decide)) u78 78),Z1782,Z1782⟩,⟨(R (R Z2484 u80 80) u128 128),(zp true [22,47,55] [] 0 0 (by decide)),(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩,⟨Z3436,(R (zp false [5,9,23] [] 0 0 (by decide)) u88 88),Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 17 5 (by decide)),(R (zp false [5,18,29] [] 0 0 (by decide)) u94 94),(R u1 Z18 1)⟩,⟨Z930,(R (zp true [7,13,22] [] 0 0 (by decide)) u78 78),Z930,Z930⟩,⟨Z1859,(R (zp true [13,28,47] [] 0 0 (by decide)) u78 78),Z1859,Z1859⟩,⟨bk113.1.2.1.1.2.1,(R (zp true [25,35,59] [] 0 0 (by decide)) u124 124),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩⟩,⟨⟨Z178,(zb 44 1 (by decide)),(R (zp false [9,20,29] [] 0 0 (by decide)) u94 94),Z178⟩,⟨Z1105,(zp true [7,26,41] [] 0 0 (by decide)),Z1105,Z1105⟩,⟨Z2021,(zp true [14,26,28] [] 0 0 (by decide)),Z2021,Z2021⟩,⟨bk113.2.1.2.2.2.2,(zp true [35,37,55] [] 0 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨Z345,(zp true [11,38] [32] 0 1 (by decide)),(R (zp false [17,20,23] [] 0 0 (by decide)) u88 88),Z345⟩,⟨Z1306,(zp true [11,19,62] [] 0 0 (by decide)),Z1306,Z1306⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp true [19,26,37] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨(R u64 Z2855 64),(R (zp false [6,29] [40] 0 0 (by decide)) u94 94),(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨bk107.1.1.1.1.1,(zp true [26,47] [32] 0 1 (by decide)),(R (zp false [24,29,53] [] 0 0 (by decide)) u94 94),bk107.1.1.1.1.1⟩,⟨Z1536,(R (zp true [13,14,35] [] 0 0 (by decide)) u78 78),Z1536,Z1536⟩,⟨bk45.1.2.1.2.2.1,(R (zp true [21,41,59] [] 0 0 (by decide)) u124 124),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨(R u64 (R u62 Z3173 62) 64),(zp false [3,5,39] [] 0 0 (by decide)),(R u64 (R u62 Z3173 62) 64),(R u64 (R u62 Z3173 62) 64)⟩⟩⟩,⟨⟨⟨Z35,(zb 24 4 (by decide)),(R (zp false [5,29,57] [] 0 0 (by decide)) u94 94),Z35⟩,⟨Z989,(zp true [7,14,28] [] 0 0 (by decide)),Z989,Z989⟩,⟨Z1887,(R (zp true [13,37,62] [] 0 0 (by decide)) u78 78),Z1887,Z1887⟩,⟨bk113.1.2.2.2.1,(R (zp true [25,47,59] [] 0 0 (by decide)) u124 124),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨Z218,(zb 51 5 (by decide)),(R (R (zp false [15,17,24] [] 0 0 (by decide)) u16 16) u80 80),Z218⟩,⟨(R (R Z1142 u88 88) u94 94),(zp true [7,37,55] [] 0 0 (by decide)),(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨Z2052,(zp true [14,35,62] [] 0 0 (by decide)),Z2052,Z2052⟩,⟨(R Z2781 u126 126),(zp true [37,41,62] [] 0 0 (by decide)),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z369,(R (zp true [13,47] [16] 1 0 (by decide)) u78 78),(R (zp false [17,29,51] [] 0 0 (by decide)) u94 94),Z369⟩,⟨(R u92 Z1337 92),(zp true [11,25,35] [] 0 0 (by decide)),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨bk43.1.2.2.2.2.2,(R (zp true [19,35,59] [] 0 0 (by decide)) u124 124),bk43.1.2.2.2.2.2,bk43.1.2.2.2.2.2⟩,⟨bk113.2.2.2.1.2.2,(R (R (zp false [15,39] [40] 0 0 (by decide)) u16 16) u80 80),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨(R u92 Z599 92),(zp true [35,41] [32] 0 1 (by decide)),(R (zp false [29,51,57] [] 0 0 (by decide)) u94 94),(R u92 Z599 92)⟩,⟨(R u95 Z1610 95),(R (zp true [13,19,47] [] 0 0 (by decide)) u78 78),(R u95 Z1610 95),(R u95 Z1610 95)⟩,⟨Z2329,(R (zp true [22,25,59] [] 0 0 (by decide)) u124 124),Z2329,Z2329⟩,⟨(R u64 (R u62 Z3275 62) 64),(R (R (zp false [3,15,53] [] 0 0 (by decide)) u16 16) u80 80),(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 33 1 (by decide)),(R (zp false [6,17,23] [] 0 0 (by decide)) u88 88),bk65.1.2.2.1.1⟩,⟨(R u92 Z1024 92),(R (zp true [7,19,59] [] 0 0 (by decide)) u124 124),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1956,(zp true [14,19,21] [] 0 0 (by decide)),Z1956,Z1956⟩,⟨bk113.2.1.1.2.2.2,(R (zp true [26,38,59] [] 0 0 (by decide)) u124 124),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨Z269,(zb 59 4 (by decide)),(R (R (zp false [15,20,54] [] 0 0 (by decide)) u16 16) u80 80),Z269⟩,⟨(R u95 Z1185 95),(R (zp true [11,13,25] [] 0 0 (by decide)) u78 78),(R u95 Z1185 95),(R u95 Z1185 95)⟩,⟨Z2068,(zp true [19,21,25] [] 0 0 (by decide)),Z2068,Z2068⟩,⟨Z2816,(R (zp true [41,47,59] [] 0 0 (by decide)) u124 124),Z2816,Z2816⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(R (zp true [14,59] [32] 0 1 (by decide)) u124 124),(R (zp false [18,29,53] [] 0 0 (by decide)) u94 94),bk1.2.2.2.2.1.2⟩,⟨(R u92 Z1395 92),(zp true [11,28,37] [] 0 0 (by decide)),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨bk107.1.2.2.1.2.2,(R (zp true [19,55,59] [] 0 0 (by decide)) u124 124),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨(R Z2996 u124 124),(R (zp false [18,29] [46] 0 1 (by decide)) u94 94),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R Z692 u16 16),(zp true [38,62] [32] 0 1 (by decide)),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1755,(R (zp true [13,22,28] [] 0 0 (by decide)) u78 78),Z1755,Z1755⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp true [22,37,41] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨Z3366,(R (zp false [3,23,53] [] 0 0 (by decide)) u88 88),Z3366,Z3366⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 38 3 (by decide)),(zp false [6,39,57] [] 0 0 (by decide)),bk65.2.1.1.1.2.1⟩,⟨Z1088,(zp true [7,22,41] [] 0 0 (by decide)),Z1088,Z1088⟩,⟨Z1985,(zp true [14,21,55] [] 0 0 (by decide)),Z1985,Z1985⟩,⟨(R Z2675 u124 124),(R (zp true [28,37,59] [] 0 0 (by decide)) u124 124),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z309,(R (zp true [7,13] [32] 0 1 (by decide)) u78 78),(R (R (zp false [15,33,39] [] 0 0 (by decide)) u16 16) u80 80),Z309⟩,⟨Z1211,(zp true [11,14,47] [] 0 0 (by decide)),Z1211,Z1211⟩,⟨Z2090,(zp true [19,22,47] [] 0 0 (by decide)),Z2090,Z2090⟩,⟨Z2837,(R (zp false [3,23] [46] 0 1 (by decide)) u88 88),Z2837,Z2837⟩⟩,⟨⟨Z481,(R (zp true [22,59] [32] 0 1 (by decide)) u124 124),(R (zp false [20,29,57] [] 0 0 (by decide)) u94 94),Z481⟩,⟨(R Z1489 u31 31),(zp true [11,38,62] [] 0 0 (by decide)),(R Z1489 u31 31),(R Z1489 u31 31)⟩,⟨bk43.2.1.2.2.1.2,(zp true [21,26,37] [] 0 0 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨Z3105,(R (zp false [29,39] [40] 1 0 (by decide)) u94 94),Z3105,Z3105⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (zp true [59,62] [32] 0 0 (by decide)) u124 124),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨bk107.1.1.2.1.2.2,(R (zp true [13,25,55] [] 0 0 (by decide)) u78 78),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk49.1.1.1.2.1,(zp true [22,55,62] [] 0 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,⟨Z3452,(R (R (zp false [5,15,18] [] 0 0 (by decide)) u16 16) u80 80),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 18 4 (by decide)),(zp false [5,20,57] [] 0 0 (by decide)),bk65.1.1.1.1.1⟩,⟨Z934,(R (zp true [7,13,35] [] 0 0 (by decide)) u78 78),Z934,Z934⟩,⟨Z1870,(R (zp true [13,35,37] [] 0 0 (by decide)) u78 78),Z1870,Z1870⟩,⟨bk49.1.2.1.2.2.2,(R (zp true [25,37,59] [] 0 0 (by decide)) u124 124),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩⟩,⟨⟨Z185,(zb 47 0 (by decide)),(R (zp false [9,24,29] [] 0 0 (by decide)) u94 94),Z185⟩,⟨Z1109,(zp true [7,28,47] [] 0 0 (by decide)),Z1109,Z1109⟩,⟨Z2029,(R (zp true [14,26,59] [] 0 0 (by decide)) u124 124),Z2029,Z2029⟩,⟨(R u62 Z2748 62),(zp true [35,38,55] [] 0 0 (by decide)),(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨Z350,(R (zp true [11,59] [32] 0 1 (by decide)) u124 124),(zp false [17,20,53] [] 0 0 (by decide)),Z350⟩,⟨Z1314,(zp true [11,21,55] [] 0 0 (by decide)),Z1314,Z1314⟩,⟨Z2176,(R (zp true [19,26,59] [] 0 0 (by decide)) u124 124),Z2176,Z2176⟩,⟨(R u64 Z2860 64),(zp false [9,18] [46] 0 1 (by decide)),(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(zp true [28,35] [32] 0 1 (by decide)),(zp false [24,53,57] [] 0 0 (by decide)),bk107.1.1.1.2.1.2⟩,⟨(R Z1540 u32 32),(R (zp true [13,14,47] [] 0 0 (by decide)) u78 78),(R Z1540 u32 32),(R Z1540 u32 32)⟩,⟨bk109.1.2.2.2.2.2,(zp true [21,47,62] [] 0 0 (by decide)),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,⟨(R u64 Z3213 64),(zp false [3,6,51] [] 0 0 (by decide)),(R u64 Z3213 64),(R u64 Z3213 64)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 26 0 (by decide)),(R (zp false [6,9,29] [] 0 0 (by decide)) u94 94),bk1.1.2.1.2.1.1⟩,⟨Z995,(zp true [7,14,41] [] 0 0 (by decide)),Z995,Z995⟩,⟨bk45.1.1.2.2.1,(R (R (zp true [13,38,59] [] 0 0 (by decide)) u78 78) u124 124),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨bk113.1.2.1.2.1,(R (zp true [25,59,62] [] 0 0 (by decide)) u124 124),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(zb 53 5 (by decide)),(R (R (zp false [15,17,53] [] 0 0 (by decide)) u16 16) u80 80),bk65.2.2.1.2.1.1⟩,⟨(R (R Z1147 u88 88) u94 94),(zp true [7,38,62] [] 0 0 (by decide)),(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨Z2056,(zp true [14,38,41] [] 0 0 (by decide)),Z2056,Z2056⟩,⟨(R Z2785 u126 126),(R (zp true [37,55,59] [] 0 0 (by decide)) u124 124),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R Z378 u16 16),(R (R (zp true [13,59] [32] 0 1 (by decide)) u78 78) u124 124),(zp false [17,51,53] [] 0 0 (by decide)),(R Z378 u16 16)⟩,⟨(R u92 Z1349 92),(zp true [11,25,55] [] 0 0 (by decide)),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨bk43.1.2.2.1.2.2,(zp true [19,37,55] [] 0 0 (by decide)),bk43.1.2.2.1.2.2,bk43.1.2.2.1.2.2⟩,⟨Z2946,(R (zp false [17,23] [40] 1 0 (by decide)) u88 88),Z2946,Z2946⟩⟩,⟨⟨Z618,(zp true [37,38] [32] 0 1 (by decide)),(zp false [33,39,57] [] 0 0 (by decide)),Z618⟩,⟨(R u95 Z1614 95),(R (zp true [13,21,22] [] 0 0 (by decide)) u78 78),(R u95 Z1614 95),(R u95 Z1614 95)⟩,⟨bk45.2.1.2.2.2.2,(zp true [22,26,47] [] 0 0 (by decide)),bk45.2.1.2.2.2.2,bk45.2.1.2.2.2.2⟩,⟨Z3317,(R (zp false [3,17,29] [] 0 0 (by decide)) u94 94),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z87,(zb 34 0 (by decide)),(zp false [6,18,57] [] 0 0 (by decide)),Z87⟩,⟨Z1031,(zp true [7,21,35] [] 0 0 (by decide)),Z1031,Z1031⟩,⟨Z1965,(zp true [14,19,28] [] 0 0 (by decide)),Z1965,Z1965⟩,⟨Z2637,(zp true [26,41,62] [] 0 0 (by decide)),Z2637,Z2637⟩⟩,⟨⟨Z285,(zb 61 1 (by decide)),(R (R (R (zp false [15,23,51] [] 0 0 (by decide)) u16 16) u80 80) u88 88),Z285⟩,⟨(R u95 Z1189 95),(R (zp true [11,13,37] [] 0 0 (by decide)) u78 78),(R u95 Z1189 95),(R u95 Z1189 95)⟩,⟨Z2078,(zp true [19,21,37] [] 0 0 (by decide)),Z2078,Z2078⟩,⟨Z2820,(R (zp true [41,59,62] [] 0 0 (by decide)) u124 124),Z2820,Z2820⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(zp true [19,47] [32] 0 1 (by decide)),(R (R (zp false [20,23,29] [] 0 0 (by decide)) u88 88) u94 94),bk65.2.2.2.1.2.1⟩,⟨(R u95 Z1403 95),(zp true [11,28,55] [] 0 0 (by decide)),(R u95 Z1403 95),(R u95 Z1403 95)⟩,⟨bk107.2.1.1.1.2.1,(zp true [21,22,37] [] 0 0 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨bk43.2.2.2.2.1.2,(zp false [18,57] [46] 0 1 (by decide)),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨Z696,(R (zp true [41,59] [16] 0 0 (by decide)) u124 124),Z696,Z696⟩,⟨Z1771,(R (zp true [13,22,41] [] 0 0 (by decide)) u78 78),Z1771,Z1771⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp true [22,37,62] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨Z3394,(R (zp false [3,29,51] [] 0 0 (by decide)) u94 94),Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z146,(zb 41 1 (by decide)),(R (R (zp false [9,15,24] [] 0 0 (by decide)) u16 16) u80 80),Z146⟩,⟨Z1093,(zp true [7,22,62] [] 0 0 (by decide)),Z1093,Z1093⟩,⟨Z1990,(zp true [14,22,28] [] 0 0 (by decide)),Z1990,Z1990⟩,⟨(R Z2680 u124 124),(zp true [28,41,47] [] 0 0 (by decide)),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z320,(zp true [7,28] [32] 0 1 (by decide)),(R (R (zp false [15,39,53] [] 0 0 (by decide)) u16 16) u80 80),Z320⟩,⟨(R Z1223 u32 32),(zp true [11,19,21] [] 0 0 (by decide)),(R Z1223 u32 32),(R Z1223 u32 32)⟩,⟨Z2094,(zp true [19,25,26] [] 0 0 (by decide)),Z2094,Z2094⟩,⟨Z2841,(zp false [3,51] [46] 0 1 (by decide)),Z2841,Z2841⟩⟩,⟨⟨Z501,(zp true [25,41] [32] 0 1 (by decide)),(R (R (zp false [23,29,39] [] 0 0 (by decide)) u88 88) u94 94),Z501⟩,⟨(R u95 Z1505 95),(zp true [11,41,62] [] 0 0 (by decide)),(R u95 Z1505 95),(R u95 Z1505 95)⟩,⟨bk107.2.1.2.1.2.2,(zp true [21,28,47] [] 0 0 (by decide)),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨bk45.2.2.2.2.1.2,(R (zp false [29,53] [46] 0 1 (by decide)) u94 94),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [7,11,22] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨bk107.1.1.2.2.2.1,(R (zp true [13,26,35] [] 0 0 (by decide)) u78 78),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk113.1.1.1.2.2.1,(zp true [25,26,47] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,⟨Z3458,(R (R (R (zp false [5,15,29] [] 0 0 (by decide)) u16 16) u80 80) u94 94),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 20 1 (by decide)),(R (zp false [5,23,53] [] 0 0 (by decide)) u88 88),bk65.1.1.1.2.2.2⟩,⟨Z954,(R (zp true [7,13,47] [] 0 0 (by decide)) u78 78),Z954,Z954⟩,⟨Z1879,(R (zp true [13,35,55] [] 0 0 (by decide)) u78 78),Z1879,Z1879⟩,⟨bk49.1.2.2.1.2.2,(zp true [25,38,55] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩⟩,⟨⟨Z190,(zb 47 5 (by decide)),(R (zp false [9,29,53] [] 0 0 (by decide)) u94 94),Z190⟩,⟨Z1113,(zp true [7,35,38] [] 0 0 (by decide)),Z1113,Z1113⟩,⟨Z2043,(zp true [14,28,41] [] 0 0 (by decide)),Z2043,Z2043⟩,⟨(R u62 Z2754 62),(R (zp true [35,41,59] [] 0 0 (by decide)) u124 124),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z354,(R (zp true [13,14] [32] 0 1 (by decide)) u78 78),(R (zp false [17,23,39] [] 0 0 (by decide)) u88 88),Z354⟩,⟨Z1324,(zp true [11,22,28] [] 0 0 (by decide)),Z1324,Z1324⟩,⟨Z2198,(zp true [19,28,38] [] 0 0 (by decide)),Z2198,Z2198⟩,⟨Z2878,(R (R (R (zp false [15,23] [40] 0 0 (by decide)) u16 16) u80 80) u88 88),Z2878,Z2878⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),(zp true [28,47] [16] 1 0 (by decide)),(R (zp false [29,33,54] [] 0 0 (by decide)) u94 94),(R (R Z586 u16 16) u28 28)⟩,⟨(R u96 (R u95 Z1602 95) 96),(R (zp true [13,19,21] [] 0 0 (by decide)) u78 78),(R u96 (R u95 Z1602 95) 96),(R u96 (R u95 Z1602 95) 96)⟩,⟨bk109.1.2.2.1.2,(zp true [22,25,26] [] 0 0 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨(R u95 Z3255 95),(R (R (zp false [3,15,18] [] 0 0 (by decide)) u16 16) u80 80),(R u95 Z3255 95),(R u95 Z3255 95)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 26 5 (by decide)),(R (R (R (zp false [6,15,23] [] 0 0 (by decide)) u16 16) u80 80) u88 88),bk1.1.2.2.2.1.1⟩,⟨Z1002,(zp true [7,19,21] [] 0 0 (by decide)),Z1002,Z1002⟩,⟨bk109.1.1.2.1.2,(R (R (zp true [13,41,59] [] 0 0 (by decide)) u78 78) u124 124),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨bk49.2.1.1.2.2.2,(zp true [26,28,62] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 54 5 (by decide)),(R (R (zp false [15,18,39] [] 0 0 (by decide)) u16 16) u80 80),bk65.2.1.2.2.2.2⟩,⟨Z1152,(zp true [7,47,55] [] 0 0 (by decide)),Z1152,Z1152⟩,⟨Z2060,(R (zp true [14,41,59] [] 0 0 (by decide)) u124 124),Z2060,Z2060⟩,⟨Z2797,(zp true [38,41,55] [] 0 0 (by decide)),Z2797,Z2797⟩⟩,⟨⟨Z386,(zp true [14,35] [32] 0 1 (by decide)),(R (zp false [18,23,39] [] 0 0 (by decide)) u88 88),Z386⟩,⟨(R (R Z1381 u28 28) u31 31),(zp true [11,26,35] [] 0 0 (by decide)),(R (R Z1381 u28 28) u31 31),(R (R Z1381 u28 28) u31 31)⟩,⟨bk43.2.1.1.2.1.2,(R (zp true [19,38,59] [] 0 0 (by decide)) u124 124),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨(R u62 Z2959 62),(R (zp false [17,29] [46] 0 1 (by decide)) u94 94),(R u62 Z2959 62),(R u62 Z2959 62)⟩⟩,⟨⟨bk45.1.1.1.2.2.2,(R (zp true [37,59] [16] 1 0 (by decide)) u124 124),(zp false [53,54,57] [] 0 0 (by decide)),bk45.1.1.1.2.2.2⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp true [13,21,37] [] 0 0 (by decide)) u78 78),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨(R u62 bk45.2.1.2.1.2.1 62),(zp true [22,28,35] [] 0 0 (by decide)),(R u62 bk45.2.1.2.1.2.1 62),(R u62 bk45.2.1.2.1.2.1 62)⟩,⟨Z3327,(R (zp false [3,18,29] [] 0 0 (by decide)) u94 94),Z3327,Z3327⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 35 2 (by decide)),(R (zp false [6,24,29] [] 0 0 (by decide)) u94 94),bk1.2.1.1.2.1.2⟩,⟨Z1044,(R (zp true [7,21,59] [] 0 0 (by decide)) u124 124),Z1044,Z1044⟩,⟨Z1972,(zp true [14,19,47] [] 0 0 (by decide)),Z1972,Z1972⟩,⟨Z2648,(R (zp true [26,55,59] [] 0 0 (by decide)) u124 124),Z2648,Z2648⟩⟩,⟨⟨(R Z294 u78 78),(zb 62 0 (by decide)),(R (R (R (zp false [15,24,29] [] 0 0 (by decide)) u16 16) u80 80) u94 94),(R Z294 u78 78)⟩,⟨Z1193,(R (zp true [11,13,55] [] 0 0 (by decide)) u78 78),Z1193,Z1193⟩,⟨Z2082,(R (zp true [19,21,59] [] 0 0 (by decide)) u124 124),Z2082,Z2082⟩,⟨Z2827,(R (zp true [55,59,62] [] 0 0 (by decide)) u124 124),Z2827,Z2827⟩⟩,⟨⟨Z460,(zp true [21,37] [32] 0 1 (by decide)),(R (zp false [20,23,53] [] 0 0 (by decide)) u88 88),Z460⟩,⟨(R u96 (R u92 Z1450 92) 96),(zp true [11,35,55] [] 0 0 (by decide)),(R u96 (R u92 Z1450 92) 96),(R u96 (R u92 Z1450 92) 96)⟩,⟨(R u107 Z2241 107),(zp true [21,22,55] [] 0 0 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨bk107.2.2.2.1.1,(R (R (zp false [23,29] [46] 0 1 (by decide)) u88 88) u94 94),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨(R (R Z747 u16 16) u31 31),(zp true [41,62] [32] 0 1 (by decide)),(R (R Z747 u16 16) u31 31),(R (R Z747 u16 16) u31 31)⟩,⟨Z1778,(R (zp true [13,22,62] [] 0 0 (by decide)) u78 78),Z1778,Z1778⟩,⟨(R Z2457 u16 16),(zp true [22,41,47] [] 0 0 (by decide)),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3417,(R (R (zp false [5,6,15] [] 0 0 (by decide)) u16 16) u80 80),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z159,(zb 41 5 (by decide)),(R (R (zp false [9,15,51] [] 0 0 (by decide)) u16 16) u80 80),Z159⟩,⟨Z1097,(zp true [7,25,37] [] 0 0 (by decide)),Z1097,Z1097⟩,⟨Z1994,(zp true [14,25,28] [] 0 0 (by decide)),Z1994,Z1994⟩,⟨bk49.2.2.1.2.1,(zp true [28,47,55] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨Z331,(zp true [7,47] [32] 0 1 (by decide)),(R (R (zp false [15,51,57] [] 0 0 (by decide)) u16 16) u80 80),Z331⟩,⟨Z1254,(zp true [11,19,28] [] 0 0 (by decide)),Z1254,Z1254⟩,⟨Z2098,(zp true [19,25,38] [] 0 0 (by decide)),Z2098,Z2098⟩,⟨(R u64 Z2845 64),(R (R (zp false [5,15] [40] 0 0 (by decide)) u16 16) u80 80),(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R Z508 u78 78),(zp true [25,47] [32] 0 1 (by decide)),(R (R (zp false [23,29,57] [] 0 0 (by decide)) u88 88) u94 94),(R Z508 u78 78)⟩,⟨Z1510,(R (zp true [11,55,59] [] 0 0 (by decide)) u124 124),Z1510,Z1510⟩,⟨bk107.2.1.2.2.1.2,(R (zp true [21,35,59] [] 0 0 (by decide)) u124 124),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,⟨bk109.2.2.1.2.2.1,(R (zp false [29,57] [46] 0 1 (by decide)) u94 94),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩,⟨⟨Z905,(zp true [7,11,38] [] 0 0 (by decide)),Z905,Z905⟩,⟨Z1841,(R (zp true [13,26,47] [] 0 0 (by decide)) u78 78),Z1841,Z1841⟩,⟨bk113.1.1.2.1.2.2,(zp true [25,28,41] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,⟨Z3464,(R (R (zp false [5,15,53] [] 0 0 (by decide)) u16 16) u80 80),Z3464,Z3464⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 17 2 (by decide)),(zp false [5,17,51] [] 0 0 (by decide)),bk1.1.1.1.2.1⟩,⟨Z926,(zp true [7,11,62] [] 0 0 (by decide)),Z926,Z926⟩,⟨Z1853,(R (zp true [13,28,37] [] 0 0 (by decide)) u78 78),Z1853,Z1853⟩,⟨bk113.1.1.2.2.2.2,(zp true [25,35,41] [] 0 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩⟩,⟨⟨Z172,(zb 42 4 (by decide)),(zp false [9,17,57] [] 0 0 (by decide)),Z172⟩,⟨Z1102,(R (zp true [7,25,59] [] 0 0 (by decide)) u124 124),Z1102,Z1102⟩,⟨Z2017,(zp true [14,25,55] [] 0 0 (by decide)),Z2017,Z2017⟩,⟨bk113.2.2.2.1.1,(R (zp true [28,59,62] [] 0 0 (by decide)) u124 124),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨Z336,(zp true [11,14] [32] 0 1 (by decide)),(zp false [17,18,39] [] 0 0 (by decide)),Z336⟩,⟨Z1302,(zp true [11,19,47] [] 0 0 (by decide)),Z1302,Z1302⟩,⟨(R u45 bk43.1.2.1.2.1.1 45),(zp true [19,25,62] [] 0 0 (by decide)),(R u45 bk43.1.2.1.2.1.1 45),(R u45 bk43.1.2.1.2.1.1 45)⟩,⟨Z2852,(R (zp false [5,29] [40] 1 0 (by decide)) u94 94),Z2852,Z2852⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(zp true [26,37] [32] 0 1 (by decide)),(R (zp false [23,51,57] [] 0 0 (by decide)) u88 88),bk43.1.1.1.1.2.2⟩,⟨Z1527,(R (zp true [13,14,25] [] 0 0 (by decide)) u78 78),Z1527,Z1527⟩,⟨bk45.1.2.2.1.2.2,(zp true [21,38,55] [] 0 0 (by decide)),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨(R u62 Z3167 62),(zp false [53,57] [46] 0 1 (by decide)),(R u62 Z3167 62),(R u62 Z3167 62)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zb 23 1 (by decide)),(R (zp false [5,29,51] [] 0 0 (by decide)) u94 94),bk65.1.1.2.2.2.2⟩,⟨Z985,(zp true [7,14,22] [] 0 0 (by decide)),Z985,Z985⟩,⟨Z1884,(R (zp true [13,37,47] [] 0 0 (by decide)) u78 78),Z1884,Z1884⟩,⟨bk113.1.2.1.2.2.2,(R (zp true [25,41,59] [] 0 0 (by decide)) u124 124),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 51 1 (by decide)),(zp false [9,51,57] [] 0 0 (by decide)),bk1.2.2.1.2.1.2⟩,⟨Z1128,(zp true [7,35,62] [] 0 0 (by decide)),Z1128,Z1128⟩,⟨Z2049,(zp true [14,35,41] [] 0 0 (by decide)),Z2049,Z2049⟩,⟨Z2772,(zp true [37,38,55] [] 0 0 (by decide)),Z2772,Z2772⟩⟩,⟨⟨Z363,(R (zp true [13,38] [32] 0 1 (by decide)) u78 78),(zp false [17,24,57] [] 0 0 (by decide)),Z363⟩,⟨(R Z1333 u28 28),(zp true [11,22,62] [] 0 0 (by decide)),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2205,(zp true [19,28,62] [] 0 0 (by decide)),Z2205,Z2205⟩,⟨(R (R Z2891 u88 88) u128 128),(R (R (R (zp false [15,29] [46] 0 1 (by decide)) u16 16) u80 80) u94 94),(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),(zp true [28,62] [32] 0 1 (by decide)),(R (zp false [29,39,57] [] 0 0 (by decide)) u94 94),(R (R Z591 u16 16) u28 28)⟩,⟨(R u96 (R u95 Z1607 95) 96),(R (zp true [13,19,35] [] 0 0 (by decide)) u78 78),(R u96 (R u95 Z1607 95) 96),(R u96 (R u95 Z1607 95) 96)⟩,⟨bk109.1.2.1.2.1,(zp true [22,25,41] [] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨(R u64 Z3269 64),(R (R (zp false [3,15,33] [] 0 0 (by decide)) u16 16) u80 80),(R u64 Z3269 64),(R u64 Z3269 64)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 29 0 (by decide)),(R (R (zp false [6,15,53] [] 0 0 (by decide)) u16 16) u80 80),bk65.1.2.1.2.1.1⟩,⟨Z1018,(zp true [7,19,41] [] 0 0 (by decide)),Z1018,Z1018⟩,⟨Z1947,(R (R (zp true [13,55,59] [] 0 0 (by decide)) u78 78) u124 124),Z1947,Z1947⟩,⟨bk113.2.1.2.1.1,(zp true [26,37,62] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨Z262,(zb 59 2 (by decide)),(R (R (R (zp false [15,20,29] [] 0 0 (by decide)) u16 16) u80 80) u94 94),Z262⟩,⟨Z1161,(R (zp true [7,59,62] [] 0 0 (by decide)) u124 124),Z1161,Z1161⟩,⟨Z2065,(R (zp true [14,55,59] [] 0 0 (by decide)) u124 124),Z2065,Z2065⟩,⟨Z2809,(zp true [38,55,62] [] 0 0 (by decide)),Z2809,Z2809⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),(zp true [14,47] [32] 0 1 (by decide)),(R (zp false [18,29,33] [] 0 0 (by decide)) u94 94),(R (R Z404 u80 80) u88 88)⟩,⟨(R u92 Z1388 92),(R (zp true [11,26,59] [] 0 0 (by decide)) u124 124),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨bk107.2.1.1.1.1,(zp true [19,47,55] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨(R (R Z2993 u124 124) u126 126),(R (zp false [18,23] [46] 0 1 (by decide)) u88 88),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(zp true [38,55] [32] 0 1 (by decide)),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨Z1742,(R (R (zp true [13,21,59] [] 0 0 (by decide)) u78 78) u124 124),Z1742,Z1742⟩,⟨bk109.2.1.2.2.1,(zp true [22,28,62] [] 0 0 (by decide)),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,⟨Z3353,(R (R (zp false [3,23,29] [] 0 0 (by decide)) u88 88) u94 94),Z3353,Z3353⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 38 0 (by decide)),(R (zp false [6,29,54] [] 0 0 (by decide)) u94 94),bk65.2.1.1.2.1.1⟩,⟨Z1072,(zp true [7,22,35] [] 0 0 (by decide)),Z1072,Z1072⟩,⟨Z1982,(zp true [14,21,35] [] 0 0 (by decide)),Z1982,Z1982⟩,⟨Z2666,(R (zp true [28,35,59] [] 0 0 (by decide)) u124 124),Z2666,Z2666⟩⟩,⟨⟨(R Z299 u78 78),(zb 62 4 (by decide)),(R (R (R (zp false [15,29,53] [] 0 0 (by decide)) u16 16) u80 80) u94 94),(R Z299 u78 78)⟩,⟨Z1205,(zp true [11,14,35] [] 0 0 (by decide)),Z1205,Z1205⟩,⟨Z2087,(zp true [19,22,35] [] 0 0 (by decide)),Z2087,Z2087⟩,⟨Z2834,(zp false [3,17] [46] 0 1 (by decide)),Z2834,Z2834⟩⟩,⟨⟨Z475,(zp true [22,47] [16] 1 0 (by decide)),(R (zp false [20,29,51] [] 0 0 (by decide)) u94 94),Z475⟩,⟨Z1471,(zp true [11,37,62] [] 0 0 (by decide)),Z1471,Z1471⟩,⟨bk43.2.1.2.1.1,(zp true [21,25,47] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨(R u64 Z3063 64),(zp false [24,57] [46] 0 1 (by decide)),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R Z772 u80 80),(zp true [47,62] [32] 0 1 (by decide)),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1784,(R (zp true [13,25,38] [] 0 0 (by decide)) u78 78),Z1784,Z1784⟩,⟨(R (R Z2485 u80 80) u128 128),(R (zp true [22,47,59] [] 0 0 (by decide)) u124 124),(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩,⟨Z3437,(R (zp false [5,9,29] [] 0 0 (by decide)) u94 94),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 18 0 (by decide)),(R (zp false [5,20,23] [] 0 0 (by decide)) u88 88),bk65.1.1.1.1.2.1⟩,⟨Z931,(R (zp true [7,13,25] [] 0 0 (by decide)) u78 78),Z931,Z931⟩,⟨Z1862,(R (zp true [13,28,55] [] 0 0 (by decide)) u78 78),Z1862,Z1862⟩,⟨bk113.1.1.1.1.1,(zp true [25,37,41] [] 0 0 (by decide)),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩⟩,⟨⟨Z179,(zb 44 2 (by decide)),(R (R (zp false [9,23,29] [] 0 0 (by decide)) u88 88) u94 94),Z179⟩,⟨Z1106,(R (zp true [7,26,59] [] 0 0 (by decide)) u124 124),Z1106,Z1106⟩,⟨Z2022,(zp true [14,26,41] [] 0 0 (by decide)),Z2022,Z2022⟩,⟨bk113.2.1.2.2.2.1,(R (zp true [35,37,59] [] 0 0 (by decide)) u124 124),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨Z347,(zp true [11,41] [32] 0 1 (by decide)),(R (zp false [17,20,29] [] 0 0 (by decide)) u94 94),Z347⟩,⟨Z1307,(zp true [11,21,22] [] 0 0 (by decide)),Z1307,Z1307⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp true [19,26,38] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨(R u64 Z2857 64),(R (zp false [6,29] [40] 1 0 (by decide)) u94 94),(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(zp true [26,55] [32] 0 1 (by decide)),(R (zp false [24,29,54] [] 0 0 (by decide)) u94 94),bk107.1.1.1.1.2.1⟩,⟨(R u62 Z1537 62),(R (zp true [13,14,37] [] 0 0 (by decide)) u78 78),(R u62 Z1537 62),(R u62 Z1537 62)⟩,⟨bk45.1.2.1.2.1,(zp true [21,41,62] [] 0 0 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,⟨(R u62 Z3176 62),(R (R (zp false [3,6,15] [] 0 0 (by decide)) u16 16) u80 80),(R u62 Z3176 62),(R u62 Z3176 62)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 25 0 (by decide)),(zp false [5,33,53] [] 0 0 (by decide)),bk1.1.2.1.2.1.2⟩,⟨Z990,(zp true [7,14,35] [] 0 0 (by decide)),Z990,Z990⟩,⟨Z1888,(R (zp true [13,38,41] [] 0 0 (by decide)) u78 78),Z1888,Z1888⟩,⟨bk113.1.2.2.1.2.2,(zp true [25,47,62] [] 0 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(zb 53 0 (by decide)),(R (R (R (zp false [15,17,29] [] 0 0 (by decide)) u16 16) u80 80) u94 94),bk65.2.2.1.2.1.2⟩,⟨(R (R Z1143 u88 88) u94 94),(R (zp true [7,37,59] [] 0 0 (by decide)) u124 124),(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨Z2053,(zp true [14,37,41] [] 0 0 (by decide)),Z2053,Z2053⟩,⟨(R Z2782 u126 126),(zp true [37,47,55] [] 0 0 (by decide)),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z372,(R (zp true [13,47] [32] 0 1 (by decide)) u78 78),(R (zp false [17,29,53] [] 0 0 (by decide)) u94 94),Z372⟩,⟨Z1342,(zp true [11,25,37] [] 0 0 (by decide)),Z1342,Z1342⟩,⟨bk43.2.1.1.1.1,(zp true [19,35,62] [] 0 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨bk113.2.2.2.2.1.1,(R (R (zp false [15,51] [46] 0 1 (by decide)) u16 16) u80 80),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨(R u92 Z605 92),(zp true [35,47] [32] 0 1 (by decide)),(R (zp false [29,53,54] [] 0 0 (by decide)) u94 94),(R u92 Z605 92)⟩,⟨(R u95 Z1611 95),(R (zp true [13,19,55] [] 0 0 (by decide)) u78 78),(R u95 Z1611 95),(R u95 Z1611 95)⟩,⟨bk45.2.2.1.1.2.1,(zp true [22,25,62] [] 0 0 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨(R u64 (R u62 Z3276 62) 64),(R (R (zp false [3,15,57] [] 0 0 (by decide)) u16 16) u80 80),(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 33 2 (by decide)),(R (zp false [6,17,29] [] 0 0 (by decide)) u94 94),bk65.1.2.2.1.2.2⟩,⟨Z1025,(zp true [7,19,62] [] 0 0 (by decide)),Z1025,Z1025⟩,⟨Z1959,(zp true [14,19,22] [] 0 0 (by decide)),Z1959,Z1959⟩,⟨bk113.2.1.1.1.2.1,(zp true [26,41,47] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨Z270,(m.conC 0 (by decide)),(R (R (R (R (zp false [15,23,29] [] 0 0 (by decide)) u16 16) u80 80) u88 88) u94 94),Z270⟩,⟨Z1186,(R (zp true [11,13,26] [] 0 0 (by decide)) u78 78),Z1186,Z1186⟩,⟨Z2069,(zp true [19,21,26] [] 0 0 (by decide)),Z2069,Z2069⟩,⟨Z2817,(zp true [41,47,62] [] 0 0 (by decide)),Z2817,Z2817⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(zp true [14,62] [32] 0 1 (by decide)),(R (zp false [18,29,54] [] 0 0 (by decide)) u94 94),bk65.2.2.2.2.2.1⟩,⟨(R u95 Z1397 95),(zp true [11,28,38] [] 0 0 (by decide)),(R u95 Z1397 95),(R u95 Z1397 95)⟩,⟨bk107.1.2.2.1.1,(zp true [19,55,62] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨(R Z2997 u126 126),(zp false [18,51] [40] 0 0 (by decide)),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R Z693 u16 16),(zp true [41,47] [16] 1 0 (by decide)),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1756,(R (zp true [13,22,35] [] 0 0 (by decide)) u78 78),Z1756,Z1756⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp true [22,37,47] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨Z3373,(R (zp false [3,24,29] [] 0 0 (by decide)) u94 94),Z3373,Z3373⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 38 4 (by decide)),(R (R (zp false [9,15,17] [] 0 0 (by decide)) u16 16) u80 80),bk65.2.1.1.1.2.2⟩,⟨Z1089,(zp true [7,22,47] [] 0 0 (by decide)),Z1089,Z1089⟩,⟨Z1987,(R (zp true [14,21,59] [] 0 0 (by decide)) u124 124),Z1987,Z1987⟩,⟨(R Z2676 u124 124),(zp true [28,38,41] [] 0 0 (by decide)),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z310,(zp true [7,14] [32] 0 1 (by decide)),(R (R (zp false [15,33,51] [] 0 0 (by decide)) u16 16) u80 80),Z310⟩,⟨Z1214,(zp true [11,14,55] [] 0 0 (by decide)),Z1214,Z1214⟩,⟨Z2091,(zp true [19,22,55] [] 0 0 (by decide)),Z2091,Z2091⟩,⟨Z2838,(zp false [3,24] [46] 0 1 (by decide)),Z2838,Z2838⟩⟩,⟨⟨Z484,(zp true [25,35] [32] 0 1 (by decide)),(zp false [20,53,57] [] 0 0 (by decide)),Z484⟩,⟨(R Z1490 u31 31),(zp true [11,41,47] [] 0 0 (by decide)),(R Z1490 u31 31),(R Z1490 u31 31)⟩,⟨bk43.2.1.1.2.2.2,(zp true [21,26,41] [] 0 0 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨(R u62 bk45.2.2.2.2.1.1 62),(R (zp false [29,51] [40] 1 0 (by decide)) u94 94),(R u62 bk45.2.2.2.2.1.1 62),(R u62 bk45.2.2.2.2.1.1 62)⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (zp true [59,62] [32] 0 1 (by decide)) u124 124),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨bk107.1.1.2.2.1.2,(R (R (zp true [13,25,59] [] 0 0 (by decide)) u78 78) u124 124),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk49.1.1.2.1.2.1,(R (zp true [22,59,62] [] 0 0 (by decide)) u124 124),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,⟨Z3454,(R (R (zp false [5,15,20] [] 0 0 (by decide)) u16 16) u80 80),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 18 5 (by decide)),(R (R (zp false [5,23,29] [] 0 0 (by decide)) u88 88) u94 94),bk65.1.1.1.1.2.2⟩,⟨Z936,(R (zp true [7,13,37] [] 0 0 (by decide)) u78 78),Z936,Z936⟩,⟨Z1873,(R (zp true [13,35,38] [] 0 0 (by decide)) u78 78),Z1873,Z1873⟩,⟨bk49.1.2.2.1.1,(zp true [25,37,62] [] 0 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩⟩,⟨⟨Z186,(zb 47 1 (by decide)),(zp false [9,24,57] [] 0 0 (by decide)),Z186⟩,⟨Z1110,(R (zp true [7,28,59] [] 0 0 (by decide)) u124 124),Z1110,Z1110⟩,⟨Z2032,(zp true [14,26,62] [] 0 0 (by decide)),Z2032,Z2032⟩,⟨(R u62 Z2749 62),(R (zp true [35,38,59] [] 0 0 (by decide)) u124 124),(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨Z351,(zp true [11,62] [16] 0 0 (by decide)),(R (zp false [17,23,24] [] 0 0 (by decide)) u88 88),Z351⟩,⟨Z1315,(R (zp true [11,21,59] [] 0 0 (by decide)) u124 124),Z1315,Z1315⟩,⟨Z2177,(zp true [19,26,62] [] 0 0 (by decide)),Z2177,Z2177⟩,⟨Z2867,(R (zp false [9,29] [40] 1 0 (by decide)) u94 94),Z2867,Z2867⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [28,37] [32] 0 1 (by decide)),(R (zp false [29,33,39] [] 0 0 (by decide)) u94 94),bk107.1.1.1.2.2.2⟩,⟨(R u96 (R u95 Z1599 95) 96),(R (zp true [13,14,55] [] 0 0 (by decide)) u78 78),(R u96 (R u95 Z1599 95) 96),(R u96 (R u95 Z1599 95) 96)⟩,⟨bk109.1.2.2.2.2.1,(R (zp true [21,55,59] [] 0 0 (by decide)) u124 124),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨(R Z3237 u31 31),(R (R (zp false [3,9,15] [] 0 0 (by decide)) u16 16) u80 80),(R Z3237 u31 31),(R Z3237 u31 31)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 26 1 (by decide)),(R (R (zp false [6,15,17] [] 0 0 (by decide)) u16 16) u80 80),bk1.1.2.1.2.2.2⟩,⟨Z996,(zp true [7,14,55] [] 0 0 (by decide)),Z996,Z996⟩,⟨bk45.1.1.2.2.2.1,(R (zp true [13,38,62] [] 0 0 (by decide)) u78 78),bk45.1.1.2.2.2.1,bk45.1.1.2.2.2.1⟩,⟨Z2574,(zp true [26,28,47] [] 0 0 (by decide)),Z2574,Z2574⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zb 54 0 (by decide)),(R (R (zp false [15,17,57] [] 0 0 (by decide)) u16 16) u80 80),bk65.2.2.1.2.2.1⟩,⟨Z1148,(zp true [7,41,47] [] 0 0 (by decide)),Z1148,Z1148⟩,⟨Z2057,(R (zp true [14,38,59] [] 0 0 (by decide)) u124 124),Z2057,Z2057⟩,⟨(R Z2786 u126 126),(zp true [37,55,62] [] 0 0 (by decide)),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R Z379 u16 16),(R (zp true [13,62] [32] 0 1 (by decide)) u78 78),(R (zp false [18,20,23] [] 0 0 (by decide)) u88 88),(R Z379 u16 16)⟩,⟨Z1353,(R (zp true [11,25,59] [] 0 0 (by decide)) u124 124),Z1353,Z1353⟩,⟨bk43.1.2.2.1.1,(R (zp true [19,37,59] [] 0 0 (by decide)) u124 124),bk43.1.2.2.1.1,bk43.1.2.2.1.1⟩,⟨(R u62 Z2953 62),(R (zp false [17,23] [46] 0 1 (by decide)) u88 88),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨bk45.1.1.1.1.1,(zp true [37,41] [32] 0 1 (by decide)),(zp false [33,53,57] [] 0 0 (by decide)),bk45.1.1.1.1.1⟩,⟨(R u95 Z1616 95),(R (zp true [13,21,25] [] 0 0 (by decide)) u78 78),(R u95 Z1616 95),(R u95 Z1616 95)⟩,⟨bk45.2.1.2.2.1,(zp true [22,26,55] [] 0 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨Z3322,(zp false [3,17,51] [] 0 0 (by decide)),Z3322,Z3322⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 34 5 (by decide)),(R (zp false [6,20,29] [] 0 0 (by decide)) u94 94),bk1.2.1.2.1.2.2⟩,⟨(R u92 Z1035 92),(zp true [7,21,37] [] 0 0 (by decide)),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨Z1967,(zp true [14,19,35] [] 0 0 (by decide)),Z1967,Z1967⟩,⟨Z2645,(zp true [26,47,55] [] 0 0 (by decide)),Z2645,Z2645⟩⟩,⟨⟨Z286,(m.conC 7 (by decide)),(R (R (R (zp false [15,23,53] [] 0 0 (by decide)) u16 16) u80 80) u88 88),Z286⟩,⟨Z1190,(R (zp true [11,13,38] [] 0 0 (by decide)) u78 78),Z1190,Z1190⟩,⟨Z2079,(zp true [19,21,41] [] 0 0 (by decide)),Z2079,Z2079⟩,⟨Z2821,(R (zp true [47,55,59] [] 0 0 (by decide)) u124 124),Z2821,Z2821⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(zp true [19,55] [16] 1 0 (by decide)),(R (zp false [20,23,33] [] 0 0 (by decide)) u88 88),bk65.2.2.2.2.1.1⟩,⟨(R u96 (R u92 Z1440 92) 96),(R (zp true [11,28,59] [] 0 0 (by decide)) u124 124),(R u96 (R u92 Z1440 92) 96),(R u96 (R u92 Z1440 92) 96)⟩,⟨bk107.1.2.1.2.2.2,(zp true [21,22,38] [] 0 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨bk43.2.2.2.1.2.1,(R (zp false [20,23] [46] 0 1 (by decide)) u88 88),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨(R Z697 u16 16),(R (zp true [41,59] [16] 1 0 (by decide)) u124 124),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1772,(R (zp true [13,22,47] [] 0 0 (by decide)) u78 78),Z1772,Z1772⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp true [22,38,41] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,⟨Z3395,(R (zp false [3,29,53] [] 0 0 (by decide)) u94 94),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z149,(zb 41 2 (by decide)),(R (R (R (zp false [9,15,29] [] 0 0 (by decide)) u16 16) u80 80) u94 94),Z149⟩,⟨Z1094,(zp true [7,25,26] [] 0 0 (by decide)),Z1094,Z1094⟩,⟨Z1991,(zp true [14,22,41] [] 0 0 (by decide)),Z1991,Z1991⟩,⟨Z2681,(zp true [28,41,55] [] 0 0 (by decide)),Z2681,Z2681⟩⟩,⟨⟨Z328,(zp true [7,35] [32] 0 1 (by decide)),(R (R (zp false [15,39,57] [] 0 0 (by decide)) u16 16) u80 80),Z328⟩,⟨Z1224,(zp true [11,19,22] [] 0 0 (by decide)),Z1224,Z1224⟩,⟨Z2095,(zp true [19,25,28] [] 0 0 (by decide)),Z2095,Z2095⟩,⟨(R u64 Z2842 64),(zp false [3,53] [46] 0 1 (by decide)),(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨Z505,(zp true [25,47] [16] 0 0 (by decide)),(R (R (zp false [23,29,51] [] 0 0 (by decide)) u88 88) u94 94),Z505⟩,⟨(R u95 Z1506 95),(zp true [11,47,55] [] 0 0 (by decide)),(R u95 Z1506 95),(R u95 Z1506 95)⟩,⟨bk107.2.1.2.1.2.1,(R (zp true [21,28,59] [] 0 0 (by decide)) u124 124),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨bk109.2.2.2.2.2.2,(R (zp false [29,54] [40] 1 0 (by decide)) u94 94),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(zp true [7,11,25] [] 0 0 (by decide)),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1833,(R (zp true [13,26,37] [] 0 0 (by decide)) u78 78),Z1833,Z1833⟩,⟨bk113.1.1.1.2.2.2,(zp true [25,26,55] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,⟨Z3460,(R (R (zp false [5,15,33] [] 0 0 (by decide)) u16 16) u80 80),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 20 2 (by decide)),(R (zp false [5,23,57] [] 0 0 (by decide)) u88 88),bk65.1.1.2.1.1⟩,⟨Z959,(R (zp true [7,13,55] [] 0 0 (by decide)) u78 78),Z959,Z959⟩,⟨Z1880,(R (R (zp true [13,35,59] [] 0 0 (by decide)) u78 78) u124 124),Z1880,Z1880⟩,⟨bk49.1.2.2.1.2.1,(R (zp true [25,38,59] [] 0 0 (by decide)) u124 124),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩⟩,⟨⟨Z191,(zb 48 0 (by decide)),(R (zp false [9,29,57] [] 0 0 (by decide)) u94 94),Z191⟩,⟨Z1114,(zp true [7,35,41] [] 0 0 (by decide)),Z1114,Z1114⟩,⟨Z2044,(zp true [14,28,47] [] 0 0 (by decide)),Z2044,Z2044⟩,⟨Z2757,(zp true [35,41,62] [] 0 0 (by decide)),Z2757,Z2757⟩⟩,⟨⟨Z356,(R (zp true [13,25] [16] 1 0 (by decide)) u78 78),(R (zp false [17,23,51] [] 0 0 (by decide)) u88 88),Z356⟩,⟨Z1325,(zp true [11,22,35] [] 0 0 (by decide)),Z1325,Z1325⟩,⟨Z2201,(zp true [19,28,41] [] 0 0 (by decide)),Z2201,Z2201⟩,⟨(R Z2887 u128 128),(R (R (R (zp false [15,23] [46] 0 0 (by decide)) u16 16) u80 80) u88 88),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R Z587 u16 16),(zp true [28,47] [32] 0 1 (by decide)),(R (zp false [29,33,57] [] 0 0 (by decide)) u94 94),(R Z587 u16 16)⟩,⟨(R u96 (R u95 Z1603 95) 96),(R (zp true [13,19,22] [] 0 0 (by decide)) u78 78),(R u96 (R u95 Z1603 95) 96),(R u96 (R u95 Z1603 95) 96)⟩,⟨bk109.2.1.1.2.1,(zp true [22,25,28] [] 0 0 (by decide)),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,⟨(R Z3258 u128 128),(R (R (zp false [3,15,20] [] 0 0 (by decide)) u16 16) u80 80),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 28 0 (by decide)),(R (R (R (zp false [6,15,29] [] 0 0 (by decide)) u16 16) u80 80) u94 94),bk1.1.2.1.1.2.1⟩,⟨Z1005,(zp true [7,19,22] [] 0 0 (by decide)),Z1005,Z1005⟩,⟨bk109.1.1.2.2.2.2,(R (zp true [13,41,62] [] 0 0 (by decide)) u78 78),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨bk49.2.1.1.1.2.1,(R (zp true [26,35,59] [] 0 0 (by decide)) u124 124),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨bk65.2.2.1.1.1,(m.conC 9 (by decide)),(R (R (zp false [15,18,53] [] 0 0 (by decide)) u16 16) u80 80),bk65.2.2.1.1.1⟩,⟨Z1154,(R (zp true [7,47,59] [] 0 0 (by decide)) u124 124),Z1154,Z1154⟩,⟨Z2061,(zp true [14,41,62] [] 0 0 (by decide)),Z2061,Z2061⟩,⟨Z2801,(R (zp true [38,41,59] [] 0 0 (by decide)) u124 124),Z2801,Z2801⟩⟩,⟨⟨Z392,(zp true [14,37] [32] 0 1 (by decide)),(R (zp false [18,23,51] [] 0 0 (by decide)) u88 88),Z392⟩,⟨(R (R Z1382 u28 28) u31 31),(zp true [11,26,37] [] 0 0 (by decide)),(R (R Z1382 u28 28) u31 31),(R (R Z1382 u28 28) u31 31)⟩,⟨(R u43 Z2225 43),(zp true [19,41,47] [] 0 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2962,(zp false [17,51] [46] 0 1 (by decide)),Z2962,Z2962⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(R (zp true [37,59] [32] 0 1 (by decide)) u124 124),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (zp true [13,21,38] [] 0 0 (by decide)) u78 78),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk45.2.1.2.1.1,(zp true [22,28,37] [] 0 0 (by decide)),bk45.2.1.2.1.1,bk45.2.1.2.1.1⟩,⟨Z3328,(zp false [3,18,39] [] 0 0 (by decide)),Z3328,Z3328⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 35 3 (by decide)),(R (zp false [6,29,33] [] 0 0 (by decide)) u94 94),bk65.2.1.2.1.2.2⟩,⟨Z1063,(zp true [7,21,62] [] 0 0 (by decide)),Z1063,Z1063⟩,⟨Z1973,(zp true [14,19,55] [] 0 0 (by decide)),Z1973,Z1973⟩,⟨Z2650,(zp true [26,55,62] [] 0 0 (by decide)),Z2650,Z2650⟩⟩,⟨⟨(R Z295 u78 78),(m.conC 6 (by decide)),(R (R (zp false [15,24,57] [] 0 0 (by decide)) u16 16) u80 80),(R Z295 u78 78)⟩,⟨(R u95 Z1194 95),(R (R (zp true [11,13,59] [] 0 0 (by decide)) u78 78) u124 124),(R u95 Z1194 95),(R u95 Z1194 95)⟩,⟨Z2083,(zp true [19,21,62] [] 0 0 (by decide)),Z2083,Z2083⟩,⟨Z2828,(zp false [3,5] [46] 0 1 (by decide)),Z2828,Z2828⟩⟩,⟨⟨Z466,(zp true [21,47] [32] 0 1 (by decide)),(R (zp false [20,23,57] [] 0 0 (by decide)) u88 88),Z466⟩,⟨(R u96 (R u92 Z1451 92) 96),(R (zp true [11,35,59] [] 0 0 (by decide)) u124 124),(R u96 (R u92 Z1451 92) 96),(R u96 (R u92 Z1451 92) 96)⟩,⟨Z2242,(R (zp true [21,22,59] [] 0 0 (by decide)) u124 124),Z2242,Z2242⟩,⟨bk107.2.2.1.2.2.2,(R (zp false [23,51] [46] 0 1 (by decide)) u88 88),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨(R (R Z748 u16 16) u31 31),(zp true [47,55] [32] 0 1 (by decide)),(R (R Z748 u16 16) u31 31),(R (R Z748 u16 16) u31 31)⟩,⟨Z1779,(R (zp true [13,25,26] [] 0 0 (by decide)) u78 78),Z1779,Z1779⟩,⟨Z2472,(zp true [22,41,55] [] 0 0 (by decide)),Z2472,Z2472⟩,⟨Z3432,(R (zp false [5,6,29] [] 0 0 (by decide)) u94 94),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z160,(zb 42 0 (by decide)),(R (R (zp false [9,15,57] [] 0 0 (by decide)) u16 16) u80 80),Z160⟩,⟨Z1098,(zp true [7,25,38] [] 0 0 (by decide)),Z1098,Z1098⟩,⟨Z1995,(zp true [14,25,35] [] 0 0 (by decide)),Z1995,Z1995⟩,⟨bk113.2.2.1.2.1,(R (zp true [28,47,59] [] 0 0 (by decide)) u124 124),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨Z332,(zp true [7,55] [32] 0 1 (by decide)),(R (R (zp false [15,53,54] [] 0 0 (by decide)) u16 16) u80 80),Z332⟩,⟨Z1255,(zp true [11,19,35] [] 0 0 (by decide)),Z1255,Z1255⟩,⟨Z2099,(zp true [19,25,41] [] 0 0 (by decide)),Z2099,Z2099⟩,⟨Z2846,(R (R (zp false [5,15] [46] 0 1 (by decide)) u16 16) u80 80),Z2846,Z2846⟩⟩,⟨⟨(R Z510 u78 78),(R (zp true [25,59] [16] 0 0 (by decide)) u124 124),(R (zp false [23,33,51] [] 0 0 (by decide)) u88 88),(R Z510 u78 78)⟩,⟨(R Z1517 u94 94),(zp true [11,55,62] [] 0 0 (by decide)),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨bk107.2.1.1.2.2.1,(zp true [21,35,62] [] 0 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨bk109.2.2.1.2.1,(zp false [33,57] [46] 0 0 (by decide)),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩,⟨⟨Z906,(zp true [7,11,41] [] 0 0 (by decide)),Z906,Z906⟩,⟨Z1843,(R (zp true [13,26,55] [] 0 0 (by decide)) u78 78),Z1843,Z1843⟩,⟨bk113.1.1.2.2.1,(zp true [25,28,47] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,⟨Z3465,(R (R (zp false [5,15,57] [] 0 0 (by decide)) u16 16) u80 80),Z3465,Z3465⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.1.2.2,(zb 17 3 (by decide)),(zp false [5,17,53] [] 0 0 (by decide)),bk1.1.1.1.1.2.2⟩,⟨Z927,(R (zp true [7,13,14] [] 0 0 (by decide)) u78 78),Z927,Z927⟩,⟨Z1856,(R (zp true [13,28,38] [] 0 0 (by decide)) u78 78),Z1856,Z1856⟩,⟨bk113.1.1.2.2.2.1,(zp true [25,35,47] [] 0 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩⟩,⟨⟨Z176,(zb 42 5 (by decide)),(R (zp false [9,18,29] [] 0 0 (by decide)) u94 94),Z176⟩,⟨Z1103,(zp true [7,25,62] [] 0 0 (by decide)),Z1103,Z1103⟩,⟨Z2018,(R (zp true [14,25,59] [] 0 0 (by decide)) u124 124),Z2018,Z2018⟩,⟨bk113.2.2.1.2.2.2,(zp true [35,37,38] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨Z341,(zp true [11,35] [32] 0 1 (by decide)),(zp false [17,18,51] [] 0 0 (by decide)),Z341⟩,⟨Z1304,(zp true [11,19,55] [] 0 0 (by decide)),Z1304,Z1304⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp true [19,26,28] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨Z2853,(zp false [6,20] [40] 0 0 (by decide)),Z2853,Z2853⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zp true [26,38] [32] 0 1 (by decide)),(R (zp false [23,53,54] [] 0 0 (by decide)) u88 88),bk43.1.1.1.2.2.1⟩,⟨(R u62 Z1528 62),(R (zp true [13,14,26] [] 0 0 (by decide)) u78 78),(R u62 Z1528 62),(R u62 Z1528 62)⟩,⟨bk45.1.2.2.1.1,(R (zp true [21,38,59] [] 0 0 (by decide)) u124 124),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,⟨(R u64 (R u62 Z3169 62) 64),(R (R (zp false [3,5,15] [] 0 0 (by decide)) u16 16) u80 80),(R u64 (R u62 Z3169 62) 64),(R u64 (R u62 Z3169 62) 64)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 23 2 (by decide)),(R (zp false [5,29,53] [] 0 0 (by decide)) u94 94),bk65.1.2.1.1.1⟩,⟨Z986,(zp true [7,14,25] [] 0 0 (by decide)),Z986,Z986⟩,⟨Z1885,(R (zp true [13,37,55] [] 0 0 (by decide)) u78 78),Z1885,Z1885⟩,⟨bk113.1.2.1.2.2.1,(zp true [25,41,62] [] 0 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zb 51 2 (by decide)),(R (R (zp false [15,17,20] [] 0 0 (by decide)) u16 16) u80 80),bk1.2.2.1.1.2.2⟩,⟨Z1131,(zp true [7,37,38] [] 0 0 (by decide)),Z1131,Z1131⟩,⟨Z2050,(zp true [14,35,55] [] 0 0 (by decide)),Z2050,Z2050⟩,⟨Z2773,(zp true [37,41,47] [] 0 0 (by decide)),Z2773,Z2773⟩⟩,⟨⟨Z365,(R (zp true [13,41] [16] 1 0 (by decide)) u78 78),(R (zp false [17,29,33] [] 0 0 (by decide)) u94 94),Z365⟩,⟨(R u92 Z1335 92),(zp true [11,25,26] [] 0 0 (by decide)),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨Z2206,(zp true [19,35,37] [] 0 0 (by decide)),Z2206,Z2206⟩,⟨(R (R Z2892 u88 88) u128 128),(R (R (zp false [15,33] [40] 0 0 (by decide)) u16 16) u80 80),(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩⟩,⟨⟨Z593,(zp true [35,37] [32] 0 1 (by decide)),(R (zp false [29,51,53] [] 0 0 (by decide)) u94 94),Z593⟩,⟨(R u96 (R u95 Z1608 95) 96),(R (zp true [13,19,37] [] 0 0 (by decide)) u78 78),(R u96 (R u95 Z1608 95) 96),(R u96 (R u95 Z1608 95) 96)⟩,⟨bk109.1.2.1.1.2,(zp true [22,25,47] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨(R u64 Z3270 64),(R (R (zp false [3,15,39] [] 0 0 (by decide)) u16 16) u80 80),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(m.conC 5 (by decide)),(R (R (zp false [6,15,54] [] 0 0 (by decide)) u16 16) u80 80),bk65.1.2.2.1.2.1⟩,⟨Z1019,(zp true [7,19,47] [] 0 0 (by decide)),Z1019,Z1019⟩,⟨Z1950,(R (zp true [13,55,62] [] 0 0 (by decide)) u78 78),Z1950,Z1950⟩,⟨bk113.2.1.1.2.2.1,(zp true [26,38,41] [] 0 0 (by decide)),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩⟩,⟨⟨Z263,(m.conC 8 (by decide)),(R (R (zp false [15,20,39] [] 0 0 (by decide)) u16 16) u80 80),Z263⟩,⟨Z1164,(R (zp true [11,13,14] [] 0 0 (by decide)) u78 78),Z1164,Z1164⟩,⟨Z2066,(zp true [14,55,62] [] 0 0 (by decide)),Z2066,Z2066⟩,⟨Z2810,(R (zp true [38,59,62] [] 0 0 (by decide)) u124 124),Z2810,Z2810⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),(zp true [14,55] [32] 0 1 (by decide)),(R (zp false [18,29,39] [] 0 0 (by decide)) u94 94),(R (R Z405 u80 80) u88 88)⟩,⟨(R u92 Z1389 92),(zp true [11,26,62] [] 0 0 (by decide)),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨bk107.1.2.2.2.1.1,(R (zp true [19,47,59] [] 0 0 (by decide)) u124 124),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨(R (R Z2994 u124 124) u126 126),(zp false [18,24] [46] 0 1 (by decide)),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨(R Z665 u78 78),(R (zp true [38,59] [16] 1 0 (by decide)) u124 124),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1753,(R (zp true [13,22,25] [] 0 0 (by decide)) u78 78),Z1753,Z1753⟩,⟨(R (R Z2381 u78 78) u126 126),(R (zp true [22,35,59] [] 0 0 (by decide)) u124 124),(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩,⟨Z3357,(R (zp false [3,23,33] [] 0 0 (by decide)) u88 88),Z3357,Z3357⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 38 1 (by decide)),(R (zp false [6,29,57] [] 0 0 (by decide)) u94 94),bk65.2.1.1.2.1.2⟩,⟨Z1077,(zp true [7,22,37] [] 0 0 (by decide)),Z1077,Z1077⟩,⟨Z1983,(zp true [14,21,41] [] 0 0 (by decide)),Z1983,Z1983⟩,⟨Z2667,(zp true [28,35,62] [] 0 0 (by decide)),Z2667,Z2667⟩⟩,⟨⟨Z300,(zb 62 5 (by decide)),(R (R (R (zp false [15,29,54] [] 0 0 (by decide)) u16 16) u80 80) u94 94),Z300⟩,⟨Z1207,(zp true [11,14,37] [] 0 0 (by decide)),Z1207,Z1207⟩,⟨Z2088,(zp true [19,22,37] [] 0 0 (by decide)),Z2088,Z2088⟩,⟨Z2835,(zp false [3,18] [46] 0 1 (by decide)),Z2835,Z2835⟩⟩,⟨⟨Z477,(zp true [22,47] [32] 0 1 (by decide)),(R (zp false [20,29,53] [] 0 0 (by decide)) u94 94),Z477⟩,⟨Z1472,(zp true [11,38,41] [] 0 0 (by decide)),Z1472,Z1472⟩,⟨bk43.2.1.2.2.2.1,(zp true [21,25,55] [] 0 0 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨(R u64 Z3069 64),(R (zp false [29,33] [40] 1 0 (by decide)) u94 94),(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (zp true [55,59] [32] 0 1 (by decide)) u124 124),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨bk43.1.1.2.1.2.2,(R (zp true [13,25,41] [] 0 0 (by decide)) u78 78),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨(R (R Z2486 u80 80) u128 128),(zp true [22,47,62] [] 0 0 (by decide)),(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩,⟨Z3439,(zp false [5,9,53] [] 0 0 (by decide)),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 18 1 (by decide)),(R (zp false [5,20,29] [] 0 0 (by decide)) u94 94),bk65.1.1.1.2.1⟩,⟨Z932,(R (zp true [7,13,26] [] 0 0 (by decide)) u78 78),Z932,Z932⟩,⟨Z1863,(R (R (zp true [13,28,59] [] 0 0 (by decide)) u78 78) u124 124),Z1863,Z1863⟩,⟨(R u113 Z2521 113),(zp true [25,37,47] [] 0 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z182,(zb 44 4 (by decide)),(R (zp false [9,23,51] [] 0 0 (by decide)) u88 88),Z182⟩,⟨Z1107,(zp true [7,26,62] [] 0 0 (by decide)),Z1107,Z1107⟩,⟨Z2026,(zp true [14,26,47] [] 0 0 (by decide)),Z2026,Z2026⟩,⟨Z2731,(zp true [35,37,62] [] 0 0 (by decide)),Z2731,Z2731⟩⟩,⟨⟨Z348,(zp true [11,47] [32] 0 1 (by decide)),(zp false [17,20,39] [] 0 0 (by decide)),Z348⟩,⟨Z1312,(zp true [11,21,35] [] 0 0 (by decide)),Z1312,Z1312⟩,⟨Z2155,(zp true [19,26,41] [] 0 0 (by decide)),Z2155,Z2155⟩,⟨(R u64 Z2858 64),(R (zp false [6,29] [46] 0 1 (by decide)) u94 94),(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(R (zp true [26,59] [16] 1 0 (by decide)) u124 124),(R (zp false [24,29,57] [] 0 0 (by decide)) u94 94),bk107.1.1.1.1.2.2⟩,⟨(R u62 Z1538 62),(R (zp true [13,14,38] [] 0 0 (by decide)) u78 78),(R u62 Z1538 62),(R u62 Z1538 62)⟩,⟨bk45.2.1.1.2.2.2,(zp true [21,47,55] [] 0 0 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨(R u62 Z3183 62),(zp false [3,6,18] [] 0 0 (by decide)),(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 25 4 (by decide)),(zp false [5,51,53] [] 0 0 (by decide)),bk1.1.2.1.2.2.1⟩,⟨Z992,(zp true [7,14,37] [] 0 0 (by decide)),Z992,Z992⟩,⟨Z1889,(R (zp true [13,38,47] [] 0 0 (by decide)) u78 78),Z1889,Z1889⟩,⟨bk113.2.1.1.1.1,(R (zp true [25,55,59] [] 0 0 (by decide)) u124 124),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(zb 53 1 (by decide)),(R (R (zp false [15,17,39] [] 0 0 (by decide)) u16 16) u80 80),bk65.2.2.1.1.2.1⟩,⟨(R Z1144 u88 88),(zp true [7,37,62] [] 0 0 (by decide)),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2054,(zp true [14,37,47] [] 0 0 (by decide)),Z2054,Z2054⟩,⟨Z2783,(R (zp true [37,47,59] [] 0 0 (by decide)) u124 124),Z2783,Z2783⟩⟩,⟨⟨(R Z375 u16 16),(R (zp true [13,55] [32] 0 1 (by decide)) u78 78),(R (zp false [17,29,54] [] 0 0 (by decide)) u94 94),(R Z375 u16 16)⟩,⟨(R u92 Z1347 92),(zp true [11,25,41] [] 0 0 (by decide)),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨bk43.1.2.2.2.1.1,(zp true [19,37,41] [] 0 0 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨bk113.2.2.2.1.2.1,(zp false [17,18] [46] 0 1 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨(R u92 Z611 92),(zp true [35,55] [32] 0 1 (by decide)),(R (zp false [29,53,57] [] 0 0 (by decide)) u94 94),(R u92 Z611 92)⟩,⟨(R u95 Z1612 95),(R (R (zp true [13,19,59] [] 0 0 (by decide)) u78 78) u124 124),(R u95 Z1612 95),(R u95 Z1612 95)⟩,⟨bk45.2.2.1.1.1,(zp true [22,26,28] [] 0 0 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,⟨(R u64 (R u62 Z3278 62) 64),(zp false [3,17,18] [] 0 0 (by decide)),(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 33 4 (by decide)),(R (zp false [6,18,29] [] 0 0 (by decide)) u94 94),bk65.1.2.2.2.1.1⟩,⟨(R u92 Z1029 92),(zp true [7,21,22] [] 0 0 (by decide)),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z1962,(zp true [14,19,25] [] 0 0 (by decide)),Z1962,Z1962⟩,⟨Z2626,(zp true [26,41,55] [] 0 0 (by decide)),Z2626,Z2626⟩⟩,⟨⟨Z276,(m.conC 1 (by decide)),(R (R (R (zp false [15,23,33] [] 0 0 (by decide)) u16 16) u80 80) u88 88),Z276⟩,⟨Z1187,(R (zp true [11,13,28] [] 0 0 (by decide)) u78 78),Z1187,Z1187⟩,⟨Z2076,(zp true [19,21,28] [] 0 0 (by decide)),Z2076,Z2076⟩,⟨Z2818,(R (zp true [41,55,59] [] 0 0 (by decide)) u124 124),Z2818,Z2818⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(zp true [19,21] [32] 0 1 (by decide)),(R (zp false [18,29,57] [] 0 0 (by decide)) u94 94),bk65.2.2.2.2.2.2⟩,⟨(R u95 Z1398 95),(zp true [11,28,41] [] 0 0 (by decide)),(R u95 Z1398 95),(R u95 Z1398 95)⟩,⟨bk107.2.1.1.1.2.2,(R (zp true [19,59,62] [] 0 0 (by decide)) u124 124),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨(R (R Z2998 u124 124) u126 126),(zp false [18,51] [46] 0 1 (by decide)),(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨(R Z694 u16 16),(zp true [41,47] [32] 0 1 (by decide)),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1768,(R (zp true [13,22,37] [] 0 0 (by decide)) u78 78),Z1768,Z1768⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp true [22,37,55] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨Z3375,(R (zp false [3,29,33] [] 0 0 (by decide)) u94 94),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z139,(zb 38 5 (by decide)),(R (R (zp false [9,15,18] [] 0 0 (by decide)) u16 16) u80 80),Z139⟩,⟨Z1090,(zp true [7,22,55] [] 0 0 (by decide)),Z1090,Z1090⟩,⟨Z1988,(zp true [14,21,62] [] 0 0 (by decide)),Z1988,Z1988⟩,⟨(R Z2678 u124 124),(R (zp true [28,38,59] [] 0 0 (by decide)) u124 124),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z314,(zp true [7,22] [32] 0 1 (by decide)),(R (R (zp false [15,33,53] [] 0 0 (by decide)) u16 16) u80 80),Z314⟩,⟨Z1217,(R (zp true [11,14,59] [] 0 0 (by decide)) u124 124),Z1217,Z1217⟩,⟨Z2092,(R (zp true [19,22,59] [] 0 0 (by decide)) u124 124),Z2092,Z2092⟩,⟨Z2839,(R (zp false [3,29] [40] 1 0 (by decide)) u94 94),Z2839,Z2839⟩⟩,⟨⟨Z489,(zp true [25,37] [32] 0 1 (by decide)),(R (R (zp false [23,24,29] [] 0 0 (by decide)) u88 88) u94 94),Z489⟩,⟨(R u95 Z1503 95),(zp true [11,41,55] [] 0 0 (by decide)),(R u95 Z1503 95),(R u95 Z1503 95)⟩,⟨bk43.2.1.1.2.2.1,(zp true [21,26,47] [] 0 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨(R u62 bk45.2.2.2.1.1 62),(R (zp false [29,51] [46] 0 1 (by decide)) u94 94),(R u62 bk45.2.2.2.1.1 62),(R u62 bk45.2.2.2.1.1 62)⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(zp true [7,11,14] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨bk107.1.1.2.2.1.1,(R (zp true [13,25,62] [] 0 0 (by decide)) u78 78),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨(R u49 Z2505 49),(zp true [25,26,28] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3455,(R (R (R (zp false [5,15,23] [] 0 0 (by decide)) u16 16) u80 80) u88 88),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 19 3 (by decide)),(R (zp false [5,23,33] [] 0 0 (by decide)) u88 88),bk65.1.1.2.1.2.1⟩,⟨Z941,(R (zp true [7,13,38] [] 0 0 (by decide)) u78 78),Z941,Z941⟩,⟨Z1875,(R (zp true [13,35,41] [] 0 0 (by decide)) u78 78),Z1875,Z1875⟩,⟨bk49.1.2.1.2.2.1,(zp true [25,38,41] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩⟩,⟨⟨Z188,(zb 47 2 (by decide)),(R (zp false [9,29,33] [] 0 0 (by decide)) u94 94),Z188⟩,⟨Z1111,(zp true [7,28,62] [] 0 0 (by decide)),Z1111,Z1111⟩,⟨Z2038,(zp true [14,28,35] [] 0 0 (by decide)),Z2038,Z2038⟩,⟨Z2750,(zp true [35,41,47] [] 0 0 (by decide)),Z2750,Z2750⟩⟩,⟨⟨Z352,(zp true [11,62] [32] 0 0 (by decide)),(R (R (zp false [17,23,29] [] 0 0 (by decide)) u88 88) u94 94),Z352⟩,⟨Z1316,(zp true [11,21,62] [] 0 0 (by decide)),Z1316,Z1316⟩,⟨Z2178,(zp true [19,28,35] [] 0 0 (by decide)),Z2178,Z2178⟩,⟨Z2869,(R (R (zp false [15,17] [46] 0 1 (by decide)) u16 16) u80 80),Z2869,Z2869⟩⟩,⟨⟨Z559,(zp true [28,38] [32] 0 1 (by decide)),(R (zp false [29,33,51] [] 0 0 (by decide)) u94 94),Z559⟩,⟨(R u96 (R u95 Z1600 95) 96),(R (R (zp true [13,14,59] [] 0 0 (by decide)) u78 78) u124 124),(R u96 (R u95 Z1600 95) 96),(R u96 (R u95 Z1600 95) 96)⟩,⟨bk109.1.2.2.2.1,(zp true [21,55,62] [] 0 0 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨(R u95 Z3250 95),(R (zp false [3,9,29] [] 0 0 (by decide)) u94 94),(R u95 Z3250 95),(R u95 Z3250 95)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 26 2 (by decide)),(R (R (zp false [6,15,18] [] 0 0 (by decide)) u16 16) u80 80),bk1.1.2.2.1.1⟩,⟨Z999,(R (zp true [7,14,59] [] 0 0 (by decide)) u124 124),Z999,Z999⟩,⟨bk109.1.1.2.1.1,(R (zp true [13,41,47] [] 0 0 (by decide)) u78 78),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨Z2575,(zp true [26,28,55] [] 0 0 (by decide)),Z2575,Z2575⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 54 1 (by decide)),(R (R (R (zp false [15,18,23] [] 0 0 (by decide)) u16 16) u80 80) u88 88),bk65.2.2.1.2.2.2⟩,⟨Z1149,(R (zp true [7,41,59] [] 0 0 (by decide)) u124 124),Z1149,Z1149⟩,⟨Z2058,(zp true [14,41,47] [] 0 0 (by decide)),Z2058,Z2058⟩,⟨Z2787,(R (zp true [37,59,62] [] 0 0 (by decide)) u124 124),Z2787,Z2787⟩⟩,⟨⟨Z380,(zp true [14,25] [32] 0 1 (by decide)),(R (zp false [18,20,29] [] 0 0 (by decide)) u94 94),Z380⟩,⟨(R Z1358 u94 94),(zp true [11,25,62] [] 0 0 (by decide)),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨bk43.2.1.1.1.2.2,(zp true [19,37,62] [] 0 0 (by decide)),bk43.2.1.1.1.2.2,bk43.2.1.1.1.2.2⟩,⟨Z2956,(zp false [17,24] [46] 0 1 (by decide)),Z2956,Z2956⟩⟩,⟨⟨bk45.1.1.1.1.2.1,(zp true [37,47] [32] 0 1 (by decide)),(zp false [51,53,57] [] 0 0 (by decide)),bk45.1.1.1.1.2.1⟩,⟨(R u95 Z1617 95),(R (zp true [13,21,26] [] 0 0 (by decide)) u78 78),(R u95 Z1617 95),(R u95 Z1617 95)⟩,⟨(R u62 bk45.2.1.2.2.2.1 62),(R (zp true [22,26,59] [] 0 0 (by decide)) u124 124),(R u62 bk45.2.1.2.2.2.1 62),(R u62 bk45.2.1.2.2.2.1 62)⟩,⟨Z3323,(zp false [3,17,53] [] 0 0 (by decide)),Z3323,Z3323⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 35 0 (by decide)),(R (R (zp false [6,23,29] [] 0 0 (by decide)) u88 88) u94 94),bk1.2.1.2.1.1⟩,⟨(R Z1038 u88 88),(zp true [7,21,47] [] 0 0 (by decide)),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1968,(zp true [14,19,38] [] 0 0 (by decide)),Z1968,Z1968⟩,⟨Z2646,(R (zp true [26,47,59] [] 0 0 (by decide)) u124 124),Z2646,Z2646⟩⟩,⟨⟨Z289,(zb 61 2 (by decide)),(R (R (R (zp false [15,23,54] [] 0 0 (by decide)) u16 16) u80 80) u88 88),Z289⟩,⟨(R u95 Z1191 95),(R (zp true [11,13,41] [] 0 0 (by decide)) u78 78),(R u95 Z1191 95),(R u95 Z1191 95)⟩,⟨Z2080,(zp true [19,21,47] [] 0 0 (by decide)),Z2080,Z2080⟩,⟨Z2822,(zp true [47,55,62] [] 0 0 (by decide)),Z2822,Z2822⟩⟩,⟨⟨Z455,(R (zp true [19,59] [16] 1 0 (by decide)) u124 124),(R (zp false [20,23,39] [] 0 0 (by decide)) u88 88),Z455⟩,⟨(R u96 (R u92 Z1444 92) 96),(zp true [11,28,62] [] 0 0 (by decide)),(R u96 (R u92 Z1444 92) 96),(R u96 (R u92 Z1444 92) 96)⟩,⟨bk107.1.2.1.2.2.1,(zp true [21,22,41] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨bk43.2.2.1.2.2.2,(R (zp false [20,29] [46] 0 1 (by decide)) u94 94),bk43.2.2.1.2.2.2,bk43.2.2.1.2.2.2⟩⟩,⟨⟨Z724,(R (zp true [41,59] [32] 0 0 (by decide)) u124 124),Z724,Z724⟩,⟨Z1774,(R (zp true [13,22,55] [] 0 0 (by decide)) u78 78),Z1774,Z1774⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(R (zp true [22,38,59] [] 0 0 (by decide)) u124 124),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,⟨Z3397,(R (zp false [3,29,54] [] 0 0 (by decide)) u94 94),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z152,(zb 41 3 (by decide)),(R (R (zp false [9,15,33] [] 0 0 (by decide)) u16 16) u80 80),Z152⟩,⟨Z1095,(zp true [7,25,28] [] 0 0 (by decide)),Z1095,Z1095⟩,⟨Z1992,(zp true [14,22,47] [] 0 0 (by decide)),Z1992,Z1992⟩,⟨bk49.2.2.1.1.2.2,(R (zp true [28,41,59] [] 0 0 (by decide)) u124 124),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨Z329,(zp true [7,37] [32] 0 1 (by decide)),(R (R (zp false [15,51,53] [] 0 0 (by decide)) u16 16) u80 80),Z329⟩,⟨(R Z1226 u32 32),(zp true [11,19,25] [] 0 0 (by decide)),(R Z1226 u32 32),(R Z1226 u32 32)⟩,⟨Z2096,(zp true [19,25,35] [] 0 0 (by decide)),Z2096,Z2096⟩,⟨Z2843,(zp false [3,57] [46] 0 1 (by decide)),Z2843,Z2843⟩⟩,⟨⟨(R Z506 u78 78),(zp true [25,47] [16] 1 0 (by decide)),(R (R (zp false [23,29,53] [] 0 0 (by decide)) u88 88) u94 94),(R Z506 u78 78)⟩,⟨(R u95 Z1507 95),(R (zp true [11,47,59] [] 0 0 (by decide)) u124 124),(R u95 Z1507 95),(R u95 Z1507 95)⟩,⟨bk107.2.1.2.1.1,(zp true [21,35,41] [] 0 0 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨bk109.2.2.2.2.2.1,(R (zp false [29,54] [46] 0 1 (by decide)) u94 94),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩,⟨⟨Z883,(zp true [7,11,26] [] 0 0 (by decide)),Z883,Z883⟩,⟨Z1837,(R (zp true [13,26,38] [] 0 0 (by decide)) u78 78),Z1837,Z1837⟩,⟨bk113.1.1.1.1.2.2,(R (zp true [25,26,59] [] 0 0 (by decide)) u124 124),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,⟨Z3462,(R (R (zp false [5,15,39] [] 0 0 (by decide)) u16 16) u80 80),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 20 5 (by decide)),(zp false [5,24,57] [] 0 0 (by decide)),bk65.1.1.2.2.2.1⟩,⟨Z981,(R (R (zp true [7,13,59] [] 0 0 (by decide)) u78 78) u124 124),Z981,Z981⟩,⟨Z1881,(R (zp true [13,35,62] [] 0 0 (by decide)) u78 78),Z1881,Z1881⟩,⟨bk49.1.2.1.1.2.2,(zp true [25,38,62] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨Z192,(zb 48 1 (by decide)),(zp false [9,33,39] [] 0 0 (by decide)),Z192⟩,⟨Z1115,(zp true [7,35,47] [] 0 0 (by decide)),Z1115,Z1115⟩,⟨Z2046,(zp true [14,28,55] [] 0 0 (by decide)),Z2046,Z2046⟩,⟨Z2763,(R (zp true [35,55,59] [] 0 0 (by decide)) u124 124),Z2763,Z2763⟩⟩,⟨⟨Z357,(R (zp true [13,28] [32] 0 1 (by decide)) u78 78),(R (zp false [17,23,53] [] 0 0 (by decide)) u88 88),Z357⟩,⟨Z1326,(zp true [11,22,41] [] 0 0 (by decide)),Z1326,Z1326⟩,⟨Z2202,(zp true [19,28,47] [] 0 0 (by decide)),Z2202,Z2202⟩,⟨(R (R Z2888 u88 88) u128 128),(R (R (R (zp false [15,23] [46] 0 1 (by decide)) u16 16) u80 80) u88 88),(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),(zp true [28,55] [32] 0 1 (by decide)),(R (zp false [29,39,51] [] 0 0 (by decide)) u94 94),(R (R Z588 u16 16) u28 28)⟩,⟨(R u96 (R u95 Z1604 95) 96),(R (zp true [13,19,25] [] 0 0 (by decide)) u78 78),(R u96 (R u95 Z1604 95) 96),(R u96 (R u95 Z1604 95) 96)⟩,⟨bk109.2.1.1.2.2.2,(zp true [22,25,35] [] 0 0 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨(R u64 (R u62 Z3265 62) 64),(R (R (R (zp false [3,15,23] [] 0 0 (by decide)) u16 16) u80 80) u88 88),(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zb 28 1 (by decide)),(R (R (zp false [6,15,33] [] 0 0 (by decide)) u16 16) u80 80),bk65.1.2.1.2.1.2⟩,⟨Z1008,(zp true [7,19,25] [] 0 0 (by decide)),Z1008,Z1008⟩,⟨bk109.1.1.2.2.2.1,(R (zp true [13,47,55] [] 0 0 (by decide)) u78 78),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨bk113.2.1.2.1.2.2,(zp true [26,37,41] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨Z244,(m.conC 2 (by decide)),(R (R (zp false [15,18,54] [] 0 0 (by decide)) u16 16) u80 80),Z244⟩,⟨Z1155,(zp true [7,47,62] [] 0 0 (by decide)),Z1155,Z1155⟩,⟨Z2062,(zp true [14,47,55] [] 0 0 (by decide)),Z2062,Z2062⟩,⟨Z2804,(zp true [38,41,62] [] 0 0 (by decide)),Z2804,Z2804⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(zp true [14,38] [32] 0 1 (by decide)),(R (zp false [18,23,57] [] 0 0 (by decide)) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R (R Z1383 u28 28) u31 31),(zp true [11,26,41] [] 0 0 (by decide)),(R (R Z1383 u28 28) u31 31),(R (R Z1383 u28 28) u31 31)⟩,⟨bk107.1.2.2.2.2.1,(zp true [19,41,55] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨(R u62 Z2965 62),(zp false [17,53] [46] 0 1 (by decide)),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨bk109.1.1.1.1.2,(zp true [37,62] [32] 0 1 (by decide)),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (zp true [13,21,41] [] 0 0 (by decide)) u78 78),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨(R u62 bk45.2.2.1.2.1 62),(zp true [22,28,41] [] 0 0 (by decide)),(R u62 bk45.2.2.1.2.1 62),(R u62 bk45.2.2.1.2.1 62)⟩,⟨Z3337,(zp false [3,18,51] [] 0 0 (by decide)),Z3337,Z3337⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 37 0 (by decide)),(R (zp false [6,29,39] [] 0 0 (by decide)) u94 94),bk65.2.1.1.2.2.2⟩,⟨Z1065,(zp true [7,22,25] [] 0 0 (by decide)),Z1065,Z1065⟩,⟨Z1976,(R (zp true [14,19,59] [] 0 0 (by decide)) u124 124),Z1976,Z1976⟩,⟨Z2651,(R (zp true [26,59,62] [] 0 0 (by decide)) u124 124),Z2651,Z2651⟩⟩,⟨⟨Z296,(zb 62 1 (by decide)),(R (R (R (zp false [15,29,33] [] 0 0 (by decide)) u16 16) u80 80) u94 94),Z296⟩,⟨(R Z1197 u88 88),(R (zp true [11,13,62] [] 0 0 (by decide)) u78 78),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2084,(zp true [19,22,25] [] 0 0 (by decide)),Z2084,Z2084⟩,⟨Z2830,(zp false [3,9] [46] 0 1 (by decide)),Z2830,Z2830⟩⟩,⟨⟨Z470,(zp true [21,55] [32] 0 1 (by decide)),(R (zp false [20,24,29] [] 0 0 (by decide)) u94 94),Z470⟩,⟨(R u96 (R u92 Z1456 92) 96),(zp true [11,35,62] [] 0 0 (by decide)),(R u96 (R u92 Z1456 92) 96),(R u96 (R u92 Z1456 92) 96)⟩,⟨bk43.2.1.2.1.2.2,(zp true [21,22,62] [] 0 0 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨bk107.2.2.2.2.2.2,(R (zp false [23,53] [46] 0 1 (by decide)) u88 88),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨(R (R Z749 u16 16) u31 31),(R (zp true [47,59] [16] 1 0 (by decide)) u124 124),(R (R Z749 u16 16) u31 31),(R (R Z749 u16 16) u31 31)⟩,⟨Z1780,(R (zp true [13,25,28] [] 0 0 (by decide)) u78 78),Z1780,Z1780⟩,⟨(R Z2482 u128 128),(R (zp true [22,41,59] [] 0 0 (by decide)) u124 124),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3433,(R (R (zp false [5,9,15] [] 0 0 (by decide)) u16 16) u80 80),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z161,(zb 42 1 (by decide)),(R (zp false [9,17,23] [] 0 0 (by decide)) u88 88),Z161⟩,⟨Z1099,(zp true [7,25,41] [] 0 0 (by decide)),Z1099,Z1099⟩,⟨Z1996,(zp true [14,25,37] [] 0 0 (by decide)),Z1996,Z1996⟩,⟨bk113.2.2.1.1.2.2,(zp true [28,47,62] [] 0 0 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨Z333,(R (zp true [7,59] [32] 0 1 (by decide)) u124 124),(zp false [17,18,20] [] 0 0 (by decide)),Z333⟩,⟨Z1279,(zp true [11,19,37] [] 0 0 (by decide)),Z1279,Z1279⟩,⟨Z2100,(zp true [19,25,47] [] 0 0 (by decide)),Z2100,Z2100⟩,⟨Z2847,(zp false [5,17] [40] 1 0 (by decide)),Z2847,Z2847⟩⟩,⟨⟨(R Z511 u78 78),(R (zp true [25,59] [16] 1 0 (by decide)) u124 124),(R (zp false [23,33,53] [] 0 0 (by decide)) u88 88),(R Z511 u78 78)⟩,⟨Z1524,(R (zp true [11,59,62] [] 0 0 (by decide)) u124 124),Z1524,Z1524⟩,⟨bk45.1.2.2.2.2.2,(zp true [21,37,55] [] 0 0 (by decide)),bk45.1.2.2.2.2.2,bk45.1.2.2.2.2.2⟩,⟨(R Z3153 u126 126),(zp false [39,51] [46] 0 1 (by decide)),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨Z907,(zp true [7,11,47] [] 0 0 (by decide)),Z907,Z907⟩,⟨Z1844,(R (R (zp true [13,26,59] [] 0 0 (by decide)) u78 78) u124 124),Z1844,Z1844⟩,⟨bk113.1.1.2.1.2.1,(zp true [25,28,55] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,⟨Z3467,(zp false [5,17,20] [] 0 0 (by decide)),Z3467,Z3467⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 17 4 (by decide)),(zp false [5,17,57] [] 0 0 (by decide)),bk1.1.1.2.1.2.1⟩,⟨Z928,(R (zp true [7,13,19] [] 0 0 (by decide)) u78 78),Z928,Z928⟩,⟨Z1858,(R (zp true [13,28,41] [] 0 0 (by decide)) u78 78),Z1858,Z1858⟩,⟨bk113.1.2.1.1.2.2,(zp true [25,35,55] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩⟩,⟨⟨Z177,(zb 44 0 (by decide)),(R (zp false [9,20,23] [] 0 0 (by decide)) u88 88),Z177⟩,⟨Z1104,(zp true [7,26,28] [] 0 0 (by decide)),Z1104,Z1104⟩,⟨Z2020,(zp true [14,25,62] [] 0 0 (by decide)),Z2020,Z2020⟩,⟨bk113.2.2.1.2.2.1,(zp true [35,37,47] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨Z344,(zp true [11,37] [32] 0 1 (by decide)),(zp false [17,18,57] [] 0 0 (by decide)),Z344⟩,⟨Z1305,(R (zp true [11,19,59] [] 0 0 (by decide)) u124 124),Z1305,Z1305⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp true [19,26,35] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨(R u64 Z2854 64),(R (zp false [6,23] [40] 0 0 (by decide)) u88 88),(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(zp true [26,47] [16] 1 0 (by decide)),(R (zp false [23,53,57] [] 0 0 (by decide)) u88 88),bk107.1.1.1.2.1.1⟩,⟨(R u62 Z1529 62),(R (zp true [13,14,28] [] 0 0 (by decide)) u78 78),(R u62 Z1529 62),(R u62 Z1529 62)⟩,⟨bk45.1.2.1.2.2.2,(zp true [21,41,55] [] 0 0 (by decide)),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,⟨(R u64 (R u62 Z3171 62) 64),(R (zp false [3,5,29] [] 0 0 (by decide)) u94 94),(R u64 (R u62 Z3171 62) 64),(R u64 (R u62 Z3171 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 23 5 (by decide)),(R (zp false [5,29,54] [] 0 0 (by decide)) u94 94),(R u65 Z34 65)⟩,⟨Z988,(zp true [7,14,26] [] 0 0 (by decide)),Z988,Z988⟩,⟨Z1886,(R (R (zp true [13,37,59] [] 0 0 (by decide)) u78 78) u124 124),Z1886,Z1886⟩,⟨bk113.1.2.2.2.2.1,(zp true [25,47,55] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 51 4 (by decide)),(R (R (R (zp false [15,17,23] [] 0 0 (by decide)) u16 16) u80 80) u88 88),bk1.2.2.1.2.2.2⟩,⟨Z1140,(zp true [7,37,47] [] 0 0 (by decide)),Z1140,Z1140⟩,⟨Z2051,(R (zp true [14,35,59] [] 0 0 (by decide)) u124 124),Z2051,Z2051⟩,⟨Z2776,(R (zp true [37,41,59] [] 0 0 (by decide)) u124 124),Z2776,Z2776⟩⟩,⟨⟨Z366,(R (zp true [13,41] [32] 0 1 (by decide)) u78 78),(R (zp false [17,29,39] [] 0 0 (by decide)) u94 94),Z366⟩,⟨(R u92 Z1336 92),(zp true [11,25,28] [] 0 0 (by decide)),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨bk43.1.2.2.2.2.1,(zp true [19,35,41] [] 0 0 (by decide)),bk43.1.2.2.2.2.1,bk43.1.2.2.2.2.1⟩,⟨Z2893,(R (R (zp false [15,33] [46] 0 0 (by decide)) u16 16) u80 80),Z2893,Z2893⟩⟩,⟨⟨(R u92 Z594 92),(zp true [35,38] [32] 0 1 (by decide)),(R (zp false [29,51,54] [] 0 0 (by decide)) u94 94),(R u92 Z594 92)⟩,⟨(R u95 Z1609 95),(R (zp true [13,19,38] [] 0 0 (by decide)) u78 78),(R u95 Z1609 95),(R u95 Z1609 95)⟩,⟨(R u109 Z2328 109),(zp true [22,25,55] [] 0 0 (by decide)),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u64 Z3272 64),(R (R (zp false [3,15,51] [] 0 0 (by decide)) u16 16) u80 80),(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(m.conC 11 (by decide)),(R (R (zp false [6,15,57] [] 0 0 (by decide)) u16 16) u80 80),bk65.1.2.1.2.2.2⟩,⟨(R u92 Z1023 92),(zp true [7,19,55] [] 0 0 (by decide)),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z1955,(R (R (zp true [13,59,62] [] 0 0 (by decide)) u78 78) u124 124),Z1955,Z1955⟩,⟨bk113.2.1.1.1.2.2,(zp true [26,38,47] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨Z267,(zb 59 3 (by decide)),(R (R (zp false [15,20,53] [] 0 0 (by decide)) u16 16) u80 80),Z267⟩,⟨Z1167,(R (zp true [11,13,19] [] 0 0 (by decide)) u78 78),Z1167,Z1167⟩,⟨Z2067,(R (zp true [14,59,62] [] 0 0 (by decide)) u124 124),Z2067,Z2067⟩,⟨Z2815,(zp true [41,47,55] [] 0 0 (by decide)),Z2815,Z2815⟩⟩,⟨⟨Z406,(R (zp true [14,59] [16] 1 0 (by decide)) u124 124),(R (zp false [18,29,51] [] 0 0 (by decide)) u94 94),Z406⟩,⟨(R u95 (R u92 Z1391 92) 95),(zp true [11,28,35] [] 0 0 (by decide)),(R u95 (R u92 Z1391 92) 95),(R u95 (R u92 Z1391 92) 95)⟩,⟨bk107.1.2.2.1.2.1,(zp true [19,47,62] [] 0 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨(R (R Z2995 u124 124) u126 126),(R (zp false [18,29] [40] 1 0 (by decide)) u94 94),(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩,⟨⟨Z688,(R (zp true [38,59] [32] 0 1 (by decide)) u124 124),Z688,Z688⟩,⟨Z1754,(R (zp true [13,22,26] [] 0 0 (by decide)) u78 78),Z1754,Z1754⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp true [22,35,62] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,⟨Z3359,(R (zp false [3,23,51] [] 0 0 (by decide)) u88 88),Z3359,Z3359⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 38 2 (by decide)),(zp false [6,39,54] [] 0 0 (by decide)),bk65.2.1.1.2.2.1⟩,⟨Z1083,(zp true [7,22,38] [] 0 0 (by decide)),Z1083,Z1083⟩,⟨Z1984,(zp true [14,21,47] [] 0 0 (by decide)),Z1984,Z1984⟩,⟨Z2673,(zp true [28,37,47] [] 0 0 (by decide)),Z2673,Z2673⟩⟩,⟨⟨Z308,(zp true [7,11] [32] 0 1 (by decide)),(R (R (R (zp false [15,29,57] [] 0 0 (by decide)) u16 16) u80 80) u94 94),Z308⟩,⟨Z1208,(zp true [11,14,41] [] 0 0 (by decide)),Z1208,Z1208⟩,⟨Z2089,(zp true [19,22,38] [] 0 0 (by decide)),Z2089,Z2089⟩,⟨Z2836,(zp false [3,20] [46] 0 1 (by decide)),Z2836,Z2836⟩⟩,⟨⟨Z478,(R (zp true [22,59] [16] 1 0 (by decide)) u124 124),(R (zp false [20,29,54] [] 0 0 (by decide)) u94 94),Z478⟩,⟨Z1473,(R (zp true [11,38,59] [] 0 0 (by decide)) u124 124),Z1473,Z1473⟩,⟨bk43.2.1.2.2.2.2,(R (zp true [21,25,59] [] 0 0 (by decide)) u124 124),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨(R Z3076 u28 28),(R (zp false [29,39] [40] 0 0 (by decide)) u94 94),(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (zp true [59,62] [16] 0 0 (by decide)) u124 124),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1807,(R (zp true [13,25,47] [] 0 0 (by decide)) u78 78),Z1807,Z1807⟩,⟨bk49.1.1.1.1.2.2,(R (zp true [22,55,59] [] 0 0 (by decide)) u124 124),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨Z3451,(R (R (zp false [5,15,17] [] 0 0 (by decide)) u16 16) u80 80),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 18 2 (by decide)),(zp false [5,20,33] [] 0 0 (by decide)),bk65.1.1.1.2.2.1⟩,⟨Z933,(R (zp true [7,13,28] [] 0 0 (by decide)) u78 78),Z933,Z933⟩,⟨Z1869,(R (zp true [13,28,62] [] 0 0 (by decide)) u78 78),Z1869,Z1869⟩,⟨Z2522,(zp true [25,37,55] [] 0 0 (by decide)),Z2522,Z2522⟩⟩,⟨⟨Z184,(m.conC 4 (by decide)),(R (zp false [9,23,53] [] 0 0 (by decide)) u88 88),Z184⟩,⟨Z1108,(zp true [7,28,41] [] 0 0 (by decide)),Z1108,Z1108⟩,⟨Z2028,(zp true [14,26,55] [] 0 0 (by decide)),Z2028,Z2028⟩,⟨Z2734,(zp true [35,38,41] [] 0 0 (by decide)),Z2734,Z2734⟩⟩,⟨⟨Z349,(zp true [11,55] [32] 0 1 (by decide)),(zp false [17,20,51] [] 0 0 (by decide)),Z349⟩,⟨Z1313,(zp true [11,21,37] [] 0 0 (by decide)),Z1313,Z1313⟩,⟨Z2175,(zp true [19,26,47] [] 0 0 (by decide)),Z2175,Z2175⟩,⟨Z2859,(R (R (zp false [9,15] [40] 0 0 (by decide)) u16 16) u80 80),Z2859,Z2859⟩⟩,⟨⟨bk107.1.1.2.1.1,(R (zp true [26,59] [32] 0 1 (by decide)) u124 124),(zp false [24,33,57] [] 0 0 (by decide)),bk107.1.1.2.1.1⟩,⟨(R u62 Z1539 62),(R (zp true [13,14,41] [] 0 0 (by decide)) u78 78),(R u62 Z1539 62),(R u62 Z1539 62)⟩,⟨(R u45 Z2312 45),(R (zp true [21,47,59] [] 0 0 (by decide)) u124 124),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3211,(R (zp false [3,6,29] [] 0 0 (by decide)) u94 94),Z3211,Z3211⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 25 5 (by decide)),(zp false [5,53,57] [] 0 0 (by decide)),bk1.1.2.1.1.2.2⟩,⟨Z993,(zp true [7,14,38] [] 0 0 (by decide)),Z993,Z993⟩,⟨Z1890,(R (zp true [13,38,55] [] 0 0 (by decide)) u78 78),Z1890,Z1890⟩,⟨bk113.1.2.2.2.2.2,(zp true [25,55,62] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(zb 53 2 (by decide)),(R (R (zp false [15,17,51] [] 0 0 (by decide)) u16 16) u80 80),bk65.2.2.1.1.2.2⟩,⟨(R (R Z1145 u88 88) u94 94),(zp true [7,38,55] [] 0 0 (by decide)),(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨Z2055,(R (zp true [14,37,59] [] 0 0 (by decide)) u124 124),Z2055,Z2055⟩,⟨(R Z2784 u126 126),(zp true [37,47,62] [] 0 0 (by decide)),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R Z377 u16 16),(R (R (zp true [13,59] [16] 1 0 (by decide)) u78 78) u124 124),(R (zp false [17,29,57] [] 0 0 (by decide)) u94 94),(R Z377 u16 16)⟩,⟨(R u92 Z1348 92),(zp true [11,25,47] [] 0 0 (by decide)),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨bk43.1.2.2.1.2.1,(zp true [19,37,47] [] 0 0 (by decide)),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,⟨Z2942,(zp false [17,20] [46] 0 1 (by decide)),Z2942,Z2942⟩⟩,⟨⟨(R Z613 u80 80),(R (zp true [35,59] [32] 0 1 (by decide)) u124 124),(R (zp false [29,54,57] [] 0 0 (by decide)) u94 94),(R Z613 u80 80)⟩,⟨(R u95 Z1613 95),(R (zp true [13,19,62] [] 0 0 (by decide)) u78 78),(R u95 Z1613 95),(R u95 Z1613 95)⟩,⟨(R u62 bk45.2.2.1.1.2.2 62),(zp true [22,26,41] [] 0 0 (by decide)),(R u62 bk45.2.2.1.1.2.2 62),(R u62 bk45.2.2.1.1.2.2 62)⟩,⟨(R u64 Z3281 64),(R (zp false [3,17,23] [] 0 0 (by decide)) u88 88),(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 33 5 (by decide)),(zp false [6,18,51] [] 0 0 (by decide)),bk65.1.2.1.1.2.1⟩,⟨(R u92 Z1030 92),(zp true [7,21,26] [] 0 0 (by decide)),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z1964,(zp true [14,19,26] [] 0 0 (by decide)),Z1964,Z1964⟩,⟨Z2628,(R (zp true [26,41,59] [] 0 0 (by decide)) u124 124),Z2628,Z2628⟩⟩,⟨⟨Z277,(zb 61 0 (by decide)),(R (R (R (zp false [15,23,39] [] 0 0 (by decide)) u16 16) u80 80) u88 88),Z277⟩,⟨(R u95 Z1188 95),(R (zp true [11,13,35] [] 0 0 (by decide)) u78 78),(R u95 Z1188 95),(R u95 Z1188 95)⟩,⟨Z2077,(zp true [19,21,35] [] 0 0 (by decide)),Z2077,Z2077⟩,⟨Z2819,(zp true [41,55,62] [] 0 0 (by decide)),Z2819,Z2819⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zp true [19,47] [16] 1 0 (by decide)),(zp false [18,39,57] [] 0 0 (by decide)),bk65.2.2.2.2.1.2⟩,⟨(R u95 Z1399 95),(zp true [11,28,47] [] 0 0 (by decide)),(R u95 Z1399 95),(R u95 Z1399 95)⟩,⟨bk107.2.1.1.2.1.1,(zp true [21,22,35] [] 0 0 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨Z2999,(zp false [18,53] [46] 0 1 (by decide)),Z2999,Z2999⟩⟩,⟨⟨(R Z695 u16 16),(zp true [41,55] [32] 0 1 (by decide)),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1769,(R (zp true [13,22,38] [] 0 0 (by decide)) u78 78),Z1769,Z1769⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(R (zp true [22,37,59] [] 0 0 (by decide)) u124 124),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,⟨Z3392,(R (zp false [3,29,39] [] 0 0 (by decide)) u94 94),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z141,(zb 41 0 (by decide)),(R (R (R (zp false [9,15,23] [] 0 0 (by decide)) u16 16) u80 80) u88 88),Z141⟩,⟨Z1091,(R (zp true [7,22,59] [] 0 0 (by decide)) u124 124),Z1091,Z1091⟩,⟨Z1989,(zp true [14,22,25] [] 0 0 (by decide)),Z1989,Z1989⟩,⟨(R Z2679 u124 124),(zp true [28,38,62] [] 0 0 (by decide)),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z317,(zp true [7,26] [32] 0 1 (by decide)),(R (R (zp false [15,33,57] [] 0 0 (by decide)) u16 16) u80 80),Z317⟩,⟨Z1220,(zp true [11,14,62] [] 0 0 (by decide)),Z1220,Z1220⟩,⟨Z2093,(zp true [19,22,62] [] 0 0 (by decide)),Z2093,Z2093⟩,⟨Z2840,(R (zp false [3,29] [46] 0 1 (by decide)) u94 94),Z2840,Z2840⟩⟩,⟨⟨Z500,(zp true [25,38] [32] 0 1 (by decide)),(R (R (zp false [23,29,33] [] 0 0 (by decide)) u88 88) u94 94),Z500⟩,⟨(R u95 Z1504 95),(R (zp true [11,41,59] [] 0 0 (by decide)) u124 124),(R u95 Z1504 95),(R u95 Z1504 95)⟩,⟨bk43.2.2.1.1.1,(R (zp true [21,26,59] [] 0 0 (by decide)) u124 124),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨bk45.2.2.2.2.2.2,(R (zp false [29,53] [40] 1 0 (by decide)) u94 94),bk45.2.2.2.2.2.2,bk45.2.2.2.2.2.2⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [7,11,19] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨bk107.1.1.2.2.2.2,(R (zp true [13,26,28] [] 0 0 (by decide)) u78 78),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk113.1.1.1.2.1,(zp true [25,26,41] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,⟨Z3456,(R (R (zp false [5,15,24] [] 0 0 (by decide)) u16 16) u80 80),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 20 0 (by decide)),(R (zp false [5,23,51] [] 0 0 (by decide)) u88 88),bk65.1.1.2.1.2.2⟩,⟨Z953,(R (zp true [7,13,41] [] 0 0 (by decide)) u78 78),Z953,Z953⟩,⟨Z1876,(R (zp true [13,35,47] [] 0 0 (by decide)) u78 78),Z1876,Z1876⟩,⟨bk49.1.2.1.2.1,(zp true [25,38,47] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨Z189,(m.conC 10 (by decide)),(R (zp false [9,29,39] [] 0 0 (by decide)) u94 94),Z189⟩,⟨Z1112,(zp true [7,35,37] [] 0 0 (by decide)),Z1112,Z1112⟩,⟨Z2041,(zp true [14,28,38] [] 0 0 (by decide)),Z2041,Z2041⟩,⟨(R u62 Z2751 62),(zp true [35,41,55] [] 0 0 (by decide)),(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨Z353,(zp true [11,62] [32] 0 1 (by decide)),(R (zp false [17,23,33] [] 0 0 (by decide)) u88 88),Z353⟩,⟨Z1317,(zp true [11,22,25] [] 0 0 (by decide)),Z1317,Z1317⟩,⟨Z2193,(zp true [19,28,37] [] 0 0 (by decide)),Z2193,Z2193⟩,⟨Z2872,(R (R (zp false [15,18] [46] 0 1 (by decide)) u16 16) u80 80),Z2872,Z2872⟩⟩,⟨⟨Z565,(zp true [28,41] [32] 0 1 (by decide)),(R (zp false [29,33,53] [] 0 0 (by decide)) u94 94),Z565⟩,⟨(R u96 (R u95 Z1601 95) 96),(R (zp true [13,14,62] [] 0 0 (by decide)) u78 78),(R u96 (R u95 Z1601 95) 96),(R u96 (R u95 Z1601 95) 96)⟩,⟨bk109.2.1.1.1.1,(R (zp true [21,59,62] [] 0 0 (by decide)) u124 124),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨(R u95 Z3252 95),(R (R (zp false [3,15,17] [] 0 0 (by decide)) u16 16) u80 80),(R u95 Z3252 95),(R u95 Z3252 95)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 26 4 (by decide)),(R (R (zp false [6,15,20] [] 0 0 (by decide)) u16 16) u80 80),bk1.1.2.2.1.2.2⟩,⟨Z1001,(zp true [7,14,62] [] 0 0 (by decide)),Z1001,Z1001⟩,⟨bk109.1.1.2.2.1,(R (zp true [13,41,55] [] 0 0 (by decide)) u78 78),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨bk49.2.1.2.1.2.1,(R (zp true [26,28,59] [] 0 0 (by decide)) u124 124),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨bk65.2.2.2.1.1,(m.conC 3 (by decide)),(R (R (R (zp false [15,18,29] [] 0 0 (by decide)) u16 16) u80 80) u94 94),bk65.2.2.2.1.1⟩,⟨Z1151,(zp true [7,41,62] [] 0 0 (by decide)),Z1151,Z1151⟩,⟨Z2059,(zp true [14,41,55] [] 0 0 (by decide)),Z2059,Z2059⟩,⟨Z2795,(zp true [38,41,47] [] 0 0 (by decide)),Z2795,Z2795⟩⟩,⟨⟨Z383,(zp true [14,28] [32] 0 1 (by decide)),(R (R (zp false [18,23,29] [] 0 0 (by decide)) u88 88) u94 94),Z383⟩,⟨Z1360,(zp true [11,26,28] [] 0 0 (by decide)),Z1360,Z1360⟩,⟨bk43.1.2.1.2.2.1,(zp true [19,38,41] [] 0 0 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨(R u62 Z2958 62),(R (zp false [17,29] [40] 1 0 (by decide)) u94 94),(R u62 Z2958 62),(R u62 Z2958 62)⟩⟩,⟨⟨bk45.1.1.2.1.1,(zp true [37,55] [32] 0 1 (by decide)),(zp false [51,54,57] [] 0 0 (by decide)),bk45.1.1.2.1.1⟩,⟨(R u95 Z1624 95),(R (zp true [13,21,35] [] 0 0 (by decide)) u78 78),(R u95 Z1624 95),(R u95 Z1624 95)⟩,⟨bk45.2.1.2.1.2.2,(zp true [22,26,62] [] 0 0 (by decide)),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩,⟨Z3325,(R (zp false [3,18,23] [] 0 0 (by decide)) u88 88),Z3325,Z3325⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.1,(zb 35 1 (by decide)),(R (zp false [6,23,57] [] 0 0 (by decide)) u88 88),bk1.2.1.2.1.2.1⟩,⟨Z1042,(zp true [7,21,55] [] 0 0 (by decide)),Z1042,Z1042⟩,⟨Z1969,(zp true [14,19,41] [] 0 0 (by decide)),Z1969,Z1969⟩,⟨Z2647,(zp true [26,47,62] [] 0 0 (by decide)),Z2647,Z2647⟩⟩,⟨⟨Z292,(zb 61 4 (by decide)),(R (R (R (zp false [15,23,57] [] 0 0 (by decide)) u16 16) u80 80) u88 88),Z292⟩,⟨(R u95 Z1192 95),(R (zp true [11,13,47] [] 0 0 (by decide)) u78 78),(R u95 Z1192 95),(R u95 Z1192 95)⟩,⟨Z2081,(zp true [19,21,55] [] 0 0 (by decide)),Z2081,Z2081⟩,⟨Z2823,(R (zp true [47,59,62] [] 0 0 (by decide)) u124 124),Z2823,Z2823⟩⟩,⟨⟨Z459,(R (zp true [19,59] [32] 0 1 (by decide)) u124 124),(R (zp false [20,23,51] [] 0 0 (by decide)) u88 88),Z459⟩,⟨(R u96 (R u92 Z1445 92) 96),(zp true [11,35,41] [] 0 0 (by decide)),(R u96 (R u92 Z1445 92) 96),(R u96 (R u92 Z1445 92) 96)⟩,⟨bk107.2.1.1.2.1.2,(zp true [21,22,47] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨bk43.2.2.2.2.2.1,(R (R (zp false [23,29] [40] 1 0 (by decide)) u88 88) u94 94),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨(R Z746 u16 16),(R (zp true [41,59] [32] 0 1 (by decide)) u124 124),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1775,(R (R (zp true [13,22,59] [] 0 0 (by decide)) u78 78) u124 124),Z1775,Z1775⟩,⟨Z2435,(zp true [22,38,62] [] 0 0 (by decide)),Z2435,Z2435⟩,⟨Z3412,(R (zp false [3,29,57] [] 0 0 (by decide)) u94 94),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z158,(zb 41 4 (by decide)),(R (R (zp false [9,15,39] [] 0 0 (by decide)) u16 16) u80 80),Z158⟩,⟨Z1096,(zp true [7,25,35] [] 0 0 (by decide)),Z1096,Z1096⟩,⟨Z1993,(R (zp true [14,22,59] [] 0 0 (by decide)) u124 124),Z1993,Z1993⟩,⟨bk49.2.1.2.2.2.2,(zp true [28,41,62] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨Z330,(zp true [7,38] [32] 0 1 (by decide)),(R (R (zp false [15,51,54] [] 0 0 (by decide)) u16 16) u80 80),Z330⟩,⟨(R Z1227 u32 32),(zp true [11,19,26] [] 0 0 (by decide)),(R Z1227 u32 32),(R Z1227 u32 32)⟩,⟨Z2097,(zp true [19,25,37] [] 0 0 (by decide)),Z2097,Z2097⟩,⟨Z2844,(zp false [5,6] [40] 0 0 (by decide)),Z2844,Z2844⟩⟩,⟨⟨(R Z507 u78 78),(zp true [25,47] [32] 0 0 (by decide)),(R (R (zp false [23,29,54] [] 0 0 (by decide)) u88 88) u94 94),(R Z507 u78 78)⟩,⟨Z1509,(zp true [11,47,62] [] 0 0 (by decide)),Z1509,Z1509⟩,⟨bk107.2.1.2.2.2.1,(zp true [21,35,55] [] 0 0 (by decide)),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨bk109.2.2.2.2.1,(R (zp false [29,57] [40] 1 0 (by decide)) u94 94),bk109.2.2.2.2.1,bk109.2.2.2.2.1⟩⟩,⟨⟨Z894,(zp true [7,11,28] [] 0 0 (by decide)),Z894,Z894⟩,⟨Z1838,(R (zp true [13,26,41] [] 0 0 (by decide)) u78 78),Z1838,Z1838⟩,⟨bk113.1.1.1.1.2.1,(zp true [25,28,37] [] 0 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,⟨Z3463,(R (R (zp false [5,15,51] [] 0 0 (by decide)) u16 16) u80 80),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(zb 21 4 (by decide)),(R (zp false [5,29,33] [] 0 0 (by decide)) u94 94),bk65.1.1.2.2.1.1⟩,⟨Z983,(R (zp true [7,13,62] [] 0 0 (by decide)) u78 78),Z983,Z983⟩,⟨Z1882,(R (zp true [13,37,38] [] 0 0 (by decide)) u78 78),Z1882,Z1882⟩,⟨bk113.1.2.2.1.1,(zp true [25,41,47] [] 0 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩⟩,⟨⟨Z193,(zb 48 5 (by decide)),(zp false [9,33,57] [] 0 0 (by decide)),Z193⟩,⟨Z1119,(zp true [7,35,55] [] 0 0 (by decide)),Z1119,Z1119⟩,⟨Z2047,(R (zp true [14,28,59] [] 0 0 (by decide)) u124 124),Z2047,Z2047⟩,⟨Z2764,(zp true [35,55,62] [] 0 0 (by decide)),Z2764,Z2764⟩⟩,⟨⟨Z359,(R (zp true [13,35] [32] 0 1 (by decide)) u78 78),(R (zp false [17,23,57] [] 0 0 (by decide)) u88 88),Z359⟩,⟨Z1327,(zp true [11,22,55] [] 0 0 (by decide)),Z1327,Z1327⟩,⟨Z2203,(zp true [19,28,55] [] 0 0 (by decide)),Z2203,Z2203⟩,⟨(R Z2889 u88 88),(R (R (R (zp false [15,29] [40] 0 0 (by decide)) u16 16) u80 80) u94 94),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R Z589 u28 28),(R (zp true [28,59] [16] 1 0 (by decide)) u124 124),(R (zp false [29,39,53] [] 0 0 (by decide)) u94 94),(R Z589 u28 28)⟩,⟨(R u96 (R u95 Z1605 95) 96),(R (zp true [13,19,26] [] 0 0 (by decide)) u78 78),(R u96 (R u95 Z1605 95) 96),(R u96 (R u95 Z1605 95) 96)⟩,⟨bk109.2.1.1.1.2,(zp true [22,25,37] [] 0 0 (by decide)),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨(R u64 (R u62 Z3266 62) 64),(R (R (zp false [3,15,24] [] 0 0 (by decide)) u16 16) u80 80),(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 28 4 (by decide)),(R (R (zp false [6,15,39] [] 0 0 (by decide)) u16 16) u80 80),bk65.1.2.1.2.2.1⟩,⟨(R Z1014 u28 28),(zp true [7,19,26] [] 0 0 (by decide)),(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨Z1939,(R (R (zp true [13,47,59] [] 0 0 (by decide)) u78 78) u124 124),Z1939,Z1939⟩,⟨bk113.2.1.2.2.1,(zp true [26,37,47] [] 0 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨Z247,(zb 59 0 (by decide)),(R (R (zp false [15,18,57] [] 0 0 (by decide)) u16 16) u80 80),Z247⟩,⟨Z1158,(R (zp true [7,55,59] [] 0 0 (by decide)) u124 124),Z1158,Z1158⟩,⟨Z2063,(R (zp true [14,47,59] [] 0 0 (by decide)) u124 124),Z2063,Z2063⟩,⟨Z2807,(R (zp true [38,47,59] [] 0 0 (by decide)) u124 124),Z2807,Z2807⟩⟩,⟨⟨(R Z402 u88 88),(zp true [14,41] [32] 0 1 (by decide)),(R (zp false [18,24,29] [] 0 0 (by decide)) u94 94),(R Z402 u88 88)⟩,⟨(R (R Z1385 u28 28) u31 31),(zp true [11,26,47] [] 0 0 (by decide)),(R (R Z1385 u28 28) u31 31),(R (R Z1385 u28 28) u31 31)⟩,⟨bk107.1.2.2.2.2.2,(R (zp true [19,41,59] [] 0 0 (by decide)) u124 124),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨Z2982,(zp false [17,57] [46] 0 1 (by decide)),Z2982,Z2982⟩⟩,⟨⟨bk109.1.1.1.1.1,(zp true [38,41] [32] 0 1 (by decide)),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (zp true [13,21,47] [] 0 0 (by decide)) u78 78),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk109.2.2.1.1.1,(zp true [22,28,47] [] 0 0 (by decide)),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,⟨Z3339,(zp false [3,18,57] [] 0 0 (by decide)),Z3339,Z3339⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 37 1 (by decide)),(R (zp false [6,29,51] [] 0 0 (by decide)) u94 94),bk65.2.1.2.1.1⟩,⟨Z1070,(zp true [7,22,26] [] 0 0 (by decide)),Z1070,Z1070⟩,⟨Z1979,(zp true [14,19,62] [] 0 0 (by decide)),Z1979,Z1979⟩,⟨Z2660,(zp true [28,35,41] [] 0 0 (by decide)),Z2660,Z2660⟩⟩,⟨⟨(R Z297 u78 78),(zb 62 2 (by decide)),(R (R (R (zp false [15,29,39] [] 0 0 (by decide)) u16 16) u80 80) u94 94),(R Z297 u78 78)⟩,⟨Z1202,(zp true [11,14,19] [] 0 0 (by decide)),Z1202,Z1202⟩,⟨Z2085,(zp true [19,22,26] [] 0 0 (by decide)),Z2085,Z2085⟩,⟨Z2831,(R (R (zp false [3,15] [40] 0 0 (by decide)) u16 16) u80 80),Z2831,Z2831⟩⟩,⟨⟨Z471,(R (zp true [21,59] [32] 0 1 (by decide)) u124 124),(R (zp false [20,29,33] [] 0 0 (by decide)) u94 94),Z471⟩,⟨(R (R u92 Z1463 92) u124 124),(zp true [11,37,55] [] 0 0 (by decide)),(R (R u92 Z1463 92) u124 124),(R (R u92 Z1463 92) u124 124)⟩,⟨bk43.2.1.2.1.2.1,(zp true [21,25,35] [] 0 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨bk107.2.2.2.2.2.1,(R (zp false [23,57] [46] 0 1 (by decide)) u88 88),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨(R u95 Z764 95),(R (zp true [47,59] [32] 0 1 (by decide)) u124 124),(R u95 Z764 95),(R u95 Z764 95)⟩,⟨Z1781,(R (zp true [13,25,35] [] 0 0 (by decide)) u78 78),Z1781,Z1781⟩,⟨(R Z2483 u80 80),(zp true [22,41,62] [] 0 0 (by decide)),(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3434,(zp false [5,9,20] [] 0 0 (by decide)),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z162,(zb 42 2 (by decide)),(zp false [9,17,24] [] 0 0 (by decide)),Z162⟩,⟨Z1100,(zp true [7,25,47] [] 0 0 (by decide)),Z1100,Z1100⟩,⟨Z2000,(zp true [14,25,41] [] 0 0 (by decide)),Z2000,Z2000⟩,⟨bk113.2.2.1.1.2.1,(R (zp true [28,55,59] [] 0 0 (by decide)) u124 124),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨Z334,(zp true [7,62] [32] 0 1 (by decide)),(R (zp false [17,18,23] [] 0 0 (by decide)) u88 88),Z334⟩,⟨Z1287,(zp true [11,19,38] [] 0 0 (by decide)),Z1287,Z1287⟩,⟨Z2101,(zp true [19,25,55] [] 0 0 (by decide)),Z2101,Z2101⟩,⟨(R u64 Z2849 64),(zp false [5,18] [46] 0 1 (by decide)),(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨Z512,(R (zp true [25,59] [32] 0 0 (by decide)) u124 124),(R (zp false [23,33,57] [] 0 0 (by decide)) u88 88),Z512⟩,⟨Z1525,(R (zp true [13,14,19] [] 0 0 (by decide)) u78 78),Z1525,Z1525⟩,⟨bk45.1.2.2.2.1,(R (zp true [21,37,59] [] 0 0 (by decide)) u124 124),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨(R u64 (R u62 Z3160 62) 64),(zp false [39,57] [40] 0 0 (by decide)),(R u64 (R u62 Z3160 62) 64),(R u64 (R u62 Z3160 62) 64)⟩⟩,⟨⟨Z920,(zp true [7,11,55] [] 0 0 (by decide)),Z920,Z920⟩,⟨Z1849,(R (zp true [13,26,62] [] 0 0 (by decide)) u78 78),Z1849,Z1849⟩,⟨bk113.1.1.2.1.1,(R (zp true [25,28,59] [] 0 0 (by decide)) u124 124),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,⟨Z3488,(R (zp false [5,17,23] [] 0 0 (by decide)) u88 88),Z3488,Z3488⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)

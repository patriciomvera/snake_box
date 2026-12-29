import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s30685 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 213273) (lf 12113701527566) (lf 3589)) (node (lf 31052353159) (lf 17070130262094) (lf 16379155083314) (lf 31052353159)) (node (lf 5912387943877872708) (lf 15414401744926) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 8530729332999330) (lf 8459670142369870) (lf 8530729332999330) (lf 8530729332999330))) (node (node (lf 20573393543) (lf 211285) (lf 8315763772384276) (lf 20573393543)) (node (lf 31855037069) (lf 12801165256720) (lf 31855037069) (lf 31855037069)) (node (lf 6020685853350202382) (lf 8740315924047916) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 65918635) (lf 14527769911332) (lf 65918635) (lf 65918635))) (node (node (lf 6581132809) (lf 12803737941008) (lf 62446648) (lf 6581132809)) (node (lf 8202250773) (lf 11840164747288) (lf 8202250773) (lf 8202250773)) (node (lf 109141) (lf 17488066179118) (lf 109141) (lf 109141)) (node (lf 16593399697584) (lf 6274931126460424) (lf 16593399697584) (lf 16593399697584))) (node (node (lf 9855475836790792) (lf 51181614) (lf 6626366559638566) (lf 9855475836790792)) (node (lf 8471211551) (lf 17475181279256) (lf 8471211551) (lf 8471211551)) (node (lf 47643) (lf 8458018190561338) (lf 47643) (lf 47643)) (node (lf 33484820696) (lf 8174475453420556) (lf 33484820696) (lf 33484820696)))) (node (node (node (lf 99987) (lf 202023) (lf 8386818906552334) (lf 99987)) (node (lf 87595) (lf 32244817987) (lf 16380497262648) (lf 87595)) (node (lf 8177645701662856) (lf 17477865593900) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 62245573) (lf 8953353282838624) (lf 62245573) (lf 62245573))) (node (node (lf 11279883) (lf 211297) (lf 23933772836) (lf 11279883)) (node (lf 6319525391) (lf 8457050480735248) (lf 6319525391) (lf 6319525391)) (node (lf 15187877449) (lf 27400366126) (lf 15187877449) (lf 15187877449)) (node (lf 8460567284127916) (lf 16795918985266) (lf 8460567284127916) (lf 8460567284127916))) (node (node (lf 28097979017) (lf 13423423281176) (lf 32800565316) (lf 28097979017)) (node (lf 8470687255) (lf 20433624088) (lf 8470687255) (lf 8470687255)) (node (lf 48729) (lf 17069305270324) (lf 48729) (lf 48729)) (node (lf 16271059509) (lf 19095624716) (lf 16271059509) (lf 16271059509))) (node (node (lf 79499) (lf 51181620) (lf 8315629286219818) (lf 79499)) (node (lf 34275686071) (lf 12803044301854) (lf 34275686071) (lf 34275686071)) (node (lf 128667) (lf 8952248670928954) (lf 128667) (lf 128667)) (node (lf 16807942717) (lf 13075507343372) (lf 16807942717) (lf 16807942717)))) (node (node (node (lf 43326085) (lf 219447) (lf 25271760916) (lf 43326085)) (node (lf 14642600491) (lf 8454714018508816) (lf 8388199470112828) (lf 14642600491)) (node (lf 14651005453) (lf 12530062748716) (lf 14651005453) (lf 14651005453)) (node (lf 16270021193) (lf 15349981412364) (lf 16270021193) (lf 16270021193))) (node (node (lf 45423243) (lf 197999) (lf 32792700966) (lf 45423243)) (node (lf 46488209) (lf 8950868644239376) (lf 46488209) (lf 46488209)) (node (lf 28105874121) (lf 17067426214958) (lf 28105874121) (lf 28105874121)) (node (lf 34288293583) (lf 18826139656) (lf 34288293583) (lf 34288293583))) (node (node (lf 7120103955) (lf 14044987168798) (lf 8596691142857764) (lf 7120103955)) (node (lf 95803) (lf 7471889128649752) (lf 95803) (lf 95803)) (node (lf 108183) (lf 28486707252) (lf 108183) (lf 108183)) (node (lf 33354359) (lf 8313701114325004) (lf 33354359) (lf 33354359))) (node (node (lf 29577262220) (lf 17480967322678) (lf 6909079025907754) (lf 29577262220)) (node (lf 11428729413) (lf 17063668115486) (lf 11428729413) (lf 11428729413)) (node (lf 48719) (lf 14183088299080) (lf 48719) (lf 48719)) (node (lf 33354337) (lf 8319473550413836) (lf 33354337) (lf 33354337)))) (node (node (node (lf 43851399) (lf 206151) (lf 6274520420209684) (lf 43851399)) (node (lf 14645746189) (lf 7189451003418640) (lf 14645746189) (lf 14645746189)) (node (lf 29715958413) (lf 8739491290320940) (lf 29715958413) (lf 29715958413)) (node (lf 61197001) (lf 58545194) (lf 61197001) (lf 61197001))) (node (node (lf 27821153931) (lf 211325) (lf 27963465776) (lf 27821153931)) (node (lf 12806297306258) (lf 8742236311314448) (lf 12806297306258) (lf 12806297306258)) (node (lf 30253879953) (lf 16520352668718) (lf 30253879953) (lf 30253879953)) (node (lf 29678161) (lf 22852686856) (lf 29678161) (lf 29678161))) (node (node (lf 8139287) (lf 17065558470700) (lf 16377276035108) (lf 8139287)) (node (lf 33738815147) (lf 7473263518194712) (lf 33738815147) (lf 33738815147)) (node (lf 31765065) (lf 7473130105772086) (lf 31765065) (lf 31765065)) (node (lf 127609) (lf 6274107029604364) (lf 127609) (lf 127609))) (node (node (lf 18979) (lf 15420057501768) (lf 8597242509288496) (lf 18979)) (node (lf 27037191) (lf 7262020650440734) (lf 27037191) (lf 27037191)) (node (lf 6381115388755739682) (lf 7895895282591820) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 198921) (lf 32786409486) (lf 198921) (lf 198921))))) (node (node (node (node (lf 71301) (lf 210207) (lf 12938336301070) (lf 71301)) (node (lf 46485129) (lf 16521179750484) (lf 8597929972496434) (lf 46485129)) (node (lf 27030030985) (lf 8953344424468510) (lf 27030030985) (lf 27030030985)) (node (lf 27576901) (lf 17070111649870) (lf 27576901) (lf 27576901))) (node (node (lf 20573393541) (lf 218453) (lf 16237689073684) (lf 20573393541)) (node (lf 8316454742345868) (lf 14587878467600) (lf 8316454742345868) (lf 8316454742345868)) (node (lf 32132404879) (lf 8741140557774892) (lf 32132404879) (lf 32132404879)) (node (lf 14657821229) (lf 16795915315236) (lf 14657821229) (lf 14657821229))) (node (node (lf 10876099081) (lf 14590444349456) (lf 27966611516) (lf 10876099081)) (node (lf 15718443541) (lf 7259820821862424) (lf 15718443541) (lf 15718443541)) (node (lf 6128138514200037396) (lf 16517131430964) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 124531) (lf 8315762161771528) (lf 124531) (lf 124531))) (node (node (lf 9857679021583368) (lf 25007256628) (lf 12941557526566) (lf 9857679021583368)) (node (lf 17062196767) (lf 6556134180149278) (lf 17062196767) (lf 17062196767)) (node (lf 63051) (lf 8739768047278138) (lf 63051) (lf 63051)) (node (lf 32831035) (lf 6274931663331340) (lf 32831035) (lf 32831035)))) (node (node (node (lf 5509637) (lf 211245) (lf 8598062579612686) (lf 5509637)) (node (lf 14376786475) (lf 17488084270200) (lf 16244131530808) (lf 14376786475)) (node (lf 20747787) (lf 16515789252652) (lf 20747787) (lf 20747787)) (node (lf 60132005) (lf 17074675052656) (lf 60132005) (lf 60132005))) (node (node (lf 53287563) (lf 218465) (lf 26349701156) (lf 53287563)) (node (lf 14910510607) (lf 7261743893483536) (lf 14910510607) (lf 14910510607)) (node (lf 15187877393) (lf 32241641518) (lf 15187877393) (lf 15187877393)) (node (lf 122479) (lf 29985120312) (lf 122479) (lf 122479))) (node (node (lf 14317311564936) (lf 15419375140888) (lf 32810002536) (lf 14317311564936)) (node (lf 25683644055) (lf 14039194298392) (lf 25683644055) (lf 25683644055)) (node (lf 42519) (lf 14595931543604) (lf 42519) (lf 42519)) (node (lf 6705727163172169780) (lf 6624438924614668) (lf 6705727163172169780) (lf 6705727163172169780))) (node (node (lf 49102491) (lf 13770115551286) (lf 6697285597029418) (lf 49102491)) (node (lf 49903792) (lf 16513910201374) (lf 49903792) (lf 49903792)) (node (lf 25475661) (lf 17067427295290) (lf 25475661) (lf 25475661)) (node (lf 6885977045520137278) (lf 16786373242892) (lf 6885977045520137278) (lf 6885977045520137278)))) (node (node (node (lf 51726981) (lf 212283) (lf 31714236436) (lf 51726981)) (node (lf 8199099917) (lf 6062589015505936) (lf 8390123615475772) (lf 8199099917)) (node (lf 5984585725245949964) (lf 7260785578898476) (lf 5984585725245949964) (lf 5984585725245949964)) (node (lf 12674634408839240) (lf 15352397864974) (lf 12674634408839240) (lf 12674634408839240))) (node (node (lf 53813901) (lf 218023) (lf 25277528106) (lf 53813901)) (node (lf 123569) (lf 8739899849088016) (lf 123569) (lf 123569)) (node (lf 32401366729) (lf 15420031537198) (lf 32401366729) (lf 32401366729)) (node (lf 16524813913294) (lf 19094576136) (lf 16524813913294) (lf 16524813913294))) (node (node (lf 9714463336047620) (lf 16518888349726) (lf 8315628480913444) (lf 9714463336047620)) (node (lf 5660817894048293914) (lf 7261744967225368) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 126663) (lf 30097326132) (lf 126663) (lf 126663)) (node (lf 31254071) (lf 22853735436) (lf 31254071) (lf 31254071))) (node (node (lf 8463857175) (lf 14594750326842) (lf 8386822664648746) (lf 8463857175)) (node (lf 5840189336935760900) (lf 8456777481874462) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 114383) (lf 14595405162568) (lf 114383) (lf 114383)) (node (lf 32825953) (lf 22048950286) (lf 32825953) (lf 32825953)))) (node (node (node (lf 6977933276680327) (lf 216393) (lf 8174476527162388) (lf 6977933276680327)) (node (lf 25412589221) (lf 8456088408053776) (lf 25412589221) (lf 25412589221)) (node (lf 7754883078391948) (lf 8458291189422124) (lf 7754883078391948) (lf 7754883078391948)) (node (lf 65393353) (lf 61974124) (lf 65393353) (lf 65393353))) (node (node (lf 27824823947) (lf 219517) (lf 32795322416) (lf 27824823947)) (node (lf 8527424342803602) (lf 8953892301238288) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 7895689420968080) (lf 15421642156078) (lf 7895689420968080) (lf 7895689420968080)) (node (lf 6633282059200667696) (lf 26342361096) (lf 6633282059200667696) (lf 6633282059200667696))) (node (node (lf 40185491) (lf 17480964701228) (lf 7331290688813092) (lf 40185491)) (node (lf 8809175004828826) (lf 8458838260885528) (lf 8809175004828826) (lf 8809175004828826)) (node (lf 56994505) (lf 8458429970553910) (lf 56994505) (lf 56994505)) (node (lf 16271594041) (lf 7329638200133644) (lf 16271594041) (lf 16271594041))) (node (node (lf 84643) (lf 17481641819208) (lf 16378886647856) (lf 84643)) (node (lf 60661447) (lf 14040012199966) (lf 60661447) (lf 60661447)) (node (lf 117443) (lf 8951426453121100) (lf 117443) (lf 117443)) (node (lf 199949) (lf 6625951021549582) (lf 199949) (lf 199949))))) (node (node (node (node (lf 71303) (lf 218399) (lf 15962004811790) (lf 71303)) (node (lf 61170341) (lf 16522781974624) (lf 8317004749506610) (lf 61170341)) (node (lf 28104297097) (lf 13766999694380) (lf 28104297097) (lf 28104297097)) (node (lf 28625445) (lf 8742245438120020) (lf 28625445) (lf 28625445))) (node (node (lf 40182409) (lf 214359) (lf 8317000722974740) (lf 40182409)) (node (lf 14911036971) (lf 19359885328) (lf 14911036971) (lf 14911036971)) (node (lf 8389164252630158) (lf 16515792429100) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 14656248365) (lf 16246161070122) (lf 14656248365) (lf 14656248365))) (node (node (lf 9575653213214728) (lf 16512031163920) (lf 32798468156) (lf 9575653213214728)) (node (lf 15717386773) (lf 8737564460603416) (lf 15717386773) (lf 15717386773)) (node (lf 29181184661) (lf 15418152481844) (lf 29181184661) (lf 29181184661)) (node (lf 64349875) (lf 16785836371976) (lf 64349875) (lf 64349875))) (node (node (lf 29031214228) (lf 28505319476) (lf 8175715893671974) (lf 29031214228)) (node (lf 17062190623) (lf 7470927861274654) (lf 17062190623) (lf 17062190623)) (node (lf 113363) (lf 14181209250874) (lf 113363) (lf 113363)) (node (lf 66975419) (lf 8597100238495756) (lf 66975419) (lf 66975419)))) (node (node (node (lf 9710085) (lf 197939) (lf 8600948797657102) (lf 9710085)) (node (lf 16105367230114) (lf 6062176698642448) (lf 7331431348993084) (lf 16105367230114)) (node (lf 61710027) (lf 6556823253969964) (lf 61710027) (lf 61710027)) (node (lf 62771943) (lf 15344343197704) (lf 62771943) (lf 62771943))) (node (node (lf 44906123) (lf 200035) (lf 31986867236) (lf 44906123)) (node (lf 5444222897855681550) (lf 8739487532224528) (lf 5444222897855681550) (lf 5444222897855681550)) (node (lf 15192072781) (lf 12806265531438) (lf 15192072781) (lf 15192072781)) (node (lf 17074789935) (lf 16246165788732) (lf 17074789935) (lf 17074789935))) (node (node (lf 4938833749578622995) (lf 11841668929566) (lf 6274522567693348) (lf 4938833749578622995)) (node (lf 16929599868054) (lf 17062862809112) (lf 16929599868054) (lf 16929599868054)) (node (lf 6165082517612825622) (lf 27412961332) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 17075377129684) (lf 5780426305054732) (lf 17075377129684) (lf 17075377129684))) (node (node (lf 49624717) (lf 15417633194038) (lf 8597241703982122) (lf 49624717)) (node (lf 97456) (lf 12528165349406) (lf 97456) (lf 97456)) (node (lf 32815693) (lf 7473132521691208) (lf 32815693) (lf 32815693)) (node (lf 17557085600958) (lf 8175712404011020) (lf 17557085600958) (lf 17557085600958)))) (node (node (node (lf 10228231) (lf 209815) (lf 6274108103346196) (lf 10228231)) (node (lf 6588484109) (lf 7258857675439120) (lf 8601230118017086) (lf 6588484109)) (node (lf 28105348749) (lf 8738529217639468) (lf 28105348749) (lf 28105348749)) (node (lf 63296231) (lf 15350788818964) (lf 63296231) (lf 63296231))) (node (node (lf 53828237) (lf 209269) (lf 31183130666) (lf 53828237)) (node (lf 7933291059) (lf 8458837187143696) (lf 7933291059) (lf 7933291059)) (node (lf 32401366673) (lf 17481623703598) (lf 32401366673) (lf 32401366673)) (node (lf 123505) (lf 8313288260590600) (lf 123505) (lf 123505))) (node (node (lf 40184467) (lf 17480961031198) (lf 7330603494040612) (lf 40184467)) (node (lf 33738816187) (lf 13764328984600) (lf 33738816187) (lf 33738816187)) (node (lf 111193) (lf 17486992433204) (lf 111193) (lf 111193)) (node (lf 66974455) (lf 26343409676) (lf 66974455) (lf 66974455))) (node (node (lf 10069198377856014) (lf 16518895689786) (lf 8317828309491754) (lf 10069198377856014)) (node (lf 28642216581) (lf 12803061609502) (lf 28642216581) (lf 28642216581)) (node (lf 12391577405141072) (lf 8953350061613128) (lf 12391577405141072) (lf 12391577405141072)) (node (lf 199939) (lf 23928005646) (lf 199939) (lf 199939)))) (node (node (node (lf 9804452359) (lf 216397) (lf 12114506833940) (lf 9804452359)) (node (lf 31859235499) (lf 19341007888) (lf 31859235499) (lf 31859235499)) (node (lf 8318658068973708) (lf 7473266202549292) (lf 8318658068973708) (lf 8318658068973708)) (node (lf 29152811) (lf 14523474927652) (lf 29152811) (lf 29152811))) (node (node (lf 14175577117830) (lf 219519) (lf 31722100786) (lf 14175577117830)) (node (lf 15718443571) (lf 7047752515075096) (lf 15718443571) (lf 15718443571)) (node (lf 8459670569193616) (lf 16522768597038) (lf 8459670569193616) (lf 8459670569193616)) (node (lf 32409244369) (lf 32784836616) (lf 32409244369) (lf 32409244369))) (node (node (lf 41758355) (lf 27431573550) (lf 8597928093448228) (lf 41758355)) (node (lf 16793237045) (lf 8741137873420312) (lf 16793237045) (lf 16793237045)) (node (lf 65389273) (lf 15417622970422) (lf 65389273) (lf 65389273)) (node (lf 31773241) (lf 8596275604768780) (lf 31773241) (lf 31773241))) (node (node (lf 84517) (lf 15420594372684) (lf 8597929704060976) (lf 84517)) (node (lf 14112034373) (lf 8739901728136222) (lf 14112034373) (lf 14112034373)) (node (lf 118467) (lf 8953350598484044) (lf 118467) (lf 118467)) (node (lf 216337) (lf 6626088460504078) (lf 216337) (lf 216337))))) (node (node (node (node (lf 75403) (lf 207141) (lf 6909075267811342) (lf 75403)) (node (lf 31184735396) (lf 30115952736) (lf 8601228507404338) (lf 31184735396)) (node (lf 7614145052117128) (lf 15416273427500) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 64344805) (lf 8953901428043860) (lf 64344805) (lf 64344805))) (node (node (lf 7047339141565572) (lf 212315) (lf 8601224480872468) (lf 7047339141565572)) (node (lf 8468585999) (lf 8738250581634064) (lf 8468585999) (lf 8468585999)) (node (lf 13040393805) (lf 17477865633836) (lf 13040393805) (lf 13040393805)) (node (lf 32408718029) (lf 29977243698) (lf 32408718029) (lf 32408718029))) (node (node (lf 28097979023) (lf 26210269200) (lf 32798992446) (lf 28097979023)) (node (lf 93751) (lf 14039194295320) (lf 93751) (lf 93751)) (node (lf 7755433910044820) (lf 17479744648244) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 125557) (lf 8316449356544008) (lf 125557) (lf 125557))) (node (node (lf 79387) (lf 32263430196) (lf 8319477040074790) (lf 79387)) (node (lf 50163359) (lf 11840988928030) (lf 50163359) (lf 50163359)) (node (lf 128723) (lf 8951424037201978) (lf 128723) (lf 128723)) (node (lf 32828013) (lf 8175025209238540) (lf 32828013) (lf 32828013)))) (node (node (node (lf 39129733) (lf 220469) (lf 22855832596) (lf 39129733)) (node (lf 88621) (lf 7188076613873680) (lf 8317006091683900) (lf 88621)) (node (lf 105037) (lf 7471616935095340) (lf 105037) (lf 105037)) (node (lf 64868007) (lf 15346491738124) (lf 64868007) (lf 64868007))) (node (node (lf 10339228171) (lf 207209) (lf 43544614) (lf 10339228171)) (node (lf 15179472401) (lf 7895337473710096) (lf 15179472401) (lf 15179472401)) (node (lf 13040390673) (lf 24460160046) (lf 13040390673) (lf 13040390673)) (node (lf 34288819947) (lf 16247776925758) (lf 34288819947) (lf 34288819947))) (node (node (lf 47001235) (lf 12528863702046) (lf 7330053738222628) (lf 47001235)) (node (lf 16255315481) (lf 8738251655375896) (lf 16255315481) (lf 16255315481)) (node (lf 126681) (lf 17070110579764) (lf 126681) (lf 126681)) (node (lf 32946899156) (lf 10189287729164) (lf 32946899156) (lf 32946899156))) (node (node (lf 58030733) (lf 17066900647990) (lf 15965762908202) (lf 58030733)) (node (lf 101059) (lf 14177439082526) (lf 101059) (lf 101059)) (node (lf 58043085) (lf 14045649344584) (lf 58043085) (lf 58043085)) (node (lf 33356409) (lf 8176262159829004) (lf 33356409) (lf 33356409)))) (node (node (node (lf 39654023) (lf 202053) (lf 7329639273875476) (lf 39654023)) (node (lf 14642600461) (lf 10877037198352) (lf 8601232533936208) (lf 14642600461)) (node (lf 28105345677) (lf 7261747651579948) (lf 28105345677) (lf 28105345677)) (node (lf 33483510501) (lf 55396388) (lf 33483510501) (lf 33483510501))) (node (node (lf 10611335695) (lf 215971) (lf 23936918576) (lf 10611335695)) (node (lf 15450532403) (lf 8459661820870672) (lf 15450532403) (lf 15450532403)) (node (lf 32405562061) (lf 27412961326) (lf 32405562061) (lf 32405562061)) (node (lf 29679185) (lf 6202638236395528) (lf 29679185) (lf 29679185))) (node (node (lf 28628560517) (lf 15416291016748) (lf 12941289091108) (lf 28628560517)) (node (lf 25416259227) (lf 8458288505067544) (lf 25416259227) (lf 25416259227)) (node (lf 23374361) (lf 8457055581008950) (lf 23374361) (lf 23374361)) (node (lf 66973415) (lf 31980575756) (lf 66973415) (lf 66973415))) (node (node (lf 15281266963606) (lf 26221279290) (lf 12255703884848) (lf 15281266963606)) (node (lf 8036632260609156) (lf 8458014432464926) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 30257297616) (lf 7473270497516620) (lf 30257297616) (lf 30257297616)) (node (lf 207763) (lf 26343933966) (lf 207763) (lf 207763)))) (node (node (node (lf 9293624183622660) (lf 215375) (lf 8597101312237588) (lf 9293624183622660)) (node (lf 31856089765) (lf 16512031153168) (lf 31856089765) (lf 31856089765)) (node (lf 6020685853485732934) (lf 14179330202668) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 62248619) (lf 28362960932) (lf 62248619) (lf 62248619))) (node (node (lf 74257) (lf 26210229264) (lf 49839160) (lf 74257)) (node (lf 7126927893) (lf 8455127409114136) (lf 7126927893) (lf 7126927893)) (node (lf 109267) (lf 17074673999918) (lf 109267) (lf 109267)) (node (lf 32408720049) (lf 6274518809596936) (lf 32408720049) (lf 32408720049))) (node (node (lf 48049799) (lf 32263430190) (lf 8319476771639332) (lf 48049799)) (node (lf 49641133) (lf 16513108074520) (lf 49641133) (lf 49641133)) (node (lf 65385113) (lf 8953347645694006) (lf 65385113) (lf 65385113)) (node (lf 17144231350488) (lf 6274519346467852) (lf 17144231350488) (lf 17144231350488))) (node (node (lf 10351222040579618) (lf 17482178690124) (lf 13080607617074) (lf 10351222040579618)) (node (lf 10890807817) (lf 8740314044999710) (lf 10890807817) (lf 10890807817)) (node (lf 120483) (lf 8458845508642894) (lf 120483) (lf 120483)) (node (lf 205077) (lf 7330050785432590) (lf 205077) (lf 205077)))))) (node (node (node (node (node (lf 9735) (lf 214297) (lf 6626775655276558) (lf 9735)) (node (lf 15829951136902) (lf 27700033614) (lf 16791473516594) (lf 15829951136902)) (node (lf 5911824443228325896) (lf 8952244912832542) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 117349) (lf 8742244632813646) (lf 117349) (lf 117349))) (node (node (lf 38081159) (lf 212309) (lf 8597238751192084) (lf 38081159)) (node (lf 8315629705185420) (lf 13763241601040) (lf 8315629705185420) (lf 8315629705185420)) (node (lf 32132931275) (lf 14591647066156) (lf 32132931275) (lf 32132931275)) (node (lf 61707947) (lf 15352403632164) (lf 61707947) (lf 61707947))) (node (node (lf 10876100105) (lf 13425300239376) (lf 64022584) (lf 10876100105)) (node (lf 15719494197) (lf 6415395885439000) (lf 15719494197) (lf 15719494197)) (node (lf 11967695381) (lf 34124396590) (lf 11967695381) (lf 11967695381)) (node (lf 16593399685296) (lf 12112896221192) (lf 16593399685296) (lf 16593399685296))) (node (node (lf 9857674860046344) (lf 34134096942) (lf 6626778876502054) (lf 9857674860046344)) (node (lf 17062196791) (lf 11840968480798) (lf 17062196791) (lf 17062196791)) (node (lf 48667) (lf 13768892387386) (lf 48667) (lf 48667)) (node (lf 33484296408) (lf 8315212942824460) (lf 33484296408) (lf 33484296408)))) (node (node (node (lf 6836920372497540) (lf 207143) (lf 8597925140658190) (lf 6836920372497540)) (node (lf 7931189803) (lf 32263436400) (lf 16792815695928) (lf 7931189803)) (node (lf 104011) (lf 12804923353132) (lf 104011) (lf 104011)) (node (lf 62245541) (lf 17072527568992) (lf 62245541) (lf 62245541))) (node (node (lf 37558923) (lf 213345) (lf 43020324) (lf 37558923)) (node (lf 14910510631) (lf 8738525459543056) (lf 14910510631) (lf 14910510631)) (node (lf 10892382737) (lf 27669325870) (lf 10892382737) (lf 10892382737)) (node (lf 16524545464492) (lf 16797529598002) (lf 16524545464492) (lf 16524545464492))) (node (node (lf 12114126772360) (lf 26212326424) (lf 31729965136) (lf 12114126772360)) (node (lf 8470160935) (lf 17475181239320) (lf 8470160935) (lf 8470160935)) (node (lf 45639) (lf 26876088372) (lf 45639) (lf 45639)) (node (lf 16807930421) (lf 5780013988191244) (lf 16807930421) (lf 16807930421))) (node (node (lf 95899) (lf 34134096948) (lf 8597104265027626) (lf 95899)) (node (lf 34275686047) (lf 14039999601694) (lf 34275686047) (lf 34275686047)) (node (lf 8811378329097370) (lf 8742241948459066) (lf 8811378329097370) (lf 8811378329097370)) (node (lf 6849877879488034876) (lf 13487825776652) (lf 6849877879488034876) (lf 6849877879488034876)))) (node (node (node (lf 51714693) (lf 198969) (lf 26345506836) (lf 51714693)) (node (lf 8199099941) (lf 8736188997316624) (lf 8319479992864828) (lf 8199099941)) (node (lf 14649952781) (lf 8949360573836332) (lf 14649952781) (lf 14649952781)) (node (lf 6489413298765219912) (lf 16246153205772) (lf 6489413298765219912) (lf 6489413298765219912))) (node (node (lf 53811851) (lf 205711) (lf 23666909226) (lf 53811851)) (node (lf 63267501) (lf 7473262444452880) (lf 63267501) (lf 63267501)) (node (lf 30253883085) (lf 24997033006) (lf 30253883085) (lf 30253883085)) (node (lf 34288291535) (lf 6272457225279496) (lf 34288291535) (lf 34288291535))) (node (node (lf 11415071251) (lf 14182426123294) (lf 6274934884556836) (lf 11415071251)) (node (lf 8471209515) (lf 8457051554477080) (lf 8471209515) (lf 8471209515)) (node (lf 114375) (lf 17483234322484) (lf 114375) (lf 114375)) (node (lf 31780455) (lf 8595176093132812) (lf 31780455) (lf 31780455))) (node (node (lf 15143558260876) (lf 13770116599866) (lf 7331291494119466) (lf 15143558260876)) (node (lf 13578310213) (lf 21238933534) (lf 13578310213) (lf 13578310213)) (node (lf 65119) (lf 8951013599386696) (lf 65119) (lf 65119)) (node (lf 33350241) (lf 8600948529221644) (lf 33350241) (lf 33350241)))) (node (node (node (lf 52240007) (lf 211273) (lf 11702189970452) (lf 52240007)) (node (lf 5408123594653062156) (lf 7259819748120592) (lf 5408123594653062156) (lf 5408123594653062156)) (node (lf 31863442061) (lf 13767013339180) (lf 31863442061) (lf 31863442061)) (node (lf 33483510473) (lf 55402544) (lf 33483510473) (lf 33483510473))) (node (node (lf 21378702983) (lf 212349) (lf 31184703536) (lf 21378702983)) (node (lf 16655125669538) (lf 16512034332688) (lf 16655125669538) (lf 16655125669538)) (node (lf 32401363601) (lf 17070110579758) (lf 32401363601) (lf 32401363601)) (node (lf 29678129) (lf 23657996296) (lf 29678129) (lf 29678129))) (node (node (lf 14430743) (lf 17068647837740) (lf 16789594468388) (lf 14430743)) (node (lf 6697975103968410) (lf 8458425944022040) (lf 6697975103968410) (lf 6697975103968410)) (node (lf 23368217) (lf 8458292531599414) (lf 23368217) (lf 23368217)) (node (lf 31780469) (lf 11288799365132) (lf 31780469) (lf 31780469))) (node (node (lf 20003) (lf 16519569137736) (lf 13492657614896) (lf 20003)) (node (lf 5876288089845695494) (lf 7473126884546590) (lf 5876288089845695494) (lf 5876288089845695494)) (node (lf 118501) (lf 8458845240207436) (lf 118501) (lf 118501)) (node (lf 200969) (lf 5851894829828110) (lf 200969) (lf 200969))))) (node (node (node (node (lf 75397) (lf 213279) (lf 13075775778830) (lf 75397)) (node (lf 61170343) (lf 17070935568468) (lf 8316592432643122) (lf 61170343)) (node (lf 31327621831) (lf 17063669198878) (lf 31327621831) (lf 31327621831)) (node (lf 27576869) (lf 8953900622737486) (lf 27576869) (lf 27576869))) (node (node (lf 38081157) (lf 221525) (lf 16787446984724) (lf 38081157)) (node (lf 6589011495) (lf 15412515334160) (lf 6589011495) (lf 6589011495)) (node (lf 8389164252632262) (lf 15416280793132) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 16806894157) (lf 16797525927972) (lf 16806894157) (lf 16806894157))) (node (node (lf 10884489737) (lf 14594739316752) (lf 31187849276) (lf 10884489737)) (node (lf 8201194005) (lf 7470927055968280) (lf 8201194005) (lf 8201194005)) (node (lf 6128983214411523092) (lf 24460160052) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 30729779) (lf 8386130906473480) (lf 30729779) (lf 30729779))) (node (node (lf 9857679021582344) (lf 26894700596) (lf 16240104992806) (lf 9857679021582344)) (node (lf 8470158879) (lf 7048715393062942) (lf 8470158879) (lf 8470158879)) (node (lf 38427) (lf 14043770296378) (lf 38427) (lf 38427)) (node (lf 33355323) (lf 12113433092108) (lf 33355323) (lf 33355323)))) (node (node (node (lf 9703941) (lf 210223) (lf 8317824551395342) (lf 9703941)) (node (lf 5372024291182003210) (lf 34134097020) (lf 16795500060728) (lf 5372024291182003210)) (node (lf 54368971) (lf 17065547163692) (lf 54368971) (lf 54368971)) (node (lf 29151847) (lf 8953905186140272) (lf 29151847) (lf 29151847))) (node (node (lf 40705675) (lf 220075) (lf 27960320036) (lf 40705675)) (node (lf 8468057615) (lf 7472850127589392) (lf 8468057615) (lf 8468057615)) (node (lf 13040392777) (lf 33317480494) (lf 13040392777) (lf 13040392777)) (node (lf 17075330639) (lf 31733897272) (lf 17075330639) (lf 17075330639))) (node (node (lf 14317311563912) (lf 17068642594840) (lf 32811051116) (lf 14317311563912)) (node (lf 13081309170838) (lf 14588952209432) (lf 13081309170838) (lf 13081309170838)) (node (lf 60999) (lf 15420568410164) (lf 60999) (lf 60999)) (node (lf 6705727369733253172) (lf 8313288797461516) (lf 6705727369733253172) (lf 6705727369733253172))) (node (node (lf 49100427) (lf 14044993460278) (lf 6908391831135274) (lf 49100427)) (node (lf 49903792) (lf 17063668112414) (lf 49903792) (lf 49903792)) (node (lf 32817757) (lf 8953897938382906) (lf 32817757) (lf 32817757)) (node (lf 34291441343) (lf 6697968765270028) (lf 34291441343) (lf 34291441343)))) (node (node (node (lf 69127) (lf 215355) (lf 32787982356) (lf 69127)) (node (lf 14645746219) (lf 10877018323984) (lf 8601229849581628) (lf 14645746219)) (node (lf 5984586550283113484) (lf 7471891813004332) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 12674635349150792) (lf 16786641692174) (lf 12674635349150792) (lf 12674635349150792))) (node (node (lf 27560059533) (lf 200053) (lf 25545964586) (lf 27560059533)) (node (lf 63267473) (lf 14175572106256) (lf 63267473) (lf 63267473)) (node (lf 28105872017) (lf 16519547359278) (lf 28105872017) (lf 28105872017)) (node (lf 17487022118094) (lf 9776433994760) (lf 17487022118094) (lf 17487022118094))) (node (node (lf 4974933052512019460) (lf 17068644167710) (lf 8597103459721252) (lf 4974933052512019460)) (node (lf 5660817894048289818) (lf 7472851201331224) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 102039) (lf 17484844941364) (lf 102039) (lf 102039)) (node (lf 33353271) (lf 23659044876) (lf 33353271) (lf 33353271))) (node (node (lf 10069194215795726) (lf 15418170064954) (lf 8597928898754602) (lf 10069194215795726)) (node (lf 28642218693) (lf 8949358694788126) (lf 28642218693) (lf 28642218693)) (node (lf 130783) (lf 8459669337063496) (lf 130783) (lf 130783)) (node (lf 31777377) (lf 22317386766) (lf 31777377) (lf 31777377)))) (node (node (node (lf 70153) (lf 211277) (lf 8315214016566292) (lf 70153)) (node (lf 23264578189) (lf 8737563386861584) (lf 23264578189) (lf 23264578189)) (node (lf 8317833031813260) (lf 8739766168229932) (lf 8317833031813260) (lf 8317833031813260)) (node (lf 8742248285587656) (lf 61980268) (lf 8742248285587656) (lf 8742248285587656))) (node (node (lf 27824823943) (lf 211867) (lf 46690354) (lf 27824823943)) (node (lf 8202250803) (lf 17474107537424) (lf 8202250803) (lf 8202250803)) (node (lf 8458639374389392) (lf 17070915889198) (lf 8458639374389392) (lf 8458639374389392)) (node (lf 32409246441) (lf 27952979976) (lf 32409246441) (lf 32409246441))) (node (node (lf 41759383) (lf 42756142) (lf 8175715625236516) (lf 41759383)) (node (lf 8809037429298330) (lf 8740313239693336) (lf 8809037429298330) (lf 8809037429298330)) (node (lf 65385173) (lf 8458842287417398) (lf 65385173) (lf 65385173)) (node (lf 31779433) (lf 8174063136557068) (lf 31779433) (lf 31779433))) (node (node (lf 85667) (lf 14183643782220) (lf 16791205081136) (lf 85667)) (node (lf 54365831) (lf 8950870523287582) (lf 54365831) (lf 54365831)) (node (lf 117411) (lf 8459669873934412) (lf 117411) (lf 117411)) (node (lf 203021) (lf 7329638468569102) (lf 203021) (lf 203021))))) (node (node (node (node (lf 75399) (lf 220447) (lf 16236883767310) (lf 75399)) (node (lf 61164169) (lf 16522790363232) (lf 8177091893829682) (lf 61164169)) (node (lf 31325522569) (lf 14041878649900) (lf 31325522569) (lf 31325522569)) (node (lf 30722629) (lf 16521161138260) (lf 30722629) (lf 30722629))) (node (node (lf 27017945737) (lf 217431) (lf 8598475701782548) (lf 27017945737)) (node (lf 8468586023) (lf 17474107500560) (lf 8468586023) (lf 8468586023)) (node (lf 8389164117101710) (lf 8953346303516716) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 16805829165) (lf 15348380230704) (lf 16805829165) (lf 16805829165))) (node (node (lf 19499129481) (lf 16518884679696) (lf 27967135806) (lf 19499129481)) (node (lf 5552520258781471780) (lf 11840183621656) (lf 5552520258781471780) (lf 5552520258781471780)) (node (lf 29718055573) (lf 16517668303924) (lf 29718055573) (lf 29718055573)) (node (lf 64874163) (lf 6909074462504968) (lf 64874163) (lf 64874163))) (node (node (lf 14863981684872) (lf 30107549748) (lf 8316453383075878) (lf 14863981684872)) (node (lf 50165431) (lf 7893140329486366) (lf 50165431) (lf 50165431)) (node (lf 113355) (lf 8951011720338490) (lf 113355) (lf 113355)) (node (lf 65922747) (lf 12250872046604) (lf 65922747) (lf 65922747)))) (node (node (node (lf 18098693) (lf 212277) (lf 8390117441460238) (lf 18098693)) (node (lf 16103487915146) (lf 10464701460496) (lf 8316593774820412) (lf 16103487915146)) (node (lf 54367883) (lf 7049404466883628) (lf 54367883) (lf 54367883)) (node (lf 64872167) (lf 15348369744904) (lf 64872167) (lf 64872167))) (node (node (lf 53302923) (lf 207203) (lf 32792176676) (lf 53302923)) (node (lf 90673) (lf 13763255242768) (lf 90673) (lf 90673)) (node (lf 13040392721) (lf 15417615608878) (lf 13040392721) (lf 13040392721)) (node (lf 6597710796861000782) (lf 16247776401468) (lf 6597710796861000782) (lf 6597710796861000782))) (node (node (lf 39660179) (lf 13423424854046) (lf 11704337454116) (lf 39660179)) (node (lf 16930540702870) (lf 20433627160) (lf 16930540702870) (lf 16930540702870)) (node (lf 111315) (lf 17482160576564) (lf 111315) (lf 111315)) (node (lf 33350345956) (lf 5991532539160588) (lf 33350345956) (lf 33350345956))) (node (node (lf 49621645) (lf 15419383005238) (lf 12942094397482) (lf 49621645)) (node (lf 96432) (lf 12803044304926) (lf 96432) (lf 96432)) (node (lf 59095765) (lf 7895344989902920) (lf 59095765) (lf 59095765)) (node (lf 17557083503806) (lf 8316449893414924) (lf 17557083503806) (lf 17557083503806)))) (node (node (node (lf 18616839) (lf 222127) (lf 11289873106964) (lf 18616839)) (node (lf 14642600485) (lf 7469963909544976) (lf 8317831799152708) (lf 14642600485)) (node (lf 27567950477) (lf 12804940657708) (lf 27567950477) (lf 27567950477)) (node (lf 33481412297) (lf 15972888006676) (lf 33481412297) (lf 33481412297))) (node (node (lf 7189451020506244) (lf 203659) (lf 31720003626) (lf 7189451020506244)) (node (lf 7395894803) (lf 8740312165951504) (lf 7395894803) (lf 7395894803)) (node (lf 30253882057) (lf 14595931543598) (lf 30253882057) (lf 30253882057)) (node (lf 29679213) (lf 8594763239398408) (lf 29679213) (lf 29679213))) (node (node (lf 55913107) (lf 26217572396) (lf 8315765919867940) (lf 55913107)) (node (lf 25416263339) (lf 8950594840072216) (lf 25416263339) (lf 25416263339)) (node (lf 25473621) (lf 33318563892) (lf 25473621) (lf 25473621)) (node (lf 65400551) (lf 27954028556) (lf 65400551) (lf 65400551))) (node (node (lf 5155429569463331854) (lf 17067437518906) (lf 8319477576945706) (lf 5155429569463331854)) (node (lf 8036632798268098) (lf 8949633572697118) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 15491736383696) (lf 17069306343496) (lf 15491736383696) (lf 15491736383696)) (node (lf 203659) (lf 37253134) (lf 203659) (lf 203659)))) (node (node (node (lf 9804452357) (lf 218445) (lf 6908251439390740) (lf 9804452357)) (node (lf 31855040141) (lf 14038120553488) (lf 31855040141) (lf 31855040141)) (node (lf 106063) (lf 7895478670761004) (lf 106063) (lf 106063)) (node (lf 62773995) (lf 15348108648484) (lf 62773995) (lf 62773995))) (node (node (lf 14177456430730) (lf 221567) (lf 31990537266) (lf 14177456430730)) (node (lf 8201201189) (lf 7188490004479000) (lf 8201201189) (lf 8201201189)) (node (lf 43603) (lf 17072526508078) (lf 43603) (lf 43603)) (node (lf 32409244337) (lf 11288262494216) (lf 32409244337) (lf 32409244337))) (node (node (lf 48049811) (lf 27700010030) (lf 8316590553594916) (lf 48049811)) (node (lf 16793237037) (lf 15413596438552) (lf 16793237037) (lf 16793237037)) (node (lf 59093657) (lf 8952248134058038) (lf 59093657) (lf 59093657)) (node (lf 31765049) (lf 11426238319628) (lf 31765049) (lf 31765049))) (node (node (lf 10280715586651140) (lf 16520106008652) (lf 8176266991667248) (lf 10280715586651140)) (node (lf 9816541705) (lf 14177451154462) (lf 9816541705) (lf 9816541705)) (node (lf 118435) (lf 17069843214412) (lf 118435) (lf 118435)) (node (lf 220433) (lf 7329775907523598) (lf 220433) (lf 220433))))) (node (node (node (node (lf 83595) (lf 208165) (lf 7331287736023054) (lf 83595)) (node (lf 31182112904) (lf 17484863044704) (lf 14318905096248) (lf 31182112904)) (node (lf 8177095005538440) (lf 16515789249580) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 61196997) (lf 17483234342996) (lf 61196997) (lf 61196997))) (node (node (lf 71179) (lf 218459) (lf 22323153956) (lf 71179)) (node (lf 14914708015) (lf 12526304652304) (lf 14914708015) (lf 14914708015)) (node (lf 15187877453) (lf 24441808942) (lf 15187877453) (lf 15187877453)) (node (lf 32408705709) (lf 14525089216562) (lf 32408705709) (lf 32408705709))) (node (node (lf 23794621065) (lf 17480957361168) (lf 27968708676) (lf 23794621065)) (node (lf 8470687283) (lf 15413589072920) (lf 8470687283) (lf 8470687283)) (node (lf 8600134121530516) (lf 14045636759604) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 16271074869) (lf 8386818101245960) (lf 16271074869) (lf 16271074869))) (node (node (lf 15482395) (lf 33328787508) (lf 6274935689863210) (lf 15482395)) (node (lf 66944695) (lf 8948671500015646) (lf 66944695) (lf 66944695)) (node (lf 108187) (lf 8459667458015290) (lf 108187) (lf 108187)) (node (lf 32827965) (lf 8315762698642444) (lf 32827965) (lf 32827965)))) (node (node (node (lf 43324037) (lf 210231) (lf 23661142036) (lf 43324037)) (node (lf 6588487205) (lf 7258445358575632) (lf 8387374836385852) (lf 6588487205)) (node (lf 14649955909) (lf 7893829403307052) (lf 14649955909) (lf 14649955909)) (node (lf 8671741968485542) (lf 29967282188) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 10346570253) (lf 209257) (lf 25276479526) (lf 10346570253)) (node (lf 15179471377) (lf 8458287431325712) (lf 15179471377) (lf 15179471377)) (node (lf 15187874321) (lf 17479207775278) (lf 15187874321) (lf 15187874321)) (node (lf 32409245391) (lf 16385220598864) (lf 32409245391) (lf 32409245391))) (node (node (lf 47003283) (lf 13424767036446) (lf 8174478674646052) (lf 47003283)) (node (lf 16255314457) (lf 12527378394136) (lf 16255314457) (lf 16255314457)) (node (lf 111255) (lf 27681397812) (lf 111255) (lf 111255)) (node (lf 33350338772) (lf 6624851241478156) (lf 33350338772) (lf 33350338772))) (node (node (lf 25273378956) (lf 17068650459190) (lf 16240641863722) (lf 25273378956)) (node (lf 102083) (lf 14589757515806) (lf 102083) (lf 102083)) (node (lf 113365) (lf 7895482428857416) (lf 113365) (lf 113365)) (node (lf 33356401) (lf 8316999649232908) (lf 33356401) (lf 33356401)))) (node (node (node (lf 43848327) (lf 204101) (lf 8314801699702804) (lf 43848327)) (node (lf 8199096845) (lf 11839089432592) (lf 8199096845) (lf 8199096845)) (node (lf 31867642573) (lf 7472853885685804) (lf 31867642573) (lf 31867642573)) (node (lf 63296229) (lf 43040292) (lf 63296229) (lf 63296229))) (node (node (lf 10615529999) (lf 221561) (lf 46166064) (lf 10615529999)) (node (lf 15449482771) (lf 8741136799678480) (lf 15449482771) (lf 15449482771)) (node (lf 30253882001) (lf 17482160576558) (lf 30253882001) (lf 30253882001)) (node (lf 29678185) (lf 8313700577454088) (lf 29678185) (lf 29678185))) (node (node (lf 55913093) (lf 15419380383788) (lf 14315683868708) (lf 55913093)) (node (lf 33738290859) (lf 8739763483875352) (lf 33738290859) (lf 33738290859)) (node (lf 25473609) (lf 8738530559816758) (lf 25473609) (lf 25473609)) (node (lf 66973367) (lf 32785885196) (lf 66973367) (lf 66973367))) (node (node (lf 15281266963598) (lf 17480968371258) (lf 6908392636441648) (lf 15281266963598)) (node (lf 8036632797480068) (lf 8739489411272734) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 30257295568) (lf 7895482965728332) (lf 30257295568) (lf 30257295568)) (node (lf 208131) (lf 27954552846) (lf 208131) (lf 208131)))) (node (node (node (lf 9293625257364484) (lf 216399) (lf 12251945788436) (lf 9293625257364484)) (node (lf 25413638797) (lf 17061789064208) (lf 25413638797) (lf 25413638797)) (node (lf 6020121941324106766) (lf 8951009841290284) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 65920747) (lf 29973573668) (lf 65920747) (lf 65920747))) (node (node (lf 2285640201) (lf 21915265040) (lf 51415096) (lf 2285640201)) (node (lf 15717393957) (lf 8736602387921944) (lf 15717393957) (lf 15717393957)) (node (lf 108227) (lf 32244817966) (lf 108227) (lf 108227)) (node (lf 32408707761) (lf 11700579357704) (lf 32408707761) (lf 32408707761))) (node (node (lf 6414433838244998) (lf 33328787502) (lf 8600951750447140) (lf 6414433838244998)) (node (lf 96941) (lf 8953343619162136) (lf 96941) (lf 96941)) (node (lf 8741146621743256) (lf 17066890424374) (lf 8741146621743256) (lf 8741146621743256)) (node (lf 33484826856) (lf 11701116228620) (lf 33484826856) (lf 33484826856))) (node (node (lf 10351220965000198) (lf 14596229081166) (lf 14317562916914) (lf 10351220965000198)) (node (lf 14116229701) (lf 14589768017950) (lf 14116229701) (lf 14116229701)) (node (lf 124611) (lf 8740320487450702) (lf 124611) (lf 124611)) (node (lf 206101) (lf 8174475721856014) (lf 206101) (lf 206101)))))) (node (node (node (node (node (lf 4650039322884967428) (lf 217369) (lf 6626913094231054) (lf 4650039322884967428)) (node (lf 46485157) (lf 17482447125582) (lf 6697973865543730) (lf 46485157)) (node (lf 5912387943877872648) (lf 8742238190362654) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 28627557) (lf 16520355831886) (lf 28627557) (lf 28627557))) (node (node (lf 40178311) (lf 214357) (lf 12939141607444) (lf 40178311)) (node (lf 8316454742348940) (lf 14038120556560) (lf 8316454742348940) (lf 8316454742348940)) (node (lf 32132931271) (lf 8951422158153772) (lf 32132931271) (lf 32132931271)) (node (lf 8812479994762410) (lf 16246159497252) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 10884489743) (lf 13770105589776) (lf 25550683196) (lf 10884489743)) (node (lf 7664323093) (lf 6556133374842904) (lf 7664323093) (lf 7664323093)) (node (lf 15725791765) (lf 14592978742324) (lf 15725791765) (lf 15725791765)) (node (lf 16593398636720) (lf 6908387267732488) (lf 16593398636720) (lf 16593398636720))) (node (node (lf 9857679021583380) (lf 34142485550) (lf 6626916315456550) (lf 9857679021583380)) (node (lf 8471207455) (lf 11840970053662) (lf 8471207455) (lf 8471207455)) (node (lf 42571) (lf 7473130642643002) (lf 42571) (lf 42571)) (node (lf 128635) (lf 8385581687526412) (lf 128635) (lf 128635)))) (node (node (node (lf 68101) (lf 208167) (lf 8175850111400974) (lf 68101)) (node (lf 6320051723) (lf 17487010528368) (lf 16243326221368) (lf 6320051723)) (node (lf 20748875) (lf 14041878652972) (lf 20748875) (lf 20748875)) (node (lf 64342725) (lf 8953903038656608) (lf 64342725) (lf 64342725))) (node (node (lf 40704651) (lf 215393) (lf 25275955236) (lf 40704651)) (node (lf 8468059663) (lf 12801182561296) (lf 8468059663) (lf 8468059663)) (node (lf 15192072783) (lf 28476205102) (lf 15192072783) (lf 15192072783)) (node (lf 16317982808236) (lf 28369254456) (lf 16317982808236) (lf 16317982808236))) (node (node (lf 14313150027912) (lf 13425302336536) (lf 31998401616) (lf 14313150027912)) (node (lf 5588619561984091158) (lf 12802238998552) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 45591) (lf 17481623703604) (lf 45591) (lf 45591)) (node (lf 6705727369736931380) (lf 5991120222297100) (lf 6705727369736931380) (lf 6705727369736931380))) (node (node (lf 41760403) (lf 34142485556) (lf 12254898578474) (lf 41760403)) (node (lf 17480431529118) (lf 14589757512734) (lf 17480431529118) (lf 17480431529118)) (node (lf 113245) (lf 16517671477306) (lf 113245) (lf 113245)) (node (lf 130687) (lf 15961736376332) (lf 130687) (lf 130687)))) (node (node (node (lf 43330181) (lf 205113) (lf 27956125716) (lf 43330181)) (node (lf 6051088909) (lf 10464720334864) (lf 8389848737566780) (lf 6051088909)) (node (lf 5984586550283113540) (lf 7049679344792620) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 12674635349150820) (lf 16247763818508) (lf 12674635349150820) (lf 12674635349150820))) (node (node (lf 38083205) (lf 209263) (lf 23935345706) (lf 38083205)) (node (lf 32392960657) (lf 7895474912664592) (lf 32392960657) (lf 32392960657)) (node (lf 32401366733) (lf 17479744648238) (lf 32401366733) (lf 32401366733)) (node (lf 8953355324476622) (lf 9638995040264) (lf 8953355324476622) (lf 8953355324476622))) (node (node (lf 11422411283) (lf 14594742986782) (lf 12116654317604) (lf 11422411283)) (node (lf 5658706694147429402) (lf 8738526533284888) (lf 5658706694147429402) (lf 5658706694147429402)) (node (lf 126687) (lf 16522768597044) (lf 126687) (lf 126687)) (node (lf 31780407) (lf 22048425996) (lf 31780407) (lf 31780407))) (node (node (lf 29577259148) (lf 14044994508858) (lf 8175716430542890) (lf 29577259148)) (node (lf 5840188786643076100) (lf 17475986548766) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 48671) (lf 8458844703336520) (lf 48671) (lf 48671)) (node (lf 32830065) (lf 8601223407130636) (lf 32830065) (lf 32830065)))) (node (node (node (lf 43855495) (lf 213321) (lf 6626364143719444) (lf 43855495)) (node (lf 23801976461) (lf 7470925982226448) (lf 23801976461) (lf 23801976461)) (node (lf 31867640461) (lf 8950597524426796) (lf 31867640461) (lf 31867640461)) (node (lf 65397481) (lf 58548272) (lf 65397481) (lf 65397481))) (node (node (lf 27821153927) (lf 213919) (lf 31721576496) (lf 27821153927)) (node (lf 16654588003474) (lf 8953342545420304) (lf 16654588003474) (lf 16654588003474)) (node (lf 32405562001) (lf 27681397806) (lf 32405562001) (lf 32405562001)) (node (lf 29676113) (lf 35680264) (lf 29676113) (lf 29676113))) (node (node (lf 14433815) (lf 23128242220) (lf 6697971986495524) (lf 14433815)) (node (lf 8809175004832938) (lf 8739900922829848) (lf 8809175004832938) (lf 8809175004832938)) (node (lf 31765017) (lf 8739767510407222) (lf 31765017) (lf 31765017)) (node (lf 31780457) (lf 6625950753114124) (lf 31780457) (lf 31780457))) (node (node (lf 22051) (lf 17069324955720) (lf 15966568214576) (lf 22051)) (node (lf 54366919) (lf 8458289310373918) (lf 54366919) (lf 54366919)) (node (lf 120549) (lf 8740320219015244) (lf 120549) (lf 120549)) (node (lf 206089) (lf 5992632319232014) (lf 206089) (lf 206089))))) (node (node (node (node (lf 83589) (lf 215327) (lf 13488094212110) (lf 83589)) (node (lf 61165193) (lf 28505339988) (lf 7331842323679282) (lf 61165193)) (node (lf 29180138181) (lf 8953894180286494) (lf 29180138181) (lf 29180138181)) (node (lf 30726757) (lf 17482429036622) (lf 30726757) (lf 30726757))) (node (node (lf 40178309) (lf 210263) (lf 6909076073117716) (lf 40178309)) (node (lf 8468586027) (lf 16512031156240) (lf 8468586027) (lf 8468586027)) (node (lf 7825252091006094) (lf 8952246791880748) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 16806894125) (lf 14525086070822) (lf 16806894125) (lf 16806894125))) (node (node (lf 9575653213215756) (lf 15419373043728) (lf 31724722236) (lf 9575653213215756)) (node (lf 15719492133) (lf 7893139524179992) (lf 15719492133) (lf 15719492133)) (node (lf 6128982939130169364) (lf 13768878748724) (lf 6128982939130169364) (lf 6128982939130169364)) (node (lf 64875251) (lf 12937530994696) (lf 64875251) (lf 64875251))) (node (node (lf 20574709896) (lf 27431573556) (lf 6697972254930982) (lf 20574709896)) (node (lf 17062194735) (lf 7189452882466846) (lf 17062194735) (lf 17062194735)) (node (lf 63003) (lf 8950874281383994) (lf 63003) (lf 63003)) (node (lf 66975475) (lf 6626775386841100) (lf 66975475) (lf 66975475)))) (node (node (node (lf 18092549) (lf 216367) (lf 8388193296097294) (lf 18092549)) (node (lf 31590274699) (lf 34142485628) (lf 16248963387448) (lf 31590274699)) (node (lf 61709003) (lf 23117981740) (lf 61709003) (lf 61709003)) (node (lf 27577895) (lf 17486992439408) (lf 27577895) (lf 27577895))) (node (node (lf 44899979) (lf 221537) (lf 31181557796) (lf 44899979)) (node (lf 14914706983) (lf 7895062595801104) (lf 14914706983) (lf 14914706983)) (node (lf 15187876425) (lf 32532526) (lf 15187876425) (lf 15187876425)) (node (lf 17075330607) (lf 32804497464) (lf 17075330607) (lf 17075330607))) (node (node (lf 75283) (lf 26212366360) (lf 6626091413294116) (lf 75283)) (node (lf 16930540709030) (lf 15413589075992) (lf 16930540709030) (lf 16930540709030)) (node (lf 36375) (lf 16520084232244) (lf 36375) (lf 36375)) (node (lf 33484564181) (lf 8594763776269324) (lf 33484564181) (lf 33484564181))) (node (node (lf 40708749) (lf 14182432414774) (lf 8175029235770410) (lf 40708749)) (node (lf 97468) (lf 21238930462) (lf 97468) (lf 97468)) (node (lf 24422989) (lf 17479744682042) (lf 24422989) (lf 24422989)) (node (lf 34290392767) (lf 6909074999375884) (lf 34290392767) (lf 34290392767)))) (node (node (node (lf 3936775) (lf 217403) (lf 5992633124538388) (lf 3936775)) (node (lf 14641550861) (lf 7047751441333264) (lf 8387375104821310) (lf 14641550861)) (node (lf 5984586550283110412) (lf 7894104281216044) (lf 5984586550283110412) (lf 5984586550283110412)) (node (lf 12674635349149768) (lf 14521860114452) (lf 12674635349149768) (lf 12674635349149768))) (node (node (lf 45423237) (lf 205173) (lf 26351274026) (lf 45423237)) (node (lf 63267473) (lf 8951006083193872) (lf 63267473) (lf 63267473)) (node (lf 32405562063) (lf 17069305270318) (lf 32405562063) (lf 32405562063)) (node (lf 17487022116046) (lf 6624438387743752) (lf 17487022116046) (lf 17487022116046))) (node (node (lf 9716666117399556) (lf 21918971934) (lf 12254093272100) (lf 9716666117399556)) (node (lf 25685227187) (lf 8458013627158552) (lf 25685227187) (lf 25685227187)) (node (lf 126615) (lf 17074673999924) (lf 126615) (lf 126615)) (node (lf 31247927) (lf 36728844) (lf 31247927) (lf 31247927))) (node (node (lf 10069198377858070) (lf 15419384053818) (lf 8175853869497386) (lf 10069198377858070)) (node (lf 28641168005) (lf 7894102402167838) (lf 28641168005) (lf 28641168005)) (node (lf 114335) (lf 8742243827507272) (lf 114335) (lf 114335)) (node (lf 197891) (lf 22854259726) (lf 197891) (lf 197891)))) (node (node (node (lf 3359904263) (lf 212301) (lf 8596688995374100) (lf 3359904263)) (node (lf 31855040165) (lf 11839109879824) (lf 31855040165) (lf 31855040165)) (node (lf 8318658068976780) (lf 14041891248172) (lf 8318658068976780) (lf 8318658068976780)) (node (lf 29153899) (lf 64077428) (lf 29153899) (lf 29153899))) (node (node (lf 10877042234502) (lf 215423) (lf 25279625266) (lf 10877042234502)) (node (lf 7664330277) (lf 6062590089247768) (lf 7664330277) (lf 7664330277)) (node (lf 8459670569719952) (lf 28486707246) (lf 8459670569719952) (lf 8459670569719952)) (node (lf 32409246417) (lf 31174217736) (lf 32409246417) (lf 32409246417))) (node (node (lf 40185479) (lf 26221245486) (lf 8316453114640420) (lf 40185479)) (node (lf 96829) (lf 14588962711576) (lf 96829) (lf 96829)) (node (lf 56994457) (lf 8459666921144374) (lf 56994457) (lf 56994457)) (node (lf 31779385) (lf 8314800625960972) (lf 31779385) (lf 31779385))) (node (node (lf 87715) (lf 14595952257100) (lf 8316454725253168) (lf 87715)) (node (lf 8106588688450694) (lf 7473264323501086) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 120551) (lf 8742244364378188) (lf 120551) (lf 120551)) (node (lf 211217) (lf 8314800894396430) (lf 211217) (lf 211217))))) (node (node (node (node (lf 83591) (lf 199973) (lf 16786641678350) (lf 83591)) (node (lf 61170313) (lf 17072546181216) (lf 8319478650687538) (lf 61170313)) (node (lf 31329723081) (lf 14179318127660) (lf 31329723081) (lf 31329723081)) (node (lf 30722597) (lf 8953351672225876) (lf 30722597) (lf 30722597))) (node (node (lf 52765321) (lf 221527) (lf 8317825356701716) (lf 52765321)) (node (lf 6589009423) (lf 7471613176998928) (lf 6589009423) (lf 6589009423)) (node (lf 107089) (lf 17065548247084) (lf 107089) (lf 107089)) (node (lf 6561611630829422668) (lf 29976719408) (lf 6561611630829422668) (lf 6561611630829422668))) (node (node (lf 23794622093) (lf 17068640497680) (lf 31725246526) (lf 23794622093)) (node (lf 5552520258781471764) (lf 8948670694709272) (lf 5552520258781471764) (lf 5552520258781471764)) (node (lf 32939281045) (lf 17067426214964) (lf 32939281045) (lf 32939281045)) (node (lf 65922739) (lf 7331286930716680) (lf 65922739) (lf 65922739))) (node (node (lf 29031214216) (lf 30115938356) (lf 8386822127777830) (lf 29031214216)) (node (lf 50165407) (lf 8456090287101982) (lf 50165407) (lf 50165407)) (node (lf 128733) (lf 8740317803096122) (lf 128733) (lf 128733)) (node (lf 65918651) (lf 6626912825795596) (lf 65918651) (lf 65918651)))) (node (node (node (lf 18106885) (lf 214325) (lf 22050523156) (lf 18106885)) (node (lf 8245948021818506) (lf 6554757911556112) (lf 8386962519522364) (lf 8245948021818506)) (node (lf 61707915) (lf 7190141956287532) (lf 61707915) (lf 61707915)) (node (lf 62770887) (lf 15344344246284) (lf 62770887) (lf 62770887))) (node (node (lf 7118946179815563) (lf 199017) (lf 22860551206) (lf 7118946179815563)) (node (lf 6589012497) (lf 8950593766330384) (lf 6589012497) (lf 6589012497)) (node (lf 15187876369) (lf 16517131430958) (lf 15187876369) (lf 15187876369)) (node (lf 6597710796861000750) (lf 16383604743228) (lf 6597710796861000750) (lf 6597710796861000750))) (node (node (lf 40708755) (lf 26213899294) (lf 6626366291203108) (lf 40708755)) (node (lf 7664855577) (lf 7190139271932952) (lf 7664855577) (lf 7664855577)) (node (lf 114393) (lf 15420836846644) (lf 114393) (lf 114393)) (node (lf 33350345940) (lf 6202638773266444) (lf 33350345940) (lf 33350345940))) (node (node (lf 58010253) (lf 16517144830006) (lf 13079533875242) (lf 58010253)) (node (lf 35395) (lf 13765120649246) (lf 35395) (lf 35395)) (node (lf 59095757) (lf 8458294947518536) (lf 59095757) (lf 59095757)) (node (lf 17556546632894) (lf 8386818638116876) (lf 17556546632894) (lf 17556546632894)))) (node (node (node (lf 10231303) (lf 198981) (lf 6625951826855956) (lf 10231303)) (node (lf 8200149517) (lf 8455126335372304) (lf 8319481066606660) (lf 8200149517)) (node (lf 31863445133) (lf 8949635451745324) (lf 31863445133) (lf 31863445133)) (node (lf 65393383) (lf 16247765915668) (lf 65393383) (lf 65393383))) (node (node (lf 73231) (lf 211321) (lf 31988440106) (lf 73231)) (node (lf 15449483827) (lf 14587888969744) (lf 15449483827) (lf 15449483827)) (node (lf 32401365705) (lf 16520084232238) (lf 32401365705) (lf 32401365705)) (node (lf 29679209) (lf 19899885576) (lf 29679209) (lf 29679209))) (node (node (lf 40184453) (lf 14044990838828) (lf 8386134664569892) (lf 40184453)) (node (lf 25416263323) (lf 7262019845134360) (lf 25416263323) (lf 25416263323)) (node (lf 23374409) (lf 17488066179124) (lf 23374409) (lf 23374409)) (node (lf 65400503) (lf 31175266316) (lf 65400503) (lf 65400503))) (node (node (lf 25677344399) (lf 17068651507770) (lf 8600952555753514) (lf 25677344399)) (node (lf 7473132551373956) (lf 7261745772531742) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 15491736383696) (lf 8953899817431112) (lf 15491736383696) (lf 15491736383696)) (node (lf 205711) (lf 25270188046) (lf 205711) (lf 205711)))) (node (node (node (lf 9804456457) (lf 210255) (lf 8174888844025876) (lf 9804456457)) (node (lf 25413638821) (lf 14587878464528) (lf 25413638821) (lf 25413638821)) (node (lf 10892383759) (lf 8458428628376620) (lf 10892383759) (lf 10892383759)) (node (lf 65919723) (lf 14523743364132) (lf 65919723) (lf 65919723))) (node (node (lf 14177456430726) (lf 13420736819216) (lf 32795846706) (lf 14177456430726)) (node (lf 8201201173) (lf 7258858749180952) (lf 8201201173) (lf 8201201173)) (node (lf 58963) (lf 30097326126) (lf 58963) (lf 58963)) (node (lf 32409232049) (lf 6625950216243208) (lf 32409232049) (lf 32409232049))) (node (node (lf 41758343) (lf 30107549742) (lf 8317827504185380) (lf 41758343)) (node (lf 16793233965) (lf 8952244107526168) (lf 16793233965) (lf 16793233965)) (node (lf 65385161) (lf 8742241411588150) (lf 65385161) (lf 65385161)) (node (lf 6777679273082794040) (lf 6626088192068620) (lf 6777679273082794040) (lf 6777679273082794040))) (node (node (lf 15691169481860) (lf 17069861826636) (lf 8598479459878960) (lf 15691169481860)) (node (lf 14112034313) (lf 8951007962242078) (lf 14112034313) (lf 14112034313)) (node (lf 124651) (lf 8953900354302028) (lf 124651) (lf 124651)) (node (lf 210195) (lf 8314938333350926) (lf 210195) (lf 210195))))) (node (node (node (node (lf 99979) (lf 197927) (lf 8175712672446478) (lf 99979)) (node (lf 31184735368) (lf 17074693664880) (lf 15968178829368) (lf 31184735368)) (node (lf 8177644761352328) (lf 17065547160620) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 61196965) (lf 8742247048732768) (lf 61196965) (lf 61196965))) (node (node (lf 3938827) (lf 221531) (lf 22860026916) (lf 3938827)) (node (lf 14911036943) (lf 7049675586696208) (lf 14911036943) (lf 14911036943)) (node (lf 10892384785) (lf 24979728430) (lf 10892384785) (lf 10892384785)) (node (lf 16524545476812) (lf 15352407302194) (lf 16524545476812) (lf 16524545476812))) (node (node (lf 28089588361) (lf 13421544225816) (lf 31189946436) (lf 28089588361)) (node (lf 7664854567) (lf 16513104895000) (lf 7664854567) (lf 7664854567)) (node (lf 8599858840176788) (lf 15420031537204) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 16808995413) (lf 8598474091169800) (lf 16808995413) (lf 16808995413))) (node (node (lf 81563) (lf 33337176116) (lf 12117459623978) (lf 81563)) (node (lf 66944671) (lf 21220056094) (lf 66944671) (lf 66944671)) (node (lf 128715) (lf 8741142436823098) (lf 128715) (lf 128715)) (node (lf 32823901) (lf 8597237677450252) (lf 32823901) (lf 32823901)))) (node (node (node (lf 51712645) (lf 213303) (lf 23929578516) (lf 51712645)) (node (lf 8200149547) (lf 7469551592681488) (lf 8177093236006972) (lf 8200149547)) (node (lf 14651005509) (lf 8456779360922668) (lf 14651005509) (lf 14651005509)) (node (lf 119401) (lf 15349712975884) (lf 119401) (lf 119401))) (node (node (lf 9434636550935556) (lf 203117) (lf 31718955046) (lf 9434636550935556)) (node (lf 90797) (lf 8739762410133520) (lf 90797) (lf 90797)) (node (lf 15192072721) (lf 15418152481838) (lf 15192072721) (lf 15192072721)) (node (lf 34288819943) (lf 16799286225004) (lf 34288819943) (lf 34288819943))) (node (node (lf 7400970914441363) (lf 13425303909406) (lf 8315216164049956) (lf 7400970914441363)) (node (lf 21448141334552) (lf 7049676660438040) (lf 21448141334552) (lf 21448141334552)) (node (lf 108231) (lf 16521157978164) (lf 108231) (lf 108231)) (node (lf 126583) (lf 6906326220285964) (lf 126583) (lf 126583))) (node (node (lf 29568346252) (lf 24470419510) (lf 16790399774762) (lf 29568346252)) (node (lf 104131) (lf 15414394382366) (lf 104131) (lf 104131)) (node (lf 113357) (lf 8458432386473032) (lf 113357) (lf 113357)) (node (lf 33356385) (lf 8598474628040716) (lf 33356385) (lf 33356385)))) (node (node (node (lf 52236935) (lf 206149) (lf 8596276678510612) (lf 52236935)) (node (lf 14645746213) (lf 6415394811697168) (lf 14645746213) (lf 14645746213)) (node (lf 29717011085) (lf 7895066353897516) (lf 29717011085) (lf 29717011085)) (node (lf 33481411273) (lf 58542116) (lf 33481411273) (lf 33481411273))) (node (node (lf 10615537167) (lf 199555) (lf 25279100976) (lf 10615537167)) (node (lf 5516420680164066322) (lf 15412522696720) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 32401365649) (lf 14596199980078) (lf 32401365649) (lf 32401365649)) (node (lf 15195230801) (lf 22047377416) (lf 15195230801) (lf 15195230801))) (node (node (lf 14588969297028) (lf 16515802652716) (lf 15964957601828) (lf 14588969297028)) (node (lf 25684698795) (lf 14039206893592) (lf 25684698795) (lf 25684698795)) (node (lf 31769177) (lf 8949636793922614) (lf 31769177) (lf 31769177)) (node (lf 64868023) (lf 5992632050796556) (lf 64868023) (lf 64868023))) (node (node (lf 15281266961550) (lf 14045667956808) (lf 8175030041076784) (lf 15281266961550)) (node (lf 101959) (lf 13765134290974) (lf 101959) (lf 101959)) (node (lf 52837) (lf 8458432923343948) (lf 52837) (lf 52837)) (node (lf 209815) (lf 31712663566) (lf 209815) (lf 209815)))) (node (node (node (lf 9293625259201030) (lf 221519) (lf 6697282644239380) (lf 9293625259201030)) (node (lf 31856089741) (lf 19359882256) (lf 31856089741) (lf 31856089741)) (node (lf 6020685853485732878) (lf 7895890987624492) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 62772939) (lf 14525085546532) (lf 62772939) (lf 62772939))) (node (node (lf 6581132813) (lf 26210232336) (lf 60870712) (lf 6581132813)) (node (lf 15717393941) (lf 10878110940184) (lf 15717393941) (lf 15717393941)) (node (lf 124627) (lf 17486992433198) (lf 124627) (lf 124627)) (node (lf 32407659185) (lf 6626362533106696) (lf 32407659185) (lf 32407659185))) (node (node (lf 78361) (lf 33337176110) (lf 8601226628356132) (lf 78361)) (node (lf 97855) (lf 17062863892504) (lf 97855) (lf 97855)) (node (lf 48733) (lf 8953897401511990) (lf 48733) (lf 48733)) (node (lf 33484826840) (lf 6626363069977612) (lf 33484826840) (lf 33484826840))) (node (node (lf 10351222038742022) (lf 15420862808142) (lf 15966836650034) (lf 10351222038742022)) (node (lf 14112033289) (lf 8459663699918878) (lf 14112033289) (lf 14112033289)) (node (lf 124579) (lf 14596210468942) (lf 124579) (lf 124579)) (node (lf 208149) (lf 8315213211259918) (lf 208149) (lf 208149)))))) (node (node (node (node (node (lf 69253) (lf 220441) (lf 8175025477673998) (lf 69253)) (node (lf 43862665) (lf 15421668114516) (lf 8386823738390578) (lf 43862665)) (node (lf 5912387943877871624) (lf 16513913380894) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 30724709) (lf 8953350866919502) (lf 30724709) (lf 30724709))) (node (node (lf 27017941639) (lf 217429) (lf 14313536385044) (lf 27017941639)) (node (lf 8316454338906252) (lf 14175560034320) (lf 8316454338906252) (lf 8316454338906252)) (node (lf 32132931215) (lf 8459665578967084) (lf 32132931215) (lf 32132931215)) (node (lf 121453) (lf 16247770109988) (lf 121453) (lf 121453))) (node (node (lf 6581131785) (lf 14182422453264) (lf 26355992636) (lf 6581131785)) (node (lf 15718443557) (lf 7048714587756568) (lf 15718443557) (lf 15718443557)) (node (lf 6128983214411523140) (lf 15417615608884) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 16593130201264) (lf 8175024672367624) (lf 16593130201264) (lf 16593130201264))) (node (node (lf 5047131659050690568) (lf 24470383668) (lf 8315766188303398) (lf 5047131659050690568)) (node (lf 17062196783) (lf 6415396690745374) (lf 17062196783) (lf 17062196783)) (node (lf 42523) (lf 8458293068470330) (lf 42523) (lf 42523)) (node (lf 33356411) (lf 8596687921632268) (lf 33356411) (lf 33356411)))) (node (node (node (lf 3412485) (lf 197931) (lf 8386956345506830) (lf 3412485)) (node (lf 14373640747) (lf 33337178232) (lf 16380765699128) (lf 14373640747)) (node (lf 28089931) (lf 15416273430572) (lf 28089931) (lf 28089931)) (node (lf 64342693) (lf 17484844955744) (lf 64342693) (lf 64342693))) (node (node (lf 44898955) (lf 217441) (lf 25544391716) (lf 44898955)) (node (lf 14914706987) (lf 7191375148781584) (lf 14914706987) (lf 14914706987)) (node (lf 13040393745) (lf 30089963566) (lf 13040393745) (lf 13040393745)) (node (lf 16524543891628) (lf 29980392504) (lf 16524543891628) (lf 16524543891628))) (node (node (lf 14317311564940) (lf 14182424550424) (lf 31736256616) (lf 14317311564940)) (node (lf 5588619561984085014) (lf 13764315342872) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 42567) (lf 14183613110324) (lf 42567) (lf 42567)) (node (lf 6705586425683814452) (lf 9776970865676) (lf 6705586425683814452) (lf 6705586425683814452))) (node (node (lf 41760395) (lf 13425310200886) (lf 6626916852327466) (lf 41760395)) (node (lf 50166449) (lf 15414394379294) (lf 50166449) (lf 50166449)) (node (lf 25475669) (lf 8953348182564922) (lf 25475669) (lf 25475669)) (node (lf 33349183) (lf 16236615331852) (lf 33349183) (lf 33349183)))) (node (node (node (lf 51718789) (lf 210235) (lf 31177363476) (lf 51718789)) (node (lf 14641550885) (lf 8947295231422480) (lf 8600954971672636) (lf 14641550885)) (node (lf 5984022775292528652) (lf 7190416834196524) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 12674084653025352) (lf 58530830) (lf 12674084653025352) (lf 12674084653025352))) (node (node (lf 45425293) (lf 216433) (lf 44593194) (lf 45425293)) (node (lf 90769) (lf 8458424870280208) (lf 90769) (lf 90769)) (node (lf 28105874065) (lf 14183076237358) (lf 28105874065) (lf 28105874065)) (node (lf 17487022118118) (lf 6624300948789256) (lf 17487022118118) (lf 17487022118118))) (node (node (lf 11422413333) (lf 15419376713758) (lf 6626778608066596) (lf 11422413333)) (node (lf 5660817894048293930) (lf 12802256303128) (lf 5660817894048293930) (lf 5660817894048293930)) (node (lf 114327) (lf 17072526508084) (lf 114327) (lf 114327)) (node (lf 33353331) (lf 22316862476) (lf 33353331) (lf 33353331))) (node (node (lf 81439) (lf 14182433463354) (lf 8316453919946794) (lf 81439)) (node (lf 5840189336398889988) (lf 6556821374921758) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 115423) (lf 8740319682144328) (lf 115423) (lf 115423)) (node (lf 32830049) (lf 8313701382760462) (lf 32830049) (lf 32830049)))) (node (node (node (lf 52252295) (lf 214345) (lf 6907839122527252) (lf 52252295)) (node (lf 31856089771) (lf 7893138450438160) (lf 31856089771) (lf 31856089771)) (node (lf 8318658068976836) (lf 7262022529488940) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 63296201) (lf 114232) (lf 63296201) (lf 63296201))) (node (node (lf 27824824975) (lf 215421) (lf 31990012976) (lf 27824824975)) (node (lf 16655124874386) (lf 17061790150672) (lf 16655124874386) (lf 16655124874386)) (node (lf 8459670569720008) (lf 17482429013038) (lf 8459670569720008) (lf 8459670569720008)) (node (lf 29676081) (lf 25268615176) (lf 29676081) (lf 29676081))) (node (node (lf 14429703) (lf 26217609260) (lf 6909078220601380) (lf 14429703)) (node (lf 8809175004832922) (lf 14176645848088) (lf 8809175004832922) (lf 8809175004832922)) (node (lf 59093717) (lf 8950873744513078) (lf 59093717) (lf 59093717)) (node (lf 31780409) (lf 6696319497816076) (lf 31780409) (lf 31780409))) (node (node (lf 26147) (lf 26894727240) (lf 16241447170096) (lf 26147)) (node (lf 52792967) (lf 8739764289181726) (lf 52792967) (lf 52792967)) (node (lf 124645) (lf 14595942033484) (lf 124645) (lf 124645)) (node (lf 208137) (lf 6203738553337870) (lf 208137) (lf 208137))))) (node (node (node (node (lf 99973) (lf 217375) (lf 14312731078670) (lf 99973)) (node (lf 46484105) (lf 17483252431956) (lf 8176267260102706) (lf 46484105)) (node (lf 31327621829) (lf 17475986585630) (lf 31327621829) (lf 31327621829)) (node (lf 28625477) (lf 8459670947676244) (lf 28625477) (lf 28625477))) (node (node (lf 52761221) (lf 213335) (lf 8597925945964564) (lf 52761221)) (node (lf 6589011471) (lf 17061789067280) (lf 6589011471) (lf 6589011471)) (node (lf 8389164252632206) (lf 8742240069410860) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 15195216429) (lf 15352405205034) (lf 15195216429) (lf 15195216429))) (node (node (lf 9575653213215752) (lf 16512031147536) (lf 31993158716) (lf 9575653213215752)) (node (lf 15719492117) (lf 8456089481795608) (lf 15719492117) (lf 15719492117)) (node (lf 32940337861) (lf 14181197182004) (lf 32940337861) (lf 32940337861)) (node (lf 65923827) (lf 16236078460936) (lf 65923827) (lf 65923827))) (node (node (lf 14863981684872) (lf 27700010036) (lf 7331290957248550) (lf 14863981684872)) (node (lf 17062194719) (lf 7259821627168798) (lf 17062194719) (lf 17062194719)) (node (lf 6237280849675981850) (lf 8458430507424826) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 66975467) (lf 8315625259687948) (lf 66975467) (lf 66975467)))) (node (node (node (lf 5511685) (lf 220463) (lf 8319473818849294) (lf 5511685)) (node (lf 12804953031818) (lf 5569595485728784) (lf 16799258171448) (lf 12804953031818)) (node (lf 53843595) (lf 17477865596972) (lf 53843595) (lf 53843595)) (node (lf 29150759) (lf 17488066181240) (lf 29150759) (lf 29150759))) (node (node (lf 53288587) (lf 197987) (lf 31718430756) (lf 53288587)) (node (lf 14910508559) (lf 8458012553416720) (lf 14910508559) (lf 14910508559)) (node (lf 10891858449) (lf 34124359726) (lf 10891858449) (lf 10891858449)) (node (lf 15195741743) (lf 32807643192) (lf 15195741743) (lf 15195741743))) (node (node (lf 13380115) (lf 17480959458328) (lf 6204153822991396) (lf 13380115)) (node (lf 16930540709014) (lf 16513104898072) (lf 16930540709014) (lf 16930540709014)) (node (lf 60951) (lf 17069842143284) (lf 60951) (lf 60951)) (node (lf 33484557013) (lf 19900934156) (lf 33484557013) (lf 33484557013))) (node (node (lf 49624725) (lf 14594749278262) (lf 8315766725174314) (lf 49624725)) (node (lf 49903792) (lf 17475986545694) (lf 49903792) (lf 49903792)) (node (lf 32815701) (lf 7262026287585352) (lf 32815701) (lf 32815701)) (node (lf 17557085609182) (lf 7331287467587596) (lf 17557085609182) (lf 17557085609182)))) (node (node (node (lf 6033927) (lf 219451) (lf 6203739358644244) (lf 6033927)) (node (lf 8200149541) (lf 7188488930737168) (lf 8390123883911230) (lf 8200149541)) (node (lf 31864494795) (lf 8457054238831660) (lf 31864494795) (lf 31864494795)) (node (lf 33483510503) (lf 15346493835284) (lf 33483510503) (lf 33483510503))) (node (node (lf 53811845) (lf 207221) (lf 27961892906) (lf 53811845)) (node (lf 91699) (lf 7895887229528080) (lf 91699) (lf 91699)) (node (lf 30253883025) (lf 26876088366) (lf 30253883025) (lf 30253883025)) (node (lf 17486886587598) (lf 6694807132445704) (lf 17486886587598) (lf 17486886587598))) (node (node (lf 9716666118187524) (lf 26213939230) (lf 6697284791723044) (lf 9716666118187524)) (node (lf 25685227179) (lf 8739488605966360) (lf 25685227179) (lf 25685227179)) (node (lf 8670640303869078) (lf 32244817972) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 65400563) (lf 25269663756) (lf 65400563) (lf 65400563))) (node (node (lf 10069198377858062) (lf 16517681700922) (lf 8316591358901290) (lf 10069198377858062)) (node (lf 30791801541) (lf 8457052359783454) (lf 30791801541) (lf 30791801541)) (node (lf 115297) (lf 16519550525512) (lf 115297) (lf 115297)) (node (lf 199555) (lf 23659569166) (lf 199555) (lf 199555)))) (node (node (node (lf 9802355207) (lf 215373) (lf 6274932737073172) (lf 9802355207)) (node (lf 25412589197) (lf 8948669620967440) (lf 25412589197) (lf 25412589197)) (node (lf 8318657665534092) (lf 8950872402335788) (lf 8318657665534092) (lf 8318657665534092)) (node (lf 28628523) (lf 14522669618212) (lf 28628523) (lf 28628523))) (node (node (lf 7258857692533894) (lf 217471) (lf 25548061746) (lf 7258857692533894)) (node (lf 7664330261) (lf 10878092065816) (lf 7664330261) (lf 7664330261)) (node (lf 8459670569717904) (lf 17483234322478) (lf 8459670569717904) (lf 8459670569717904)) (node (lf 32409246385) (lf 31711090696) (lf 32409246385) (lf 32409246385))) (node (node (lf 48050839) (lf 26894700590) (lf 8386821859342372) (lf 48050839)) (node (lf 8202775085) (lf 8459662894612504) (lf 8202775085) (lf 8202775085)) (node (lf 59093705) (lf 8741141899952182) (lf 59093705) (lf 59093705)) (node (lf 16271069753) (lf 8385169370662924) (lf 16271069753) (lf 16271069753))) (node (node (lf 91811) (lf 14595960645708) (lf 8386823469955120) (lf 91811)) (node (lf 102985) (lf 7895476791712798) (lf 102985) (lf 102985)) (node (lf 124647) (lf 16520087396428) (lf 124647) (lf 124647)) (node (lf 215313) (lf 5992769758186510) (lf 215313) (lf 215313))))) (node (node (node (node (lf 99975) (lf 204069) (lf 6697969033705486) (lf 99975)) (node (lf 23665920136) (lf 30107564128) (lf 8600953629495346) (lf 23665920136)) (node (lf 8177645701663940) (lf 14591636560940) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 62247653) (lf 17070916956244) (lf 62247653) (lf 62247653))) (node (node (lf 52769417) (lf 210267) (lf 8319474624155668) (lf 52769417)) (node (lf 14911036967) (lf 8456775602826256) (lf 14911036967) (lf 14911036967)) (node (lf 10892384841) (lf 8953896059334700) (lf 10892384841) (lf 10892384841)) (node (lf 32408721101) (lf 28366630962) (lf 32408721101) (lf 32408721101))) (node (node (lf 28089589385) (lf 21915301904) (lf 31993683006) (lf 28089589385)) (node (lf 5552520258781464596) (lf 20414749720) (lf 5552520258781464596) (lf 5552520258781464596)) (node (lf 8600134121530564) (lf 24997033012) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 8813030826419378) (lf 8175711867140104) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 29031213192) (lf 32255041588) (lf 8388196517322790) (lf 29031213192)) (node (lf 66944699) (lf 8737565265909790) (lf 66944699) (lf 66944699)) (node (lf 113307) (lf 14593526114362) (lf 113307) (lf 113307)) (node (lf 17488499299514) (lf 6908387804603404) (lf 17488499299514) (lf 17488499299514)))) (node (node (node (lf 37032581) (lf 219445) (lf 22318959636) (lf 37032581)) (node (lf 16105366963338) (lf 7047339124469776) (lf 7331843665856572) (lf 16105366963338)) (node (lf 8247326714725514) (lf 7260510700989484) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 62770855) (lf 14521858017292) (lf 62770855) (lf 62770855))) (node (node (lf 72205) (lf 201065) (lf 23665860646) (lf 72205)) (node (lf 15179472429) (lf 7262018771392528) (lf 15179472429) (lf 15179472429)) (node (lf 15192072777) (lf 17066889341998) (lf 15192072777) (lf 15192072777)) (node (lf 6597218146260130862) (lf 16385215355964) (lf 6597218146260130862) (lf 6597218146260130862))) (node (node (lf 47000211) (lf 21918935070) (lf 6696735035905060) (lf 47000211)) (node (lf 16255315509) (lf 8456776676568088) (lf 16255315509) (lf 16255315509)) (node (lf 111303) (lf 16520352668724) (lf 111303) (lf 111303)) (node (lf 17075377129684) (lf 6273007517968396) (lf 17075377129684) (lf 17075377129684))) (node (node (lf 58030741) (lf 16518894641206) (lf 13491852308522) (lf 58030741)) (node (lf 36419) (lf 14039999604766) (lf 36419) (lf 36419)) (node (lf 115421) (lf 8739769926326344) (lf 115421) (lf 115421)) (node (lf 8989227831901374) (lf 8316587332369420) (lf 8989227831901374) (lf 8989227831901374)))) (node (node (node (lf 37556871) (lf 200005) (lf 6696320571557908) (lf 37556871)) (node (lf 14645748269) (lf 8736601314180112) (lf 8390124689217604) (lf 14645748269)) (node (lf 31864494789) (lf 7191378906877996) (lf 31864494789) (lf 31864494789)) (node (lf 61198025) (lf 43034148) (lf 61198025) (lf 61198025))) (node (node (lf 6316368399) (lf 213369) (lf 32793749546) (lf 6316368399)) (node (lf 7932765715) (lf 8951418400057360) (lf 7932765715) (lf 7932765715)) (node (lf 28105347729) (lf 17069842143278) (lf 28105347729) (lf 28105347729)) (node (lf 15195755089) (lf 5991532002289672) (lf 15195755089) (lf 15195755089))) (node (node (lf 55915157) (lf 14182429793324) (lf 8597240898675748) (lf 55915157)) (node (lf 33738290867) (lf 7473126079240216) (lf 33738290867) (lf 33738290867)) (node (lf 31765077) (lf 34124396596) (lf 31765077) (lf 31765077)) (node (lf 66973427) (lf 31712139276) (lf 66973427) (lf 66973427))) (node (node (lf 15277104901262) (lf 25007290426) (lf 8601227433662506) (lf 15277104901262)) (node (lf 8036082504795268) (lf 7472852006637598) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 30257297624) (lf 17481623730248) (lf 30257297624) (lf 30257297624)) (node (lf 206083) (lf 25538624526) (lf 206083) (lf 206083)))) (node (node (node (lf 9290325648739332) (lf 213327) (lf 8315626333429780) (lf 9290325648739332)) (node (lf 23801973389) (lf 15412515331088) (lf 23801973389) (lf 23801973389)) (node (lf 14919441935) (lf 8739903607184428) (lf 14919441935) (lf 14919441935)) (node (lf 62248651) (lf 15348377084964) (lf 62248651) (lf 62248651))) (node (node (lf 14177456166022) (lf 13421542128656) (lf 49313848) (lf 14177456166022)) (node (lf 15719492147) (lf 7469964983286808) (lf 15719492147) (lf 15719492147)) (node (lf 42515) (lf 17484844941358) (lf 42515) (lf 42515)) (node (lf 32408720081) (lf 6626087655197704) (lf 32408720081) (lf 32408720081))) (node (node (lf 48053911) (lf 30115938350) (lf 8599302482993188) (lf 48053911)) (node (lf 96955) (lf 8742237385056280) (lf 96955) (lf 96955)) (node (lf 56988313) (lf 16517134606390) (lf 56988313) (lf 56988313)) (node (lf 33485089513) (lf 6204150601765900) (lf 33485089513) (lf 33485089513))) (node (node (lf 13838863879) (lf 27431598156) (lf 8601228238968880) (lf 13838863879)) (node (lf 14114132549) (lf 8458839066191902) (lf 14114132549) (lf 14114132549)) (node (lf 120515) (lf 17482160601164) (lf 120515) (lf 120515)) (node (lf 198933) (lf 6626363338413070) (lf 198933) (lf 198933))))) (node (node (node (node (lf 83603) (lf 200999) (lf 8316450161850382) (lf 83603)) (node (lf 31184734344) (lf 32255047792) (lf 16243057784888) (lf 31184734344)) (node (lf 8177645701663880) (lf 23117978668) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 64346853) (lf 16522771751008) (lf 64346853) (lf 64346853))) (node (node (lf 11278859) (lf 207763) (lf 23665336356) (lf 11278859)) (node (lf 8468059687) (lf 7471888054907920) (lf 8468059687) (lf 8468059687)) (node (lf 13040393801) (lf 26862446638) (lf 13040393801) (lf 13040393801)) (node (lf 16524545476780) (lf 16247773780018) (lf 16524545476780) (lf 16524545476780))) (node (node (lf 28097979021) (lf 11841667356696) (lf 31726819396) (lf 28097979021)) (node (lf 8470687271) (lf 17062862806040) (lf 8470687271) (lf 8470687271)) (node (lf 8600133718083732) (lf 16519547359284) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 16808995381) (lf 8319473013542920) (lf 16808995381) (lf 16808995381))) (node (node (lf 79507) (lf 42793012) (lf 6626779413372970) (lf 79507)) (node (lf 25684700831) (lf 12528165346334) (lf 25684700831) (lf 25684700831)) (node (lf 104091) (lf 15418159841338) (lf 104091) (lf 104091)) (node (lf 32823869) (lf 12938067865612) (lf 32823869) (lf 32823869)))) (node (node (node (lf 39131781) (lf 214327) (lf 38826004) (lf 39131781)) (node (lf 6588487181) (lf 7891764060893200) (lf 8317830725410876) (lf 6588487181)) (node (lf 10891856397) (lf 8738254339730476) (lf 10891856397) (lf 10891856397)) (node (lf 16267923017) (lf 14525347691532) (lf 16267923017) (lf 16267923017))) (node (node (lf 38083211) (lf 207213) (lf 31987391526) (lf 38083211)) (node (lf 46488209) (lf 14038133151760) (lf 46488209) (lf 46488209)) (node (lf 6056785156821784648) (lf 16517668303918) (lf 6056785156821784648) (lf 6056785156821784648)) (node (lf 34288819919) (lf 5216926054750216) (lf 34288819919) (lf 34288819919))) (node (node (lf 76309) (lf 13770109259806) (lf 8385584908751908) (lf 76309)) (node (lf 21456597838900) (lf 7190414149841944) (lf 21456597838900) (lf 21456597838900)) (node (lf 126675) (lf 17070915889204) (lf 126675) (lf 126675)) (node (lf 31780467) (lf 8172963624921100) (lf 31780467) (lf 31780467))) (node (node (lf 29577262228) (lf 26220230710) (lf 6697972791801898) (lf 29577262228)) (node (lf 100933) (lf 16513910204446) (lf 100933) (lf 100933)) (node (lf 49759) (lf 8739907365280840) (lf 49759) (lf 49759)) (node (lf 33354353) (lf 8317824282959884) (lf 33354353) (lf 33354353)))) (node (node (node (lf 39657095) (lf 209221) (lf 6204151675507732) (lf 39657095)) (node (lf 14641547789) (lf 7048713514014736) (lf 14641547789) (lf 14641547789)) (node (lf 31864494733) (lf 8458016311513132) (lf 31864494733) (lf 31864494733)) (node (lf 65393381) (lf 55399466) (lf 65393381) (lf 65393381))) (node (node (lf 21378702987) (lf 201607) (lf 26352846896) (lf 21378702987)) (node (lf 5516420955041973266) (lf 8952243033784336) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 32405562057) (lf 15420836846638) (lf 32405562057) (lf 32405562057)) (node (lf 15195230769) (lf 22315813896) (lf 15195230769) (lf 15195230769))) (node (node (lf 77335) (lf 16518892019756) (lf 16239836557348) (lf 77335)) (node (lf 25684694683) (lf 8950869717981208) (lf 25684694683) (lf 25684694683)) (node (lf 25473561) (lf 8458017653690422) (lf 25473561) (lf 25473561)) (node (lf 8953906156129462) (lf 6203738284902412) (lf 8953906156129462) (lf 8953906156129462))) (node (node (lf 7824008685366414) (lf 14183106911304) (lf 8315767530480688) (lf 7824008685366414)) (node (lf 20746823) (lf 8950595645378590) (lf 20746823) (lf 20746823)) (node (lf 58983) (lf 14183625169996) (lf 58983) (lf 58983)) (node (lf 222127) (lf 31981100046) (lf 222127) (lf 222127)))) (node (node (node (lf 9293625259201028) (lf 203089) (lf 7330601346556948) (lf 9293625259201028)) (node (lf 31859235493) (lf 17474107497488) (lf 31859235493) (lf 31859235493)) (node (lf 6020685853485730830) (lf 8458840945240108) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 62772907) (lf 15349719267364) (lf 62772907) (lf 62772907))) (node (node (lf 10876100109) (lf 13424763366416) (lf 61921336) (lf 10876100109)) (node (lf 8202250789) (lf 11840163174424) (lf 8202250789) (lf 8202250789)) (node (lf 108179) (lf 33318563886) (lf 108179) (lf 108179)) (node (lf 16593399697616) (lf 8174474916549640) (lf 16593399697616) (lf 16593399697616))) (node (node (lf 7656974857) (lf 42793006) (lf 11704605889574) (lf 7656974857)) (node (lf 8471211567) (lf 8953893374980120) (lf 8471211567) (lf 8471211567)) (node (lf 47691) (lf 17479207811126) (lf 47691) (lf 47691)) (node (lf 17144231350488) (lf 6696731814679564) (lf 17144231350488) (lf 17144231350488))) (node (node (lf 48057991) (lf 16520374444110) (lf 16241715605554) (lf 48057991)) (node (lf 14114132489) (lf 8741138678726686) (lf 14114132489) (lf 14114132489)) (node (lf 100003) (lf 8951426721556558) (lf 100003) (lf 100003)) (node (lf 211225) (lf 6274931931766798) (lf 211225) (lf 211225)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc58a4a0c04e2f3bc8e2e98365f327ca5f1463d192463670f29d8a9a3be670b2e58ea23d8505f429905d416d192416465b2158b45195c6562a686599c1c2ae0b78ada0c8473f2e6873d9b9cb8e9b9670324381e59bfe4fe0de4113044810201166fb166876595fc9f295f66f7192a6f31a4907a424d1ca42466ef2798782283507747590759bacb6e2e6a6e72b98bad991cb76991511b475911a29866e33ab8eb230066df2e5a6621ce8a9a3d8657b27ca5799b6cb8e26f8ade2e966d709f837d9b4d1de43dd19243d66cf03a8311932ce8a19ba4c99b2c9ca2ec66c71ce8b9a3c8a6a63d864cf2e6874693366c31bb87519afc33a99666bb0528045248c9a224866b73aa8ef99accb6a26c8ba59abc0ea0c166a32e6a6a19aacab625c8ba19a9ca8a2a6a6a31caa4cd973c9f2973502742990252eacb6a26d8ba908bc22e0ca669f406864a41fd1b241f669b0c2a697452900746c90059a4cea63a78c019a3c2a6011668b35f89159a1cb961ce83b22d08f61997cb7e0cd8ba245091d60b0870a99766632e5873a930501399890119a0cf1e3c68c0138bc9fa3c68e2d3fdc9f23fd667f2e58f221d18f6d28dc9f22dc8a3599ec9f228d66770648b7a26388562344a2f27c8a2d454d15645445c309b85c199ce4da0c2660f32ca60d400cb4e27982c22af8b8a400666f35c8d7a300666b2bc8321999c66a19266634759141997d0120e6665b2e687320bb83b1995caf298265230baa521994c34e06f83ad989cab2279a625993ceaa992caea3318f01991c2ae0df66430c486020c1473f1cf82ee93365eb1d0a5e998fc3363c48b8a0b285a21c0869242491ca4058399945c2aa0a88045471cb8e2dba515441d1ca47150032859106472901640091460e583060818ba198ec5a218a6637203a633441a62f47290c998ac5a21a4510b46c9109989ca160c2a62344191ca400661f3c88ea2986cb961cb8f61985c2d60c866133188f5d983cea22e58c9e3008f1e35c8f5d982c2de0c8660706c821d980c9f2397a5023005023455902197fc2de3ad865d97ecad63be65f72b48b7628c65f32dc879628c6563053a56197bccfe36365eb3c88eb63d844df0f6814e1378469979c47234f44e733c814e1398469978cc3e35265df0588b45238cc6e33f88e210165db33c8461975c14e11765d30f785c1973cb6628d65cb3aa8aea3348efd971c15a11965c30f78e2217250bb44f90b996fcbce2fa8d4996ec8aa2328b45941c8a62d147cf1f38045468c76a282878d3eec08e9414f073ee91a13bdcef629c8f0596dcce634f65b33d28d693f4d1be3f465af30ea59196acbea3634f9b3e68009969c0c21198bda1014fa33e88009968cc4634f656733c8465469c3aa076517b4699179465d19646f916d92ee59e352519f1da8c262828791418c3d292e500f46e90613efcfbe4034fb32ce88d9394ce520a68fb246747b71dc87b5466c76a1e48e523ead0b63e7d18646642970978e160f390aa42d8f9e3ea90623fc919a16e8e4e19c8295410c3d29594d4f0f48d4d40ed1ba40e4fa73e99041967ccea33b8b453aec36e2d1440330080461008c020118eba0bc86650fac3d23138e220fa8016172659b0f480120fa659715ea5930f483e9957c3d2957658f1dc809231487ad962cbea34f65871dc809231487b13fdcad628e4fb33ec8ff5413d1ba41348e30088465235c8e22c988d5960e4fe0e1657f2b4a57b2dd8a3595dd1a642c657338885cd95bcd06059846995ac26e38886a617365673138e2217380160fa656333f8465957c69a353c5c217180162f383e9351cd462f28d4d956c3ca02a85420fd654f3f6a547475901107ad80a57081ae67c41e7079802207a5b5f3888e6d554d552953a546256892e56355536d7a54655789365545b5f6d79b6a24e9b796d7c96a2549b5d955c3de0cf8346173655354795a639195cd953c97625789466ee654b547966203a9a41951d56e55d8942553653f3b5a53d950c0a231683f594fcdb63cc9c5194eca6a299834294dc1662d1415f29a8a66055815e2d165330568cf211b652f3398d9d94ac58a063824d434d19243465272e38ade2708ba9948c1c693c651f2e389f22b38a9d946cb8e945cae22eb64f30ce83ad720cb9293c5c7f71f9c822a74f5b3d68d95944cd02119650f1b5a50b3ca8f2630048430d3804520dc84229b8835941c77228a8c4a1ed650333e8cf62d164ff0cf83420114c9b2bb8329325d1ca4414bbb3268bba32564fb0d38169223c84a22364f72e487ca215898224664f31f2892193bcf223d964eb2e389a62da8ba5939c85623364e33c88e2a1734d9b33f846d365cd9a2f68d95937c312936d0124758ffd935caf20ca432f11784660d18d023418b450c6c32e29d83191b2c6b205884691b1c6ca2d086c5934cc563388d6d933c3520ec64cb1688649931c12e20e4afb4ce93363004a432798a422be8a15930c33a0ec414b05281522d164bf2fc8bca92ec08a0fa64b709b85c9) (ReplayFast.packedGroup 6 0x4282da0c968c30498319a2fca722a6831da2ec0861ea68b72a68321a2ccc4a1ec68af06c839d976c7be97668ab3a8a8a72bca8a33328f01a27cb7a064a676215a89b1ec8c4223668970308405a24cede87f688f2dea4fe0df681b1efa819939c98a939688b4048ba1a21c1220c668830b5917a948a515a1fcea23d7687b32f8c010c9caf20c9687731487b5a1cca9a0ca686f43d914da1aca1632591462e8686729688f5a18c7020cda7a19dfc2da9df685f2c5839546ecace46e685b2daa519a15ccca3bd66371e08b5a98d8a11a14c7129cc684f0b1866a0c3684b02187ada11c2c206c8306a10d0069fd41d7075a4f1a0fc146069683b2db8381a0dcc9628568332a683b19eec9be9ee682f1ef81b29fd90ce202665f0a3a65ea09682b2b78bada09cb5e0a38e4628568232ce88dda07c2c2a06c1b245d68171d1a8133c88f61a03cf623d786fa35483a223ea80b43d901da01c28e989662323380861ec43039888301a00c14a06967ff3caa5c59fec07204c663398c8a0d9fac1869fa67f740690f245d67f329688059fbc06e069802204c67eb21788d19f9c7be23d512b322912a45b67e301e87a99f7cc3e34f67db2168b45478d1e240883a19a3c596064825604181162158b7a064a67693f88da093837a34c81c29a387b1265c12a2ba8cd226548f39b488f19f5c782284a7d3222a7cf438910d9cecb5a1e0a73a28467cb062838998bc80298b88899bfcb6e9bf67c72db8bad9f0c2e201165d72ba8cd297588399efc78288f67bb2b78bb59edcc4a1eb67b338c8d0e3d14e77215891539ace762f38e699ebcae22ed67ab2db8bb19e9cb1623d67670b882799d1d11a4404faf3eb912d9aaceb63d8668b30d87ad997e6220c166030248c5296465db21288f1975ca923bf65a72a48f01475cd5623c51cb334883546fcc361e951bb2d98bad46cc07201e8a31466c0ba2a751931e78a2d462c936345918722288f243a90d5460ce5a98051772e0a765459cc26466429717882950cbc3da0cb51632afa65d457c61e9d15157264a689248cb92248513f2dfa6a944ec3da96950a7132a5d5238c3da97645bb0f688e10e7cb8a0e743cf0f385b916fc3ce16f43f70f183f50fcc3c60fc44570f284551e2c76a1e2478f1da878d1e4c76a1e44a1b2798a1923dcb8223d4a172798a15283c9e628343a72e283a50e5cb8a0e543a32e283a13d4cb863d449032e0890123fcb8223f48f32e088f123ecb8223e43e70f083e541cd0a641c5127455912544ad1be44a4fa346f8fa142bd1be42b502b46f9029438d1924384fe34648fe13fad1b23fa506b46c9069447d1ca44750db47290d9419d1ca41951234759121098d1d6098508f475908d415d1d641550a3428918944dd0a245d50bf42890bd1f1d13e1f14fcb44f8fc9422d1864224ff34618ff12f0d1ba2f04f9b46e8f9944cd1ba4604bc34578bc144bd1662f0512b4588bc12c7d13a2c7512744d8b1d448d12e2c7511f44c8b1d298d12629850c344a8a613fad1222984fb74478a611f1d0c21f142633fa8261002cfb600243fb0f183f99e8c2ca0e6cb8a0e6679f2af8ba32df8ba19e6c6ba9e5c4622fa845e9e4c032173678f0cea78b0b583b1984cb969844bab2e38ba99e1caf29cb45c30f785c197dc9f297d519f019919d971c3da97165630f6a561948cb9a94864f32e6a4f194cc3da94c5b5f3139b5d95cc3de95c65130f6a51193bcb9693b64e30f7a4e1366c3da36647a71dc87a51ecc7721ec46cb0f686c909ec9fe09e44070f58405117c3da1174bb32e38bb12ebcb8e2eb4ba72e38ba528fc9f228f4a3327c8a3128ec9f228e486f1de886d1eac7721ea47af1dc87ad246cb922464bb72e38bb51f6c7761f6446f0f6846d118c3da118446b0f68469119c3da119491f2e4891d245cb9224549272e489253dbcb963db4f5f2e58f5d3d9cb963d945cf0f785cd174c3de17445cb0f785c9171c3de17164b70f7a4b59e0c2de93543bb2e683b9930cb9a93043af2e683ad0eccb9a0ec43b72e683b53d8cb963d84f6b2e58f69139c3da139656f0f6a56d93acade93a677f011a5160b4831d9decb6e9b2cb8e9b2677701e88d19dcc1920e043bf2e683bd9dbcd1687f676b2de81920de67670e58b1623d49971f2899620f676300982b99cae72a201675f21588d99d6ccc63bc67570b1864d984ceb298467270a3a7259d4cb7606282b60de674f2dd837e0e082b60a9a74b05f80459d1c612188a2b1203c0d62036653424901545ecb9a99450b345e90b1439d1d245590e59d0d11247466b32e3a6b19cfc7be223880698be62e436673b98c8801071c1be0718045933c2d693367372da898623367332e282c20e650cf46c90cd9cbceaa3c0672b43a90c5284c9e62846727390a6259c8c7be202671f43a8fd99c6cea23be67171e088013ebc00a44f8fad0c2c2c20c265eb2e5a5e99a2c7ca9a267132a5831d959d0d2402511345591113f9d0a63f950eb47590e90c5c3da9594303)) (q (ReplayFast.packedGroup 6 0x841a2ae184a0a1841c60e182a10590be40683d86228a663fbac1a42e3b6a3f9ac1cee23b5a405ac0eb027b084767c46b03122847e8a16aff7bca336128a2619ffd07a42486891b3cc6ea2546c70d486ce1b1a7fe0ed6afb3e39341abdc73aab36af323eaaef2bf8ba12c2cb0a3fa6aeb45c8c8dab9c08a0248a31ab8cbe22fb8d91ab7c4468e36adb2dd8a2d328c98a3286ad72d58b52698584bab58d1a3459849ab5da623479859ab4cb76a7f6acf6aa8f7a6a96acb0f783da1b19311ab1d01e43d901a2e281b21ef8fea2c288f5ab0c3460e06abf30f8e65aaecf8a6a26ab71718e2a3898f6197dc5ca97d6ab33998c4a28c6aaf2ca8b2e1b46aab3dc9a95aa9c73aaa29a95aa8ca960ba891a219804597ccad297c6a9f147853a86a6a9b14aa17daa5cf8a6a46a931ce875d23cc71a23c6a8f01f808628c67cb2dd82b69f248f335887be21288f23d4674f0ce8381071ea66071484393fa74d071c1c62106a8b3dc9a91210ea660ee83b60ba8841aa1e6e23da45032dda4c2a99833a29d82ea0ed837a28c81460218045041c3420cf811604180450e2c08214043770dd8b2e0e26a831c5a05132dc1460784ca335f885638289163288cb62a4a939986cf2298650df1e087be2d390dda9fccce3826a7b0d483b5072c7d60728919a9dcf823e39701a9ccbea39b69f304aa9f198fc6e298f6a6f99486919d2c18a9d26a6b27182559d9c34a9d966f30cd86e23c4a6f1420c7020b2a4ca0cd908240883a5a99c2e2930663b0ce837d41bca1641ba639a98cf865bb6a5f12884be83b6a5b3f29171a95c90e2766a5321288f9a93cf823e596f5a92d6ea3df96dda84e4caa84a861989c28e9896a472668d7e2458b3a3d967c30baa7c1475c95a21287be4756a232daaa219bcc5a21c0a6f293256972ab8ac25a56a43a0c8baea8fca7229da685a8edba2a8dcf726e76a33a8daa31a0ccb2e2ca873aa0caa2da8dcf723df95c5a8cd5d63e295c9a8bc73a3d850df223a8f2437aa2b4338ed620069ab2daa9a9a89cade2708bb5a88c9b62ec6a1f0358831932c2ca9326a1b3e29699a5ec28ea5e6a170cf886e2d16a134089081a83c1baa82e97e0e96a070cf837da80c0ea1b79dcda7fc3461bb837da3dcb5a1e0a8f5a7ec28e82564cb1c0a4c9989cb5e98966730b2a6729e868471efa845a7dca1641b8629a69d06ea6963531bf84468d469f333389c620d69efa7b9b5a3e09b3da7bcf723e39b419d8e762a7ca9ee8cf84b67bb69f311d84a21279ef9a7bc4861229f199d8e7628a39ebe124a25d9d8e7627ae84aa89a695711d84a6127a38d9f5c486123a3d99d8c47e11e9ec96adc00e9d8598302297a7313a5915e3d7425e987221c3978d5e9d73e1c499615d0d1b61c1871e5d0579f5e79ab66be870e65b579f46d99821c0975546dc7161bf871a5e951af5e98f7e5e74eeb6549a2611198511fac01200c82b91f9c9e61f991024458c964468fbe46b830e1fa8ee946ac2c299ca731290c08e1ed4a1b2d6884a9ce8db69f547e72798a4228687e60c38ffe3ef911a46da9551f9c7e61fe911a46a8ee9a11c0eaa11482b2d68a15205c82a2058a9da7acb4e285663b1b7a6399f3cb5a225a7ce28569e76a59a8a3df9a8da78ced62ee69b3a6ea1da17bc5eea6c4503311850296469df2e68b961d269db0b1a4c9a6ee222a6ea1e9284c78228469d73909521a74c57a94469cf389a4b5a72ce2292d69c72aca826349a9c3442a9bf4738f45a5ecb5ea5e69bb179a165a6cc61a85061dba6ca1d9a6dc99a2ec69b317da149144c57a14469af01f82b941bd11241b69ab26c8bb1a69c6e298e69a33908e3e5b65e437909d920839f9d97dc346a44479b1e682b697d699f404a949a66c6725c369972ba8cc620b697b0b18e46a5e69930048131a63cae29ad698b2aaa7d544ec15a44e698715c821da60ccfe11965a333ca5a1a4de8fea4d697fa0288fda5ec66a98969771c29841990d016406909240183130c1a6420c4a9731778691a5bc14e119696b24a8e0da59c03200581a5a58c77a2d1695fa57a961a54e9525896963645991a3dc9911a57e95e64c8f8264a695f3e38f7a64b695b58696263e39621a55c7e23ba69533de9629a53c93e458694b2d38ba1a51cd7e245691b2baa919a50cc629a0693f3d88f6a9c68f023c78f1a3188c32300693b9a08f5da4dd9163e29911a3fcf96a3f69330cda92f1c2839da0dc28ea0d692b311a927020a591a48e546a14691f30f8ce6300691b3a8a90d44bd12e42e8789a45ceb6361a901960c01296069133c886cd960cb7a061a581a17c1b2a1788f9a43ccd23c0690b06c8395a41cb7a2d169031cda6823d868530cda851a3fcf9264a4d833618d8230068fb01ba83d9f9c1b29f968f7283a7ce22668f32d6888e9f38a0da3bc7827a868eb3c49121a19e8660e568e72f78e65a38cc4a1e968df21788dda36e4fe011a8d70618379a34ce1e3994f6f3c88f6da33c2de0ca68cb1f28915a31c2da0c74327) (ReplayFast.packedGroup 6 0x50e8e46b0e859ab1e93ca35293ea8be8d26255a8f6128a3ed437c4721dc8bee2f48e423e38f82511945ab0e859ab0593ce501ac7a35293ee8be878243784a28fa6c7b1dc877a2de819226e88d1b1dd41a5058f8e5036c732a98aae2aa942a20c93c92bed3422fb8bf62f88bd2af8932a3e38afaad38f7a4d26c6fb1bac331bdac31b1bebe24ad92ce3e38f7a4b1ab4e4b46c6b05b8375ab6cad6ab652ab4aa8d1634992bd4aad3e634692a9b13cb7ab1369131bb83461cba911ad4cb76ad467371dc877a9cd6c672b38b6628b48331dc87762b789c204a88317ddc7823499f75b18d2ae4b48d564af6c5f2da8badb16cea2ae16c573998a2db14cf2e2d16c4f1dc877a06488ddb12e2ae84585da82e6c473638925b10cd624bc6c3f3578d564c26c3b271ac1920ec7721dd8aee20e6c371648cca10e6c331608765b0bc5921d96c2b0f8ab2612eab491afc6be2d16c27164a42e176ac23b07a376129a339b07c476123a3cd931caee1dc8776333a4c5affceb6aff68af1c4a8ad4eed3ba24c89564ef53bb4f5893e4ee6b532b6ab51b06c7721dd81262bb8831b05c9a29a65f737de8ed67dc69977c59f4e1209ef59a6c77a1dda94583dc7721dda995179c5e63e18f92300abfa1dc8042a67945a9a6a662a0ca6de9af8a760b5a9fe4d0a4e24df8a3249693b2168866a506828e83d669b1dc80425138ea298785ce9a6ac132b5ac0f2dd8a319a6d29e4d0941a39c8aa62d38efa2bc8aea49693ce0a382c225ba86aa52a07a178a699b02cad628c699f3e18f92a676c072bc89f61dd8eaaaffc2de2a7699f300801e010944e516a99e39c82baad3caf29c6699f300804298785ce3a88ad60aba99e1cd8f021d88416195699f496a61e4ec93424df85a2965c66a87564030b5a6698d3e99e0e65fa306c9fa18b0caeaa4345e730085e64ca62ab34f86e6346a38d179ebfe300abfa50a801e010803a00ba4024e685ce179874e8aa9366168857aaf3ab4e4ad62ab1958eaa1978a761058f01179c042173801e9658da21d6a34e4d987364bb8d8e50d8d5a8aaac068b085e69106c0717685d68b7634f4e6801e010803a00b85a215eabce4ad86de8d384464bb6403987ac058aae2aa90085fe9036bff3008766aff8761b01d4363dd9431affc6fa1b6abfa50a804200e802e4bb94323dd94361cea61e1cd928e4e6846e174936610182caaff85a24ca6c0315ba341affd4323c48336368877a1dd869242790220e981aa06b81ba48693fa246898e34e93e2345a3be8d785168c36bfb3e58f8a50c6bf74fc93d21e0941d070c1c22198919afcc99e2ec6bef2d98a311a3ca2a1ec468b1a38b1a1a2687b32aa879afacc6233d8c01af9cae23a8a93daf8cb6e9b96b9bae6982a06b94c5ae6c1ba06c94b56aec15aa6057973df99215e3c00e00881a546dcb962e6978eae6979646d870a6ae6bdf3df99e1af6cf9267e5cff4bf930230059bf06c99bd5e5cb962e6ab9a46d978e5e55c8b06d97e571edcfe71e9c7212e9c89af5dc3a714abd33de9c55950c3c69506bcf0f6846a2fb804575cdd7272e6bcb053845d75cdcca11d9cc171fdcba73584a67324a872a18a8a2a38a6a75c9c7daf1dd2a12c9d55af0c3369cc5cff73f84be12d9d6573fdcfe1309d0d75cc4be75c6bbf5168f8250c6bbb06c9c8daedcf8267f6bb32e48b9a53c9752aebc1b26706bab3dd99e1ae6cb962e6978e5d7ab9a65d6ba702680f1ae8c0a20fe6b9f02b81edae5c0aa157ab95ae6c7026626b9731783f55e3cb962e6978dae4cf8270f694b2a9a949ae3cc8eae2d1364126b872bc8f018b8c602182a2e1033c0ce0308919ae0ccf2133a5c5adfcce631b8dda2438d91adec18e0dd6b772b98ba9843c7be24f88f5194ca9a3d78f6231b865210160b382ca10e8ad85f28fd6b730ea876183fc60a177a28582ce0b283f860a8a860b317685de82c6b6fadb860a177a2a5adbe2be17ca3fd209c82630d807a1ec68f72aaa8f5adacc2e30f8ef1ad9c26a0558045404ca462968ba24048399ad8c2ee1cc83b9ad7cb7a0688385ad6c2ae2dd8ada28ca67a312a7520dea76a05f87ae049a77e0c76b5701e8c3620987adad4c2ae28c6b4f4d9939a8d492ed1d7c59a1d750df25590ddac9eb4eac99efa1239ec9ac9c49aac96b4f7d9a2da122a38dad2eb4a12484b689e6b4b7c184867b66b4708a823e2466b4300a802e9b86b3f36d8c0a34a6b3bacdab3a4f189624ee6b3b25b89564f96b3750993c225093f9a1acaa6a1a6b333b89f3dacbcfe6456699f2a9a99dacade921219e89ac9c4be89a6b2333f84ddac7c7021bf973941cc476120847e8a6a3fe0e29f2518bd11641c862d8bee2828be84828a56b1b7b8a2fa12ca295ac5d94e1119a21ac4ccfe1186b0f046810a0116b0b123a0919ffda8e6ce85a26b764cb0cda4ca1c0a7fdac1eb06ac2848e1229f35ac2e2a61269ec1ac1e35e89884be7bc642f90bab068ef84768a96b07120848e8a1642f8d7a336129a2618abe42e))) (q (q (ReplayFast.packedGroup 6 0x1e0adf69766e2fa6d8d7eb8ac99a2c98b2a245ae272a48f5d976c92e9766e231e5ab51b84c6f2b846e1f6ada7f9a31eb5a2b682aead483420cf87a20118112a314a7b29e8b45065c1962356e1b06ea051b25c8262354e772da8986b258e75b85c79eb196e1306883817ebc1ba7eb6e0f2728bb5b81ce4269d6df7b7dae05b82c782b81caae2d68a0d09ec27a01144d7135ad393dbc472a0047433ad87423db6b7b31087a53f5c6f2ade4fa73e98fd59cec7be9ce6717256a715b80cd0621b646f91b88867d7662f1efa62d9f9c95e212a7e5b7fcb6eb316de338f8e3a65265cf2b3a5cdb36ede2b369a9d1f3c7761f36dfb25782216a1ce3e6a16def3f6821d9e8c7bea10669f2e2884a06c893a9298396293911f447901594de5360cb66732caaded17ac2c299ca7a217aa69db65d0ba1e3680b24d81baa024d9b366ad960d08b45b7dd0f64436d2f35fad2db7ccbd62fe8e65b7bcb420e168e72f1a8e5185e446185a2c5b7ae7b6b458a31b79cbd22fd8e65b78ecda3909c25b77c4061f48c6e2494ebf2f88bf63afacb5b14cbf62fb877ab146ddb2f48be233548671de88669455a8738e9a85b11cbe21dd8bee1deac45b75c00e0696dd3051aa6b02b81d9049c126a9a6dcf0abab520c6812e01eacb1b72c57a1d96dc7024a875b70c7aaa2e808e0dd6dbf1ea87a6963807a30d843db6ecdda3d76db719d86726856db3022ad41b6bc446347ac01b6ac1460766da72f28bce3cb6da309b85cdb67cbc63af6d9b2b282c20c36d97059846db64e56e2d14aff33c8469226c6f635148932248afe2266d8f29c8a761986ce71cbace62eb668b207a689b62cc524186d8702282b9b60c5861d96d7f29c8a761976d1729d8a72198aca6b456d7b3878f2db5dcbca2fa8e659aac7369aa6d73b5ba1fdb3bce8ab3b6d6f82482fe7776d6b19586660b985cdb59c4cab4e6d630b0a909b57c5da8406d5b3ad8f69b55c4fa3516d5329a8b45b53ce22b386d4b30f8c4228f52772e29275b51cb922d16d43311a591b4fc6ee1cb875db4ec14e0696d371668761b4ced321c4872265e6d336d0870a67b6d2f268891db4acb76b35e57eb356d272dd8b45b48cb7695eeab295e6d1f1b8994db46ce3aa3d6d170ff8045abacc52a49476f1dbaae9b44c72e93b6d0f1bdab79b42c70aaf06d07a689665b40c28e3908829b3fd08e1a56cfb06b856a0866cf734981762256cf31cb8755b3bce826bc42670cea4c20ed81460996ceb4da936e0116ce729ca811290cc422906ce33138e65b37c91e24987ca2786cdb38e8e3e69e6cd79638a3db34c9565576c9f2b6ac9db33c4461a56ccbb32867219d9a11b32d65e19b966db31c34606386f20e0680b357aa5192cc00e00481d9929c84a06c8396a0288f584ae4b284a8a0a92967272d6a7250adc2a60ad8045b30cd1e3499b49a6bc37ea6b8381b2fe29227ba341b2ee03e7f684867fe6cb71dd89f62a76a1700c89fea856cb3ad48ada9edac9d9dfca769df62fb8beacb212984768eb6cb38fb848e8d1462f18b882909ec2d209e68b729ca8b5b2bcb2a2d08379b2ade8279884a679a6ca70f783d6198699f0b7a99e0ca671329ba71198ccaeead482ae208831d562c96a258893656240ff2798b5a44740fb98c8801000c0fa00080fda3ac95a320a63549dc336a3a527349c92760116ca34a6929e011410f0b6810e0c76c9f0aba579a9ccbcaa9c6c9b3ad8eae1726c9729b8ba5b24c28e9ce6c8f2678ba629b8a76246a86b2cf83ad284cb5a28442670ba82660116627391a625932c5a293267d7056845d997cab299766372aaa6359cecaaa9ce62e32d3a869841c6128b85743176a10527bc4769f547c73d29741098c9ee098476f1db87c5b1fcb96b1f6bf32dbabf11a3cc4a1a3465303286515a5caca5a567eb2dea7e9a09cab2a0951572e59155429c3da4296c8b13388e195ac3de95a6c870a38abe2d38a16440a5469cc6bef0b5a6a1204caceafb47db3ac8eae9a0a66e3d940bb02e88121f651872129185462c84a2d89189b20c3520eb698703aa985b15c7722fd8bd22ddac55843c84a8436c7f27d87762bc8ea22a76c732fb8bf62ff8be22f485e63e09449b1bcabe2ac940d9dccb7a9dc4afb1dcab522fd8bd239ca8861638afab09c6ee1d9699f29c866175ed2aa4b393ee3479445437d0de4c88e3a4d050df3908e3e5064afb1dcab52007877a2fb8bf627d804200e8bd2173ac6e11c846a9648afa43791c62bcab4e3cba3ea352a99e1baac26b1cac762d192aa74f9d0e17d9d79b1dc36e0daab25b1cc35e0d6ab25b09c77a27d859a1d98efa0d7836e2a28b45a67caf23b0827e2fb8bf62ff8be22f4941a50c8aa64fba99e3bd8efa5118c7a3318a9a4f3832a25580d698d63eb2fb8bd2b13ac7a34f50df2be8bee00eac6e11c846a2fd80421738bd200784729648772ad48bee2fd8bfe2f8abe2179ac7643794325098e46166ac7a352ac268be50df1dcab52af8ac76b1c84722fb8bd2437944e) (ReplayFast.packedGroup 6 0xabaad1029c0a603d701b00e801e069701700d801a0697013312a849c03caea2b889e1218c862249700b009803207870073e49815c00cf8e4de6fff4e6936650a94324caa6f24a36ffb3e39301bfdcf8a6cd6ff3bfa9ae1bfbd94e9bc99e9bfacf8e3e29ad9bf9eb2e08640b710f843202d8405bf8d03a403aba22ef83cdbf7cf8e3dc8f8a7106fdb87ca18e1a1a1d5bf5c2d63a8a685bf4ec7e4ce6fcf0ca832202b8072ad96aa79e3873abf1aaa5bf2e886048906210b6fc73e08f8e6ab6fc338885c5befc3360b287020e96e43064ae4193ee7720648b7627c8b9a0cea5229d3a76a0ad86f606f885e93eaf8a2d16fbb026804e07d80f1bedcc0a31687fe36e8c8d8cbcc12950878a42b903d14de14a11da191149c52614da32dbecea42bdb9841bd7d832bd79839bebcd0211a63e30c6832a0aa8a822a382da8f85b7b2539b79aaccb9a0cea96128dcada2dcaab228d6fab2d0833e9ae6fa71cd8eb62b5a93dbe8c33a9d3a83e0eb6a8b3e0aa891f5c91624787d60766f9f2bc8ef9be6ce72b028e65be5c0aa14a83f5829e0a617ea2c5be4c33a0ed6f8f859a06a282a151be2cd021186f8727c89fa39c698725da985baec972bae6c8f073ac8e2c98b2e2468b1b2a583ad297cb0e0e94a5b0e8839e2968a5e2c58b1a240a6d23d46eaf253af322919047450aead3e8cf223d741731da903e41190ae3e88fca1e2817203c6f8300580121a984d211a8bea1736f7f0138c0a221af7b1fe8789bdde10a845861a82967839e0842a9e16f73354adf5bdbcf7260f6f6b272a7ad341cd061196f673e29835bd8eb4eb168f623da8e2230cabe9bd7cf8e60f64e39388f61b29c2de3aaaca532ec8262374ca732e8ca69a06eaf0e8839e292aeadbb1e7863be8c32bd46af343aa546bb14a47407aaf243d8a4623f685f06ca54643aa7a61be8f6a354a85dbd6c02a00d81d9ab1e87a3c0456306b8561464ce5e2b59191a7ac5e650e668f2a9a9e9284caaa284410f2bb810d1f9cac61f9498f263a68d286c94228667cb251aac523cce9623c48439f28841aa8c2e2aa8681b251a819a40ceb6a40673f24ba73db1ccb9eb1c5b7b25e89726de6e7fb9f88d1bcfc0ea0c46a1f708a8266a669733e499fda2bcf926d150131c4833606c894ea2b9012abb67eb334a72d97ccad63968e9e3be47cf2adaf3d0c1c6dea5c42a71e5879a97c8ad29fa827e0a987cea878305295ca563d46f3f25c81b2bcf6f573aaa8a1342c85a3426f533888e71969ca6e9696f4f3919b29bd2c1b206b99c5bd1cc6e97b6f433c8a87dbcfc7beabb6f3b34d88ddbcdceaaa294eff209807a1ec8c4a3bf6f33253a7a5bcbc3461bcab5dbacc1babac6ef7bbd9701bcac5e65126f270a3a2e1bc8c97203a9dd545dc94e06c8ab644f87be450aaee43a9175bc7c9fe0ae6f1b3138e71bc5cea63c06f13010801e0ae6f0f30e9061bc2cca63c06eef28aaeedbc1cc3e39c479f5e9879e9646f031de87722376eff5708f925736efbbbe9aae3e49aa1bbecf863de9a9dbbdcf863de96f1bbcd6fe3de96f9af4ebd23e48f865c06bd35bc8f7a5bd6a63a9896fd717dc5e3e4abd1717dc523e19c5dbbbe7de2376eeb00b803a1dd81da24667a743aa54606c83a20e78a5a9e944d702084d5badcababad6ee73498895bb8ce42656696327da961b81ee066fe63e393f8b45235c8de23588562776397925a396120a3e139bcbd22fd8e6d1eec7baa516edf215891d29ec85629e8925bb6c97a2539ad120bccce20b465b2e48659bb5c7a228c6ed306e9595bb3c8be22a8915bb2d0ae45b6ec706ca85fa178a5a23f6ec306ba985a4bc336a4b6ebf1c29969baec0ea0876eb719d8309abbd01e95190f6450aaee23d6a7f164aa7d158c70a1586eb33d78f6235486faabc839e2c08b162e8a86e23e68672538b522e8914295190eaa196eaf2c08ba1baaceb61cd8f69a19c84a06ca865158c56a1118561ba9c396a178b0243a91429e76ea30e5aaf3407a54643d9142abc6947215898aa51692f06ba92dba7c8564556e9b268a945a83c7be0cdaa0d9c9c6769c96e972cf83799aeca820b6a6b91f4c7d22a7687329ca871ba1c16eba147db1f68f61416d05a1586e93123a191015c05630883e51a3c08e1a36e8f12fa1c9ba2cc521ec50a3428904999eca329eda679a27c98ea276e87091825606a892a23d6e831ef892e201662f320884a98b65673108c3e28b430f0c3a5669c86e6325087be06eae61b9fcc4234f6e7b2f68d3d9dcc3469dc6e771cdad35b9bc122b9b6e7333c86c99dcc6ee9dc6e6f16582559ddcb7a2cfa77693f6e6b2cf8381b99cbf234f6e631c28d5ea826e5f343a99612684b28ce64df0b0a4de0e56cff111870ab3f9101b96c9562226e579948695b94c9ba0956e4f01583e5b92d5aa559878255f689ba2688d1b91d9ca06c94f9041c9ba041479f1e78a3db90c9ba0936e3f215898e2366e3b3498d1661e6e370cda8ad041c192165a76a0418255b8cc0c20766df7)) (q (ReplayFast.packedGroup 6 0x5e05e1b78697854ced0de4ce6083820981639197f1820ce3e39097f5788de9607d9dc5786ce3a5dd5de72e5abfd664c2da46640bb2dbb04a2b982aeb27ad2246cacb2a398e1a26180b9055c1560ce81dd60cd83284f5963126a25d610cbc6b9e5833861848a7a55707954970648458232db82da608a6fd02ecb6ec128ae6ad4ac56b4891b220880ba2feacb294788b20b6a6fd30acc2ab93533b505933a391944d60becda7149a9a3919c2160aede2bb899d9609c68614f864665858230b4a6b95c1ce3aa7555ff3568d6263a54b760cabe257f982693a8b6a6088ac660b9836a888bae2ec94b62b8892a26180ea60e982a32087be9c890c695190eaa07afb25c1582fa6a982766491ba60b9826779a7ba6088782af895fe2acaf6e610983e38eae0a440910e43a90d27888b2a7868bb629c8f5e3548d7e9769829786c99a7865e2346e982e6099de69ee98221e0abe257f8ab22eca9b6786c9ca60a94b603aae81779d83e471af6660e5993471983956be5eabe2ab123d754ef9768ab62d4a86d27bd4eea5589ee8cf54ef8a3a2da120a26913cc1cead843070c1997a1cb99ee16499910c1d4ee67984f21d386fa56b99661cc87369e0974e67b96360cd8f1615e9832779a1eeaf09016424869265383061769982852599318099e156bd9ea56b999267b55af67aad1e3c494ee6799e1a58d8ea2ae195ae1ce974e1d386fa0cda86240590921a4863a105a175786d5ae19a994d56bc74e67aad1e87b55ab379b06553bd15e67b873a1cb997a1cd9966bfb974d457cf7267a407b2b682aeab4ab529918b760c683220dda9de01eafa9389cf8a67a46173b894ed180cf7667a45efbdd915e18544f31d3994e1808e26679994e1d385ee786963619d95aa13c9832108adb256ba3fa91185fa8425e1b6539e1a56a866e659840a107a99d786c4f2b6c841e0c655ab67a95aa38fa45d17bd94e1d3a9ba17b9e21186c61a8a64e27786857a60c46033898601788d94e1d3a1da7885e1b3bd994e1d395ae1089e1a788a082389a1d9820c74e0c1a109788c74e6539e1a847a9ba389ce265695e1b841915e9115993164aba9389c57a60c99923895de71b7994d664d94e56bc6ea67a4e2738995ae679994e19b99661cd8592af799ed56bc74e87b54ef3b6a48d389d94e3888e263be8aea664af9e58d8ef653b842256b54ef1d3866a659858e15e842a1c994ee60caa0265e55af3898e2297e99d2be796360a38efa2ba99921d3af7609b82ba01c858e53b80ea7889de61869e1956ace3e3cfa445569c26e92d872617343070c19636568c31aa2d842aae143071d386fa19a996615e87321cd872660c974e67b997a1b78f160cda85282090164248305567c7363ada4e297f55872e587363ad8a9e2cc8f61555c7be25181b2a82553fae18c32ad3552b2bca90d303c05230387fa282878e544eeca32454eb1a985cd3b4cac225190ce401a7223b4a6cd529cd2634598fd51ecb6e9d3837e099c07e0995213544947a5699212a0c95ae1cb95aa38f8e6a9868a9297a952a3e28f8e568959ea91aa4253a958607994a606eaa81532c72a1d6547b471959e484a61e8d452171ce82d69e283ba9a18a72bf3521351e95a2b8694ca4848736c1652135689216484953eaf995aa3e4959d54ff05a568547b532947a9af94a551eee1a532947a1cd95ae56a8f7ac17547b56a94ea54fae1a532a64e555947a56bb06a3aa8ae2a28547b4859212c18abe6187947a5678d7e2d5a94e5616e1b532951254f95a6c1b94a656a8e6a38f8f723e295ae5688736b568d7e53a9586079870ab86706f9af94cb532b06e52982d69baa6628d4959dc1bd4ca54a951254fb06ec1c959dc1bd53ec1bb0628d4e35256b54cb54f94ca529952a544a63e56a7073471b06f569a6f256a54cb53295aea0ce35256791c65698f7256a63533de95a9532d53e544952a0ce85a2998873a0b8af92974a832a6b86f6532a7d68d494e9b33cf121b9accda1be86e2e8706b3de959d297cb8a43c90fa3fa902629770679838f1aa1f706356aa8aa5688f92c17d1c6567705b56b91c63e1959d6adc7ea6ad81e134ccd32300667b46ca6790c0c28e19a8301c15cc2e3bd512f1da912d187cea23da4603180a082888861287b4603180a07e181a095180c602187a2053eacc263ea705330d87b1c13c87a1fc8789c12cae62ed4fab28291a23ea8e55c11ca0a4688faa39370437e4a14e152a139b65d032282ad95aa6eef2873aa9a7ef6ef3bbc853a157a16dbbcdf9e14b9f95ad2d6ea5b98f725b86a77a9daef1ac9eb263e08f8e5756b2756f8f7256e611bac9ab4a13084967ae406bc10806201aa119c10e0aa019a2cdc0fcc2a18880620f9703b30583e5bf8c63abf843a306e82ca0e8703735fa6e2a4e66cf2b1a6cdc0ccb52259a79dc0bc6f6068a74d063c18e1608255c0ace960b283361b78f16168a6f50d2c34a0eb702721c8a021e0adc277443030c08a11c08c28e0c0a825b23c99eb23701f) (ReplayFast.packedGroup 6 0x25188fd4dac84ab3d53479e3873a4d14e2f3a88e2d4d1e78ebf1aaf6bbe8cfa0aaa6be472ec2ea298cca16486f63a98ef65e980b533eebe20b5a66299a8cfa0b5abe2472936932ecb4e2d59a81075c5c62fa8e2aa8541d3af882d693c81d60748cba4d1932a4c9a5164daea8a99a9a8d4d1ccba0b5a4f207481d63de93464cf9342945534732e91cb3e082d69e3a66aabd514b0ab8ada9854cfbaa99aa932eccfa9e38cba1ce934533eebe20b5934a4caaafabf44cbb0b5a4f207481d69458cba1cea78d32ec2d6af89a966ab8f8e99a9aa92bbd10243aa5d9260cea2a04483f334883d21bcea2a0548470b5ac810c8c0760c64313a4b8966a2242bf0a391a9066ccfa21b418f1e0818b349a23d02edaee05f97920669ada3e38f7a6ba9af29879ab2062aebe6849aee9879ab21b8817e5e4833602e966e882a7321bd901661e9092b339969062daee0669ada3e39aea3de9af29879ab23c4817e5e483366848b5602e966e2af818a54b82c21bea73265a90164069162424900624aacce0c4987a035818d0a9e652b33419b6bb818a54b8b6e9499abe4719aea05f97920669af2b3991ba6ac9ad6a88abf22798b5e38e9ac66b4ae0a2129276440418b6bb818a0669af1062c18a1be817e5e480ba59b872e6ac996a0cdabc240590920a986f66bbacce61e42a70af83226b6817e5e480ba59b818a1be872e6acabc24078fe265a81ae21182a66af42bf02e966e05f979206286fa1cb9ab2af0a54645083226b6aeda9e78b566bb42a702e966e05f979206286fa1cb9ab2af0a54645083226b6b0326b18abe40690060b0936a26082a66b582be6bb4847bae880f15987650c8c0ba59b817e5e4818a1be872e6acabc240690060b091c62db9aeaa0a9abeb32a6cd062daee05f979202e966e0b0819a6bc818a6b582bf59b9a12989a65eb3280ea6baa91a6af419b3de8f726b691c66ba418b2dd936a4db8b9646eafea6ba8ad63a8861e0628f623618b42460a68228b8c363bc418b05f97926b481b202e966e0b091c6987861e6b69ab23548abebb68336ba8417f02e966e4da936e0629ada05faf929308a760af8a9a0ba9aee6848f7a3e39af26baa6de1878f1a3c7819a54b83226b585020ad81d23648c623c043234da936e391a65ebc980d603a892abb68f026af91ca30d8d81066e4c22a68a76be4833a07181ce9d48d922f18c6239c8ef105fc73a6bc817e062d1c66baaa426bc8f726bb41830ce86ee1ca9479044ca769f140bba43818a6b580ba6b181826af87820448b9e278952e259a236a2eadc27a986f605d9879060c1825e482d6998a7726bc418302e9ac6044952e259818a6b5818209fa2e26848e466bb41830629ad602e9ac6044952e259a94a4568fe645191422bb8aa6043880e211837632e8182066acea0b4832132ec37605b811254b987ab3e9969211daee02e9ac6044952e0dc86f6226987ab8e81767ab480f02e9ac60629ad62d689e6a7f9ab26849aee49d8f124418c962d68e461b88a0e21d8f45062edce02ec11254b818a0abab52b88877e6af80ba6b68ab625c9aee3de8f8e2d59af26ba8ba2b16914a0c68c7a433880d02eec9e2e391c602e418b062827b1bdadc9062cb7a9b99ada06297926bb8f8e6ba8f7a6bc8ea254fa61e6acac5aad38b964da936e09e884639c8b3e2d08beaa0ca7de32e427b2bc819e061a94ebe18e726648e2293fa51609e67733de9aed9a3cb7ac0b41134da936e044a8c69dc418b0b5a6629ba9af205fdaee3de9ad9044e81e6b1a90e4da936e044a68e2dd9ad6b0ca8c1044caf205f818aa538102044a516a67c2d299a694f9df8329a30caf22a98b5a61e9aeeb8e8f7a6bca61e9c69ab238c86e63c48f46474911220a8a0e09f8782a309abd9a3d36a4db9a12a5383820deab5a1b686ee1bd827e6b59ab26bbae3a2d68f123918f464749112284a68e6afaa266b6694f4da936e2cf8b420cf8342044a832a07e81ea43ebe26b6681fa079ae9a0ccaf28f867734da936e2dea772064ab766ac9adaa1b9792a0c8af22118b3e2d0833e0d081128f848472bc9ad62a98b4e68489e60de827e6bb8e462858f7a4409af249d8b969c68ea2211953ebe18e723878b45a1bc1922de833aa208379a0cdaeaadd9adaa07cf8e6bb6783a1caf9d9bfc70e3588f163d4483f2ba883d9aec90e36563fb2dea3f99a1cb7ab9a88dd670eaaeab059970f783d6195598f304af7924dc936256892e6704937665893666366378e2a322150a03998cc3f6ae28c89954e18686e848684f4b0b5748f7a56d490340790f64068b8a1ef81ba2c28901947ceaa2bcaec5326c12e32641d70b681d5938e8b6a1c827e035a635923cf8e5cc6353176a431269da2abd39b5102ef04a2698ae639aade60ab80ba2fead21786e08278658235da87825dd47a327e85cd02ecae6ad482ae8d480ba1e8acae608831d8fec346b8463532dbb04a2b9ab52b1582aeb27aa8eb4888b2c048bfa387982298c628f3919bc9842e082)))) (q (q (q (ReplayFast.packedGroup 6 0x36d6b605d9485002c76a04f84920f2804e11c800a888a2060bf8422894840a1fea18231680a203d8fc240e8f9a95083fa097853e18ca1ea957a231002c76a04f83ca01380d6282921205d919e42f831a5ab80da00282826944e4f282921205d96ad309c0de1f08c261088e523018c52393864f108804e193840a3a6849a893a23e385a17a31680a2324916e45c90ae3f2878a05d80f13a6e1a6868a19a85aaf7e1fe8c5a5444e4f035831a3934e5311c84220359062964831a0248e4f393849a81ca1ae868a18e0bf8ede1849661393c31a16fa256b5ca23e8248a0a5b54c2703584726609b5e5e98422024831a3938c26126ad7287fa09287885de5984c27035831a869a072863a19a86282fe22185de59447c303787c231f8c263488422393ce4e126a1a23b8a18d393e24e3b8a1fd348cc4e11c8a2131fcc4e11c8ad69648c2b2ddaae5309c472660816e0378b760ddacae0de97a60ce8346024aae6410840a2048a7229d8662164874e3d89c5e5e7a7fe8774a23b5d8d491f0c7c203784723098d2231f8b76b4a8c2ab6c84222b48a225588e1612688868664e1789387fa88f4c7f11c8ad631f4d2311c957a2b58c2a2d9957e55c8f7a9c69581309c47205d8c2631fcb7630aecd6b628a2d309cad22b68ad65ad80ea6db47c3b4a864f11c864e4188c3a31185bd193c472126a1ae4188c3a8688ede86345bf895a8928934217085a1a6124a219085c4c2126a191055c1568818ee289441573b68ed687e40df11c8452037805e14d8c460559062012809201d821611fa0728669dc2083845686b8a0ab4a9211115cc463518d4a3688beab5d8e723b08cca28084568684217037805e14d815601d8092012845231184727a89d820859eb63518d4a3688beab5d8e723b08cca28084567aa4217037805e14d815601d9d820249ea211c845231190627978a0a16f921215d82167a9864e69e86127a6464f3768dee7ac9eaa3158ed630345bf38c8c46418ad2914dc5367a484767a24537128847e84e415711cad42114405f037845211ca1867a5848a84f81560178092b50405f11c848a84f8c46418a0760178d463528536874a1be2828b764848176694861286d45372fa8da25e9ad7639c809201d8ec23328a0286f9dc6871845730487fa1e383cfbb28bb90b3d0620b341577a5848a84f847231190620de8d463528bea339a1ce05582cf5e98e72be68a1eab941577a5848a84f8472b50a1d27a5848a84f84723119062b4a8da20d1a076003809201da1be7718a0a484817678882124679b0a7e7a1c242a84460558dee44c88e6934a1c5037c45211c82ce75c83ce11585360dc8362037a4b914de55211e8535037c4560dc80dd115dcc611d9cb1037c3661158c42037a15211da1bd115e07611da069037cc3e30b8c0611c8066037a1d284fa1c618883ee7718c2a1fead950fbc62201b81a6008b03e282806640b90323fc90ba0a791a20be87de04c40df11c8d4630f8c2e3018bce11da15a85983ee76e806e069a802037803217e9ab285043ef0198da21fe91a242e9172a7840df11c8366b528c4230f8476be3921215aa16630ba15a3518da23018bce2f281a6a0081360519f92082a156376a1623b58ce231580de322a14245a86ae44ca5b23cb43cf0b39d7211c845272fa18684e849e86483660dc836281c80629678d4a3018c2e30f8c42868a1ae866862228283e640b90323fc90ba0a791a20be87de1fea7ee77042cf0e28451037ce16309876a0f280660978a0a0a692123fb8ffa15a904e4038f9a2f090be3c184560f382ce0fb8e9a1f0919e4688e4e1a18ac2037895e31f880a43190763b6864d114c47268499923488e527359cd286983ca11e8476886a15e0d98372020a092a0081a65e98032051a256b4a91667eea876878a23e0978e1617e876a3098a0a01992120a682023fb8ffa777900e42f8f0610985be4688e4e893845231f8bc1394c47212b84a6120a13a730a19272f80820d98372069a072a0080325e9ad2a86b8c1a459a18a39485fa349a9266948c52282a199459c6ae38a85cd394e072b4aa1ae394a8768664d2311c9a12664a1868729cca731848e125a13e86e80820d98372069a076a00803268e91663489abd394ca0a0198e516afc082a4997a62f38c52874a1be2828066394a1b26acc6ae1734e530978e1617e8e51459c36681d80826aca9265e98bce314a1d2173a1be86c8a0a0198e1617e916568ec472349836681d8082a4997a6314a1d2b4aa1b686f861268e5ab30d9a07602086aea4997a686c8c52874ad2a86f85fa68eca0a6945a1368484b2126a185684e1a611fa1c9664de967ab84827a4596b048a4d55e4e5229d2566fb2c87a954bcaea9fa53472dd8379477e7fa04c806e0de4aef2bb8a1133eceb6199488f1ef884aba1888d326c58e0488245074e78e0b5a4f21be81aaaf881d233e93464ca932669aa88265395169afabee9989a0e6889a963a58f163588f5247790f63269a3a51ec7be) (ReplayFast.packedGroup 6 0xa498c3a8688dbe3b78bba45b90ae025829f01991a10a5c06284e825b11ca601014c06284e8472014a6028664053343806284e825a014842286882968649dc21fea18e024a1ae1818ede3bd9a410a5ddc21fe877e024a1ae0a583fa0d99e910a5e072770a18e0c682fe184964d014cd0e684999286184ae864836611c806284e8d0e6849992020825a770a072014a19a963ae8a230879d014c05211c806284e8d0e684999202097a686b829642d90be3fc8fce86382fe1848fc21fea1a20a6cc3aa4942970148472018a13a3439a1266480825e9a1ae30691a21fea5ae868425b018a13a343847201d84268688c0a0969a12861999236f84ae86497a686b840e85aa18e3168ede322916a45b903a42baf967e6822602b845204cac9e0d98872ba2a072467a199096c062107a13903bc8721e240630f88456129848e86184be7a480ee7708c223438e4e28984720a78d22018860a0a5a19e0fb825a385887a0f9903242e878a1fb842a868425b18280620f9902e3fc8c4a182806208d806e73083720d887ae06988a62d18e1e39c8a020a6825a097a18a1aba5710fbc48e3438c22129a18612f9e9203b9dc20f884560a782968678d221828062394842a2908ede36e83e640d91363228c5a104a1690a5cd2208d867e394860a018806e3938a260f884720a581a60fb802237d882259b81310a5c3620dc9cc221c88b22288e162d18a0a46790b60a58ff2862829a1ab8e2a09685cd19fcd22182806208d806e7308e4e28983e211c83720d887ae069887222c88a23858b46387af9a30c8a4219f83e6009825a40b90323fc90ba0a4878a0be87de47747af0dc9cc200c81860528e1e19fa1a2ad58c32be6467f387860a01883e640b908a1d386ee86585ce3b8a18a18d867d0a7c48e12f9e92343836628940ef12384be7a48d0e28980960f88456182805640c8fca40b8ff209f80d60c682fe0188a1e3f0848e12f9e9234384a6861806218282fe015902e3fc9032394829e37d80863f28f9e09f87de1eb88b286787fe8688416c14a16a97380a2596897203b47af12384be7a480863088d0e594a8ba1eb8d262808c363958ede290429f282829d287c4560bf860a09f80d60c6805640c8fca42e902e3fc806212384be7a484a68618c223438fee8688c32105a16a02880f603b8a1e385b04e8678dfa5978d1a5994a1f1f7b01202187b223088b22878ba686789725964fef0188fc21f787fa1ff8df686788b2c044fc303d80060a44e1737da151115e146123a18d024c4726608c4e5e9a926012809201d8fee6848456108840a3fea1a6824a23e385a24eb5ca17a0f2813e1da8c5a02880f63f0903a3e6aba209786320faa1e13fec49a81ca19a868a18e85a87fabdf82fe02890be3f380f53fbde5e6649eae7a89d82108840a3079eaa7a39e9a1fe8c5a02882fe03d8fc63f38fbb42b91361e28d1e32342170859e9e7a484967ab4f0784ea15e125a149394e1ae123a255393dcbe1239cd137de23e123a199348eb0a81c4c0795287827744a43868848e89347b702187ae95f87b5289ca2612eae91289e1a6121a2190a0cc5a98c40970d9a071002c00a025848a11c80de12fa1a61648d45002c00a03782821078457777849a770428300280de11c8c46107906276a9dca108ad420249dd20a09de218484550a0c4720a08c7e30144577729dda3b89daa7788ef6282ad2a69f40970378472036a13a126a15e0258456856409711c849a8578d46377a1463b8809620de1621d3a14e1538f4e53d861e53f4097126a15e11c8d46377a16205d874e853854e3d399ae18799b5002c0de11c800a20d849a122a15e348a15a3518df6855a1461ff82123518da272e9cb20138ee22ee916e45c90ae3f280f2000afba02580a20bf9f9284da06a0f58e4e8548772310808e2908d4aad98a269674e4f013887e6634d2311c845520dc00a01380de11ca13a12fa1a620da0723518da237c8dde37da1a286aa19e3058c561ff8c8e45b902ac0e860a8634837002a13a12fa1a603580de11c8d223eea19a3518df237da1a220da19e1fe887e084954d348c472037800a84e84be869845686b800a84ea1a23b5a18e3bd860e547817669747c3316aba1115cdf235140db036a13a12da191036c492122a149002c0da00287c2b7180de11c83fa1158c06309c4223bd4c073118d4a193cbea39c44571268ec2b71804e035a23e108ad728938e161028c1285e8c5a0288c92a9680f50fec4720fe40db1f0adc6037847203683fb66090623018c4619340db86387c2b71a19a0028ec201380d6037847281c831a0bf80da1158e4e86b40dbb71a19a8698c1e108840a3a6400b11c80de1f08c26002adc686684228688c4603590620a0a0720c6a18e86b8a0a0bf8ede5b5400b11c80de309842231187c2b7180d6348800a890a23a418a0860c6a1f60bf8ede03642833118a21002c4720378c261f0adb211c8422b7180d6002a09681f8eda82387fa3518df620da08a21f9b6d)) (q (ReplayFast.packedGroup 6 0x183e20148482018809284f845685680960c6809e105a135027c49a7a2848284f877e81a82fe027a14203ba166be380a6184965503bcc323888372be6409f0bf825e177809e421863a19e409f105afe284d40970188092014849a7a283660f8409301780060f8805212680927aa836611c80825e9a25287e80d61dfa08e0c682fe1848a0a055809d024c0521268d0e0198422664406711c8299017c0060148482017806677184227764067109841e871405f0188052120800684f9dba10aa159001c3e2014849a120806200187fa01780660d99e89019c0660d99e95019c41e0d99d81017c0061fe80521208062017a06a76a841e81d405f018805212680927a280061fe9dba01b87ee120a13e01784568559cba72c80661f783e2307877e11c809603d80ee177a142388814239a821aad4a7ed086ca0276e887228d879204c90aa0a480ae40e8c5a9569f91050ce2201b83720d881422288b461ab85ce17180269958131050c06e069a7ee00ca65697040ef11c849a7a287ee1fe848284f805e76e87de33780ee280878239a81429fb984aa2da8a669641431269e8a85588ba1208db69469e8a855a13e017814237a821aa52915a3f9822220d421b1bbab15050d51a6a28222acba94903dcee211540ef7a287fa1fba13e01787e21fd87de03b87ee1fe8c1e1df9a7e54788120889a8e3f8914e44f8b562d4ab3e42c879103bde8a1df80ee0dcac0903be13e0a48c5a7a2805e76e9cae72d8c7a307847248482223f980eeae18db69fb8c8a21c916e42b879103bce7aa2d8eaa43096560b19a09025de8a31ea166be380ed024c0061fb87fa0f88c1e1df8052126848234380920258a0a03d9e96771a1c286d823a3b78612103845285b8872316919e42d90ba3e791723958d1a32240f70258c7a1079d8277280ef3b786120298ef669f40a70dc8a3d027d6623fd9655025e1d21079de1017c23608f9dd5001c3e2014849a018800601680661db805e126841e0fb405f12684820a59dc5001c3e2014849a120806211c80062ef8c5a027a13e7a5a16e020840e5e9a1b6771a1d20258612017409f0018c5a2ef83e2014849a01884720a480a601880521208cde12683e2001809e316829202681aa3158c1e7a2a16211580ee1e2b04e3498d1e8558dea1d3b04267d40ef42f8fce03d82fe19f409f3158c5a307809e0a480ee7a29f9284da16208a80c232d88e6243a15636e887ac1390ba95d917e45c90fe34a8bba3e3897d03bcc5a2ef8472029c40a85c9e8e02097a68608366025861281b409f3168bbe11ca13e7a59f9e0a5a16e0f4808205180c20fb97a686da1d20258612178a92681da1b22f4826e01140070f8805212684820188472001a13e7a5829602083ee5e9a1b68748ede303805f0d9a075001c05e0018c1e014849a11c809e10283f27a39f963248082051822a45b81a642b80ed027c06201780060a483e230780521268cde12083ca7a29f9284d822a030845632d809e1e290ba45c8ee2324409f2399e8a7e49cae72d8c1e1da887a34783668558c8e81a890e45a916e45c82fe85891322f090ae3f280020298d661e380f60868e8e281809e4468fd9017c2620f88c1e1da805212683ca018814295683fa45a916e45c90ae3f2878e1e28872017829202680f63e6828616d840a1dbde8a19fc36681a45b77a3836681b405f0148482018a13e85b805e10381f2ae99dc50fecc1e36d8c8d0fcc40a85c9e8e3b780825e9a1810a4c29276f840a76e4293104841e84d4263307903e3ee9049001c2620a783e23078052126848201884720fb829610783fa7a2845621c878a0d990aa42d90ba81a903a3fc91720fd83f2324800619c866e0a4429711ca13e7a580765e9a1b60d9a1d20a5a075098c3e230780521268cde12083ca01884721128542151853e09883ee36d8c8e45b90ae1e2887221e83fa0179e9608ea1c10fec41e7a29f9201b8236a0f43ef11c9dba760808277297a60d99de276a82973b786120a54263307876a02883ee45a916e45c903a2f08f9a42b8fcaae889eac13998e1e380f603c82c616d8e9234788762ac82860868fda3f890ea09888fa2c1876e29843ef0288c1e1da8c92323afb6347998e44b90aa42f8e7e40e8f9a3f3aba203d80f20b185b619c821a192907e3f743e3307805212084960188d0e11c8f06085a1ba020841e108840a87b9dce885a17601687fa0288c5a0a785427ea814608a81a621c998e42a90ba42f903a45c8fceae88c9219c80f50a7cc5a1fe805a307a32e9508d1eae342970198c1e0a78faac1190ba3468bbe45c8c85025cede307805a025878a3498d1e39291962ee409742d90ba3e791723928d1a2ee4053863806284e8d0e024806284e809686484ae86184228688296107805286ba5d61818f423b79aa5025c2968668c1e018a13a34383e20248422107840a86ba1a2770a16a3b78c5a3a68c0e0259e910f8c06284e82968668c1e01487de3438472684a18666480825e9a1ae) (ReplayFast.packedGroup 6 0x3c78f1a1878de64ae92bea1e4a17498926656a9729264c9923a88ef63c08e322ba8ad6a8f972a5c59722166949225caf265c249933a895da2648a0ba8f8f011fdc8c20458f9219487f628285925874a0b3e485921cd9996987983662792be1c2abc2be9901663f8c96a099851264d24248f95aa58747f704588c20e3a61e3e485921fd48c3045a61e3e48ea219489923bd8f0238c8ad6a8f87661d886fa1cd87f62308a0a582960698f9601282c6da26b9896618a97a61149af2d58f12af0901695191064508f469e78d0ea5a48c357697125c397222309709264c1163e489ae28189922828a1633292b9285cc3220d873a3329729282ccca4af4a071cd876127ac02e01082f6b2d49930e381169878f9226449af04587621cd8f92987a71aa8f899333287f5045cea219492b24ad961a045a5fa3bd98fa32f8caa987a9026269876613890339188c30a3a82619aa9a5045c6525868ea204594ce23080ea24048c33a888c2240e2c262e48c326494b6194961a04594ce240a61e62692b64ac8ea22e588c23d88b2a2d08f1a26b98e63618d824608c3261398fa3c0a826a8f91025c9a546a4b49af643897652d8d521ef81b623f90fa3f9a985264c9023548116533865258694b63a8a64a35f98ba6398ac661387be06d894623f90ee43c8c96433a8269c898fa31e8ad63c0497f03a87be06d8946087a71e23f490304594ce194961a4ad92b2187a87e22998ba2b180ea240a6826138e5e63e828ea0991163efa84e1cd9875240d4b6194961a04594ce1878ea23e8989a4ac92b6a1f88a662e88c23c68bc632788fb3c08ad639c48c31be990e25d873a5c98336bb0a54e9cc48a73a88aea3298f01045cea20458bc62f7879f39c8ad632a8f01045c58e1e787621cd80b65e9800e045840610e479f987989a4ad92b230c8836a40873a61d972698f984d194c8a64ac92b61e78ea2be7ab8630c8caa9a088fa23094ce048afca194a4d5230c79e22992b64ac8ea2be7ab8630c8caa9a0a87e354952a62e88c2485972620d873661da61e62683363c4990e1be8c7a52d857206b8976bef901640790924638dd26138f3e98a48fb1e788a64ad92b23a8af9eae18c3232aa682a1f8d5254a98ba23092165c988361cd98760b2a61e626833664386fa31e8e3252d8566163842a533831a06b8976555827ebef98e6405901e3608c964638e5a37498fa3ce8aaa28548c3a2a879f22994b64ad92b2644a93664392165c9879e23e88c2626a5ea1cba4ee61d8d7e1c581e6805866e61348c323e88a652da93664392b24ad92165c9879e644870a24088c261d82de3ad8666b568f6231b8d7e9a081e68058ee23b6a04a30ca051240c8a61cd9876230c8a6a4d990e4ac92b6485972664494b61e788c123ec8a652da93664392b24ad92165c9879e644ad361cd872e61d989a230d08261348a73e48f8e229878a1ab876e485972e61588c2535ad361cd872e0fca63e62848c32298f8e615876e1ab92165cb983a3e4878a0fb98a21c28f120cda92e1b8a63e405987e42487361a4859e97f43ef06ba5ea1cba4ee0fc8d5235f8716bab98ed0c4c312253913e0fb48a73e488c2229a8aa4ae48c33a8953ebe787722fdab5239c48a7a2aafd63e4ac5a3a8953e20d873698787f521dc9ae23648373a8861ea508f611fdd85261e989e98f97291f8c7829cf47ab27f89f22cda9ad1c7c08e1ea40ef1c78e960b18f1616880ed1ebd8821c198a51e7c1aa06b81ba53398e61e4cd7eb4b89222ceae251e2d91e3e3990d1dfd72e92397251dbd2b24b08f8e4b246af4ad92ce3e392c519fc3ba0ed8a9a2d0aa2d19ec992a3245eb5878f8a58945b764099063e298fd115d8c26318f8a62f445361f98823e280b9103c33a9d3afa201f837d0fed90a3df98fd0fcd87e61d8f8e62043ef63098d6ba798ed0f8c1b2abcaded0c0d1ba640429b63d8f7263c42979de98bd0a4c92a9ea42875cd8f725cc42635378f72536425f0cda4dd08ec0ea0c042230b28902a1840ef0cd80ed086c21a61f98a25cba63e64a421b02998765c9989a9bc9915029cf8e62980a662041430a3a9a6a0940f72d48ba103bc5ea9bd40a7a849731027e77a535409b30b8dd634f409302687fa03caa5a2ee408730487ee36b878abb28c85018cce6377a7dd014c7d6079400701880923438f06014849a7a2848284f8456001a1520d9a06a1d386ee8538086027a1421a185de1649a25027c06202480521269e8a001a152120a13e3438f0602184721bb874e0d8837272e9cb2029b04202740a7051822a0178e2a1738026a9981d9021c08636d8dc2856a15622ca689027c3debe49f921269e8a120a13e164a14e1dc99f6654997e5d48d263cca63e1c499aa85980ba67e8192312ad5a53ca916aeb409730da849024c006014849a1208092096a1be7a8a1f611c80825e9a2420d9a086184842288e8ede1079dd20c682fe3bd9661024c00601484963438472085aaea883405f021a506a00400701780d6))) (q (q (ReplayFast.packedGroup 6 0x63198b66228b622798f120cd911ebef4a5f1ef8a5e9764a43619adf661c4a37029aa4203b972e63b81ba1d8a7baa6a86fa1cb873663098d6628987e1ef892e0cd82caa824a1f03b899602987621cd845226bc9aeaf8962126bc66a61549972658f8a02980ee1d887361148672af89625145cb6a9b9423b08e851603b80a62e78a1e53589ae6474a1f0298b9e2658f8a53689af15c94b5265c532587867228180b914cebe2029451b5cc8f8a5ca423b029abe2029aa421458d7e07980ee9ee851a2808762a6a87361e4ab9a2db8bb239a8de214c962253598c2635987e08e985514ccee23b6a061146c0a6146851f46e9615146c0a603b8302029a7ba2e794b6a908d7e07980ee3b88ee619c89923ada6aa1cd95ae2ca87ce378851a14785328e6451b812851a7fd49931e4986661b94ba0b080ea251a82d145c0a61d8872e1cd8f56ac4a77a029aa2646eaa2235480ee16d84561148516371992264798d23cc8672b7d961e63a899ec12451703b8992029aa223518b9e52daa26145a6123358bcaafc8d91264cee2373991d145e3a6145851e8cc86ce81748c3ab997a51f3cbb202947bb2b180eaa0b47935cba99a57641435ca972e320971503ecaaa1e0892e1ef80f903bd1c6029c14264580a66468f76643a95e1e480ed1ebc1b21f3af32411478b3a98e9e1e2414303b80a6a5781421e4e8a62a68eaa148a6691e2ce0ea478e091dfc5a29014523164a8a6a158cca3a9998202d40ef029852203b81430508f7a3e49925050d9323e1992103bc0a614880ee6178f7a61640ef0298522a57a85638c8cca164a9521df80ee64c98aa1b881425cda97626b414364ca85638c8cca164a6be621876e19a8ad6050990903be85638c8cca1648abe3de98a603b8f169afac2e62087ae1db86da0b18e9619a85a22b5864a9bd990641e8b02a0d477f1bbac2d03bcf7a5cc98a603b83361c48eaab218f022b5990503bcabe1df8f7a62998825cc866a03b477f64c98aa621a63e5cd452361385225c980a664699163dd990ea57a8563328592586876e2b598fab0ba8261bb9102a4898991dbcf023aa8ea63a780b631397a630a8e711abc27eb1a452358680a6646a6be61d99163dd990e52d871a3a582c63c3a95e164a856b0b86da1bb984ebf0989a19a85a2192a3b241e907e42491da1a285223d443f3173865d045e54ea6140a71ab80a604592ca4b383f2648a8fe3a8876e5cc873aa8fa93d1dbc3f2648877e536876ea3f894a25b98f226598c51dbc3f2648a8fe98798a63a892ca4b38b4ea529142951a86262087363d88b4260f876ebd8a5fd1dfc3f2648a8fe98798a62d3897a1df9732a529142951a92e60f477f3a892ca4b3873a485aa2e58988a69e7867e1d898c645681aa1598fe6bae43f32d3877e62083f21e496261e297321cea6c6a8f98a660fa71a1bf992a19ca1f11e2c79258987ba5368b4e1df98820b1878a39e8e8a986992a629a64a1c0833663189728d347bb1e496262d3877e6208aa6b4d86fa1cb873a62997320cd985a19a82bd1e4cb4e1df83f262092ca4b39216ad3973264a8e8a1e294dab4d872e60f98a61ee81aa06e879263c47bb42098591e2c1f21e298a6b448d5235f983eae698f21c5aead1e2c2ca2a989e62df87020cda8628d3901a25389663fa98f21ee98d91dfd2ca4b3a5ea3ad87366298f6a3d8983e3548d7e2d098f2b4d94da25381b61db92165cc870abab476f589916299697310fcca022d392ca4b3985a39a8ea2987a64a629983e63183f2620afc21bf876e39c8bde2fa8e1ec0daa2ea1f98f25cc8d5224f82caa83476f98798a61688ea254fa59658943f33a8a64a631983e98798a636892ca4b38736285ad5abcd8cb235f962663c876224f916226440a704599064b292ce029992a3a88ad697e8e5a3c0985a987afa6629988217185a26168ad62dd92ca4b3a596589ab520aba66a0c682d20b691b2a36ab55029c11664186ae3b0876eb2796261df83f219c80a65cc873a9b7a6c6be2aab6bf698a5029d62619c838e1e2872e02998591e2c75a87c86ee1c098a51dfc1161ab8f966488eb61cd8f6a1d88de6055476f0458ec2641876e97aa6be1cda706629877e60f96261c2985a19da1f11dbc1161ab8f96648876e23097311dbcec20fc81161abaf5e1c5876e1b686ee616afc2629866e42085a2932851e8fc874e8ec476f3e5ac2e64846af0459915194ea2a43c4313bf0a1d5086c05a6634117045a9361e285920c4821a5c983ef1ce8761086c31204583ee281838e086984d0fbc6eeb3c4313045a9361e28f8e0c494d60fbad3e62843ef19481161ab876ea4d878a3e38312535983a2d5a95a230972e0fb9161285c736b568d7aa4043ef24a859a0fb98c2333812aa7caa7e3838d723108d4a23182550fbc93e25598ee32898d50c4c652045a95a3e3a9361e28b56230972e60e8abe0fb81ae628a932458a5464508311230c73a1fdc5921d841171948ea20458f9223087f62648a16a8b873a) (ReplayFast.packedGroup 6 0x1cc873a65d8f7a65c422f0b5828608ba66a2bea88108bc73a08b9a020fe8f7a67f43fb9ba99e508bc73a08ba6ea14c99ed08bcf8208b42871ce93060a183f916dc5323deabb514cda023e39a05147cf7a4c0422f0b5a4f22be822e4baa882a21422f2b9822ec1243fb4bd8f724bf4303adba1110a6d9de591995e2d78ab20a38e4619a906d0a5d1c69de99f10a1c2d665a42632d188a2a0042230b185a29994143073a4f103bd0d622540a703b809e08880a605099326328f8a9ee9925050c09e03b80a63dc8f7e631a7ba64840ef02991ba050809e088abe22db8bb2098828664298f6267898626694de03b992603aa8ea0a3985d0a1c1420298b6e02782220a1a9b60a642870278f725e542630278222029962a5848f7e266961d050c09e08880a6af88262050962a3dc9625098c2920294143027822205082863dc8f7e09880a69de99210a1c0a605091ba1ef809e08894de642a77aa88992603b8c82b24985d050c09e050823b03a8ac20b0a82e3b887a5050c0a646e80ea1ef8b820278ac2088828643c90ce20288063b28c82050823a0fe89e63faa6be0b180b908ec0a646e809e088823a1e0990a3dc990508ec0a6a6a809e0888239050c0a646e87de0278ec25c881421e0a9aa5c642871ef809e08882860298b6e2eb8a760888b9e93c81aa23d88fe212829652d88e657f8d5e649429708880a62e7a9aa0c098dd035ee82035888d08ed8de3dc98d903bc51e027c0ee088992e0a580ee029a7ba630809e0298b9e08e94b603ba9aa635822264b895e2648a769a898a23c58b6e9afa9b661f88f263b423b03b8239146c7be35581b2a5fa909115e7ca3fa8b0ea42430335894b508ec0a65cb823a0c044532b1a6ad08ec22264b823a0a5d91e3dd992908ec23a53580a6af88b6e9f196229eea9b62ec8aa2a6a98c263b892a63580ea1efa7e61e0a72908ee77a029422308e8456088423b14c823a36880a69ee829652f422316d8532146823a029aa420889732524aa229b2ae0e46e971a2ca8a725c88f5e38eaf71088c7de14c823a08880a6a9084522b991bab83a6b248494c21c78782079ab9a806445316d8b8a1ef851a2b0853208e80a646ea9aa11494da518921253082c22798b5a38e80fab828eca9d145b714c823a029a77a5314533146823a08880a6a908b9e07c85329ee845617a8ac21e494b60798886ae685b5221cd5207c80a65c795da1ef894606d80ea23fa01e76590f226c8dda9fb90ce5c6a0267938886ba0479314c845617a851a08e80a6a90aeaa1e497325c7970e5768b821ef8e8a0b18ac202991baa6a97225c689e638e87cf4469102b824793baaad1214c845617a82221e481b211581f208880a6a9085b51e9c1b225187be0b0a8429b34793584986e62482c2a18a4da9b34457115823917ac0a6a90823a9ee971607c822262c81b216dc1e67e9451b08e80a6a9080ee5cb8452535851a2b991bac12a6b29ee990226698d61c798c21e0af4a0799fb1146c0ee11494d6029aa425cb823a088a7ba58898c20b0a6ce3ffa54643aa81a63b845735f8a41114c0a69de823b08880ee029823a64a991e11594d6a888451115c0ee08e991e029aa425cb82221158b6a9b987ce588898663b851a93a98c1146c1b20b089769e8a6cd115c0ee08e991e64a8222114cd469db98d50f8ca729f1423b0298b9e52d823a097cade9f1423b029aa42146845208e81ae08880ee1158ac20f885ea0b080ea9b3825e4028fe2a618b6eb39989d0f8c0ee11580a6088a6e646e8b6a16d851e1e083e11c7c71e9f88319114c0a62dbace603baa2611591ba16daa221478782351aa4214682221638762b6fa3c61cda4523718452648989e9bc98510f8e1f6a3887a630d815508ed4d23e294d9088c23a029aa4203b8b9e1e4972e647899229c8ade2b9a61a1159622628833608894b61c28116afc94d5045c2c206b81160e9422303b879202989922b9962208e8ade115991ea90972e08885662e798ee250858e53594b603a8d5e0f849939f180a51e4c0a608e8eda3b880ee46e82221e484523ada6aa1cd8b2a2eb8a76199841639aa2511e4c0a608e8672af885e9147d8da3e298d108ec592088c22203b823abaa987e26b80a5088c0a62e794b608eaeaa029aa4226582221478ae69b9ae0e28d8b2a3d78eb2a1c81e60428406bbc451f3b98ecebaaad12029aa4203ba7ba1e48b8a290899228782ca19c81ba583960abef87be4068fea279851d264c0a69ee8ee63b68ee2581986661b8992a88a6ca46e986a2d280fa61c4a4328d80a5088cee63b68ece3b8823abaaad12029aa4246e87629eea9aa1be822228d98b263398e2287a6e6c128b2a24aa4e23d74a37b8aa9b5287d86e19c961108ecd5208e8a1e35f80a62e794b628d8ee63b68ece3b8aa4246e87629eea9aa1be872e1cd822262c98ce638986e1e08672584b04ab6f8de28f9422329098ae5c6986a088988d290ca4229797325c897162d880f9297c84a2e081ba0b28a5e)) (q (ReplayFast.packedGroup 6 0x8764ba7a6e86068764b871dcab522fd8bd239c4b0f1de89f62c1c35e3ae4ac31dcab522fd8bd226cce723bd452300e802e26c43bb2be8af247186820658bee27d877600e8be200b83ba1489de6b018eaa18aa8a6077846e367883a2778ac2acd893e253894a557483b04b8cd220e4ac375d9c92747ac3e154abb1148cbee2fd8bfe2f88bd24d991fe2b0819625386fa0078bee010803a2f8802e332a8aa93185924d487ae49ca402b0b80b6367852213f8e010eecafa4718682065801e010803a00b8b0e4d991fe2538b06a2aa4c60ee93824d492721c487ad2c1d1c61a08b0e2c143bb00e802e0b581e20ee4b0f2fd80420b78eaa0fc4b072fb8bf62ff8be22f48ac317980b9298cf7a4df4a5f182a1d5295c01e010803a00baca1290c01e010803a00b8f7ab284a0f24b8a0d28dc2c29a748ff40991e640790f6355871229588fd283cb6227987822aa927643591022228f322834a271799425287c19624f892a83d93cd03dc93203d4a03271a0f526bcb9a0d4a961065d406065940226b8f8e4fe49af26b81965008b6eb398a0126bc9ae4c74a033dc940926bc9ae4fd8196b7981965008772b1993fa3e3940526bc1965008a020108bf6173938e50186e226baf123e3abe24fe49af0658a0239b9402390801e2f488e696486f6911a11e177a411239e2aeb1285de17ca2c5065c9ae4d6931e06593f62fd8bd25018e7239188e6bc49cdab0148e70658bd22fd8e7226b935a3aa88e6be7924d239c9ae4d68bd22fd819639ca98e4fe93f64c794063918772007828e849a5ca4ef87824f588e682ea5929af86f6b43ab5e4a1920e0cc9001239c9ae4d681964fd931e5018e462f48bf639c828e845a98e4fe80425d088e617349b3078a4f126bc9ae47193f926bd31e06593f626b924ea5e940526bc9ae50281962fd8bd239cab4d26bcf7a50149972898f05225c58e1d8419747193fa50189ae47193fa5018196225462b3aa8995065c0422fd8682173931e50186e20658ad618a935a16889b24a1873a90286fe4b949b398f935918acea22fb8be21cdaeaa1d58f023798d91065d1c64fe94062b5862a4d68eaa265928626481964ff462b47193fa501862a26bc8e64e3462b4c785a21dc94063c486820108bf618c85ca1b691c64fe8b560078bee00e8bd21bdab522ddaada4ab846a964924eb028e3219a827e0d9862aac1906a343a9bd265cb9a0bbacb5264cbf62ff8bd22fb8be2179419706588e798788973de9409065cb564b987724e3870a0cd8896493a732458901624a909283dacce4ef93ba4ab897234d819648348973dea8aa502488f24aac1a4ee488733ca5c5210c1b267348077b19ef61239f4d1eeefe62e847a7acbaeb91e4c676a01471f0b087b9192cf8e50d46277d48ee27e145b71ef87824624533313af510fecd463398d3e2f18c4299d8d910c4cb7a0e043073de995d027c3120c1809e1ce83faaea99ed0fec312027873aaf68f7a0c4c09e67d873a6818f860c199e903bcb82212912203b43071ce83060c491c668043131ce809e0c199fa3e29a050c1c09e0c191c667c8f7267d43073dd8f7e47199fd07ec1fa760422f386ad9e398409f08babe2027429b7c59ec611d9ef5027c22e46ea9aa027833a2dba7c6a6d8a7693c82860a59ab60de4297051add632d42871bdad8108bc22e1ce85b667b915e679422f08bac2e0a1872a1ce998a3de99850a1c72a1cc828665686f665c85a20a59642148a4010a5c29a65c42871ca87321ce82860fe82963de995e168829b19a8312a1542973de997508bc73208b96360a1c2d62bca66a0ca8072472422f1ca997a1cc9966653873a67b8e963c583061be822241f91da3d48d52659994e088907a441866a0b185a21d986da9bd99ea2c08cca3bda7b2380409f1ca87321ce86fa027822e0a1829665992ea65e92ee67b83063a5829a14c99e6653822241ea522325a8266748ad621086f6332876ea1545331ce809e0a599ee3dc82850a6c73a027829667babaa0a1429708b87321ceac8e0a5829a14c82c618991c667c4627166af6a272a7baa6a9a0267191ba2ed999a66b8b863a599d62a880d514cc0babda996d0a6c296b23828608b87321ce829a3dc99750a6caca0b18e8a46eaa26a88829a1668f7267399de66899b62e080d50a6cf7267e42970a1873a47182963dd9a010a5cf8a0a1c73a681809e0a199e9035c92e1ef89e62d687823ed911a29890da43190f603542872e1822e1ccac8e46eaa26a88997267299da66799b20b18e962798ab22d687be1e0892e3ed911a2988c9643190f628388024758ed60a5422f08b96421ce822e591809e58d8f723dd963ebda9639027c73a1ca822e0a1809e189998a16385323e499fa1d986f60298ccaa15829a2b5876d189cf7a027c22e590809e17ac58e1d9409f0a182c61b6874e656866a0a1872a1cc873a1be998668185b61688e963e18f82b0c864a67d809e41ea856419909238cafc21a2862611da3b10fecf7a5914287) (ReplayFast.packedGroup 6 0x4d04c7b04a838e0658bee2fd803a2f88bd200b8f8e3e0945a1cd81ee73f8c371c29fad30acc2aafe94260fbcbee2fd8bfe2f88bd20fb4c2b0bb8bf62f48b6e0efa82ab768e620554b0f5048e3a51140d72be80d50fbcf8e1799445035c0d604a838e0bb819600e802e0778772ad4abe239b933a0fb882f06c9fc10fbebfa48940d704a82ee06580420fb8b0e0358afa5679235035c6820e38c2a03591fe47ea6f248c40d72ae8772ad4ac7ab0e859a20b8b823a282ca30da6f24fb941a03593cd30dcb824c8931a035931530aebe20109436567affd306c70a4bb4b0f00b812a0e3803a07c81de0bb819606c8772ad48e6e4ce9fc10fbcf82af88f7250c412b0fb812a4a7abe230a412b0fb812a0bb929e2c38f8e4a3a9aa306928130acf8e4a34c1b47b923a1dc801e2fd8bd200b83960ef927e04c928a398878203a8e3a78e4b0f9de8a574a38f8e4a749bf4a88f724a743ef04a82ee00e802e26f8ace0fb859a078af921ce86490fbe6be0ce8b9a1a089f62c383eeb148b762954b0faa4864baef8f721924b033e094592b7c9960294acf0ce8b9a1a089f62db8a33a90ac5104ac68227d812a2e38b6e28caa420ceac5128cd2923e2929d1d4c1b649a412b04a928e3e5929104ac2ee00e802e9af89be04a8a321ceac56be48a561d4858e0784a572fd8bd2398868201085d200786f6964af12239aafa4ca4a332fb8bf62ff8be22f485e6b1c942527acd5e7ef412b9af82ee1a0801e00e8be22f4802e29da4f210181e216389ea2bd812a10bac3296449eb29da6620ce8b9a27d8b76b1449bf2be852120bcf8e4df4813a8891baafd42f71ef93ea48a929624b82f5175cbee00e846e4bb855214ea185160c812660ac650fcc336b9843bf2b3ac550eecb7a1dc877a068af390e5c7721dd8ade26f882d0bdc3360b0a4a50bbc9ea0bd858207c83ba007802e0e5813206582ee25385d647186822fb803a2f8846e49183f206d84060ef49eb1a091c60ee858217582ee0e582f63a88b96b2d8ad607c801e00b8132065894e2fb8be20fc8406b0d89de3648f6a1ce8c1abc88b4e49f91624b743f33a88bf601087360fc43bf00e802e0788bee2f8ac362778d927fc9fe6151a0590bdc3ba1758ea20bd8a763c08ccaab842f7010802ebaa8f6a1ce82f50e5e91a17542ef1758ea24718bee2fd8bfe2f88bd20bba64a28942ef471858207c85d63a881960ee83961ceaa2e2d082ee4d99252007803a00b81324f080ea07892ee06d86fe76742ef00e802e0bb81e20ef43974948ea22e581f20078be200b928e0cd8396354aeaa3da89ea1be8aea4bb840604c93c2045ac3650943974a392520b0833606c839640790f62fb8bf62ff8be22f48a3251e93c29938a2528cd2524a382c20cd936627a87022ba95564f048ffbac92e105fe6be05f45d706591c60ee858230a8f161a087722fb8bf61758f2e3de92524ca8a562d28b5eaac940e4a38ad628c82c206ca63eb8d827e4d9901a40184524f0a64e509895223f4a570ee91c64948f1616081962fb8bf62ff8be22f485e65098a564a383361c482c298fae364d99016406a64e42490064f08ac6bcf4a571b8aab29af8b764d9940eb1b866a1688e460a3a9f5175d1c650c80421a08bf6173819647183ba1608c2a07c87722fb803a00b8f2e4d0925a2af8c362d28b022d3aab250681de295ac0a1c481b2aee9fa209f8b0e46a85d67ea4c372af894e007804200e802e9e79012450aca241da6be4df8e961c1822130ad25e50d934a516894e1a08bee2fd8b563cba79e45091469518c96a09941e2ddaab24a88c230cdad61307c93e25293d228094492efcbee2f8ad3636449cf1cead35160c582273923647183ba47a819600e802e2ef91ee303c73a078af912efd21a2fb8bf62ff8be22f48bbe3a88abe99291f2482ad0a06e87be24faaed273c582273ac325168bf61a08bee3cb8bd24b4a3ea35293f234992d21a08bee00e846a0078bf60108bd2173934a964ab6e8249cd62c38995273ec3230391c60ee89ceb4d8ea22e58bf62f4873a1cd89ea2b58e72a1548e7239a2ae17885f68294c1b4d7941a4a2a63e4c849cf2fb8bd23528ea22e587720078bf60108bfe2f88d9275eaeaa3da873a27a8ad62ba82ba39cab3a273a12a1799411303ec7aab88192a1fa3ea2d086f60c44a6345080f5160c582147858247192ed1cccf7a49645833038f4a2f88bee367803a06591c600b873207b8d621cc8bee1a0803a11ba1aa7ef844606eaa9e49985828734733358870e298873288b4a6335886822fd80422f8802e1748406298a202879863a85f4a632989365303d1c62ed92192efc5e64894bb73de92312e9cbee2fd8bfe2f88bd217992912e1c0a6b0aa1190eec6822fd8af21dc8bee2f4ab520ee8e72ad38f2e1868b0e2b0e70e99a461b2a28ef9148c2d614843bb2b08cca47183ba2b08b861a080422fd86321748bee2ff8be22f48ba6109861a1799331186c5a21864ba72e1a781186e9ba2e9861a))))) (q (q (ReplayFast.packedGroup 6 0x4ec47333de9449175c64203585d63de93b5190c03a00b872a078aa7916dc0d6481a61e2ed9235146c1ba35887222918a590bdc0f60bd85b648c82f6146a61e3de923516dc0f619085b51b1cd563de9445190c02e0bd803a19081de065894e2e786c67ed87322a6883aa2989dd1ccc19619086c600b82f600e81de2f89c8eb0184067e58beeb1f8d9e7efac3e1cc87423de93091d0c94e358855a4a8944a1eb87424f447335168d624c046c706c8751190ebee14645b703d85b6146818a1cc925d16dc0f6146877201085b62de86422b58a2e18aa5c21bb872a9a386c5190c51a2de85b601083521bba9ad16dc02e0bd803a0778196146801e06285b604c864206c9d9203a93ce3de93d1190ca424a845b72fb851a06287422de834600b82f600e81de065801e1de89f62f4a3fa14881b216dabbab188b4634f9fba00186b67ea84ba9649f91148cb9e2e9451b2e780d62fb8bf62ff8be22f485260bd80d6481801e27d802e1d093862de8522492813203a851a2e6833a175ac51146c0d6481819600e802e077851a49e452306580d6481894e1dc803a00b8522ad481de49e9392aee81b21eb8b4eb019fa645d86424d3474326aa0f50bdc2f60358bf62ff8bd22e78bee2f8ac7a149c5e64e843332dcac090bdc2f6987803a00b81ee2fd8bfe2f48b9e2fb8be217981963678332307930a51292a206e89ba7ed43332fd8bfe2f48b9e2fb8be21798f7a00e802e07b81962fb8bf62f88bd24a79cfe51181ba35889ba287a0590bdc1962fb8be200b873e101886e367872a0cc8bf62ff8bd22e78bee2f885e60bd8c1e4c2944a26e859a889852687042f73de82f673f43334df8f7a4e042f71c68d6288b40f703d82f603593aa2fb8bd2b1eac4e8fe8d3d062cf222e5877a27d8346a4140f703d93ea0bd80d64ea81960cc942a2e38ae620c93ca24b818a4a582d61cfa4ce3af418b0bd819603593aa4be818a2fb803a2f8802e0e381ee7ed89ca50e8d9227a433306580d64ea82f603d92fa06293ea1dc803a00b888eafb81eead494167eca94a1e091424f290ea24f418b06a81ba211929503dd3ea06580d64ea82f60cc942a06293ca49581962af80f645090ea24c80d64ea874224fd2960bd819600e802e4be81ee06ea80a7ed89c650e47431caa6a6a9e92fa06a87423548d6299f9451062c33250a93ea06294162ddacc64b1834624c8b524958abe21280f645190da1bb838205baee6513418b513833250a93ea0628aee3de8d52b449451062d3ea1e087722fb8bd209f8fd64b18d4a06243334fa87722fb8bd2b7faa2651383be4b18d4a4f2818e50542f703593aa0cc83be1bb82f60d18b6e1d1c042a6b433348a81960cc81b64be433300e802e07883311d0d44e2d5a79e45090ea1d143330cc929648a82f6495942a065894e03593aa5138b569e7914243a87423548747a9493ea2de89ae3c8893d1d0ea7a7ef92fa1d18d6251443330bd819603593aa0cc942916dc2c206c894e291aea50ccd22a49583325148f7a51343330d1894e2e58f22a588b4a9e79142abcaf32354874216d42f748a80d64ea81961dc82f64a5abe250a894ead49416a529142abcaf320cc85b74dd87164be433335487425148d624be42f7035abee4ea42ef2fb8bf62ff8be22f48b9e17940d703582ee51382f650a833216d929625085d624f494351389ce24fcf7a51445b70cc80d60bb82f650a944e065877201083363de945216d9256ad4893e56794164dd87020b2a34d16dc3320bb80d651382f650a8b560658abe16d9376a18a5464508ba203d894e4faac7a48a45b703582ee0bd942a51381963de94520e3803a00b87364be81ee30d433303582ee0bd8bee2fd8bfe2f88bd2a7a42f7af880d60bb8196007803a00b92560bd85b693a93ca0ccaa424a5aa2248a813207780ea146c1b2764433306582ee03582f650e85b693a93ca2508b6e2e386822fb8bf627d8be25148d8a3cbac52355aab20cc92960b0a24a14689b648a45b70bb80d60ef94162db944e0658bee2f493ea34e943a3458772a0aadda4f285b61e08daa92a42f72db80d60bb81962b3a77a9b6a9aa0bd93c924fc94e24f922ab0e93c92c7cf0a28d4a4f38e940d23dcf7250d45d700e802e30345873e392310eec73a9e24287354aea903fcf724fc40d70bb868227d80d630a80fe2e38b6ea6aa77a0a1ac520ee8362b72b0190eec3bea6a801e01085920ee82ba0dd43bb2fd8bd2398801e2fb803a1bd846a352933a964a2fa02942872db8bae29c8bb29dea9aa007803a0ee82861618dea1d381a63d78b420e042871a083ba1cd80422fd85d22fb803a11b8bf62f483be398a9aa0078beebc4933a0a18d4a964a2fa23992a50eecb6e2eb8a722ec8f6a04acdea1d840ff31e94323c480d64948c2a04a83360bb86820658b82306a732405901e409909243d83ba4f8884a03f8b625038a362c7ac564868a4e2b4859a4f0892e97685d623d43bb0ee80a6b3392ed31ecc7a04a8f8e4dfaa12) (ReplayFast.packedGroup 5 0xbd928e065851a1be87264bb936606e82ca3a591e23d4451b0bb83a2035939a1bb8f4a0bd928e0658bee00e8be200b875e077921a06c92ee367872281343a30bb819635892ed0e4c2ee50c4353001a1c90bdc0f647182ee035939a1ca83520bd803a00b81e20ed42f70bb80f603581962fb8be20bd939a0d4abee1caa61e996925250d93664bb8d9e358871a913866a4ca42f72b88baa0bd83922f48bee2b88baabda8d3a06587722f8aa42362944a516aa26204ac3e345a4ad0e4ea424fc42f72b88baabda80d60658bee2f88f4a36282f64f98f764fb42f7bda83a20bd851a0e493a23dd93b1146d2f23dd93010e8c92a9eb43932f48bee2b88baabda8d3a18a8392270a7ad0e4c3924db8f764df43931dc871a0e488f23c28f0e26b8b661ca941a1e0a4990e4d3c64f3872a345a49d0bdcd56b1042ef03d81962fb8be20bd83920bb83a2146852216d886e367873e2f8802e101886e2d4893228093d22ad930a2fb803a53b8ba245090ea84381aa154855eaa6a16a162846516dc52221b8b9e2fb8bf62ff8be22f4af29148c0d64ed873a2ef861d146c0d61468f7a4ec451b0e482ee3de8bf62ff8bd22e78bee2f885e61caad3651143a3035938a0e8886e4fc43a3035938a0658bee2f88f4a36792e2358872a1cfa22e4b8871a4d542ef0bd8b9e2fb8bf62ff8be22f483a20bb85e64f942ef03d83a22e78bee2fd8bfe2f88bd217982ee035a61e4e842ef06585220bb944a24c851a4bc43a30e482f603d80d60658a024ee86c616d83a249eaf424a88d6249a43a306580d603d82f60e48a024ee86c628085d6987861ebaa93864b686fa4d387be2ad81baabb83a1175c5d64ed851a4b645d71bba6f916dca0216d86421c58ab653b85d63de93ed1c5ca02bd093d214692dd190ca0219046c728080d60658d521c585b5190d28253b927d175d3f23a88f2223f45b74e293862ada5da43a8a610e4c2f603d80d606585b617586420e487164e293b249e8b523de86c51c5e61e2fb8be236743932538bee2fd8be22f483924a793b2bd0945a1469cfd0e4cf7a0e4927abd092a10e4cb5625386c6bd093f24c28392bcc9142c0ca94a497b01e50743931c5938299393d22ad91760e4a8651b1c94e4e293b63a8a85e450b03244f924a4e18cc6ae146432e780d62fb8bf62ff8be22f485262e789da00b803a077819616d8bee2f8a61e362864206c8ba5190c94e2e78bee2fd8bfe2f88bd281685e61b19449175c64217580d6)) (q (ReplayFast.packedGroup 3 0x44838e03d819600e802e07783922fd8ec22f4b01e39890de20b439348c8f8e48642f7af880f63b083be0358b6e1bb83461d142ef251a845035c0f603582ee4e68f8e4ec42ef0bba77a0bb839604480f60358196af89386481894608e92490bbc0d64e880f63e293b1044c2ee03582f6044939a2db833a2e689f628c41130bd82ee03d811250c8f729b19435044c1129a882ed0bdc2ee03d8f8e03593b203d8f823e3a6c651642ef03d8a56035927a03d8b6eb3989bd03dc0f647182ee03d80d64e682f698794350bdcbf62ff8bd22fb8be20bb8a260e882ee035939a0e48f0e) (ReplayFast.packedGroup 2 0x19703d83ee0bd80d60e88bf603d8ec22f48e6204483ee0e3819600e802e077851a20b8585146d0de03d43ef0bd80d61bb80f62fd804250c8f7250d872e97aa5f50e4cafa0e443a33e38f820fbad3e516439303582f6))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,18151611834377),(1,44620333),(2,14041628039693),(20,4294759097229713034),(21,20080730589705),(23,1182643179879544151154829),(24,16868412056236),(25,31316056621),(26,6909078241572869),(30,3843905801405678745),(33,1108807944036473145860),(36,1108825956158499721732),(37,16039071025805),(38,16455826002604),(39,50150958),(41,88108),(45,15973836480676),(46,32260022326),(51,14321487269511),(53,54101690),(54,12942121654797),(55,14042440212525),(59,577126495305366597022732),(61,54101624),(62,2093335735418264137),(63,8950875489104460),(65,8493547246921873),(67,27017947271),(68,54101534),(69,1043558275920834343441),(73,8493269950734988),(74,32409232062),(80,27824827537),(82,8811378329066123),(85,64082041),(87,17209454042763),(92,713739135547895835644922884),(95,32253993014),(96,15487969608863),(98,34279360187),(99,4258302786530480685),(101,55680195),(102,16451657373322),(112,14321486209675),(113,6838846670840452),(114,14321487258247),(116,41759284),(117,2051559021878282118803),(121,27690344591),(122,4476025956689043471),(126,4935164522405384),(133,16243074078765),(134,22279223282185),(136,5588619562386745881),(139,8953906156906678),(142,2182562408059122193),(150,51726893),(151,115401),(152,605513308098748817856338564),(153,6838846670842509),(158,173),(160,2165675699790695942),(161,66940527),(164,115281),(165,7262022546824845),(166,3176526769723300364),(167,1967268544432590345),(169,5174534687271180826),(173,7507624615810182),(175,813190148403008123929),(179,8636831934535845),(187,1588051654918547473),(189,59088067),(192,4257672156356309045),(193,17471549761582),(194,9857679023157780),(195,251872878025808138563233800),(196,27563996300),(197,31854777994),(198,40183944),(200,22186109061),(201,33460398215),(203,7826077119501962),(204,17139791923348),(210,21380015758),(212,16241463418925),(221,49358988),(226,62212749),(228,54101657),(229,32405557955),(230,19662099985430),(231,19662099985422),(233,10066995192540174),(235,21381065870),(236,25543128214),(237,25543128206),(238,34267280537),(239,33345088195),(243,22349965480520),(248,126689),(249,20079522630148),(250,16860746438821),(251,54101600),(252,2038411621419466262),(253,20217228447238),(254,16524814669969),(256,586227236880787359408919684),(257,30917873286),(259,3970358226380991632),(276,9856644067895313),(277,1018473647945519507741355025),(279,25009673866),(280,31455795371),(281,31452124810),(282,16105367230090),(283,31455794826),(309,14041767813261),(311,16105773553293),(313,31858448013),(316,27831123601),(320,7507628377325204),(324,16243074877580),(325,59087513),(327,26205798958),(329,586255627069774972827812922),(332,32939009701),(333,11704359477805),(344,5444222691562503697),(352,15490522110117),(366,16448427742887),(367,16799288586860),(368,25012299413),(369,32529542323),(370,32528492178),(371,32529540754),(372,16655125669522),(377,4367733418503521393),(378,96401),(379,8597928101834805),(384,15410238111790),(389,8600954972960825),(390,33484291800),(391,34290916542),(393,8600948530538508),(395,548607702689322720577556),(402,34150123129),(403,32945064148),(404,3092013497195602152516),(405,25549431974),(406,8811239547181722),(414,16593392080073),(415,34275409550),(418,11052161512006698),(419,32935873173),(427,49293837),(431,2309849960702910756523),(434,16105769883291),(435,32125832847),(455,1876317633397928465),(460,8953349390262369),(475,8777776117145772),(479,4401784033938271797),(482,1178151849150684171165858),(483,11406619797654020),(484,2183829940423897622),(486,55939717),(487,8777846588296932),(488,28368791186),(489,6362500580910572046),(490,29583308952),(492,15696547383940),(493,8600682262505613),(494,896327513966534466572),(496,20217633197577),(497,12803062398519),(499,150076599910057313477031398422),(500,4439684908055109270),(501,4294759446736347274),(502,4602484304986602658),(504,850138490570293909512),(505,293118359199224309131521044),(506,28494080651),(509,123582),(513,4257390680292219404),(515,96305),(517,4439755275993715350),(521,31328406153),(522,11970669802986004),(524,30251779729),(525,4602448570858699938),(527,17139119787144),(528,4582913866894942735),(536,16386830994574),(537,7297136859622022),(541,4259152724754768524),(545,31854777999),(548,11688643994617868),(549,97425),(550,32274487485),(553,8989296944317602),(560,8635318493599909),(565,1135548714669354949615756),(568,31858448555),(569,16791486146613),(573,8952249878639200),(574,8777846588297444),(576,4403895599917593),(581,16383207118022),(582,14321487285390),(583,16383207117966),(584,8495816743920270),(585,16383071587470),(589,8458432378346030),(607,1984368424414622225),(608,34290891963),(611,4348767320194761873),(612,58820209),(613,16243074091053),(617,8740317803113018),(620,17143691331796),(627,34288778897),(635,4258024827678390317),(641,66940592),(642,17556951388319),(643,1154455513346898949663),(644,23376050819604),(645,8988606929137314),(646,1043829303344244231188),(648,8742592419305644),(651,16797136956100),(653,1126911498020117295633),(654,16796599290004),(655,16797136160916),(659,4042697770113755744),(663,12239193524757),(670,2310138262135676155022),(673,4259257238720895525),(688,33484255892),(695,16243074618532),(699,3876132708717076),(703,16311525660298),(704,17480952115809),(705,8811376984816277),(706,4584398358209425424),(707,8458844034624112),(710,26751087758),(711,2316726490774383374865),(737,8316454204688524),(744,24202299093072),(747,59095256),(748,59095248),(750,24755147166280),(752,7011619336587609122),(769,307493627059002218614988509748),(776,10068167183053329),(777,33484268197),(799,17144088971821),(805,213845),(806,20573396108),(813,14175577119366),(814,28479633972),(830,17549015993494),(833,27291375242),(834,8812479994763946),(844,2236405857767107429538),(849,32274487468),(851,12806297311397),(869,34154340046),(870,2310156698885835814059),(905,15409432805422),(907,2356454056204054389922),(922,65137364),(925,32002907853),(948,1989234463802587969233416),(954,8457054238828587),(957,65399016),(959,4494255456308529801),(982,17005985766591),(983,34291182830),(984,34291182782),(985,34291178686),(987,1182643179880021425981485),(1000,34290130107),(1001,151309),(1003,276136600307031751799606276),(1004,8847524773337740),(1007,221977),(1010,207625),(1012,201485),(1017,221969),(1025,215833),(1032,219935),(1034,201509),(1038,199463),(1040,16861283309733),(1045,211759),(1046,7659993914521965582),(1047,221999),(1048,30646815381),(1052,6266673246263851),(1055,215863),(1056,4261370867760654),(1059,211771),(1060,213819),(1064,188199),(1065,25010984589),(1067,201541),(1075,215881),(1076,217929),(1078,213837),(1080,217933),(1081,195405),(1082,211791),(1089,213885),(1090,215893),(1092,219989),(1094,7444104811786046486),(1097,7732475925962986522),(1098,567737463705964634997794),(1101,208745),(1102,12530075127439),(1103,24202299085329),(1106,55918233),(1108,220001),(1109,17555867407561),(1112,1750639123141246489),(1118,21380014731),(1121,1016519721563463126084),(1124,17141943347917),(1126,4439367835568378503),(1129,6730611074864262),(1131,4584114273770566686),(1133,29979405375),(1134,115413),(1135,16040145817797),(1137,127713),(1141,11760322838567497),(1143,3970215149742133894),(1156,28491950096),(1181,7444350964144305695),(1194,8458294292183661),(1233,28628822156),(1242,3064414558519884536337),(1262,7262026318266961),(1310,11759150042456590),(1321,4330926565714339917),(1330,49378975),(1338,16655527532178),(1354,33484804761),(1355,65376951),(1359,17556951386777),(1364,8458432946446417),(1377,17552509595286),(1378,7895474917122637),(1383,34273571474),(1384,33466692244),(1385,32530851477),(1387,17556532189355),(1445,14595412521561),(1473,17070922197520),(1507,14041896524423),(1508,6836922119430797),(1513,32928516740),(1544,3826100226458150942),(1545,6556808622396967),(1546,28485937710),(1547,17074698119792),(1548,6204153847111725),(1552,32274501292),(1554,14041888381492),(1624,1626381703966952278029),(1632,32928516757),(1636,8315629294606860),(1637,49901219),(1647,4042479850026181135),(1648,13081982620812),(1668,16241463417357),(1697,8951415983895157),(1710,32123213455),(1758,8458432382542353),(1815,17488096063585),(1822,8318861532272685),(1823,16247773284397),(1824,16383207117454),(1826,3716533751274545679),(1855,8530729332963374),(1886,16520106039405),(1926,8740314045278750),(1928,6202088480580111),(1936,6202226479473166),(2012,4403689498477889548),(2013,1116288797296149154519564),(2080,8740314044197406),(2092,7330603511881781),(2111,3212766661833941013),(2113,8597928077978133),(2114,8740314045016606),(2211,2291222503841972131893),(2218,297672465148727416129361566250),(2224,65400009),(2238,4403828865614538797),(2251,969825696179090625028),(2259,1750392832935080982),(2260,2254760445845004642853),(2277,2254760801820231104557),(2296,2309813790617566261896),(2315,4257672983957496877),(2331,1921998830070982023740),(2348,21244223109),(2349,32528492181),(2351,31586339477),(2352,49888918),(2357,33460399240),(2361,8495681052187332),(2362,59087561),(2363,34288008379),(2364,41757838),(2365,27836912270),(2366,7508384828440209),(2367,13353362459780),(2368,8425243860378778),(2370,8847113526539938),(2371,1088250721305268557792410),(2372,33733826186),(2373,6836921314907270),(2375,17139651929753),(2376,41755271),(2378,16589356606094),(2379,17486887374030),(2380,31858448015),(2381,4511425704489997978),(2382,17209454057099),(2383,17074673212009),(2384,20217631100425),(2385,211743),(2386,4474618169488599049),(2389,63530651),(2391,6733227524708517),(2392,32123213453),(2393,16317309628629),(2394,16861685962389),(2395,27295045803),(2396,32932193938),(2398,8742383976032916),(2400,3699790403672807046),(2401,28506688165),(2402,16731107346604),(2404,30646815364),(2406,30646815371),(2407,8354875116201114),(2408,16524529194661),(2409,65392839),(2410,17487425036006),(2413,16524814698668),(2414,4511953607518925965),(2415,32677140652),(2416,32931145362),(2417,31452124815),(2420,25012299410),(2422,22967089928777),(2423,4511425704497862283),(2424,16868142848172),(2425,16524545476653),(2426,66942647),(2427,17487022116011),(2428,65398485),(2430,33484826837),(2431,17549015999641),(2432,51730597),(2433,4902736579635454472),(2434,29039080084),(2435,4602449191089046690),(2438,66972859),(2439,66974395),(2440,1116585389422719347036301),(2441,4403895196725782),(2443,293094673543910906301551172),(2445,2143215012239865051183),(2446,29577264788),(2447,8597867883039),(2448,694500361945418717387303944),(2449,28637738137),(2450,33484825289),(2451,33483494071),(2452,161567),(2455,4403894786731016),(2456,66928278),(2458,33460399252),(2459,4602202831495201954),(2460,33738008716),(2461,27836909713),(2462,3970782161138690185),(2464,8989294401258658),(2465,16245362620556),(2468,8777913827689634),(2469,181017),(2470,17555867672259),(2472,49102486),(2474,66974903),(2477,33484288183),(2478,17487022105231),(2479,93855),(2480,49903280),(2481,66942623),(2484,196431),(2485,29577262101),(2487,66974879),(2488,8989020060222626),(2489,59095193),(2491,6128983214411520585),(2492,4406369501080095),(2494,63273105),(2495,13449173369910831),(2496,16452047937679),(2497,55930521),(2498,34291184318),(2499,65398935),(2500,26749511816),(2501,3027305320353377849926),(2505,4263160526942742),(2507,33481142455),(2508,19662099985433),(2509,16248049867459),(2510,1876493624795238932),(2511,850138279326084241416),(2512,195413),(2514,6836920374336134),(2515,29577264780),(2516,28628820613),(2517,5588619561984085017),(2518,8777846453809353),(2519,8318658069502604),(2520,6626779440683053),(2521,23932512403),(2522,27555080337),(2525,1922161172281818157702),(2526,63292049),(2527,3500503713500958852),(2529,33481125529),(2531,49888921),(2532,32529540747),(2533,25011509419),(2534,25682598059),(2535,24202299088921),(2537,14536653850295825),(2538,115408),(2539,65389264),(2541,16863704746628),(2542,63292105),(2543,8316995348240969),(2544,6836922120737924),(2545,115416),(2546,2649236575264828042257),(2547,548792224456107534854156),(2548,6146716136868451396),(2549,25009673871),(2550,4511883240118262426),(2551,16868546303148),(2552,14595962014345),(2555,3681986010541005449),(2556,5911824443227778568),(2557,7568867561991580686),(2563,1206513730503195102030862),(2566,6026877271229082641),(2568,8847524772546700),(2569,23381421615641),(2574,30248350860),(2578,15695473642125),(2580,19670831480345),(2581,65399025),(2582,65389261),(2583,7448935515048132113),(2584,38401764895),(2586,27287956622),(2587,7226149641728657),(2588,64828040),(2590,8777570231616674),(2591,34291184366),(2593,40183953),(2595,3699790403672804484),(2597,30917873295),(2598,2032968233056112547972),(2599,7473339381654148),(2600,33484825304),(2601,33484825241),(2602,34290918041),(2603,4476027878284247610),(2604,16864778488452),(2605,64828052),(2606,14595962014349),(2607,33191962760),(2611,29039080072),(2612,33753787108),(2613,15145839962251),(2615,8318657663932555),(2617,65137383),(2619,6905769084883468),(2620,1071499419523797518348),(2621,2093475991198667276),(2622,7189451021032073),(2624,8987851014893218),(2626,10068163423644689),(2628,66942642),(2633,30646815373),(2634,31854774925),(2635,19661701529105),(2638,4602343361617167522),(2641,17555867409094),(2642,47270111824),(2645,8316453904472613),(2649,14041897312397),(2651,31452124813),(2652,17058566029870),(2656,32123213450),(2658,997784500822728020500),(2660,7047339142091398),(2661,4257602198841612812),(2663,33460398227),(2664,7469548514339352),(2666,63292109),(2667,7755155661992082),(2668,16792832002101),(2669,32405567695),(2672,6147316337618237500),(2673,302808655186044299513190937),(2674,32931145365),(2675,33199580821),(2676,33735136906),(2678,5588725115503012377),(2681,8953905211818036),(2683,17484860682810),(2685,548644650502140644844564),(2686,8595172863797785),(2687,57767572),(2689,29577259155),(2694,4330502978862878744),(2695,3140422522195614425113),(2696,59087505),(2697,59085457),(2700,17486997156368),(2701,8458010274095176),(2702,8953350060302408),(2703,66957983),(2704,66962079),(2706,4584116884305395736),(2707,8953343617843736),(2709,4331880128472752271),(2710,185097),(2711,4257600674257446925),(2712,4584399458793472536),(2713,49888915),(2714,10877042234505),(2715,5174429134292280346),(2716,33350342356),(2717,17488072983064),(2718,25550470798),(2721,4602061611485199522),(2723,15147331820165),(2725,15409432805428),(2726,16378901371951),(2728,1922197201079376878724),(2730,8952240482336820),(2732,33612203679),(2733,17549016788147),(2734,8459659273093172),(2735,33350345965),(2736,29577279116),(2737,4494257245971907746),(2738,13081976271924),(2739,17488064594484),(2740,55932564),(2741,27405892148),(2743,2180108496390536846893),(2748,14538715573272081),(2751,1644936749329871821354),(2752,3212766672973224491),(2753,4257672570829038637),(2755,6836921314120841),(2756,32126884011),(2757,7894094069127723),(2758,2254760378779105778212),(2759,10866148535860),(2760,16449370936973),(2761,17484849672720),(2762,5992632055781900),(2764,6624298947344396),(2768,17556679805063),(2769,7297072978272909),(2770,8953903045459992),(2771,34290919577),(2772,55937177),(2773,31326309001),(2778,17144229513944),(2779,8315765919869461),(2780,23664078479),(2782,16315023724741),(2783,16455819415183),(2784,31856088719),(2785,33484820633),(2788,8459659542327920),(2789,39489129999),(2791,14177456166025),(2801,8318859893299725),(2802,25009673869),(2803,3356741605425482884),(2804,17486999241240),(2805,8953905211830384),(2808,115353),(2810,4530145099213014178),(2812,59088529),(2816,2179892323958459750954),(2818,17140733544596),(2819,29046966420),(2820,33476151444),(2821,17555867403921),(2823,8315613968881189),(2824,8315629272586789),(2825,95920),(2827,123580),(2829,33483476104),(2833,17487013709454),(2836,4583483298533962906),(2837,33342728899),(2838,34290913433),(2839,59093197),(2845,4259185498831222829),(2846,32400311953),(2850,31858451115),(2851,30253334161),(2853,4259610603434612873),(2854,34290362002),(2855,64072345),(2857,33468270233),(2858,2179892115261703333900),(2859,65874060),(2862,2180108500249846241806),(2863,2180108711771348426797),(2864,8457045773939757),(2866,8456776678957113),(2867,5660923447027194394),(2868,2217217242806245169680),(2871,2217904611242115932302),(2872,33350345893),(2873,34284615867),(2875,8953347644386928),(2879,3147369736308729855514),(2880,6129158860989295129),(2881,7469548918073880),(2882,19661701529113),(2884,66968763),(2885,3915962844336166020),(2886,1155105052590593053196),(2889,8811377389573274),(2892,8952248663047711),(2893,63274129),(2894,7189454645172868),(2896,31854774916),(2897,8811239547180186),(2898,16317309627028),(2899,33350313637),(2900,8811240487490714),(2901,16524537586317),(2903,2179927578348851841556),(2905,7189798242556548),(2906,8672011197443750),(2907,8313700577473049),(2908,16237696440345),(2909,65137387),(2910,17488500085946),(2911,29175148210),(2913,14590714915474),(2915,29173310630),(2916,2309849960700758283930),(2918,5048292744135714824),(2920,32529540757),(2921,34157218490),(2922,10877042236038),(2923,2179892323954302148141),(2924,31854774933),(2925,12523619512857),(2926,8989227832695505),(2928,14595962014396),(2932,10877042236041),(2935,7297070828166278),(2938,155560061304210979332933854762116),(2940,65137315),(2941,2183831177381321289),(2942,4902630614198654984),(2944,14183645927050),(2945,7473259769817678),(2949,16798347274957),(2951,7472851218407561),(2955,34288812751),(2956,11497396838026),(2959,8318657934729868),(2960,16588954739342),(2961,7257892910022159),(2962,3826243859171543568),(2964,8493544826542216),(2965,5174429134292276250),(2966,3064108490491448300100),(2967,6204150617763885),(2969,16524543875235),(2971,16589351363212),(2972,16311928313499),(2973,34288791185),(2975,1135558118185583730317452),(2979,8315612895136269),(2981,29581191308),(2982,8988604112669841),(2986,66968759),(2989,5048295564588626452),(2995,8390194910039181),(2996,3716041170065563663),(2997,7755433908709509),(2999,16383207119502),(3002,7332601489341584),(3003,593509181806789692465687180),(3005,8953343618630168),(3006,34154267188),(3007,8742236311306768),(3008,16247378249356),(3009,32946903764),(3010,17144227934409),(3011,31317904021),(3013,33481150168),(3014,32946890917),(3015,14596888930948),(3019,27563743892),(3021,33483484825),(3024,34290916539),(3025,17487022085799),(3026,8739896604500495),(3028,32943220915),(3029,33483501751),(3030,21918982287),(3040,13012050987653),(3041,64342227),(3042,33737496747),(3044,49888910),(3046,8636831934548116),(3047,33484826777),(3051,17273598334602),(3054,18151609473545),(3055,19661703626254),(3056,32932195507),(3057,34123072052),(3061,34290876057),(3062,13080635930168),(3063,17487018130041),(3068,8459666923503670),(3069,4331349740255232058),(3070,26204226094),(3072,12528854024758),(3073,8736598091153950),(3074,27687461007),(3075,8777430504675472),(3076,16863704746637),(3077,14041901506701),(3078,14044990873741),(3080,4403895196725768),(3081,3609503721126662664),(3082,1172487221121784240671),(3093,33484298981)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s30685,get4 s30685 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s30685 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7be4fbb3eea09d413c6128594fc326889193afcfc23af441b1068661411e3b28a684a68ff5037001a1fd40ced325e64ebf3afa28940bc95a1e08891409dc7e2d1501b001901e406a1c9407c006869501b11da15d394ebca193ce52193a15e1289ead394e13eba39e95297ca5e39443af117a7d605883ad404c07610997a63bd500f11fa0de83c85e2838500b12ca335400d002831a37a17ea349400d00283685de8d8500318485e28304ffb1788ff13fde0d682f84b27994ff38d19f0e12ca3ad3fbc4827e24feb3fa847e126a0ed3fade6a1209e813f8d0622f3ada13f5c4621178bca9664a7bb508a2d298cf06be0a59128bca7a29848c32308a2d3f4e41691285e29284fcf3aaa70e1994e533948fce12f99613f3debe1239eed3f0ec223f04fc77b8847e8a04fc389984828af4fbb3ae848282d4fab3ea8fba71c4303b5783013eecfba1299d3e1769d553eedd2a1769d253eaebc63ea8fb774384b27394fab17684be74f4f9fbeb8b453e6cf9a3e7a0e217ca3b13e7c60a176a0dd3e6e28a83fa09d3dac5e273a4f531829c713d0c62a8a24f3b12ca2bd3c1cbca2f3a79211a4ee70cdae56a184edf313a925307cede307a0f93b7c5da177a0ad3b3c48e83b4ebfb07a3393aee0d682f84a68264eb321287513a6e24e88f87ee8914e9387fa146029800612fa5627a64e8f3e4aef501ee70601e42bb46eabe20ae4e7f2f7a5a939ec59ab944e6f0cea751395eb0e0c64e53297a2928d0848a7c74357119888e11883562d146cb1a786cab644e4f6849991392ce4a393a26e1269ecd393c4be1239efd392df6e8b9848a8e74e17201849a12fa26537de37a3b5a371376cdda37da3c2176a29537dc60e178a285378df121789f21376e3d68a285f68ec4dd72ba8ea29d6478ba1585921e28f01374e87a3bd4dc705681e136fcfc63f4817936ecb962e48d9536bef863bc4d9b3e39959362c0a6361c0067aba1a6122a15d360c0be46944ff31184fe4184d6f35b96d1328cf923284d6f3e296d533eeb1e33e9761359e7de34f8c46a6c4d2b3e49a8d348cf1a3c7a66eaa14d174cd8d073e3932533ec7021c29935333e7caa424cc73e39781329eaba6a34ca33e39a99327dc3a02ea6f25fe4c8f5e08f8e5de4c871dd80d620e8a1e35f892526ac73626a4c7b1bfa3f130dcc0e9ad4c3329d8c0e9c34c2b3c6861eb16893eafa4c1f182a29d26ac9aa567a5fe1d8826e1048319045c70a0454c1b6a78f966a94c0f30c8f012efc542154a3292ede306157a3dd2eaee7e35147a327f87a12e9c986215a6229d74b672bca6b5134c4d20294b4b3168c8d26fc7fa26f4b033778ce6364450714180a52bec63a4c34ae72b99d0a1259cdd2b9c4ba1219d212b8ca66b544ad3317ab964288d6d2b3c47a7d94abf11c84824189e652adcab62af9eee1259f192afc4c2126a33d2addf1e8d084928f64a7bb97a99611fa375298ee5e8f34a5f29784a212c847e89e4a5f2969eda11d9f05296c4821299eb9295c4a212c9d09293c60e8d44a4730faf85290cbc62f28d8d28cc97225e9b69289c9f2b494a1f00b803a0764a1b2aaa6ed280cb7aa26496b280896a2589559280d54e25e9b6517fcb7a23645ef17b85fe841a0aa183a11d27dda821e09a4527ada8aaa59a8d275c8d627845ff17ba10617f860682e46c3182a0c91afc6c21af49cb7daa2de12fa4910a6c29a272a28a11fa265272c4a2122a33914dc53660c4993b9181aebb4451f27292ee147affa4be451f26480d627589a21de877600e802e147930a35f8926187873a07649d726488464c2851f272851e4bb49cb0358992266ae2e4c2a7ae4be8f724c049934bc930227291c626449cb3e292f9264c9924bc478f1fe878d271cdf2b5549c337aaa5526fc05a8cb49b71c0b0291ebc7be1eb43a32d883a103ecb5a03e42ef2b182ed26bc72a9b0467f1ce867d26ac2de33e498f3ad95ad250c6ee532493f3a8953d1d1c03a1d14933136a5a1026cce60264227089add11d0c77a1d048ffb1180d523dc4e2b9c48f3059ae01223c166341486f2dc9191211e69a035483bb0580d520be736035440366584010c3cac60c3481333f8d991f3ec7a26347af2aa8a191e7cb9229e475f27dac511d4cb5aa62474700da5811d0eeea035473f7e7a7d686147239b494791c6cbc62f78ea61e746ab0cda92e0a9c70a0a942771aa827695c47178ae8ed68b146c7bbea9e5193c4a612c9e89191cb72bb54643275ac5e277462b8af84b27b145d78ff864691245b72f2864d161e09e798a0b612c80a5148c932563434f9f5845e0d383b50e4c6f69f58391146ce3e8a343ef79c9e861789e6d0e8c93a4da4393be486f61d3809e9f5ab12aa642f717c8a5d077e22a878a1a6609a179065c72a073aa79062ca4e50c41132dcaeed03dcaae2798b821ef87cd035c0d603d82f6044818a06588f650c41970628f8e2c041130e480d604480f63b083ee065aad2b15827e2b493ba3e393ee49693422d4a79e9a5aeb5) (ReplayFast.packedGroup 6 0x8b4519f920855e80d5197896848e8c051933dc97d1463ce5a97e518b46e8e71460c472118446f1d1af2e11b471b1c68ef545fd48e5228f7a51f48131af881145de7c293c4c673198d9d459ec9638345bb26385b9457cbc6367515b10c8c6e02d514f2aba8f144cdbda6f58f8e6f7512f57295c63de95b13e9cede3bd4c7767899f63de99f903cc04e03c4ab729b8a7231da93914bc52e8ca852a810450b1428ab52c2eb262c295cd37ad9f26788f8e67d4cdb3bda87e3a88f1a23e48ef910a43e8c4a01290d8cda23b4cb7af5afdeae49c5914ed5c656c8f8e570452f14b853a7f8490f31c84050d5cb7a0cb42eb3398dde13388e20d58f222908d3d08ac22a37a890e3caa6ba32d82ea9984dbf33f84c905ec04e07d8179132c4caa5b417bae58fa605e413b013813a36fafb925bc96e28cc96628c4523148957525bc96e258acd125bd57625b954d448c472069495b2569571447d5e625795e143fd4e606e956d20ac28e2ac882943dd5e657b878257850f36fb9b161c497d1433cd1a3499be1401c0060774d6b35a98193eecbce9624ecf3408f2d3aec472237a56e39344773ee8eba11d8ecd2b1c006824445303a8ac6433900611450df001a219431e2b2122a3652eee21a2eea149430c07e01c8e7942fc4b27a64f3b1288f3942ece46a6896f942de2de7da848a8e4441b349a8f50b7c2de3aaa8ce947841a9e1484306b8841114e7f211450a33c38f126d54d6b6078f8a6044ce388785468644c5f33880a231785460fd90a235a50b311c847611fa14aa4a9e9d35ceb327d84c330048c31194edf6194a5d9205c8163354c33217a89913dc4f602948cf1a088cd2b4cad28424a5b12c8a591e3cc121e349c308c89c11eacb221ea4a9b2a68c311d1c0221d142b32b682b1300cd7a35c8d7e0358c013cac2329c0476f1db8ef505cc04e05c4ef31f7b0250afcab20af4107b1e81050b3cc4e0b34a2330f8a212b4cec278642038c2a00a157a40d07ede42788820207e48ef23b855e2b445839808581397ef4a5d581b65f8466303780a5162c7761de85890ffe4428d9855280442f30bc83fe1984cb32b58e5e32c8ef1191cad6bd542b30ac8645341cd0602947d33a9a692942a7d9070c65a3caa50a9a487d1050c1c2050506f6d3998a3579b253f9c91a03545d7175a315355e59e34f4d3734d80a52bbcd562bb434b0d281413f0c7828664bbb12f9e9d000cbbaa9680013b4c0221014e17608976d2e9cb6a2e94dcf0f583d210b4d773478d1a6f944e313888e12edcbb68014d3322888ba2d145072978505021cc560214c871de8c851e1c7863eb41977ff81967f34d2f9a0a87d348e32236da325087c0ea251821d0b6c2da0ca41170cd8115341d4a63479c2531eecde276480b3bd8e9e39c471f25d8ac603a81b2202871d1c8e6fe35881b61c84c373dc9c29202cdaa25d87be51e90f243e90ce3f9880a373821d2bec1ae66e47db34887d92b3ef8aa1f48971cd889524fc4464074927083a1b51b8cf163c49c351a0cd2e34c458b24980d5115c58a6f484566f08f7a6f3458b1159bc21a09b0a98785891a0cafa5f18ace6f286825abac5a4f793da24f88361cd9ac26f3a63e69446832be97c62b39bca3a89bce3c486824f793da694a63e1b89ac21cdaeaa3d88f1ab5a8c6e9a08c36b5f859e66983361c2aa6eb424afb1159bc22be858b1629bc92bee6be6b0873abf596ae9b19b0a694aab619a85a231e99a52b3c4566f0858b3e39bcd115c4565f19bcea908acd115c58a11592126f391c66f28f8a9de9bc5115dbce1159bc64718f8a6f244576f384566ecae2e2b3dbd23dc8acd1e2ccca1e24457115825e6d8445706c82c22e28ac603a89461efa7f64719bca3b4845508ec94608e4acf4719bc9162ebe25ab44f33e29c29094c25213ca2d61309ed513cc4ba12f9f61094df828bc84b6921424b3589e35065c5da2be414306581ce26884f205082521628ddea608ade094841e0208249072e366150a011050c4f235d81960738ace26881ca2f583d20f681422a58fc2215859a94a8d4a41b4253094806e0934b1b1269e1d248e0e28f585fa8ec4807385a376201848a8af41970738ace268859a094824e01b81ca06584f307389a224789222cf8b19072c1ce011aaa2a1a81c9065c9a2073859a09383662fe83d22f58d7613c819697489a2073859a0938252b2386f60dc81920508d4a29d8a9a383ab56be68efa2399336341933d1b5cb2e1b54a4f42c908a1298a4d42cc5da178ab191f1d75e1f1973d422dec28a184b28a95087ac0aafd3f1c5da1788fc53fdcfea3fd409301680912b3c77a2b3507b2c98b2e05a50771dd877a24580d541bc0a627bc9ee41b907611e84ae89e50778a48496897506f27ba95612eacbd2adcab6029506b1dd877a03589a2419c9166ae888e24650333819abaac8824d286cb5a2864acf1dd8fc2035470f40cad325d3870e6014ab72ad906641a847e2b3506b419a38e12a9f05419c4ae12c8482)) (q (ReplayFast.packedGroup 6 0x8aab122638746a44a9ce986422b08580a507ac1767d99f62acc8d2671440c7054806ab0b876615e841e0298cb614e8dea3d2ad12031817644c8b7abc083d20dd83129a1808a2d0834293f8c523d7845e342ab41031df6a7ba80c67638c5e9f59ef9054c06a05481ea2de8512143aac2ac441eb1d9858e01a850e0548766b0b81ea33f83da15e80a6ac4a9826aea61e250803a4798a4231d912e9a481ae5f2806a14383dab0b822a10d8f022b5b00e2baa7e221e422b01aac2ea1e8cd246389e246f887907ac06a144ac2e01a850e05480a6ac49aba2458cb637a81c31cb85564794153054806a14441a36f59bde3de9be1054c06a1438152b0b876602989162b38c7647f8b862de858e02fa7d605689e2250aa6a3348435054c06a144ac2e01a850e029891632d8dea01bed129f58b8501ac766070840a1d9806a06881c21088fa61d981c2108806e0478dc208a8dbe05440ab02a8d2101bc76607084220f4806a06181a22deac2e01b81ea32da9d23bd84ca223abca3138bee48341eb36fad12429406f01a81a201b41c31d981c20fd81ea36f841604743f707083d601a81860688b7ab0b876607a8dbe132888eaf2a5122f28bee0d1ad122b884164828cb50a0ee329af86cd070c06a06181a22de876607081ea36fabca94482820d1a5367588da675a43e73a396e63dd96e908bc22e3e5aa9508bcd2a6a942030809c5e7128f7671142033df8f963e29c4d070c06a0688766070822e02941c31d9806a06481a2b0b81862de81ea0f684ca223abca9448bca2fb8346b448ae231d8cb644b920a250842a334875a0f687261ae80ba0808d820798b920709d1a752863a74d4203080879e27791aa18e88ed07ac06a0688add047c11e07a42837598da675b41eb9218da6922406b1d9858e1d9806a13b84d601b41533488e2602ae63636da38e150a03d01bd0de029406bb0b876601a806e08f89e202a81522708dbe31b857a10580a65e391da1518dc61018ee254ba6be4918e2606bb0065ff415302a876601b823eb0b89da278806a15e84161b180a6476811f36a8db692440ab1d9806e08fac2e278806a02a89c236f8c6e15e8416029978e476854637184063b8952e9af81e902ac76601b823eb0b89da278806a15e84161b180a65e391da1518ee202a952e243a2c102aec2e67c9bda32d9c52b448d26ab79b4501bc06a1d980aa163806d02ac416370406f1d9923e1d9806a01b857a105841220f80a63bdb01226584cab598bca2fa807e025ec1239c406f1d9ac2e15e80a632dad12af2899501ac76615e811e3b0ac2e1d980a6025823601bb016c06978eb5981a693f842a4658146054854647680aa3058c5a0a0b00e27889da2088c7a3c087de2e48a7e3a98ea23248d8e45a916e940903a40aac760fd806a1b083e647b42834768c1696991963b091a2370891a55482828b08bbe3d691f1025c76616380a6047ac2e1d9843633489e202587ca4858dbe46891fa46987f225a47cbc06b0161d9ac2e047843632a8cd22788cbe029899636f888e02f8d2e2478c76554919d151e36690f848e8ac411fb0b876648e924e389857a029811e08bcdbe265411f08f857a5e389da27886c61518bbe051adaa069873a047822d1b1c57a1f284cab59abca218894292c422f08f857a5e389da2e489e21518bbe051adaa10d81a6360a6be1038cae330879a01f8b22205822e17b86c5493d23a1d9921648fcdbe48f524b4918f963e295b9491eefe56d4e27389a9726794e273e58e25490c76648fc57a2b7523bb0b8cb61d9857a029899636fad12af24c6b31a891948dc97625a40ab02880aa47ea8fa3714dc3370a47e36da479370cdc2372a485485d2169208da691f521736c8dc292447472de83861d18b360cb51ff2e1aac29f5483f969883d1fbc7ee47f46c34658dc647b85421b0520f0d18ae2482cf0236b8a8a1f44daf29f8dad07fde2a76381fe766519f467a31d469d1a691c51ff1ff9e2547cd1fe47c47ef1fb87f278b41cb072a311155c5564784c173028c168b651db476a485481c4ee3b751ff47f9fe214f9fed47fc556152a30147eddea78c848e77e51f380ba31a150a37d47be26a89685427f451a3468a47d21fe48a8e2855280e40c70319ee921ec87a91f887e7d951eb2898e71479e03e79484be7f451e38b2a46612f9f552e1c0c62e184be924855e80f4fa33d78fa2be24f6793baf8a3d94acfbd08acd245c9168c95197465a325476e2d6123a389472c9925d64dc780f8ce37f4848e7fb455b77e9e361549d99153cce285d4547151854e8ca853e8e445478dfa46a151a319153c55a153a30121fc87e91c4b878b7855e7f449177ba84be89640c77da855e79440bf223a7d60568dc602f80c6245a6a2079450f1438b85220e47e8b484be7d7487b91b888221e9f5946cf0024dc51ab8c79dee0819fe1371cdc607689162a5a6a12efcbbe8caa3021549fe12efd1aa2ef854681051ab8e4855e7fb51a78b3848e8e051a38e1848e) (ReplayFast.packedGroup 6 0x1c8db466c787226c0487f6e79c5208e9c091ccc732602487b0ce83b21d3809e15aa1d1218d8161c79c11087c1b2251a85e087483f06c883e08742bf0cd86760af42ef0a382ed087cfda087483fabc8f4e9e9481b5f98f765fa48175ee8f765ef47ef15c8d5e25f47e31f88f8a3dc96f51f8d7023df96f11f7dba670482ee60547cb57495ce3dd95c11e7cf766aa478f60298163dd98191dfc77e3dc8f8a703477f7028f7e70647473df8f8a60747336048f72603472308e91ad1b1cf8a3df9bad18ece821c841472d7814515ec1929da857a2cf800e28045bb2dba7ba152457b9da8b3e9dd801a280455b3c58695154d4b25fd97ba5f497e62ab8176072454f29e8299152c33a152802e477454b0ce91de1b1800e00a80ae45d452f254a60513eedb613e400b0029ead13ed66619b9675136ddca2499e99122daa23dc9a9d0ffd7b603a94ad0e8ce8a9d5428338e8455081cacab4041ff39a95365c195221df954907ad0e60e841cb2d687e1070c51a69741472d88455033c00689540637628b1a77d40571d9859201880ce1d980c2015858e15e81c201a9842101aeaa1cd8eb6339ab7e36489123d88b2a2ea81460a041c33ee84160308ef6144a7de2f684063aa88f9033c06203384121d941532f18551033c76616481ca03380621d9840a10585ea015817a01a853a15eaeaab4480a63518152156887e0ff81c23b881e9072c76616480621d9805614480ce16283d607f81ca2f6854d07fcec203380621d9840a10585ea01585420fd857a0298d46136855a21f81c207ac8be13e852d070c87207a88ae12240cf018876610585ea0158ce631b8dde2c08d8e1cc817a14e857a34f8d4616e8c42215a4f607f863a033adde1cd8206070a38680d854a918420780e9e2e081a47907fc7660158dde1cc85ea07f85391b4c3461b447330158ce61d98dde144854d122c3fe15690b61228ee236a82111b0c52256c463b22f89e1154cbda35244db33c84d914bc872231821212244fb14b8daa920448b122a475136c51234f448b80c85528e042eb7fb848a7f44253016878d08bc19235241cb1448d2d018c4da01841c337287ee094406301587660ba84fa3ee81c23398d3e2f480622f58dd2311809a36f863a10d875a05e8fba1ce872e1cd8226171a6360728d663b8822e6a642eb1d9863a01581c2339857a0298d4634f8bc63118b0221582ea1b0891aae084d51b0c0561d9857a0708ce634f863a0298c462a4a61a1b042eb2e588b613582eaac48a7e98646c3b2284d518ec63a1d9427309ca5d10fdc3f644b463b13680560708ce6290854f15e8d3d136c0560708dde1d944cf1dd877a3f941c3015854e18ead1294c86c2153805633c863a133ad1211884da0f6858a070843230ba6e23d78f1aa1e8179133c63a015854e33c84ceb44846118ec05615386c224c863a1538056ae0858a13386c233c83da01a8fba9f78dd11b0c05615386c21368c4696683151b1c022a6446c3164863b10c863a1d946bb3dd9a9518ec05630b854e33c8df21338d3d155d4461cc94250fdc5563e183f5180cdaa317453b492853915fea4a5b8454f1d98056164857e15e86021538179180e87e1448cea34f457f164854e15045575758f920fd454331d85423e18601150d9ee3e49a0514bcdca36ca489144cc3ec1544ef8b59f62122a389135c0da7a7446fa93aa610fdd5be56c8f7656e43cf061a516a2343c3386ace1054c1523e842536e69b9e3e39b95080cf7a69241ff0809dcd07ac1ea07f422b6a3867259642131fe83ce08642037a781f67ea41eb07a9f5e07da03507ac2120819e5102cc0b246641c314b8bb503cc0a203c417b3898de904dc88e365a5ee6ae8c69047c61e987ab11031cb2a3ec406f2caa82101ac20232d40571d9ac2e01a805601b80c6105840a370811e3bd850e31b8cfe97b8ea216e8f0215f8aeac038b7a11b868e23540c701b806a1d9822a01b805601aac2e1d9850e15e858e02989160318cfeac4a982008801204da61e36341373a98c628b0ab8604c8435031c0a671e850e0479216272842a3348da62789d627d99e3221c835604d815a05e91e502acb7ab8f406f1d9806e102806eb0b805601a8766143841615e811e16eaf4501bc766163ac2e015806a1d9857a01b8422370811e0808e2603180aaac4a982a4481a39868032b2640c7a95a7022dea74d01bec2e1d9857a029805601a850e2458202389806eac49aba07040571d9858e0318766105ac2e01a840a14383f63bd8ec2104857a0299c7a09481a201585ba2b340571438056bd189c9068c88e2de874623688de1a38c4a206952e8b08dae31c8ed20d540573058c56322916e40a81a207a9f667b29f3e7638d2634483c20159442716912a18285da3d38e1279d9f2a56991e10fdc57a32d85ba2638fa2b44815331c8ed211740c7031815201a876608ac57a1088ef6660837507ad12e05d81a1031c766163815201aac2e1d980c615e84220298dba32d853a07a9132))) (q (q (ReplayFast.packedGroup 6 0x2648e427f0478739a8ad25f397c25d1867606da02903ecc8203e40f703d80f91c8d5f657a95ee44790f65778e42453471f68a9a1e08e9a191b8d7825dd97725da8e162b28b5a03aa73d18bc62e697466306ca85e21291c2a038f0a3d146530b09a8269d9a2e2d6884a06c83362c7a80d03dceca03d462f68d976e542965208e9a4d16ee652bef45af1e08aaa1ef8651154d5fa52c97ba60580ea15444531e08b5a11444f3ac48f65037d1c6037441b21287be24b911a43588890c3dbaa3dd9b99037c6da03880de0c3abe209786f646e80a61069bea57496fe70c9aaa6eaa77aafc828e71587ae705441baf884f29deabf216b841a3c38b623dd8d267089a9a60b96ee16ccf469d0a825106d6fa1069c2d16bdbe63dd9bd913cd57a521951e57397064848b5a3c3a9c5114c7be461441b6a9828e7049ba62bb9c510c3c0de03886daaf88b6e09786ee1bd8bb246e969624a80a6106a77aafc87e21df830e11484f270d44531148f8a6d39be26a89ba2240820605f8d69114daae6eb9c5a0879bed0c3cf723df82966e79a9e709982e0c3441ba8c9706484a9b60af8f72560948e549956a56683ff34983b30a38eb10afd2125a5957e548948ab9295660af95950c3c7820afc84aa3c828e19d875212f862d087c28e1eb42072128a0d07acd1e98b40df46eabe208181ea038825e9f186ee1bd8aa2428821e02982865b59c3269f9b8e6ca80de03a97f20b08336a148712990428705d8d262db8bb224a86f609781f2038828639a82be0d9a7eea2e830e391a9f90c3cc0669042bf39a9eb67ab8e46adea8ee69040df9f18a761bd86ee07c80e2037428759890baa3d969d087dbea5ad84566979b12a0989024409aca951a6bea1497cd081c1ea072ebe20389be65be9c2e6a98b6e09786f60a38ab22ec9ba60298a1224a80ea1e0817644381ca4389c12224899a35d9c5107aebe208786da0a1820670d8b6e1bb86f62d89a863e29b326429c2a1b88d26a6d8f4607a9bfd081c2860878aae0818e3a3e28b6e09786f62ec80a624a8176349a8f65a99a4a6e8828ea6da7ce2129b85081c21e0a180e25c09aae097a7c61bd86760a382066eb8a76029911603a82be3efad9a607428707c80e23dc8f7e0a196da7098b6e097a7c61bda9b66e48a760299bfa03a82be08e85510a1cf7e3dc821e2ab8b6e09786f62ec80a624a81760a182ee1f896a2b41a9b61e0a8f25b342ef0b0a7266a7a9b61c742872db8f7e3dc82ee57e87e2a6d82850bbc21e1bd80a605da7c629d825e2db8aae03882be1cc97baa6d80ea07297e50afc6f61bb81f2037e4c293c874e9f580dd087c0e2115821e0af9bee5af814638e82c21e49a650afc21e0e380e211586ee3dc96ba6989b1643c82bd087c0e2115821e5f59bee5afa6be1bb9ace69989026c642973dc8f7e6f742879f18a761bd81f2038a6be16ea4c293c874e0a584da3dc84f9087c0e2464a7c629d86f61bb81f2038a4c293c874e9f5866107fc4523f780eab7e40e705d8419038ebe2a888b6a93aa9aa4718bb224a898608780e252194823e29489038d1ba4719706484a7c62a886f61bb86da07f82862d780e2570951e55194d6a098f120ff40e346e97064848f8a2d789e6546958e550955e487922252a86760a3a8262e087be0b0a9f61f9910244385b216b8e863b29276434830e214884e20080e603887850a1d4b2559954a56595c60b083f253e41ff46e91c6484a7c629d86ee9afaa4293cb00a97481fea8c951e551890254c41ff573adb607f421f2da8bb2261892a46e86f647186eea6aa4ea1b683b2a90821e0bb86663e296d65a796ca57d96625a296222d78e4606c8f123468f46470a54643aafbe51e828659c4667a9096a257e96ce5be80a6599968e06c908259daeaa354947a43e905e15896410bbd6f25bb96c6597969a5a1961e57c81b29bc80babaa8d5251e90fa417856258e421fa9091c646ea7c629c86f60bb821e19943ff346a9c1087cf8a0ff82c21c887c603aa65e6fd821e64047c76df9b8ea179102a09472369098560879a710ffce6a2b483fe5fc9782778828eb87a095087c5760874667a9091ba1999c2e1f7828e6a9466739a8aa229c86661c786760c2823ab81a2050c2db826e4a85e0a38ffe0c2471f691823a69d466739a8ad25e1867688142efa9091ba47186661c79c226029c066e682ee6a6471f1c782c21c886769899bf208e9b891c8da6e08e9a3d1c7d7b25df97ee03a8676c08466721f980d0ecd1c6a6a83b2104c4121f896fa3dd96fd104c7e25bb43b32da8bb2261a9aa93aa7c629d8a7246e86f647186ee1c883b2029857610486663e28f766ea871e705466719988626e946673df877e08e9bad104ce6a2058ad220680ea87487ee778874e104a23219987c515cdb066d4823a6c843b31bd86ee0ce83b293c874e02781aa15c8d961cfa1ce0298446356906d1c8ce6a1bd86ee60b80a621e873221f872222b88b71df9c0522bcc224058c96a878f7208e9ba1) (ReplayFast.packedGroup 6 0x15c9b962579bd51abd02e1ab8a11043c10e991474b1d287591e3c78e6a447df18b89e91d4ccaabc542db2028f01042c10a0b6445711587511f4cea62baaf091f2ea321f246bb1ae9a891ebc7ae3dd9b411f1c0ce1d6479b033876516bc2aa0dd457f16b857d043c2ae1e6810d1ebc2ee6cd410f043a4fd170c5c2a81a5d11e4c7926ce479f1e79aa51e4eff66cf478faaa9a8d15fe9ee6ce446f11b857d1e1c26e0ae41f707d96dd1d4c7526b747471d19add1d4c456bfc47476b98f726b847331cc87461e3472328788fd1c7e142177a1451b8c6e26078f86603471b5e18f7a3e3978a98797811bdeefa987862d1b8cf923de981119dc60e81a46672f88bee3639075198c5661ee40e31988f8e0384663a2b9b51115c0ba3e48455194da2e3de9a3116bcb9ea7b85ae6d4434b0d28f8e0d28f7a6be462f3288c190ffca723aba5790d2c3fe6bf42e3a158cca16480b6313a592404800e101ac35073efc6ab3414326881ce2a582e205041cf073917a0d24207259820516bcf7a6d541c329a81c10f9c92e16b41f736883e504ec1f604e45bb32a871916ccaaa9c544f312c84f1114c92e11443a319c83a115cc1f248d40ab06480a9154ca7e1f4451b1598a4d13ccabe29644573e59af5106db4a3e19b590ffcf826bd43f399485590ecc47214d8afe193434f0f680050cbc34e8da430b1d3a1850bbcf923de9b4d0afc7023b942a7ac48acd045c3360454287346ac01087c74e40642072d481761ee41cb3498b623d141b31c0833606b85bab3341171c2accd03ec3360a9ad0903dc4f286540ef357905a42640e33e59b49037d13a0e440cf1bd80a61bd80e203b8d4603791ba4718e6a1bb80ce04580f603e8d2689540fb471aa4246e825eaf8970660b8ad2afc8f8a26980fa5b591ba471825e6e3abf26fd82c20fc99d503ece4669c820669040f704580ce1bd80e203b8d4603791ba4718e6a1bb825eaf881b20a180f65bc96ce5a896da03e96f903dc0de1bb86f646e91c639a80ee0388d46033811606c828609780f66e99c526a99c2e0879c1103dc0de1bb86f646e91c639a80ee0388d46033811606c828603d81c90a1e7c62db8b8eafc954a57181c253e8d1e111a3ad072d1c639a9a8234182bd03dc0ee038825e9ea80de46eaa42471892a033811607282c21bb86f635181b239a80f634782860afc676917428769180fa69d40f76e780f670241cb5fd94b25ee980e5e19816afc8c820a3a73a5f941b347191baaf8970606cad065be41b346e91c660b8d1eafcaa422b4a7aa24a825e0b081b26e99aa670b83b270441b3471aa4246e8ad22e2982e347abf29f18aa20978ec6b8181b26e49b2e0fc982906cc9e62d68e4227d841a691411703380e203b80de47186eeaf886da04582be46e91c606c814611581ca6f69b126978d763c485b1072ea4247191ba07284563e29a5a6c399aaa098f120cdacfd072d7ca3e297cd045c0de03880eea9086ee097abe26f797d25ae9b726c5957e0b0abf26ef83f266c40cf1bd80e203b8d469ea892a46e91c6097abe204581760338d26072830a0bb8d6e0a1a8f6a8642ef391a9a25b541cb07c86f67ab83669fbad71033c1162e38b6e9f186ee1bd80ee03881c235191ba4718e6a07280ce60b8eda347a1fd045cb8e2dba7c61bb86f603780ee038825e0708d4646e91c639aaa42af8811606c80cd0afd6b63e296b1070ca660cbaf8a94e41b31158e3a07041176f799b25f496ba6dc81166c540ef1bd80a6037ae2e9dea7aa24a91ba4718e6aa9086ee097abe203886da03b92125c181b20af82ee51d946a517820651b42ef0af8d264848b5a5c182ee0ff828e20a910a4738f462c48f121d495390ffd506540820654342bf5c182be57342ef484855252594a20ff949906cc1e651c950a527957a43f867680a40ef037ae2e9deaa42079a7aa24a91ba4718e6a1bd86ee097abe2038851a05d82ee19987220518d260c285725a096d65b08f120cda9a206c9c9603b4573af8825e03791ba471a7aa24a81761bd86ee1998d260c280e2051aa421c889e60a18e42a3d967a5a48f120cd80ed0c2d662593ad1a59542ef14680deb8ba77aa90a7c629c81e69ea892a46e91c639a8aa21bd86ee097abe203886da18b82c20bb8146349830a15c865238f89a61aa99d5194dfc21988af915cd1ba0388146471abe20a18e421e4430b1c78f120cd86aa28d99450bbc2c2037ae2e9deaa429f18a720798da29ea892a46e91c639a8aa21bb825e2db81ca15c899219486760bb83367f0830a6fe8ec6333462f05d81e639a8ad215486e2349862e5eb97da5d280ea06d9da69fb9e5918bc28ea3da7ce21297a9146c0deb8ba77aa9081e646e91c639a86ee097abe2038845618b851a5ae96b6579967e5aa963242ea6f206c870a59a8736814451b038abe2037aa429de825e471ae2e18b91ba11581e639a87860b087ae051851a1e4af4a7f047af038abe2037aa429de825e471ae2e18b91ba11581e639a81ca)) (q (ReplayFast.packedGroup 6 0x11180e64cf827a0298bf20f68bd68aa43933e19aad032c27a11883920eb8bda03284050efc0ce0e5eefa1ae9a91070e56ebe2886211740e70399a8a07091c61229a990a0e7ee7a841c30399a8a09e83be5df839654682826a680ce2dbabe29f191ba097a7aab39965e69e9a3e08e9a6e26181c23ba9a5ab708fc10efc0e6a909a890e5c0e66a287c60399a8aa899a3e46e9a7aa889a5a1e0827a0a09a9a033872e1cd8eea2dbabe29f1adc2b3281c28db428303991c66a2418b2db80ce98e40e7062828254686f668981d2039977d0a0c18a09e80a66a786f6bbe862e2d59a2626aafd6ad38f121b980ba5df8e326548116427908e40891c2bef8f4607281ba3439a5a02a9a6d062c18a5df86f609e80a6689965e65480fa6a7418b4cbaefa18b80ffa8fa6de3a88f1a3c7801eab140e709e80a66a786aa65440d712da275010c01e03388c20dd82aa93f403b10eaf0e10b402f1b78055007c4ce03f944e03984ce0ef80fe2fb8bf62ff8be22f485e651180fe035801e1de8bee2fd80422ff877600e8bd200b864a50c827a029ae9aa518c022aeb01a48c887e4fb8d4a162ad122d4817606aabce198881503fc0d6007877a2fb8bf60108bfe1dd803a2f4802e0628f8e3e28282509864a09e80a6ba6a946300921ac0693e2352ad1205d8d264e6abce03f428303984ce0ef418b03984ce2fb8bf62ff8be22f4818a50e83be179418b09e80a613380d6007877a2fb8bf60108bfe1dd803a2f4802e155942a3de9452ba6a946300922ac0693ea352ad1205d8d26af393aa03fdf06111851d039c27a03f80e62fb8bd220ba9aa34f40ff03f828248c818a09e80a650680e62fd84ce2f48e621dc8bee35293eec0681767de9f8a1e09d7a0e593cd0a0c0e6afc80d5062c0e6035abf209e80e603380d61de8bee1dd8bd2062899aa6a9066352b01a1648509062c0fe48c827a02984ce51380e62fb8bd234f882e75e93eec0681763b69f4d03fc0fe174818a3e2827a029818a3468bee2f48d3e03984ce03587722f8828226788323358e9a4f24283039882e0a0827a02980ce133b01a48a81763cd9f65174c0e6155c0d6149c99a9ea40ff14980e613380fe15593ea3e293e5155c0e603589869ea40ff035ae2ea6a84ce03f93e9149c0e60338bf61338bd239880d61de8bee1dd8872149899a09e80a63529066349a3ae925847a164a3ed149cbd221c8bee34e80e60338bf61338e62035801e1de877600e827a02992aa92584668eb847a124a3ee7e2ab46069428313382824fa418b1338b0e50e40e709e80a62fd84ce2f48e620358772007877a2fb80422ff877600e8be200b85e6039818a5139446506864a3e08526ba6915630081a635293ee48c93ceb4481761e0abce7dc88ae205418b09e80a613380d61dc801e1de8bee1dd803a2f48f8e3de941650e9452ba69156a51922a4f281a64fa8d4a05d9f75039cbe22ff8bf62f48bee17984ce035877a1dd942a50394320629426192ae9a455a946211921a4f093e224a80e5133c4ce1fb85560078bee00e8bd209e80a63508722174846622245d31c886662f88bfe2fd85d22f48bee179855613387ee09e8d42029877200780421bb83720d984de96485ce4ccaf9a11da42e17ea2f91c8c58e133466715584ce1fb8bee2f4827a350803a1198815174c4ce035899e9eb455713387ee20e80d62e4801e2fb8bd209e80a6166906a352881696489ee1bb8891149c0d61dda94651644cf15584ce4718bee2fd87421498f2e1748dfa1c88cd2aac8b7a27845d341d8de619945271d0802e010827a00e801e155abce13380a62fb8bf62f488ae34f8416149a6be1ce85d2401452715591c614948af37e88451d0c74222b8ea228248af1d0833a2f485560358b921de8bee2fd8f2e28989b11d0c55613391c623b852709e80a600b804200e801eaf38bee2fd8bfe2f88bd21478c8634f893e1494557133827a9878742c068b7a22b8be22f48bee4718bf62ff85e615548af03587721dda4e6377aecd1d0c6ee09e8bee00e88ee119872a67044cf09e801e010803a2f4802e13387420698816af386ee96488ad205c27a029801e2f4a592297475f20590dd1d0c75e98789ae1d0488b96489ed1d7c02e2de8772133803a035a4e6222804209e801eaf3827a0d480a5133c27a0358b922fb877600e8bd200b8d4a34f8b7aa5184ce076833a26b875d23bc5921c848c3033a83922bcbee00e846614348930d883721d744cf03588fe26284cd1d0c0d61c8898a1d0488b147827a029856a15b922521fd43225993ed21ec006886a19242ca1b9218ca261fa4853c048375071ce6e071457b2de89ba0648e7a30c81029458579213c4967f2482b20a9e461309fd920ac4ba12d9e55206c81a12e84b67ab481b7a284c2857421f09e874e394821d19dc67681f48170d4847a407480b056888e9448b45135e60223040db036ab2a13548030f4adf223947ef1dca676035457315c896e556895a56c47e306b99bd15cca32) (ReplayFast.packedGroup 6 0x6983be0c0828609e80ce08d874e108824d0a1c0ce1f7424f9c28ef6660acad08dc27a0298fd608d8f92698995ab6b9a2d069c27a047a9263b78bca2f3801e00680ce37487dd047c89a09e80a6069811e0c0821e1d842376a4ab160a1994d037c6ee09eaf929af80dd047c01e047874e09381a609e80e6612889a00680ce0ef83660f79a92329a70a30a88a608d96590f7c01e04781a609e83660ef874e09380e6612889a006862e3e4a70a30a96662298237b5b82369fb411f09e80a6226811e36143030ef80ce1bda61e27a411f069874e09e80ce0ef83026a4811e329430309e86f618bab12187424f069827a22680e6612a1fd07debd207d41a71bb827a09383de12f83029748032005858e069430312f83de093827a163a966007874e00680ce173a5722f38bdea40830201a44bf09e80a612f889a40644bf14683df093827a9e583dd128ea5eb2a4463af19c7510bc42e12fa3ee128842d0c0c3023bd441797ca5564d144032c18fb671c43df22683d709e8d890c0c4163f3424f226827a029824e0c08d850d3c0e21e44303093889a09e80a60c0a42e3af85de0d34303226824e09e80a61d383660c083d6826a0a282ba0b61a1acc26c38d1a6c543d7226827a0298006adb43030c085f2182ab6e123a3490c0c302123a0c6176a0c1093c24e0f583de09ea56e093840214684ce0f5845e11881622f28bea47a44cf2a38a8a19784cd146c27aaf244cf226827a02991b62a144a77409d062d1440309e84a6ac4a7d695b858e10043df09eab1238783de3b344a709e889a02984a60d9864d129c27a0298f9a12984ceadb84b214685de73c805e7b1451b73a805e7b044cf09e80a682d9c9a12c805eb2a44a773d9cee1779c9d122c27a029908a1338585093c74e0f5827a95b889a029848a093851a148851e3ea83663e684a6adb9ca9148c3620d78475147cb462b88a2629faf863038e69146c3720db84773e684a2129ab6eb2a424f0f5848a09ea7d61d3a56e22680a611d8faa422824e0db85863e684cf1778629093c27a029889a1d384321b28b462048bca2faad760d7840239caf9a091824e2b5882299e448b09eaf8911dc74e0f5827a95b889a02983620dc84de2f28d02be190250f5c89a09e80a60f5874e0c843d709e889a02983d60c844337388a5671b442f7e284a67c843232398dda0d983210f5c0ce09eab12239835e0f583de01a8ef69c3842a117a4d61fa4403033acde31e803e85543df09e8f650f5c27aac4a56e0338f6601aa5fa97c8a8a3b38a250c8c51a4118f3a7d485f67b1422f8a8a2ee178a2b5065c4fe0c8ad4104cd0728ec405f95b814e0d883723e7403f017803e04c893a2539bd504cc6c2017d58a017894a2549571017d58a55b897a6ed403f70085222599bb900ddc521b983466d1402b007a52245e82b5006c196033801a4c9933e00a8f9216480e500ac196033801a4c9933e0f483d610c802a3328f92039402b00681964cf80ce345401b00a805e0f483d610c819609e80a62fc83da0068bd60f786ee00d8a5e421854e34f85a219b8cca4e9403706586ee0f483d610c80ce09e80a62fe83da0068bd60f783720d988e6200af9a3328cd29ed88b2231819282ca42e168822d00ac196017827a0298bfa0f683d20068bd60f7840200a8e662008dda0d990863f1854d00ac01e0f583deb6383d210c8dce065827a0298bfa2fc83da00f801a00d8bd600aa6b63328cd2b298e7234f81322dd8a5e0648366b7a44030f4819601783d610c80ce4d891b2332842d0d3c36611d405f00781960338bfa2fc803e00680362f5874e100805e164842d017c01e2f58bfa0d38e72b7c8196be1827a029874e2fc803e006803610083da0f583de163859234f805ea449005017c01e2fc803e00680362f58bfa100827a02983da0f4848a201805e1bb91b6753448b09e80a60f483de122805e1bb836646d8c1d122c3da0f483deac18636392405f09e8bfa2fc86ee0d98b76b0483623cb805d0d3c59200781960f78bf200f874e00680362f58bfa10080ce09e83d634f842e0d38fd2175848a18fa30d0d3c27a0d380a5122c3d60f78fd218d85d510bd36202e8f924de41971d6819610b848a0f683d209e80a69d889ee2f58bf23528bfa2f9802a01586ea1b793ae064872a48badaa73f929a06b856a7e7448b10b819609e80a601586ea1b7942e4eb872e5158f86164943d10bc1962fe83d22f583de462a9b108bd2024e5897a4e7419708b8196039827a0298bf20f683d22f5933e34f89ee143823e3e28f924cda7ae4c9422f4b5822e10b93121caaac910bc19610b422f47d803600a926e07681ae06580e609e80a62fc83da0f48bd64cf8d3e346acb9065c27a0298bf20f683d22f5933e065859a9d8822e27b419709e80a60f480360f7802a47d92d615a848a4c4aaca1c9872a49b81da06b84ce164819680044cf0f683d20f59fde7f884867f1448b47d827a02992d615a83da1b98446164a33d10bd2d609e80a6)))) (q (q (q (ReplayFast.packedGroup 6 0x788cd154c01e15446630078789195c01e1a04643007a69118dc01e374461b0078e5517cc01e1f645eb0078835175c01e2854183007818116cc01ea1b457b0078e2d01ec01e01e451b007a4f9114c01e9dd4267007826510fc01e9df42b700782b50f9c01eafa43df007a8790a5c01ea234293007a901091c01e9454243007a60d065c01e9a0415f007a4fd056c01e9424147007a50d011c01e011410700684fe04181d9049c376b6ca6029a1410304991c6a8881026fa9bee3e28035040ea2204980364718f7604041270498036033827a0298d1e051815a432815e32085b21efa77aafc877d057c0ce00d812609e80a6347814605690ca471815eafc9c1611487be36a85b1057c0ce09e80a6347815a43b91c64758f76afc9c11056d0da32586ad051c03647191ba0519c3246e91c63dd9c2d051c03646e8f7e3e29c35049c036a8986c69deaa26471830e6e94037a8991c69de80366e8aa366e6403705691ba033aa26a88adc22db91c69de81466f6892e708827a0298d46714812634980369b58eb1051c15e0a48145057d1ba9deaa22057815a7169bde0f98d6267d414709e80a646ea77aa88815e056814638e81960a59be1065c84a2868782349a7d1057cc36709415b9de91c6afc88b5049dc526f69c221e08d2691c41033df9be5030ce76290a5b62e9408f8f4ab128ce403b17a858e0238102a21836609e82460308039023e886049808e047836609e815a065843d056c01e049811e023a886006a5160d982aa146827a0298c9a0568a5e0579061049c01e023a886006a5160d982ae21782420498579090e8860db83660aa82ae09e80a60768876237a5861ec8a5e2f283dd023c01ea21801a945836e0d783660aa82ae0a8827a166811e076808e21788762b8a89a090a3e1146c58eb09415f0078bce2f18122a1ca8860a8859ab68851ab9da8ce0bcad16b69a74a326850a0db815d146e886048859a09e803a146a896326451ba2183669be42332f5ae65031c88214684ba1309ed1023c01e0068b3a2d080c601b8232023804605a86b6be24563a44806910bc42eac6434b0d28745155c6f2362453b14e8556182904d155e206188a1450bdc5560bd871d155e07a81f85da81a453b19da095140c50273c9d5a17d9d2d140c5023da9d11140c5da1839d41131c6ee0339a226a587121c1977a9af9a0d04cd00204c83f9106ca7e2a2a5b9105c186067801e9f0a4c1076c6ee07642e73dd98010a6cf5271a41db076827a3ee82e6bc1811e291851234f8cf233b8cea10680960a688c6105441b2b5827a0478b721358b060d98a2a2a28b92234a2c2190858e18d429b007827a076851217480ce0bb8fba0b9af062b5811e2dc84d634f8cf20ef80a60068096231829a1d3850215084461068c1e1c286e21c3441b8d2a26617ca0c50a6d0863e6829a17685de17542e709e81da14485d203382e6150413318485fa04c43fb40383ed0b9c2e6076827a14485d202980ce11186ee0bbc5560bb84190b9c1da0fe827a1448d3e33c8cee33a85d20ef8fba0478b7a0b943fb29a86190b9dcbe2d18b069559001076c27a3ee80a60338286aaf865619786ee0d381da05e84460b9a37a176a3610b9c60e17da349076c01e03386ee0d3811e09e8b7a197806a2e58fbaaaf98420068d0e17187a295585ceb68a6bebaaa902967802600c82e6b528c4205e83fa36481da14ea4f613189aa2bd44c709e80a615a8446033806a9aa8b3abaa8d529af828604786da561890a234816e13190524158562820a1ad195c656197c6ee13846571bb865e85180ce09e8fbaaaf8286029834e195a2821788612898ada2826465f00780ce01a827a3eeaabe0a19842029801ab50893231184fe0058d3ea4085ca3399002b44834e195c44605e464ba99869a9d9463f0078bea006af060ad809518dc27a14d80a518ac0b6456815226e8e0910fc122b9b8dee10f45e7073878d175e09a11f9e61174c01e6108d3e2fc8ce634b458b89f84b67c245571eb9b3d153c4f2b2280d9148c1620c4451b8ba84b67df44f32068bb911bca2e07784821268de1115d0be86d41f709e8fd5069c1a607785de13ca0bd077d00a7bc41a73fa848212685de7c4411f04781a61bb827a0298fd600141a71bb811e09e81f66608ede069889a41084561d3840a1958fd6077445709e80a63f5824d07dc89a04781a611586ee07d80ce09e876208d841e1088d4e0c6ad723bd846e9aa8eb63c6840ab5a41f71bb8456069827a047889a0338236353873601a90122d9ad7207d44571bb811e069889a11544cf1338a2d115c01e09e8fe24188bce006a4be37480ce0d9834e146874e1028fd2195817a1bf8455146c34e01a827a02987621cd8fd611585a212f424f28b84be177824d025cbea025ad7508dc236146a3fe17ea45d146c23618485de90c44cf12f85e28fb9f8a11fa3ad12fe3be7cd847e8d743df09ea5c632643031779f35093cfea835423784ca102178a111069c11e22680e6) (ReplayFast.packedGroup 6 0x3a880a60068ad609e886e3c0821e17a41c7bbe889604781922de80e6029814205483361b68f92685a8621c0901642481c69c28f0a1a581d71119959071c11e029874e0768eba096864d054c0a602ba6be054816a0ef415300680fd050c01a0299a2e3e486520398ea20a9814202ba6be1ceaa3e19f861eaad85f21b3ab6a4014143050964a1948ea268b8f92039993a2d58152540889606fc0a605ac5ba0b84153029856a06b81528b09a19054c7a644f41431949a2e3e4a8aa03940af5e180ae033977a3e48f7a3e380e65e2978202989aabaaa64e22595de3548d7e5ce976a525977215a897d02ac0aa99d8c4217440af02980ce5de97861c68f923de8f8e5d980e65e2978205080ae5ce8cfa0a99496111856a0c2a195050c0a6033977a1c680ce5de978633197665e18f1204780ce5de976e2d486da3a8973a33e844605091460548e3207291d2444816a5dd8a1a992976905acea20068cb23968c020908cd9054c11e5db80ce5de8dd6ad3976a57789569e741433c48d26033977a2d5801a1b6909243691061a5868a0728b161678e3215e8dd62b5976a608ae5902bc59a00e80ce5de801a064ae4226e825602b84529da90c205086621faab9e215a89e3de91565e241430338c8d032cc0a2d240733fca3ee1269f2100ae3c68f28212781401f00781c60ce81422e680a600e86ee166802a032836e07089ce054816a29781be37b8c2e095817e01caf1e96741bf1bb859a0cea6be05081c600a803a2e680a603281c2273815205a80a6166862a297416b16680a618e878e38041530548a5e0b1915e1044153054a52d032c1c602986ee166a6be050802a0ce80ca05aa766948801a0de81be01181d605484060ec859a01d825637b843906fc1be41e41d702986ee9af80ca1668142071802a393416b0b785c61fb8a5d00ae6be1bb801a2e683660dc8676075a765007c1c60068b76007836619da766192a6bebf085c628f8bce1ed401f006801e0ce8b76071a5220508b9a0de802a0ad8a760ea831605a80a50c5c01a0ad8b7623c886a029831609e85962974317959817d05aca2605a86a21c141c7071819226e859609591660cea76a00685b226e8192165825601c87ea34d86720c5853507bc1922de89ba1668e7a993ae4202b8c3207b44170ce84160c4405f11c805d202c47229841c311c81c1200c47296d462b11c86291fbc47296f45d311c85d108cc47208c408f11c808d049c47204944d711c880909ec47213540a709e80a5054c472054432f11c832d0b8c4720b842a711c82a503dc47203d47e711c984104dc47204d47df11c978d1f6c4723e840bf11c80bd1f2c4723ee435711c8355160c47216047bf11c8d550c5c4720c547af11c90311e4c4723c1478f11caf0d1e2c4723b7477f11c8fe11dec4723f5477711c90111b2c4721b2477311c8e911dbc472af2473f11c873d1d1c4722bf458711c85851d0c47222142cf11c82cd098c472098409b11c80991ccc472288472b11ca5e11c8c4721db471f11ca9251c3c472263470711caf891bdc472223411311c81111bcc4725e946c711ca7dd1a4c47294d467311cad4118ec472b6c45a311c88e1152c472b4e451b11cab1113ac472a60446b11c9981119c4729fb445f11ca799104c472418440f11ca5c50fac47295b43af11ca55d0c3c4720fa42df11c8d4d0b1c47292f428311ca591092c4ea029422311c845d063c472351417f11c8d49030c47211a40bb11c846500dc0ba00d91c61f280ba471803609e80a6033abe2097a7aa46e841224a80c21cc817e2618d46b70818e6e782227099bde1e08ef205d8281063c18e3dc9be24339ba29ef9c29063dbda0c3818e708417f0b79c52715830e701880e20f40c39f18a76471abe210491ba9ea825e2db803609e80a6033a6be05f818a152a4c293ca6a2103827e027a6ba030824a7169c526e79c0a18e9b49092c2c60929c566e89c0e70a8672b3b8b8238e87e5092cf726d1830e70186e603a82490b7c77e08eaa39088d6f203a9b9d02ec22202e96de70f827a02980e61ba805605f86ee5fe9b3603e99e102ec22202e83ae9c1806a2bc82dd0ebc22226a80b90b5c27a14680a5088c0e60659c3e09e80a61ba8055065c69256c9c3e09e80a650886da1bb811e0399b3616899e21bf844606c868a5fe909641f82d65b78902088a9da7078e9670e886e710a6de16e81950b5dc3e1bb9b3609e80a61a495b267881b25fe844615a80e616886329e3914a0b5874e70783ae39186c51a4c63270f827a029803a5b786f21b686ee04780e66cd85a2240866a3c49c1e07197fa32789b60cd870221b9c421a4909e174902202aafbe70081ba67846f309e9c3e02980561ba80e51b1e336bf0a3450f3c6de1ba9b49067c19e0f346c314ea5720bd46af001a15d1a6d64a1b996651a1ea76ad2468309e80a61288585198c9ba2b58661146c6e601541c70068519007c01e07146770079791043c01e04343cf00783cd19bc01e2ad4667)) (q (ReplayFast.packedGroup 6 0x1e2801e00a86c602e824d00ac05e021af1a2fa85320038ec2069802a096878a007846a3688cca02688721fb81d6093a12284b820e10380927e3409b0038cca368805e3b081a6096846a026a122084a12d026c00e3328da20178086bc68e1e0008c4ebe18ec2096878a11a809a0849ca279e847e012a0cd026c05e021af1a3878002313af861e2846a0719ca6012405f021af1a2fa8532069802a1bc80121e2801e177805e1b180ba12f405f11a825a069800e0218532bc6801e00a85de017809a0bf8ec21e28da233280c21fb81d690aa4220838141030c02a0038cca368846a09681a60218532bc6801e177805e0268ec21e28872087847e0308209026cec28efa3b607287ee3688cca21c82128ee405f02185321bc80760179e01021cc7e003405f0008c4ebe181a61bc80761e28532bc69e127199d86387847e77c804b23d805e2d140030038ec200a86f201d804a004825a1e2801e11a8c4e2c980fe0b3809a07287ee332887222781ee17780027759e027839e0a761808611f9e1613a9df1000c5de21c8da20bf80028ee82128ed40033688872087847e083820a1d08002907a42680387f204e400308480021ffa419087df320849f2d082e35a084a35507bc6f201d800e11a825a02681ca3328b260b387ee22788723688ec2004878a38284ea04181c60738212833847e79e41cf76b847e75f41c7834847e79f410783a9db2084a0e5026cb26313846a09680fe069878a00786f6093400f069802a1bc8076003825a1e2801e11a8c4eb538e6a0f0a8e6a348106030824e0718f5e101809a10e41c7ad481c5041c25a11a8e6ab038a6a2dd8c4ea34ad76b53af8606986f21e2801eb5f86ca09387321cd801e0938076033a6be041a4b207341c700780ce07141d70c09e81069c1ee343802a1e2801e11a8c4e069846a388825a07541c7071868507bc6f2004825a11a8c4e02580b9075ef1ab04ace100ac78a00a8a2e030c6f2004825a11a8c4e1bb80c1017c25a1bc80120038c4e017402b09686f2004800e313805e00a41cb072818e1f28332bc1405f2de863e05f402b1e2802a11a837900ac6f201d8016004825a1e2846a2cb8b3e2d0805e23d82ce38687ee1f288722348da2b6e8dee26e825a0f48029073c1fa2c2402b00780ce136861a45fab262c2802ab0292120a39e7211fa0c5017cb361e28a2e1ac805d072ed761b1419b2418199071c66a0d241bf166811d06ac1aa85041b306c860e1769d4506cdd161789ced06ac60e176a1e9065dd5e17d9cf505ac52e3f6a54643aa819054e5c2a72a99d050c7fa00041171e8850103fce22be640fb29a8a8e0c740f774e85da75440ef14e801d037e3f68ad85f691540af13d80061bb876d02ae372916849a7d2405f40d9cce87f805e115408f1b0801f00780ce02380ae02a81d259640ab02a808e02b80ce0079a9200686ba03f8ca502ac2fa02380ae029801e03380aa179873a1bba6be6889a0e653ab1608a86fe0cb40ab02380ae029a6be05a408f1bb801e03380de00e965a0b080a66a480aa1ae859a1319a220cd8f1202386da6538116427908e40891c20e981aab909a560728e32a1540df033801e02a9a960299a221b6951609e994d02ac01e0339a2202380de00780ce68880a66a49a0e02a80f654540ab02980ce0079a9268381be065811e688870202a9a6a653ab16045856e06e80ed023c0ce00780a66a485e60a186ee688808e54580de68380f706c994d037c0ce00780a66a489aa59680fa653408f1bb859a281801e033803a59682c21669a220cd9a8e0299a92683870208a994eac58116425909e41f90220e883a614a855e023401f1bb81420079a2a3e39a2d007c0a605080de6a9801e54780f602b86aa65540f703781426a981c60ce873a99883b63e480e6164ab71007c0de050803a59880a66a9862e00780ae03e9955037cf8e03781c602980f6054ad36138877a08740f700e889602984fa075a18d037c1c603d80ae9af81d21cea66203782723e384fabf640f707180a63e39522656870a111856a06b80f61d3873d071c14207341533e580e5050c292050815207181ee08242030c1995907bc0a60e3801a1648ccaa15816a144a7861c8a64e191af5232eaf06b5f87ee1be82020a982561f381ed0a9c33644f9142951a732a4b962d080c202691429302981c6082801a16e816a1448291095d4e254880fa519420b0958f7a0508f122d581c6029820a0a985920d442a702985928729cc67328f32017a1d21938c4e1bc846a0968012030c096030420b159820a1be8761082c1c615982a611080a605081520cd8b7e1b686964279152408839a0e78a4a2948ba2449892a08288ea38187ae5498d7e54342a7029901a393878aa154257071815205082566ab80a607587123c583361b6855a0af909e6859022a14af36599427b1c4833611183f2a4b4257029995a0a9893d071c15205080e60478b7a07183be3e4952225e81da0959a82a529142951a92e6564257) (ReplayFast.packedGroup 6 0x9440af0288c5a0f287c29508632113830e8ff809b16985aa3eb4093124a43e025a45230487fa124a43e007876a0f2840a8c58c5a0208c923908e3609490aa40e8bc2113a541020c7fa45b917242b8fca086817603c405f02980ce1f78b6e026404b0f8805e1e6804a08fa7a9012c04a01780cea8880162f280ae0ad405f0128bca02b80920178092033804a2f280ae029808208540d30ae833e2304083af88082012879a46e80920338bca02baa4202991c63d28b6e097a7aa03491220758342a6b40d330e8c4e2f28bc602980cea6a898636481e6102841e03482be0528106952a06280e8606808414b07f85be12581ba37d40d303381560798106034814a8199fea76886027fe414b3cf8db671440d3811a53e80f40af9869182029409398680a6168804a30b8c46005aa4202991c6033a7aa26188be024404b006821203387660528b6a01280ae102842219b8bad02bc2d6052a4ea01280a610780ae2da82c6a9080ce2e591ba2ebaa222eca5863ca840a03482869a1815e09842d73d587c5012c2d602982c6033804a14342c797988023c78f5d012c14a2da85160b5aa4202991c603387c61cdaa222ec898622f81e6012827a04180863e2acc9052c14a00580ce0b59241052e7c605282c50b5e61a029851a1f6414b29980a60338b961028422020866e16391222db814a3d587590b1c2c63d78b4223042c7107a7c6a9080ce2db8bb223082863ca815e10280d109cd98655281ae5e8424f10a8f0108ec4263c0420b04ea2c1080cf4a3df821200d40af2a08a66107832a0298b3627e8b221ea801e1bb87a20b382020de80ae0e28235080c9f227fad8505fc59201a40970968249024c0d6079809208e810635c8ee2431409307980923b8810609384920bf4093080849209c4017029818e0058cf2029809216886ee08287ee05f8c3e025420b00580a616886ee1d640970b182d5024c01633c820a029401702982ea025801602480960dd80170ba8096029801e1bb87ee0c08c4613f80020a08016173813304c90020fe82e211fa3c2177a3d50b8c1320b89f510c0c2ea029809614d42ff12d9fc90bac0a6164818d0b8c1320fb85de7ce420f07f820e12d87163b68ee28bd40ef42d858a12484867b74097029818e0e280a61fb809603b82d60b1875906eceda8ea409730f80ee02987ee063817e33b8cea025807e0d6836a399a6fa2b881ba3db87662a289c63c041bb2998a7ea28409730f80a605f8cea06387ee03baabe39caf860258b762b5aa8ea12a64a2a2a6fa3db40ef04783620d9837203b8a4606ead7630f8096967a84a2a2a64903bc38a0d980ed0b5c5ee07b42c707b95a6a6c416b05a887906dc7e25d381b65f742470918af204242030809f3d021c08626494b10b0e43e1269f3d0afde3e78b849677f42b708580a50a9c5be0419fb900fc92a00f9c8215c42936a4897a548428f867a212121a1550a1c08a0208375034ca6e29d80d109eecba33884ba09e427f468827e12584ba89c427f8e884868ba427b213acb908ec2ea093422b2de819e08a405f01780a5035c4ee035849208e42738999ef612da365099dd6272184b6742425721097ea06d975d093de4a7918486794423b1219ed508ac15e0e0421f1bd86be07c4213033ac2d083c20e7e18eda7d2420f3b58625082cc4605f42037bd84867b141ff185a43a3b5a44507cc6f61c1a5de08840d70359f0107bc01eb0b41eb20a91e5075c0320059121074c38a18e837505ac75e05a84aa127847a84e838a7a4416b86184921219e960e2a13d050c51219040ff1048bce92d40eb30f88c603f409b057837d010c1d25e140230108022af8962d008c1d6653802253891ba652aa226508b5aa89993e1e08ab2029a77a471abf2039893665581ea6514023029809a5ce8042008801a062809e099409b05080e615d80420268b6a93a851664f962e03a82c205a99462618bb1026c04200881f20079942af8825e46e962e64f84660269949050c042af8825e471852658b993e655823a651402301081ee6508176008801e0dd827e0248566af8825e46e962e64f994a1e0814107bc0220078126036402301081ee2de801e008a9aa03991c6b3999563df995d07bc1f200781ee0d181d66538b6e0df838201f854907bc01e0088043075994d008c2220d080221de876e1689c7a00680422db81c20e141d708081d62e7a61e64e995a00782d5075cd9a65540972f28095073cea20ff41cb20284d1071c6c602941bb1ca80a5069c0ba029414325781fd02fc0be029413b2a2855101ec01a01e4107397959252b81ba53d40c32ca86d5026c0ea3bc408707c80864724093142863a9d840872649c89017c0ce265404b151804a89984ba8dd404b12184968af402b2b99cbe758848e73e400f1bd84ea1f5400311a8c4e1bc878a0968076069800ebe18002021af1a387805e024802a76d9c6201281cd024cec283b81ca1fb8da23328872041402b11a81a60218532bc68bea1bc8012))) (q (q (ReplayFast.packedGroup 6 0x284121e38bce024804e1dfa5ea92d40930d9800b001808a000804600780ca281808a1bb82dd001c5921bb80921d3800a033834e0478872076808a0928422025841e011800624f840a03b4093022824a10880960248ef6164846a1e2811e076813d024c0ce05f408f2dd80920ac808d024c342a35408f27ca8be9c480fa2b6843e2a7408b02980460228536007836614e808e02280460059019023c3660dc801e02380ea0bd408f0228046406408b1d3808a01180ce16486ee023800a05e893e0d3408f1bb8046033854224f82ed022c5920764047029865e1bb80460fa808a46082221db870605885920478b7aa3788da2b8808e1a38379023cbca1e5881e0b6aa71022c08a46082222fa803253a408b07d810e00788e604183ea1c18b0501fc8a20664047197808e02286ee0fa80463bd807e00780aa0c8404701180021bb83ea023801e95aafc21e48e2209d86821c38ece47a84621828fb60a6404700086ee023808a011801e03c8faa0d781c1023c7621a7876d022c6ee0228762007845e1de8321022c6eeb5d918101fc78e01c405f02980663bd4027471804a00980e62e7879e3e282026ab4027af8806e46e80ce0098e6aa6c402703391ba1d687aa0298b8e2db821e097804a2e7ac2e00d806e00980d62f78e2239f8cd6017809901bc0a600980ce104871e0dd405f02980261c780cea6c85ee01f8785016ccf29794027029805a017808a01291c63138c4630e8bca040801a2e382ba009803227f826a06980d29ea81d634c8986b6981e206080060a9405f016801a01b804a04080ce0a1805e0dd406f01280ce01680a61608bce0068b6a1458bae29c8286035818aa7f82960bc8749016c05a01b801630f8bceb8585162da80ce035405b01b8c3e033a9b2012801a2f18bce01b805a0058b6a30f8c2e2ec80a6024a85a2e78036033820e1e7406f2db80ce9b987aa02980ce2e3875a0528995016c65600540470168ac2016831a01695a20298776046805a0c98af2006801e01ba8a6982a66a05482d201181da047818603c406fa2d805b00683660db82aa0ab8246016a4d6a1c8a9a9c3a8a654a87b201b405b023801a09182ae0a8835e0db83662bc801e033812204b805aa29ab863be8efe08e8cbebe1af5216d8e720718e1e141a8de275816615c8b4603d84a5016ce9e3aa85ca3a78a8a29f812e04880a2006805a02d8b46059886a0508505016ef1a01640b73a7801a02d8cca2098eee0f78cea03740b73aa80b5023c2ae0d7836e0d98af2023841e10a824e29f8a8a3a882da144810a2d1ada61ad8555042c2ae0aa808e04b842a3bda8b20db836600682462bc824e0b68512a378bca3a8812204280ce21989d23198dfe047408f0068246935a8722a6a70ea29952a0aa82ae1ec836e0d9806f16d81c6a37811d016ef9e3bd8426a1c400b01b805a029801a17c800a0558c4e044400b029801a9c28f1a2ca861e33d800a0b38635002c9829c28f1a01b80a6006824217c8b322e58b2a07c861e35e805a3bd8c4a04a808e14181be002408f187a70a3c6806e35e80a6006898217c82423bd8c4a04a8366b4d81d6023412b2ce8b2a04a866501bc05a9c28f1a2ca861e33d89820298172007811e057806e0b384de0d986ae2b1860a1dc4173029805a9c2815604480a611a878a99c41130f4a70a3c6861e33d863501bcb3a01bacae0448c4a39c415f9c28f1a1878cf60068635016c0a6006861e9c28f1a2d08b322ca8cf60168635055c61e260851a265414b08780a5045c14a8e581168fb414b8e584ae11ea3ad045c4968d140ef893a23e77789be85e40d7955837e09ba9ad032c0ee08d4073000801e0328116000801e28b80723fd40af2f2871d01cc61202b404f133846e01380d617884b201c40ef03b848240041171a981c9037c01e03389d623580de15c81aa176822d037c0ce23580dd02ac7a2007842e045ada238a8b0602a860e11841170458f42184858504fcb7aba588dd02bcff201c80ae3fb411718884a1043c11600740cb08d80ca12c80ef03b892103cc0f23e640cb03283ed041c1b20659d31037c01e03389e215c80dd039c1ee03940f311d848903bc0ee18485de8f040ef83c85e283740d728b84ce37884823fe81dd032c0ca7ce85de7d440cb18485fa7c940af11f901d02ac36610c8401028caf21d4409b03b8daa035409322f818d020ec9e0abab520438851018c19e16b8229016cb9630f85f21ef400b0018009013c80602a8a2e013841e018404f0138a2e201805a020849a102a2fd020c40a7b9405b01380ae016876a30288060f18c5a028829e02487c218c80827bd8496337853e1129f3e7d0801e0eb809a7c9408301380ae1fe808236d80c902bca2e20180ae12684c28db80968d940af28b88067d19ef602584960b04093412913640f90ae1fe821a34780c9013ca2e201a3767d383ca124813e90f801e1078096018a4521fe804e1da8c12024a45e11a840a844a31602880ae40f817242b828a) (ReplayFast.packedGroup 5 0x6880b9019c07601980a61c980fe01040770208075000c002045402b0008029023c00207a408b000827d020c002030407f00086d101ec0020314077000aac101cc0020c4406700099c1018c00209e405f0009c79015c00205140530008385010c0020dd403b000875900bc0021d5402307b8395006c002029801a015802268886e66a440231ba86de6cf401b00680a60088f9203940231ba8005006c0020298022006968e00e954a00b80461d6807a09c85661649b2e6d28aa62d3897a08187ba6c5816e049854d00bc00200680225a3833a0eeac2e0bb401b008801a0148042000802e029405300080a600b9665006c022029801a00e808a599401b0008336008801a02980061b780e60a4869a3e19aae2e589aa68587020b2a34e6a089f22dd80820ab81ce2b6808e02c8061008c05207baefa000805e0149a2e01c82fa1ea8b960008b7a68b80e602981f2008893e074806601f829101cc0e6698aad625891626564053000805600080a601c81d2000801602986de01f954a014807605a407f0008016029819201d80d9014c0021b7807601980da253897a25c88aa6c89b0601483cd01dc00213985221d1407301f800202986de1d980020a1801a02982821bc8bca2f3863616480e1017c00200680a601c807602482860a086f22f28bce18d877a1d6809e1ce805d024c0a65e197a2022c6de0014077029807201d407f029807700084f21db899501cc0020be801a02980162de807668b97a22e6a6be0cea74e105873a01c81d21ea85c296ead7aa6c40770008016029802e000801a0399786105873a0e4407300080162de8b9a0ce87aa967406700081d203688be0a3404f013849611ea3cd017c93e15f40533778679013e33a12ba375011c0021d9403300084f1007c00209984ba1309c6d002c05221581e5001c056000c00a076800a00780ce01a800602280a6000805e001808a000803201c401f0018a061bb80a602282de001808a0298002002804600781da032878e02440331e38ef5002c08a00280a619c8076001800218e838a011801e03380321bb801604ca8560b7a6be39e8b0a02280a619c800601d838a92c81f900cc08a0028c4600685f200180a6000863a0e2804600785d60eb8131002c0a6001808a0008046007800a013807203280661c78e0e3808bc62f28bce1bb83620dc87a2173ada600c807eb518d9d013c366001808a000878e011801e01386ee1df40930d9804d002c0060228002011801e)) (q (ReplayFast.packedGroup 4 0x1968e7e29083e5008c01a98785920fd80a60f686f604d83462de85fe02f84cabb78bca0828021003c00600080a6022807a36f814e164801a987894202f800e010402f164800202980322f687521f4b00e00b8572132808900cc592006a61e00080a600c87de250adaa00d86f697b803eb378c7a0018043010804f01983f5010dfd612ea05500dc00202980620fd854206b86e260182e600d40330008032029402f2bab00e15c8079008db7a00d895225d9b75004c512979400300480a6024802e0298076010806e001804e004804a1c780063138022181800101dc38a004406702181b63de8255010c02600b804a1648082004c02e01280a60048592009806601040131e68011012c04a1cb801900bc7f6009802e004406711a806500bc02601d80a6024802e01f8f221e28065024c14e02b80b9020c06a4818c2501dc7c600640130298046108801201d80823098ad69cb830d020c01a011801201dad4e05f80a60968f22986a6aa29c80fe28e40770108046029846a30985921588019004c046029801a004a912010846a16480673098069004c0460068066029842214c8ef601d801213aad1205f804501dc04600680a610885323bd80660a085922f2806a) (ReplayFast.packedGroup 3 0x1a80020068016001834601c4007011800200580a6164801221687e60068232144815a01688ca0d1807e015841a2b887263bea9caa7f400301180a600386f60f6802e0018592006a61e00089420d18b7a002805e007805223784d60d58692023845a3c9804e18da4f61a3400b00b8b7a0068346029800e1bd83da00285921328bca340813a2b8a2c23be89de2e4851d003c00a00b8592006a61e00080a60f5802a22e89420d1818600daf5ab8c822607984361968cbe32a8159002c0a6000802e003801a9878592008802a0f589420d18b7a0618036bd6ae3208981e60028436))))) (ReplayFast.packedGroup 0 0x21638045000c026011859200e804a))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z146:=zu 3 0 [2,7,11] (by decide)
  have Z148:=zu 3 0 [2,7,35] (by decide)
  have Z150:=zu 3 0 [2,11,35] (by decide)
  have Z156:=zu 3 0 [1,11,35] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z183:=zu 3 1 [1,19,35] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z251:=zu 5 0 [4,7,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z275:=zu 5 1 [4,7,13] (by decide)
  have Z281:=zu 5 1 [4,13,21] (by decide)
  have Z282:=zu 5 1 [4,13,37] (by decide)
  have Z284:=zu 5 1 [7,1,13] (by decide)
  have Z287:=zu 5 1 [7,13,21] (by decide)
  have Z288:=zu 5 1 [7,13,37] (by decide)
  have Z289:=zu 5 1 [7,21,37] (by decide)
  have Z290:=zu 5 1 [1,13,21] (by decide)
  have Z291:=zu 5 1 [1,13,37] (by decide)
  have Z293:=zu 5 1 [13,21,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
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
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z377:=zl 7 0 [6,5,15,23,39] (by decide)
  have Z378:=zl 7 0 [6,3,15,23,39] (by decide)
  have Z379:=zl 7 0 [5,3,15,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z382:=zu 7 1 [6,5,23] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z389:=zu 7 1 [6,23,39] (by decide)
  have Z391:=zu 7 1 [5,3,23] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z395:=zu 7 1 [5,23,39] (by decide)
  have Z398:=zu 7 1 [3,23,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z429:=zl 8 0 [9,10,12,24,40] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z462:=zu 9 0 [8,11,25] (by decide)
  have Z463:=zu 9 0 [8,11,41] (by decide)
  have Z469:=zu 9 0 [8,25,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z486:=zu 9 1 [8,11,13] (by decide)
  have Z492:=zu 9 1 [8,13,41] (by decide)
  have Z496:=zu 9 1 [11,13,1] (by decide)
  have Z498:=zu 9 1 [11,13,41] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z648:=zu 12 1 [13,14,44] (by decide)
  have Z651:=zu 12 1 [13,8,44] (by decide)
  have Z653:=zu 12 1 [13,4,44] (by decide)
  have Z654:=zu 12 1 [13,28,44] (by decide)
  have Z702:=zu 13 1 [12,9,5] (by decide)
  have Z703:=zu 13 1 [12,9,29] (by decide)
  have Z705:=zu 13 1 [12,5,29] (by decide)
  have Z714:=zu 13 1 [9,5,29] (by decide)
  have Z715:=zu 13 1 [9,5,45] (by decide)
  have Z716:=zu 13 1 [9,29,45] (by decide)
  have Z717:=zu 13 1 [5,29,45] (by decide)
  have Z718:=zl 13 1 [12,15,9,5,29] (by decide)
  have Z719:=zl 13 1 [12,15,9,5,45] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z721:=zl 13 1 [12,15,5,29,45] (by decide)
  have Z722:=zl 13 1 [12,9,5,29,45] (by decide)
  have Z723:=zl 13 1 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z736:=zu 14 0 [12,10,30] (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z956:=zu 18 0 [26,2,50] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1034:=zu 19 1 [23,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1045:=zu 20 0 [21,22,4] (by decide)
  have Z1046:=zu 20 0 [21,22,52] (by decide)
  have Z1051:=zu 20 0 [21,28,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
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
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1129:=zu 21 1 [20,29,5] (by decide)
  have Z1130:=zu 21 1 [20,29,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1132:=zu 21 1 [23,17,29] (by decide)
  have Z1133:=zu 21 1 [23,17,5] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1135:=zu 21 1 [23,29,5] (by decide)
  have Z1137:=zu 21 1 [23,5,53] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1156:=zu 22 0 [23,30,6] (by decide)
  have Z1157:=zu 22 0 [23,30,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1162:=zu 22 0 [20,30,6] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1172:=zl 22 0 [23,20,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1205:=zu 23 0 [22,21,55] (by decide)
  have Z1211:=zu 23 0 [22,7,55] (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1238:=zu 23 1 [21,19,31] (by decide)
  have Z1239:=zu 23 1 [21,19,7] (by decide)
  have Z1241:=zu 23 1 [21,31,7] (by decide)
  have Z1242:=zu 23 1 [21,31,55] (by decide)
  have Z1243:=zu 23 1 [21,7,55] (by decide)
  have Z1244:=zu 23 1 [19,31,7] (by decide)
  have Z1245:=zu 23 1 [19,31,55] (by decide)
  have Z1246:=zu 23 1 [19,7,55] (by decide)
  have Z1247:=zu 23 1 [31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1257:=zu 24 0 [25,26,8] (by decide)
  have Z1258:=zu 24 0 [25,26,56] (by decide)
  have Z1260:=zu 24 0 [25,28,8] (by decide)
  have Z1261:=zu 24 0 [25,28,56] (by decide)
  have Z1270:=zu 24 0 [26,8,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1308:=zu 25 0 [24,27,29] (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1311:=zu 25 0 [24,27,57] (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1318:=zu 25 0 [27,29,17] (by decide)
  have Z1319:=zu 25 0 [27,29,9] (by decide)
  have Z1320:=zu 25 0 [27,29,57] (by decide)
  have Z1321:=zu 25 0 [27,17,9] (by decide)
  have Z1322:=zu 25 0 [27,17,57] (by decide)
  have Z1323:=zu 25 0 [27,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1329:=zl 25 0 [24,27,29,17,57] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1366:=zu 26 0 [27,30,10] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1429:=zu 27 0 [25,11,59] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1496:=zu 28 1 [29,30,60] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1498:=zu 28 1 [29,24,12] (by decide)
  have Z1499:=zu 28 1 [29,24,60] (by decide)
  have Z1500:=zu 28 1 [29,20,12] (by decide)
  have Z1501:=zu 28 1 [29,20,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1524:=zu 29 0 [28,25,21] (by decide)
  have Z1526:=zu 29 0 [28,25,61] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1537:=zu 29 0 [25,21,61] (by decide)
  have Z1548:=zu 29 1 [28,31,13] (by decide)
  have Z1553:=zu 29 1 [28,21,13] (by decide)
  have Z1559:=zu 29 1 [31,21,13] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1587:=zu 30 0 [28,22,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1602:=zu 30 1 [31,28,62] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1653:=zu 31 1 [30,29,23] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1745:=zu 33 0 [35,41,49] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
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
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1851:=zu 35 0 [33,43,51] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1874:=zu 35 1 [33,39,43] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1949:=zu 37 0 [36,33,53] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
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
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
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
  have Z2070:=zl 39 0 [38,37,35,47,55] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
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
  have Z2170:=zu 41 0 [43,33,9] (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2179:=zl 41 0 [40,43,33,57,9] (by decide)
  have Z2195:=zu 41 1 [43,33,57] (by decide)
  have Z2196:=zu 41 1 [43,33,9] (by decide)
  have Z2199:=zu 41 1 [45,33,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2294:=zl 43 1 [41,47,35,59,11] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2359:=zu 45 1 [44,47,13] (by decide)
  have Z2362:=zu 45 1 [44,41,13] (by decide)
  have Z2364:=zu 45 1 [44,37,13] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2457:=zl 47 0 [46,45,43,39,15] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2636:=zu 51 0 [50,59,35] (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2649:=zl 51 0 [50,49,55,59,35] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2661:=zu 51 1 [50,55,19] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2664:=zu 51 1 [50,35,19] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2667:=zu 51 1 [49,55,19] (by decide)
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2672:=zu 51 1 [55,59,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2744:=zu 53 0 [52,37,21] (by decide)
  have Z2748:=zu 53 0 [55,61,37] (by decide)
  have Z2749:=zu 53 0 [55,61,21] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2753:=zu 53 0 [49,37,21] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2755:=zl 53 0 [52,55,49,61,37] (by decide)
  have Z2763:=zu 53 1 [52,55,37] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2776:=zu 53 1 [55,37,21] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2796:=zu 54 0 [55,62,22] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2808:=zl 54 0 [55,52,50,62,38] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2840:=m.sepC 55 (by decide)
  have Z2842:=zu 55 0 [54,53,63] (by decide)
  have Z2845:=zu 55 0 [54,51,63] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2848:=zu 55 0 [54,63,39] (by decide)
  have Z2851:=zu 55 0 [53,51,63] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2853:=zu 55 0 [53,51,23] (by decide)
  have Z2854:=zu 55 0 [53,63,39] (by decide)
  have Z2855:=zu 55 0 [53,63,23] (by decide)
  have Z2857:=zu 55 0 [51,63,39] (by decide)
  have Z2858:=zu 55 0 [51,63,23] (by decide)
  have Z2863:=zl 55 0 [54,53,51,39,23] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2870:=zu 55 1 [54,53,23] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2873:=zu 55 1 [54,51,23] (by decide)
  have Z2876:=zu 55 1 [54,39,23] (by decide)
  have Z2878:=zu 55 1 [53,51,39] (by decide)
  have Z2879:=zu 55 1 [53,51,23] (by decide)
  have Z2882:=zu 55 1 [53,39,23] (by decide)
  have Z2885:=zu 55 1 [51,39,23] (by decide)
  have Z2887:=zl 55 1 [54,53,51,63,39] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2892:=zl 55 1 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2950:=zu 57 0 [56,59,25] (by decide)
  have Z2958:=zu 57 0 [59,61,41] (by decide)
  have Z2959:=zu 57 0 [59,61,25] (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2965:=zu 57 0 [61,41,25] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
  have Z2975:=zu 57 1 [56,59,41] (by decide)
  have Z2986:=zu 57 1 [59,49,41] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2994:=zl 57 1 [56,59,61,49,25] (by decide)
  have Z2995:=zl 57 1 [56,59,61,41,25] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z2998:=zl 57 1 [59,61,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3053:=zu 59 0 [58,57,63] (by decide)
  have Z3057:=zu 59 0 [58,63,51] (by decide)
  have Z3059:=zu 59 0 [58,63,27] (by decide)
  have Z3061:=zu 59 0 [58,51,27] (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3065:=zu 59 0 [57,63,27] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3070:=zu 59 0 [63,51,27] (by decide)
  have Z3071:=zu 59 0 [63,43,27] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3080:=zu 59 1 [58,57,51] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3153:=zl 60 1 [61,62,56,52,28] (by decide)
  have Z3169:=zu 61 0 [63,57,53] (by decide)
  have Z3171:=zu 61 0 [63,57,29] (by decide)
  have Z3172:=zu 61 0 [63,53,45] (by decide)
  have Z3173:=zu 61 0 [63,53,29] (by decide)
  have Z3176:=zu 61 0 [57,53,29] (by decide)
  have Z3183:=zl 61 0 [60,57,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3220:=zu 62 0 [63,54,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3252:=zu 62 1 [60,54,30] (by decide)
  have Z3255:=zu 62 1 [58,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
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
  have Z3318:=m.conC 0 (by decide)
  have Z3319:=zb 0 1 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3324:=m.conC 3 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3326:=m.conC 4 (by decide)
  have Z3327:=zb 0 5 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3339:=m.conC 11 (by decide)
  have Z3351:=zb 3 0 (by decide)
  have Z3352:=zb 3 1 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3359:=zb 3 5 (by decide)
  have Z3373:=zb 5 1 (by decide)
  have Z3375:=zb 5 2 (by decide)
  have Z3392:=zb 7 0 (by decide)
  have Z3394:=zb 7 2 (by decide)
  have Z3395:=zb 7 3 (by decide)
  have Z3399:=zb 7 5 (by decide)
  have Z3401:=zb 8 0 (by decide)
  have Z3412:=zb 9 0 (by decide)
  have Z3417:=zb 9 3 (by decide)
  have Z3418:=zb 9 4 (by decide)
  have Z3420:=zb 9 5 (by decide)
  have Z3432:=zb 11 0 (by decide)
  intro h16 h64 h78 h80 h84 h87 h90 h92 h96 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u20 := (R u84 (m.sepC 19 (by decide)) 84)
  have u32 := (R u96 (m.sepC 31 (by decide)) 96)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u128 := (R u64 (m.sepC 63 (by decide)) 64)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s30685 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 11 1 (by decide)),(R (zp false [6,23,27] [] 0 0 (by decide)) u92 92),bk1.1.1.1.1.2.1⟩,⟨Z982,(zp true [38,59] [32] 0 1 (by decide)),(R (zp false [24,27,54] [] 0 0 (by decide)) u92 92),Z982⟩,⟨Z1858,(R (zp true [14,47,61] [] 0 0 (by decide)) u126 126),Z1858,Z1858⟩,⟨(R u113 Z2521 113),(zp true [38,47,55] [] 0 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z172,(zb 41 0 (by decide)),(zp false [9,24,53] [] 0 0 (by decide)),Z172⟩,⟨Z1140,(R (zp true [7,25,28] [] 0 0 (by decide)) u90 90),Z1140,Z1140⟩,⟨Z2022,(zp true [21,41,59] [] 0 0 (by decide)),Z2022,Z2022⟩,⟨bk113.2.1.2.2.2.2,(zp false [17,39] [40] 1 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨Z359,(zp true [7,28] [16] 1 0 (by decide)),(R (R (R (zp false [15,27,54] [] 0 0 (by decide)) u16 16) u80 80) u92 92),Z359⟩,⟨Z1319,(R (zp true [11,21,25] [] 0 0 (by decide)) u90 90),Z1319,Z1319⟩,⟨Z2155,(R (zp true [22,59,62] [] 0 0 (by decide)) u87 87),Z2155,Z2155⟩,⟨(R Z2888 u128 128),(zp false [3,23,24] [] 0 0 (by decide)),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R Z586 u16 16),(R (R (zp true [22,61] [32] 0 1 (by decide)) u87 87) u126 126),(zp false [18,20,29] [] 0 0 (by decide)),(R Z586 u16 16)⟩,⟨Z1584,(R (zp true [11,61,62] [] 0 0 (by decide)) u126 126),Z1584,Z1584⟩,⟨bk45.1.2.2.1.2.2,(zp true [28,35,55] [] 0 0 (by decide)),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨(R (R Z3103 u92 92) u128 128),(zp false [5,20,51] [] 0 0 (by decide)),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 18 2 (by decide)),(zp false [6,29,54] [] 0 0 (by decide)),bk65.1.2.1.1.1⟩,⟨Z1042,(R (zp true [55,61] [32] 0 0 (by decide)) u126 126),(R (zp false [27,29,54] [] 0 0 (by decide)) u92 92),Z1042⟩,⟨Z1889,(R (zp true [21,22,62] [] 0 0 (by decide)) u87 87),Z1889,Z1889⟩,⟨bk113.1.2.2.2.1,(zp true [47,55,62] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 47 0 (by decide)),(R (R (zp false [15,17,24] [] 0 0 (by decide)) u16 16) u80 80),bk1.2.2.1.2.2.2⟩,⟨Z1160,(zp true [7,28,55] [] 0 0 (by decide)),Z1160,Z1160⟩,⟨Z2055,(R (R (zp true [22,25,37] [] 0 0 (by decide)) u87 87) u90 90),Z2055,Z2055⟩,⟨Z2783,(zp false [24,57] [40] 1 0 (by decide)),Z2783,Z2783⟩⟩,⟨⟨Z398,(zp true [11,21] [32] 0 1 (by decide)),(R (R (zp false [15,33,57] [] 0 0 (by decide)) u16 16) u80 80),Z398⟩,⟨Z1366,(R (R (zp true [11,22,61] [] 0 0 (by decide)) u87 87) u126 126),Z1366,Z1366⟩,⟨bk43.1.2.2.2.2.2,(R (zp true [25,35,59] [] 0 0 (by decide)) u90 90),bk43.1.2.2.2.2.2,bk43.1.2.2.2.2.2⟩,⟨Z2962,(R (R (zp false [5,6,15] [] 0 0 (by decide)) u16 16) u80 80),Z2962,Z2962⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R (zp true [25,61] [32] 0 1 (by decide)) u90 90) u126 126),(zp false [20,23,53] [] 0 0 (by decide)),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1611,(R (zp true [14,22,28] [] 0 0 (by decide)) u87 87),Z1611,Z1611⟩,⟨bk109.2.1.2.1.1,(zp true [28,47,62] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨Z3176,(R (zp false [5,27,30] [] 0 0 (by decide)) u92 92),Z3176,Z3176⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zb 26 4 (by decide)),(R (R (zp false [9,15,29] [] 0 0 (by decide)) u16 16) u80 80),bk65.1.2.1.2.2.2⟩,⟨Z1099,(zp true [7,11,55] [] 0 0 (by decide)),(zp false [29,39,54] [] 0 0 (by decide)),Z1099⟩,⟨Z1959,(R (zp true [21,26,61] [] 0 0 (by decide)) u126 126),Z1959,Z1959⟩,⟨Z2645,(zp false [5,30] [46] 0 1 (by decide)),Z2645,Z2645⟩⟩,⟨⟨(R u78 Z281 78),(zb 54 0 (by decide)),(R (R (zp false [15,18,57] [] 0 0 (by decide)) u16 16) u80 80),(R u78 Z281 78)⟩,⟨(R u96 Z1241 96),(zp true [7,37,62] [] 0 0 (by decide)),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2076,(R (zp true [22,28,59] [] 0 0 (by decide)) u87 87),Z2076,Z2076⟩,⟨Z2827,(R (R (zp false [3,5,15] [] 0 0 (by decide)) u16 16) u80 80),Z2827,Z2827⟩⟩,⟨⟨Z462,(zp true [14,37] [32] 0 1 (by decide)),(zp false [17,20,57] [] 0 0 (by decide)),Z462⟩,⟨Z1466,(zp true [11,28,41] [] 0 0 (by decide)),Z1466,Z1466⟩,⟨bk107.1.2.2.1.1,(R (R (zp true [25,41,61] [] 0 0 (by decide)) u90 90) u126 126),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨bk43.2.2.2.2.1.2,(zp false [5,9,53] [] 0 0 (by decide)),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨(R (R u78 Z721 78) u80 80),(zp true [26,62] [32] 0 1 (by decide)),(zp false [20,29,33] [] 0 0 (by decide)),(R (R u78 Z721 78) u80 80)⟩,⟨Z1742,(R (zp true [14,25,59] [] 0 0 (by decide)) u90 90),Z1742,Z1742⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (zp true [35,38,61] [] 0 0 (by decide)) u126 126),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨(R u64 Z3270 64),(zp false [5,51,53] [] 0 0 (by decide)),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 34 4 (by decide)),(zp false [9,20,24] [] 0 0 (by decide)),bk65.2.1.1.2.1.2⟩,⟨Z1115,(zp true [7,21,37] [] 0 0 (by decide)),Z1115,Z1115⟩,⟨Z1987,(zp true [21,35,59] [] 0 0 (by decide)),Z1987,Z1987⟩,⟨(R u84 Z2670 84),(R (R (zp false [15,20] [46] 0 1 (by decide)) u16 16) u80 80),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z330,(zb 61 0 (by decide)),(R (R (zp false [15,23,39] [] 0 0 (by decide)) u16 16) u80 80),Z330⟩,⟨(R Z1301 u90 90),(zp true [7,55,59] [] 0 0 (by decide)),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2093,(R (zp true [22,38,55] [] 0 0 (by decide)) u87 87),Z2093,Z2093⟩,⟨(R u64 Z2854 64),(R (R (zp false [3,15,20] [] 0 0 (by decide)) u16 16) u80 80),(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨bk43.1.1.1.1.1,(zp true [21,59] [16] 1 0 (by decide)),(R (zp false [17,27,54] [] 0 0 (by decide)) u92 92),bk43.1.1.1.1.1⟩,⟨Z1507,(zp true [11,38,41] [] 0 0 (by decide)),Z1507,Z1507⟩,⟨bk43.2.1.1.2.2.2,(zp true [26,37,41] [] 0 0 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨Z3052,(zp false [5,17,24] [] 0 0 (by decide)),Z3052,Z3052⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [35,47] [32] 0 1 (by decide)),(zp false [23,24,57] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨bk43.1.2.1.1.1,(zp true [14,37,38] [] 0 0 (by decide)),bk43.1.2.1.1.1,bk43.1.2.1.1.1⟩,⟨(R u49 Z2505 49),(zp true [37,41,47] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3351,(R (R (zp false [6,15,57] [] 0 0 (by decide)) u16 16) u80 80),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 14 0 (by decide)),(R (zp false [6,27,29] [] 0 0 (by decide)) u92 92),bk65.1.1.1.2.1⟩,⟨(R u84 Z1021 84),(zp true [41,55] [32] 0 1 (by decide)),(zp false [24,29,57] [] 0 0 (by decide)),(R u84 Z1021 84)⟩,⟨Z1867,(zp true [14,55,62] [] 0 0 (by decide)),Z1867,Z1867⟩,⟨bk49.1.2.1.2.2.1,(R (zp true [38,59,61] [] 0 0 (by decide)) u126 126),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩⟩,⟨⟨Z178,(zb 41 4 (by decide)),(R (zp false [9,27,53] [] 0 0 (by decide)) u92 92),Z178⟩,⟨Z1147,(R (zp true [7,25,41] [] 0 0 (by decide)) u90 90),Z1147,Z1147⟩,⟨Z2038,(zp true [21,47,59] [] 0 0 (by decide)),Z2038,Z2038⟩,⟨Z2744,(zp false [17,57] [40] 1 0 (by decide)),Z2744,Z2744⟩⟩,⟨⟨Z366,(zp true [7,41] [16] 1 0 (by decide)),(R (R (zp false [15,29,39] [] 0 0 (by decide)) u16 16) u80 80),Z366⟩,⟨Z1323,(zp true [11,21,38] [] 0 0 (by decide)),Z1323,Z1323⟩,⟨Z2177,(R (zp true [25,26,55] [] 0 0 (by decide)) u90 90),Z2177,Z2177⟩,⟨Z2893,(zp false [3,24,53] [] 0 0 (by decide)),Z2893,Z2893⟩⟩,⟨⟨(R Z590 u16 16),(R (zp true [25,28] [16] 1 0 (by decide)) u90 90),(R (zp false [18,27,29] [] 0 0 (by decide)) u92 92),(R Z590 u16 16)⟩,⟨Z1588,(zp true [14,21,28] [] 0 0 (by decide)),Z1588,Z1588⟩,⟨bk45.1.2.1.2.2.1,(zp true [28,37,59] [] 0 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨bk45.2.2.2.1.1,(zp false [5,23,24] [] 0 0 (by decide)),bk45.2.2.2.1.1,bk45.2.2.2.1.1⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 21 0 (by decide)),(zp false [6,30,57] [] 0 0 (by decide)),bk1.1.2.1.2.2.1⟩,⟨Z1051,(zp true [59,62] [32] 0 1 (by decide)),(R (zp false [27,33,53] [] 0 0 (by decide)) u92 92),Z1051⟩,⟨bk45.1.2.1.1.1,(R (zp true [21,25,55] [] 0 0 (by decide)) u90 90),bk45.1.2.1.1.1,bk45.1.2.1.1.1⟩,⟨bk113.1.2.1.2.1,(R (zp true [55,59,61] [] 0 0 (by decide)) u126 126),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(zb 47 4 (by decide)),(R (R (zp false [15,17,33] [] 0 0 (by decide)) u16 16) u80 80),bk65.2.2.1.2.1.1⟩,⟨Z1164,(zp true [7,35,38] [] 0 0 (by decide)),Z1164,Z1164⟩,⟨Z2059,(R (R (zp true [22,25,55] [] 0 0 (by decide)) u87 87) u90 90),Z2059,Z2059⟩,⟨Z2787,(R (zp false [27,39] [46] 0 1 (by decide)) u92 92),Z2787,Z2787⟩⟩,⟨⟨(R Z404 u80 80),(zp true [11,47] [32] 0 1 (by decide)),(R (R (zp false [15,51,57] [] 0 0 (by decide)) u16 16) u80 80),(R Z404 u80 80)⟩,⟨Z1403,(R (zp true [11,25,37] [] 0 0 (by decide)) u90 90),Z1403,Z1403⟩,⟨bk43.1.2.2.1.1,(R (zp true [25,37,41] [] 0 0 (by decide)) u90 90),bk43.1.2.2.1.1,bk43.1.2.2.1.1⟩,⟨Z2971,(zp false [5,6,29] [] 0 0 (by decide)),Z2971,Z2971⟩⟩,⟨⟨bk109.1.1.1.1.1,(zp true [26,35] [32] 0 1 (by decide)),(zp false [20,24,30] [] 0 0 (by decide)),bk109.1.1.1.1.1⟩,⟨(R u96 (R (R Z1672 u80 80) u92 92) 96),(R (zp true [14,22,55] [] 0 0 (by decide)) u87 87),(R u96 (R (R Z1672 u80 80) u92 92) 96),(R u96 (R (R Z1672 u80 80) u92 92) 96)⟩,⟨bk45.2.2.1.1.1,(R (zp true [28,59,61] [] 0 0 (by decide)) u126 126),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,⟨Z3237,(R (zp false [5,27,57] [] 0 0 (by decide)) u92 92),Z3237,Z3237⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 28 1 (by decide)),(R (R (zp false [9,15,53] [] 0 0 (by decide)) u16 16) u80 80),bk65.1.2.1.1.2.1⟩,⟨Z1103,(zp true [7,14,21] [] 0 0 (by decide)),(zp false [29,53,54] [] 0 0 (by decide)),Z1103⟩,⟨Z1966,(zp true [21,28,38] [] 0 0 (by decide)),Z1966,Z1966⟩,⟨(R Z2652 u20 20),(zp false [6,39] [46] 0 1 (by decide)),(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨(R u78 Z288 78),(m.conC 9 (by decide)),(R (R (zp false [15,20,29] [] 0 0 (by decide)) u16 16) u80 80),(R u78 Z288 78)⟩,⟨(R u96 (R u84 Z1245 84) 96),(zp true [7,38,59] [] 0 0 (by decide)),(R u96 (R u84 Z1245 84) 96),(R u96 (R u84 Z1245 84) 96)⟩,⟨Z2081,(R (zp true [22,35,47] [] 0 0 (by decide)) u87 87),Z2081,Z2081⟩,⟨(R Z2836 u87 87),(R (R (zp false [3,6,15] [] 0 0 (by decide)) u16 16) u80 80),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R Z480 u14 14),(zp true [14,55] [32] 0 1 (by decide)),(zp false [17,23,53] [] 0 0 (by decide)),(R Z480 u14 14)⟩,⟨Z1489,(zp true [11,35,38] [] 0 0 (by decide)),Z1489,Z1489⟩,⟨bk107.1.2.1.2.2.2,(R (R (zp true [25,47,61] [] 0 0 (by decide)) u90 90) u126 126),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨bk43.2.2.1.2.2.2,(R (R (zp false [5,15,20] [] 0 0 (by decide)) u16 16) u80 80),bk43.2.2.1.2.2.2,bk43.2.2.1.2.2.2⟩⟩,⟨⟨Z736,(zp true [28,41] [32] 0 1 (by decide)),(zp false [20,29,54] [] 0 0 (by decide)),Z736⟩,⟨Z1756,(zp true [14,26,55] [] 0 0 (by decide)),Z1756,Z1756⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(R (zp true [35,41,61] [] 0 0 (by decide)) u126 126),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨(R u64 Z3278 64),(R (R (zp false [6,15,17] [] 0 0 (by decide)) u16 16) u80 80),(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩⟩,⟨⟨⟨Z139,(zb 35 3 (by decide)),(zp false [9,20,51] [] 0 0 (by decide)),Z139⟩,⟨Z1126,(zp true [7,21,55] [] 0 0 (by decide)),Z1126,Z1126⟩,⟨Z1991,(zp true [21,37,55] [] 0 0 (by decide)),Z1991,Z1991⟩,⟨(R u84 Z2674 84),(R (R (zp false [15,53] [40] 1 0 (by decide)) u16 16) u80 80),(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨Z341,(zb 61 4 (by decide)),(R (R (zp false [15,23,57] [] 0 0 (by decide)) u16 16) u80 80),Z341⟩,⟨Z1306,(zp true [7,59,62] [] 0 0 (by decide)),Z1306,Z1306⟩,⟨Z2097,(R (zp true [22,41,47] [] 0 0 (by decide)) u87 87),Z2097,Z2097⟩,⟨Z2863,(R (R (zp false [3,15,33] [] 0 0 (by decide)) u16 16) u80 80),Z2863,Z2863⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(zp true [21,62] [32] 0 1 (by decide)),(zp false [17,29,39] [] 0 0 (by decide)),bk107.1.1.1.2.1.1⟩,⟨Z1516,(zp true [11,41,55] [] 0 0 (by decide)),Z1516,Z1516⟩,⟨bk107.2.1.2.1.2.1,(zp true [26,38,55] [] 0 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨Z3061,(zp false [5,17,39] [] 0 0 (by decide)),Z3061,Z3061⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(zp true [35,62] [32] 0 1 (by decide)),(R (zp false [23,27,54] [] 0 0 (by decide)) u92 92),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨bk107.1.1.2.2.2.2,(R (zp true [14,37,61] [] 0 0 (by decide)) u126 126),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk113.1.1.1.1.2.2,(zp true [37,41,62] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,⟨Z3373,(zp false [6,17,29] [] 0 0 (by decide)),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 14 4 (by decide)),(R (zp false [6,27,51] [] 0 0 (by decide)) u92 92),bk65.1.1.2.1.2.1⟩,⟨(R u84 Z1028 84),(zp true [47,55] [16] 1 0 (by decide)),(zp false [24,33,53] [] 0 0 (by decide)),(R u84 Z1028 84)⟩,⟨Z1876,(R (zp true [21,22,35] [] 0 0 (by decide)) u87 87),Z1876,Z1876⟩,⟨bk49.1.2.2.1.2.1,(zp true [41,55,59] [] 0 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩⟩,⟨⟨(R u84 Z184 84),(zb 42 2 (by decide)),(zp false [9,33,53] [] 0 0 (by decide)),(R u84 Z184 84)⟩,⟨Z1152,(R (R (zp true [7,25,61] [] 0 0 (by decide)) u90 90) u126 126),Z1152,Z1152⟩,⟨Z2047,(R (zp true [21,55,61] [] 0 0 (by decide)) u126 126),Z2047,Z2047⟩,⟨Z2753,(zp false [20,53] [40] 1 0 (by decide)),Z2753,Z2753⟩⟩,⟨⟨(R Z379 u16 16),(zp true [7,55] [32] 0 0 (by decide)),(R (R (zp false [15,29,57] [] 0 0 (by decide)) u16 16) u80 80),(R Z379 u16 16)⟩,⟨Z1327,(zp true [11,21,59] [] 0 0 (by decide)),Z1327,Z1327⟩,⟨Z2196,(R (zp true [25,28,47] [] 0 0 (by decide)) u90 90),Z2196,Z2196⟩,⟨bk113.2.2.2.1.2.1,(R (zp false [3,27,57] [] 0 0 (by decide)) u92 92),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R (zp true [25,41] [32] 0 1 (by decide)) u90 90),(zp false [18,29,51] [] 0 0 (by decide)),(R (R Z614 u80 80) u92 92)⟩,⟨Z1592,(zp true [14,21,41] [] 0 0 (by decide)),Z1592,Z1592⟩,⟨bk109.1.2.2.2.2.1,(R (zp true [28,38,61] [] 0 0 (by decide)) u126 126),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨bk109.2.2.2.2.1,(zp false [5,23,57] [] 0 0 (by decide)),bk109.2.2.2.2.1,bk109.2.2.2.2.1⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 24 0 (by decide)),(zp false [6,51,57] [] 0 0 (by decide)),bk1.1.2.2.1.2.2⟩,⟨(R Z1090 u87 87),(zp true [7,11,21] [] 0 0 (by decide)),(zp false [29,30,39] [] 0 0 (by decide)),(R Z1090 u87 87)⟩,⟨bk109.1.1.2.2.2.2,(zp true [21,26,28] [] 0 0 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨bk113.2.1.2.1.2.2,(zp false [3,9] [46] 0 1 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 48 1 (by decide)),(R (R (zp false [15,17,54] [] 0 0 (by decide)) u16 16) u80 80),bk65.2.1.2.2.2.2⟩,⟨Z1172,(zp true [7,35,59] [] 0 0 (by decide)),Z1172,Z1172⟩,⟨Z2063,(R (zp true [22,26,28] [] 0 0 (by decide)) u87 87),Z2063,Z2063⟩,⟨Z2807,(zp false [29,53] [40] 1 0 (by decide)),Z2807,Z2807⟩⟩,⟨⟨Z429,(zp true [14,21] [16] 1 0 (by decide)),(zp false [17,20,24] [] 0 0 (by decide)),Z429⟩,⟨(R Z1410 u92 92),(R (zp true [11,25,59] [] 0 0 (by decide)) u90 90),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u43 Z2225 43),(R (R (zp true [25,37,61] [] 0 0 (by decide)) u90 90) u126 126),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R Z2993 u126 126),(zp false [5,9,17] [] 0 0 (by decide)),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨(R u78 Z705 78),(zp true [26,47] [16] 1 0 (by decide)),(zp false [20,24,57] [] 0 0 (by decide)),(R u78 Z705 78)⟩,⟨(R (R u96 (R (R Z1676 u80 80) u92 92) 96) u128 128),(R (zp true [14,25,26] [] 0 0 (by decide)) u90 90),(R (R u96 (R (R Z1676 u80 80) u92 92) 96) u128 128),(R (R u96 (R (R Z1676 u80 80) u92 92) 96) u128 128)⟩,⟨bk45.2.1.2.1.2.1,(zp true [35,37,41] [] 0 0 (by decide)),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,⟨(R Z3260 u128 128),(zp false [5,29,51] [] 0 0 (by decide)),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(m.conC 5 (by decide)),(zp false [9,17,24] [] 0 0 (by decide)),bk1.2.1.2.1.1⟩,⟨Z1107,(zp true [7,14,38] [] 0 0 (by decide)),(zp false [30,53,57] [] 0 0 (by decide)),Z1107⟩,⟨Z1973,(zp true [21,28,59] [] 0 0 (by decide)),Z1973,Z1973⟩,⟨(R u84 Z2661 84),(zp false [9,33] [46] 0 1 (by decide)),(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨(R u78 Z293 78),(zb 57 5 (by decide)),(R (R (zp false [15,20,51] [] 0 0 (by decide)) u16 16) u80 80),(R u78 Z293 78)⟩,⟨Z1255,(zp true [7,41,55] [] 0 0 (by decide)),Z1255,Z1255⟩,⟨Z2085,(R (zp true [22,35,62] [] 0 0 (by decide)) u87 87),Z2085,Z2085⟩,⟨Z2840,(zp false [3,6,53] [] 0 0 (by decide)),Z2840,Z2840⟩⟩,⟨⟨(R u78 Z486 78),(zp true [14,62] [32] 0 1 (by decide)),(zp false [17,24,39] [] 0 0 (by decide)),(R u78 Z486 78)⟩,⟨Z1496,(R (zp true [11,35,61] [] 0 0 (by decide)) u126 126),Z1496,Z1496⟩,⟨Z2242,(R (zp true [25,55,62] [] 0 0 (by decide)) u90 90),Z2242,Z2242⟩,⟨bk107.2.2.2.2.1.2,(R (R (zp false [5,15,33] [] 0 0 (by decide)) u16 16) u80 80),bk107.2.2.2.2.1.2,bk107.2.2.2.2.1.2⟩⟩,⟨⟨(R Z749 u16 16),(zp true [28,55] [32] 0 1 (by decide)),(zp false [20,39,53] [] 0 0 (by decide)),(R Z749 u16 16)⟩,⟨Z1775,(R (zp true [14,28,61] [] 0 0 (by decide)) u126 126),Z1775,Z1775⟩,⟨(R Z2457 u16 16),(zp true [35,55,62] [] 0 0 (by decide)),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3319,(R (R (zp false [6,15,24] [] 0 0 (by decide)) u16 16) u80 80),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z150,(zb 37 3 (by decide)),(R (zp false [9,23,27] [] 0 0 (by decide)) u92 92),Z150⟩,⟨Z1130,(R (R (zp true [7,22,25] [] 0 0 (by decide)) u87 87) u90 90),Z1130,Z1130⟩,⟨Z1995,(zp true [21,38,41] [] 0 0 (by decide)),Z1995,Z1995⟩,⟨bk49.2.2.1.2.1,(zp false [17,23] [40] 1 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨(R Z349 u87 87),(zb 62 4 (by decide)),(R (R (zp false [15,24,53] [] 0 0 (by decide)) u16 16) u80 80),(R Z349 u87 87)⟩,⟨Z1311,(zp true [11,14,35] [] 0 0 (by decide)),Z1311,Z1311⟩,⟨Z2101,(R (zp true [22,47,55] [] 0 0 (by decide)) u87 87),Z2101,Z2101⟩,⟨Z2872,(R (R (zp false [3,15,57] [] 0 0 (by decide)) u16 16) u80 80),Z2872,Z2872⟩⟩,⟨⟨bk107.1.1.2.1.1,(R (zp true [22,37] [32] 0 1 (by decide)) u87 87),(zp false [17,29,57] [] 0 0 (by decide)),bk107.1.1.2.1.1⟩,⟨Z1526,(zp true [11,47,59] [] 0 0 (by decide)),Z1526,Z1526⟩,⟨bk107.2.1.2.2.2.2,(R (zp true [26,47,61] [] 0 0 (by decide)) u126 126),bk107.2.1.2.2.2.2,bk107.2.1.2.2.2.2⟩,⟨(R u64 Z3070 64),(zp false [5,17,57] [] 0 0 (by decide)),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨Z883,(zp true [37,47] [32] 0 1 (by decide)),(zp false [23,29,57] [] 0 0 (by decide)),Z883⟩,⟨Z1840,(zp true [14,38,59] [] 0 0 (by decide)),Z1840,Z1840⟩,⟨bk113.1.1.2.1.2.1,(zp true [37,55,62] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,⟨Z3395,(zp false [6,18,29] [] 0 0 (by decide)),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 17 4 (by decide)),(zp false [6,29,33] [] 0 0 (by decide)),bk65.1.1.2.2.2.1⟩,⟨(R (R u84 Z1037 84) u92 92),(R (zp true [47,61] [32] 0 1 (by decide)) u126 126),(zp false [24,53,57] [] 0 0 (by decide)),(R (R u84 Z1037 84) u92 92)⟩,⟨Z1885,(R (zp true [21,22,47] [] 0 0 (by decide)) u87 87),Z1885,Z1885⟩,⟨bk113.1.2.2.1.2.1,(zp true [41,59,62] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨Z189,(zb 44 1 (by decide)),(zp false [9,53,57] [] 0 0 (by decide)),Z189⟩,⟨Z1156,(zp true [7,26,59] [] 0 0 (by decide)),Z1156,Z1156⟩,⟨Z2051,(R (zp true [21,61,62] [] 0 0 (by decide)) u126 126),Z2051,Z2051⟩,⟨Z2772,(R (zp false [24,27] [46] 0 1 (by decide)) u92 92),Z2772,Z2772⟩⟩,⟨⟨Z389,(R (zp true [7,61] [32] 0 1 (by decide)) u126 126),(R (R (zp false [15,30,57] [] 0 0 (by decide)) u16 16) u80 80),Z389⟩,⟨Z1360,(R (zp true [11,22,37] [] 0 0 (by decide)) u87 87),Z1360,Z1360⟩,⟨Z2203,(R (zp true [25,28,62] [] 0 0 (by decide)) u90 90),Z2203,Z2203⟩,⟨Z2946,(zp false [3,29,53] [] 0 0 (by decide)),Z2946,Z2946⟩⟩,⟨⟨Z618,(R (zp true [25,55] [32] 0 1 (by decide)) u90 90),(zp false [18,51,53] [] 0 0 (by decide)),Z618⟩,⟨(R u96 Z1604 96),(R (zp true [14,21,61] [] 0 0 (by decide)) u126 126),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨bk109.1.2.2.1.1,(zp true [28,41,62] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨(R u64 Z3169 64),(zp false [5,24,51] [] 0 0 (by decide)),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 25 5 (by decide)),(R (R (zp false [9,15,20] [] 0 0 (by decide)) u16 16) u80 80),bk65.1.2.1.2.2.1⟩,⟨Z1095,(zp true [7,11,37] [] 0 0 (by decide)),(zp false [29,33,53] [] 0 0 (by decide)),Z1095⟩,⟨Z1943,(zp true [21,26,41] [] 0 0 (by decide)),Z1943,Z1943⟩,⟨bk113.2.1.1.2.2.2,(zp false [5,17] [46] 0 1 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨Z251,(zb 51 4 (by decide)),(R (R (R (zp false [15,18,27] [] 0 0 (by decide)) u16 16) u80 80) u92 92),Z251⟩,⟨Z1211,(zp true [7,37,47] [] 0 0 (by decide)),Z1211,Z1211⟩,⟨Z2067,(R (R (zp true [22,26,61] [] 0 0 (by decide)) u87 87) u126 126),Z2067,Z2067⟩,⟨Z2815,(zp false [30,53] [46] 0 1 (by decide)),Z2815,Z2815⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(zp true [14,26] [16] 1 0 (by decide)),(zp false [17,20,39] [] 0 0 (by decide)),bk65.2.2.2.1.2.1⟩,⟨Z1423,(zp true [11,26,59] [] 0 0 (by decide)),Z1423,Z1423⟩,⟨bk107.2.1.1.1.1,(R (zp true [25,38,59] [] 0 0 (by decide)) u90 90),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨(R (R Z2997 u90 90) u126 126),(R (zp false [5,9,27] [] 0 0 (by decide)) u92 92),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨(R u78 Z717 78),(zp true [26,59] [16] 1 0 (by decide)),(R (zp false [20,27,51] [] 0 0 (by decide)) u92 92),(R u78 Z717 78)⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (zp true [14,25,38] [] 0 0 (by decide)) u90 90),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk109.2.1.2.2.1,(R (zp true [35,37,61] [] 0 0 (by decide)) u126 126),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,⟨(R u64 Z3265 64),(zp false [5,33,51] [] 0 0 (by decide)),(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 33 2 (by decide)),(zp false [9,17,39] [] 0 0 (by decide)),bk65.2.1.1.2.2.2⟩,⟨Z1111,(R (zp true [7,14,61] [] 0 0 (by decide)) u126 126),(zp false [39,53,57] [] 0 0 (by decide)),Z1111⟩,⟨Z1982,(zp true [21,35,38] [] 0 0 (by decide)),Z1982,Z1982⟩,⟨Z2665,(R (R (zp false [15,17] [40] 1 0 (by decide)) u16 16) u80 80),Z2665,Z2665⟩⟩,⟨⟨Z309,(m.conC 8 (by decide)),(R (R (zp false [15,23,24] [] 0 0 (by decide)) u16 16) u80 80),Z309⟩,⟨Z1261,(zp true [7,47,55] [] 0 0 (by decide)),Z1261,Z1261⟩,⟨Z2089,(R (R (zp true [22,37,61] [] 0 0 (by decide)) u87 87) u126 126),Z2089,Z2089⟩,⟨(R u64 Z2848 64),(zp false [3,9,23] [] 0 0 (by decide)),(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨Z500,(zp true [21,47] [16] 1 0 (by decide)),(R (zp false [17,27,29] [] 0 0 (by decide)) u92 92),Z500⟩,⟨Z1500,(zp true [11,37,55] [] 0 0 (by decide)),Z1500,Z1500⟩,⟨bk43.2.1.2.1.1,(zp true [26,28,55] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨bk107.2.2.2.2.2.2,(R (R (zp false [5,15,54] [] 0 0 (by decide)) u16 16) u80 80),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨(R Z773 u80 80),(R (zp true [28,61] [32] 0 1 (by decide)) u126 126),(R (zp false [23,24,27] [] 0 0 (by decide)) u92 92),(R Z773 u80 80)⟩,⟨Z1781,(zp true [14,35,55] [] 0 0 (by decide)),Z1781,Z1781⟩,⟨(R (R Z2485 u80 80) u128 128),(zp true [37,38,41] [] 0 0 (by decide)),(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩,⟨Z3326,(R (R (zp false [6,15,33] [] 0 0 (by decide)) u16 16) u80 80),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(zb 38 2 (by decide)),(zp false [9,23,57] [] 0 0 (by decide)),(R Z164 u20 20)⟩,⟨Z1134,(R (zp true [7,22,55] [] 0 0 (by decide)) u87 87),Z1134,Z1134⟩,⟨Z2017,(R (zp true [21,38,61] [] 0 0 (by decide)) u126 126),Z2017,Z2017⟩,⟨bk113.2.2.1.1.1,(R (zp false [17,27] [40] 1 0 (by decide)) u92 92),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨Z353,(R (zp true [7,22] [32] 0 1 (by decide)) u87 87),(R (R (R (zp false [15,27,30] [] 0 0 (by decide)) u16 16) u80 80) u92 92),Z353⟩,⟨Z1315,(zp true [11,14,55] [] 0 0 (by decide)),Z1315,Z1315⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (zp true [22,55,59] [] 0 0 (by decide)) u87 87),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨Z2879,(zp false [3,20,24] [] 0 0 (by decide)),Z2879,Z2879⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(R (zp true [22,55] [32] 0 1 (by decide)) u87 87),(zp false [17,51,53] [] 0 0 (by decide)),bk107.1.1.1.2.2.2⟩,⟨(R u78 Z1553 78),(R (zp true [11,55,61] [] 0 0 (by decide)) u126 126),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨bk107.2.2.1.1.1,(zp true [26,55,62] [] 0 0 (by decide)),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,⟨(R Z3099 u128 128),(zp false [5,20,24] [] 0 0 (by decide)),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R Z958 u20 20),(zp true [37,62] [32] 0 1 (by decide)),(R (zp false [24,27,30] [] 0 0 (by decide)) u92 92),(R Z958 u20 20)⟩,⟨Z1850,(zp true [14,41,59] [] 0 0 (by decide)),Z1850,Z1850⟩,⟨bk113.1.1.2.2.2.1,(zp true [38,41,55] [] 0 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,⟨Z3417,(zp false [6,20,39] [] 0 0 (by decide)),Z3417,Z3417⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 11 2 (by decide)),(zp false [6,23,29] [] 0 0 (by decide)),bk1.1.1.2.1.2.2⟩,⟨(R Z988 u87 87),(R (zp true [38,61] [32] 0 1 (by decide)) u126 126),(R (zp false [24,27,57] [] 0 0 (by decide)) u92 92),(R Z988 u87 87)⟩,⟨Z1859,(zp true [14,47,62] [] 0 0 (by decide)),Z1859,Z1859⟩,⟨Z2522,(zp true [38,55,59] [] 0 0 (by decide)),Z2522,Z2522⟩⟩,⟨⟨(R u84 Z173 84),(zb 41 1 (by decide)),(zp false [9,24,57] [] 0 0 (by decide)),(R u84 Z173 84)⟩,⟨Z1144,(R (zp true [7,25,35] [] 0 0 (by decide)) u90 90),Z1144,Z1144⟩,⟨Z2025,(R (zp true [21,41,61] [] 0 0 (by decide)) u126 126),Z2025,Z2025⟩,⟨bk113.2.1.2.2.2.1,(zp false [17,39] [46] 0 1 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨Z360,(zp true [7,28] [32] 0 1 (by decide)),(R (R (R (zp false [15,27,57] [] 0 0 (by decide)) u16 16) u80 80) u92 92),Z360⟩,⟨Z1320,(zp true [11,21,26] [] 0 0 (by decide)),Z1320,Z1320⟩,⟨Z2170,(R (R (zp true [22,61,62] [] 0 0 (by decide)) u87 87) u126 126),Z2170,Z2170⟩,⟨(R Z2890 u128 128),(R (zp false [3,23,27] [] 0 0 (by decide)) u92 92),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R Z587 u16 16),(R (zp true [22,62] [16] 1 0 (by decide)) u87 87),(zp false [18,23,29] [] 0 0 (by decide)),(R Z587 u16 16)⟩,⟨Z1585,(R (zp true [14,21,22] [] 0 0 (by decide)) u87 87),Z1585,Z1585⟩,⟨bk45.2.1.1.1.2.1,(R (zp true [28,35,61] [] 0 0 (by decide)) u126 126),bk45.2.1.1.1.2.1,bk45.2.1.1.1.2.1⟩,⟨(R (R Z3104 u92 92) u128 128),(zp false [5,20,53] [] 0 0 (by decide)),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 18 4 (by decide)),(zp false [6,29,57] [] 0 0 (by decide)),(R u65 Z34 65)⟩,⟨Z1044,(R (zp true [55,61] [32] 0 1 (by decide)) u126 126),(R (zp false [27,29,57] [] 0 0 (by decide)) u92 92),Z1044⟩,⟨Z1890,(R (zp true [21,25,28] [] 0 0 (by decide)) u90 90),Z1890,Z1890⟩,⟨bk113.1.2.2.1.2.2,(R (zp true [47,59,61] [] 0 0 (by decide)) u126 126),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(zb 47 1 (by decide)),(R (R (R (zp false [15,17,27] [] 0 0 (by decide)) u16 16) u80 80) u92 92),bk65.2.2.1.2.1.2⟩,⟨Z1161,(zp true [7,28,59] [] 0 0 (by decide)),Z1161,Z1161⟩,⟨Z2056,(R (R (zp true [22,25,38] [] 0 0 (by decide)) u87 87) u90 90),Z2056,Z2056⟩,⟨(R Z2784 u126 126),(zp false [24,57] [46] 0 1 (by decide)),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R Z400 u80 80),(R (zp true [11,22] [32] 0 1 (by decide)) u87 87),(R (R (zp false [15,39,53] [] 0 0 (by decide)) u16 16) u80 80),(R Z400 u80 80)⟩,⟨Z1371,(R (zp true [11,22,62] [] 0 0 (by decide)) u87 87),Z1371,Z1371⟩,⟨bk43.1.2.2.2.1.2,(R (R (zp true [25,35,61] [] 0 0 (by decide)) u90 90) u126 126),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨Z2965,(zp false [5,6,17] [] 0 0 (by decide)),Z2965,Z2965⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (zp true [25,62] [16] 1 0 (by decide)) u90 90),(zp false [20,23,57] [] 0 0 (by decide)),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1614,(R (zp true [14,22,37] [] 0 0 (by decide)) u87 87),Z1614,Z1614⟩,⟨(R u109 Z2328 109),(zp true [28,55,59] [] 0 0 (by decide)),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3183,(R (zp false [5,27,33] [] 0 0 (by decide)) u92 92),Z3183,Z3183⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 27 0 (by decide)),(R (R (zp false [9,15,33] [] 0 0 (by decide)) u16 16) u80 80),bk65.1.2.2.1.1⟩,⟨Z1100,(zp true [7,11,59] [] 0 0 (by decide)),(zp false [29,51,53] [] 0 0 (by decide)),Z1100⟩,⟨Z1962,(zp true [21,26,62] [] 0 0 (by decide)),Z1962,Z1962⟩,⟨Z2649,(zp false [5,53] [40] 1 0 (by decide)),Z2649,Z2649⟩⟩,⟨⟨(R u78 Z282 78),(m.conC 3 (by decide)),(R (R (zp false [15,20,23] [] 0 0 (by decide)) u16 16) u80 80),(R u78 Z282 78)⟩,⟨(R u96 Z1242 96),(zp true [7,38,41] [] 0 0 (by decide)),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2077,(R (R (zp true [22,28,61] [] 0 0 (by decide)) u87 87) u126 126),Z2077,Z2077⟩,⟨Z2830,(zp false [3,5,24] [] 0 0 (by decide)),Z2830,Z2830⟩⟩,⟨⟨Z463,(zp true [14,38] [32] 0 1 (by decide)),(zp false [17,23,24] [] 0 0 (by decide)),Z463⟩,⟨Z1477,(zp true [11,28,55] [] 0 0 (by decide)),Z1477,Z1477⟩,⟨bk107.2.1.1.1.2.2,(R (zp true [25,41,62] [] 0 0 (by decide)) u90 90),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨bk43.2.2.2.1.2.2,(zp false [5,9,57] [] 0 0 (by decide)),bk43.2.2.2.1.2.2,bk43.2.2.2.1.2.2⟩⟩,⟨⟨(R u78 Z722 78),(zp true [28,35] [32] 0 1 (by decide)),(zp false [20,29,39] [] 0 0 (by decide)),(R u78 Z722 78)⟩,⟨Z1745,(R (R (zp true [14,25,61] [] 0 0 (by decide)) u90 90) u126 126),Z1745,Z1745⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp true [35,38,62] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨(R u64 Z3272 64),(zp false [5,51,57] [] 0 0 (by decide)),(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 35 0 (by decide)),(R (zp false [9,20,27] [] 0 0 (by decide)) u92 92),bk65.2.1.1.2.2.1⟩,⟨Z1119,(zp true [7,21,38] [] 0 0 (by decide)),Z1119,Z1119⟩,⟨Z1988,(R (zp true [21,35,61] [] 0 0 (by decide)) u126 126),Z1988,Z1988⟩,⟨Z2671,(R (R (zp false [15,23] [40] 1 0 (by decide)) u16 16) u80 80),Z2671,Z2671⟩⟩,⟨⟨Z331,(zb 61 1 (by decide)),(R (R (zp false [15,23,51] [] 0 0 (by decide)) u16 16) u80 80),Z331⟩,⟨(R Z1302 u90 90),(R (zp true [7,55,61] [] 0 0 (by decide)) u126 126),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2094,(R (zp true [22,38,59] [] 0 0 (by decide)) u87 87),Z2094,Z2094⟩,⟨(R u64 Z2855 64),(R (R (zp false [3,15,23] [] 0 0 (by decide)) u16 16) u80 80),(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(zp true [21,59] [32] 0 1 (by decide)),(R (zp false [17,27,57] [] 0 0 (by decide)) u92 92),bk43.1.1.1.1.2.2⟩,⟨Z1513,(zp true [11,38,55] [] 0 0 (by decide)),Z1513,Z1513⟩,⟨bk43.2.1.1.2.2.1,(zp true [26,37,55] [] 0 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨(R u64 Z3053 64),(R (zp false [5,17,27] [] 0 0 (by decide)) u92 92),(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [35,55] [32] 0 1 (by decide)),(R (zp false [23,27,33] [] 0 0 (by decide)) u92 92),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1807,(zp true [14,37,41] [] 0 0 (by decide)),Z1807,Z1807⟩,⟨bk113.1.1.1.2.1,(zp true [37,41,55] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,⟨Z3352,(zp false [6,17,18] [] 0 0 (by decide)),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 14 1 (by decide)),(R (zp false [6,27,30] [] 0 0 (by decide)) u92 92),bk65.1.1.1.2.2.1⟩,⟨(R u84 Z1022 84),(zp true [41,59] [32] 0 1 (by decide)),(zp false [24,30,53] [] 0 0 (by decide)),(R u84 Z1022 84)⟩,⟨Z1869,(R (zp true [14,59,61] [] 0 0 (by decide)) u126 126),Z1869,Z1869⟩,⟨bk49.1.2.1.2.1,(zp true [38,59,62] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨(R u84 Z179 84),(zb 41 5 (by decide)),(R (zp false [9,27,57] [] 0 0 (by decide)) u92 92),(R u84 Z179 84)⟩,⟨Z1149,(R (zp true [7,25,47] [] 0 0 (by decide)) u90 90),Z1149,Z1149⟩,⟨Z2043,(R (zp true [21,47,61] [] 0 0 (by decide)) u126 126),Z2043,Z2043⟩,⟨Z2748,(zp false [17,57] [46] 0 1 (by decide)),Z2748,Z2748⟩⟩,⟨⟨Z372,(zp true [7,41] [32] 0 1 (by decide)),(R (R (zp false [15,29,51] [] 0 0 (by decide)) u16 16) u80 80),Z372⟩,⟨Z1324,(zp true [11,21,41] [] 0 0 (by decide)),Z1324,Z1324⟩,⟨Z2178,(R (R (zp true [25,26,61] [] 0 0 (by decide)) u90 90) u126 126),Z2178,Z2178⟩,⟨bk49.2.2.2.1.1,(zp false [3,24,54] [] 0 0 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨(R Z591 u16 16),(R (zp true [25,35] [32] 0 1 (by decide)) u90 90),(R (zp false [18,27,53] [] 0 0 (by decide)) u92 92),(R Z591 u16 16)⟩,⟨Z1589,(zp true [14,21,35] [] 0 0 (by decide)),Z1589,Z1589⟩,⟨bk45.1.2.1.2.1,(R (zp true [28,37,61] [] 0 0 (by decide)) u126 126),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,⟨bk45.2.2.2.2.1.2,(R (zp false [5,23,27] [] 0 0 (by decide)) u92 92),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 22 0 (by decide)),(zp false [6,39,53] [] 0 0 (by decide)),bk1.1.2.1.1.2.2⟩,⟨Z1068,(R (zp true [61,62] [16] 1 0 (by decide)) u126 126),(R (zp false [27,39,57] [] 0 0 (by decide)) u92 92),Z1068⟩,⟨bk109.1.1.2.1.1,(R (zp true [21,25,59] [] 0 0 (by decide)) u90 90),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨bk49.2.1.2.1.2.1,(zp true [55,59,62] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(m.conC 10 (by decide)),(R (R (zp false [15,17,39] [] 0 0 (by decide)) u16 16) u80 80),bk65.2.2.1.2.2.1⟩,⟨Z1165,(zp true [7,35,41] [] 0 0 (by decide)),Z1165,Z1165⟩,⟨Z2060,(R (R (zp true [22,25,59] [] 0 0 (by decide)) u87 87) u90 90),Z2060,Z2060⟩,⟨Z2795,(R (zp false [27,53] [46] 0 1 (by decide)) u92 92),Z2795,Z2795⟩⟩,⟨⟨(R Z405 u80 80),(zp true [11,59] [32] 0 1 (by decide)),(R (R (zp false [15,53,57] [] 0 0 (by decide)) u16 16) u80 80),(R Z405 u80 80)⟩,⟨(R Z1407 u92 92),(R (zp true [11,25,41] [] 0 0 (by decide)) u90 90),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨bk43.1.2.1.2.2.2,(R (zp true [25,37,47] [] 0 0 (by decide)) u90 90),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨Z2972,(zp false [5,6,53] [] 0 0 (by decide)),Z2972,Z2972⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(zp true [26,37] [32] 0 1 (by decide)),(zp false [20,24,33] [] 0 0 (by decide)),bk109.1.1.1.2.2.1⟩,⟨(R (R u96 (R Z1673 u92 92) 96) u128 128),(R (zp true [14,22,59] [] 0 0 (by decide)) u87 87),(R (R u96 (R Z1673 u92 92) 96) u128 128),(R (R u96 (R Z1673 u92 92) 96) u128 128)⟩,⟨bk45.2.2.1.1.2.2,(zp true [28,59,62] [] 0 0 (by decide)),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩,⟨Z3252,(zp false [5,29,30] [] 0 0 (by decide)),Z3252,Z3252⟩⟩⟩,⟨⟨⟨Z88,(zb 28 2 (by decide)),(R (R (zp false [9,15,57] [] 0 0 (by decide)) u16 16) u80 80),Z88⟩,⟨Z1104,(R (zp true [7,14,25] [] 0 0 (by decide)) u90 90),(zp false [29,53,57] [] 0 0 (by decide)),Z1104⟩,⟨Z1967,(zp true [21,28,41] [] 0 0 (by decide)),Z1967,Z1967⟩,⟨(R Z2653 u20 20),(zp false [6,57] [40] 0 0 (by decide)),(R Z2653 u20 20),(R Z2653 u20 20)⟩⟩,⟨⟨Z289,(zb 57 1 (by decide)),(R (R (zp false [15,20,30] [] 0 0 (by decide)) u16 16) u80 80),Z289⟩,⟨(R u84 Z1246 84),(R (zp true [7,38,61] [] 0 0 (by decide)) u126 126),(R u84 Z1246 84),(R u84 Z1246 84)⟩,⟨Z2082,(R (zp true [22,35,55] [] 0 0 (by decide)) u87 87),Z2082,Z2082⟩,⟨(R Z2837 u87 87),(R (zp false [3,6,27] [] 0 0 (by decide)) u92 92),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨Z483,(zp true [14,59] [32] 0 1 (by decide)),(zp false [17,23,57] [] 0 0 (by decide)),Z483⟩,⟨Z1490,(zp true [11,35,41] [] 0 0 (by decide)),Z1490,Z1490⟩,⟨bk107.1.2.1.2.2.1,(R (zp true [25,47,62] [] 0 0 (by decide)) u90 90),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨bk43.2.2.2.2.2.1,(R (R (zp false [5,15,23] [] 0 0 (by decide)) u16 16) u80 80),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨(R Z746 u16 16),(zp true [28,47] [16] 1 0 (by decide)),(zp false [20,29,57] [] 0 0 (by decide)),(R Z746 u16 16)⟩,⟨Z1768,(zp true [14,26,62] [] 0 0 (by decide)),Z1768,Z1768⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp true [35,47,55] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,⟨(R u64 Z3281 64),(R (R (zp false [6,15,18] [] 0 0 (by decide)) u16 16) u80 80),(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩⟩,⟨⟨⟨Z141,(zb 37 0 (by decide)),(zp false [9,20,53] [] 0 0 (by decide)),Z141⟩,⟨Z1127,(zp true [7,21,59] [] 0 0 (by decide)),Z1127,Z1127⟩,⟨Z1992,(zp true [21,37,59] [] 0 0 (by decide)),Z1992,Z1992⟩,⟨Z2675,(R (R (zp false [15,53] [46] 0 1 (by decide)) u16 16) u80 80),Z2675,Z2675⟩⟩,⟨⟨Z344,(m.conC 6 (by decide)),(R (R (R (zp false [15,24,27] [] 0 0 (by decide)) u16 16) u80 80) u92 92),Z344⟩,⟨Z1308,(R (zp true [7,61,62] [] 0 0 (by decide)) u126 126),Z1308,Z1308⟩,⟨Z2098,(R (zp true [22,41,59] [] 0 0 (by decide)) u87 87),Z2098,Z2098⟩,⟨Z2867,(R (R (zp false [3,15,39] [] 0 0 (by decide)) u16 16) u80 80),Z2867,Z2867⟩⟩,⟨⟨bk107.1.1.1.1.1,(R (R (zp true [22,25] [16] 1 0 (by decide)) u87 87) u90 90),(zp false [17,29,51] [] 0 0 (by decide)),bk107.1.1.1.1.1⟩,⟨Z1517,(zp true [11,41,59] [] 0 0 (by decide)),Z1517,Z1517⟩,⟨bk107.2.1.2.2.1.1,(zp true [26,41,55] [] 0 0 (by decide)),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,⟨(R u64 Z3063 64),(zp false [5,17,51] [] 0 0 (by decide)),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [37,38] [32] 0 1 (by decide)),(R (zp false [23,27,57] [] 0 0 (by decide)) u92 92),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨bk107.1.1.2.2.2.1,(zp true [14,37,62] [] 0 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk113.1.1.1.1.2.1,(zp true [37,47,55] [] 0 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,⟨Z3375,(zp false [6,17,39] [] 0 0 (by decide)),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 14 5 (by decide)),(R (zp false [6,27,53] [] 0 0 (by decide)) u92 92),bk65.1.1.2.1.2.2⟩,⟨(R u84 Z1031 84),(zp true [47,55] [32] 0 1 (by decide)),(zp false [24,39,51] [] 0 0 (by decide)),(R u84 Z1031 84)⟩,⟨Z1879,(R (zp true [21,22,37] [] 0 0 (by decide)) u87 87),Z1879,Z1879⟩,⟨bk49.1.2.2.2.2.2,(R (zp true [41,55,61] [] 0 0 (by decide)) u126 126),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨Z185,(zb 42 3 (by decide)),(zp false [9,33,57] [] 0 0 (by decide)),Z185⟩,⟨Z1153,(R (zp true [7,25,62] [] 0 0 (by decide)) u90 90),Z1153,Z1153⟩,⟨Z2048,(zp true [21,55,62] [] 0 0 (by decide)),Z2048,Z2048⟩,⟨Z2754,(zp false [23,24] [46] 0 1 (by decide)),Z2754,Z2754⟩⟩,⟨⟨Z380,(zp true [7,55] [32] 0 1 (by decide)),(R (R (zp false [15,30,39] [] 0 0 (by decide)) u16 16) u80 80),Z380⟩,⟨Z1329,(R (zp true [11,21,61] [] 0 0 (by decide)) u126 126),Z1329,Z1329⟩,⟨Z2199,(R (zp true [25,28,55] [] 0 0 (by decide)) u90 90),Z2199,Z2199⟩,⟨bk113.2.2.2.2.1.2,(zp false [3,29,33] [] 0 0 (by decide)),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨(R Z615 u92 92),(R (zp true [25,47] [16] 1 0 (by decide)) u90 90),(zp false [18,29,53] [] 0 0 (by decide)),(R Z615 u92 92)⟩,⟨(R u96 Z1599 96),(zp true [14,21,47] [] 0 0 (by decide)),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨bk109.1.2.2.2.1,(zp true [28,38,62] [] 0 0 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨bk109.2.2.1.2.2.1,(R (zp false [5,24,27] [] 0 0 (by decide)) u92 92),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 25 1 (by decide)),(zp false [6,53,54] [] 0 0 (by decide)),bk1.1.2.2.2.1.1⟩,⟨(R Z1091 u87 87),(R (zp true [7,11,25] [] 0 0 (by decide)) u90 90),(zp false [29,30,53] [] 0 0 (by decide)),(R Z1091 u87 87)⟩,⟨bk109.1.1.2.2.2.1,(zp true [21,26,35] [] 0 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨bk113.2.1.1.2.2.1,(zp false [3,24] [46] 0 1 (by decide)),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 48 4 (by decide)),(R (R (zp false [15,17,57] [] 0 0 (by decide)) u16 16) u80 80),bk65.2.2.1.1.1⟩,⟨Z1201,(R (zp true [7,35,61] [] 0 0 (by decide)) u126 126),Z1201,Z1201⟩,⟨Z2064,(R (zp true [22,26,47] [] 0 0 (by decide)) u87 87),Z2064,Z2064⟩,⟨Z2808,(zp false [29,53] [46] 0 1 (by decide)),Z2808,Z2808⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(zp true [14,21] [32] 0 1 (by decide)),(R (zp false [17,20,27] [] 0 0 (by decide)) u92 92),bk65.2.2.2.2.2.1⟩,⟨(R Z1411 u92 92),(R (R (zp true [11,25,61] [] 0 0 (by decide)) u90 90) u126 126),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨bk107.1.2.2.2.2.1,(R (zp true [25,37,62] [] 0 0 (by decide)) u90 90),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨(R (R Z2994 u90 90) u126 126),(zp false [5,9,20] [] 0 0 (by decide)),(R (R Z2994 u90 90) u126 126),(R (R Z2994 u90 90) u126 126)⟩⟩,⟨⟨(R u78 Z714 78),(zp true [26,47] [32] 0 1 (by decide)),(R (zp false [20,27,29] [] 0 0 (by decide)) u92 92),(R u78 Z714 78)⟩,⟨(R (R u96 (R (R Z1677 u80 80) u92 92) 96) u128 128),(R (zp true [14,25,28] [] 0 0 (by decide)) u90 90),(R (R u96 (R (R Z1677 u80 80) u92 92) 96) u128 128),(R (R u96 (R (R Z1677 u80 80) u92 92) 96) u128 128)⟩,⟨bk109.2.2.1.1.1,(zp true [35,37,47] [] 0 0 (by decide)),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,⟨(R Z3261 u128 128),(zp false [5,29,53] [] 0 0 (by decide)),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.1,(m.conC 11 (by decide)),(R (zp false [9,17,27] [] 0 0 (by decide)) u92 92),bk1.2.1.2.1.2.1⟩,⟨Z1108,(zp true [7,14,41] [] 0 0 (by decide)),(zp false [33,39,53] [] 0 0 (by decide)),Z1108⟩,⟨Z1976,(R (zp true [21,28,61] [] 0 0 (by decide)) u126 126),Z1976,Z1976⟩,⟨Z2662,(zp false [9,51] [46] 0 1 (by decide)),Z2662,Z2662⟩⟩,⟨⟨Z296,(m.conC 2 (by decide)),(R (R (zp false [15,20,53] [] 0 0 (by decide)) u16 16) u80 80),Z296⟩,⟨Z1257,(zp true [7,41,59] [] 0 0 (by decide)),Z1257,Z1257⟩,⟨Z2086,(R (zp true [22,37,41] [] 0 0 (by decide)) u87 87),Z2086,Z2086⟩,⟨(R u64 Z2842 64),(zp false [3,6,57] [] 0 0 (by decide)),(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨(R u78 Z492 78),(R (zp true [21,25] [32] 0 1 (by decide)) u90 90),(zp false [17,24,53] [] 0 0 (by decide)),(R u78 Z492 78)⟩,⟨Z1497,(zp true [11,35,62] [] 0 0 (by decide)),Z1497,Z1497⟩,⟨bk43.2.1.2.1.2.2,(R (R (zp true [25,59,61] [] 0 0 (by decide)) u90 90) u126 126),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨bk107.2.2.2.1.2.2,(R (R (zp false [5,15,39] [] 0 0 (by decide)) u16 16) u80 80),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩,⟨⟨Z750,(zp true [28,59] [16] 1 0 (by decide)),(zp false [20,51,53] [] 0 0 (by decide)),Z750⟩,⟨Z1778,(zp true [14,28,62] [] 0 0 (by decide)),Z1778,Z1778⟩,⟨(R Z2482 u128 128),(R (zp true [35,59,61] [] 0 0 (by decide)) u126 126),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3322,(R (R (R (zp false [6,15,27] [] 0 0 (by decide)) u16 16) u80 80) u92 92),Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z156,(zb 37 4 (by decide)),(zp false [9,23,33] [] 0 0 (by decide)),Z156⟩,⟨Z1131,(R (zp true [7,22,37] [] 0 0 (by decide)) u87 87),Z1131,Z1131⟩,⟨Z1996,(zp true [21,38,47] [] 0 0 (by decide)),Z1996,Z1996⟩,⟨bk113.2.2.1.2.1,(zp false [17,23] [46] 0 1 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨(R Z350 u87 87),(zb 62 5 (by decide)),(R (R (zp false [15,24,54] [] 0 0 (by decide)) u16 16) u80 80),(R Z350 u87 87)⟩,⟨Z1312,(zp true [11,14,37] [] 0 0 (by decide)),Z1312,Z1312⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (zp true [22,47,59] [] 0 0 (by decide)) u87 87),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨Z2873,(R (zp false [3,17,27] [] 0 0 (by decide)) u92 92),Z2873,Z2873⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(R (zp true [22,38] [32] 0 1 (by decide)) u87 87),(zp false [17,30,53] [] 0 0 (by decide)),bk107.1.1.2.1.2.1⟩,⟨Z1528,(R (zp true [11,47,61] [] 0 0 (by decide)) u126 126),Z1528,Z1528⟩,⟨bk107.2.1.2.2.1.2,(zp true [26,47,62] [] 0 0 (by decide)),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,⟨(R u64 Z3071 64),(R (zp false [5,18,27] [] 0 0 (by decide)) u92 92),(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨(R Z907 u20 20),(zp true [37,55] [32] 0 1 (by decide)),(zp false [23,33,51] [] 0 0 (by decide)),(R Z907 u20 20)⟩,⟨Z1841,(R (zp true [14,38,61] [] 0 0 (by decide)) u126 126),Z1841,Z1841⟩,⟨bk113.1.1.2.1.1,(R (zp true [37,59,61] [] 0 0 (by decide)) u126 126),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,⟨Z3399,(zp false [6,18,39] [] 0 0 (by decide)),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(zb 17 5 (by decide)),(zp false [6,29,39] [] 0 0 (by decide)),bk65.1.1.2.2.1.1⟩,⟨(R (R u84 Z1039 84) u92 92),(zp true [47,62] [32] 0 1 (by decide)),(R (zp false [27,29,39] [] 0 0 (by decide)) u92 92),(R (R u84 Z1039 84) u92 92)⟩,⟨Z1886,(R (zp true [21,22,55] [] 0 0 (by decide)) u87 87),Z1886,Z1886⟩,⟨bk113.1.2.1.2.2.2,(R (zp true [41,61,62] [] 0 0 (by decide)) u126 126),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨Z194,(zb 44 4 (by decide)),(R (R (zp false [15,17,18] [] 0 0 (by decide)) u16 16) u80 80),Z194⟩,⟨Z1157,(R (zp true [7,26,61] [] 0 0 (by decide)) u126 126),Z1157,Z1157⟩,⟨Z2052,(R (R (zp true [22,25,26] [] 0 0 (by decide)) u87 87) u90 90),Z2052,Z2052⟩,⟨Z2776,(zp false [24,29] [40] 1 0 (by decide)),Z2776,Z2776⟩⟩,⟨⟨Z391,(zp true [7,62] [32] 0 1 (by decide)),(R (R (zp false [15,33,39] [] 0 0 (by decide)) u16 16) u80 80),Z391⟩,⟨Z1361,(R (zp true [11,22,47] [] 0 0 (by decide)) u87 87),Z1361,Z1361⟩,⟨Z2204,(R (zp true [25,35,37] [] 0 0 (by decide)) u90 90),Z2204,Z2204⟩,⟨Z2950,(zp false [3,29,54] [] 0 0 (by decide)),Z2950,Z2950⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(R (zp true [25,59] [16] 1 0 (by decide)) u90 90),(zp false [20,23,24] [] 0 0 (by decide)),bk45.1.1.1.2.2.1⟩,⟨(R u96 Z1605 96),(zp true [14,21,62] [] 0 0 (by decide)),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨bk109.1.2.1.2.2.1,(zp true [28,47,55] [] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨(R u64 Z3171 64),(zp false [5,24,53] [] 0 0 (by decide)),(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 26 0 (by decide)),(R (R (zp false [9,15,23] [] 0 0 (by decide)) u16 16) u80 80),bk65.1.2.1.1.2.2⟩,⟨Z1096,(zp true [7,11,38] [] 0 0 (by decide)),(zp false [29,33,54] [] 0 0 (by decide)),Z1096⟩,⟨Z1949,(zp true [21,26,47] [] 0 0 (by decide)),Z1949,Z1949⟩,⟨Z2626,(R (zp false [5,27] [46] 0 1 (by decide)) u92 92),Z2626,Z2626⟩⟩,⟨⟨Z263,(zb 51 5 (by decide)),(R (R (zp false [15,18,29] [] 0 0 (by decide)) u16 16) u80 80),Z263⟩,⟨Z1217,(zp true [7,37,55] [] 0 0 (by decide)),Z1217,Z1217⟩,⟨Z2068,(R (zp true [22,26,62] [] 0 0 (by decide)) u87 87),Z2068,Z2068⟩,⟨Z2816,(zp false [39,54] [46] 0 1 (by decide)),Z2816,Z2816⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(zp true [14,26] [32] 0 1 (by decide)),(zp false [17,20,51] [] 0 0 (by decide)),bk65.2.2.2.2.1.1⟩,⟨Z1429,(R (zp true [11,26,61] [] 0 0 (by decide)) u126 126),Z1429,Z1429⟩,⟨bk107.1.2.2.2.1.1,(R (R (zp true [25,38,61] [] 0 0 (by decide)) u90 90) u126 126),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨(R (R Z2998 u90 90) u126 126),(zp false [5,9,29] [] 0 0 (by decide)),(R (R Z2998 u90 90) u126 126),(R (R Z2998 u90 90) u126 126)⟩⟩,⟨⟨(R (R u78 Z718 78) u80 80),(zp true [26,59] [32] 0 1 (by decide)),(R (zp false [20,27,53] [] 0 0 (by decide)) u92 92),(R (R u78 Z718 78) u80 80)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (zp true [14,25,41] [] 0 0 (by decide)) u90 90),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨(R u109 (R u78 Z2362 78) 109),(zp true [35,38,47] [] 0 0 (by decide)),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R u64 Z3266 64),(zp false [5,33,53] [] 0 0 (by decide)),(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 33 3 (by decide)),(zp false [9,17,53] [] 0 0 (by decide)),bk65.2.1.2.1.1⟩,⟨Z1112,(R (zp true [7,21,22] [] 0 0 (by decide)) u87 87),Z1112,Z1112⟩,⟨Z1983,(zp true [21,35,41] [] 0 0 (by decide)),Z1983,Z1983⟩,⟨(R u84 Z2667 84),(R (R (zp false [15,17] [46] 0 0 (by decide)) u16 16) u80 80),(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨Z310,(zb 59 5 (by decide)),(R (R (R (zp false [15,23,27] [] 0 0 (by decide)) u16 16) u80 80) u92 92),Z310⟩,⟨Z1270,(zp true [7,47,59] [] 0 0 (by decide)),Z1270,Z1270⟩,⟨Z2090,(R (zp true [22,37,62] [] 0 0 (by decide)) u87 87),Z2090,Z2090⟩,⟨(R u64 Z2851 64),(zp false [3,9,53] [] 0 0 (by decide)),(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R u78 Z503 78),(zp true [21,47] [32] 0 1 (by decide)),(R (zp false [17,27,39] [] 0 0 (by decide)) u92 92),(R u78 Z503 78)⟩,⟨Z1501,(zp true [11,37,59] [] 0 0 (by decide)),Z1501,Z1501⟩,⟨bk43.2.1.2.2.2.1,(zp true [26,28,59] [] 0 0 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨bk107.2.2.2.2.2.1,(R (R (zp false [5,15,57] [] 0 0 (by decide)) u16 16) u80 80),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨(R Z774 u80 80),(zp true [28,62] [32] 0 1 (by decide)),(zp false [23,24,33] [] 0 0 (by decide)),(R Z774 u80 80)⟩,⟨Z1782,(zp true [14,35,59] [] 0 0 (by decide)),Z1782,Z1782⟩,⟨(R (R Z2486 u80 80) u128 128),(zp true [37,38,47] [] 0 0 (by decide)),(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩,⟨Z3327,(R (R (zp false [6,15,39] [] 0 0 (by decide)) u16 16) u80 80),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(zb 38 3 (by decide)),(R (zp false [9,24,27] [] 0 0 (by decide)) u92 92),(R Z165 u20 20)⟩,⟨Z1135,(R (zp true [7,22,59] [] 0 0 (by decide)) u87 87),Z1135,Z1135⟩,⟨Z2018,(zp true [21,38,62] [] 0 0 (by decide)),Z2018,Z2018⟩,⟨bk113.2.2.2.1.1,(R (zp false [17,27] [46] 0 1 (by decide)) u92 92),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨Z354,(R (zp true [7,25] [16] 1 0 (by decide)) u90 90),(R (R (R (zp false [15,27,33] [] 0 0 (by decide)) u16 16) u80 80) u92 92),Z354⟩,⟨Z1316,(zp true [11,14,59] [] 0 0 (by decide)),Z1316,Z1316⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (R (zp true [22,55,61] [] 0 0 (by decide)) u87 87) u126 126),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨Z2882,(R (zp false [3,20,27] [] 0 0 (by decide)) u92 92),Z2882,Z2882⟩⟩,⟨⟨Z559,(R (zp true [22,59] [16] 1 0 (by decide)) u87 87),(zp false [17,51,57] [] 0 0 (by decide)),Z559⟩,⟨(R u96 (R u78 Z1559 78) 96),(zp true [11,55,62] [] 0 0 (by decide)),(R u96 (R u78 Z1559 78) 96),(R u96 (R u78 Z1559 78) 96)⟩,⟨Z2294,(R (zp true [26,59,61] [] 0 0 (by decide)) u126 126),Z2294,Z2294⟩,⟨(R (R Z3100 u92 92) u128 128),(R (zp false [5,20,27] [] 0 0 (by decide)) u92 92),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨(R Z959 u20 20),(zp true [38,41] [32] 0 1 (by decide)),(R (zp false [24,27,39] [] 0 0 (by decide)) u92 92),(R Z959 u20 20)⟩,⟨Z1851,(R (zp true [14,41,61] [] 0 0 (by decide)) u126 126),Z1851,Z1851⟩,⟨bk113.1.2.1.1.2.2,(zp true [38,41,59] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,⟨Z3418,(zp false [6,20,51] [] 0 0 (by decide)),Z3418,Z3418⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(zb 11 3 (by decide)),(zp false [6,24,29] [] 0 0 (by decide)),(R u1 Z18 1)⟩,⟨(R u84 Z1016 84),(zp true [38,62] [32] 0 1 (by decide)),(zp false [24,29,30] [] 0 0 (by decide)),(R u84 Z1016 84)⟩,⟨Z1862,(zp true [14,55,59] [] 0 0 (by decide)),Z1862,Z1862⟩,⟨bk49.1.2.1.2.2.2,(R (zp true [38,55,61] [] 0 0 (by decide)) u126 126),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩⟩,⟨⟨(R u84 Z175 84),(zb 41 2 (by decide)),(R (zp false [9,27,29] [] 0 0 (by decide)) u92 92),(R u84 Z175 84)⟩,⟨Z1145,(R (zp true [7,25,37] [] 0 0 (by decide)) u90 90),Z1145,Z1145⟩,⟨Z2028,(zp true [21,41,62] [] 0 0 (by decide)),Z2028,Z2028⟩,⟨Z2731,(zp false [17,53] [40] 1 0 (by decide)),Z2731,Z2731⟩⟩,⟨⟨Z363,(zp true [7,35] [32] 0 1 (by decide)),(R (R (zp false [15,29,30] [] 0 0 (by decide)) u16 16) u80 80),Z363⟩,⟨Z1321,(zp true [11,21,28] [] 0 0 (by decide)),Z1321,Z1321⟩,⟨Z2175,(R (zp true [25,26,41] [] 0 0 (by decide)) u90 90),Z2175,Z2175⟩,⟨(R Z2891 u128 128),(zp false [3,24,33] [] 0 0 (by decide)),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R Z588 u16 16),(R (zp true [22,62] [32] 0 1 (by decide)) u87 87),(zp false [18,24,29] [] 0 0 (by decide)),(R Z588 u16 16)⟩,⟨Z1586,(R (zp true [14,21,25] [] 0 0 (by decide)) u90 90),Z1586,Z1586⟩,⟨bk45.1.2.2.1.1,(zp true [28,37,41] [] 0 0 (by decide)),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,⟨Z3105,(zp false [5,20,54] [] 0 0 (by decide)),Z3105,Z3105⟩⟩⟩,⟨⟨⟨Z35,(zb 18 5 (by decide)),(zp false [6,30,51] [] 0 0 (by decide)),Z35⟩,⟨Z1045,(zp true [55,62] [32] 0 1 (by decide)),(R (zp false [27,30,53] [] 0 0 (by decide)) u92 92),Z1045⟩,⟨bk45.1.1.2.2.1,(R (zp true [21,25,37] [] 0 0 (by decide)) u90 90),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨bk113.2.1.1.1.1,(zp true [47,59,62] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(zb 47 2 (by decide)),(R (R (zp false [15,17,29] [] 0 0 (by decide)) u16 16) u80 80),bk65.2.2.1.1.2.1⟩,⟨Z1162,(R (zp true [7,28,61] [] 0 0 (by decide)) u126 126),Z1162,Z1162⟩,⟨Z2057,(R (R (zp true [22,25,41] [] 0 0 (by decide)) u87 87) u90 90),Z2057,Z2057⟩,⟨(R Z2785 u126 126),(R (zp false [27,29] [40] 1 0 (by decide)) u92 92),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R Z401 u80 80),(zp true [11,28] [32] 0 1 (by decide)),(R (R (zp false [15,39,54] [] 0 0 (by decide)) u16 16) u80 80),(R Z401 u80 80)⟩,⟨Z1383,(R (zp true [11,25,28] [] 0 0 (by decide)) u90 90),Z1383,Z1383⟩,⟨bk43.1.2.2.2.1.1,(R (zp true [25,35,62] [] 0 0 (by decide)) u90 90),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨Z2968,(zp false [5,6,20] [] 0 0 (by decide)),Z2968,Z2968⟩⟩,⟨⟨bk109.1.1.1.2.1,(R (zp true [25,62] [32] 0 1 (by decide)) u90 90),(R (zp false [20,24,27] [] 0 0 (by decide)) u92 92),bk109.1.1.1.2.1⟩,⟨(R Z1624 u87 87),(R (zp true [14,22,41] [] 0 0 (by decide)) u87 87),(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨Z2329,(R (zp true [28,55,61] [] 0 0 (by decide)) u126 126),Z2329,Z2329⟩,⟨Z3211,(R (zp false [5,27,51] [] 0 0 (by decide)) u92 92),Z3211,Z3211⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 27 3 (by decide)),(R (R (zp false [9,15,39] [] 0 0 (by decide)) u16 16) u80 80),bk65.1.2.2.1.2.2⟩,⟨Z1101,(R (zp true [7,11,61] [] 0 0 (by decide)) u126 126),(zp false [29,51,54] [] 0 0 (by decide)),Z1101⟩,⟨Z1964,(zp true [21,28,35] [] 0 0 (by decide)),Z1964,Z1964⟩,⟨(R Z2650 u20 20),(zp false [5,53] [46] 0 1 (by decide)),(R Z2650 u20 20),(R Z2650 u20 20)⟩⟩,⟨⟨(R u78 Z284 78),(zb 54 5 (by decide)),(R (R (zp false [15,20,24] [] 0 0 (by decide)) u16 16) u80 80),(R u78 Z284 78)⟩,⟨Z1243,(zp true [7,38,47] [] 0 0 (by decide)),Z1243,Z1243⟩,⟨Z2078,(R (zp true [22,28,62] [] 0 0 (by decide)) u87 87),Z2078,Z2078⟩,⟨Z2834,(R (zp false [3,5,27] [] 0 0 (by decide)) u92 92),Z2834,Z2834⟩⟩,⟨⟨Z469,(zp true [14,41] [32] 0 1 (by decide)),(R (zp false [17,23,27] [] 0 0 (by decide)) u92 92),Z469⟩,⟨Z1487,(zp true [11,28,59] [] 0 0 (by decide)),Z1487,Z1487⟩,⟨bk107.2.1.1.2.1.1,(R (zp true [25,47,55] [] 0 0 (by decide)) u90 90),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨bk43.2.2.2.1.2.1,(R (R (zp false [5,15,17] [] 0 0 (by decide)) u16 16) u80 80),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨(R (R u78 Z723 78) u80 80),(zp true [28,37] [32] 0 1 (by decide)),(zp false [20,29,51] [] 0 0 (by decide)),(R (R u78 Z723 78) u80 80)⟩,⟨Z1754,(R (zp true [14,25,62] [] 0 0 (by decide)) u90 90),Z1754,Z1754⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp true [35,41,55] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨(R u64 Z3275 64),(zp false [5,53,57] [] 0 0 (by decide)),(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 35 1 (by decide)),(zp false [9,20,29] [] 0 0 (by decide)),bk65.2.1.1.1.2.1⟩,⟨Z1124,(zp true [7,21,41] [] 0 0 (by decide)),Z1124,Z1124⟩,⟨Z1989,(zp true [21,35,62] [] 0 0 (by decide)),Z1989,Z1989⟩,⟨(R u84 Z2672 84),(R (R (zp false [15,23] [46] 0 1 (by decide)) u16 16) u80 80),(R u84 Z2672 84),(R u84 Z2672 84)⟩⟩,⟨⟨Z333,(m.conC 7 (by decide)),(R (R (zp false [15,23,53] [] 0 0 (by decide)) u16 16) u80 80),Z333⟩,⟨(R Z1304 u90 90),(zp true [7,55,62] [] 0 0 (by decide)),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2095,(R (R (zp true [22,38,61] [] 0 0 (by decide)) u87 87) u126 126),Z2095,Z2095⟩,⟨(R u64 Z2857 64),(R (R (R (zp false [3,15,27] [] 0 0 (by decide)) u16 16) u80 80) u92 92),(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(R (zp true [21,61] [16] 1 0 (by decide)) u126 126),(zp false [17,29,30] [] 0 0 (by decide)),bk43.1.1.1.2.2.1⟩,⟨Z1514,(zp true [11,38,59] [] 0 0 (by decide)),Z1514,Z1514⟩,⟨bk43.2.2.1.1.1,(zp true [26,37,59] [] 0 0 (by decide)),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨(R u64 Z3057 64),(zp false [5,17,29] [] 0 0 (by decide)),(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [35,59] [32] 0 1 (by decide)),(R (zp false [23,27,51] [] 0 0 (by decide)) u92 92),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨bk107.1.1.2.1.2.2,(zp true [14,37,55] [] 0 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk113.1.1.1.2.2.1,(zp true [37,41,59] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,⟨Z3357,(zp false [6,17,20] [] 0 0 (by decide)),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 14 2 (by decide)),(R (zp false [6,27,33] [] 0 0 (by decide)) u92 92),bk65.1.1.1.1.1⟩,⟨(R u84 Z1025 84),(R (zp true [41,61] [32] 0 1 (by decide)) u126 126),(zp false [24,33,39] [] 0 0 (by decide)),(R u84 Z1025 84)⟩,⟨Z1874,(zp true [14,59,62] [] 0 0 (by decide)),Z1874,Z1874⟩,⟨bk49.1.2.2.2.1,(R (zp true [38,61,62] [] 0 0 (by decide)) u126 126),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩⟩,⟨⟨(R u84 Z181 84),(zb 42 0 (by decide)),(zp false [9,29,33] [] 0 0 (by decide)),(R u84 Z181 84)⟩,⟨Z1150,(R (zp true [7,25,55] [] 0 0 (by decide)) u90 90),Z1150,Z1150⟩,⟨Z2044,(zp true [21,47,62] [] 0 0 (by decide)),Z2044,Z2044⟩,⟨Z2749,(zp false [18,29] [40] 1 0 (by decide)),Z2749,Z2749⟩⟩,⟨⟨(R Z377 u16 16),(zp true [7,47] [32] 0 1 (by decide)),(R (R (zp false [15,29,53] [] 0 0 (by decide)) u16 16) u80 80),(R Z377 u16 16)⟩,⟨Z1325,(zp true [11,21,47] [] 0 0 (by decide)),Z1325,Z1325⟩,⟨Z2179,(R (zp true [25,28,35] [] 0 0 (by decide)) u90 90),Z2179,Z2179⟩,⟨bk113.2.2.2.1.2.2,(R (zp false [3,27,29] [] 0 0 (by decide)) u92 92),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R (zp true [25,37] [32] 0 1 (by decide)) u90 90),(zp false [18,29,30] [] 0 0 (by decide)),(R (R Z612 u80 80) u92 92)⟩,⟨Z1590,(zp true [14,21,37] [] 0 0 (by decide)),Z1590,Z1590⟩,⟨bk45.2.1.1.2.2.2,(zp true [28,37,62] [] 0 0 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨bk109.2.2.2.2.2.2,(zp false [5,23,29] [] 0 0 (by decide)),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 22 3 (by decide)),(zp false [6,39,54] [] 0 0 (by decide)),bk1.1.2.1.2.1.1⟩,⟨Z1088,(R (zp true [61,62] [32] 0 1 (by decide)) u126 126),(R (zp false [27,51,53] [] 0 0 (by decide)) u92 92),Z1088⟩,⟨bk109.1.1.2.2.1,(R (R (zp true [21,25,61] [] 0 0 (by decide)) u90 90) u126 126),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨bk49.2.1.1.2.2.2,(R (zp true [55,61,62] [] 0 0 (by decide)) u126 126),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 47 5 (by decide)),(R (R (zp false [15,17,51] [] 0 0 (by decide)) u16 16) u80 80),bk65.2.2.1.2.2.2⟩,⟨Z1166,(zp true [7,35,47] [] 0 0 (by decide)),Z1166,Z1166⟩,⟨Z2061,(R (R (R (zp true [22,25,61] [] 0 0 (by decide)) u87 87) u90 90) u126 126),Z2061,Z2061⟩,⟨Z2796,(R (zp false [27,57] [40] 1 0 (by decide)) u92 92),Z2796,Z2796⟩⟩,⟨⟨Z406,(R (zp true [11,61] [32] 0 1 (by decide)) u126 126),(zp false [17,18,29] [] 0 0 (by decide)),Z406⟩,⟨(R Z1408 u92 92),(R (zp true [11,25,47] [] 0 0 (by decide)) u90 90),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨bk43.1.2.1.2.2.1,(R (zp true [25,37,55] [] 0 0 (by decide)) u90 90),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨Z2975,(zp false [5,6,57] [] 0 0 (by decide)),Z2975,Z2975⟩⟩,⟨⟨(R u78 Z702 78),(zp true [26,38] [32] 0 1 (by decide)),(zp false [20,24,51] [] 0 0 (by decide)),(R u78 Z702 78)⟩,⟨(R (R u96 (R (R Z1674 u80 80) u92 92) 96) u128 128),(R (R (zp true [14,22,61] [] 0 0 (by decide)) u87 87) u126 126),(R (R u96 (R (R Z1674 u80 80) u92 92) 96) u128 128),(R (R u96 (R (R Z1674 u80 80) u92 92) 96) u128 128)⟩,⟨bk45.2.1.2.2.1,(R (zp true [28,61,62] [] 0 0 (by decide)) u126 126),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨Z3255,(zp false [5,29,33] [] 0 0 (by decide)),Z3255,Z3255⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 28 3 (by decide)),(zp false [9,17,20] [] 0 0 (by decide)),bk1.2.1.2.1.2.2⟩,⟨Z1105,(zp true [7,14,35] [] 0 0 (by decide)),(zp false [30,33,54] [] 0 0 (by decide)),Z1105⟩,⟨Z1969,(zp true [21,28,47] [] 0 0 (by decide)),Z1969,Z1969⟩,⟨(R Z2654 u20 20),(zp false [9,17] [40] 1 0 (by decide)),(R Z2654 u20 20),(R Z2654 u20 20)⟩⟩,⟨⟨(R u78 Z290 78),(zb 57 3 (by decide)),(R (R (zp false [15,20,33] [] 0 0 (by decide)) u16 16) u80 80),(R u78 Z290 78)⟩,⟨(R u96 Z1247 96),(zp true [7,38,62] [] 0 0 (by decide)),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2083,(R (zp true [22,35,59] [] 0 0 (by decide)) u87 87),Z2083,Z2083⟩,⟨(R Z2838 u87 87),(zp false [3,6,29] [] 0 0 (by decide)),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R Z484 u14 14),(R (zp true [14,61] [16] 1 0 (by decide)) u126 126),(R (zp false [17,24,27] [] 0 0 (by decide)) u92 92),(R Z484 u14 14)⟩,⟨Z1493,(zp true [11,35,55] [] 0 0 (by decide)),Z1493,Z1493⟩,⟨bk107.2.1.1.2.1.2,(R (zp true [25,55,59] [] 0 0 (by decide)) u90 90),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨bk43.2.2.1.2.2.1,(R (R (R (zp false [5,15,27] [] 0 0 (by decide)) u16 16) u80 80) u92 92),bk43.2.2.1.2.2.1,bk43.2.2.1.2.2.1⟩⟩,⟨⟨(R Z747 u16 16),(zp true [28,47] [32] 0 1 (by decide)),(zp false [20,30,51] [] 0 0 (by decide)),(R Z747 u16 16)⟩,⟨Z1772,(zp true [14,28,47] [] 0 0 (by decide)),Z1772,Z1772⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp true [35,55,59] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,⟨Z3317,(R (R (zp false [6,15,20] [] 0 0 (by decide)) u16 16) u80 80),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z146,(zb 37 1 (by decide)),(zp false [9,20,57] [] 0 0 (by decide)),Z146⟩,⟨Z1128,(R (zp true [7,21,61] [] 0 0 (by decide)) u126 126),Z1128,Z1128⟩,⟨Z1993,(R (zp true [21,37,61] [] 0 0 (by decide)) u126 126),Z1993,Z1993⟩,⟨bk49.2.2.1.1.2.2,(R (R (zp false [15,57] [46] 0 1 (by decide)) u16 16) u80 80),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨(R Z347 u87 87),(zb 62 2 (by decide)),(R (R (zp false [15,24,29] [] 0 0 (by decide)) u16 16) u80 80),(R Z347 u87 87)⟩,⟨Z1309,(zp true [11,14,21] [] 0 0 (by decide)),Z1309,Z1309⟩,⟨Z2099,(R (R (zp true [22,41,61] [] 0 0 (by decide)) u87 87) u126 126),Z2099,Z2099⟩,⟨Z2869,(R (R (zp false [3,15,51] [] 0 0 (by decide)) u16 16) u80 80),Z2869,Z2869⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(R (zp true [22,28] [32] 0 1 (by decide)) u87 87),(zp false [17,29,53] [] 0 0 (by decide)),bk107.1.1.1.1.2.1⟩,⟨Z1519,(R (zp true [11,41,61] [] 0 0 (by decide)) u126 126),Z1519,Z1519⟩,⟨bk107.2.1.2.1.1,(zp true [26,47,55] [] 0 0 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨(R u64 Z3065 64),(zp false [5,17,53] [] 0 0 (by decide)),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [37,41] [16] 1 0 (by decide)),(zp false [23,29,53] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1833,(zp true [14,38,41] [] 0 0 (by decide)),Z1833,Z1833⟩,⟨bk113.1.1.2.1.2.2,(zp true [37,55,59] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,⟨Z3392,(zp false [6,17,53] [] 0 0 (by decide)),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 17 1 (by decide)),(R (zp false [6,27,57] [] 0 0 (by decide)) u92 92),bk65.1.1.1.2.2.2⟩,⟨(R u84 Z1034 84),(zp true [47,59] [32] 0 1 (by decide)),(zp false [24,51,53] [] 0 0 (by decide)),(R u84 Z1034 84)⟩,⟨Z1880,(R (zp true [21,22,38] [] 0 0 (by decide)) u87 87),Z1880,Z1880⟩,⟨bk49.1.2.2.2.2.1,(zp true [41,55,62] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩⟩,⟨⟨(R u84 Z186 84),(zb 42 5 (by decide)),(zp false [9,39,53] [] 0 0 (by decide)),(R u84 Z186 84)⟩,⟨Z1154,(zp true [7,26,41] [] 0 0 (by decide)),Z1154,Z1154⟩,⟨Z2049,(R (zp true [21,59,61] [] 0 0 (by decide)) u126 126),Z2049,Z2049⟩,⟨Z2755,(R (zp false [23,27] [46] 0 1 (by decide)) u92 92),Z2755,Z2755⟩⟩,⟨⟨Z382,(zp true [7,59] [32] 0 1 (by decide)),(R (R (zp false [15,30,53] [] 0 0 (by decide)) u16 16) u80 80),Z382⟩,⟨Z1330,(zp true [11,21,62] [] 0 0 (by decide)),Z1330,Z1330⟩,⟨Z2201,(R (zp true [25,28,59] [] 0 0 (by decide)) u90 90),Z2201,Z2201⟩,⟨bk113.2.2.2.2.2.2,(zp false [3,29,39] [] 0 0 (by decide)),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R (zp true [25,47] [32] 0 1 (by decide)) u90 90),(zp false [18,29,54] [] 0 0 (by decide)),(R (R Z616 u80 80) u92 92)⟩,⟨(R u96 Z1601 96),(zp true [14,21,55] [] 0 0 (by decide)),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨bk109.2.1.1.1.1,(zp true [28,41,59] [] 0 0 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨bk109.2.2.1.2.1,(zp false [5,24,29] [] 0 0 (by decide)),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 25 2 (by decide)),(R (R (zp false [9,15,17] [] 0 0 (by decide)) u16 16) u80 80),bk1.1.2.1.1.2.1⟩,⟨Z1093,(zp true [7,11,28] [] 0 0 (by decide)),(zp false [29,30,54] [] 0 0 (by decide)),Z1093⟩,⟨bk109.1.2.1.1.1,(zp true [21,26,37] [] 0 0 (by decide)),bk109.1.2.1.1.1,bk109.1.2.1.1.1⟩,⟨bk113.2.1.1.2.1,(zp false [5,9] [46] 0 1 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨Z244,(zb 51 0 (by decide)),(R (R (zp false [15,18,20] [] 0 0 (by decide)) u16 16) u80 80),Z244⟩,⟨Z1204,(zp true [7,35,62] [] 0 0 (by decide)),Z1204,Z1204⟩,⟨Z2065,(R (zp true [22,26,55] [] 0 0 (by decide)) u87 87),Z2065,Z2065⟩,⟨Z2809,(zp false [29,54] [40] 1 0 (by decide)),Z2809,Z2809⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(R (zp true [14,22] [32] 0 1 (by decide)) u87 87),(zp false [17,20,29] [] 0 0 (by decide)),bk65.2.2.2.2.2.2⟩,⟨Z1416,(zp true [11,26,37] [] 0 0 (by decide)),Z1416,Z1416⟩,⟨bk107.1.2.2.2.2.2,(R (zp true [25,38,47] [] 0 0 (by decide)) u90 90),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨(R (R Z2995 u90 90) u126 126),(zp false [5,9,23] [] 0 0 (by decide)),(R (R Z2995 u90 90) u126 126),(R (R Z2995 u90 90) u126 126)⟩⟩,⟨⟨(R u78 Z715 78),(zp true [26,55] [16] 1 0 (by decide)),(R (zp false [20,27,30] [] 0 0 (by decide)) u92 92),(R u78 Z715 78)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp true [14,25,35] [] 0 0 (by decide)) u90 90),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk109.2.1.2.2.2.2,(zp true [35,37,55] [] 0 0 (by decide)),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩,⟨(R Z3262 u128 128),(zp false [5,29,54] [] 0 0 (by decide)),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 33 0 (by decide)),(zp false [9,17,29] [] 0 0 (by decide)),bk1.2.1.1.2.1.2⟩,⟨Z1109,(zp true [7,14,55] [] 0 0 (by decide)),(zp false [33,51,53] [] 0 0 (by decide)),Z1109⟩,⟨Z1979,(zp true [21,28,62] [] 0 0 (by decide)),Z1979,Z1979⟩,⟨(R u84 Z2663 84),(zp false [9,53] [46] 0 1 (by decide)),(R u84 Z2663 84),(R u84 Z2663 84)⟩⟩,⟨⟨Z300,(zb 59 0 (by decide)),(R (R (zp false [15,20,54] [] 0 0 (by decide)) u16 16) u80 80),Z300⟩,⟨Z1258,(R (zp true [7,41,61] [] 0 0 (by decide)) u126 126),Z1258,Z1258⟩,⟨Z2087,(R (zp true [22,37,55] [] 0 0 (by decide)) u87 87),Z2087,Z2087⟩,⟨(R u64 Z2845 64),(R (R (zp false [3,9,15] [] 0 0 (by decide)) u16 16) u80 80),(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R u78 Z496 78),(zp true [21,37] [32] 0 1 (by decide)),(zp false [17,24,54] [] 0 0 (by decide)),(R u78 Z496 78)⟩,⟨Z1498,(zp true [11,37,38] [] 0 0 (by decide)),Z1498,Z1498⟩,⟨bk43.2.1.2.1.2.1,(R (zp true [25,59,62] [] 0 0 (by decide)) u90 90),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨bk107.2.2.2.1.2.1,(R (R (zp false [5,15,51] [] 0 0 (by decide)) u16 16) u80 80),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩,⟨⟨Z767,(zp true [28,59] [32] 0 1 (by decide)),(zp false [20,51,57] [] 0 0 (by decide)),Z767⟩,⟨Z1779,(zp true [14,35,38] [] 0 0 (by decide)),Z1779,Z1779⟩,⟨(R Z2483 u80 80),(zp true [35,59,62] [] 0 0 (by decide)),(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3324,(R (R (zp false [6,15,29] [] 0 0 (by decide)) u16 16) u80 80),Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z159,(zb 38 0 (by decide)),(zp false [9,23,51] [] 0 0 (by decide)),Z159⟩,⟨Z1132,(R (zp true [7,22,41] [] 0 0 (by decide)) u87 87),Z1132,Z1132⟩,⟨Z2000,(zp true [21,38,55] [] 0 0 (by decide)),Z2000,Z2000⟩,⟨bk113.2.2.1.1.2.2,(zp false [17,24] [40] 1 0 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨(R Z351 u87 87),(zp true [7,11] [32] 0 1 (by decide)),(R (R (zp false [15,24,57] [] 0 0 (by decide)) u16 16) u80 80),(R Z351 u87 87)⟩,⟨Z1313,(zp true [11,14,38] [] 0 0 (by decide)),Z1313,Z1313⟩,⟨(R u45 bk43.1.2.1.2.1.1 45),(R (R (zp true [22,47,61] [] 0 0 (by decide)) u87 87) u126 126),(R u45 bk43.1.2.1.2.1.1 45),(R u45 bk43.1.2.1.2.1.1 45)⟩,⟨Z2876,(zp false [3,17,29] [] 0 0 (by decide)),Z2876,Z2876⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(R (zp true [22,47] [16] 1 0 (by decide)) u87 87),(zp false [17,39,53] [] 0 0 (by decide)),bk107.1.1.1.2.1.2⟩,⟨Z1537,(zp true [11,47,62] [] 0 0 (by decide)),Z1537,Z1537⟩,⟨bk107.2.1.1.2.2.2,(zp true [26,55,59] [] 0 0 (by decide)),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,⟨Z3076,(zp false [5,18,29] [] 0 0 (by decide)),Z3076,Z3076⟩⟩,⟨⟨(R Z934 u90 90),(zp true [37,59] [32] 0 1 (by decide)),(zp false [23,33,57] [] 0 0 (by decide)),(R Z934 u90 90)⟩,⟨Z1847,(zp true [14,38,62] [] 0 0 (by decide)),Z1847,Z1847⟩,⟨bk113.1.2.1.1.1,(zp true [37,59,62] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,⟨Z3401,(zp false [6,18,53] [] 0 0 (by decide)),Z3401,Z3401⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,(zb 18 0 (by decide)),(zp false [6,29,51] [] 0 0 (by decide)),bk65.1.1.2.2.1.2⟩,⟨(R (R u84 Z1040 84) u92 92),(zp true [55,59] [32] 0 1 (by decide)),(R (zp false [27,29,51] [] 0 0 (by decide)) u92 92),(R (R u84 Z1040 84) u92 92)⟩,⟨Z1887,(R (zp true [21,22,59] [] 0 0 (by decide)) u87 87),Z1887,Z1887⟩,⟨bk113.1.2.1.2.2.1,(zp true [47,55,59] [] 0 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 44 5 (by decide)),(R (R (zp false [15,17,20] [] 0 0 (by decide)) u16 16) u80 80),bk1.2.2.1.2.1.2⟩,⟨Z1158,(zp true [7,28,35] [] 0 0 (by decide)),Z1158,Z1158⟩,⟨Z2053,(R (R (zp true [22,25,28] [] 0 0 (by decide)) u87 87) u90 90),Z2053,Z2053⟩,⟨(R Z2781 u126 126),(zp false [24,39] [46] 0 1 (by decide)),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z392,(zp true [11,14] [32] 0 1 (by decide)),(R (R (zp false [15,33,51] [] 0 0 (by decide)) u16 16) u80 80),Z392⟩,⟨Z1362,(R (zp true [11,22,55] [] 0 0 (by decide)) u87 87),Z1362,Z1362⟩,⟨Z2205,(R (zp true [25,35,47] [] 0 0 (by decide)) u90 90),Z2205,Z2205⟩,⟨Z2958,(zp false [3,33,57] [] 0 0 (by decide)),Z2958,Z2958⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (zp true [25,59] [32] 0 1 (by decide)) u90 90),(R (zp false [20,23,27] [] 0 0 (by decide)) u92 92),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u96 Z1608 96),(R (R (zp true [14,22,25] [] 0 0 (by decide)) u87 87) u90 90),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨bk109.1.2.1.2.1,(zp true [28,47,59] [] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨(R u64 Z3172 64),(zp false [5,24,57] [] 0 0 (by decide)),(R u64 Z3172 64),(R u64 Z3172 64)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 26 1 (by decide)),(R (R (zp false [9,15,24] [] 0 0 (by decide)) u16 16) u80 80),bk65.1.2.1.2.1.1⟩,⟨Z1097,(zp true [7,11,41] [] 0 0 (by decide)),(zp false [29,39,51] [] 0 0 (by decide)),Z1097⟩,⟨Z1955,(zp true [21,26,55] [] 0 0 (by decide)),Z1955,Z1955⟩,⟨Z2628,(zp false [5,29] [46] 0 1 (by decide)),Z2628,Z2628⟩⟩,⟨⟨(R Z269 u14 14),(zb 53 2 (by decide)),(R (R (zp false [15,18,53] [] 0 0 (by decide)) u16 16) u80 80),(R Z269 u14 14)⟩,⟨(R u96 (R u84 Z1238 84) 96),(zp true [7,37,59] [] 0 0 (by decide)),(R u96 (R u84 Z1238 84) 96),(R u96 (R u84 Z1238 84) 96)⟩,⟨Z2069,(R (zp true [22,28,47] [] 0 0 (by decide)) u87 87),Z2069,Z2069⟩,⟨Z2818,(zp false [53,57] [46] 0 1 (by decide)),Z2818,Z2818⟩⟩,⟨⟨Z455,(zp true [14,28] [32] 0 1 (by decide)),(zp false [17,20,53] [] 0 0 (by decide)),Z455⟩,⟨(R (R Z1434 u20 20) u32 32),(zp true [11,28,35] [] 0 0 (by decide)),(R (R Z1434 u20 20) u32 32),(R (R Z1434 u20 20) u32 32)⟩,⟨bk107.1.2.2.1.2.1,(R (zp true [25,41,55] [] 0 0 (by decide)) u90 90),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨Z2999,(zp false [5,9,33] [] 0 0 (by decide)),Z2999,Z2999⟩⟩,⟨⟨(R (R u78 Z719 78) u80 80),(R (zp true [26,61] [16] 1 0 (by decide)) u126 126),(R (zp false [20,27,57] [] 0 0 (by decide)) u92 92),(R (R u78 Z719 78) u80 80)⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (zp true [14,25,47] [] 0 0 (by decide)) u90 90),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨(R u109 (R u78 Z2364 78) 109),(zp true [35,38,55] [] 0 0 (by decide)),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R u64 Z3267 64),(zp false [5,33,57] [] 0 0 (by decide)),(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 33 4 (by decide)),(zp false [9,17,57] [] 0 0 (by decide)),bk65.2.1.2.1.2.1⟩,⟨Z1113,(zp true [7,21,26] [] 0 0 (by decide)),Z1113,Z1113⟩,⟨Z1984,(zp true [21,35,47] [] 0 0 (by decide)),Z1984,Z1984⟩,⟨Z2668,(R (R (zp false [15,17] [46] 0 1 (by decide)) u16 16) u80 80),Z2668,Z2668⟩⟩,⟨⟨Z320,(m.conC 0 (by decide)),(R (R (zp false [15,23,29] [] 0 0 (by decide)) u16 16) u80 80),Z320⟩,⟨Z1278,(R (zp true [7,47,61] [] 0 0 (by decide)) u126 126),Z1278,Z1278⟩,⟨Z2091,(R (zp true [22,38,41] [] 0 0 (by decide)) u87 87),Z2091,Z2091⟩,⟨Z2852,(R (R (zp false [3,15,17] [] 0 0 (by decide)) u16 16) u80 80),Z2852,Z2852⟩⟩,⟨⟨(R Z509 u90 90),(zp true [21,55] [16] 1 0 (by decide)),(R (zp false [17,27,51] [] 0 0 (by decide)) u92 92),(R Z509 u90 90)⟩,⟨Z1503,(R (zp true [11,37,61] [] 0 0 (by decide)) u126 126),Z1503,Z1503⟩,⟨bk43.2.1.2.2.2.2,(zp true [26,28,62] [] 0 0 (by decide)),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨bk107.2.2.1.2.2.1,(zp false [5,17,20] [] 0 0 (by decide)),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨(R Z775 u80 80),(zp true [35,37] [32] 0 1 (by decide)),(zp false [23,24,51] [] 0 0 (by decide)),(R Z775 u80 80)⟩,⟨Z1784,(R (zp true [14,35,61] [] 0 0 (by decide)) u126 126),Z1784,Z1784⟩,⟨bk49.1.1.1.1.2.2,(zp true [37,38,55] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨Z3328,(R (R (zp false [6,15,53] [] 0 0 (by decide)) u16 16) u80 80),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(zb 38 5 (by decide)),(zp false [9,24,30] [] 0 0 (by decide)),(R Z166 u20 20)⟩,⟨Z1137,(R (R (zp true [7,22,61] [] 0 0 (by decide)) u87 87) u126 126),Z1137,Z1137⟩,⟨Z2020,(zp true [21,41,47] [] 0 0 (by decide)),Z2020,Z2020⟩,⟨bk113.2.2.1.2.2.2,(zp false [17,29] [40] 1 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨Z356,(R (zp true [7,25] [32] 0 1 (by decide)) u90 90),(R (R (R (zp false [15,27,51] [] 0 0 (by decide)) u16 16) u80 80) u92 92),Z356⟩,⟨Z1317,(R (zp true [11,14,61] [] 0 0 (by decide)) u126 126),Z1317,Z1317⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (zp true [22,55,62] [] 0 0 (by decide)) u87 87),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨Z2885,(zp false [3,20,29] [] 0 0 (by decide)),Z2885,Z2885⟩⟩,⟨⟨Z565,(R (zp true [22,59] [32] 0 1 (by decide)) u87 87),(zp false [17,53,57] [] 0 0 (by decide)),Z565⟩,⟨Z1572,(R (zp true [11,59,61] [] 0 0 (by decide)) u126 126),Z1572,Z1572⟩,⟨bk45.1.2.2.2.2.2,(zp true [26,59,62] [] 0 0 (by decide)),bk45.1.2.2.2.2.2,bk45.1.2.2.2.2.2⟩,⟨(R (R Z3101 u92 92) u128 128),(zp false [5,20,29] [] 0 0 (by decide)),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨(R Z960 u20 20),(zp true [38,47] [32] 0 1 (by decide)),(R (zp false [24,27,51] [] 0 0 (by decide)) u92 92),(R Z960 u20 20)⟩,⟨Z1853,(zp true [14,47,55] [] 0 0 (by decide)),Z1853,Z1853⟩,⟨bk113.1.2.1.1.2.1,(R (zp true [38,41,61] [] 0 0 (by decide)) u126 126),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,⟨Z3420,(zp false [6,20,53] [] 0 0 (by decide)),Z3420,Z3420⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 11 5 (by decide)),(zp false [6,24,51] [] 0 0 (by decide)),bk65.1.1.1.1.2.1⟩,⟨(R u84 Z1018 84),(zp true [41,47] [32] 0 1 (by decide)),(zp false [24,29,54] [] 0 0 (by decide)),(R u84 Z1018 84)⟩,⟨Z1863,(R (zp true [14,55,61] [] 0 0 (by decide)) u126 126),Z1863,Z1863⟩,⟨bk49.1.2.2.1.1,(zp true [38,55,62] [] 0 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩⟩,⟨⟨Z176,(zb 41 3 (by decide)),(R (zp false [9,27,39] [] 0 0 (by decide)) u92 92),Z176⟩,⟨Z1146,(R (zp true [7,25,38] [] 0 0 (by decide)) u90 90),Z1146,Z1146⟩,⟨Z2032,(zp true [21,47,55] [] 0 0 (by decide)),Z2032,Z2032⟩,⟨Z2734,(zp false [17,53] [46] 0 1 (by decide)),Z2734,Z2734⟩⟩,⟨⟨Z365,(zp true [7,38] [32] 0 1 (by decide)),(R (R (zp false [15,29,33] [] 0 0 (by decide)) u16 16) u80 80),Z365⟩,⟨Z1322,(zp true [11,21,35] [] 0 0 (by decide)),Z1322,Z1322⟩,⟨Z2176,(R (zp true [25,26,47] [] 0 0 (by decide)) u90 90),Z2176,Z2176⟩,⟨(R Z2892 u128 128),(zp false [3,24,51] [] 0 0 (by decide)),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨Z589,(R (zp true [25,26] [16] 1 0 (by decide)) u90 90),(zp false [18,24,53] [] 0 0 (by decide)),Z589⟩,⟨Z1587,(zp true [14,21,26] [] 0 0 (by decide)),Z1587,Z1587⟩,⟨bk45.1.2.1.2.2.2,(zp true [28,37,55] [] 0 0 (by decide)),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,⟨bk45.2.2.2.2.1.1,(zp false [5,20,57] [] 0 0 (by decide)),bk45.2.2.2.2.1.1,bk45.2.2.2.2.1.1⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 20 0 (by decide)),(zp false [6,30,54] [] 0 0 (by decide)),bk1.1.2.1.2.1.2⟩,⟨Z1046,(R (zp true [59,61] [32] 0 1 (by decide)) u126 126),(R (zp false [27,30,54] [] 0 0 (by decide)) u92 92),Z1046⟩,⟨bk45.1.2.1.1.2.1,(R (zp true [21,25,47] [] 0 0 (by decide)) u90 90),bk45.1.2.1.1.2.1,bk45.1.2.1.1.2.1⟩,⟨bk113.1.2.2.2.2.2,(R (zp true [47,61,62] [] 0 0 (by decide)) u126 126),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(zb 47 3 (by decide)),(R (R (zp false [15,17,30] [] 0 0 (by decide)) u16 16) u80 80),bk65.2.2.1.1.2.2⟩,⟨Z1163,(zp true [7,35,37] [] 0 0 (by decide)),Z1163,Z1163⟩,⟨Z2058,(R (R (zp true [22,25,47] [] 0 0 (by decide)) u87 87) u90 90),Z2058,Z2058⟩,⟨(R Z2786 u126 126),(R (zp false [27,30] [46] 0 1 (by decide)) u92 92),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R Z403 u80 80),(zp true [11,38] [32] 0 1 (by decide)),(R (R (zp false [15,51,53] [] 0 0 (by decide)) u16 16) u80 80),(R Z403 u80 80)⟩,⟨Z1385,(R (zp true [11,25,35] [] 0 0 (by decide)) u90 90),Z1385,Z1385⟩,⟨bk43.1.2.2.1.2.1,(R (zp true [25,37,38] [] 0 0 (by decide)) u90 90),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,⟨Z2970,(R (zp false [5,6,27] [] 0 0 (by decide)) u92 92),Z2970,Z2970⟩⟩,⟨⟨bk109.1.1.1.1.2,(zp true [26,28] [32] 0 1 (by decide)),(zp false [20,24,29] [] 0 0 (by decide)),bk109.1.1.1.1.2⟩,⟨(R u96 Z1653 96),(R (zp true [14,22,47] [] 0 0 (by decide)) u87 87),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨bk45.2.2.1.1.2.1,(zp true [28,55,62] [] 0 0 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨(R u64 Z3220 64),(R (zp false [5,27,53] [] 0 0 (by decide)) u92 92),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 28 0 (by decide)),(R (R (zp false [9,15,51] [] 0 0 (by decide)) u16 16) u80 80),bk65.1.2.2.2.1.1⟩,⟨Z1102,(zp true [7,11,62] [] 0 0 (by decide)),(zp false [29,51,57] [] 0 0 (by decide)),Z1102⟩,⟨Z1965,(zp true [21,28,37] [] 0 0 (by decide)),Z1965,Z1965⟩,⟨(R Z2651 u20 20),(R (R (zp false [6,15] [46] 0 1 (by decide)) u16 16) u80 80),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R u78 Z287 78),(zb 55 3 (by decide)),(R (R (R (zp false [15,20,27] [] 0 0 (by decide)) u16 16) u80 80) u92 92),(R u78 Z287 78)⟩,⟨(R u96 (R u84 Z1244 84) 96),(zp true [7,38,55] [] 0 0 (by decide)),(R u96 (R u84 Z1244 84) 96),(R u96 (R u84 Z1244 84) 96)⟩,⟨Z2079,(R (zp true [22,35,38] [] 0 0 (by decide)) u87 87),Z2079,Z2079⟩,⟨(R Z2835 u87 87),(zp false [3,5,29] [] 0 0 (by decide)),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨Z475,(zp true [14,47] [32] 0 1 (by decide)),(zp false [17,23,29] [] 0 0 (by decide)),Z475⟩,⟨Z1488,(R (zp true [11,28,61] [] 0 0 (by decide)) u126 126),Z1488,Z1488⟩,⟨bk107.2.1.1.1.2.1,(R (zp true [25,47,59] [] 0 0 (by decide)) u90 90),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨bk43.2.2.2.1.1,(R (R (zp false [5,15,18] [] 0 0 (by decide)) u16 16) u80 80),bk43.2.2.2.1.1,bk43.2.2.2.1.1⟩⟩,⟨⟨Z724,(zp true [28,38] [32] 0 1 (by decide)),(zp false [20,29,53] [] 0 0 (by decide)),Z724⟩,⟨Z1755,(zp true [14,26,28] [] 0 0 (by decide)),Z1755,Z1755⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(zp true [35,41,59] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,⟨(R u64 Z3276 64),(zp false [6,9,53] [] 0 0 (by decide)),(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 35 2 (by decide)),(zp false [9,20,33] [] 0 0 (by decide)),bk65.2.1.1.1.2.2⟩,⟨Z1125,(zp true [7,21,47] [] 0 0 (by decide)),Z1125,Z1125⟩,⟨Z1990,(zp true [21,37,38] [] 0 0 (by decide)),Z1990,Z1990⟩,⟨(R u84 Z2673 84),(R (R (R (zp false [15,27] [46] 0 1 (by decide)) u16 16) u80 80) u92 92),(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z335,(zb 61 2 (by decide)),(R (R (zp false [15,23,54] [] 0 0 (by decide)) u16 16) u80 80),Z335⟩,⟨(R Z1305 u90 90),(R (zp true [7,59,61] [] 0 0 (by decide)) u126 126),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2096,(R (zp true [22,38,62] [] 0 0 (by decide)) u87 87),Z2096,Z2096⟩,⟨(R u64 Z2858 64),(R (R (zp false [3,15,29] [] 0 0 (by decide)) u16 16) u80 80),(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨bk43.1.1.1.2.2.2,(R (zp true [21,61] [32] 0 1 (by decide)) u126 126),(zp false [17,29,33] [] 0 0 (by decide)),bk43.1.1.1.2.2.2⟩,⟨Z1515,(R (zp true [11,38,61] [] 0 0 (by decide)) u126 126),Z1515,Z1515⟩,⟨bk107.2.1.2.1.2.2,(zp true [26,37,62] [] 0 0 (by decide)),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨(R u64 Z3059 64),(zp false [5,17,30] [] 0 0 (by decide)),(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (zp true [35,61] [32] 0 1 (by decide)) u126 126),(R (zp false [23,27,53] [] 0 0 (by decide)) u92 92),(R u49 bk1.2.1.1.1.1 49)⟩,⟨bk107.1.1.2.2.1.1,(zp true [14,37,59] [] 0 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk113.1.1.1.2.2.2,(R (zp true [37,41,61] [] 0 0 (by decide)) u126 126),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,⟨Z3359,(zp false [6,17,23] [] 0 0 (by decide)),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 14 3 (by decide)),(R (zp false [6,27,39] [] 0 0 (by decide)) u92 92),bk65.1.1.1.1.2.2⟩,⟨(R u84 Z1027 84),(zp true [41,62] [32] 0 1 (by decide)),(zp false [24,33,51] [] 0 0 (by decide)),(R u84 Z1027 84)⟩,⟨Z1875,(R (zp true [14,61,62] [] 0 0 (by decide)) u126 126),Z1875,Z1875⟩,⟨bk49.1.2.2.1.2.2,(zp true [41,47,55] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩⟩,⟨⟨(R u84 Z183 84),(zb 42 1 (by decide)),(zp false [9,29,57] [] 0 0 (by decide)),(R u84 Z183 84)⟩,⟨Z1151,(R (zp true [7,25,59] [] 0 0 (by decide)) u90 90),Z1151,Z1151⟩,⟨Z2046,(zp true [21,55,59] [] 0 0 (by decide)),Z2046,Z2046⟩,⟨Z2750,(zp false [20,39] [46] 0 1 (by decide)),Z2750,Z2750⟩⟩,⟨⟨(R Z378 u16 16),(zp true [7,55] [16] 0 0 (by decide)),(R (R (zp false [15,29,54] [] 0 0 (by decide)) u16 16) u80 80),(R Z378 u16 16)⟩,⟨Z1326,(zp true [11,21,55] [] 0 0 (by decide)),Z1326,Z1326⟩,⟨Z2195,(R (zp true [25,28,38] [] 0 0 (by decide)) u90 90),Z2195,Z2195⟩,⟨bk113.2.2.2.2.1.1,(R (zp false [3,27,53] [] 0 0 (by decide)) u92 92),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨(R Z613 u80 80),(R (zp true [25,38] [32] 0 1 (by decide)) u90 90),(zp false [18,29,39] [] 0 0 (by decide)),(R Z613 u80 80)⟩,⟨Z1591,(zp true [14,21,38] [] 0 0 (by decide)),Z1591,Z1591⟩,⟨(R u45 Z2312 45),(zp true [28,38,55] [] 0 0 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨bk109.2.2.2.2.2.1,(zp false [5,23,53] [] 0 0 (by decide)),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 22 5 (by decide)),(zp false [6,51,53] [] 0 0 (by decide)),bk1.1.2.2.1.2.1⟩,⟨(R Z1089 u87 87),(zp true [7,11,14] [] 0 0 (by decide)),(R (zp false [27,53,57] [] 0 0 (by decide)) u92 92),(R Z1089 u87 87)⟩,⟨bk109.1.1.2.1.2,(R (zp true [21,25,62] [] 0 0 (by decide)) u90 90),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨bk49.2.1.1.1.2.1,(R (zp true [59,61,62] [] 0 0 (by decide)) u126 126),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨bk65.2.2.2.1.1,(zb 48 0 (by decide)),(R (R (zp false [15,17,53] [] 0 0 (by decide)) u16 16) u80 80),bk65.2.2.2.1.1⟩,⟨Z1167,(zp true [7,35,55] [] 0 0 (by decide)),Z1167,Z1167⟩,⟨Z2062,(R (R (zp true [22,25,62] [] 0 0 (by decide)) u87 87) u90 90),Z2062,Z2062⟩,⟨Z2797,(R (zp false [27,57] [46] 0 1 (by decide)) u92 92),Z2797,Z2797⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zp true [11,62] [32] 0 1 (by decide)),(zp false [17,20,23] [] 0 0 (by decide)),bk1.2.2.2.2.1.2⟩,⟨(R Z1409 u92 92),(R (zp true [11,25,55] [] 0 0 (by decide)) u90 90),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨bk43.2.1.1.2.1.2,(R (zp true [25,37,59] [] 0 0 (by decide)) u90 90),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨Z2986,(R (R (zp false [5,9,15] [] 0 0 (by decide)) u16 16) u80 80),Z2986,Z2986⟩⟩,⟨⟨(R u78 Z703 78),(zp true [26,41] [32] 0 1 (by decide)),(zp false [20,24,53] [] 0 0 (by decide)),(R u78 Z703 78)⟩,⟨(R (R u96 (R Z1675 u80 80) 96) u128 128),(R (zp true [14,22,62] [] 0 0 (by decide)) u87 87),(R (R u96 (R Z1675 u80 80) 96) u128 128),(R (R u96 (R Z1675 u80 80) 96) u128 128)⟩,⟨bk45.2.1.2.2.2.1,(zp true [35,37,38] [] 0 0 (by decide)),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,⟨(R Z3258 u128 128),(zp false [5,29,39] [] 0 0 (by decide)),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.2.2,(zb 28 4 (by decide)),(zp false [9,17,23] [] 0 0 (by decide)),bk1.2.1.1.2.2.2⟩,⟨Z1106,(zp true [7,14,37] [] 0 0 (by decide)),(zp false [30,53,54] [] 0 0 (by decide)),Z1106⟩,⟨Z1972,(zp true [21,28,55] [] 0 0 (by decide)),Z1972,Z1972⟩,⟨Z2659,(zp false [9,17] [46] 0 1 (by decide)),Z2659,Z2659⟩⟩,⟨⟨(R u78 Z291 78),(zb 57 4 (by decide)),(R (R (zp false [15,20,39] [] 0 0 (by decide)) u16 16) u80 80),(R u78 Z291 78)⟩,⟨Z1254,(zp true [7,41,47] [] 0 0 (by decide)),Z1254,Z1254⟩,⟨Z2084,(R (R (zp true [22,35,61] [] 0 0 (by decide)) u87 87) u126 126),Z2084,Z2084⟩,⟨(R Z2839 u87 87),(zp false [3,6,30] [] 0 0 (by decide)),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R Z485 u14 14),(R (zp true [14,61] [32] 0 1 (by decide)) u126 126),(zp false [17,24,30] [] 0 0 (by decide)),(R Z485 u14 14)⟩,⟨Z1494,(zp true [11,35,59] [] 0 0 (by decide)),Z1494,Z1494⟩,⟨(R u107 Z2241 107),(R (R (zp true [25,55,61] [] 0 0 (by decide)) u90 90) u126 126),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨bk107.2.2.2.2.1.1,(R (R (zp false [5,15,29] [] 0 0 (by decide)) u16 16) u80 80),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩,⟨⟨(R Z748 u16 16),(zp true [28,55] [16] 1 0 (by decide)),(zp false [20,30,53] [] 0 0 (by decide)),(R Z748 u16 16)⟩,⟨Z1774,(zp true [14,28,55] [] 0 0 (by decide)),Z1774,Z1774⟩,⟨Z2435,(R (zp true [35,55,61] [] 0 0 (by decide)) u126 126),Z2435,Z2435⟩,⟨Z3318,(R (R (zp false [6,15,23] [] 0 0 (by decide)) u16 16) u80 80),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z148,(zb 37 2 (by decide)),(zp false [9,23,24] [] 0 0 (by decide)),Z148⟩,⟨Z1129,(zp true [7,21,62] [] 0 0 (by decide)),Z1129,Z1129⟩,⟨Z1994,(zp true [21,37,62] [] 0 0 (by decide)),Z1994,Z1994⟩,⟨bk49.2.1.2.2.2.2,(zp false [17,20] [40] 1 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨Z348,(zb 62 3 (by decide)),(R (R (zp false [15,24,30] [] 0 0 (by decide)) u16 16) u80 80),Z348⟩,⟨Z1310,(R (zp true [11,14,25] [] 0 0 (by decide)) u90 90),Z1310,Z1310⟩,⟨Z2100,(R (zp true [22,41,62] [] 0 0 (by decide)) u87 87),Z2100,Z2100⟩,⟨Z2870,(R (R (zp false [3,15,53] [] 0 0 (by decide)) u16 16) u80 80),Z2870,Z2870⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(R (zp true [22,35] [32] 0 1 (by decide)) u87 87),(zp false [17,29,54] [] 0 0 (by decide)),bk107.1.1.1.1.2.2⟩,⟨Z1524,(zp true [11,47,55] [] 0 0 (by decide)),Z1524,Z1524⟩,⟨bk107.2.1.2.2.2.1,(zp true [26,47,59] [] 0 0 (by decide)),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨Z3067,(zp false [5,17,54] [] 0 0 (by decide)),Z3067,Z3067⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(zp true [37,41] [32] 0 1 (by decide)),(zp false [23,29,54] [] 0 0 (by decide)),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1837,(zp true [14,38,47] [] 0 0 (by decide)),Z1837,Z1837⟩,⟨bk113.1.1.2.2.1,(R (zp true [37,55,61] [] 0 0 (by decide)) u126 126),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,⟨Z3394,(zp false [6,18,20] [] 0 0 (by decide)),Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 17 3 (by decide)),(zp false [6,29,30] [] 0 0 (by decide)),bk65.1.1.2.1.1⟩,⟨(R (R u84 Z1036 84) u92 92),(R (zp true [47,61] [16] 1 0 (by decide)) u126 126),(zp false [24,51,57] [] 0 0 (by decide)),(R (R u84 Z1036 84) u92 92)⟩,⟨Z1884,(R (zp true [21,22,41] [] 0 0 (by decide)) u87 87),Z1884,Z1884⟩,⟨bk113.1.2.2.1.1,(R (zp true [41,59,61] [] 0 0 (by decide)) u126 126),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩⟩,⟨⟨(R u84 Z187 84),(zb 44 0 (by decide)),(zp false [9,51,53] [] 0 0 (by decide)),(R u84 Z187 84)⟩,⟨Z1155,(zp true [7,26,55] [] 0 0 (by decide)),Z1155,Z1155⟩,⟨Z2050,(zp true [21,59,62] [] 0 0 (by decide)),Z2050,Z2050⟩,⟨Z2763,(R (zp false [24,27] [40] 1 0 (by decide)) u92 92),Z2763,Z2763⟩⟩,⟨⟨Z386,(R (zp true [7,61] [16] 1 0 (by decide)) u126 126),(R (R (zp false [15,30,54] [] 0 0 (by decide)) u16 16) u80 80),Z386⟩,⟨Z1333,(R (R (zp true [11,22,25] [] 0 0 (by decide)) u87 87) u90 90),Z1333,Z1333⟩,⟨Z2202,(R (R (zp true [25,28,61] [] 0 0 (by decide)) u90 90) u126 126),Z2202,Z2202⟩,⟨Z2942,(zp false [3,29,51] [] 0 0 (by decide)),Z2942,Z2942⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R (zp true [25,55] [16] 1 0 (by decide)) u90 90),(zp false [18,39,54] [] 0 0 (by decide)),(R (R Z617 u80 80) u92 92)⟩,⟨(R u96 Z1602 96),(zp true [14,21,59] [] 0 0 (by decide)),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨bk109.1.2.2.1.2,(R (zp true [28,41,61] [] 0 0 (by decide)) u126 126),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨(R Z3153 u126 126),(zp false [5,24,33] [] 0 0 (by decide)),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zb 25 4 (by decide)),(R (R (zp false [9,15,18] [] 0 0 (by decide)) u16 16) u80 80),bk65.1.2.1.2.1.2⟩,⟨(R Z1094 u87 87),(zp true [7,11,35] [] 0 0 (by decide)),(zp false [29,33,39] [] 0 0 (by decide)),(R Z1094 u87 87)⟩,⟨Z1939,(zp true [21,26,38] [] 0 0 (by decide)),Z1939,Z1939⟩,⟨bk113.2.1.1.1.2.2,(zp false [5,17] [40] 1 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨Z247,(zb 51 1 (by decide)),(R (R (zp false [15,18,23] [] 0 0 (by decide)) u16 16) u80 80),Z247⟩,⟨Z1205,(zp true [7,37,38] [] 0 0 (by decide)),Z1205,Z1205⟩,⟨Z2066,(R (zp true [22,26,59] [] 0 0 (by decide)) u87 87),Z2066,Z2066⟩,⟨Z2810,(zp false [29,54] [46] 0 1 (by decide)),Z2810,Z2810⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(R (zp true [14,25] [16] 1 0 (by decide)) u90 90),(zp false [17,20,30] [] 0 0 (by decide)),bk65.2.2.2.2.1.2⟩,⟨Z1417,(zp true [11,26,55] [] 0 0 (by decide)),Z1417,Z1417⟩,⟨bk107.1.2.2.2.1.2,(R (zp true [25,38,55] [] 0 0 (by decide)) u90 90),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨(R Z2996 u90 90),(zp false [5,9,24] [] 0 0 (by decide)),(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨(R u78 Z716 78),(zp true [26,55] [32] 0 1 (by decide)),(R (zp false [20,27,33] [] 0 0 (by decide)) u92 92),(R u78 Z716 78)⟩,⟨(R u49 bk1.2.1.2.2.1.2 49),(R (zp true [14,25,37] [] 0 0 (by decide)) u90 90),(R u49 bk1.2.1.2.2.1.2 49),(R u49 bk1.2.1.2.2.1.2 49)⟩,⟨(R u109 (R u78 Z2359 78) 109),(zp true [35,37,59] [] 0 0 (by decide)),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3263,(zp false [5,30,53] [] 0 0 (by decide)),Z3263,Z3263⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 33 1 (by decide)),(zp false [9,17,30] [] 0 0 (by decide)),bk65.2.1.2.1.2.2⟩,⟨Z1110,(zp true [7,14,59] [] 0 0 (by decide)),(zp false [33,53,54] [] 0 0 (by decide)),Z1110⟩,⟨Z1981,(zp true [21,35,37] [] 0 0 (by decide)),Z1981,Z1981⟩,⟨(R u84 Z2664 84),(R (R (zp false [15,17] [40] 0 0 (by decide)) u16 16) u80 80),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z308,(zb 59 1 (by decide)),(R (R (zp false [15,20,57] [] 0 0 (by decide)) u16 16) u80 80),Z308⟩,⟨Z1260,(zp true [7,41,62] [] 0 0 (by decide)),Z1260,Z1260⟩,⟨Z2088,(R (zp true [22,37,59] [] 0 0 (by decide)) u87 87),Z2088,Z2088⟩,⟨Z2846,(zp false [3,9,20] [] 0 0 (by decide)),Z2846,Z2846⟩⟩,⟨⟨(R u78 Z498 78),(zp true [21,38] [32] 0 1 (by decide)),(zp false [17,24,57] [] 0 0 (by decide)),(R u78 Z498 78)⟩,⟨Z1499,(zp true [11,37,41] [] 0 0 (by decide)),Z1499,Z1499⟩,⟨bk43.2.1.2.2.1.1,(R (R (zp true [25,61,62] [] 0 0 (by decide)) u90 90) u126 126),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨bk107.2.2.2.1.1,(R (R (zp false [5,15,53] [] 0 0 (by decide)) u16 16) u80 80),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨(R Z772 u80 80),(R (zp true [28,61] [16] 1 0 (by decide)) u126 126),(zp false [20,53,57] [] 0 0 (by decide)),(R Z772 u80 80)⟩,⟨Z1780,(zp true [14,35,41] [] 0 0 (by decide)),Z1780,Z1780⟩,⟨(R (R Z2484 u80 80) u128 128),(R (zp true [35,61,62] [] 0 0 (by decide)) u126 126),(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩,⟨Z3325,(R (R (zp false [6,15,30] [] 0 0 (by decide)) u16 16) u80 80),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(zb 38 1 (by decide)),(zp false [9,23,53] [] 0 0 (by decide)),(R Z162 u20 20)⟩,⟨Z1133,(R (zp true [7,22,47] [] 0 0 (by decide)) u87 87),Z1133,Z1133⟩,⟨Z2006,(zp true [21,38,59] [] 0 0 (by decide)),Z2006,Z2006⟩,⟨bk113.2.2.1.1.2.1,(zp false [17,24] [46] 0 1 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨(R Z352 u87 87),(zp true [7,14] [32] 0 1 (by decide)),(R (R (R (zp false [15,27,29] [] 0 0 (by decide)) u16 16) u80 80) u92 92),(R Z352 u87 87)⟩,⟨Z1314,(zp true [11,14,41] [] 0 0 (by decide)),Z1314,Z1314⟩,⟨(R u45 bk43.1.2.1.2.1.2 45),(R (zp true [22,47,62] [] 0 0 (by decide)) u87 87),(R u45 bk43.1.2.1.2.1.2 45),(R u45 bk43.1.2.1.2.1.2 45)⟩,⟨Z2878,(zp false [3,18,29] [] 0 0 (by decide)),Z2878,Z2878⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(R (zp true [22,47] [32] 0 1 (by decide)) u87 87),(zp false [17,39,57] [] 0 0 (by decide)),bk107.1.1.1.2.2.1⟩,⟨(R u96 (R u78 Z1548 78) 96),(zp true [11,55,59] [] 0 0 (by decide)),(R u96 (R u78 Z1548 78) 96),(R u96 (R u78 Z1548 78) 96)⟩,⟨bk107.2.1.1.2.2.1,(R (zp true [26,55,61] [] 0 0 (by decide)) u126 126),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨Z3080,(zp false [5,20,23] [] 0 0 (by decide)),Z3080,Z3080⟩⟩,⟨⟨Z956,(R (zp true [37,61] [32] 0 1 (by decide)) u126 126),(zp false [23,53,57] [] 0 0 (by decide)),Z956⟩,⟨Z1849,(zp true [14,41,55] [] 0 0 (by decide)),Z1849,Z1849⟩,⟨bk113.1.1.2.2.2.2,(R (zp true [37,61,62] [] 0 0 (by decide)) u126 126),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,⟨Z3412,(zp false [6,20,29] [] 0 0 (by decide)),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.2,(zb 18 1 (by decide)),(zp false [6,29,53] [] 0 0 (by decide)),bk65.1.1.2.2.2.2⟩,⟨(R (R u84 Z1041 84) u92 92),(R (zp true [55,61] [16] 1 0 (by decide)) u126 126),(R (zp false [27,29,53] [] 0 0 (by decide)) u92 92),(R (R u84 Z1041 84) u92 92)⟩,⟨Z1888,(R (R (zp true [21,22,61] [] 0 0 (by decide)) u87 87) u126 126),Z1888,Z1888⟩,⟨bk113.1.2.2.2.2.1,(R (zp true [47,55,61] [] 0 0 (by decide)) u126 126),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(m.conC 4 (by decide)),(R (R (zp false [15,17,23] [] 0 0 (by decide)) u16 16) u80 80),bk1.2.2.1.1.2.2⟩,⟨Z1159,(zp true [7,28,41] [] 0 0 (by decide)),Z1159,Z1159⟩,⟨Z2054,(R (R (zp true [22,25,35] [] 0 0 (by decide)) u87 87) u90 90),Z2054,Z2054⟩,⟨(R Z2782 u126 126),(zp false [24,53] [46] 0 1 (by decide)),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z395,(zp true [11,21] [16] 1 0 (by decide)),(R (R (zp false [15,33,53] [] 0 0 (by decide)) u16 16) u80 80),Z395⟩,⟨Z1365,(R (zp true [11,22,59] [] 0 0 (by decide)) u87 87),Z1365,Z1365⟩,⟨Z2206,(R (zp true [25,35,55] [] 0 0 (by decide)) u90 90),Z2206,Z2206⟩,⟨Z2959,(zp false [3,51,53] [] 0 0 (by decide)),Z2959,Z2959⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R (zp true [25,61] [16] 1 0 (by decide)) u90 90) u126 126),(zp false [20,23,29] [] 0 0 (by decide)),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1610,(R (zp true [14,22,26] [] 0 0 (by decide)) u87 87),Z1610,Z1610⟩,⟨bk109.1.2.1.1.2,(R (zp true [28,47,61] [] 0 0 (by decide)) u126 126),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨(R u64 Z3173 64),(R (zp false [5,27,29] [] 0 0 (by decide)) u92 92),(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zb 26 2 (by decide)),(R (R (R (zp false [9,15,27] [] 0 0 (by decide)) u16 16) u80 80) u92 92),bk65.1.2.2.1.2.1⟩,⟨Z1098,(zp true [7,11,47] [] 0 0 (by decide)),(zp false [29,39,53] [] 0 0 (by decide)),Z1098⟩,⟨Z1956,(zp true [21,26,59] [] 0 0 (by decide)),Z1956,Z1956⟩,⟨Z2636,(zp false [5,30] [40] 1 0 (by decide)),Z2636,Z2636⟩⟩,⟨⟨(R u78 Z275 78),(zb 53 4 (by decide)),(R (R (zp false [15,18,54] [] 0 0 (by decide)) u16 16) u80 80),(R u78 Z275 78)⟩,⟨(R u84 Z1239 84),(R (zp true [7,37,61] [] 0 0 (by decide)) u126 126),(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨Z2070,(R (zp true [22,28,55] [] 0 0 (by decide)) u87 87),Z2070,Z2070⟩,⟨Z2821,(zp false [3,5,9] [] 0 0 (by decide)),Z2821,Z2821⟩⟩,⟨⟨Z459,(zp true [14,35] [32] 0 1 (by decide)),(zp false [17,20,54] [] 0 0 (by decide)),Z459⟩,⟨(R (R Z1435 u20 20) u32 32),(zp true [11,28,37] [] 0 0 (by decide)),(R (R Z1435 u20 20) u32 32),(R (R Z1435 u20 20) u32 32)⟩,⟨bk107.1.2.2.1.2.2,(R (zp true [25,41,59] [] 0 0 (by decide)) u90 90),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨bk43.2.2.2.2.1.1,(zp false [5,9,51] [] 0 0 (by decide)),bk43.2.2.2.2.1.1,bk43.2.2.2.2.1.1⟩⟩,⟨⟨(R (R u78 Z720 78) u80 80),(R (zp true [26,61] [32] 0 1 (by decide)) u126 126),(zp false [20,29,30] [] 0 0 (by decide)),(R (R u78 Z720 78) u80 80)⟩,⟨Z1731,(R (zp true [14,25,55] [] 0 0 (by decide)) u90 90),Z1731,Z1731⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp true [35,38,59] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,⟨(R u64 Z3269 64),(zp false [5,39,53] [] 0 0 (by decide)),(R u64 Z3269 64),(R u64 Z3269 64)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 33 5 (by decide)),(zp false [9,20,23] [] 0 0 (by decide)),bk65.2.1.1.2.1.1⟩,⟨Z1114,(zp true [7,21,35] [] 0 0 (by decide)),Z1114,Z1114⟩,⟨Z1985,(zp true [21,35,55] [] 0 0 (by decide)),Z1985,Z1985⟩,⟨(R u84 Z2669 84),(R (R (zp false [15,20] [40] 1 0 (by decide)) u16 16) u80 80),(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨Z328,(m.conC 1 (by decide)),(R (R (zp false [15,23,33] [] 0 0 (by decide)) u16 16) u80 80),Z328⟩,⟨Z1279,(zp true [7,47,62] [] 0 0 (by decide)),Z1279,Z1279⟩,⟨Z2092,(R (zp true [22,38,47] [] 0 0 (by decide)) u87 87),Z2092,Z2092⟩,⟨Z2853,(R (R (zp false [3,15,18] [] 0 0 (by decide)) u16 16) u80 80),Z2853,Z2853⟩⟩,⟨⟨Z512,(zp true [21,55] [32] 0 1 (by decide)),(R (zp false [17,27,53] [] 0 0 (by decide)) u92 92),Z512⟩,⟨Z1506,(zp true [11,37,62] [] 0 0 (by decide)),Z1506,Z1506⟩,⟨bk43.2.1.2.2.1.2,(zp true [26,35,55] [] 0 0 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨Z3047,(zp false [5,17,23] [] 0 0 (by decide)),Z3047,Z3047⟩⟩,⟨⟨Z776,(zp true [35,38] [32] 0 1 (by decide)),(zp false [23,24,53] [] 0 0 (by decide)),Z776⟩,⟨bk43.1.1.2.1.2.2,(zp true [14,35,62] [] 0 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk49.1.1.2.1.2.2,(R (zp true [37,38,61] [] 0 0 (by decide)) u126 126),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,⟨Z3339,(R (R (zp false [6,15,54] [] 0 0 (by decide)) u16 16) u80 80),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),(zb 39 2 (by decide)),(zp false [9,24,39] [] 0 0 (by decide)),(R Z167 u20 20)⟩,⟨Z1139,(R (zp true [7,22,62] [] 0 0 (by decide)) u87 87),Z1139,Z1139⟩,⟨Z2021,(zp true [21,41,55] [] 0 0 (by decide)),Z2021,Z2021⟩,⟨bk113.2.2.1.2.2.1,(zp false [17,29] [46] 0 1 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨Z357,(zp true [7,26] [32] 0 1 (by decide)),(R (R (R (zp false [15,27,53] [] 0 0 (by decide)) u16 16) u80 80) u92 92),Z357⟩,⟨Z1318,(R (zp true [11,21,22] [] 0 0 (by decide)) u87 87),Z1318,Z1318⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (R (zp true [22,59,61] [] 0 0 (by decide)) u87 87) u126 126),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨(R Z2887 u128 128),(zp false [3,20,51] [] 0 0 (by decide)),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z579,(R (R (zp true [22,61] [16] 1 0 (by decide)) u87 87) u126 126),(R (zp false [18,20,27] [] 0 0 (by decide)) u92 92),Z579⟩,⟨Z1583,(zp true [11,59,62] [] 0 0 (by decide)),Z1583,Z1583⟩,⟨bk45.1.2.2.2.1,(R (zp true [26,61,62] [] 0 0 (by decide)) u126 126),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨(R Z3102 u92 92),(zp false [5,20,30] [] 0 0 (by decide)),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R u84 Z970 84),(zp true [38,55] [32] 0 1 (by decide)),(R (zp false [24,27,53] [] 0 0 (by decide)) u92 92),(R u84 Z970 84)⟩,⟨Z1856,(zp true [14,47,59] [] 0 0 (by decide)),Z1856,Z1856⟩,⟨bk113.1.1.1.1.1,(zp true [38,41,62] [] 0 0 (by decide)),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,⟨Z3432,(zp false [6,23,24] [] 0 0 (by decide)),Z3432,Z3432⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)

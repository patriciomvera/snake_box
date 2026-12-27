import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit123555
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
def fstPort (b : Bool) : Nat := if b then 0 else 61
def sndPort (b : Bool) : Nat := if b then 6 else 56
def common (b : Bool) : List Nat := if b then [2,4] else [57,60]
def exclL (b : Bool) : List Nat := if b then [1,8,16,32] else [29,45,53,63]
def exclR (b : Bool) : List Nat := if b then [7,14,22,38] else [24,40,48,58]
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
    (degree : ∀ p ∈ [0,61,6,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit123555
namespace Q7.Orbit123555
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

end Q7.Orbit123555
namespace Cert123555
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
end Cert123555
namespace Cert123555
open Q7.Orbit123555
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,61,6,56]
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
  if b then [11,13,19,21,25,26,28,31,35,37,41,42,44,47,49,50,52,55,59,62]
  else [3,5,9,10,12,15,17,18,20,23,27,30,33,34,36,39,43,46,51,54]
def which (s t x : Nat) := if x = 2 ∨ x = 57 then s else t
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
end Cert123555
namespace Q7.Orbit123555
open Cert123555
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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 61 6 56 = [1,2,3,5,5,5] := by decide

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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,61,6,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit123555
open Q7.Orbit123555 Cert123555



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
private def s27454 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1053954472319729740) (lf 90117) (lf 90117)) (node (lf 88255274378863047984037892) (lf 7822338321638029361206) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7449731147) (lf 7969849213937586257956) (lf 7449731147) (lf 7449731147)) (lf 132507191877809)) (node (node (lf 614411) (lf 954846689523990552) (lf 614411) (lf 614411)) (node (lf 26941055131661) (lf 1117021358502264904) (lf 26941055131661) (lf 26941055131661)) (lf 103367511432038939215151174) (lf 3318163)) (node (node (lf 12013756563) (lf 1026913080728682536) (lf 12013756563) (lf 12013756563)) (node (lf 8120623129) (lf 999913474338046032) (lf 8120623129) (lf 8120623129)) (lf 1008928926708908190) (lf 3309887)) (node (node (lf 120407194820755) (lf 589882) (lf 120407194820755) (lf 120407194820755)) (node (lf 12027664488512367419398) (lf 8191264172823892541452) (lf 12027664488512367419398) (lf 12027664488512367419398)) (lf 8121098281) (lf 3449251))) (node (node (node (lf 1335431) (lf 1053962168901124186) (lf 1335431) (lf 1335431)) (node (lf 100616656707747) (lf 112155286896698) (lf 100616656707747) (lf 100616656707747)) (node (lf 53331750395977) (lf 8191327254005001420868) (lf 53331750395977) (lf 53331750395977)) (lf 1859795)) (node (node (lf 647199) (lf 1008898681950502940) (lf 647199) (lf 647199)) (node (lf 7449600047) (lf 1080980466318360660) (lf 7449600047) (lf 7449600047)) (lf 66526426865737) (lf 3211543)) (node (node (lf 84022336846697872777953286) (lf 9371972902526925963304) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 96114251522628260181950494) (lf 7969669054559328321544) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 123710025113761) (lf 3375437)) (node (node (lf 2214846487) (lf 16107044936) (lf 2214846487) (lf 2214846487)) (node (lf 5973286981) (lf 7231844334202947633172) (lf 5973286981) (lf 5973286981)) (lf 129207851638955) (lf 10201653272))) (node (node (node (lf 11074084997) (lf 92369177608216) (lf 11074084997) (lf 11074084997)) (node (lf 2751782921) (lf 954875276826345544) (lf 2751782921) (lf 2751782921)) (lf 1008921229322190992) (lf 16712130743)) (node (node (lf 1695919) (lf 1117004865827602460) (lf 1695919) (lf 1695919)) (node (lf 11216124826914795094032) (lf 9372063002007264231514) (lf 11216124826914795094032) (lf 11216124826914795094032)) (lf 1117015867454554264) (lf 3326241)) (node (node (lf 2214797335) (lf 116553870278700) (lf 2214797335) (lf 2214797335)) (node (lf 5033746499) (lf 5903624713299868942348) (lf 5033746499) (lf 5033746499)) (lf 15772442787) (lf 3277145)) (node (node (lf 12819095703) (lf 15704342614) (lf 12819095703) (lf 12819095703)) (node (lf 129206375243971) (lf 6125012669280108625942) (lf 129206375243971) (lf 129206375243971)) (lf 1957999) (lf 1138746))) (node (node (node (lf 1122313) (lf 125354526933016) (lf 1122313) (lf 1122313)) (node (lf 97318121808009) (lf 123151745466440) (lf 97318121808009) (lf 97318121808009)) (lf 12544308436063486623764) (lf 208915397509228)) (node (node (lf 11879587985) (lf 119858042454056) (lf 11879587985) (lf 11879587985)) (node (lf 3691307031) (lf 936825696562053132) (lf 3691307031) (lf 3691307031)) (lf 69825498701915) (lf 3244337)) (node (node (lf 88520954912905) (lf 1117018059967332396) (lf 88520954912905) (lf 88520954912905)) (node (lf 117111747289283) (lf 7453160222693544607756) (lf 117111747289283) (lf 117111747289283)) (lf 16577847495) (lf 3228009)) (node (node (lf 1008894837821472912) (lf 131956697071716) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 12249124496039062568972) (lf 6051252716781923729434) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 17114718443) (lf 16644137080)))) (node (node (node (node (lf 155659) (lf 1026937272601968724) (lf 155659) (lf 155659)) (node (lf 92370051022980) (lf 8043735279319965663286) (lf 92370051022980) (lf 92370051022980)) (node (lf 14027448523) (lf 8191210143922015158310) (lf 14027448523) (lf 14027448523)) (lf 16174940336)) (node (node (lf 1663115) (lf 1080947480969412632) (lf 1663115) (lf 1663115)) (node (lf 11068532857727317475340) (lf 9150539935839179931724) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 48934106603593) (lf 3211529)) (node (node (lf 46731190542357) (lf 7822338313941447966760) (lf 46731190542357) (lf 46731190542357)) (node (lf 171531867324440) (lf 5682227753418909384712) (lf 171531867324440) (lf 171531867324440)) (lf 1144036915530023070) (lf 3195205)) (node (node (lf 119857170497674) (lf 15301640250) (lf 119857170497674) (lf 119857170497674)) (node (lf 44535120453701) (lf 5903633724897170210836) (lf 44535120453701) (lf 44535120453701)) (lf 1621361844068057128) (lf 3391869))) (node (node (node (lf 1335443) (lf 1144034161448697946) (lf 1335443) (lf 1335443)) (node (lf 12282306727) (lf 125351037042746) (lf 12282306727) (lf 12282306727)) (node (lf 101553310987325458780586000) (lf 8191327255104513048646) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 991349)) (node (node (lf 1187975) (lf 13690830876) (lf 1187975) (lf 1187975)) (node (lf 16040468655) (lf 9150611997831264501844) (lf 16040468655) (lf 16040468655)) (lf 53332287234073) (lf 3326231)) (node (node (lf 84023517546408279781031942) (lf 475180) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 17114325167) (lf 7305793433487435923464) (lf 17114325167) (lf 17114325167)) (lf 123709957996704) (lf 3539277)) (node (node (lf 4228112411) (lf 131955086458956) (lf 4228112411) (lf 4228112411)) (node (lf 48933703852041) (lf 7969732111551181389844) (lf 48933703852041) (lf 48933703852041)) (lf 129207784521898) (lf 1143997877296545816))) (node (node (node (lf 13221601413) (lf 9371702677753190219800) (lf 13221601413) (lf 13221601413)) (node (lf 26940786647049) (lf 1026932871938015304) (lf 26940786647049) (lf 26940786647049)) (lf 1080987069898653840) (lf 2039929)) (node (node (lf 3288473609) (lf 1026943867054456860) (lf 3288473609) (lf 3288473609)) (node (lf 11879653521) (lf 9150639028225121796196) (lf 11879653521) (lf 11879653521)) (lf 12765696389844703002650) (lf 3227943)) (node (node (lf 5972893719) (lf 131948912115756) (lf 5972893719) (lf 5972893719)) (node (lf 15235326147) (lf 6493920523659648335884) (lf 15235326147) (lf 15235326147)) (lf 6778806309) (lf 3473755)) (node (node (lf 53328528793629) (lf 123159932829786) (lf 53328528793629) (lf 53328528793629)) (node (lf 8634004080183119200394) (lf 7674566193072293806102) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 69826438324303) (lf 14228217940))) (node (node (node (lf 79791760605869319544422404) (lf 139648178307096) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 96768366002312) (lf 1026940568519524424) (lf 96768366002312) (lf 96768366002312)) (lf 119311307415701) (lf 14093884496544902529086)) (node (node (lf 1204243) (lf 131952670539816) (lf 1204243) (lf 1204243)) (node (lf 100617327796375) (lf 936831193717538838) (lf 100617327796375) (lf 100617327796375)) (lf 105784551419033653416149022) (lf 3178809)) (node (node (lf 720660063086346376) (lf 12214288438) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 117111747289221) (lf 6125012663782550487052) (lf 117111747289221) (lf 117111747289221)) (lf 135255903977670) (lf 3457387)) (node (node (lf 2886000675) (lf 136355146301546) (lf 2886000675) (lf 2886000675)) (node (lf 114362968260804) (lf 7969714100451206758426) (lf 114362968260804) (lf 114362968260804)) (lf 140203773485231) (lf 100064886964278)))) (node (node (node (node (lf 548883) (lf 119855827861590) (lf 548883) (lf 548883)) (node (lf 125355399856260) (lf 9371900852629469298742) (lf 125355399856260) (lf 125355399856260)) (node (lf 13893198023) (lf 7453367404769078444074) (lf 13893198023) (lf 13893198023)) (lf 974899)) (node (node (lf 918813498284261508) (lf 954846689658306584) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3288719399) (lf 8634103159368411021388) (lf 3288719399) (lf 3288719399)) (lf 66526963769431) (lf 3326217)) (node (node (lf 954846693886673028) (lf 8412670153098246389800) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 11585104751532957909018) (lf 7674476113383164837896) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 53332689952801) (lf 3260743)) (node (node (lf 15944730714125) (lf 17046683706) (lf 15944730714125) (lf 15944730714125)) (node (lf 48933703852103) (lf 8191029990041315360788) (lf 48933703852103) (lf 48933703852103)) (lf 1925227) (lf 3506557))) (node (node (node (lf 1089541) (lf 1080989264223535204) (lf 1089541) (lf 1089541)) (node (lf 1384489) (lf 1117009263874179130) (lf 1384489) (lf 1384489)) (lf 123709085573325) (lf 8523817079)) (node (node (lf 1302667) (lf 15704342556) (lf 1302667) (lf 1302667)) (node (lf 12819226791) (lf 1117012562409111638) (lf 12819226791) (lf 12819226791)) (lf 123709622493337) (lf 3391773)) (node (node (lf 6715326495144419672198) (lf 15033172012) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1564849) (lf 7674737322161552801800) (lf 1564849) (lf 1564849)) (lf 1876195) (lf 3342673)) (node (node (lf 6375858207) (lf 123159530176596) (lf 6375858207) (lf 6375858207)) (node (lf 58829979623499) (lf 7969876226739257507860) (lf 58829979623499) (lf 58829979623499)) (lf 7315742797) (lf 11275395112))) (node (node (node (lf 73735) (lf 1116976278525018136) (lf 73735) (lf 73735)) (node (lf 2751766537) (lf 116554004594760) (lf 2751766537) (lf 2751766537)) (lf 6107619411) (lf 16712122584)) (node (node (lf 5436219409) (lf 1117024657037197340) (lf 5436219409) (lf 5436219409)) (node (lf 1080961229026295952) (lf 9372063010803357253738) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 122610245001371) (lf 3162411)) (node (node (lf 48930482233353) (lf 1053954470104891436) (lf 48930482233353) (lf 48930482233353)) (node (lf 15235375299) (lf 7453151215494289850380) (lf 15235375299) (lf 15235375299)) (lf 15369781444) (lf 3318163)) (node (node (lf 10625756950164884619280) (lf 136354072559706) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1679437) (lf 7453367393773962166294) (lf 1679437) (lf 1679437)) (lf 13503584176538449985582) (lf 15033491552))) (node (node (node (lf 6198790635083801870468) (lf 819738700836945944) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 90067113590792198824411146) (lf 1144034160575987784) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 117112082825364) (lf 140203773386943)) (node (node (lf 3422740499) (lf 7822239234749645635624) (lf 3422740499) (lf 3422740499)) (node (lf 135801968320663) (lf 765699905435287584) (lf 135801968320663) (lf 135801968320663)) (lf 123710025195727) (lf 3359035)) (node (node (lf 972865490711134344) (lf 12214517814) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 954875284410613892) (lf 7969687071156861091852) (lf 954875284410613892) (lf 954875284410613892)) (lf 135255903748262) (lf 3309935)) (node (node (lf 15235063971) (lf 139654620758136) (lf 15235063971) (lf 15235063971)) (node (lf 114362968211596) (lf 7674737332057157451802) (lf 114362968211596) (lf 114362968211596)) (lf 1974385) (lf 1116992772206690358)))) (node (node (node (node (lf 1204357) (lf 136348770959446) (lf 1204357) (lf 1204357)) (node (lf 10846892702916925472774) (lf 8634103147273783115830) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 16040714439) (lf 8191291221909447508030) (lf 16040714439) (lf 16040714439)) (lf 111830139851395718072385586)) (node (node (lf 253969) (lf 9150593950447406153752) (lf 253969) (lf 253969)) (node (lf 4228243499) (lf 9150639015030982262860) (lf 4228243499) (lf 4228243499)) (lf 66526426882073) (lf 3260687)) (node (node (lf 1237015) (lf 1144006672785260584) (lf 1237015) (lf 1237015)) (node (lf 69823216705567) (lf 7674512142180183867400) (lf 69823216705567) (lf 69823216705567)) (lf 1585320401457250336) (lf 3195211)) (node (node (lf 1279038238836817932) (lf 14630469704) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 48933166964745) (lf 7305604288900155785236) (lf 48933166964745) (lf 48933166964745)) (lf 109412288167125515646877738) (lf 3408255))) (node (node (node (lf 4630585349) (lf 1144050653854679160) (lf 4630585349) (lf 4630585349)) (node (lf 2751782949) (lf 1080992560946430010) (lf 2751782949) (lf 2751782949)) (lf 123709085556881) (lf 8523800631)) (node (node (lf 1433735) (lf 100060390408220) (lf 1433735) (lf 1433735)) (node (lf 62125695672361) (lf 1117024657037197398) (lf 62125695672361) (lf 62125695672361)) (lf 123159866671256) (lf 3178785)) (node (node (lf 819742003734659206) (lf 16643981356) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12752126112) (lf 8191291192222633558024) (lf 12752126112) (lf 12752126112)) (lf 1925347) (lf 3490133)) (node (node (lf 14966595743) (lf 139652204838996) (lf 14966595743) (lf 14966595743)) (node (lf 99740291233317385788735498) (lf 7969903248337021779988) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 7584194605) (lf 1138732))) (node (node (node (lf 1122439) (lf 112160387203096) (lf 1122439) (lf 1122439)) (node (lf 335881) (lf 1053958868151468104) (lf 335881) (lf 335881)) (lf 14698569923) (lf 1007723)) (node (node (lf 14026940557) (lf 100066832859176) (lf 14026940557) (lf 14026940557)) (node (lf 100067571941522) (lf 666609718919331852) (lf 100067571941522) (lf 100067571941522)) (lf 122060489179290) (lf 3309867)) (node (node (lf 119307280507029) (lf 1117009263874179116) (lf 119307280507029) (lf 119307280507029)) (node (lf 55531042054213) (lf 8781316788803793485836) (lf 55531042054213) (lf 55531042054213)) (lf 15369535652) (lf 3490145)) (node (node (lf 10805780625) (lf 131956428636256) (lf 10805780625) (lf 10805780625)) (node (lf 42336231399437) (lf 7674755344256643710998) (lf 42336231399437) (lf 42336231399437)) (lf 132507192090799) (lf 15704612970))) (node (node (node (lf 756688309946753158) (lf 8855256894083166552088) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 1053937981793255562) (lf 1053967664244621384) (lf 1053937981793255562) (lf 1053937981793255562)) (lf 48934106488855) (lf 140203706269886)) (node (node (lf 14161191059) (lf 1116985074618155048) (lf 14161191059) (lf 14161191059)) (node (lf 1107986125593821334) (lf 936842188833816618) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 140202833862815) (lf 3522875)) (node (node (lf 50031738740763) (lf 128655075131446) (lf 50031738740763) (lf 50031738740763)) (node (lf 1630279) (lf 7674566187574735667212) (lf 1630279) (lf 1630279)) (lf 8121000009) (lf 3359091)) (node (node (lf 15235113123) (lf 981884780365283382) (lf 15235113123) (lf 15235113123)) (node (lf 6376005711) (lf 7969930276531855818784) (lf 6376005711) (lf 6376005711)) (lf 62129856716849) (lf 123151745351687))))) (node (node (node (node (node (lf 155653) (lf 1080976068271767559) (lf 155653) (lf 155653)) (node (lf 10773348921001831055364) (lf 8855355989767643299894) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 6375989319) (lf 8191327236412815376420) (lf 6375989319) (lf 6375989319)) (lf 16175186128)) (node (node (lf 1155211) (lf 83568655663128) (lf 1155211) (lf 1155211)) (node (lf 24741897609229) (lf 1117024657037197384) (lf 24741897609229) (lf 24741897609229)) (lf 103367511432038939215151126) (lf 3350935)) (node (node (lf 14161240211) (lf 1053934678895558696) (lf 14161240211) (lf 14161240211)) (node (lf 8120508441) (lf 1071971068376105040) (lf 8120508441) (lf 8120508441)) (lf 1144037465621479582) (lf 3326271)) (node (node (lf 86871821664394) (lf 14227767354) (lf 86871821664394) (lf 86871821664394)) (node (lf 12027664488512300269574) (lf 7969930265536739541004) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 7583899689) (lf 3187075))) (node (node (node (lf 1204363) (lf 1080983766665396314) (lf 1204363) (lf 1204363)) (node (lf 11342766243) (lf 116553870278714) (lf 11342766243) (lf 11342766243)) (node (lf 62127843418185) (lf 8781623064364780814404) (lf 62127843418185) (lf 62127843418185)) (lf 1859763)) (node (node (lf 647215) (lf 360476) (lf 647215) (lf 647215)) (node (lf 11879702699) (lf 1117009263874195540) (lf 11879702699) (lf 11879702699)) (lf 48933972287513) (lf 3227927)) (node (node (lf 84023517438318590189256710) (lf 9150666016837537234984) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12819292335) (lf 8191029983444245594120) (lf 12819292335) (lf 12819292335)) (lf 123709622460577) (lf 3391821)) (node (node (lf 4228128799) (lf 16643981384) (lf 4228128799) (lf 4228128799)) (node (lf 48933166948361) (lf 7305631310497920057364) (lf 48933166948361) (lf 48933166948361)) (lf 130857656139978) (lf 10201686040))) (node (node (node (lf 13221568645) (lf 756688305114120216) (lf 13221568645) (lf 13221568645)) (node (lf 335911) (lf 112155958018120) (lf 335911) (lf 335911)) (lf 1080978823360118928) (lf 2089207)) (node (node (lf 7600842271574581133446) (lf 1117009263874179100) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11879702697) (lf 9150666047623862812768) (lf 11879702697) (lf 11879702697)) (lf 1794139) (lf 3195173)) (node (node (lf 48930482233367) (lf 119852807815212) (lf 48930482233367) (lf 48930482233367)) (node (lf 13356277955) (lf 6051198665889813790732) (lf 13356277955) (lf 13356277955)) (lf 1876069) (lf 3359067)) (node (node (lf 14966579351) (lf 16107044950) (lf 14966579351) (lf 14966579351)) (node (lf 129207314784459) (lf 6493947550754970746902) (lf 129207314784459) (lf 129207314784459)) (lf 69826572574827) (lf 1105992))) (node (node (node (lf 79790579942186610048679940) (lf 128653061865496) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 792726454291169416) (lf 125351037157448) (lf 792726454291169416) (lf 792726454291169416)) (lf 12544308436063486509076) (lf 2089087)) (node (node (lf 14027071633) (lf 123156577386536) (lf 14027071633) (lf 14027071633)) (node (lf 34638307581975) (lf 972854493581082636) (lf 34638307581975) (lf 34638307581975)) (lf 69825498701911) (lf 3260721)) (node (node (lf 119307817394325) (lf 1080992560946429996) (lf 119307817394325) (lf 119307817394325)) (node (lf 125907840311491) (lf 7674521151578461880332) (lf 125907840311491) (lf 125907840311491)) (lf 16577847463) (lf 3309929)) (node (node (lf 1335331) (lf 136354743648356) (lf 1335331) (lf 1335331)) (node (lf 12249124497688531337228) (lf 7231844337501482516506) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 16040943823) (lf 17046757502)))) (node (node (node (node (lf 286731) (lf 1053958870366240852) (lf 286731) (lf 286731)) (node (lf 125355601207458) (lf 8265096208204882935862) (lf 125355601207458) (lf 125355601207458)) (node (lf 14027448519) (lf 8191246172719034187814) (lf 14027448519) (lf 14027448519)) (lf 958563)) (node (node (lf 42333143965709) (lf 1116976278525247512) (lf 42333143965709) (lf 42333143965709)) (node (lf 11068532859376786243596) (lf 1117004865827684428) (lf 11068532859376786243596) (lf 11068532859376786243596)) (lf 66526426882133) (lf 3227913)) (node (node (lf 117108257235091) (lf 918826688732299304) (lf 117108257235091) (lf 117108257235091)) (node (lf 34638576050203) (lf 5903588682303826657288) (lf 34638576050203) (lf 34638576050203)) (lf 1843297) (lf 3162439)) (node (node (lf 981871590588432522) (lf 15704342586) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 48933166964805) (lf 6272568606372032331796) (lf 48933166964805) (lf 48933166964805)) (lf 1621357445216010280) (lf 3416479))) (node (node (node (lf 1597587) (lf 1117015862219309152) (lf 1597587) (lf 1597587)) (node (lf 12282290339) (lf 131948912115770) (lf 12282290339) (lf 12282290339)) (node (lf 101553901283135817486237712) (lf 7969930299621600002122) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 958565)) (node (node (lf 1302673) (lf 704540) (lf 1302673) (lf 1302673)) (node (lf 11745452199) (lf 9150639019429028773972) (lf 11745452199) (lf 11745452199)) (lf 66526963769369) (lf 3195163)) (node (node (lf 100615582834835) (lf 589868) (lf 100615582834835) (lf 100615582834835)) (node (lf 17114325151) (lf 7453367386077380771848) (lf 17114325151) (lf 17114325151)) (lf 1013431976446263456) (lf 3178833)) (node (node (lf 6375596059) (lf 136353133035596) (lf 6375596059) (lf 6375596059)) (node (lf 5436416009) (lf 7231889370199221420052) (lf 5436416009) (lf 5436416009)) (lf 1071985919098699946) (lf 1105948))) (node (node (node (lf 11074183301) (lf 10200907800) (lf 11074183301) (lf 11074183301)) (node (lf 3288670245) (lf 1053954470104891464) (lf 3288670245) (lf 3288670245)) (lf 1728595) (lf 8121147481)) (node (node (lf 5435957257) (lf 1080987063388209180) (lf 5435957257) (lf 5435957257)) (node (lf 16174686377) (lf 9150666049822886068324) (lf 16174686377) (lf 16174686377)) (lf 12765696388194831515674) (lf 3260711)) (node (node (lf 2214797333) (lf 136347495497772) (lf 2214797333) (lf 2214797333)) (node (lf 13624729795) (lf 7010429357724455305228) (lf 13624729795) (lf 13624729795)) (lf 7315693637) (lf 3490139)) (node (node (lf 53328528777241) (lf 125358956118106) (lf 53328528777241) (lf 53328528777241)) (node (lf 8634058124478226456714) (lf 8191102048734865047574) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 13503584177088541573198) (lf 1106006))) (node (node (node (lf 79791760605869320014209030) (lf 819738699897421848) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 96768365985928) (lf 1053962166686400584) (lf 96768365985928) (lf 96768365985928)) (lf 118761551708356) (lf 14093884496544902398014)) (node (node (lf 1543675923) (lf 136350717116456) (lf 1543675923) (lf 1543675923)) (node (lf 105015642742935) (lf 765696606900404250) (lf 105015642742935) (lf 105015642742935)) (lf 105785658228184424664121374) (lf 3227961)) (node (node (lf 7969714099905612644488) (lf 12214403126) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 125907840311429) (lf 7231817308207136849932) (lf 125907840311429) (lf 125907840311429)) (lf 135255903977638) (lf 3162479)) (node (node (lf 11208532131) (lf 139653681234026) (lf 11208532131) (lf 11208532131)) (node (lf 936861435992506508) (lf 6125057707475405668378) (lf 936861435992506508) (lf 936861435992506508)) (lf 17114718415) (lf 981884783653765174)))) (node (node (node (node (lf 548899) (lf 123154631229526) (lf 548899) (lf 548899)) (node (lf 125355601207428) (lf 1116992771199778870) (lf 125355601207428) (lf 125355601207428)) (node (lf 14966972619) (lf 8191246174918057443370) (lf 14966972619) (lf 14966972619)) (lf 811091)) (node (node (lf 112159850864778) (lf 9150539907251877609496) (lf 112159850864778) (lf 112159850864778)) (node (lf 4228259887) (lf 8855464088253328293964) (lf 4228259887) (lf 4228259887)) (lf 53332287348761) (lf 3162383)) (node (node (lf 116558434312338) (lf 8634031081983163662376) (lf 116558434312338) (lf 116558434312338)) (node (lf 11585104749883086422042) (lf 5534689829625983565832) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 53332287299617) (lf 3293511)) (node (node (lf 18143888187405) (lf 13690830920) (lf 18143888187405) (lf 18143888187405)) (node (lf 5436416071) (lf 6051225691885624573972) (lf 5436416071) (lf 5436416071)) (lf 61030076604459) (lf 3539325))) (node (node (node (lf 872488965) (lf 1080992562758418538) (lf 872488965) (lf 872488965)) (node (lf 26940786663461) (lf 136347495612474) (lf 26940786663461) (lf 26940786663461)) (lf 132505178595533) (lf 8121147479)) (node (node (lf 1433739) (lf 16107044892) (lf 1433739) (lf 1433739)) (node (lf 16040452263) (lf 1080987063388209238) (lf 16040452263) (lf 16040452263)) (lf 136903762026649) (lf 3440925)) (node (node (lf 711652314142883974) (lf 15301640236) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1564833) (lf 8191246156226359771144) (lf 1564833) (lf 1564833)) (lf 15772459235) (lf 3375445)) (node (node (lf 10805829787) (lf 128657088397396) (lf 10805829787) (lf 10805829787)) (node (lf 99739700883462732043010058) (lf 7969885233938512265236) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 7315742765) (lf 11275427880))) (node (node (node (lf 188423) (lf 100065759117336) (lf 188423) (lf 188423)) (node (lf 3288670217) (lf 981901273039798344) (lf 3288670217) (lf 3288670217)) (lf 14698586323) (lf 16712122584)) (node (node (lf 9731940489) (lf 11274649640) (lf 9731940489) (lf 9731940489)) (node (lf 3959873587) (lf 765686711295754248) (lf 3959873587) (lf 3959873587)) (lf 120410684874907) (lf 3195179)) (node (node (lf 5972959257) (lf 1080976068271767596) (lf 5972959257) (lf 5972959257)) (node (lf 1613893) (lf 7674512144379207122956) (lf 1613893) (lf 1613893)) (lf 15369781412) (lf 3375457)) (node (node (lf 10805829785) (lf 139652607492186) (lf 10805829785) (lf 10805829785)) (node (lf 44535388921925) (lf 7674728322658879438870) (lf 44535388921925) (lf 44535388921925)) (lf 16175194347) (lf 15033524320))) (node (node (node (lf 684626317392527492) (lf 8264961083723387158552) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 90068884478223274941366282) (lf 1026943867054456904) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 118761551593620) (lf 140204243271902)) (node (node (lf 10134659219) (lf 9150404808059149271080) (lf 10134659219) (lf 10134659219)) (node (lf 855784546461073558) (lf 936836691275677728) (lf 855784546461073558) (lf 855784546461073558)) (lf 140202833862875) (lf 3391803)) (node (node (lf 972865490711117960) (lf 119858981978166) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 1026932878448541828) (lf 6051252709085342334988) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 1108016365385072806) (lf 3342703)) (node (node (lf 11476983971) (lf 1053942375476838454) (lf 11476983971) (lf 11476983971)) (node (lf 1695823) (lf 7674755346455666966554) (lf 1695823) (lf 1695823)) (lf 7584211053) (lf 112155286896647)))) (node (node (node (node (lf 1335429) (lf 139647037456470) (lf 1335429) (lf 1335429)) (node (lf 10846928731713944436742) (lf 9150611981338590085174) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 16040845519) (lf 7674737355146901635140) (lf 16040845519) (lf 16040845519)) (lf 2023651)) (node (node (lf 385041) (lf 11274616860) (lf 385041) (lf 385041)) (node (lf 7449468971) (lf 9150666036628746534988) (lf 7449468971) (lf 7449468971)) (lf 53332287332425) (lf 3293455)) (node (node (lf 30238650343447) (lf 8412724196293774934056) (lf 30238650343447) (lf 30238650343447)) (node (lf 11732412989545260630046) (lf 7969660047360073564168) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 1585320401054597152) (lf 3244363)) (node (node (lf 1279039888305586188) (lf 15033172040) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 4899528713) (lf 7674539170375017906196) (lf 4899528713) (lf 4899528713)) (lf 131407411962059) (lf 3473791))) (node (node (node (lf 4630814725) (lf 10200776728) (lf 4630814725) (lf 4630814725)) (node (lf 3288670247) (lf 1117021358502264890) (lf 3288670247) (lf 3288670247)) (lf 132505178579089) (lf 7986667575)) (node (node (lf 1695879) (lf 112155286896668) (lf 1695879) (lf 1695879)) (node (lf 11215841098488869093392) (lf 1144050653250650198) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 1117015867454554264) (lf 3244321)) (node (node (lf 1253401) (lf 17046683692) (lf 1253401) (lf 1253401)) (node (lf 1597507) (lf 8191327221019652587528) (lf 1597507) (lf 1597507)) (lf 1859779) (lf 3359063)) (node (node (lf 10671579287) (lf 14630469718) (lf 10671579287) (lf 10671579287)) (node (lf 113813212455107) (lf 7969930269934786052116) (lf 113813212455107) (lf 113813212455107)) (lf 7315693645) (lf 12214919222))) (node (node (node (lf 1237127) (lf 10201251864) (lf 1237127) (lf 1237127)) (node (lf 97318121824421) (lf 1080980466318344264) (lf 97318121824421) (lf 97318121824421)) (lf 14698569875) (lf 1007707)) (node (node (lf 10805715081) (lf 11274764328) (lf 10805715081) (lf 10805715081)) (node (lf 1499191) (lf 675616917771436044) (lf 1499191) (lf 1499191)) (lf 120410617757850) (lf 3457325)) (node (node (lf 88520954929289) (lf 136347495612460) (lf 88520954929289) (lf 88520954929289)) (node (lf 55531042086981) (lf 5682272791614206427148) (lf 55531042086981) (lf 55531042086981)) (lf 16040878279) (lf 3514795)) (node (node (lf 123705863905425) (lf 136354475212896) (lf 123705863905425) (lf 123705863905425)) (node (lf 44535388872717) (lf 7969930271034297679894) (lf 44535388872717) (lf 44535388872717)) (lf 17114734831) (lf 16107233392))) (node (node (node (lf 106507) (lf 9150404799263056248856) (lf 106507) (lf 106507)) (node (lf 128654538793098) (lf 1117018059967332424) (lf 128654538793098) (lf 128654538793098)) (lf 47834326425623) (lf 1148553160883421374)) (node (node (lf 10403111059) (lf 918826688061177896) (lf 10403111059) (lf 10403111059)) (node (lf 1107989974220062870) (lf 936853183950094398) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 140202699612367) (lf 3162431)) (node (node (lf 85231410240267290920763402) (lf 131953610063926) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 98530627489893313900199942) (lf 7969714092754625363980) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 8120999977) (lf 3424627)) (node (node (lf 8338730055520019054755) (lf 1026920777310076982) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7449747535) (lf 8191327234213792120864) (lf 7449747535) (lf 7449747535)) (lf 7584194641) (lf 123151745351691))))) (node (node (node (node (node (lf 286725) (lf 981901276328181844) (lf 286725) (lf 286725)) (node (lf 125905424130211) (lf 9150503894947532996662) (lf 125905424130211) (lf 125905424130211)) (node (lf 7449731143) (lf 8781623046772594769956) (lf 7449731143) (lf 7449731143)) (lf 16175186096)) (node (node (lf 1269899) (lf 1008889885857742872) (lf 1269899) (lf 1269899)) (node (lf 59926403964965) (lf 1144050653250650184) (lf 59926403964965) (lf 59926403964965)) (lf 1777753) (lf 3482023)) (node (node (lf 7748434236364146507923) (lf 1080956277062434856) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 171527438139416) (lf 1071978764957499486) (lf 171527438139416) (lf 171527438139416)) (lf 9371954918371161129118) (lf 3350935)) (node (node (lf 981871590588432522) (lf 14630469690) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 13893165251) (lf 8191291194421656813580) (lf 13893165251) (lf 13893165251)) (lf 8120770601) (lf 3219847))) (node (node (node (lf 1335435) (lf 1117012563684425818) (lf 1335435) (lf 1335435)) (node (lf 100617059377319) (lf 5771952186) (lf 100617059377319) (lf 100617059377319)) (node (lf 62128917192781) (lf 7674755370644922777670) (lf 62128917192781) (lf 62128917192781)) (lf 1728691)) (node (node (lf 81605370723245044590002182) (lf 12214255644) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879702695) (lf 8855446078252865290324) (lf 11879702695) (lf 11879702695)) (lf 66526426865689) (lf 3277079)) (node (node (lf 84023517546404981246148614) (lf 9372062974519473537064) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12819292319) (lf 5903651732698609958920) (lf 12819292319) (lf 12819292319)) (lf 123709958062288) (lf 3457357)) (node (node (lf 6375612447) (lf 17046683720) (lf 6375612447) (lf 6375612447)) (node (lf 4899512329) (lf 7674566191972782178324) (lf 4899512329) (lf 4899512329)) (lf 130857656139946) (lf 83571944112152))) (node (node (node (lf 10000375941) (lf 756688306053644312) (lf 10000375941) (lf 10000375941)) (node (lf 2751782921) (lf 981896874993221704) (lf 2751782921) (lf 2751782921)) (lf 8855446076609906966672) (lf 17114783927)) (node (node (lf 1187857) (lf 136347495612444) (lf 1187857) (lf 1187857)) (node (lf 132503030849705) (lf 9372063005305799114848) (lf 132503030849705) (lf 132503030849705)) (lf 52232909840411) (lf 3162407)) (node (node (lf 1677910025) (lf 125351037042732) (lf 1677910025) (lf 1677910025)) (node (lf 13624713411) (lf 6124985642184786214924) (lf 13624713411) (lf 13624713411)) (lf 7315693667) (lf 3391835)) (node (node (lf 14966841503) (lf 16643981398) (lf 14966841503) (lf 14966841503)) (node (lf 129207314768067) (lf 7674539171474529533974) (lf 129207314768067) (lf 129207314768067)) (lf 69826572574799) (lf 1138760))) (node (node (node (lf 79791760533807327459983364) (lf 131951596797976) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 96768366002340) (lf 136347495612488) (lf 96768366002340) (lf 96768366002340)) (lf 119311307530437) (lf 69826438225983)) (node (node (lf 14027202705) (lf 125355600674856) (lf 14027202705) (lf 14027202705)) (node (lf 105015642841255) (lf 936830094205911060) (lf 105015642841255) (lf 105015642841255)) (lf 69825498701855) (lf 3309873)) (node (node (lf 119307280490633) (lf 1117021358502264876) (lf 119307280490633) (lf 119307280490633)) (node (lf 125908377182403) (lf 5903651734897633214476) (lf 125908377182403) (lf 125908377182403)) (lf 16040648871) (lf 3342697)) (node (node (lf 2617548835) (lf 139653278580836) (lf 2617548835) (lf 2617548835)) (node (lf 114912724082885) (lf 7305631313796454940698) (lf 114912724082885) (lf 114912724082885)) (lf 16040943791) (lf 100064618414134)))) (node (node (node (node (lf 548875) (lf 1117009265149542484) (lf 548875) (lf 548875)) (node (lf 1026913085091496068) (lf 8634031089679745056822) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 14966989007) (lf 8191291208715307974694) (lf 14966989007) (lf 14966989007)) (lf 958547)) (node (node (lf 42334217805837) (lf 918817892639277080) (lf 42334217805837) (lf 42334217805837)) (node (lf 1433647) (lf 8855446073854818779212) (lf 1433647) (lf 1433647)) (lf 48934106603545) (lf 3260681)) (node (node (lf 117108257235077) (lf 8412634124301227360296) (lf 117108257235077) (lf 117108257235077)) (node (lf 32439015923739) (lf 7231754255613330292744) (lf 32439015923739) (lf 32439015923739)) (lf 53332690018385) (lf 3211591)) (node (node (lf 18143888236565) (lf 16107044922) (lf 18143888236565) (lf 18143888236565)) (node (lf 4899528773) (lf 7674521155976508391444) (lf 4899528773) (lf 4899528773)) (lf 1621361843262521384) (lf 3441021))) (node (node (node (lf 1597603) (lf 1144037459715145824) (lf 1597603) (lf 1597603)) (node (lf 12282355879) (lf 136347495497786) (lf 12282355879) (lf 12282355879)) (node (lf 101553901350691461298487312) (lf 8191327260602071187536) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 958549)) (node (node (lf 1433745) (lf 14630469660) (lf 1433745) (lf 1433745)) (node (lf 12819226795) (lf 9150666041026793046100) (lf 12819226795) (lf 12819226795)) (lf 66526426767385) (lf 3277083)) (node (node (lf 100615985504407) (lf 13690830892) (lf 100615985504407) (lf 100615985504407)) (node (lf 140200551833759) (lf 7674728314962298044424) (lf 140200551833759) (lf 140200551833759)) (lf 123709555343520) (lf 3244369)) (node (node (lf 4228112407) (lf 139651667968076) (lf 4228112407) (lf 4228112407)) (node (lf 5973286921) (lf 7969759133148945661972) (lf 5973286921) (lf 5973286921)) (lf 7584194667) (lf 1138716))) (node (node (node (lf 13221666949) (lf 819738698689380376) (lf 13221666949) (lf 13221666949)) (node (lf 2751766537) (lf 1080976068271767624) (lf 2751766537) (lf 2751766537)) (lf 5839167571) (lf 991321)) (node (node (lf 3288604689) (lf 1117015860944044060) (lf 3288604689) (lf 3288604689)) (node (lf 132503030800529) (lf 9150666053121420951658) (lf 132503030800529) (lf 132503030800529)) (lf 122610245066955) (lf 3309863)) (node (node (lf 1677893641) (lf 954875276826345516) (lf 1677893641) (lf 1677893641)) (node (lf 14161600707) (lf 7231790286609372577804) (lf 14161600707) (lf 14161600707)) (lf 6778560549) (lf 3539291)) (node (node (lf 53328528777233) (lf 128657491050586) (lf 53328528777233) (lf 53328528777233)) (node (lf 8634058123378647646346) (lf 7969759134248457289750) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 13503521126143666798638) (lf 14630838362))) (node (node (node (lf 92919001325701) (lf 7527091320773662916632) (lf 92919001325701) (lf 92919001325701)) (node (lf 1400875) (lf 1080983764853276744) (lf 1400875) (lf 1400875)) (lf 118761551708308) (lf 140204310388959)) (node (node (lf 1812111379) (lf 139649252048936) (lf 1812111379) (lf 1812111379)) (node (lf 135802505322663) (lf 792718204664676378) (lf 135802505322663) (lf 135802505322663)) (lf 105785658228184424395685918) (lf 3277113)) (node (node (lf 972865490711134356) (lf 112162400469046) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 125908377182341) (lf 7305604284502109274124) (lf 125908377182341) (lf 125908377182341)) (lf 130857051930790) (lf 3260783)) (node (node (lf 11476967587) (lf 136355548954736) (lf 11476967587) (lf 11476967587)) (node (lf 114362968260748) (lf 7969732114849716273178) (lf 114362968260748) (lf 114362968260748)) (lf 17114718383) (lf 1026920779927552054)))) (node (node (node (node (lf 1106053) (lf 128652189450326) (lf 1106053) (lf 1106053)) (node (lf 1368103) (lf 9150566945342316298294) (lf 1368103) (lf 1368103)) (node (lf 16040714443) (lf 8191291210914331230250) (lf 16040714443) (lf 16040714443)) (lf 811059)) (node (node (lf 112159649513604) (lf 1008889885857857560) (lf 112159649513604) (lf 112159649513604)) (node (lf 7449485359) (lf 9150611993433217990732) (lf 7449485359) (lf 7449485359)) (lf 66526426882121) (lf 3211535)) (node (node (lf 116558232961156) (lf 9371900844932887904296) (lf 116558232961156) (lf 116558232961156)) (node (lf 1564735) (lf 5682263782215928414216) (lf 1564735) (lf 1564735)) (lf 1585320401457315920) (lf 3342663)) (node (node (lf 1279039888305635348) (lf 14227767368) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 44535120453641) (lf 6272586620770541846548) (lf 44535120453641) (lf 44535120453641)) (lf 109412288176133265261609034) (lf 3359103))) (node (node (node (lf 1409359877) (lf 1144042957541720170) (lf 1409359877) (lf 1409359877)) (node (lf 2751782949) (lf 1117012562409111610) (lf 2751782949) (lf 2751782949)) (lf 132506252353743) (lf 8121147447)) (node (node (lf 1695883) (lf 16643981340) (lf 1695883) (lf 1695883)) (node (lf 16040583343) (lf 1117015860944044118) (lf 16040583343) (lf 16040583343)) (lf 136904298930329) (lf 3490077)) (node (node (lf 819738705199775878) (lf 15704342572) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 12819243169) (lf 7674755336560062316552) (lf 12819243169) (lf 12819243169)) (lf 15369789635) (lf 3424597)) (node (node (lf 10805829783) (lf 131955623329876) (lf 10805829783) (lf 10805829783)) (node (lf 99740291179273090748661770) (lf 8191246162823429537812) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 7584194661) (lf 1080956277062172679))) (node (node (node (lf 319495) (lf 10201022488) (lf 319495) (lf 319495)) (node (lf 401449) (lf 1008922871206674504) (lf 401449) (lf 401449)) (lf 14295916739) (lf 2040024)) (node (node (lf 10805715085) (lf 954855485616783400) (lf 10805715085) (lf 10805715085)) (node (lf 12282388643) (lf 999873891919446024) (lf 12282388643) (lf 12282388643)) (lf 122060489244874) (lf 3244331)) (node (node (lf 88520954929301) (lf 1117004865827602476) (lf 88520954929301) (lf 88520954929301)) (node (lf 46734412161093) (lf 7969660049559096819724) (lf 46734412161093) (lf 46734412161093)) (lf 125909249589412) (lf 3408225)) (node (node (lf 123705863954585) (lf 125359358771296) (lf 123705863954585) (lf 123705863954585)) (node (lf 44535388921869) (lf 7674737329858134196246) (lf 44535388921869) (lf 44535388921869)) (lf 140203907735787) (lf 15301959780))) (node (node (node (lf 756683911430455428) (lf 8412535036313332006936) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 90068884532267569981440010) (lf 1053965465221333064) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 52232775721031) (lf 140204243271870)) (node (node (lf 10403094675) (lf 954855485616898088) (lf 10403094675) (lf 10403094675)) (node (lf 1107989974220161190) (lf 792727000757698602) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 123710025195679) (lf 3473723)) (node (node (lf 1269787) (lf 123157516910646) (lf 1269787) (lf 1269787)) (node (lf 1026937276495052932) (lf 7231844329804901122060) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 8121098341) (lf 3457393)) (node (node (lf 12013854883) (lf 918834384642572342) (lf 12013854883) (lf 12013854883)) (node (lf 5436465227) (lf 8191291202118238208026) (lf 5436465227) (lf 5436465227)) (lf 7584211025) (lf 116557561364552)))) (node (node (node (node (lf 1597573) (lf 139647305891926) (lf 1597573) (lf 1597573)) (node (lf 10846928735012546469894) (lf 9150639002936354357302) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 1712209) (lf 7969885260326791331908) (lf 1712209) (lf 1712209)) (lf 2023635)) (node (node (lf 647185) (lf 92362869375004) (lf 647185) (lf 647185)) (node (lf 4228243495) (lf 9372062994310682837068) (lf 4228243495) (lf 4228243495)) (lf 66526963769429) (lf 3326223)) (node (node (lf 47830836387863) (lf 9150593959243499175976) (lf 47830836387863) (lf 47830836387863)) (node (lf 11732696719070832476190) (lf 5903633718300100444168) (lf 11732696719070832476190) (lf 11732696719070832476190)) (lf 123710025179345) (lf 3260747)) (node (node (lf 1302559) (lf 15301640264) (lf 1302559) (lf 1302559)) (node (lf 5436416069) (lf 7969687075554907602964) (lf 5436416069) (lf 5436416069)) (lf 131407411962027) (lf 3506559))) (node (node (node (lf 9463472261) (lf 83568655302680) (lf 9463472261) (lf 9463472261)) (node (lf 26940786663433) (lf 1117024657037197370) (lf 26940786663433) (lf 26940786663433)) (lf 132506252353681) (lf 17114800375)) (node (node (lf 1433759) (lf 125351037042716) (lf 1433759) (lf 1433759)) (node (lf 11216124826914795126824) (lf 9150593986731289870426) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 136354006204568) (lf 3277089)) (node (node (lf 1677910037) (lf 100060390408236) (lf 1677910037) (lf 1677910037)) (node (lf 4765294659) (lf 5534689831825006821388) (lf 4765294659) (lf 4765294659)) (lf 1859747) (lf 3424599)) (node (node (lf 12819095707) (lf 15033172054) (lf 12819095707) (lf 12819095707)) (node (lf 129206509478091) (lf 8191327227616722354196) (lf 129206509478091) (lf 129206509478091)) (lf 7315693613) (lf 12214951990))) (node (node (node (lf 1368199) (lf 119856968712216) (lf 1368199) (lf 1368199)) (node (lf 92919941079177) (lf 1117009263874179144) (lf 92919941079177) (lf 92919941079177)) (lf 1744981) (lf 1007675)) (node (node (lf 11879456905) (lf 11274879016) (lf 11879456905) (lf 11879456905)) (node (lf 4228309031) (lf 720652914045222924) (lf 4228309031) (lf 4228309031)) (lf 1826911) (lf 3178801)) (node (node (lf 119307817394327) (lf 1080987063388209196) (lf 119307817394327) (lf 119307817394327)) (node (lf 97926681079912863791333380) (lf 6272568601973985820684) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16040878247) (lf 3457381)) (node (node (lf 15100813465) (lf 139653010145376) (lf 15100813465) (lf 15100813465)) (node (lf 12249124497688531386436) (lf 8191291199919214952470) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 16175194319) (lf 16107266160))) (node (node (node (lf 221195) (lf 9371765728147973521432) (lf 221195) (lf 221195)) (node (lf 128654337392778) (lf 1144039658134208584) (lf 128654337392778) (lf 128654337392778)) (lf 52232641372183) (lf 3187075)) (node (node (lf 12013723795) (lf 954855485617012776) (lf 12013723795) (lf 12013723795)) (node (lf 3691323417) (lf 936857581996605510) (lf 3691323417) (lf 3691323417)) (lf 140202699612319) (lf 3244351)) (node (node (lf 85232590831888008332066826) (lf 136351656640566) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12027628456416746422278) (lf 8191120057635816423436) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 6778593321) (lf 3506547)) (node (node (lf 1351717) (lf 1053942375476953142) (lf 1351717) (lf 1351717)) (node (lf 5302214727) (lf 8191102056431446442020) (lf 5302214727) (lf 5302214727)) (lf 7583965233) (lf 136348770959432))))) (node (node (node (node (node (lf 548869) (lf 1008922874092453972) (lf 548869) (lf 548869)) (node (lf 125905424130181) (lf 954863182332723254) (lf 125905424130181) (lf 125905424130181)) (node (lf 7449862223) (lf 8191147093527231856678) (lf 7449862223) (lf 7449862223)) (lf 132507124760752)) (node (node (lf 1400971) (lf 1026904284635660312) (lf 1400971) (lf 1400971)) (node (lf 11068532859376786292772) (lf 8634031101774372962380) (lf 11068532859376786292772) (lf 11068532859376786292772)) (lf 53332287348821) (lf 3178761)) (node (node (lf 1220629) (lf 1144006672785145896) (lf 1220629) (lf 1220629)) (node (lf 1405189058061467672) (lf 5460866824533992112136) (lf 1405189058061467672) (lf 1405189058061467672)) (lf 1144037465621381278) (lf 3547567)) (node (node (lf 119857371897994) (lf 15033172026) (lf 119857371897994) (lf 119857371897994)) (node (lf 113263053914246) (lf 8191327223218675843084) (lf 113263053914246) (lf 113263053914246)) (lf 1621361844068057160) (lf 3375485))) (node (node (node (lf 1597579) (lf 1144034161180262490) (lf 1597579) (lf 1597579)) (node (lf 11745435815) (lf 119852807815226) (lf 11745435815) (lf 11745435815)) (node (lf 62128917192777) (lf 7969930297422576746566) (lf 62128917192777) (lf 62128917192777)) (lf 135255098540210)) (node (node (lf 1187979) (lf 589852) (lf 1187979) (lf 1187979)) (node (lf 12819243183) (lf 9150593983432754987092) (lf 12819243183) (lf 12819243183)) (lf 66526963769417) (lf 3293463)) (node (node (lf 84023517546408279848181766) (lf 12214255660) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 17114325175) (lf 8191102041038283653128) (lf 17114325175) (lf 17114325175)) (lf 123709958062240) (lf 3490125)) (node (node (lf 2080595991) (lf 128656551526476) (lf 2080595991) (lf 2080595991)) (node (lf 5973352521) (lf 7969714097152671875092) (lf 5973352521) (lf 5973352521)) (lf 130857655943338) (lf 1116976279532273688))) (node (node (node (lf 11074117765) (lf 8412471985918548705304) (lf 11074117765) (lf 11074117765)) (node (lf 3288670245) (lf 1008918473160097864) (lf 3288670245) (lf 3288670245)) (lf 1080987069898670224) (lf 2023607)) (node (node (lf 2214731785) (lf 1117012562409111580) (lf 2214731785) (lf 2214731785)) (node (lf 16174686383) (lf 8855491123045232099428) (lf 16174686383) (lf 16174686383)) (lf 12765696389844703002698) (lf 3211559)) (node (node (lf 48929945346057) (lf 128649974579244) (lf 48929945346057) (lf 48929945346057)) (node (lf 14161584323) (lf 6272559594774731063308) (lf 14161584323) (lf 14161584323)) (lf 6778806341) (lf 3440987)) (node (node (lf 1318945) (lf 17046683734) (lf 1318945) (lf 1318945)) (node (lf 8043708269824413548682) (lf 6272613643467817746454) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 69826572574767) (lf 14228185172))) (node (node (node (lf 79791760605864921497911300) (lf 136349643374616) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 92919873962120) (lf 1008926169741606984) (lf 92919873962120) (lf 92919873962120)) (lf 117112149942421) (lf 14093884496544902529118)) (node (node (lf 7674638256168252833928) (lf 128654135607336) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 105015642841239) (lf 972858891627593748) (lf 105015642841239) (lf 105015642841239)) (lf 69825364451415) (lf 3326257)) (node (node (lf 119307817394313) (lf 1117024657037197356) (lf 119307817394313) (lf 119307817394313)) (node (lf 125908377247941) (lf 6051225687487578062860) (lf 125908377247941) (lf 125908377247941)) (lf 16577519783) (lf 3359083)) (node (node (lf 2885984291) (lf 131957099724906) (lf 2885984291) (lf 2885984291)) (node (lf 114912724082829) (lf 7674566195271317061658) (lf 114912724082829) (lf 114912724082829)) (lf 140203773485263) (lf 954863185889493046)))) (node (node (node (node (lf 286739) (lf 1144030862913814612) (lf 286739) (lf 286739)) (node (lf 1026913085091496068) (lf 9150539923744552026166) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 16040730831) (lf 8191327237512327004198) (lf 16040730831) (lf 16040730831)) (lf 958515)) (node (node (lf 79174300680324) (lf 9150503878454858579992) (lf 79174300680324) (lf 79174300680324)) (node (lf 3288719403) (lf 9150593979034708475980) (lf 3288719403) (lf 3288719403)) (lf 53332287348809) (lf 3293449)) (node (node (lf 83572884127876) (lf 9150503887250951602216) (lf 83572884127876) (lf 83572884127876)) (node (lf 11585104751532957909034) (lf 7453115184498247565320) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 53332690018337) (lf 3227975)) (node (node (lf 18143888236557) (lf 16643981370) (lf 18143888236557) (lf 18143888236557)) (node (lf 40136939708425) (lf 7969669061156398088212) (lf 40136939708425) (lf 40136939708425)) (lf 1621361844067827752) (lf 3473789))) (node (node (node (lf 7158066364012550996100) (lf 1053967666459263076) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 6715398561535624495238) (lf 1117004865827602490) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 101553901350691461298454544) (lf 2023543)) (node (node (lf 1695889) (lf 15301640220) (lf 1695889) (lf 1695889)) (node (lf 16040452267) (lf 1026940568519524438) (lf 16040452267) (lf 16040452267)) (lf 103972048137830297584074776) (lf 3293467)) (node (node (lf 100615985488019) (lf 14630469676) (lf 100615985488019) (lf 100615985488019)) (node (lf 1144019320927797406) (lf 7969876220142187741192) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 7181475939) (lf 3293521)) (node (node (lf 6375596055) (lf 14227783764) (lf 6375596055) (lf 6375596055)) (node (lf 1663051) (lf 7969786154746709934100) (lf 1663051) (lf 1663051)) (lf 7315742821) (lf 128652189450268))) (node (node (node (lf 13221798021) (lf 83568655433752) (lf 13221798021) (lf 13221798021)) (node (lf 335909) (lf 1117004865827602504) (lf 335909) (lf 335909)) (lf 6107603027) (lf 2040054)) (node (node (lf 5436088337) (lf 1117021358502264860) (lf 5436088337) (lf 5436088337)) (node (lf 16174686353) (lf 9372026982006338224234) (lf 16174686353) (lf 16174686353)) (lf 122610245066907) (lf 3326247)) (node (node (lf 2214797321) (lf 1026932871938015276) (lf 2214797321) (lf 2214797321)) (node (lf 15235342531) (lf 7305577262904345001996) (lf 15235342531) (lf 15235342531)) (lf 107598678076771388835266596) (lf 3277151)) (node (node (lf 10625473221738958618640) (lf 131956025983066) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 8634058124478159274122) (lf 8191210135125922136086) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 13503584177088541343790) (lf 14630871130))) (node (node (node (lf 92919001391241) (lf 7822239225953552613400) (lf 92919001391241) (lf 92919001391241)) (node (lf 58827831877675) (lf 1117012562409111624) (lf 58827831877675) (lf 58827831877675)) (lf 972894631594852500) (lf 140204310388927)) (node (node (lf 1812127763) (lf 819747495990444072) (lf 1812127763) (lf 1812127763)) (node (lf 135802505322647) (lf 936833392740794394) (lf 135802505322647) (lf 135802505322647)) (lf 105785658223678075989245982) (lf 3309881)) (node (node (lf 972861642219094152) (lf 116560447045686) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1026937276964839618) (lf 7674539165976971395084) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 135255098441894) (lf 3285391)) (node (node (lf 12013838499) (lf 139654083887216) (lf 12013838499) (lf 12013838499)) (node (lf 112713499443340) (lf 6272640667264605274138) (lf 112713499443340) (lf 112713499443340)) (lf 9372026984762365821102) (lf 1053942377691824182)))) (node (node (node (node (lf 1138821) (lf 136348502523990) (lf 1138821) (lf 1138821)) (node (lf 88858040197222780681601030) (lf 9150593966940080570422) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14966972615) (lf 7969876249829001691198) (lf 14966972615) (lf 14966972615)) (lf 679987)) (node (node (lf 139275) (lf 1116976278525362200) (lf 139275) (lf 139275)) (node (lf 3154468903) (lf 8855491109851092566092) (lf 3154468903) (lf 3154468903)) (lf 48934106505241) (lf 3244303)) (node (node (lf 116558434312324) (lf 1116985074618384424) (lf 116558434312324) (lf 116558434312324)) (node (lf 69823216705591) (lf 5903624711100845686792) (lf 69823216705591) (lf 69823216705591)) (lf 1585320401457315872) (lf 3162443)) (node (node (lf 1279039888305635340) (lf 704584) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 5973286983) (lf 7231817312605183361044) (lf 5973286983) (lf 5973286983)) (lf 109412288176133265261609002) (lf 3383707))) (node (node (node (lf 2483101701) (lf 1117024658312331376) (lf 2483101701) (lf 2483101701)) (node (lf 22542605918217) (lf 1144039658134208570) (lf 22542605918217) (lf 22542605918217)) (lf 132506252353741) (lf 8523800663)) (node (node (lf 1302663) (lf 17046683676) (lf 1302663) (lf 1302663)) (node (lf 1450033) (lf 1117021358502264918) (lf 1450033) (lf 1450033)) (lf 136354476007636) (lf 3522845)) (node (node (lf 819742003801809030) (lf 16107044908) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 1450145) (lf 7969930263337716285448) (lf 1450145) (lf 1450145)) (lf 15369789603) (lf 3473749)) (node (node (lf 12819112095) (lf 136353669906516) (lf 12819112095) (lf 12819112095)) (node (lf 99740291233317385855918090) (lf 7674755343157132083220) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 7584194637) (lf 1080956277062172683))) (node (node (node (lf 581639) (lf 10201137176) (lf 581639) (lf 581639)) (node (lf 3288670217) (lf 1026937269984591944) (lf 3288670217) (lf 3288670217)) (lf 14295916691) (lf 1040507)) (node (node (lf 11879456909) (lf 92364748455976) (lf 11879456909) (lf 11879456909)) (node (lf 12282388627) (lf 666609718516678668) (lf 12282388627) (lf 12282388627)) (lf 122060489244826) (lf 3260715)) (node (node (lf 84122774184073) (lf 1053958868151468076) (lf 84122774184073) (lf 84122774184073)) (node (lf 55530505183301) (lf 8191020978444014092300) (lf 55530505183301) (lf 55530505183301)) (lf 125909249589412) (lf 3440993)) (node (node (lf 15100813471) (lf 128657893703776) (lf 15100813471) (lf 15100813471)) (node (lf 59928551710789) (lf 8191246163922941165590) (lf 59928551710789) (lf 59928551710789)) (lf 132507192090831) (lf 15704580202))) (node (node (node (lf 756688309476966532) (lf 8633895965198249279512) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 95668988559498) (lf 1117015860944044104) (lf 95668988559498) (lf 95668988559498)) (lf 52232775720983) (lf 140204243140798)) (node (node (lf 12013707411) (lf 1053934678895444008) (lf 12013707411) (lf 12013707411)) (node (lf 1107989974220161174) (lf 891806192560029738) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 140202833862863) (lf 3506491)) (node (node (lf 50031738724379) (lf 125356540198966) (lf 50031738724379) (lf 50031738724379)) (node (lf 1026937276964839556) (lf 7305631306099873546252) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 7584129097) (lf 3482023)) (node (node (lf 12013887651) (lf 954863182198407222) (lf 12013887651) (lf 12013887651)) (node (lf 5436465223) (lf 8191327230915257237530) (lf 5436465223) (lf 5436465223)) (lf 7584210993) (lf 119856096297032)))) (node (node (node (node (lf 1204359) (lf 1026940571136852058) (lf 1204359) (lf 1204359)) (node (lf 10846928735012479320070) (lf 9372062982216054931510) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 53331750412361) (lf 7969930296323065118788) (lf 53331750412361) (lf 53331750412361)) (lf 2023603)) (node (node (lf 385055) (lf 92364748423196) (lf 385055) (lf 385055)) (node (lf 7449468967) (lf 1008922871206690900) (lf 7449468967) (lf 7449468967)) (lf 53332287332377) (lf 3162391)) (node (node (lf 47832447000599) (lf 9150611973642008690728) (lf 47832447000599) (lf 47832447000599)) (node (lf 11732696719070564040734) (lf 7674521149379438624776) (lf 11732696719070564040734) (lf 11732696719070564040734)) (lf 123710025179297) (lf 3342667)) (node (node (lf 2214846491) (lf 15704342600) (lf 2214846491) (lf 2214846491)) (node (lf 44535120437257) (lf 6051252713483388846100) (lf 44535120437257) (lf 44535120437257)) (lf 131407411765419) (lf 3539327))) (node (node (node (lf 10000343173) (lf 1116976278524887064) (lf 10000343173) (lf 10000343173)) (node (lf 3288670247) (lf 1144050653250650170) (lf 3288670247) (lf 3288670247)) (lf 1080987069898670284) (lf 2040055)) (node (node (lf 1695903) (lf 136347495497756) (lf 1695903) (lf 1695903)) (node (lf 91882494582086001678942224) (lf 9150612001129799385178) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 136354476007576) (lf 3293473)) (node (node (lf 18143619768329) (lf 112155286896684) (lf 18143619768329) (lf 18143619768329)) (node (lf 5033730115) (lf 5682263784414951669772) (lf 5033730115) (lf 5033730115)) (lf 15772442819) (lf 3490135)) (node (node (lf 14966579355) (lf 15301640278) (lf 14966579355) (lf 14966579355)) (node (lf 120410282221763) (lf 6051225692985136201750) (lf 120410282221763) (lf 120410282221763)) (lf 7315497005) (lf 1105978))) (node (node (node (lf 1630343) (lf 123155503644696) (lf 1630343) (lf 1630343)) (node (lf 97318121824393) (lf 119852807929928) (lf 97318121824393) (lf 97318121824393)) (lf 12544308436063486623812) (lf 958573)) (node (node (lf 14026940553) (lf 11274993704) (lf 14026940553) (lf 14026940553)) (node (lf 4228309015) (lf 936825696159399948) (lf 4228309015) (lf 4228309015)) (lf 53332690034775) (lf 3211569)) (node (node (lf 119307280507017) (lf 1053967664244621356) (lf 119307280507017) (lf 119307280507017)) (node (lf 97926681115941660810297348) (lf 7231799293808627335180) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 15235342503) (lf 3178857)) (node (node (lf 15100813457) (lf 128658162139236) (lf 15100813457) (lf 15100813457)) (node (lf 12249124497688531386380) (lf 8191327228716233981974) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 16175194287) (lf 16644104312))) (node (node (node (lf 352267) (lf 918817891968155672) (lf 352267) (lf 352267)) (node (lf 26941055131685) (lf 1080992560946430024) (lf 26941055131685) (lf 26941055131685)) (lf 65426780905495) (lf 3252619)) (node (node (lf 14161207443) (lf 1008898681950765096) (lf 14161207443) (lf 14161207443)) (node (lf 8120623145) (lf 936859781019861066) (lf 8120623145) (lf 8120623145)) (lf 1144037465621479630) (lf 3277119)) (node (node (lf 85232590957989897410068490) (lf 139650191573046) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12027664485213765386246) (lf 7674737324360576057356) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 8121098313) (lf 3252619)) (node (node (lf 55528357437477) (lf 1116992771199664182) (lf 55528357437477) (lf 55528357437477)) (node (lf 6375989323) (lf 7969759141945038684196) (lf 6375989323) (lf 6375989323)) (lf 13577312605488510795824) (lf 1026932874555457612))))))
set_option maxRecDepth 524288 in
private def p27454 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b4e67286d29a4b06a402a82e31a4934fe29184469a7706e428f81e0996b08f465a4d2b8baa19e2380c7510e0132d60648d3e8d930a7402a81a91a761b2465a46cd9a561b3265fc2e1197d1b26364877f0df91c7e382871e98f3010463c4d81810a06fc3514d7f805600641ba407580b201d262ac04118a935f60da80c29af7106c6af4d7983d6083261fc087187d31260218c488d33036c03940a58d3202926bbc0e51ae7102c06146a381ca1a5e20680c28d27014405280510d261a5c3c1877f0d0e1a8c0318d73024135d62fc842a9ae708c416d822e9ae301fc6834d6f998e1a1a341c05101021a0c6a94d1f9a3e07426b6c3411a9535ae028814f0482018c002821699b333640524d69852e32d26b3c0e51ac5359638687198f0a1c626b1c0870546030a1e5c0890795336e02880a50d261e0c3438067000a3502277c66509dd31c60528cdb02451c3e05286930d2e1e0c3bf86870e1e0194003837a8e1731c43854d6185d60cba1e7c089079d357e02e82a5018535660d4807d1ab1357620685089ab70b8c65f4d5981de355e1718d069a9303241fe8d489aa70fd402883411aa535560288d53872a0df26a7cd4f01493546395842a9a9f1a5c34580668d3b1a740524d4d80a204fc0914d4b8b260ee26a4c2571a8f0e6c33fc0510cfd351634980a49a87029434987831a09350665b82189a7f051465f4d3d80a208dc01b80629a770c2c18d4d398d161b8269bc13f018e08f41488cbe9a6b14442174d33833a34c265fc05119ce1d443668217001e001465f4ce780a21a3c3538ce699b3336410e4d318cca0c7a37fc76f0dfd330e0528cc303a11b663a886d89a5f016c0e181328e2b1c1438a4d2d8e0234ae3a886ae9a5307b410446958d2a0292693c1eb04113496077812084e30c2c1384d2388a2137c264477580ba1dd2690c7990de71e2c3794d1f99ba1aea68ec059007e037403a4cfb8106035c67d4d1b83ba14b2340c6810e613466152822e80e302ac05b80708eeb0a943ba4d178f321d163c587448d371a6c0524d158e7e1d6c3ce4d1384520bd2335c63709c619aa688c1bd065d343e1698317062134360ad80769a17103c06146c581a61b12657c0ab016232ba662c273014a331436946d18f061b42684c77f0d911a2e3bf868a9a0f014c0528cdb0251341636e82c08de31e5c3784d038da6339415f4d0199660afa620c6190cc231043bc4cff8f2a19aa67ec629193e1e563308c410f2933ee023808e99e31e143694cd999b21b2266ac05519e11b16041803d011d1a0e38a8681814a1a0c34e467d8d8a1b3433e86810d0e1c4c66a4cf98d2e029233fc0a50d261a5c33e867f0d0e1c3c66accd500cd33de052837d0d2e33d63bf870e99e71b343a8871299e307a410c4cef868211f41c14ced828a333a0b0c03f02c133ae0778cd699d3014c0648253028a029434986970cfa19fc34386a319cf018c001812099cb1e1436f4071807e01c2671c08919c310240614cdf99b6029266bccd7014933763bf86a299b71a8c66cc77f0d2d335e34c8c6b02411b9634086e499ab001c1be4cd3810632ba34fc7830d3d33460298037018e04fc667c0631963029465886868d5b1dbc3564cbb99761b12666c1a7024101ce02c807299971e0c3624cc980b201c2355c7850d55331e3c1870a998b1e1434a4cc399621ae20c3c085030d330607981308d4b1a943b786ca997f04840318cbd8d3e32ee3c186868427021c1094c678112319a65cc6810d9932de36680a50d021a6a109c2ad04f5082e105801b042532d60f482169967029436e8cb18f061a4a657c045011d32b605580ad065d32ae02e82b10eeb07ac117407780b201da342c6850ee932a600e802d0411329e0218c4e831702140c54ca58bb619d2651c4270a2932860e58516832b05dc0ca4c9f8c62325264bc6610a32325c3c44c9d8c82194264dc1ef005d326631c866a992f1e2c3aa4c958cae19aa3bdc77b0c311cd63c08734992718f433a4c918c7e193a647c74b0eb61bda3a1c7970e85323626486190e8e1e043bd4c8b8e661cee3cb873a99130b3c16380c2990f18ec2498c85823e120a641c2ad04ed3206155827888930f0c1f4443f887e02bc2244c7f8c5a1224226845e98fb0064015837098f707b413b4c7980b203741308070988f0d2c6234c77811210441a583ce98eb0afc639c6c518e31e0c36e46fb8f061bea637c0af017e07821c3c05f070d058602c80db02c201ca636c71118d71dbc35241f1816a02ec01741ef83de07c43134c6980be10441c34c6788260f3a62ec05901c63172632c6030c120aa45dac41b01852e465de8b9108f22ed2631c1b90a01318606d81b502b6078262fc0db00b231760b3807298b718f43284c598a4210342234c578c7e194262ac05901ba098403a4c538e161e0c3954c47811210441e3450381120d1462344ff8a0602fc27f4c518816111a627c05901be01d2626c1b90a42312e20685049893016406f8072988f0f9420483c6988b102c1c34c43898e19843a18c418f2e1e1a61fc2af04f530f60f982769877198436d87770f1d30e6312861d04520be261bc65b0762132a559c7970f292a9625a8650830b040c0c24aa195422a942458ab29543124424e8aa0986b115422b802e986724dc2d989e69863196c26f8451098d30be2118427151d) (q (ReplayFast.packedGroup 6 0x345e68b84c881ab038c06a8b529bf30fdc1ca8df90701397e3ac878e9cbb021c15680c29cb703ac0778b3e98e3014c6384e59809e00ba72bc28f03ce09fc1394e55880a0df2729c01b00e939462fc82c09c9f06ec07d813899bf068466f8126896b12d432a4487889a121c2304e4d8a2e392e3ac879c822f190432740f581ea060a089c1170032044a724c5c30cd1391e229846a86ef0abc63d436f86de00741bb4e45868a0dc2721c45308d9390622984709c7f17043334e3d85961812144cc3b051138ee3c687690b310d1e31085530aa2013c1a383709c730b2c3044e378786136a71ac3670aad38ce21b852c9c631184717c7390f1d38b629985a29c570f0c26a4e298d6a1e3a713c7550a29389629b802e9c471094710c5b707bd387e29b8535005d387622984d49c3706f40c14e19837a362270bc7690f19385608081829c270ab463d4e118a66154a707c7250e9101ee040807b084a0f7a706c40d087a030a705c52f0b3134461568d109c1301543898cf5197233e4703c00b0431381604084010eb5380e00c820886430c2c1904e0187960f3c1a283f09bff095c6fec341073637ee1be8df99ade019a6fbc1b901c61a5a636c05308fa1e1463681289beb00e40648257074a019a6f9c5390b4537c601c838f06fa37be6b780649bdb00f40484deb81f6361a267c1bb01f6060a0c2c4cf030937a62fa85cc9bcf0b7c0904de5835a0b8c0904de3874e19342c74d898306061c08184d49a0709fc0f38d028ac311dc09445418a8236222adc55b0ac2189a6f0c2e306350d3e1a7834d0c4d377e65d82189a4b0b8c69286a5042d37761208d689bb735ac1b84dd9804604e26ebc3431889334e06b8cd29bab016c0e080c29ba71a44398842e9ba314cc2a84dcf8baa169a6bec05b1af905ee18581a902f5373615381c50d452ed60e28bb49b9714e42d44dc981ba01ca6e3c0f30271371602783709b17070402d8d8a9b8700ac1c34dc1808201d26dfcd6b06e936f60e081329b7700640394db99b520c3a6dbc21900260df26dac4171b4d36ce17782e70c4d36c614885f70b992ed615a8bb49b5f14cc2d44dad882e0e1a6cccd991ad136ae1708ccc9b531bc43c34da786860e1a6d1c75b0d3a1a1c38a8da29b4b367c3474da380ce001c1bd4c75852217dc63a821886bf086436386cf0e121c543b2835f06fe122c2c64da188fa04a26a8c75b1aa1367e37282c0861b0c3462041ef83de08426cec33d06f9366e07981309b331b2c37683049a070a3c68182729b2f16d43b54d959a121cb26c9c2e11ad21a946664d9181a601d26bbc14d00c535b602086989ad70d241a386269ab3018c65e8ccc9aab1e543334d4d8f1e352e3ac85149a93038c2204d4585b608726a0c04100e534de09f8ccc85f7036404742f385e6187c17d4d35843a33cc1be4d0f8c9a0c1a349c05d0d2533fe02a8d4099b3015466c4cfd8cae33fa677c0c71ad533460408d488d070ff4341467d80ae19f264cc1a119a109c603f82708f2f0fe469a479385260b023c8c0811a951e2e0408d6c89df101c2774789853a35623c2c3ff19dd1e0e32b8cfc8f03017c6bb477f834235323bdc1a11a6d1de61fb8d548eef197468747738cae3262033c05100cd018e028806280d30144034406580a20192035c05100d5166632c85988b2f19642cb45958cb21652263c65b098d153e315854e82f701f40bd421780aa085a139c07f04e505f603e817c82ff01f40bf437f80ae0dfa1bec05706f90ed604083b486f7015c1bd438380ae0e0a1c0c0570701086e02a821a843f015410f421980aa086210ec055043904a602981288247014c091412580a60492093c053024d04860298120876702041d943b781020eda231c62d08c51186316846084eb01fc13a43b981020ee2333c6570ccd0c3e32e830e8997196c26544c98cb61322189c65d06250c4632e831088bf18b422f46698cae19a23b8c7810ef51cf63c0873c8ed71e2c3c447238f161c8a358c78b0d611d863bf87608dd71dfc375475b8f06351238bc7830ed51c1e3c187168df31c1c37c46b78e0e1ada3acc75b0eb11d2e3ad874a8e7f1d6c39f47398eb61ce2393c75b0e4d1ad63ad86b48ed31ddc3b447258eee1c923aec7770eb91dbe3cb87788ecf1e5c3b347058e0a1dca3b2c7050ec91cc638287308ea31d443b847638ea21d8a377c7510ddd1d3e3b7874e8e831dbc3a046ed8ede1bb235ec76f0d791c263c287088d871e1436146618f2619823c7c7910cc11e263c486608f0f1e1c330478d8f1e19823bec78d0cc118663be86188ef31de430c431b861606a414c831a9ad301546b44ccd81de014c6664d1980ba3462691c65b1a4519ae32b866a9903021c6404c83810e320a63dc08718f5311602f8c4498a3037c6284c5981c631621e3c089078d02560418094845f017411743c981120f221e6c089079909de043827684f3021c13c427b810e09ea61ec087187909f6043827c8263016c098413780b604da09cc05b027101e602c80788123020c04840938106024a09ac05b026904ce02d8132830b02140c24183810a060a0c4c085031131a61a58c689b1f010c62f4d8d807a034c0394d8b856a342a660c1b500b605546604d898a7e00ba36dc7770db5023e041808e9b0f016c0da815b026136161498d83819a0aea672c2dd0d91) (ReplayFast.packedGroup 6 0x124c24c8aa69d7300741c3423383ca08ca72fce5f0a353ade268818a9d6b06840668c709d67064c0c68b709d6306bc757c47d02453ab61f285031c860dc2755c3a50756306a754c0b7003e060a753c5510c4211c274fc3931d3d3a9600f8015022a12c40874ea385c61dea340c5310aa110b6340842c9d4307a467f4cd5852e335259ac011070508ce1198bd296232cd41ec8b109d3f0e345964e718a62154a5f2c7190d8d15c614e8d5a8adb15c430d856c96ef068459e4b6d96da2f940c88b7696db064c0c68b6c9bb31a7c0904b258c62199a58bc3c30b452c563218dd89617069c7384b0996122c5c583818f16292c265848b0b03222c92584c193031a2c226fdc013000a37ea748c05b00b23a4274ec05f00b60164599814517ad3a6e226845e9be30cf46f84e9980be016c02c8b3b164611e45994e9197123a440a58b1382822c4a748c05b1712016458ecb1d027a2c5a5c4c14f029a05145c44e7f843e1a940944e45865e0ce26efcc951a97352c3ce4dd980be01742ed85708c7b18f43274dcb8a6215ba6b0c05d00b60c9c179420383ca1c343618202997f006c1174ca58d1a1c441ca837b000e0192646c59f0b4215a2604c23b05812f4e1488cfe979f051465f467d8cfa08625e6c15f02650e2e19e838b06f52f1e0f28bc3853e08625e0c04300ed2efe1588d609717191433a4b5f84aa0b025adc4c502fd2bae0d380ef025120d602981af0d3520ce0d680eb027a379a417c297043d20a60268372903b077c40e4823882a166c1a883c88b2b1e343b4859490431bdc3a584c8903f38041f6481d887214a240ac05b0266008c06148138cb60b4c0bb8c8c901f176c405c6430ce5202632283270ced201e0db8e5c86ef14cc6d783770b4520162a98551009e3912400c5bf011a1ffe3c6872507c51fbe02480948fdb12cc32847c19bbe019a140c7c105021fae64887e08fd3190c65247e78c5a1f4e16987cf862e07e22ccc5b10b311f263e48b6307a62d7a3e4c3d507b22f4a3decbcf05c230223dcc4b30ca91eb62128d4c8edf397c28b42818f7a37643dc876f1d121eb414087ce8f5f07740b6428185a618a432e80b30106009404281770fa6198457586f90f920c44140828305ba0b7c5e08bbf0f5e2f0a3e9c45d0112020c2df85bd0ffe39fc1f7836710111ebe12d822e8edf1ee43b78dd90f5a18a43d787d3100e09bc2d982d303f22bac18b8177101e3a0440247d384de16cc16986290106008c00b808703f22bac3e982df16ba063c0c88bc71716077408847d38c5202c40538083010e204c2458bcc8f5f1dbc3e987b91bb21eb4314865d0112020c04287b30fce20042df808d0cc21be43e487af1d02136441a87ef0fe91f9e74688330aea3a4441747c985a62d6c16f83108f6702240438dca8c33186439c845e8edf1eb43dc86290cba1ecc3b787ed0fce1e1c74487430fd605dc69187e88edf1ecc3b787c88feb13743c1476f9bb21ee43d986290cba1fd42de86610df20b4c744876f062205dc3e7476f9d1237643dc87b30ede1fd418a880b02ee2052405c3151d1237643dc87b30ede1fd440588159052142c05a80b10a0234ac2ba882290170c5c18a8e891bb21ee43d9876f0c5219743fa85bd0f0e1d0c28580b5016202240438d23103a140433b861b0b511dbe314865d0fea16f43c3874305a618d4285876f1d12202c41087af1a462052405c65d0b7a1e1c3b382d3016a02c4137852f03f22bac2cb831502ee170441485010cf11dbe32e85bd0f0e0224042880b04de14bc575876f02ee112c26d88048feb142c31480b1014e020c0438e7f103e202c5e684a70fe9207e74487d905a6142c31480b1014e020c04385b304de2f3457584a702ee1fda404c809105e3a242d9826f103e05dc5754e7f8112021c6d787d48f671ee46ec8e7f1bb212743d94bcd8cba16cc6d48bcc8f67142c314865d0162029c04180870f7a1f543d985bd0cc21be45e687d90aea1f7474bc2cb1d2b174c3024e938b820c5433a4e7f893a18a432e8e7f0cc21be43de80870a1618a405880a701063a445e6c2d304de07e418982df16ba2f340c78191178e2e2c0b181e09d2302240438daf0fb139fe04480871b5e39fa747cb9f031e2d0a746c089010610dc1f64e818112021427984d88f5f3a043d747ff8112021c2d985bd0ffd3a2e1d884c688c3113c2304e89811202147444c8b8c76047c24681090906322c23045998a5e09bc1d885989d13114c26d4e8789ba1322575c65d010e02141898aeb1b513a163b486f49d071da42cb47ef8fde0c5c41a482990520c5c3f54dfd87fa37f270bce170b2d1e563ca86688fff20046d787fe9d0305dc4104e7f8f7216cc3ec4dcf8112021c6e741f98cba07e2418c8310b6a16bc4194831905e16b441847b38f7a0bfc3d94e7d8b6e1e3a3f6c089010e16cc2de87ef1b5e1fb25b7c193031a2dba73dce2f08bd37660588dd896f706445bd4db9997a0482484c91112120d5c47e41f98b6609bc6dc41f783ee07e43134e7980fe0a3c34d4e778a0e02ac2224d6587fa0d041c18d65077139d628f85069ce710041a083829ce303bc6384e6f81020ffc3ad4e6d853a06c467c4e6b81c239a60db80c29ccf03840dc80c29ccb0a8c63d4e6381b60104664454f8a5e153a730c3d507a62d326f7cdef06f5051e5aa81471679))) (q (q (ReplayFast.packedGroup 6 0x2a8a7dec4390862030a7a7cf4f12ed3eee083846c9f730c0442b4fb78aee268a7c0c6591f013b2629d8ec89f6b0d842384d159a2a120a30bc61709911b0639886c09e4f3c9c4764fb3860221927d8c5db101e18146e6860292bf11444af84c89c1f383c1ee4faf8c6e11442738d1719293eb626e8cfc9c9b393464a4e5f884a397a7d5c52f0b2d3a0e3c6852f1d05257e7bb8482929f253c4af4fa98aa2013c1044fa7815e141a7d2c0bf08813e8e07f813498831d543cc8c409c4f389c26343cb88260f2a7d0c74309913e7e25c8654988318dc2718c409f3b1d8c2c64ad18cae19645684f9b88260f2263fc35518fd30c626e8c309f2f0bfc4704f958f0e2acc5924f898a621552543c3dd0e6f1c9439b495789ba203a4a6c94d0b7e16c44ab494d950e16cc4a64f439e863e2449a4f15803600b41b84ef9840e156275dc6390cd12a7e209850694ab295477c8f151f29225652a8ef9112a224c75d8aa294ab29547cd8f9694ab2a7c553849514a93e6e24584a114c13e661c3856c9f2f29dc2448ab49f2b2a8c2478a5c9f27109421389929f23196c32c89cc9f1f3e3c4e984df138d3e3e27184e11375221644a88849f1b071c787c2b706711606787857f0b022372787c8e90b0a26824f3cf0f13cd3e2e4cd857f13b13e262df89a6912b12ac24884a7110522164428499095a2982442c885092a22527c3c0af0a013e1621187fe9f070a8c13c4f818f0e1d0c61b4f7f86ce3df61a283c89863170c592495389be389c618495192a216c42d985ad12a533ae0298cea92cb25942d885b312a925964b285bf15313dee27184911a962c92689c6471a253de620784469ec715bc2b58f3388320e1a570c4511e652a5e32d8f6292c72b84400495192a22a5c2df8962879b0d141e649518b6e16e44a84f778e7a1d1a563cac70aea15fc53c4ac7958e15e453f4aaf89c22aba7bac6470a7a189a7b9c4e709c22ad27b7c6210c3a3dba7b8c4210a293dbe11585729edb0e9c1d08397183520a622988289ed714dc1028552905311ac721834510513b2e3238eca9ed312142364f6788a6013c02584709ecb16f43b54f4f86022182620c6671e9e14522a3c54718813d8e2278e7a9ec311f45ab4f5f8ec61c4a7aec01b1a313d6e27186669eb3187433b4e258b5e16cc49947398ab2154c1b58e2488bf1d6439f87390c6e1134271845e9eaf191c17c4e7b8c5a39ea7aac4370a513d4e21b85249ea30b3416280c29e9f10747a6c5c10c05011e02380949e9707742934f498b8238f27a3c355133d3d163238568929f16bc4a74f438b6616c44964f41811a0f8279fc2b715231074304495f92be16f42dd895092bf257c2df8a90929f16cc2d8894e9e7b02343c7872707c13cee1b885569c5f10241e444639c5e118a79cc34b08220f222cac6590a5e16bc2ca4f3787ca1024235845508a60f3a79ac4090a4922f60bb88bc9e67139c2634f318aea15e44d04f2f8c6e139c67e4f2d90d20c044bf4ef1811200bc0878ef0955f138c5574f2b8aea15dc5404f298c5218ac4f14c8f991e0c4a713c7451c4d3c9e18188689c1716bc7054f258c8a0bd2791c6430ae53c861a883450aa13c7e1a985509e3b038c2234f1b882a17ba78cc63f0ad13c5e14e8bce9e2b12442538a5088bf117c24083890a293c4e17f89749aa303446a84edb9db605c2788c35918fd3c3e2bf899e9e1b149429481dd09793c2e314862d136d337e0298cde9c77196471d4f098b5a2b2a783c49b093a29ea782c2ff10a53bfe3158efe9e070abc3024f019a4219a277fc6590b5e14bc71d4efd959a16d45644efb8c6218d44bf4ef9893612744d14ef78cae19644f54dff87fa37fa652c0cb194930261498c08979f09045e74b5f85262d7a77ac0d11ca139b602a8e6c9cef103473b4df9819637e2636c1af18d90c8614c83209bd310146f44d25853a349263ac23f18e932d61488cb48d07032c3414e9f87363a7a5adc1ab16b515860d785609cd70a9c7354c8b889a322a73ac1b91ce9379e0d68de680f716dc03d4271853209c23cbc0cf0f2d1e4e06687928f170ff43c544ef836213ba3c2c0570f090ece1fa83b29d6f059c7624505837e14126c8c1bf1d6d153e2d7854e977f07045df403d807a36420c2c1bf030930f61558c3c9de70f2c1e484531de30d142384eef82ba31ba776c41b055e030a775c4250a293ba61938b8a8e1f1c3c000800d1bdd37ee6fd821a9dcf188c2b74ee5827e15c26bbc2e1028a090407580351aee048404f80991dc7087465d80629aef00d412086a718d632e4346821d013635da3f2c2e10fc93b8665e80649dbf189417c477584b61dd276ec33d06fd3b6e09b8dc702e53b6606c80929b0b09fc6c2467d9bf619f2759c1e5046a085a417c1e9105d2fa6025811495272a4c5f485b70b6a2a425f4ca93158e16ec54b4a938b5a16c42d78a9296f73acc5bd8be89daf0d6c1ac88fa9dab028c05082170d4a049a769c39704361b2c3678c6b0e2a3b4609380a1070137b60f2829d042d034e0698dec9d9f114c26b4ecd837e03d2765c6271ad63b2629e802e87670cfc1e983b2990307cc6404ec7853a0b7466c4ec581b601e2761c14f018e018a760c03b073a15341ae45058826134428248af8a7e0f042d1489b9136228c0ff88ae9d7f01240474ebd963605145c74ebb891a) (ReplayFast.packedGroup 6 0x3fee2998ffb0d4540c609d8132a05f07dc13b4d3981d2060a15dcd39057540b666e8de6a05714e42d250278492018a812c6bd03a13fce05580bf08853cd62048f7c9d7b060c741c0191d053aa616983109d3b06fc0c14e99838604da589c14b038e2e245894cb3852a32cc77a4e8380560dca722c02d00560b646b54ddd85aa3dd268fc1a11a3e04826d0c28f0581312e0e18c4a9b33361c6bbc0191a1935d60f982ab045d01c607980710261358607d8ff2826b04dc09a80ab1b75353e072825f00e9348e5e386cf0eca162a101c20306f93456704837d19c300340098cfe98b70d147cd4c29880e1742609c4f309ad303e0e08136981713c479a84d497af0fd42154bcb809e08425c8c22b04112cce2ee856a86a3188426b84db06a23e6a591c22905e520162a885d907ca201241cc6570f29206e29c8df318d215ca40bcc691851175e2eb85a49023074c3f1c32506711f6e0278fea8ccf1d543cc85150bea199a3e8c62b1d051f360d9808501c633823e5c0d11ae91f1e0288d4e8f8709740f5822e8f7f0f4c76047bd85c237723ddcd110ace19ca3d5c40307151a5e06f8059038a1a5a3d4c0870556030a3d3c3fd06820dea3d2c0fb1b2119460d78da087cf037c28e8ab081b3036420483e7012200741e3462f8a66169222ec5d50c0902e631780b908ba1f1c32884b38966316a328c7c30ca21eec02e80590fbe0bfc3d8826905961eaa22ec45d0c5e02e402d8059003e005431e84b7204d19466b080b88c5f02e43178d610f7518be3d083010f4902ee064806681731f2c3d280bb016e141c31787d10172017402d80590fc6138c3d487a7204a1eec18082ff0f7a1e843d8883902d102e63d286510c5e1e9c81287bb06020bfc3d087b102c602e43e187ab8afe1f6a3d4c05d00b6206a3d3c05f00ba15ba05cc0b9016e0b2c72247a599221f7a328c0bb016e141c31787d100b601643d5816f0f4a19443d48c910f4d1ea62498ebc8ca3194440b47a580b601640b787a90f4a12ac75e47a980b601640b7805f00ba124475e87a91d32303c5ef8d7717211eae00f8015022a1f2c5918811017602dc2838c910fa21f7c24887ab0f9a02dc00f818b17ee05dc3df4b2388a602ec05b85071d511fc60bb8d228c5f190c3e887cb017602dc28387e309c618bc3f88e9d0f411fc609d805d00be302c02c8b3300b62f5c01082e104821eec6cc82f31906304a317c7d10f961f8c27180bb016e141c3f8849100ba01643178d15164d206e18a8bcb05e61eea317c62f00b6016432387bb103611ec5918d1587361f0a40dcbcb193e0b8468a48118fa2206c27184e110211ea63d484e30f4920e619a82688fe302ec05b86430a0e1f4431f8839102e138c32380b9016e017402d87f117960cbc3de4ea99d52135a814c6f3061d2f2e02e805b05be0b745e55027822a05ba812c05d00b6188c30d82f8a04707141974ef5852a3bd2190c1a9064132d61708cb49f5716bc7d54aa58c822a92699c2a11a653b4e23c8ed28407093c1014cd780a6335a810c2dd1bd9407e149869b0dca2d7a6f7c39f00720192652c00504311dfe09f8ca5072a31ac3bf8011000637ba585c07d16153d963158f64822331f4088501d8c8617b433a501b9f621fa280cc4f90a51405e0718d0aa02b12c423650138552399a808c32b0652030a7a5c4b11e95403e2798528a01b0b0c19c500b89c21dca804c0ad015e17ba77cc0bd017e17ba614c5a5187a15ca041c08301120fba601c0850112136a59dcc2907362cea600c12b05f12ffe30e861f02092fb61b3855086d70dac77c4ba98c8e08a47b145358a6a0d942a840ed97da2ea46008c0517fe300c0d580eca00f188c30d82f69843158c31348058a662014610500380de09a2602cc0120063012416cf73105a2af2802c4e31a992ade0fc8ab69fcf174c2d24f3b987a4002610cfe71e75305e6108c169fd702247f550038cca300a611c40d0a0d3086610866518454006634856c9fff0a8c13d4ffd9e420f227fdc2a3055216927fcc5331ce2174c73285a49fef0a8c13b4ff584de0c3a7d2c0ab1f493fce0dd81329a5314cc2a98d291fe3013c2a84fef85fa25f275ecebd029a04f45904fed837603ec0984e038052380a7f5c345005d3cee71685330bb2006c0168f3a8e071c143814fc39fba24e26dec0ff027134b617c8dbd05e92a7e0558fc282f72a7c26d40ed81da05ec69683209fd311f45854fe78a6638b42d481ed0bb13f967cd84da9fb318247ec86049fc7191c7eb86269fc30be47efc0ff0c4d118e31684629fbb263c13789e88bb316a42ec82769a5314cc2d48d290aa53f5e16a8fd69fb7070c0b84fd9881e11027ebc2d7005d2ac62068440905b138c55848278cd62ac240dc82d104e137c40d4fd58c4a0bd2387c0570e1d03e62628d6481ef03dc07c86269f8b18c47e24fd385ae0bd27e8c1b90a0d3f3e4bf82ff11d9389e2708e268b07160c4d14fcb8936307a7bbc459079138067e584a39eee128c2468a6487770fb470083bb18cd224625084ad11213f362278fa09f972a8c449849714b93dde4458489112d321631d84510762139c6428f77098d3f267db89ec9f8f09a46a08264990b139c2288c849f830d6c7e04fa19f421e1a7e2c6370c72284a68bc63709ce114468b86669f8702bc2844fc186b2293a7dfc44f08a2)) (q (ReplayFast.packedGroup 6 0x4922c3d0cf0e822d6472a85f50e261d8c6f1864d0462090c1278587168a2d0c2a18d788e83433c1fb837d095f1f5406d90cf00b20fdc388871319ea31ac65c872d095e1d045a490d321a11d0606d80590552404c73580c31afa2d5c5a581b3167a396c16f8650895f33d4396871319721c443a080db219e0fdc20d8b5708ea14348688b490c9a12bc09d8c7919922d0c118825f168a408486ac3351695434606885fd085d314e8518b590bfa433c06890d1083610545ab8b5108ea23fc62987a6a1a3428c5ac85fd0faa036c867805901a20fdc868871319ea32e4396842f21a714345ab81b901860a3415782b3168e2d140f4823f0431434619e90cf07ee0df2867c39507220e2458390cd96aa363c5a650cb8b3e3202864c2531b4132fe65f8074a18f2d3483f838d1caa43167af858a9ebb097c7ae8074a187096403450c18682164c3c58d650e3611f423a8cf5167a2d5472a838d07362d34583815f189142fe1c990aca17b050466650bb867e42145a650b980aa1a7467f871f00260ee2750c07f1d4142de03f8081168e2d442048e5c842b170410a83790ad942d6068829f047a0e5481d50b3969a3cd61f28f34924703340d28922a163016406f87d5176942761fe83f716a22d4c04486969c27384c5a38cd50d9e1c142e685910b262d442688c769c27105c0e280591cba036c5a081a1099e2cf21a8c099047e335436787051542164c1a88b509b4b078c0f48b47055a09e2550c5f7047e1f541488db107f6101c5a98b57154200140f48b47055a1a5c6d28b06954317dc11f8291213a0862491c5f7047e0a44491807f00162d1c10c82ad0d9e09ec38285910b99248e1488cff046607a45a18e13168d0d4611f83510f970d2c62243518bee02840ce829116a6428c5a7805f08220d2c4918aa116960d4472e8b4719aa1b3c39887050f9617341e8859107912a860d881a916ae134459f4923869610442fb8c47079e0f442c8842b1b621d44397435196a6428c5a7834b00be170415b86070bee02840ce87d5052208548588b3f033e069c0d58b41167a2d5c2668923026604dc00c82db1fc6087429c86cf06a21cc41e887ca9247036c0ae81db04d2315c5aa8e431542248a858c4d116ae06bc59e80fb1c3542be5a982910f82336c1fb90ad98d22d3a3e0c00100161f025afc1b9082e017c2b28b45052208fc3ea8b5f1bee030c5a980db160e0eac85490ab98d22d42854c08107ea336a65accb516792d7e2b28b45047e0ad415785df16962d1c66a8d090dc231645a985fd16bd356e59e81471ab51e961998b4b035206b459f87a51679429e5a583331681429661e8b46a147428c12a8ef4a1470e4c14a85f901a20fdc37086dd0dce33d438b87311caa0e046f485cf0f9610bc19d834109c616441e88b511f362d5a850cb49052a17e411880d1072a367c84fc7130d1e395400380669b4b3694033509d9a121b84160509b838204dc1cd8b072133057c1cb8b54a12f315411a8b42a12b1f542fa85f716a62d241538780a1270cf420283829ba70fec06582530bf2374c03550919902415c5df42cd859a182406f826aa11f0b4c0fc4bb7a11e2edc1ec8b52a11f0f6c1e98b50a11b04fc093508b836a04ca6a7cc45003a353a844c1a108f2049a843c3f70a260e4421740eb81d6335a5ebc04d022923fe1e98bd691fb23f424e88fea10b010c03a4e3f880e326240dc5d310352e2671f8604963b0c5c6ef493f8b7624fa589cb8916262c72613c39d184d420e2e986029d230cdc7484f818b623e023ead0830fa92dee0ee83388fab1fac5bd87d49d0f11447434b9d884a146a5b2c17716c92dee2bc87c490632dec5ce47b38f6620c2041c3670105420e1408027002e00942988e7117520822840c7e90bb60cc430245958c561652755c61f0c4615a2747c22904d12f8604683e2973f0e6c7554b939d1e2e4a5b9cb7317c206445cf44c988a213225ccce71002e00941044b6d96da2e62773c61f1dcd41fe5a1854d169941f667a837ca0f708a42b7862305e9415e321853920ad41e6016802b05b141de32c85b10ed541d601584591d3b136c74e84d49b5f021c0448daea0e70b8468f50718a2206940e8506f883235f24dfc9bf0af2265a836c4d118c541ae47189d503fe24c2783cd6f00d129ce5398f0714ad41a68098602a0cf177c80b50658bbe1812659c0d11965418e1378312a0c318e432b83170f29417e7e98d2ea0bb03dc01742f985ea0be40e08fe10265416e229846d20b3136c76684d4a0af17842b45055808a0252829c5e11dd1078606d81e0a0a30d9c23550138836404a827c41b082637ca765cfd71d95413606482570bfa368215dd02704920aea825c04d08d5412618b82d3061d3a2e2288e8a9fcf14e47f35047886e0fa2822c5d31be5410e16e903ea083021c1579016a07f0a7410e4cf3843a33cc76e4fd58c3a3f5269ac29d1a6940f6158822ea077101433e490f890a193432a890ea01b08a41324be3a02219da5d1c52501c6149a5c5c62d0ed52dd60e18e990a120c8c5c54b6b96d606440c68b7496d72dac0c98be297332e645a74ba181be3114013801d018601d4191900c973b2d545ce818f174d2e5e5cb818f17412e665d1818f1731409e01b9026a073095c0355037806e019281ac6bd0dc52c860a0814f02a62c82819c0291905) (ReplayFast.packedGroup 6 0x3424007821e9cff00240058e7ea1ef01fc0f4823317a62d0c118823d1b822c1a575c2e3043e1a945754d518bf23542878c44716a5395e0d081a30da32cf41758b4a8d1301fc2b28b4f00ae031405780ab015a029c3448b0701be036c8708b5316822d241fb85fd051e09fc1258d01057e1b9c3989089210e2d52344c1e703fa15945a780c5015e00dc1cd825100ce37f434386890d1e2d4436890f10d861b945a4828f04fe395c10082bf0b2241fc2fe834516a60f941e450f181ca2d4c87890f387ee0fec5a7856516b143c60708b4101ca2d4c06280af015600dc03f90f1169e0e546fc87bf0d1a1af4879809f05320a6c5a58b590aba158c87a8b3d027e11f45ab86710a0e142c0e850f585d604e47efc0fd1fbd43ce0288c990eb62cf40cf81a3167e2d2c1758e4ea1e303945a980af006e0eac3df81fd0d0e1a3c665876321e22d142b28b5904a20eac2fa858b1b4e41fa878c1e7052e08dc10c50ef827604fc0988b3ca1db11f462950eb998e15945a7839b070143a65e78b44a1cf164413c50e58022004c09186a50431438e388871318d632e4091800f0431438602c80dd018542f616d82eb217a2cf286ec39507322d4c28e8b54a1af01f48625037818a02a4035903700ca09045a18031168a07ac7f5470780c203840b486fd0276031405783b31b4e2d3c1a08d6e876703945a980e11682031405780ab169a39846f7839f0d0e1a443838731076610a4261850b0a2214045ab50d383460a4c3ad4d6f873609641be8d6f00d533be1758b4b05660ba417886fd025604b402d82db0112105406180c519de2d540ae8b4121a6432e8658b46a1a7068c03f8299014a1bfc18d90c583062cfa820c59f04f13b8e03f829919f133be062808900c204ec242817301c22d2412990c50d1a32ee3768d0e8dfb04b402d813b05b60fcc1738b070dfa2d5486b8cbb169e0ff420290d316a22d645a280890566030a65dc05b05ce1bf40b98ee316a62d54583809d025a04ec16d8cbb16b210042038b5116ae02246778df7045a2d1265dd0410aca2d1c5a2882f04820eb465d4ee3813a02841fb83f507f20fec5a78b5116ae2d64044901316be2d2237ec2e7160e027405183f302760b6c37e8b5307ee0fec5a78b591b4e2d342b28def168a1a1c1208e599996087237ec2e7160e027405183f3025a04ec6978b4f08060ff42028b5716a22d6428e86fd0a0e14045a28645099a0ba42ae86269a5f0b6c6d38387169a191c1a7803905d22d141208ee285cf057c1734cefa1ba2d5c85686fd80c2028405183f3083a04ac096813b05b639645a58d2f168205cc28e85070cc60c7c37e868b1a1233ba697c05b1a5e03548698b54a1bb100c85650db88060ffc86c4d6785220a5c5a48d67168d3966096805b07e60ff4201840516a22d5c5ac80890ce22ed4283851d21ad0b9e0ad90db16a639645a582e705de43745a7840521bf0e2c15a8b58a1bb0d3c62250d7a1ae05cc06f8b5321b70fdc1fa90d9a1562d3a86bc09d0142035407083f707f20fec5a48b4f16ae2d7c5ac4e599cb2037c0b94e599cb205ca869c09d01460fcc1cc83fd080a2d445ac808901860abc1548b47169207a411e8217197732ec0354e59825604b402d82db07e62e845a783fd080610145a88b5716b2022406182b3055e0aa45a28b47169208ec3648d91167d34be0ae8d2e9ad735ac72c50c580ba409c0318b43006207ac01c802f1ad62d3284ec16701b634ea844c19d0342067c59e8b3f02be03ec099507d96aa057c6974f6185d62d1276ac34120f93b4609d81d09d832cf4756c15f16a935de1288cdf806e37f2629c1391679298e72980af005a0e1a19dcbb51ec1091e123833a8717100c84e8b568677298c5a2814918a60e2c04d809f01460a3c14a8127168e2d64635868d204e2c1c19d8b5307221e9c8658b5098a70174388871518d61a445759089024a049c59f8b41000602640d681af010a018c5a58b57160e0ac406d8697176a161c5a9438b82920e2c58380c90732409c343869f1da10e2e0a4838b07ee0e44068837b001a337c2578b40871705245a9833b0142049c35386ef1a1d0cee242838b169a010c1cb87a706f62d4419d8eac94c7052414882e114c607947598b591daa1b2c3678ccb18d61c543438aeb211204940938b3f168200440018099035a06bc042837b00c62d2c5ab90cf160e0ad434b8b52966b003c10b4a63852a101411f82e1043a1b2c3678c6b0e2a2cd40924823836a056c6bb8132902b0cf486783f7040615345a485fd0e811efe06580668e8343141be4203895e2d546c78b4d067a059c86783f718f22d0c83f803b049e080c5a2825f1f1223922c3c4af16aa363c5a6833d02ce2d6485185f5169231e43df8b42895f01642578b4d067a314c2c38b4900822d0c3a08b590bea1efe12790c68e8341fc5a18b4d067a1f5486783f720262d5c23a837b0e1a1c243df8ec116a20f44411855514c512be3ea80430b0e0034009834116a21d04257841501b6433c02c83f7070211e423a8b3d16ae06d40ad8d0d1ac220548098bb504622cfc1598b49169606a45a280d117a51d0602190cf07ee0de45ac90a316921d041c08479167a34346bcc25f0ad91d068518b490bea161c00880db0e221c4c63587631bc608c4121824f199234345a28b4302762cf43ba847905b6)))) (q (q (q (ReplayFast.packedGroup 6 0xe5c326847514c900ee06882bd044a079c5a7823b04ba2d0c40a8b5304be2d243ea8059169a0cf401d8b3d036a440201dc0d1057a09745a18b4d0076079c5a7833d071a41fc02c823b102a2d4c3ea82251bee2d5c2018587169606c416d825f16920a4c06d835f08fa2d541bd85230e1a1c4438486ff06ba0c7c1e886650882103c5ac42bd83ce2d3c11d8eb716aa0e5c068858716960af46cc8b3d05be23ba15ec23b1d6e2d5432681e7169e12bc5a98ca7169a03442c38b4b0faa016416d82bd168641fc1af8b3d05e2194c7c4891e86bf06b423c8eb3048e1aa45a48715054a1eac6fb8b56857b0b6c0f38b4f04763adc5aa84af16a6329c5a680d10b0e2d2c02081eb1a1a083c59e8543035a3acc35387631a45079e0f3823b8462036c12782039b822d0a0f3c0d10faa036c10181b502b61a645a681e71692097c1528d5f1d6e1e042088b5507d62edc48741e781b61f54068820306be2d640ad86990b0e2d2c2fb82bd03ce08ea15ecb590bee0a4c15b8b4d07e6105c205841116ae2d4c3038b5107d62edc0d8839d0102200c6a841e781a209745a1858716960a4c0da87d501b6016406187a9044a2d1c6f5827f03ce2cfc15e86d304e10d7e159906e8477208c101c0d10b0e2d2c59e820316ae427420b8b5506be0b7c11d435f81a2016406d81b90faa030c1598b591abe2d24146858716961bac37086e90df606e40d682df063e3bd43318b530a42141a101c2030aca034211dc1491a1d080e068858716962cf40d68b5905421994203820304be2d2416f85f7063e1c0c2e7420396b203442c38b4b0cca137459e8eb716aa11dc06885870ace19ec48c40d1847615845aa80d118be2d3a068c56116aa42745ab8d8f169a08ec1af8231168a1f5406d8059071a0cf4201837d0e2633d465c872d19aa2d1c1578589167a06d46be9017082a2d4c5a88203169203442fe88fe8b132d141af82310ac22d546c78b4d071a0cf484e8b5708060df43898cb90e2231ac170821b001e19422b0c23b06be08c45a287d501b601642c48b4d074215845a9840f0ebe2d3c19e8761168e201c1578b4b1bee35f45ab8b3d08060b8c69a4761968a1d7c5a7823b0ac22d4c2c48b4d07420d7c11887d501b601643b080bd056a0aa45a58b4919762a8459e81371ac20b6c3648b3e95430b8c6b486cf0e2a11e476e4761968a07a414b840f202e37dc6be8aa08ac308ec5a287d501b601642578b4f083215845a3829703d21d840618d7d03722a860db81b3167a2d5c5a58b3f08ee2baa3b0c23b06be08c45a282b505522d2c5a480d10bfa0b746048c731ad11d7e11d841906be1f5406d875f167a056c6be8d41055209923afc589169a0e8406d875f1a8241fc7c48149110d1d7e5a2823b0ac22d1c20c835f04621f5409d8cbb1692364c1548b3f036643822c4c23b0b122d4c2578b4f06863cca2c4c6990c9a056c59e84850caa375c5a7839708f2299211dc5891b1e2d5411d83a7072e2d4c6eb8b4e847716246c78b550d3219345a2815b167a0b841af813b16b208c411d8b4303ca2f1c36787651da6163c5a785f506861d8234cc0430d3108ee2c48d8f16aa2d145ac829f06be08c41308b490bee08ea2c4cb4516b20a7c1af8231169a31442c48b55074233cc1308b49047719342c7875f19961c5c821821904762d2c6d28591154116265ac8c51169a2d141af823102ce398c5a1907f19e62f1c1ce86cf16a61d9429185890c9212fa731c1671ad931465a68b4506be08c42f885f50bee2d4c5a48261168641fc5e386cf0e2a1d946918b55213a148c5ab8c51080e2d3c1c68d9c9a470e84326858c86bf2d1406d835f16b201e46918b49053e059c0ad8b55167a090c32682e1043a1b3c3b28e63194e43f45a94e63969a0e842c68c5520fd348e14f823f0bee3adc5aa8ec502b62cf432682e1043a1b3c3b28de30b1e2d4c1d08ca7169933ce5a1907f1a450d7e5a280db1ebe2d2475b8b5506be2d3c2b08b4700f232ee0f48291047e04ec0ad8b3d05c2085c65d86ca86bf08fc75b8b55052212bc1cb8b53194e2d341af815b167a11e41708cf286bf08fc75b8b55095e2d4c6538b4d067a0e5c14880db1992398c0188b4320fe07941af4f5f81b63d7c0b380789ebf2d1486683351ebd43365aa8655066a2d2c16e82430c9a23ca7afc82305e51d866228b528b0f036c87f807521fe0ac40db80db00b208c412e825f16862d243ea876101862d3c2c3840f16a6205640a84af2199161e3ea805916b2161c2fb8b531bee31742048b5716aa2d44326839708ea1e9c7af858ea1ff0ac40db8059002e01040218b43169a43fc118825f16921d845a7833d102a2d4c880d01716b217dc86350ff80862d340208b430ec241fc1278f89169e0e34480476180b2036c0db87d50562030c2058b5308322d642fa841116a2105c5ab83f3066a2d24303825501a21d845aa8d8f169a0fac730839d14991d861d3850d085e1cb43b08de2a1fb17d46f14eb388f2052409345618832036c02c8087100e0abc5a580c31afa0a740dc81b3167a2d5c1718e5b0ac21a9c65c8eb318f62d0a2b0c56116aa317e62f801d1e6536ee59e8d8702b636ea11dc0cd168208ec0688b530136031402c8cd5043a2d1c04382dd05c22d2c59e88071b16102c5ac90fb842a2d3a87cc1ad00a60b8c73f8cf91a0e) (ReplayFast.packedGroup 6 0x78c0f581f316862d1c185889d03361adc330828504e240b436a433b960e211c063813f0e822d641bf81eb168600dc03186870d3e1b4c0ce81bd0676396c0914741960e04fc0638847033a1bec3a0891f0002000c01b8cd716860a5414d8aa1969239945a3491f827e211c3a080c7033a247c03180091b71247e4118051108e067406387411ab2333c59f82a1037a2d2a0adc141038e0464055815b02da01e20adc90f0232211c48c8b4f08fa2d5c0e28b4b200e056c5a181eb06fe3d1248cc0bf01563ae403a490f815602f465f48478d7612bc421c25516911aee12c8b0686ff15945a785c101560dfc35d8b070736210a377c1c3038a06e459e86d316811aee6648bc100823e2483f884686ff02f411782db033a04b459e837f08fa2d5c0e281bf03722d2c59f8b41199a1b4c3538cdd095e1c0437286ef0d762d2406682930f260c1c768831f0bfa3dea1bfc0bd045e04b459e82db033a049c3548c6b0e2a1a344878b07073601a4003837e921f02f411784af102123be3a787109047053c5a081b50ebf051459e46fb880a100486c40ef88fa0e0204bc231012e06dc0de81c516822cfc5ab875f00fa04fc41a8b06812f08c40ce8b4b0542025c01d825f16822d240a085f7019a0b7c16086e10dba337437d8ccd063e2cfc33288ee812f2d2c1188b0701de01f40008009012e2cfc0d98b41027e018c401c6870d3e379a077cb07028a2c1c5a582a10da62d040d981b9167e2d5c2038803006e2d0c12d80ef01922d22401c1b916ae199420381b31cb62cfc150823100a6067466780c916920b7c6f386a70e020c845a381f31fed1d7e0de81c5167e2d5c03e8835160e0944401875f104520d6203825f16920a542fb80cd1b3e20d2401c1c516ae101c0de8b3f00fa396c0ce80bf017a2c1c06382511fd2200c5a7474185b602ac05e822f1aea07ac5a38b4300fe0a6c443875f0e822c1a443c2df1695201e00683828da72c1c12c8b4b05be201c5ac8b07018e06744438b43006e35640318b3f0d0e06fc34f8b570da64232443c80716b22c1c0638b4b0aca2d3c1cd888700d62d5c34381bf0d3e34dc59f48ef837e2d5a2aacb0704ae2d2c14980c70aaa2d0c01b82bb04fe2d1c0f9856504f22d3c2cf8dfd16a1201e58380c7100e2cfc0df825104b22d2c16f8b4b16ae1994063819d19ce1c0418f4887818e067405580bd073611f4201870f0efe0a841498b5316b22d24300825b05a1201e5a58251100e2d3c20280ee904707ac5a14807969609440778401100e2d4240ac5f70581201e1a580bf070d15560e38775067103be077807d033a0b7c66b4251817e02ac05b8b0701360a6c1508295168e2d2c5a48807038206f40e28b41167a396c5ab813f1cca2d0c01b825100c61a1c34f8eb1169e05a42af8da7169a155483f83a5110d200e03e869300721f2e6d38b4c86a3017c3ea80c31cba0a3415882a7168e2d145a4807f03d208640648bd30d9e0d4438283ab1b622d4c3d5c5930f962d42272c29f048a0fcc20b840b0822173c5ab8b5316a20eac06590a909ca10ba3b0c39b1e0e0e023afc1b7038a2d0471f8b568e83088c729470980ea2c1a19dc1f3168e07ac5a1802500421594344833b169d1c0e0f98b4703d62d0c012802105362d643298bb516ae1b4e23e86b38aca2d3a329c29b0d122d622e5c1c10271162604d858916921dd46bb8b428b130e6c1a080a306fa1c54348837901360a3c81c8b47028a424459e454d8faa15345a58561168e028c04d828d01ca357c3c08409169e2d441a084af160e161c6ba87750462337c5a1458785d62cf40a28d6e8a9b0a4c150854c8ac30a3c14d854d96922d64072840f1abd15261cd82451bf512be06e825f00ea01040218f8900862d34020907f1686007412f824f12020e741c6847f96a611ee6228b4e88ef1c0469943e1849a2d0a1cbc3f7006e0eac3df86910e621a3c3b186870e2e331c065839716b217d472a842f0856162c6fc8d53067a16ec5a883e108261c845ab876709c6172c2e7829b1c150e5e01b83ab0f7e1a1c66384151aa62d421afc0cb029e41c2182cb4d067a431a15ec25f048f428c5a441cf83ca086c0e786ca82b7056c5a9824f010b015c01d8b41034205041fb80cf048e2d1416f81cf010a1a9c3778304810b00ec5a081a100ae049c090847d0012396c5ab80a5010a06fc14982a116922d6406e8d7a839f00ec5a080cf07ee05040d08ad715b231ac35e8127024233340e7847f08f6004407881990d661adc3b886610a9217ec1c98740848f0b7c0f28235053a085c3658d0918d633e411dc0090241056e16f803b168205040d0815b168a079411a829d042e34943658b3f18d61bfc093831f08fa198c5ab81bf0a3a308a0adc03b062a056c5a681e7194d056e06f83150232056c803835300760c540fe8555049e0e342a6890103cf097c19c415b80763d7419c403b81a2161c5a581e7169e08ec15e825d168620545a9803b02b62d3483f838d048e2d5462e80190ab2361c4fd835d85be2cf2123c0d1057a09745a1815b169a079c5a7803b047620545a9858716961f5406d80591b760b7c1af415b81a20af412f8b4904ba2d0c0f38b4f0b0e2d2c6c7869916aa056c59e82df08f2091a01dc1e7169e08ec06882bd04ba2d0c40a8b530faa01641128df716ae00ec6c78b55193a)) (q (ReplayFast.packedGroup 6 0x2d3c1718cd9046224620e7c135169e02fc0408b5106960e1a068c0cf1682049c5a980cb012e2d14068807d0002002459f81bb037a2cf45a5813f1dc23792068c12716a6032c04b8b45033a091466d829d169607040de833b167a2cfc03586870d3e36aa067c12716a6032c04b8b45033a03440da81b7160e2cf478b8b4a8197032c0678844826b025c5a281cf167a07045a5829d024e2d4c0da8b41019e04d4583839507ee0806120867c826b025c5a28055024e2d4c0e78b3d036a2d0406783f703762cfc03e819d03822d2c14e8cf91a1208040af82bb05b604d2100c12716a6073c59e81b51682070c5ab851116aa14ac1c8847514c1073e0938b5307ee025c5a28055033a08045a080cf039e11f45ab81c5037e2d2c59f8e5b053a0b8c03e8cf919ae342409d813f160e0aee04b8b450156350403c8b43046237b20e7c12716a608045a080cf07ee0aec5a581bd167e073c0a08b0a839f025c5a282911692049c5a9820116820fdc067877f160e025c5a28c55168608d417081ce8577049c5a9820116820fdc0678097168a0a7487c4201824e2d4c1fb8097168a03440d981b9036e2c1c59f8b571696032c23e8788824f025c5a28243024d056e00e8072824f049c0ad8b4901622c1c04b8b4518aa2d0c81081e51696070459e82e10435049e0588b0700762d0404b8b45033a1b2c63586ff04022cf40a082bb1b560b845ab8b3f0242049c0de80e908fa2d2c1798b4f053a311418f802d069a199416c855b16b108060e08b4b08f608045aa447b812e2d140e08b4b03762cfc0588b07015602f40af807319ca006c13b8b4684031b2c37686cf01622c1c04b8b450402312409d835f85ba343a100c0b1160e056c5a48c550eca1b520adc0b1160e025c5a2823f017e02ac0ad84470a1608041af847b20862d2a23dc13b0a1600ec5a080cd012e2d140e081bd167a396c839435f827600ec5a080cd033a40943654201817e02ac0ad8ff3012e2d14148823f01622c1c05e8c4900e6350483f801b003a00c45a181e504321b1c361820104fe2d1c13c83ef0b3e3e620adc5f1012e2d140588b07047e0d7c0ad82b704c90d7e01d8b41019a025c5a28291033a02ac6a0813b05821b843718cdd1a121af40e882bb16ae143c5aa815f167a0b8459a81208577071440a8b4a82b7025c5a2823f01622c1c0558ca700ea37045a6907f003a1564480838d08f502c604b8b45048a02c40638b41036a06dc59e8b4b05c6208c0ad86a7197240fa058c2bb012e2d14122819d01622d3c1cd8d15053a2d2c19d8849197a01aa058c82301610cee0db81c1168204fc59e40b198d22d440408097168a09140588b570576067419d8d3d00c62d0c0028cff17a60a5c550433b8102025c5a286870d161a7c7368b4b038206f459e8dab167d0aee04b8b45048a027405890db16ad02c604b8b45033a070c0e281b9167a02c45a54251a0822d42058cee51681025e04b80b1168200ec0da875f160d03e61cd86b28163025c05881c701f22c1c12f8141167a070419c40f9829e025e058819d01f21a7c04b8b4904be2c1c19d86ef00a20aec5a58b570d1a1a2c35e890f1682031c0e886d306be142c59e8b5303762cfc03e891f0c022d64128840719f1247e05f80ab088d243e0da835d02b5025e04b889d819a0324422cb4100762c1a19dc0f90d3e02c40e088490675025e07c869f033a211437086e30d161af415d8b0700762d040e8889d012e2d3a44ec03b056e212419c48478be2111a40ac1c3037e2cf472d8de6812f142c05880f90e2e159440a8b59012e2cf40e081c316962d5c3328407052a173a422c847108a2d3c2b2837f16b121164228b0705761a2c02880f90d3e06744248b4b05261bbc5ab840319f200346b7484581f21a7c0588847017a00ec12e8b4116860dfc5ac8845168e07cc2b28b4f00ae21245a582790b3e2d4404083fd21a521260ce81c1037a071459e8e5b1d5e2d5a07cc0b1033a1a1c35c86dd05762c1c01d825f16822d2406681d10a1603e2422c28f04fe360a07cc8470162097c5a4803b168203341bf8b59017a088c2b28563169e20543c98da116962d1c0e081bd038a09e46468b3d167e2d5c2c88b5108fa03e240ac0bf015617c42fe90f08dab2d3483f8d2286ff0a5440a42bb8162211c15d8b4904b62d0c01b8ec300d22d041cd81b506772d3c59e8565012e2d6215dc0bf019237d481c8b4d07360a166d38b4e82b706d40d98b3d199a2cfa05bc0c905260aec13f90a48163056c0588b07121e04b405b412f8cca212205bc0ab00f102c60ad81b51682053c058815b036a2d04063805103862d5c0e08b4b108e067405580bd00c61a34347868b0d7a1bb437280b7045e35d40f58b47168636147718b49080e0fe41688b590c022d4a05bc15b036a2d040e18b57108e067416d812d108a0c1c0e884e310123c9a058c15b017a02dc058803700722d0c5a681eb045e191c174812f1ad5056e142890f05b600ec5a0833b16b22cf4423819d095e2d2406682950bee05040ad812705821b94353433b967a211c19d837f0daa1d060a28b068dab2cf401d847782822d0219dc0ab003601d4142cb3d160e0a1419d8b3c850b05145a081b7169606e45ab81b3167e211c05e8285045e0dfc16d8b59199a11dc3534285968206dc5a581b31cb62cfc4238ad715b2) (ReplayFast.packedGroup 6 0x33434d850f8dca0dfa266c0ff01fa00a43598b59045e007c01180970186133458382bd01be2d4a266c023003e025c06180c501fe03f401486b316b21014117823101f62cfc03e82991a8e008c00f8097018606ac0cf8b571682035473390a085331a9c3718b5905322cf407e80ff0d650a66011828d003e025c14c86e316b200a4353850f0bc6030c2e985e1045e1b4c5a7809f01d213343f98b07028a048e04b8eb102462d5c23c850716aa147c28e82c901cd1fce01d825f01be01bc5a08b4916a605042fe839311111f0e04b8651024204a45ab84790a0e2d5428f8476899b008c146801f012e0a643718b5900521a9c28785e3018608bc11885e10da62d3c051809b005600643548c6b0e2a1a343b2839306fa03bc0038341067a2d5c0338b51169a142458384cd09a238dc1b987c31ce11d965a980d501ca037c5a08b49160e04fc1cd90388a1f1b8c5ac86d3169e0a6435380a301d2008c04b82db05ae17842f186b301fe116c59e850916ae194463686a916a21c542cf80ef168e0e4c2878b528dc70a642e086e31be51bbe5a7822f0eea08c46bc8b4319be2c1a371c29516920a6c5a382a1169617043698b4f05321a9c14680230052025c371822f0eea08c46bc8b43160e415c646854d1a222ffc5a982c9072e3752371c29905362d1c2d082a11696170436986a705da15a2369c6d316a210446e146d5803e008c06f8d728da70ebc14c86a70aca37ca14cc6a705322d6414d868999022d1a14cc6890bd610545a8841b16ae10645a786a7051a03a4014809704f22d1c14c8b4b065e2efc16d86c398da2cf2344c6a70146026c146802b0032007c0118029012e030c13c8b47051e0a645a48b4b21c203845838b410aba15943448b4f16861dd416d8fe305d6161c0a7825902062cf40038d59167d1ace2ae8c208d4f2d1414e8b4b052e40cc5a34561853e2d6404b840f1acd143e2b0829716891396339861b0b4508de14f824504321b3c398870509c90086014809718a60fec065802d00a6143c0108b4503e62d1c03f829b0bea1a6c3ad87510e5617342c8859316a210441e483d1217e10aa010c50f0196078c0128021012e0a7c353807f01022d1c5a882a303da10445a190e101862c1c07082371682086409f8ccb0d0e34f2353c29f00a60fec06581e319f23424170821e8a1f009401081af034206b45ab8b411696105c735447b85aa3dbc7ba441f80a601547b08b3c81130fec202840116a62d3c5a880890f0103e65a080c5169204fc0d082db012e094c20f812118d61a3407c806a883f03a40c18e5a87cf08c404b87d5083e0b246af4011835a014c0658687198e0024008875b053a0a4c5a28b49095e0f9c583441f88320e5c5a743e78aca1de45a7434d81960eac032433b835a014c0658001000e000c09086a919ba1c543bc8b4f0aca2d6416cc3fb054233e205dc23d017508ce01d8b4116aa144c20e823b169213740d2852b07f2032c2b28b45074e1fec11942bb8aca2d1211dc419012e0aa43ea90e0846b2d140f28b4f17861b2c3678cb918d61c5411a823b16ae11d423e8ec084772d145a781e517861b2c6358d09080a0a7c09d805500762d0409a8b53019608e45aa815f21122cf467c82e1047508e60658b45169e07945e186cf0e6200ec5a085f5210d08d6202829f0276015401d8b4107060e040068011046a2d5c09a8b5301960e4434d908916a908d609d8eb121322cf20e7c2a91a150546063815100c907063678ccb0e2a1a1c1be800700d1067603f827f1a0104d606f840d01a200ec5a08059012e1f540618135169203340ce90b105660abc5a58b45168e068c0588cd50d96342435e86e103a236842858846833b2d2406f8b4f16b217dc0ce8ca71b822d0c1258304833b016406f80970faa030c1138b4f16b2056e10a8b44826b016420680df012e1f540618d5f055215b2093c2b1067103466d6834b16a202041a18b4d003a009c20b803b1682016404b80d116a60fac5db80cb07ea0e7443f8127211204d406e8d5f21c2358c03a8b45051a2d1c1188ea0826b1fcc5a980cb00b22d242fe8255203e293447d8b4b0c0e01bc5da412796a60e7401d8b4116aa144c2968a4681a336b401584170076016404b80d1167a2e8409c40d19b5a0d0c1a580d101be0074039803b023205b2068c3ef07cd033e04b828d052a43845a440b1847208fc5a18c551691025e0ce8097168a049c5a980cb019e02c4583803b168203445ab81c3038a06fc59e8b4b167e396c14e82e300fa04d466b841f1a3d04d60588b07026a2d3c05f80ab02b503460588b07019e049c5a980ab01a204ec0398043073a2d32068c12716a602c4583803b168214441fc80cb012e2d1402a819d01a22cf40e081bb16962cfc14e807d198503460938b5307f202c458380d1037a0aec5a540d1812e2d140588b0701a20a445a48c551686079459f82e11b5608d43538cb90435034659f807d1cb6049c5a983f90196025c5a2819d05c2335a067c12716a6033c1fa8b51026a42b2067c12716a6032c0678b4101a22d2c0e08b3d028207145ab8511037a396c04b9073168903460938b530196034458381cf019e2d0409a8b4f012e2d1402a819d017e02ac14e80a50d7a0aec59e81c316ae14440e8815b8276056c1c342bb812e2d140938b530196073c0ce829d026a))) (q (q (ReplayFast.packedGroup 6 0x6a45a482a705460a945a58b47168a04dc36382dd105d04de07d8b3f019a06a45a482a716960a8c5a3830b054a2d140f4813701820a64074802b19e21aac13a817f0b22164c26183cf16a106a607f80fd03522d1426680e901f62cfc06681a9168a0ac45a582ab168e0c2c09b889d00fa0a640d58b0700a2101405286ad02fe130c37f8253056e0c7465986630cca2d4c19c8c4d16ad06ae06681a9168a0ac401d8f0e835303340568019035208c411e8708835300ac23f8055113a04dc06680fb167e01f414c869b197206a45a5813701f62cfc03e8ec683530ab45a381e9178504de06680c1015a03ec59f80ff0532007c0118099014206ac0cf81a916ae2d045a58bb5007639ac1588b59160e2d245a2823d026e2d3c81d90b507320e3c86e8b5316aa2d34558815d07ca136c5ba4137812e0d42066c02b03fe03341c38b4e819b08345ac833f0046007c04b81ff0186031409b8b4b019a2d1407d8b3f053210141778b41033e0ed2177c0c500760354138d0cf20762c1a106c09701fa03fc09b8b4b041a09c45a8855b0abe2d3a138c59b04e2189a106c2ef067e008c00f809703fe030c0628137169603345a280ff01fa03ec14c802b0bde156c2f88b4f0abe2d4410683c907a210ec8118b5305b60fdc1c9842b1b2a08722afc33f0046007c04b81ff0186031409b8b4b019a2d1407d8b3f05320ff41da819f168200ec06a90cf0cfa2c1a1dac07d19b2345416d909a87230b6c19742ef867e008c00f809703fe030c0628137169603345a280fb167e03fc07e8299005600a433786710c4e2d5c0d582ef16a20ffc29c82791d422d1a19fc02303fe03342758b4485df166c10642718cde0bbc19741ff819a2d1410080cd168a0cfc0ff8b4703d20fcc07d8b3f00fa0a641388b4f082e0ed2138c39116a603345a2833f03fe2d1c0f483f301f62cfc03e829904e22d6420d83b596ae06ac67f427183d20fcc07d8b3f053200645e186cf1d421c540d5827116ae0d042098b5087230cfc0ff8b4707e603345a280fb167e0a642068b5703563a8219fc0cd02fa0cfa1b9c33516810cfe0658b53081615b2100c23f1692090484b8b0683ff0fcc0668b4501f62cfc14c81ff0356067c5ab8b41082e103401d8b4f16a62c1c867820083ff0fcc0668b4500aa03ec59f807d05321a6c34e87510e3e076c5ac81ff082210245a78b53067e16446f4433f805209e2138c3f3015e0df43bc8391160e3ab403941ff81f62cfc03e829907e603345a280550d3a1c7c0ed802904f22d445ac83f300fa0a6402a869d0e3e33e467a869b0ea2164471681ff098a2d5c20b840d169e2d4c1a085cd06fa108c1da41ff87e600ac00c83b9076e0cfc1e883731699076e1f980290832106c20a8b4f16ae2d4426283410da504de0668b4500aa03ec59f807d053203a401481a9026e05f40ed86ad04e20fcc20c841b082a1a745a78b5716a21c7c2628b5b06820c2c0ff83b884e3076c356813702fa03ec59f81a9019a2d1403e80ff01fa0a640118029012e156c5a784eb09de2d1c13c82710b22167c5ab8b510806131485c44ef83520a64074802b03d20c2c7508cd502fe0ff436384c316a233c41e7859104e913ae04b823f048a2d248708b0684e309e42ce859f0c4e136c3368508841b135c1e741db826e05f407d8b3f035203345a2805500fa03fc07e8299014a08341fb81da841b03f407f813701f62cfc0d4807d053203345a2805502fa0294011801f012e0fcc061820d16ae1b2c0148b530d46037c5a48b07047a156c5a783fd16a233548208b46841b100c0edc55b169d05f600f8023012e031406580c3081e2d4a09bc0fb167e06a414c80e9003e008c014809716b204dc06280cb01862d4c205840d08122d3c5ab8b510cca13140ed847516aa05f43b6871d18521e2c0ffc59104f22d1a0bec0cb16a610345ab840916a2131404e86ad0e9e05f4275850b039a3bbc5a041db9ce623bc277413796b203345a2805501f600ac04b81ff0c86191c09b820d08fe16445ac8b3f035201f414c869b014a1d4435e85d10cca2d5c827813b0352007c01180970186141c28581db03a22d02106c0fb167e03345a28299005209e45a382dd0abd07fe5ac80fb167e06a418a80cd168a015403e80ff01fa0a64074802b003200a431385390a6209e45a381e90616172413882750b262d4435380a51d421ab4118817f041a130c5a18c6703fe2d5c33d8665146d1a9e015847f87f6101423f45c980fa0a6407486d719e21ab434a817f080a10042618b4f18ee2d422afc1a900aa01f4185882f13e61b2c68486ff19f2172419040cd81f62cfc03e80ff01fa0a6406682db05e204ac1758627169606a42af8b4f00ae08a4359853916b232042028b4706161a9c18dc69b0e020c6a353cc81168e006400f8023012e031406580c319922d4c2048b0716a209642c988f6857b101411882bd160e0e5433f455f819a03f407f82f10abe189a066c0ff01fa0334266cb4f06f3157c2b38626819b03fc07e80290d662d6411780fb167e0a641bc84cd019a2c1c37186a703562d5c209840d16a22d4c37790a08dc7101401480cb16a610242068b5116ae0d04262839b06fa43043868b470e321b4e87383b88d4f1acc0668b0716b21014118807d1a8d03365ac840500ae0de4118807d007635e45a08b49033e) (ReplayFast.packedGroup 6 0x40435940078246029459f81030202001c5838065041b1acc5ac4065833a2d3c2578246800f06745a780cd167a048c07f8b57020a0a64074802900ca001c0d081ad214d07fe20d86711ce9076e209906c80cb06745a7839501fe2d5c0528b3f0056025c040800116a2019420984d1078e1a4428083d10e62142c214400780a61a743498715000e1de2091c0ff16ae04140528b3f033a2d3c0668b3d00a60a6400f8023012e2d4c6fb840d1682030c0d080df160e04fc091847916aa147428084d116a202043ad86870ec9048e07f8b57014a2cfc0ce8b4f019a2cf414c80e918e21c3c040838f16a22d342688502820b007c0118097018a032c061840d16a503fe0ce8b4f019a2cf4014847d02462d1407f82b1020a0b6c117823103b622745a4877504be2d0c5838037028a1d820edc0a5167e137407f810505b600a40918b450562040c08086b303b62d1c03f8b59045e033459e81af033a2d3c23e8053053203a400f8c710d3a0af438a8b530f0a2d440a087cd1681076e4058d10820b048c5a280ff0562033459e81af033a2d3c23e829901d219443548715020a076a07fc123168a2d2c07f81ff113a2d24152810483ff2d2c0ce8b4f01d2033459e80ff0ca21aa438a81af08fa0a640edc8071a0d048e1068123169206745a781db019a2cf40d7847d053203a40828e7f1a0d076e0ce8b4f019a2cf407482a3054e2d1c5a582e3026e19420bfc02900fe02041288b4682fb05046384123913a033459e81af033a2d3c23e8299047e03ee7048ce1070502960ce8b4f019a2cf4029829900fa069c0528b4502fa2d2444e80fb16ae11f42018fe90d3a04ec38a838300260cf467f8b4d046208f45e08b0681f705fc5a5802302fa2d2407d801f012e22740ed80c302462d640528b45019a06745a78b3d0ce207fc1fb838b01aa2c1c5a083910ef507fe0918b5902fe2d2c338817d169203ec04b839102fa2d2444e81fe82ff05f45a480a5168a033459e82e302fd05f60918b59014a2d140668b3d034e0a640118097055205f40ed90e1179e2c1a0edc12316b2033459e81a700fa06745a7805305320fcc20a841b081e1a745a88b5716a61c541a0847d07260dea0bfc0fb113a048c5ac80a5168a033459e81a700fa06745a780530532007c0118029012e05fc34a869b0f120c6c38c870108fa2d1c5ab81db04f2030c2c8859f16a20d041dc84c3153e198c18f417f833a2d3c0668b3d003e008c04b83f307ee030c5a980df01aa2c1c7518b4081f722740918b59014a2d140668b3d034e06745a780e90056025c06082b5055e2d2c5a382e3061603ec18d817f08060ff42618b5716a20f3c2f48508824702945a2819d21f504160ce8b4f019a2cf4074801f0046025c06280cb01862d4c206840916ae31b45a840a582ea06745a780cd003e008c014809706420ac419f80a51692048c11782db05ae041422d81ff07e6101420180c316b22d5c3388a9e83ff033459e81a700fa0a640748cd719d20504422412382ea03340ce81ff06ba2d4c0ba832105620cfc0668b3d034e01f40ce8b4f00a60a64074801f0046025c207901701862d043b280df0d0e2c1c34f875b027e100c091867116ad0d7611880a5169205d419082b1067e033459e81a700fa06745a7805305320fdc34d86e50bfa0b02052c17506420ac419f80cd167a069c03e819d169e0a64014835d16a6029468c8775057a097c5a18b5907ce2c1a052c07d019a2cf40d3829902ea0c84158833f00a606745a7835d16a60fdc0528c6b217a0dca1aec175033a033400f8023012e03940e781fe867f0674066817d03fd0c6e0668b3d00fa069c14c805306350c865a58175033a2d3c0668b3d003e008c04b81ff056605f419083f307ee030c5a980d50eca039406f8b410d0e2d24583869f1a6e04fc16d8554864303340ce817503fe0acc0be8b3d034e01f45a78053053203a400f8023012e1a6c34e875b014a1c0438a868718d603fc3288b570836030c3b2839306fa0d045a883210cc61f0a190c321219507fe5ff8eab0ad21884082419d83fe067407f8b4a833b033459e8053067e0e645a2835d167e069c14c807d0aca2d640ce82270ace07fc16d801f0046025c84a832f0cc619cc2e784170e0a030c062869c86bb04040818378841b03341708b3c833b07fc0668b3d033a08321a8c89d047a3a820cec19d160e0cfc0ff82db019a2cf402980290aca34646ba822f16b22d245a382b10bee227412b8b4b035a39e43728da0833b07fc0668b3d110e033459e803b1682068419f81ff05b6014c14c809706a208c41ae86d516a6032c1cc8b450aca097412f8b5902822d0c5a485f501a206746598b4700fa1eec59f4399819a2cf417081fe86bb02b41538227055a2d245a28b47113a43da1a8c1ff05b6033459e8019005201d4056822f04190cfe01583f3070d0c765a58e5d168d0bbe0668b3d003e008c04b8dcd01ca2d2c6af82e3168908361708b4483ff370c20b8b57019a2cf41f981af08162d4c06580e9053210445a8808119ae04ec057801900e61d020d5c1ab00cd02ee11e80bb0357001410b41a9848a1f0466c41378d4a20ba07fc0cd06b903ee35787011bc10336066813716b20acc5a282af168e07a41548b49113a0ad45a580c101f62cfc07f80fd0532156c5a7823f09de1b3410c4137819a)) (q (ReplayFast.packedGroup 6 0x3ee04b80c501962d4c3ea889d1692073c5ac878101862d3c20480bb06822d4207cc7d5113a2d240658b530136031404b805d054a097c6af81cf0d461e04583840916b22d5c5a78b510cca0d0405d87130ea230a42c88593168e07cc13c4089854a08bc1758b3d028a03e45a78097067a03ec5ac80891be2031c1b940fb80ba025c07d87d500ee2d4a07dc0cb07ee161a07cc2a5045e0bac59e82e50c8e0b6c02e8007012e15941a7837916b212bc04487d5212a2c1c3c0802f028a09645a9803101960eac1a68d590d1e1a4459f87630e62378c2c5842b16aa150c1e880f9169a2edc20884d3078d03e6232836e81d3386c59f40cd83162cfa05dc39b1ca9029604b805d0d1e1b943ea80c31abe0acc5a48b59113a095c1bf407781ca073a032cb07013a028405180770faa025c03282a90d4501de02e90e880cb2d045838b4900260fcc04b80c300ca2d1403b80f9160e004c09f855480ef2c1c0328b4507e6025c338850716822c1c09f81190a3a2d540b58565169e0e6c23c888280cb027405080a3179d004e15982b5168a3a8c5a54007812e008c00f802b019a2cf40ce8b4f014a2cfc0808103000e0fcc202840307fa0fdc5ac8b5716a22d4c26883cf078e166c313866d189a14145a0851d1f7a2d5415982a9056a050c5a28b49169604d47518b06800f029459f80cd167a0a64074801f0046025c07f8b57002601dc07d8b5902fe106c061800716a603546c080df16822d24583813f1d69001e03b80ff16ae03ec5ac817f020a004c0668b3d053203a40038b41034205f2003c06500ee03ec5ac817f01fe2d5c0828013000e2d140ce8b4f019a2cf40298299003e008c01d9013219e2c1c5a48da302461c4c38a8cb90d2202ec08d806a824706745a790cf01f62d6407f8b5700ca00ec58380cd167a0a64029801300ee04140bf8da30f4e1e945a8406581f62d640038b4501fe2d5c00f8023046201945a0803b20262c1c11e8b4880cb01dc07d8b5902fe03fc5ab8105002606745a780cd167a0a64074801903421dfc0328c7081f703fc5ab8077020a004c0528b3f033a2d3c0668b3d053203a400c801f0046025c0918b491b022d4c07d8231024a2d040d0877f160e438406e841319922d4409d808118e1049603b80ff16ae048c5a48013019a2cf40038b45020a0a6487c90d481f701dc07f8b57003e029459f8123169236045a9819d169e001c5a281050026033459e829901f606845a0803b04e1048e0ce8b4f000e2d1407f8b5700ee041400980cd167a0a6400f8023047e03ec0d08b41007637dc58390b516a501de0098007168a06745a780cd167a0a6403b812502462d6487c8b4b054e0ab45a48b47047e428c66a8b530d9e1c54739909316a2140c5a641258182004c0038b4501fe2d5c0668b3d01d20264065889d16a62d2417782a3025204dc5a341238026001c5a280cd167a0a6407482b5055e2d2c5a381ad05c635c203bc013000e2d1407f8b57014a2cfc0668b3d053203a42688b51010201dc0918b59056a2d2c0d68d56824701dc0528b3f01fe2d5c2688b510986004c0038b45033a2d3c0668b3d053243e46b28b4b0b260ab45a340778182004c07f8b57019a2cf40748099019622745a98b4905de0aa4151812916b22d1c35087190245004e0038b4501fe2d5c0ce8b4f019a2cf404b847916aa004c065889d020a2d4c5a480c10a3a0bbc15482a30a022d645a3882f17ca048a009c19d169e033459e847916aa001c5a280ff16ae0a6400f8023002606840d68b41169600ec0ff8b0716b201dc6fb8b53219e090481d407781820ca473a4013819a2cf40038b4505c204945a5819d169e033459e847916aa03fc5ab829901d201dc0098b5902fe07fc23b8cd6824b033459e8007168a03fc5ab82e300ee004c5ac817f08360a640038b45004613ac66c401380ee001c5a280ff16ae029459f819d169e033459e8053053203a400f812519f2335c66c8cf51a1204ec11f821f1692004c0f28d8106fa2d0c5a9839518f22c1a092c19d000e170407f8b57014a2cfc015801f0046025c03f8081168e2d4420984d1079e030c0928a9e80ef001c07f8b57014a2cfc0ce802b012e030403b807f01022d1c5a882af09a20f3c28481258b423c8a03bc0771692001c5a280cd167a014c14c8cf91a120a6411f821c80ef001c5a280cd167a014c14c82a3168e01fc65b882e80cb04ec03b8b06800f03fc5ab800705562d1c1598b5900fe0a641528b49113a033459e805305622d2c0d6869d0e3e048c3ad86b90d361c0406080e9012e01945a0817d035a1404284850b0cc6074408f831e8247029459f819d169e130c268878b16a1019600382ab168e01fc14c82a5169222740668b3d00a60ac45a581ad0d3a1c7c1598b59018203fc5ab80a5167e06745a7806508f22d5428f81db18c62d44261878a80cb00ec5838007054a2d2444e80cd167a0ac45a581ad05562d1c03f80ad01fe2d5c14c80e918e204ec69d8146800f029459f810302020834003812301fe2d5c082819d169e033459e80e900520194583839507021c4438a8c6b0d22091c11782db028a0492123c19d169e0e540668b3d046204760a2806a800f048c07f8b57014a2cfc0ce8b4f019a2cf414c847916aa001c08e824716b20194583813f1682147c0ed868316a1091e0528b3f0206) (ReplayFast.packedGroup 6 0x2d14068809b0132032c5a9807716b22f1c36586ff024e102c3c082a7058a111c5a582dd063e19945ab81350a3a054a093c0851692025c3ea812705864382093cb4f046202145a482611686097c5a280970faa016406880cb16a601dc5ac8bc70d9e1c540038409081a2d445ab8785167a08d409940d1810a2d241308b4304be2d140f282310faa00ec5a08059000e025c06890e107e6049c04f8561053e0a7414b8b5316b22d2c5a3823b02fe106c5a78b5116ae0e4c1a0851106fa1c44389874f1972086c16d90ed09da13a433184c51a222cfa093c7d5012e02145a480d121c20fcc12f8b45046200ec5a08059024e2d6403b823b08362d4c5a78b570726069468a41278faa025c0428b4901a243841f9825f168a01541308b43046200ec5a08bc71a12049c67c81a516ae1034844841716a608e45aa41278b8202045a884110ad903460428b4904be2d14118803b16820a3415482a705462d645a58b4703461bec750408584621f5402c8097113a02145a980df025e102c061828d02b62d64093825d1a822d1409d8055033a03441bf8b570dc21b942038d091c0e1a6a093c15b16b21f5402c808516a6037c04b812f0816030c15b823100762d0c0af81271689057e2fb828d113a00ec5a081e5043231d4684827f0dc22d1c3c982ad1695056e3ea8059010a2d4c06f8097025e102c06182b516960acc5a282af168e08c40038ce5218904be0428b5301be227411887d500762d0402c8007012e2d3c0978b59081e030c15982af056a2d145a38b4b00fe07a40d18bd307fa100c5a88b571b22339459f412f825e2d3c0428b53046200ec5a085f7052a056c1828c49027604d45ab81a503b640d40d5415b84ba056a097c08516a62d3c44e82310a1604bc09d8c49169a0e3419e815f16b20dfc3858e5482bf142c06f889d0faa016404b840f01860a3415982af168a2d1c66a8d090dc2211c160412f969e04bc59e808516a6037c11887d500b2025c0e0815f00fe02045a38b510812030c3d482af0ad90706201813516ad057e01d8b4102be2d2c149805701be227486986dd03b60dfc2f88f7916b1057e02b80df113a1f5401d8b4100b2025c85b8d8b16b217dc14a840503b61b7c36e87190e2e1d6c2e781a5033e198c5ab8b3f1896103428284c31cba2d443c58b46825f0adc01d833900762d040d0808516a6037c44e823100b2025c85b812f168a1584170821521be3362097c09700b2037c85b82310faa00ec5a082b10d2e030c5ab840f106a2d62042c23100762d040e08b4502be2cf40d08141025e02145a7412f8bfa227401d8b41041a074435f86e51b421e4c0978b46841b00ec5a0851101a22d5a042c1c1168a00ec5a0815f167a05040d0825d1686227411887d500b2428c0428b59169608342888b57176a0b343f9420d87260fdc0e886c121a1057e080817d00762d040e08b4504ba2d0c2fe889d046204ec0af8b550c9a08345a790870e5a1bac184420d96aa0e9c20e803b168203445ab852b07f2069411987fb0ff232cc5ac41c18bfa08c400380970522070459e817d03b61b9c3988bcd16aa0e9c868813905ce04ca0edc89d0581073e14883f7072643443968cf51a1236da0e0c291113a08c401d8b41034207045a783f7072634520e0c03b1682068414880550bfa227411881c11a860fd485541c1810242aa0d5c89d03a1067601d8b41034a2d5c844813502a7054c5aa417f882a0aa4870417d80762d0400385110a2641f45ab416b87ee0e246ce412580762d041fb841b16ae0e4c28890d082072d3c5a2829101960fcc8518b59082a106c5a88b57072634540038097034a06bc5a08b3d0076040c58387a70e261c5465c869100d606ac09d812482870eac0a14147835e06c4368414380a2020414a83f31aa21f1c7308031068607c209bc6870d3e3334074412f83e6320c5a54129800e025c23c8b3d05d604e2092c2db0261048e20e823d0522227485490af16a1046e59e81ad1ab50416299855681f332d4583409d9a622d2a030c05b018e2d04030889d1692032c5a9809d0136025c3ea80ff0f021a8c07d8b4f16ae1c4c1cd8cb90ec6040c07c8b5504b219343b0858d0062001401b854304322d0c5a281eb04b6083a07cc0c71682057407c4103800e025c23a813302ba2d52077c7d5113a2d240658b53012e018407f8781169e0e6c04e809b167a1d7c077847d16ae1a8c02e8259168a0b840e0821c81df1d7c59e87d5113a2d240658b53012e018407f8781169e0e6c04e8099013603bc5ab86a3081a01745a284eb21ca438c1be40ef8ebe2cf43ea889d1692032c5a9809700c203fc3c08b4f07360274077839b0e221c5463586911d62000c86140f98faa22745a480cb16a6025c03080ff0f022d3c0638b41013a031419a8b4b04b2040c5a2805d01f2073c3518b5916ae19e4097410384b20e6c0e0904281ff2c1c0638b41113a2d240658b53013a0314003809701820aa415282a316b22d145a3824519aa1b3c38a80ff169e0e6c05d81c106820cf409d8b51169a04cc1f281470a46110207fcb07113a2d241528b45048a0a8c5a38cd50d961bb41538b4b018e2d0407f8101027605741af8b548203001c04b813281ff2cf444e8b49054a2d1412282a3168e335466586870d9631ac1538b4b01962d4c0a28de7000601a41d28dd71699))))) (q (q (q (ReplayFast.packedGroup 6 0x1a3c37290c880cf07ac001800d160e095c01d82ab168e0acc5ac80c1016601740038b510b2602946fa8b4d009e00bc1a18349169e16ac1cd8227120500ee001800d160e00ec5a7825300cd00ee01d8b5300ba025c20587d50185019e0068b07073600ec5a9805d000622740068b07012e1f54061840f16b2143c84f403b80ba025c3ea80c3001a2c1c1d580030bfa095c20e889d056e001c04b8067169e159420b841116b2181c5ab8b51120a08a411181390076050a033c00d160e000c8518b59082a178c5a88d530e261b94826868880c30a3c03c400380062d2201dc1af167900868778b408007000c02f805d00b63b9c7ab800300be01740068b07169e0e6c5a2805b0fca2cf2001c00d160e09640018b590faa0034583809700422d142b6829f0076358c0618b4701fe0a9c03f8cd516963424665868700c201ac09d8101167a06b417186fb035101860068b07074a2d346da86fb1cda2d5a010c00316b21f540068b07000e025c6af83f300422d3c755839b00ce2d4c204840d0a9a2d445ab834101761c5434880850eea2d0c01b806100d203bc04cc13b026102160068b07068202ec38886ff01020e6c16d81470cfe03bc175809c80cf0034583839b0faa001c065806116861dd40f586471ad62d340b580390e2a1a443df402187e60a943ea8007012e1e0420b8411070a2d4c5ab8b5100ce00c40f8822b0041019e040800d160e0a943ea80970f022d4c1d585f5019601443df868f0d221a2c3b187310b1e1e5c21786491682142c2868b55097e057459e81af05b24352030c00d160e00dc6fe8b5108120e5c5a9403b853e1f540068b07012e03041f9803b00aa2d3c3c08b530bea08dc0f48b471cca07945a14055873619f201dc00d160e001c04b80ef01f60184389813b1972351409840038faa025c15480c3012e1f5403b8b53001a2c1c20a8b5108322d3c6a987150d221c4c65c8cf50102106c5ab83f30756032c01d8b450ac6000c12c8066800700345838007000600e401b8b4d16861dd40f58d6b05b60ba4361403b801a2c1c0038097048a39b42a4806b16960b6c8778372801b003401d80b1169100ee04d8b4f010a00ec04c8b528077003404d8b4f00aa2d643ea8059012e0fdc1c985fd019e0acc0618415024a2d4476a872c801b03745a4825500aa2d640688b450ac6157406e8b4901be2d4c2fe809b169e0e4c1fb803b1682025c0068b3d02fa434439786e50f26040e87a8b4a801b03445a280dd1692037c5a985fd01362d3c1c983f7018a015c01d8b4100b2001c0d0810321a21cb4397872b19ea1b941be816b07021e4c0068341169a2d2c3ad8b5100861c0c7f5410380aa2d6406f8b5301ba2d2406280af01362d3c01d8b41012e142c2888b5702060a4c5a586710a0d040e0d0839307ee015c0818cc70eb600341be41038bfa3412068c09b169e037c5a9839307ee03745a480c5015e02b43ea803b168213ac14881cf02fa2ddc68a40cf968a026c02a8b590faa016404b823f019e030c207810316a5033e11f805516b200ec5a082af056a2d1c5a58cd518e61e4a058c09b169e01545ac80850faa00ec5a08059012e01dc154817f16a6030c5a880cb07ee0e4c20d834116ae0df40d285110e2233d435e872d03a210a409d8e610086332204dc05516b208ec5a4809b01be2d4c2fe889d0faa01640038565168a0a4411f80b10dc21b9c68487310432078c0f28b43008200bc1a1834b169a2d441ce88fe816301545ac823b169215945a2823f0522026c06f8b530bfa076a04dc05516b208ec5a48419010a1f5401d8b4100b2025c061828d05660abc15a8b45168e2d2c11f81e9043234243708d85040501e613f82be80ab01e45a98055169e021404ccca7169a0e340428ca701be37045a1907f049e3e24480407980aa2d3c8518b4901ba17d40428c55210a2d0c127830480ab021402a80af081610445a98b5100f22d2462a9085169a0fac7308f8920fe0e74524407980aa10445a8808100762d0420b8b57034a102c5a985110bea032c1f980af0b82021415b82950c0e01e43da842d210a398203cc0af010a092c101405580aa210c02a87d5012e03746af80b1168901563ea809700aa2d1403c8b4901ba357a03cc08500aa2d14531803b168202645ab809b1696068c03c8b5307f6033a03cc08501be01e409d8134819f17dc15b85c1010a2d4c30387b70f6a32ca04dc5f7056e170404287d500762d041588697045e2d4c3038e57083e0fec04d40998bee0adc3ea80cf0b82021401d8b4100b2025c20381a501322d2c15880c3045e037c20f8b530c0e026e3db8cb28133101c33287930b9e1c5c36e40558faa033c01d8b4101322d5c0d2809b169603445a4889d0bee01543c940d181322d5c04d8b4b0cca00ec5a081a5080e1f540678059012e03746b18b4719aa3a8436780cb0e0a2d4c3d58c288137101c3ea803b1682025c4918b49054e438204cc7d5019e00ec5a08097013202840d1819f16962cfc84a8e1281331f540678099169222742fb81db00ab01543ea8059000e1b8436e8d091c0a08645e38b5103c62d0c1a58041005d02663ea8059012e03746b190e1168e0a9c5a582dd19aa1b1c38c80dd010a001c04b86c9167e062c26184d116a2100485d8790810b1f5401d8b4100b2025c11880851692098406e825f1686) (q (ReplayFast.packedGroup 6 0x386a005c00900022d14010800b1692000c062800d160e01446678031007200dc0308b4c8043001c03e80e8800300345838005167a0514004800100aa1a1a000c201000603140068b0700c600ec000802080ab1a7c0028b3d000e36ac074403b8006001459e81a1168203540d78b57018a00345838def00d62d348678db5169d00861008003018a0034583805119f2333c6848ca48017001459e800301c22d040d080e516a60314057800d160e01443ad8ccf0d0e00e40358b4d072a0a12004c005167a000c062800d160e2d2c0d68021169203845a0813f00122d1412285708013001459e800d160e000c0108b4901c22d0409f800b169603143ba8b43006e00ec64c80630012200a01dc00d160e1dd45a180370006001459e80e1168204fc0728b53035a031402882311aea2d1c771868b06990086005800d160e0084124823d00aa2d0c0f58b448043000c0628005167a2d2c0d6803b00422d141718cd88043002c0028b3d169606b40068b0700a2000c062803b0eb61a1c0108b4d00be00c401b8061968607ac00180a9014e00345838007005e3fac1a18b5119a22d3a02fc005167a2d2c0d6800d160e014400180c5007633b2010c00d160e00e4010403b80162d2c0028b3d000602a40068b07000e01fc040800100122d1c5a8803b168607b43ed8b4d00aa0084343869f028a379a02ac003015a00345838231047a08bc5a24021800603140068b07000e025c034806301aa008201dcb4b001a2c1c0028b3d028a00345838009000a2cf40d68003018a0b7c01d400b80162d2a01dc121197a409a005c00b00fa2cfc00380970305002e0028b3d035a003458382db001633a45a4401383d635aa005c003018a00345838051000a2cf40d68cf919ba0b6c003809701c22d0469b90c4800b000c06280a9014e00345838007012e04e4099813b0dfa00145a7800b1692004c5a282eb05e20ba45a5803b168607ac6b58df1169900ee09d800d016e2c1a009c00b16920a440068b07047a00145a78007012e04e409986fd0006031402a400b800a2d3c0038097027204cc37e813b05b6000c062800d160e03945a9839500162d2c1758b45048201ac3438ccb1bf5002e0028b4f000e025c09c81330dfa0b6c0058b45000603140068b07053a03845a081a301ca2d4c1ca81a88017000c0708b41034600145a7800d160e03945a98395000e025c09c81330dfa04ec06280511be21c1c5a68b51206e33bc3458b5921ae0b62002c007012e04e409986fd0276000c057800d160e00140338da70016039c1d990aa8017001c04b8133027604e400180c5015e02a40068b0701ca34bc5a48c451ace0a4c29d864702062d12002c007012e04cc001800d000a03540b94005800e025c0998003001a002c0028b488017003420e8007012e04cc00182b703b2039a002c0e102e5000e0068b07000e025c0018061169e00145a9800b0026105c20c8b5716b206940d78b41167a00ec0338b55075214346e9403b801601845a78013082e2d5c0d78b3d000e025c818401380c22d3c0068b0700762d140058079167a06b45a5809700be39745a380130d0e332c3de4079800600ec5a28291001a2c1c11e8007012e04e416d80131cb21a1a009c00516a601845a7800d160e000c01d8b45047a01a43e5400b800a2d4c0098061169e017c001803b168a0a440068b07047a227404b8079168e02145a68039073e01a43e386870102002c6658b51042e104472e82dd169502160308b4f068601845a78387001a2c1c0288003113a00ec5a2829100c22d3c2088b51047a105c5ab8e6f0dba00145a984191ca22d6203cc013000600ec5a28291001a0d44583406980720e7c3df4005802601845a7805f000600ec5a28291001a2c1c11e889d012e102c00287d501860abc5a38ea1000a01845a7805f0816025c3ea80c3056a01e2002c06916a22d640308b4f0816025c02f800500f239745a3859300762d140f4801300060a440068b07047a001c66a86c70d9e33c438c870504ea17342f8844307a20edc2618179019900160348b51010201845a7840b0026017c001803b168a0a440068b07047a227404b8ea1063a004c001803b168a0a440068b07047a22740288007012e33fc66c800505b60b8c6678099167901e65a5840b012e06c40d18b571682316429087e90a0d01a603090ac802701845a7801316b210048554013802601e45ab4013800600ec5a28291113a0034583823d00d2004c08d8b4b00c22d3c02f809707f2101c1ff8b5316b22d4415a8ce2802701a459e83f300c22d3c02f8003001a2c1c04b86fb16b202145ab83f907fe2d4c5a88ce30026177c69f8b40810b1bec5ac807980d22cf40508061169e000c44e800d1b6a2d3403c8b5316be019203cc00d160e0284001803b168a0e7c0914069800e025c03c4061800e025c03480a100c201e609986fd027101a60068b070006227401d8b45052208f402a406782ba04ca030c00300762d1400680f8807700ec1598b59000601845a985f9056e0034583860704ae0eac113890480c300ec1558b4705662d64001889d001a2c1c12b85f700ce2d0c68180610b22164c3708b510d163cd46fa8b4c80cf000c01d82b316b217dc0068b0704ae0aac5a3805d000e07ac03382270fb62d341d280691fce2412034c00d160e227479a8b4d1bea) (ReplayFast.packedGroup 6 0x74621b8608839f3a0c74e41bd837a38520e0c3170ee506ce7e2863b143d06c61d88952835f20b456041ad82160434017412b82563b2a002c0e3000906ae31b8f5a83530efc83a40c9819240e20d0c1a10fd101c60ab8070834b18b430c41a385ae3f820d0cb151f61067e0648dfe81f703ec700419d94be29c42718a66832b012c64d417d83a60ce20adc053035a1a6a094c61d1dbd027e314849d089e1e3c54b874b013e131a03fc07f0625049e21f8b008247138c6ef411d8252279c4e0899f023a27a40be89eb024625e431c81270b8204944eb88b102b6138c7ad879d0eb2117c65089b30f72218a08ec99f024a275c253817d13d6048c4bc86391382138c08e412382fa27ac08b89e9024e170409289d7133e27047bd841d0b0a048c3044127824e277c0ca8e3d0d0239c42988647009e349c2b54195824e277c3408e7103131814301877502ff375c2b64127824e04944eb89c102fa3bdc4f589351eca31020bec7d70fb2406a09bc4e3026d054e2ed8ee8823b04944eb89eb023a054a0bcc4e11bbd05ae0ba84da82bf16dc3d6415b824a275c247899e80bf06e402f415382a6071c19c83150c1210746ef41538a2e1d4c5598b88828f08ac0fd41438c5a38c209fcdbd1b8e11b209bc31719f904c60bb8fa0824b049464889e713d100162078004825f0dbc5d84125824a04a664889e8824b04dc4cf8125025216140918130824b267c0928485095a04bc2934137824a203a098c7d70fb21824302843d086a177c061412f83ba218a094c125026204940eb8529083a269c09788b10c523bdc094412f825e26cc0928353026e269c4cf83570d02277a09bc0bf1ea63d5482384b103663b3c1e7845500c63ed2097c125025e3d1c4d3813183ae3d52097c9c11dee049422681d71eaa3d0c73d41258fb204943eb8437134e04bc4d9841d192224d480d899f06aa27a43148ef7100222c2097c127024a10dc4d3851d083a32444f48629116204bc49a8ed9011a2b8c0988e47026b0d4c4004131939a22c44c5818702ee2dc2097c125086e3d0c092843709ea32444f489c1139a11447c889a7116218cc093899f083a18a426e878f0e7e12041c68128824f049c4cf4129900224d2093cc9113d212544e04125992227a4304811d823a048e16588e682430d9c340411d8b0a267a08dcba308861492088cd8909b1040e0468c3b051504062f08df281ff18ac3168a5681f703ec24a889081f703ec24c84a514a103ee440848b110503e6834860880ff01fc66240ef9c062fa2074c04d08d20442073c3151d51038600886211c6d001e003856a81ab123c26f8d4c81a3190c27b85eb0ce5033e64f80cd8f321bcc3a286170621032e0c18189037e1352062cb2d07aa2caa059c7c917a102c605880b3121902ee1a78386816f00a40168f150e720dd2059c90901620d5448040b19dae2422024c0491b7d02a62e18faa814b175477440a38c8619da050cb6917de0a0c5f5409f87a60f5c6a6409d83ce0bca04dc5971d0a0c3a04cce29032902460228090812f241c2bd8a7c811320b45624085805a09dc13e82af115d01e62d787d080d7175433a406988aa2ea2033c36908e101960fc894280c700ac00e810e80c301845c6814d163d018609e81451631017e637850680ab187431282f6807716c41d88e0f1d1500de2df8f3c806316fc0468288804309bc8244013838a141a008c3c30b5100361f482fb07dd002e32d80098c5a3f32003c6230c360bd2002c2b51cd1000e1de8df28003001459e8007110e001c16d803b168a000400180090eea2d0c3298b47059235d2004c00705b600ec5a28005167a00345838009168204fc00080a3000603145a480e7052a0a3c0058b59168e2d3c2c4856316a237c464690b2800f001459e800d160e00245a0813f0002000c062800700222d24149800b16962d3c1cd81372071004601d8b450002000c05480a7001a2c1c0038011169600845a3865305362d0c5ac877503d6096c2b182e5002500860088b4b00762d140108005167a00345838009168204fc00180c5000e07cc70d8b3f1ab200c401b8b4304b60822008c00301ca2d4c01d8b450042001459e800d160e00245a0813f0002028c04f80c505420cec5ac80630d0e00446ec403b8002001c14e8b4b01d2001459e8001000602a42b08b53004200345838009168204fc0628dab18d61a341d5806a8043003435d40098002000c0068b0701c22d241488293168a2d2c01d8021049200245a1403b8002000c0708b4905262d2c14a8b5905222d140518005167a0034583800b169e00ec34390eb025211f45aa81ff16ad00ee00180d5001a2c1c0708b4900162d3c1ca8005167a031408e400b80020a545ac8291057500060028b3d000603140068b0700020284005805501a9002e000800d00be000c073800b16a200ec856400b800a2cf4006840107fe002a02fc0010142001459e8003018a003458380e516a6015687990e88077001459e8003001a0fdc202840316a60354005cb5900ca2d5a004c00303d608c432380a9014e0034583800705ca35ac1298b4d01122d22000c0030152029c0068b07000e00240008b45001608c401082e505da094c1268b49168607ac009c01301122d32010c231001a2c1c65583e08017001459e800d160e05140058005167a069c59f8009000e))) (q (q (ReplayFast.packedGroup 6 0xf0c79b41e782ee079a054c26f015109f66ba9000843300144d241f784323e6a002c63d000905ae137830c81f707dc13e40059346267400280e78b7a24aa002c0e702a60a2c4ce862901ce001414a89810f0e1bc44b582d31256266422980fb023a14bc1378e3b06260ebc0b5428b9302229c1458451132d0a2e314828b01cd0c3e1778338861b0ec42288177191e132a185c2c90586030a184c3271dd201dc19c43058bc214e40808643102d0bc6033802e846f019c15840b3866a08da02cc0b3028a016458883d307b62c3a177c32705020aea176c4f90ced0ba626f8c9685cf0ebc6f9426584ce09940218dc8817715bc7b19079017501a63108068842b18843128214810f035c0494015802a021a124c0150491091e00a8246846f005411b41ad802a06b20cac015032904ae00a812a81f3005407c42e5802a3d4205bc015016d0b8e00a8ec885c300546714077802a01da16cc0151fc50b1600a8e1e858300545f142bf802a3fea15ec01520cd0aee00a9010856b005480b42b3802a3ef2158c0151fad0ab600a8ef0855700546fb42a5802a2ed2151c0150d450a8600a8c88853f005463240c3802a030a017c015005d069600a8c34823713cc71540ff89e6304c7bb84d8800b420400240fb9b9e0682004c5bd127d00166488981001203fc14a899d000a046c52e8a830b6a03ec26e84f314ee2954532844d0ed639ec3aa83530a2a10742248a81129609bc2fa807881f703ec40489ff05a6297414a8a5514ca113431d81a481f71ff407d42918c66113416981a5852215142a581a483cb0f0c0804005800a297452d8575133900161b78005087e046c5278a83053229dc21284b714aa307a08dc99d0aea2682002c9a10012001424284f3133a03fc2ba8a4f053216d414a8e7b08960a5c26a8a81075e0a92002c4f3000a046c30e8c0a81f72074052c0150c8603445f14009802a039c00481170502406a004c9950012039c0528a55090a10dc29681dd01f5029607380a50fee0682052c9a301fe039c4c0844f133a229c150829f014a079414542a1889e0a541698635125616f42a38a96853f24f42de828b852a0a2a149cfb912d50a2e4ab8130811f023c00e8c6683cb16f42d7894681cf18f4032409f875e0402032c1e51339002631e800901fe01945228a4f14422904524844f0bb6203c1508ee909ba292c4fa852f0c6a204c45d406580120dbc07f80e70516190c2ed880f0fd23ba418a829f0796027c53589f905a6019204fc7e9062a176c774809f14b227dc16982a2813f203c26e844f013e2a041d884c70e921da4149409f889e0d6c3f483290656203c26e85db1dd216ec14a87d50af609ec04f83b10a5e131c608874704de24f416986350ee1027e00a84dd052a240c1658607013e383453a42a383f22502145c0ff0542176c3f48ee9062a27ec169828a85431754321829f8a7241146238568852716644a5406b802a1754301845d1b9e13942d18dcd0c3601aa073ca29145a289c511835b0b760a4a004c63d053a2a4c07f8295053e29145108a410f0e1bc400481771175002614a800909ba202405180e713e90a7e14e829f14a6288c52c8a5707623bfc1378940853f0a7454980ff052a0a84151829f14da29fc541852f0762113c1ad8e7b1f023bfc325830c853f03fc14e82a105460a7c07f829d05420a8c1ad8a93052a09d41d882a58f1a165439285f507b90a8e5348a79089e22f47c042a1945228ac2ba8a2c853f15d4537429385262a5a14ec101188e415a04ac0950fde0114238429b8786386426c429994ba3f0453d4233802a1502002c01509e63a0400284f30ce508be119822e852f178440542958cba2602149ca250916288a0a1c71f077104ce32180a30ce60c542e0830f0c2a165a087c65b188503161b0846a817303946af405b9fbe04ca02cc0c51619005600a863f0c9e005200fc10f08d9005602c8015003e016c0878e9101710176226814280b3017402c82690f621f7c18180b98f42016e05c81dd00b601641498ea502d10a4e02d805903ba05c2148c5471cf50a3e58b86211c550a362458e9a851729e40fc894485130d9c753416781b6059c8428472850b14dc0f5855284e309c45c940ed913603b2141c2830322063c5d24283800206345bc427f947a15dc516427793c215fc4ce4275958e2b247958acc84e32dcc0c9818d16cd08ee7c7823b139102c612780b084c302340004253871a309a128cb7f184a0f6460d407d80fa33aa126c33d0497015c2028cf68493189c123c45b08b200ba059c7c901662d841ed8bd88077139c01d40058cee149c0028524848b2fa45eb8556848319043f6423f8cae197451f423d987a084c17a4087810e3bb211dc9dd09ce26f211cc059007e417211bc675202619da11ac0e5088d08ce4428a770926222a10fc4370c120fb406b821e845f221444b8a6509522ad20c2c1851d9a11b2111c61f0c4615aa10fc3ed1d7e0fa210ec21d152a16fc4b0421d8b7a16ec4aa421980c63bca10bc3c31be5085605d8572841f41443108e34841b06fc0c3420389c2033a100c02b003a04520cace710a620d9407b819483ff17946f941fb82ee113c0f9c8211d51033e0bb80ce83e315dc46841e990ce22d408489b683cf36a43bb41e59e623f220edcb8b0eaa18b41aa84210936118c28d81930ffd) (ReplayFast.packedGroup 6 0x97472283630546025c0c084ff04762cea0c0c2470302136a1ccc58507110e5e08e83910b6624ec498892f1252019445143918c520e441c58a97125d0e4654b8984871f3bdc08e8629071b249c2d98969124e0e2e1378e7b0c26385a1c4c00711b21f540d0811d11a623b43f388da857b15fc2bc89e0844709dc15e80071e9e0af4002817d062a001c3148977023a088c499431f8c521dac3cc8669063d0e163248008844f02b41138fc68447423c11142bd800e19242bc800882fb1f5416586090c0a0ce40be82bc800b001c32480050b0a15e44724225844a3f1a04bc7d5012d0d0e2988dcb06863d8a1aec7d50ab20d74235409d813a05a21aec455056b115c1ae422b884a397c7c685fe800f08ac00386470452372c29882b517510dee2d9894886e7195c32c8ace86c71f54738835d9ed6081c0174351834a0c820abc173194e14b2094c15702510d3e05e80ab05a10d2605680c1088908ae00385310c8e0d246548f6304563ea21a4ce71000d0cb68048f78864306b480a431d89ea14a2176c6590ed641dc2d9892c85d72e1c5fb818f17f50b161928350845b191c2ef822d0ad50ad61a18550854715446e285528513141c7fe8e1c84031f541004285850a0822100c02f058a0d8c2a8419d833a18220fac53506ce0a242a885370359067621d84330185054e322832d05d903b621e8608816312142258fba812f0b94061843b0c11023e16587d50c1238f4207834880df3b3c209837e800f09dc3ea864700de0d740478007087a10d40ee82a701860c940968811200e09c4300856909622464622820102d1001e047827702a60d7403786470c521f541bc8ef7000e170420786010bbe204415a80c3012e0ce421d8631062a253c3ca400784ee191c1bc808f000e0c8c19280b10ada03b43ea894f0c0a10cc05c40ed80de09dc1ae808f000e0c8c19280b10ada191c2b4862105d6054c04b831501da19240fa84b704e2076417084d5033909c60b68171007e313a0fac7d505461812058c7d50f021812003c27701da191c047835d0c921f54003822d0162064421d86050186074c09690070ad212dc6a78170816301bc13b820b01da023c0a98649081a10cc04b831d06de12dc60280b1182d03b613b81530c8e0de477b808f00de18a40768315064a025c31881f50b82103c334821f0f3210ec1a741f581da0c9413b87d506f609dc0378153011e03b404b83150c8e0de4204840d086638744a7819d833a1e0a076c08f06ba01bc13b87d501da07d430085df0672204415a41f58c8e064421d821f03a604b480380550ad20e2c6d38c69195e0fba0c8c4411a92039419c40ed80de0d7413b820b02a6191c1bc8ef7011e107416d86290faa030405780bf081217742068433081609ec70e894f012615a423d819d030e14ec80381ad01da12140ae8d4d04e1023e13b808f064a0e12047c2772106054c1ae806f0faa18241678ef7032207743018529012e106c26e829f09ea07d4047881e83eb253c1b941918c8e0d7413b83210c120b3c16386490faa064406181d3025a401c17b82f303ea0e241008239096e05c21c4c12d0c9212dc0b6432186ba0c841c0c4b11a3506460c88276864309dc84181531dee0d74037838901560c940e9812d00aa0e2c04b8381129e0dcc4df84e306410e2e0b4908508e10e2613b83858faa182415081918bba180a076c383030e0674326820b01da2e1c5de819117ed0e0e7208ebd1d9d0e0630185dd0c120b3c10f83250faa0e0465783f08703191c026846706c20ac435982f486ff114c82c421f8faa0a8483280c2811f023c10f437b854218121bccfe7187a206a1b9c6290ed61e647a68b2486bf02ac7d3435d80de0d742bc857b11b90d76430830311c90d6e229862684e341ac13888a10af62322003c647000d0d4609682f2869f253c3b5434d869a11b4235836103590d3622a81a5035a0da4239434b8a0e06fc26d419d812e06742c28579155e246a1a4c43d018501261f4804907d9025e04b85850af2248219fce2502390cf60ea81708677412c236431d8c920c74539857b11f90c762c285790942244207cc7d5086e3d4c07c8e3280df01bc13b4223930215e44c4406f8452191c165900d1d1e010418e82cb1d1e403402082290c8e1f541488223102201bc17183231666030a19ac56b0ada14ec6d64321933615e44ea431f934a15e44f240e788a6039a133c06d04cd0c76108802905aa34b2111c2290c8e1f5417a907b05e6088c20c812d0bbe030c172806f1d1d09de79882768637202420d8ee8862316fc08142c985920ce2153c323045a0ce432382a70552001a148c2d71801092e1a0824a840717b42f580c281cf3d9c0f740cf89c618a4333876b0bf617cc7bd40cd864a030a032c317201613840bb80cc8013268c002c0050c5225ac00489a5130226744cd88a7062e080c4cc80cf14aa01944ca40cf852a0a2c073878680cb18a414a8290801325ac1808065000a26744d280cf090a260442b831703ba38cc00487f50a4d033e0028301134a26741888981114e215c2588185019e2662188c629052a26044ca82918522265a067c3170c520a5406784e703ce13742dd8f53148506760ce84e109ce2982145c31715661bc43b984dd05163aa2186c4e119f90a2e0ba8ece830b114c7a581dd0962061429684db1052)) (q (ReplayFast.packedGroup 6 0x2adc4ad4349985e0d221c4cfe7208a174c79d43838bb2168a1b9c02b06e50dee32d865d14690dce1e28e9c86db0f042d4417b82f6135a0d7c5b90b7a2b2a044c82d011206bc26f8aba86c7109c501435d846a0b4606080af05a10cbe19783ad07420e9c596432f865e0e741d28b3686932a0c527842514ed09f62e9904504fa3f9a0a1c1430d390c7e2eb83c6845f0c7c117433f88d6020c0d2431f910a0c7a197cc1f07562cba01ac40b046900ce01a80330001052659b8149163d0c862068526863f0c7c254848f112d0c7e44c849715690bb61aa8c7f07622a1a15fc897156a072c46242bd84de256215bcef90836141a151c42115350a4e211835517c10a260158182850f114c143834509b500de1a98036840305cc237816f036a36f20eac5310401055e258847303aa059c0ab41d5896211b40b9816f08ae075409c428788a63f94767425d84da41220d9c6330365006e012801a849311547da41318cba04c206ac6591c2d026632e8098816f196c06a40798cb201e200dc01b016d08ee6d782be81eb187410a406f86fe0f2405f80f500dd08ae05f838284470acc294420985fe25ea092c349024908063218248832b114427381308207040c24e84ab10dd06266308830830307740b9417d8396146a092c40f0bdd040e43984a51415025e65385588077062401d809702fa001c3248103001204842988125052a18a43c386f1032a190c06881811256229c08e898113320b4c13781770625065631480970206049414a87871566062401d8007052604744d089a518623d2a0c4c0970206049414a86290f0e1e3c37887670eb2062401d8097000e1924081800902420494326892b023a3e2c4d08993130208247754189812e0a5401d80070c92040c00481210c5204943c686850f0e2acc0be8635052a18a4326811d1f1626844d289930b86392418a822a82fb025c003896a820719340038097044600ec090868106a639c40fe810303120bfc0be41038c52040a0c4c09704461f540d082011349040e14a89fd127a22e44fa85b302063cfc400418189e603fc1ad81bd0ced025e04b857f031208ec0ca803b000e087c0c08629070212c420e8581126e26a4459813506b908ee01d81210311087e7d9897a832b025c2bf8181031200ec2988bed0c5206541d083a7094e257454688011195065604b8189007614c45f6857f000e06547c5818112a218a43b587870eaa1bc43b3811d126e26a44c68f71041309bc26e8132832b25444bd862903021e1c378811d126e263401089ee8313025c15e417f973e3a7c594839d1661025e01d8209012e1a041b683530a6a14c45f687d5034216143148ef702fa125425683a702fe3dac0d28321109e2234400883c82ff235c44f8801121505f6738803b0faa068477b86810a622fb41a98007031217742ef8f7f047605f412e82cb0c12107421e821f03ae06540bf811d050e22a445588ad190a20ea143c6290602212c4008858832b1f540d0800712fe1a04165860918920db43ea8f6b034a170400381a11df614c45f68629067209a418a8c0f0ac619a40ca879916260bb443b425d800e091e46c8301108105f6229817d09aa3a740df808f1c0508ee3ea83811e96077421e8601054a0ce2104c0970b0a1f540d08e71007614c45f68681000e08040c485dd0bbe001c47682cb0c123e9410440ad859618247ec8fa51c7a103c0568209865e06420bfc11d132222dc4d689c7127605fc4e942019ce200ec2988bed1e861a043ea81a1000e06242e085dd1efe080432b862904763e52100c45309aa136c0df828883ef40a43cc417d88a63b3c26d84f103ed025e2c28579012e23941658007023a0cfc32c8f4f02fa0c5431a87d5034218142e0831e812f15e400389768077025c4ca8097007615fc4da41818cba196451c40978c9a00ec0c08125052a025c32182230a62001c314811d125625ac4c082d303f20c5433a85c10aa20d4c1c541818afe00ec0c0822283d7044c00041818a62047449b86590b663c7c73d844d13850496092837b14fd04962d685b9128d025e01d8097000e24ac314811d134a25ac4d085c30b6641844c04097807615fc1b980070c520474619897b13de24dc33086f90042263201dc03b132a193401d8223012e1a0416586091e6a107471e85c1052a0d4c3ea81a1024a26944cb8f7b133505fe169816a81f305fc30140978076088c738853119520a8c04b8485093a03e44cd4097844614c47388ca905461a04027820903d6025c2e083530faa06841c4800705fe0e3a04bc60308663e6201dc2230d02001c3ea81a11ce216140c082010596182479a841d1c7a17041a98097048e074401d894d0c5226e48308982807728245008a11141a00ec5034247935e26c47bd89b8812f39c47b58681009e1f541238096840307f448a88f11226235447a8631062e00842d9826f0dea1be436d879f050e19a415b85c10c09060625082230d020d4c3ea81a11dee0e6471e82cb0b82182479a8181024b074463e83471d3a3d0c1c881248303088c34083990596182479a8e3d0bbe17742e087d503423bdc2508353000e18a412e861d06c60e5c04bce3d0bbe17747388681009e025c63e8e9c812f3dac3ea82010302025a1b1c38d023909763ea82230342192434084a11ce212dc79a8dd71ed6013c29880070686) (ReplayFast.packedGroup 6 0x14e40d182f90c4a0b540428067007e012c13540558c8e14e402d8b22803b0034003809d016a0c9407982cb0fc606d402a82f3200e088461e8383003a0c7a079c3251646070c404806c816b001c006809d0c8e046429c805b16460c9c03640af89fa202204ec00d0a8612fc1cf406d89fe022421f82a3045e12fc616402d84523d5c0de8b22804f08a43238b23067e3f546b084d6804b0b5c0798236802f006419d86251a5900360068007002e2a943f04017801a00940038543192201b43d98819106e20ac05a80a7004e005c31585430ffa111c21380b7104a3a244068375096e0d6404e400d81f600340038543005a191c1148291058a077455282a7025a02bc08a84310a52106c19a411583ba150c1b78299030604a404983a717d2099c08a412d8616400c061412983e222fa036c2cb06063a3c036821081f703ec094412b8cae4012094c00d000e04ec11882db060e1ba434f862b0a86324452a81af025204ac11f87870efa2acc39d8735025a3c444e2412d94ee2994542866b090e113427186371066120a095c229058a3ba41938163040504a6556857714b904663238229103502762138fca801b150c0c2800c806b04b419e400d81f602740068119006a0c9c095403582160434171812b064608a43238159006a3a3c0b28128806b334c01a415986c22ea201ac1ad0ae631a401a83ea825708a45918fd502b204ac2354119813a150c08c83270636202411482c505e614040ac839e82330274003810b021a191c11482e3058a05cc08c400d813a042c0868007043600341b6808505620572006c2410a8606bc315810b021a090409581a9047e0db400680890f0e0ac416c83af15661d0c689844b098e0c5456088271579057611081a68233090421f82a303c5027604e80fb8a8600b6165864704520c0c148826900da0844171802d17510276003815d02f6090404e8ad10a860ecc315864704520a440d480890f1a1d7407d81fd04ea0d4c18440fb8c8e08a41488249023201b4158802f047a03ea08ccad10c561df439e864704520a4412482631ffe03ec1a6802f090a019c2258fd502320c54308838b0c6e27c20bdc15d02f61914193831b101208a417a8fd51de60b1470a84db0a0105ee0038241054610fc323822903c60a44162818302f505761c4832c813b0c9c18d880902ba1404631812d01390576404831b064e19141248e4309fa0c2c0ae432d8436092429c8ba884370904829843f000e0a8c19681e3827608c416d83070dd2332c114808909fe30348218d690436306460a81e319050cb632382290a720b140b942a386922b0c1518a82825704341b08467056204ac11b40159c562c5c0088e3706be06fc00a430980d211c20bdc45302f504663128c391a26046418a848319fa2aea12fce41075e0dfa11bc2291ead054e193831b02a60c2c5bd418583ba0e047a584b1081a061411b8153061108de0ee83e70a120b14096825e82c70764164415d8672058c0ae8055046e0bda094c46b025211ca178c2290c8e0ce45918fd3211506b61968f1b07d506a622981a91bba06b4178440380520b541108d2c880313ec2f5880a87ff15e42a1838487fb12c429643fb84da0c4a00fc4bf003d0fe618a8b7a84b73a5482285d304b640021fbc5c120550b6629c82d880d701ac01d43f59d2e00ea13bc00704ed0d6e193835a86e7077c1644365864e19141adc809067f08a482f8b22847308e40218e4086070b2c806427784fa0f5413b42e18cae2002156c0df08850076016802b003a0ab213ec03b0ba638f413e4247848e0c0c78242cf88a60dca163c367067d03ee29e80fa818b115406240cf8c6e033a144c65d03cd04de31b8136834f0c9c792407d834e01f20b3c16102cd048e31b8122839f0a24717406b80d611742ea82c7059e180c170832b1a5613f414e406388a6018c0e78146868b3a2422982d886430c84296425f84be05c2037d05b1c86391c1a2806e848b0d94235421583ae1f8a0b9c45302e60d6a07bc0f70489051e0318e4081f70b540a340c18c8e320413d8c3f01f6030410a43f389623d2c1c0905b1ab90fbe136862e8413082447443e99e26238a1f3c5270672071428443e187023fcc7a5840d0886037c0ee84b11db50f6e39b8f4080c7018c03743d7866619e20b9ce1502f505be0b9816f036a04e21eace1100750f4e18b817703e50f3e55d88c51466019450943cd8bc218ba1e5c0ab1f0d0f262f485e701850f161699062878307e474980d4877f0ca480e43bd87860dda1dbcdd1007508ce11989550b6e259a1dac4b919390ece77e85af1e110eb657c8ad3072a2bda1c6c5c10f290a661c68298863f0c7c1c143a98b52168c2f48c7a874f2dac5cb8000874b197432c8a3a874330fc1098674836f06dc33b42338b7e16e454d408584660214017411b89e6046c14d8f5881c309b40ba80e0873f20a482d439d811a2b721cdc5390b4a30f42b5439988361422115c3571f0906be0d789670b6a25820e7c22b039d0b3602382cd012503b66a08c5501d90e5e7ed8eda87273fb474c8ece83ff14e40ff8c7b0b5108ae1e68c5b04563bca15ecaab057a28c21b6c53f010b02141b643918cae3552129cf6d04a6307c1c98c1c871f16d42dd8a9a871b0e341c78aa884eb153c13a438f86aa0d6454a438d86ae0d64544438b9466)))) (q (q (q (ReplayFast.packedGroup 6 0x212c07a88650b7218a4434831703ce217409481f9023900de000883b001a0ffc08c827710aa216442581fd001a214c32e80631e5a00ec42588590c5214cc6e880370751018e169865d0b7e18a418b9061006207e42e0826d003d01460f481ea808f00341238fef001a091c4754001828e324449c815d028e32444e2811f05fa23ac084800d008e26dc0f48113091a322c02880011355014626e89c50fc2207405289f109ce274402884bd171d011e0a38c91008e04844f1809d03a2018c4f6409d992205740a382fd11d60b2c4f6812100c6278a043c16313d9018e0a38c911f6d011e0ae81471922271408f82fd11d60424006898f05a6018c4f680470586021c0548162808f32440ae814702120bf447589c5023e263c169804700c627b44d5800d1346108c0b182270139058e4d1857713c502a64f689ab013a108c4d1404781a6011a04ec98f0cba26ac04689c5015238446e881ff18f614d41a9809d10020f1c0288ada8153263c046811d1fba09ec0b58b5d07262742031c98f135602344e2800d05963a5408e8fdd02d62744229805100c602545ae8c3d015105760a3815999220546006897c806f0ebc01b4147860200341ff824712ee39c44b5857f043e096c01d410982120c0445a4109801a2292063cc490a510316084896e80db25c44bf84e712e5005e006824710cd001e062803b000e00462f083bf052e190c0634007800e273c4f7898d001a25ec18b88b302ee3ebc4e14007926e001c08e898d04de22cc003811d0cb2004406283d503fa26a43148031126d001e062801107aa0ddc1d789371352001c4da88b31386019c4d04011818a00ec00b853300220abc63d83d4800f0544459806d13b226a4314800707fe27841db8353134210fc21089370fde02344b1406d818a1f741ea800d028e0824102820700d905460a880c5818a27820a8c367076d051e006821e826b198c1b382190952129c247885b0966271207acc91001a219c1238e3d0b82176c07a8868825f193c32a861b17da12e207ac00d048e0b2c3048857083a10dc42f84a7022e216a063c3cd209e30f407a902e80a33fb474c8fa309ad00e602883a3018e32c401c412d869613fa01cc03902a103861e1831701c2170414785a709ba09b43b98d21209104a61de8e1081c318e418b86690f321bcc82480e10eed03562d680d4804318e40104119801a3d3a08bc4e31a9606aa08ac00d12e1040e17f89c481f7130c27f40f3854a071421e85068013003400440939c5a047200ec00d1922268c1c2896b0602215c17f88dd134218a43e282951ce214c41038205125616e400e899b00da26543be87350aa20d4c1468996803b32444d1800d070a24ac2988629003a00ec6e8835301e62fb404988a681e737441a989a1125616e414a89951cf611344cb4093852a264c0498800803b142c64889a3001a25ac17f88dd070a24ac29886290f8a0a542428a55003a15444c98093026a229a010c021062e3c02073c00d12d502be0578103141e127c50b40c5801a0ffa060c017143902d643389db093e26da057c10310f502265848089072a2db2054ce71059603b4134409d8bc618ba049cf931341023e26e815e81130a0c5f3828316de2e6a042c65b05d101b62588351034a0912006c007001901a61e18d2880cf16fc63f835507b500be06e9084801b00bc006405d9b662dea006c00d022e278a02dc1f70cd1000604680010d8a021c023c04704d50156428888f022607a40498261107d009e01389ec805f191c340802f0c8e1a047388343009e2e42025c5bf03b5011624785bf084204aa020c533100900be1148342805b0b2c7388e3d0a6618241028bed1009009e2dc8938803f18bc08e401d818a083c15a9050802f14cc58b400d822e003400388eb0afa268a006c0070fd6003400f8117000e005c00e81e8802f005c00f82cb022e0034003893907123f740138213003a044c4db854313460d645d581d106dd009e165821506e60894047402582ee274200fcc91001a0d94003862b0a8606bc0128ad10f0e1d9c00f40259922001c2a1800d004a041c0f48647045214e420182f90c4a11c45e58264804b3244003800d06ca009c11f8007136e00342518024804f32440038543035e00341b2862b0c8e08a429c8403047e27c445a898f138a06544e882cf004e039c1a283310472098a00fc11d13da27c44c780a91271005e00b800d000e007c08b81e90596044c2a1864704520c0c747804104220b5429e82f5045a0c940ce802c803f007c00b800d000e0ed426083a503d2044c44a8025057a03045d6402d912a130401640258a8606bc23183591345007e00f8025008a0e2401740459dd20c9c05782c9079100be003800d002e0ed425d81e9022622540128ba7008a0afc573802f071e0172022c893154e072c461402f801a007c0178027209e004a017c3c31c56136430e86251ac20a6c17b402d853204ba012c00d066e0ccc178401f802e003400383b50976225408981e9003e414c27f401f901202245de40179922005c00ec5430596191c1818e8f00d201040f74017803a0034003801f0c8e100c11484bf018a005c0d2802f004a11b200fc64706b601b40a38287099e00b200ec00d003a012c19280bf0c8e08a408c8fd51fa6007c178836900ce011411a83f08097015419886470452) (ReplayFast.packedGroup 6 0xc5c006801d084e123c02181170a2a17043aa87450fe232440608a14816717c40598123084e0072059c5f1091e0072057c48f025502a664880870be2142c52782a3091e048c18b800d1409021e32b8086814f109c2478514804700a4011834d1afd02963158d968117022c0e68196813b0c5c75d409b801a3f3a04bc5bf1e81020e04181f4800f001c4f640038bc6000a043c491019d01ce32d819480d716fc5f0405d80ba32444ed4063802200ea02ec03b07123e2a02ac00d07d1013e2dc878e806f3a04030900f009e13cc02a80ab103a0a5c01b80fe80ab0154027830e80ab403c2798e8101ca0292027c4f3017e013c80784090221013e05f84f3022210541eb40438b86045a018c04310ca1e8c0d08030808b16dc149403180622194021cc910086219a018c0f510b221a4027804510c218a432483d500ba07f408e883b008a218432b884b006201541f7405d90ce164401d405590ce174c01d4045808a013e6488866808b150c02240438afe215a01bc1cf1b1100ae02a804300c6017426a84f30086018c02e8055006e00ac74e40378086018c02e805509aa13c427a8c03009a00dc17286090c0a03cc19c4037809a010c02a806300ba1354006804f0a3a10f40358397006d01ae6e08096809f018c0268e710d02013c04d837080ab3c8402a405d88a60d1a02ac063009a01647cd8e2f0a51010e01b806300aa12c41a38043009a14c42a9855100ce31f41b88be902d232a41658b7b00ba172a033cff10aa5015602a804d0a4d010e02a8063009a01ac03385530ab2188c30d80431bb612c4293406780d60154031804d00b2315425a8527096201cc01d811d134627444d58939136e27141d8806680e7182402c803b083a018c02c8965119e231c46188c1117e0bb4462406b80aa013407680c70ab1015602a86050c1210f43ea82a5009a0ce202ac2cb00aa42045cc804d00d6180c0e1851d04e200da02ad081153e39c46e0807321020e6454f8087013a070c7388063009a324407781691626015204ec04d01370ff401b4087a102106c026851d0c020f9a039c059007501ae54f8d5d053d018e738804d1eaa10dc746805900c60fb41dd8413063a0a840e84063886e33ec304404d83ba00da00bc04d002d01667fc8e94808f07b413c8f831e05000609d8001008d013609d8046800304ec4d1800d12fa01644f88639131e0c5c00082cb0c1238f40268109083a1704254817d1c9619a2000c00d12fa01644f8898f062e0b4c000813b1346018c4f189390c7227b402684a9084e05e409089d11e1604a43e7811c800304ec4d189ab00b227c4006897d0c7224e44c78317000227b4211804d0952048c4e240018b7e04ec1658609000201347ec8109059a01ac07181cb0739018e03989ed0712018a039c05913e224e432b8073135616f4315810913460234115407380c600344be805913e224e44c783170b7a18ac31c807302760002039c9db061a03844e8406b8cae0e343024063801a25f402c89f1131e0c5c16989390b7a04747e1852f013617042e18e3d13d901860ef81d7077e03440614059827600344be804d00c601843218939004e263c00883a11fba0b4c08e806b00b20f0457881cb021101664c780590c16184c330878d0f1e1be43b4873f0266137464389c480d7018c030813b00220474006897d131e0b4c49c8fdd0c860e8401383bf00b214c4000804d13da1f840e380b300d60c5433a80a30b8213740dc82ab1ce2154408481e103fa09a42b280730c161dbc01880b5026a26aa039c0d5075a268a035c1f90c162bd42fb809a80c71f840d04061827600cc180808680b319744c7404d806600dc648885f0602276a019c037006600344ba4033992200cc0a88045801a0ffc7a74033992200cc0228037001a011c0268e3d059618247ec840f014e06440d08cac809b0114019809d006e003421f801d0952018c02c80a900c202bc5dd806b009a366c0a780ab00e62cda057c14d02962cdc34c8bf8815300dc6e880a9015e363425f832e815f018460f8b8307b230aa030c037097d016601b843f008a0164030868081533ce425f825280c3010c03980db00c203a40548bc9027a2e92054c14102962e32030cbdb02822fe202cc037087e011404e8061020e01640748b2100d5016600e8037087e01146e8817f1e72415402c409d801a25b2035c00d17f22eec660816117b605140a4406388420d8a019c037025e00dc0198045003a12a40068109039604847388113018a13045d38c6f1ada3c7458d83ab177500ce0228037001a04bc08480471c7a0b2c1b5860908760bec0398fc70aca04843408113015e031425c83e517662c6c5d78bb90066067a022c00d10e200340228c91007621ea022c00d006e21cc648887b09220ffc43a8629008a018c2998bed10da21ac210812b0afe21f40358878808b003404e863d10e2011443e409d80c6003443d80a907fe21dc43a853317da21b42df884c808b197c031800d006e21cc04e8875015221dc2998bed10da21ac022884c815300342d9884c813b00342de884c80c70034031801710f60fd4435857f10f1018e7cf8037992200dc0008866806f00341ff8119000218a441d8853006e03d4432884b0b72215432e8063013a21740bb87870de20f14182811c813b046c01d4063801a214c42a82d30cba)) (q (ReplayFast.packedGroup 6 0xa2c390806b07be0d4c12f40178056017432b800505fe24e4118804b135601a408e87e7131d002e32b88011e7e0c42002c0e7192216140a84001802e08c40028c5700da0bfc0178451116a000402e84df00150006118800518ae00bc036801f05fe00044db8489002e22d40068043020e118439987430de201c44f884e7004a1322000c0050462003401f8017000a315c03682ff046200bc31d8451003e017426f848f007a071c00c8155000213fc4f88bdf05be3932000c01705fe22d41188001062a01544c740198092001462b806d003e08c4017805d091e0bfc006820102de00a400c8023058e018a024c231000a01b417f801718ae00bc02e84df003e123c0b3803d98ae22d40068077007a01d4024816c80eb00f4086810b00ea02ac1e5818b05d501de62b88b5001a0e5c76d8171037600945fb407180020c544c780251d5101b60028c5700da161400f406d800a315c0a8403f83ba3d2c1c08157072e01c4138400b807e002c4f8403f8462054400b803f0001018e1188151002e137c22889ab084201b400089f1022e389c2e083af0762024a00fc00d12d60bfc4d1400b80ca263a002c2310016001400dcc91134615f44f1400b801a002c00d858512d5006e0ac800b8036005c1188c91005e1144242800d05fe268c00584b713b6020c4d5842100da000427f89f100c6045c7138d750b820ec400f406d802e0bfc01fc315007d015601281f2807f263c0f980251169002e64882ff003612c401589b705fe005c45a8025004e002a00dc231192200bc00b800d09ce137c036803f05fe01744f884b1003500fe00b8231005e137c273800d00aa12c401f8a1f00370004655903d00363e2201fc231005e005c273803f01350156006805480db005c1188c91005e137c273800d00f601b402ac055142d01b6118802f002e139c26f807b001a01dc036407b801a0bfc02e89f100ef034432185310175018e121824f04b209545fe8b2718aa301a00bc01705fe32444e84017801a25ca000c063000218f401f89d1002e276c26f802e80c7028c31e803f131e00043f48007002e276c1068063038e0cdc47589d106f624e445a8025004e0ae40058aed136e04c404c80b10edd018e00087e9002e0ce41a782d10a01005e31e87e9007e005c000800d03ba0ce40178281069e0b4403189d108a213740c3898f002e00344be8939116a009431d82d3099207cc3a682dd05be1be44af83c50626121408e826d1a3602e411d80770b4e036410580a080c719e403b8528807f018c002402f822a040c46f4001801a0a0402b800103a607641df8401018500060008031005e00dc0068339050200fc03e82a90c7a12dc1cb807a80fb00346498679096e0e5a01fc02f006e00fc31e84b6807f0ce406e8075007e0064006828102da04e405e84fd00f73d6403d402f801a114c19c80a300fa11ac017839680fb0efc25984fb1d1213f4150801d006e0d7400680c321c2035c03e8e4102d236d47278139011200a400c80fd03aa001445a407d88a611a482c8c6902fd01ee03d84d71c9e05c468e816c80f713ec27e90e1072d004e00987271c4501be4d588b5011a24e202fc7270ded015e000803080670c8c066400180660c046488000806704ec0194025804a263a029cfc503662aea027c4531ab9008e0118e82808707743d781811c9e010a024ce4f0311010e01e883080733d2c1c08d5d07e63cdc037401589f206dc80c40138cba013a007c4e30c6e198c32b850b0be200541e885b7084a010c02485c50b8e004c0af8cfd0f0e1e3c09b8c970926123c18c86f10d6a1c9c0e6807b00a610fc01c808d031e2fd42678bdd02b6335c36c800f01e209cc189403987a20f8c5c2803901a62ce2029c3d11cee0d7c02985070826105c02b818f07c60d4c01c824d04a2034c598405780ae017c2678bf304962fc202fcbd904962f5202bc47919ae34e45f8405387a206fc0e18057178a014c0758cd70332003c078808d00fd015e0c6818f00fa2e340488b62802700541e885b7084a01242e385c50a1618dc27180430be2198c04384ff1cee130c02f81cb039a072402b80130a0e2bec0df81c3062e2bbc03e8ae880af104c20b8aff15fa020402b83410285017e331850b010e13fc261801507a217c473b860d0b6e109402485c70b8a18dc27180430a322bcc3aa87570ea63f4402f86b10e461cf45598413082e04ec03d8c9503822bfc57e831900ae0d041dc871b0e3e33d466e869d06fa022c2478ccd0905021e00a83d1084a142c27185f1024d012604385f109c618dc331850b03560e4408b879b0f3a18ac249848f0d0a1d642ff851900922c14580840f088a037c56a80c904ae3e7434740499cee0d7c581841b0a0e06fc577818d031e2b940488ade808717c433185910b860e440218e77056e2c0a021cb05024a2c0200ac0430c5616d427186370722170c00a811c80870054059899d084e123c0218123062e003450c4015802a02a427186370a72000c052862b0b6a01241c840a5802a02a4001853901662674213848f022e01262e088af070e3c6200ac0a90166198c2858539014a0f0c10b80150b82187431284530092295420e8116814b021c27180a50eaa1e640e080b50c5616d403980a714dd02d60068a1a814b021c32b8745014a1fc455f40b38152021c2f884e30166) (ReplayFast.packedGroup 6 0x21c21281b112a6027c08e4037806e0474048800d00ba00ec03180a1011a0294169816b00a900de01b805c80831e3c3ac8107009e1e3c393810700860134238848506a6031c3ff83dd03260ebc049808f0081013e2128b9d010a013a028d0810189013e0218f68803701740138006803301dc03182e100a9005621f8ade801f018c0598019001e005402b801b0701006632e80110c561dac3cc807700aa0034046831701a1005604580630166003c321803b0032006c1df8061002a14b411180a5090a137423087330e8613240bb8054803f018c007804f09ba0484785801e809f0484031800f0c8600ec78580bb00a20ebc080811d01920e842988643007602cc00d804f002a015407b807502ee2e52028c03b0022043a01ec08b0022295401e8e7a800b0ec400240338a4e0c8403c40298042018a00ccc91006600a405e807d00fe3c2c0598055012200640468051003f028c18a801e80a3014401d84dd09ee07ec18583f8809f00a401980b300320234169803b00aa05dc052806302d60f1405086f7009e1d2c743407d80ee0244014806300fa3c2c006808d062e18e47d6801e80ff00a4045407d8b7a16e4017802b000d014605f80ab09f20142027c6431e1a207433b843105dd00ce02b84b5000100a6019810700fa015c1c090150052013a03ec4f9020e003402b84b1027e1eba039c0cd014d01ae0438116809b010c236403f816a01f426f807e805b02840158023005d0096031809100ee01540088021004a0d9c08280a506ee0ebc034817700e62b8468b860f0e9a0fdc37c83fa804b024403b805500223ca4016809d00e6029200fc01f004a013401f80b7014a01dc008806a816f02cc00d406b8c6e3cbc04e883880a30aec051403f804a007c02a806f1db200fc01d805703ba028c195809100ea2d9201fc0251db201bc050801f083a02dc02a801100ee19843ff86b7032e05d40358051019e00fa035cf4b01a5013620e806300aa00ac21b802f014201bc76c802300d61ca435b819b032e041c0ba804d017a0dbc0ee83a6809b05d401f81770121009602685288043009401040cf9e5e0292019cf4b00ad007e0e38529003e00ac017803300de028405b8011083a008c3ff401f806601bc05080cf00ee02dc03180550022001c3c68725003e200471083af01a6029479780d580860102069c0a1007a022a019c0cf038e02dc02a8011016620747aa8529083a10c43c687870d0a2acc068808d0066191c7878007002217fc2e0839b0049034603b80110c7219a404e82890121033e02b8809011a00ec0e3805501663d2c051808b06520cac04881771d521bdc3a582230142113c61b8297023902de32b865b007601da04ec5c1004a01a46f940098afa0022043c48f001101e6261850880eb130c0c3401789b6005a034c3c3002d019627a8016805b004432b876b0f32021a013c4270011004601380630b7e02842de802f00ca00b4840807700aa01a4008406580ea0472008c0170022001c04880630b7a00bc015806500b901d62d98062802317c4013400f80ba01d40088077000e0154048800f014900460048027000e079400b8011084e3ca405b80a480eb009c048865d023a01d42e080250c863ba433a808d062a0b4c7fa86f10f0e3ca40908f0a80eb032408e8027000e0244010865d00ba01d478587870f1e1bc43b38759026613740048a55194501d603c8121005d008608e809100ee008403a406580ca01d2043c09d00eb0034046406d80de2b7a000c001009500de01b829c809301240438075026e01b2057c0af001100be01789e2801700bc00540cd805e0f3a002c02f000901be017806e80a700bc0294051805e0142064c02f1f85009e0178026818f00bc15140c5805e08ca061c02f04fd0306017821c817b00bc0f440bb805e3efa05cc02f12c902d60178f72816700bc3f040b1805e2a8a056c02f157102a60178a32814f00bc55a40a5805e2712050c02f1355026e0178a8a813300bc5474093805e2332048c02f131d0236017897c811700bc4db4089805e2472043c02f1249020e0178a9c810300bc51f407f805e2aea03ec02f158901ee0178a3c80ef00bc4f84075805e23e2038c02f12b501b6017891680c700bc49c4055805e22d2025c02f11d5012601788f2808b00bc4624025805e27c401280068087114c00b402f801a00ba020c4d5002d00fe7678016807b0d54004403b806e005a018c02b015900be32480090afe09f400340299e96070c25887ae804b170c08e402386ae002200fc4230011005e0068c91002e274200ec0450011005e004857f192225cc4e789d107fe272c4dd802b00ba007c4e9849109c6005c3ac8515083a38e47cb4017803e274c3ce82ff164a3d24470400b947e28f42e18a3a8013324400489a3003a0034000801f11ba38f44b589a5125604742e0802113010026004800d1256268c00e800b12d6005c17f88dc802f14cc2a982051c7a010471c400b802e14cc31483d503fa15445f68353134a229c0058992803f0c1401d401b81a20efc3218439056613e4160401982a60d9200bcdaf0341001654c895504de28ba000c001000a0bfc6488583000d0006002800105fe006a000c00505fa00c4648800505fe000484089f08003001417f8939000200ac45a89a300ba005c4db8083135601bc4c784210b7e))) (q (q (ReplayFast.packedGroup 4 0x34029800100ba023400d808716390016001800100f6261c0548081004e021c03589530b820b9c0054003800200440028003005100160088043001a0004062843f018e025403680048007000c00e4001801a000471e8e39083a1704052807700d60172000c01100020484031802f0b7a3ca400480490111001600f80a48003000416580051e5200bc01b8a91002a008c00c40158106026c0578098800b00340188e710712011c34087ef0a62019c1428e03068603e430e85dd1efa005401f80fb00de001201bc0c100b202e2010c0571e9612c484082cb16f6071401c401f80ee01740468137012100760218069025a01a406a4005823a2df40028b80802300742f8801100260244007c01f001e00ba008c09100c600742f8802100ee195c7858011001a023431c83170f0e20e4378825d07ed00760038389000e0474048908100ee018c785800d0fa6023200bc0690a7237cc2d485c104da016a009c013006e142c048865d002e0284045844d0079005e04880131e16197484080b1013602b40388e7d0e4e007402240138026029200ac0cb002d004e04880370a1619740289081000e028402a803b0086005473e804100c601bc35a8199002605d41d78016802b420401b850b018e005201dd081006e028401d8006802b01bc04a80148077) (ReplayFast.packedGroup 2 0xa431b800d011a0b4c18b801707c2015a002c05709623d2c03280388007000c052800506f2191c22880770122015404684e707a500160008003005600bc00880210012012a001c003004a0042001c0a1002200041e8805709620e047a581dd07c2103401982ad00690006006800300e601dc0028003007e)) (q (ReplayFast.packedGroup 1 0x440018001000a00340018001000e3f9c822826d075e01a405080770122018c0468055005a412402f8096800f001c0018011000217c405280770122) (ReplayFast.packedGroup 0 0x32440088001002604840009081002600bc00780c28003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27454 : (runProg 6 (evenMask 217) (s27454,get4 s27454 0) p27454).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [57] 0 0 (by decide))
  have Z6017 := (m.poolC false [3, 46] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6033 := (m.poolC false [5, 10] [57] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 23] [57] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 20] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6449 := (m.poolC false [20, 23] [57] 0 0 (by decide))
  have Z6465 := (m.poolC false [20, 34] [57] 0 0 (by decide))
  have Z6473 := (m.poolC false [20, 39] [57] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h26 h28 h46 h52 h64 h94 h96 h100 h107 h115
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u51 := (R u115 Z2613 115)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u93 := (R u126 (R u96 (R u94 Z1530 94) 96) 126)
  have u90 := (R u126 (R u96 (R u94 Z1539 94) 96) 126)
  have u86 := (R u126 (R u96 (R u94 Z1541 94) 96) 126)
  have u78 := (R u126 (R u96 (R u94 Z1542 94) 96) 126)
  have good : Claims4 f s27454 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4540,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z887,Z5454,Z887,Z887⟩,⟨(R u7 Z1993 7),Z7535,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z2914⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4839 u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1079,(R Z5703 u100 100),Z1079,Z1079⟩,Z2210,Z3326⟩,⟨⟨(R u65 Z430 65),(R Z5132 u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u28 Z1404 28),Z6677,(R u28 Z1404 28),(R u28 Z1404 28)⟩,(R Z2449 u107 107),Z3611⟩,⟨⟨Z638,(R (R (R (R Z5328 u26 26) u90 90) u93 93) u100 100),Z638,Z638⟩,⟨(R Z1790 u51 51),Z7024,(R Z1790 u51 51),(R Z1790 u51 51)⟩,(R u52 Z2684 52),Z3861⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4636,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z945,(R (R Z5521 u93 93) u100 100),Z945,Z945⟩,⟨Z2041,Z7812,Z2041,Z2041⟩,(R u121 Z2961 121)⟩,⟨⟨(R u7 Z315 7),(R Z4914 u78 78),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1149 7),(R Z5758 u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2256,Z3424⟩,⟨⟨Z514,Z5182,Z514,Z514⟩,⟨Z1579,Z6760,Z1579,Z1579⟩,Z2489,Z3671⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5360 u26 26) u90 90) u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u52 Z1832 52),Z7074,(R u52 Z1832 52),(R u52 Z1832 52)⟩,Z2764,(R (R Z3986 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4752 u26 26) u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u28 Z978 28),(R Z5653 u100 100),(R u28 Z978 28),(R u28 Z978 28)⟩,(R Z2078 u100 100),(R u121 Z3048 121)⟩,⟨⟨(R u71 Z332 71),(R Z5010 u78 78),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1207 u32 32),Z5837,(R Z1207 u32 32),(R Z1207 u32 32)⟩,(R Z2294 u100 100),Z3475⟩,⟨⟨(R u28 Z552 28),(R (R Z5248 u86 86) u100 100),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u1 Z1672 1),Z6886,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u121 Z2551 121),Z3729⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5386 u26 26) u90 90) u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1903,Z7175,Z1903,Z1903⟩,Z2825,(R (R (R Z4260 u26 26) u90 90) u93 93)⟩⟩,⟨⟨⟨Z141,(R (R Z4793 u26 26) u90 90),Z141,Z141⟩,⟨Z1008,(R (R Z5673 u100 100) u107 107),Z1008,Z1008⟩,(R Z2159 u46 46),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩,⟨⟨(R u71 Z368 71),(R (R Z5080 u26 26) u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u28 Z1349 28),Z6083,(R u28 Z1349 28),(R u28 Z1349 28)⟩,Z2404,Z3547⟩,⟨⟨Z583,(R Z5301 u86 86),Z583,Z583⟩,⟨Z1743,Z6911,Z1743,Z1743⟩,(R u115 Z2656 115),Z3795⟩,⟨⟨(R Z806 u78 78),(R (R Z5405 u26 26) u90 90),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R Z1949 u46 46),Z7293,(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R u115 Z2862 115),(R (R Z4308 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4568,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z911 u86 86) u90 90),Z5465,(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨(R u71 Z2007 71),Z7602,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R (R (R Z2930 u116 116) u118 118) u128 128)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4846 u100 100),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1101 u30 30),Z5715,(R Z1101 u30 30),(R Z1101 u30 30)⟩,Z2244,Z3352⟩,⟨⟨Z453,Z5138,Z453,Z453⟩,⟨(R (R u28 (R Z1420 u26 26) 28) u32 32),Z6715,(R (R u28 (R Z1420 u26 26) 28) u32 32),(R (R u28 (R Z1420 u26 26) 28) u32 32)⟩,(R Z2453 u107 107),Z3633⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R (R (R Z5334 u26 26) u90 90) u93 93),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨Z1819,Z7038,Z1819,Z1819⟩,(R u52 (R Z2688 u51 51) 52),Z3874⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4648,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u115 Z952 115),(R (R Z5526 u93 93) u100 100),(R u115 Z952 115),(R u115 Z952 115)⟩,⟨Z2052,Z7827,Z2052,Z2052⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4941 u26 26) u78 78) u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1165 71),Z5777,(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2260,Z3430⟩,⟨⟨Z519,(R (R (R (R Z5194 u26 26) u86 86) u90 90) u93 93),Z519,Z519⟩,⟨(R u96 Z1588 96),Z6856,(R u96 Z1588 96),(R u96 Z1588 96)⟩,(R (R Z2504 u110 110) u128 128),Z3679⟩,⟨⟨(R u7 Z719 7),(R (R Z5370 u26 26) u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1836,Z7091,Z1836,Z1836⟩,(R (R Z2770 u118 118) u125 125),Z4046⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4767,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z982,(R Z5657 u100 100),Z982,Z982⟩,(R Z2082 u100 100),Z3071⟩,⟨⟨(R u7 Z340 7),(R Z5036 u78 78),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u96 Z1225 96),Z5858,(R u96 Z1225 96),(R u96 Z1225 96)⟩,(R Z2318 u46 46),Z3501⟩,⟨⟨(R u28 Z556 28),(R (R Z5255 u86 86) u100 100),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u65 Z1695 65),Z6890,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u52 Z2564 52),Z3738⟩,⟨⟨Z762,(R (R Z5390 u26 26) u90 90),Z762,Z762⟩,⟨Z1920,Z7197,Z1920,Z1920⟩,Z2839,(R (R Z4276 u26 26) u90 90)⟩⟩,⟨⟨⟨Z165,(R (R Z4798 u26 26) u90 90),Z165,Z165⟩,⟨(R (R Z1021 u92 92) u116 116),(R Z5681 u100 100),(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,Z2177,(R Z3233 u64 64)⟩,⟨⟨Z387,(R (R Z5085 u26 26) u90 90),Z387,Z387⟩,⟨Z1381,Z6213,Z1381,Z1381⟩,Z2423,Z3581⟩,⟨⟨(R Z593 u92 92),(R (R (R Z5313 u26 26) u90 90) u93 93),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨Z1756,Z6919,Z1756,Z1756⟩,(R (R u115 Z2660 115) u116 116),Z3806⟩,⟨⟨(R u1 Z823 1),(R (R Z5413 u26 26) u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1971 u110 110) u118 118),Z7303,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,Z2866,(R Z4336 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4590 u107 107),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z915 u86 86) u90 90),Z5472,(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R u71 Z2016 71),Z7661,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u57 Z2941 57)⟩,⟨⟨(R Z295 u78 78),(R Z4859 u107 107),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u7 Z1135 7),Z5739,(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2248,Z3359⟩,⟨⟨(R Z488 u78 78),Z5151,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R Z1470 u30 30),Z6726,(R Z1470 u30 30),(R Z1470 u30 30)⟩,Z2463,Z3647⟩,⟨⟨Z657,(R (R (R Z5339 u26 26) u90 90) u93 93),Z657,Z657⟩,⟨Z1823,Z7050,Z1823,Z1823⟩,Z2719,Z3878⟩⟩,⟨⟨⟨Z35,Z4684,Z35,Z35⟩,⟨Z970,(R Z5549 u93 93),Z970,Z970⟩,Z2058,(R u57 Z3019 57)⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4948 u26 26) u78 78) u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1172 71),(R Z5794 u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2281,Z3452⟩,⟨⟨Z540,(R (R (R Z5201 u26 26) u86 86) u90 90),Z540,Z540⟩,⟨(R u96 (R u94 Z1634 94) 96),Z6864,(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,(R u121 (R u115 Z2535 115) 121),Z3696⟩,⟨⟨(R u7 Z725 7),(R (R Z5375 u26 26) u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1879,Z7148,Z1879,Z1879⟩,(R u62 Z2780 62),(R (R Z4126 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4782 u86 86),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u52 Z986 52),(R (R Z5663 u100 100) u107 107),(R u52 Z986 52),(R u52 Z986 52)⟩,(R u57 Z2095 57),(R (R (R Z3120 u92 92) u122 122) u128 128)⟩,⟨⟨(R u7 Z344 7),(R Z5054 u78 78),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1231 u86 86),Z5871,(R Z1231 u86 86),(R Z1231 u86 86)⟩,Z2336,Z3517⟩,⟨⟨Z564,(R Z5264 u86 86),Z564,Z564⟩,⟨(R u65 Z1704 65),Z6895,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R (R Z2607 u116 116) u118 118) u122 122),Z3756⟩,⟨⟨(R Z783 u32 32),(R (R Z5395 u26 26) u90 90),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1924,Z7266,Z1924,Z1924⟩,(R Z2851 u51 51),(R (R Z4286 u26 26) u90 90)⟩⟩,⟨⟨⟨Z188,(R Z4804 u107 107),Z188,Z188⟩,⟨Z1044,(R Z5686 u100 100),Z1044,Z1044⟩,(R (R Z2187 u110 110) u122 122),Z3257⟩,⟨⟨(R u1 Z401 1),Z5092,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1387,Z6301,Z1387,Z1387⟩,Z2429,Z3589⟩,⟨⟨(R Z597 u92 92),(R (R (R Z5318 u26 26) u90 90) u107 107),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R Z1760 u100 100),Z6928,(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R (R u115 Z2664 115) u116 116),Z3824⟩,⟨⟨(R u65 Z847 65),(R (R Z5417 u26 26) u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1976 u110 110) u118 118),Z7378,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,Z2878,Z4362⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4616 u107 107),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z940 u51 51),Z5495,(R Z940 u51 51),(R Z940 u51 51)⟩,⟨(R u71 Z2022 71),Z7788,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u57 Z2948 57)⟩,⟨⟨(R u7 Z304 7),Z4887,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1143 7),Z5748,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2252,Z3386⟩,⟨⟨Z493,(R Z5164 u107 107),Z493,Z493⟩,⟨Z1569,Z6743,Z1569,Z1569⟩,(R (R Z2478 u46 46) u64 64),Z3663⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R (R Z5355 u26 26) u90 90) u100 100),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1827,Z7061,Z1827,Z1827⟩,Z2744,Z3882⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4730,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u52 Z974 52),(R Z5581 u93 93),(R u52 Z974 52),(R u52 Z974 52)⟩,Z2071,(R u57 Z3031 57)⟩,⟨⟨(R u71 Z328 71),(R (R Z4954 u78 78) u100 100),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1195,(R Z5814 u107 107),Z1195,Z1195⟩,(R (R Z2290 u100 100) u107 107),Z3469⟩,⟨⟨(R Z545 u107 107),(R (R (R Z5206 u26 26) u86 86) u90 90),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R (R u96 (R Z1657 u92 92) 96) u128 128),Z6875,(R (R u96 (R Z1657 u92 92) 96) u128 128),(R (R u96 (R Z1657 u92 92) 96) u128 128)⟩,(R u121 (R u115 Z2544 115) 121),Z3713⟩,⟨⟨(R u71 Z740 71),(R (R Z5381 u26 26) u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1897,Z7159,Z1897,Z1897⟩,(R u62 Z2787 62),(R (R (R Z4192 u26 26) u86 86) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4788 u26 26) u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u52 (R u28 Z990 28) 52),(R Z5668 u100 100),(R u52 (R u28 Z990 28) 52),(R u52 (R u28 Z990 28) 52)⟩,(R u121 Z2126 121),(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨(R u71 Z364 71),(R (R Z5073 u26 26) u90 90),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1282 u90 90) u93 93),Z6031,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,(R (R Z2345 u110 110) u125 125),Z3524⟩,⟨⟨Z576,(R Z5275 u86 86),Z576,Z576⟩,⟨Z1726,Z6900,Z1726,Z1726⟩,(R (R (R Z2612 u116 116) u118 118) u122 122),Z3762⟩,⟨⟨(R u96 Z801 96),(R (R Z5400 u26 26) u90 90),(R u96 Z801 96),(R u96 Z801 96)⟩,⟨Z1931,Z7278,Z1931,Z1931⟩,Z2855,(R (R Z4300 u26 26) u90 90)⟩⟩,⟨⟨⟨(R Z192 u100 100),Z4810,(R Z192 u100 100),(R Z192 u100 100)⟩,⟨(R Z1072 u86 86),(R Z5694 u100 100),(R Z1072 u86 86),(R Z1072 u86 86)⟩,Z2198,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R u65 Z422 65),(R Z5113 u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1391 u92 92),Z6473,(R Z1391 u92 92),(R Z1391 u92 92)⟩,Z2437,Z3596⟩,⟨⟨Z615,(R (R Z5323 u26 26) u90 90),Z615,Z615⟩,⟨Z1765,Z6941,Z1765,Z1765⟩,(R u52 Z2680 52),Z3833⟩,⟨⟨(R u65 Z856 65),(R Z5446 u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1986 7),Z7479,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z2888,(R Z4485 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4541,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z888 u26 26),Z5461,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u7 Z1995 7),Z7561,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R (R (R Z2925 u116 116) u118 118) u128 128)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4840 u100 100) u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1082,(R Z5705 u100 100),Z1082,Z1082⟩,Z2212,Z3328⟩,⟨⟨(R u65 Z431 65),(R Z5134 u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u28 Z1414 28),Z6685,(R u28 Z1414 28),(R u28 Z1414 28)⟩,(R Z2450 u107 107),Z3612⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R (R (R Z5330 u26 26) u90 90) u93 93),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨(R Z1791 u51 51),Z7027,(R Z1791 u51 51),(R Z1791 u51 51)⟩,(R u52 Z2685 52),Z3866⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4640,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u115 Z947 115),(R (R Z5522 u93 93) u100 100),(R u115 Z947 115),(R u115 Z947 115)⟩,⟨Z2042,Z7814,Z2042,Z2042⟩,(R u121 Z2962 121)⟩,⟨⟨(R u7 Z316 7),(R (R (R (R Z4921 u26 26) u78 78) u86 86) u90 90),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1158 71),(R Z5759 u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2257,Z3425⟩,⟨⟨Z515,Z5190,Z515,Z515⟩,⟨(R u96 Z1584 96),Z6761,(R u96 Z1584 96),(R u96 Z1584 96)⟩,Z2498,Z3672⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5361 u26 26) u90 90) u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1833,Z7075,Z1833,Z1833⟩,(R (R Z2766 u118 118) u125 125),(R (R Z3988 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4756 u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u52 (R u28 Z979 28) 52),(R (R Z5654 u100 100) u107 107),(R u52 (R u28 Z979 28) 52),(R u52 (R u28 Z979 28) 52)⟩,(R Z2079 u100 100),(R u121 (R u115 Z3055 115) 121)⟩,⟨⟨(R u71 Z333 71),(R Z5019 u78 78),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u96 Z1213 96),Z5850,(R u96 Z1213 96),(R u96 Z1213 96)⟩,Z2295,Z3489⟩,⟨⟨Z553,(R (R Z5250 u86 86) u100 100),Z553,Z553⟩,⟨(R u65 Z1689 65),Z6887,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2560,Z3733⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5387 u26 26) u90 90) u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1905,Z7177,Z1905,Z1905⟩,Z2827,(R (R (R Z4266 u26 26) u90 90) u100 100)⟩⟩,⟨⟨⟨Z162,(R (R Z4795 u26 26) u90 90),Z162,Z162⟩,⟨(R Z1017 u92 92),(R (R Z5674 u100 100) u107 107),(R Z1017 u92 92),(R Z1017 u92 92)⟩,(R Z2162 u46 46),Z3211⟩,⟨⟨(R u71 Z369 71),(R (R Z5081 u26 26) u90 90),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1358,Z6087,Z1358,Z1358⟩,Z2407,Z3548⟩,⟨⟨Z585,(R Z5307 u86 86),Z585,Z585⟩,⟨Z1744,Z6912,Z1744,Z1744⟩,(R u115 Z2657 115),Z3799⟩,⟨⟨Z811,(R (R Z5406 u26 26) u90 90),Z811,Z811⟩,⟨(R Z1950 u46 46),Z7299,(R Z1950 u46 46),(R Z1950 u46 46)⟩,(R u115 Z2863 115),(R (R Z4310 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4576,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z912 u86 86) u90 90),Z5466,(R (R Z912 u86 86) u90 90),(R (R Z912 u86 86) u90 90)⟩,⟨(R u71 Z2010 71),Z7615,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u57 Z2935 57)⟩,⟨⟨Z262,(R Z4847 u100 100),Z262,Z262⟩,⟨(R Z1102 u30 30),(R Z5723 u107 107),(R Z1102 u30 30),(R Z1102 u30 30)⟩,Z2245,Z3353⟩,⟨⟨Z470,(R Z5139 u107 107),Z470,Z470⟩,⟨Z1461,Z6716,Z1461,Z1461⟩,Z2454,Z3642⟩,⟨⟨(R Z651 u93 93),(R (R (R Z5336 u26 26) u90 90) u93 93),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1820,Z7041,Z1820,Z1820⟩,(R u52 (R Z2689 u51 51) 52),Z3875⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4668,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u115 Z958 115),(R (R Z5529 u93 93) u100 100),(R u115 Z958 115),(R u115 Z958 115)⟩,⟨Z2053,Z7833,Z2053,Z2053⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u71 Z320 71),(R (R (R (R Z4943 u26 26) u78 78) u90 90) u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1167 71),Z5784,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2261,Z3443⟩,⟨⟨Z522,(R (R (R (R Z5196 u26 26) u86 86) u90 90) u100 100),Z522,Z522⟩,⟨(R u96 Z1589 96),Z6857,(R u96 Z1589 96),(R u96 Z1589 96)⟩,(R Z2505 u128 128),Z3689⟩,⟨⟨(R u7 Z720 7),(R (R Z5371 u26 26) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u52 Z1837 52),Z7110,(R u52 Z1837 52),(R u52 Z1837 52)⟩,(R Z2771 u125 125),(R (R (R Z4058 u26 26) u78 78) u90 90)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4768 u26 26) u86 86) u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u52 Z983 52),(R Z5659 u100 100),(R u52 Z983 52),(R u52 Z983 52)⟩,Z2083,(R u52 Z3079 52)⟩,⟨⟨(R u7 Z341 7),(R Z5039 u78 78),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u96 Z1226 96),Z5860,(R u96 Z1226 96),(R u96 Z1226 96)⟩,(R Z2320 u46 46),Z3503⟩,⟨⟨(R u28 Z558 28),(R (R Z5256 u86 86) u100 100),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u65 Z1698 65),Z6892,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u52 Z2572 52),Z3739⟩,⟨⟨Z771,(R (R Z5391 u26 26) u90 90),Z771,Z771⟩,⟨Z1921,Z7224,Z1921,Z1921⟩,(R Z2846 u51 51),(R (R (R Z4278 u26 26) u90 90) u107 107)⟩⟩,⟨⟨⟨Z166,(R Z4801 u100 100),Z166,Z166⟩,⟨(R (R Z1022 u92 92) u116 116),(R Z5683 u100 100),(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,(R (R Z2183 u110 110) u122 122),(R Z3234 u64 64)⟩,⟨⟨(R u1 Z389 1),(R (R Z5086 u26 26) u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1384,Z6245,Z1384,Z1384⟩,Z2425,Z3583⟩,⟨⟨Z594,(R (R (R Z5315 u26 26) u90 90) u100 100),Z594,Z594⟩,⟨Z1757,Z6924,Z1757,Z1757⟩,(R (R u115 Z2661 115) u116 116),Z3818⟩,⟨⟨(R u65 Z840 65),(R (R Z5414 u26 26) u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1973 u118 118),Z7307,(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R u115 Z2868 115),Z4340⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4596 u107 107),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z916 u86 86) u90 90),(R Z5479 u107 107),(R (R Z916 u86 86) u90 90),(R (R Z916 u86 86) u90 90)⟩,⟨(R u71 Z2018 71),Z7670,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u57 Z2945 57)⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z4866,(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨(R u7 Z1137 7),Z5740,(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2249,Z3382⟩,⟨⟨(R (R Z489 u78 78) u90 90),Z5153,(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨(R Z1472 u30 30),Z6731,(R Z1472 u30 30),(R Z1472 u30 30)⟩,Z2472,Z3649⟩,⟨⟨Z663,(R (R (R Z5352 u26 26) u90 90) u100 100),Z663,Z663⟩,⟨(R u52 Z1824 52),Z7054,(R u52 Z1824 52),(R u52 Z1824 52)⟩,Z2735,Z3879⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4712,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z971,(R (R Z5557 u93 93) u107 107),Z971,Z971⟩,Z2059,(R u57 Z3021 57)⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4949 u26 26) u78 78) u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1174 71),(R Z5799 u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2284,Z3454⟩,⟨⟨(R Z541 u107 107),(R (R (R Z5202 u26 26) u86 86) u90 90),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R u96 (R u94 Z1635 94) 96),Z6866,(R u96 (R u94 Z1635 94) 96),(R u96 (R u94 Z1635 94) 96)⟩,(R u121 Z2538 121),Z3707⟩,⟨⟨(R u71 Z733 71),(R (R Z5378 u26 26) u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1893,Z7154,Z1893,Z1893⟩,(R u62 Z2781 62),(R (R Z4128 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4784 u26 26) u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u28 Z987 28),(R Z5664 u100 100),(R u28 Z987 28),(R u28 Z987 28)⟩,(R u121 Z2115 121),(R (R (R Z3121 u92 92) u116 116) u122 122)⟩,⟨⟨(R u71 Z361 71),(R (R (R Z5057 u26 26) u86 86) u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u57 Z1248 57),Z5981,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2339,Z3519⟩,⟨⟨(R u28 Z565 28),(R Z5265 u86 86),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨Z1712,Z6896,Z1712,Z1712⟩,(R (R (R Z2608 u116 116) u118 118) u122 122),Z3758⟩,⟨⟨(R u96 Z790 96),(R (R Z5396 u26 26) u90 90),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨Z1925,Z7267,Z1925,Z1925⟩,(R u115 Z2852 115),(R (R Z4288 u26 26) u90 90)⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4806,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1046,(R Z5687 u100 100),Z1046,Z1046⟩,(R (R Z2188 u110 110) u122 122),(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R u65 Z415 65),Z5100,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1388 u92 92),Z6329,(R Z1388 u92 92),(R Z1388 u92 92)⟩,Z2430,Z3591⟩,⟨⟨(R Z598 u92 92),(R (R Z5319 u26 26) u90 90),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R Z1761 u100 100),Z6932,(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R u115 Z2665 115),Z3825⟩,⟨⟨(R u65 Z849 65),(R Z5427 u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1977,Z7383,Z1977,Z1977⟩,(R u52 Z2879 52),(R Z4469 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4618 u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z941 u51 51),Z5497,(R Z941 u51 51),(R Z941 u51 51)⟩,⟨(R u71 Z2023 71),Z7798,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u7 Z305 7),(R (R (R Z4905 u26 26) u78 78) u90 90),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1145 7),Z5750,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2253,Z3388⟩,⟨⟨Z499,Z5172,Z499,Z499⟩,⟨(R Z1574 u32 32),Z6744,(R Z1574 u32 32),(R Z1574 u32 32)⟩,(R (R Z2480 u46 46) u64 64),Z3665⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R (R Z5356 u26 26) u90 90) u100 100),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u52 Z1828 52),Z7063,(R u52 Z1828 52),(R u52 Z1828 52)⟩,Z2757,Z3884⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4735 u26 26) u78 78) u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u28 Z975 28),(R Z5582 u93 93),(R u28 Z975 28),(R u28 Z975 28)⟩,Z2072,(R u57 Z3034 57)⟩,⟨⟨(R u71 Z329 71),(R (R Z4991 u78 78) u100 100),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1203 u32 32),(R Z5816 u107 107),(R Z1203 u32 32),(R Z1203 u32 32)⟩,(R Z2291 u107 107),Z3471⟩,⟨⟨Z546,(R (R (R Z5207 u26 26) u86 86) u90 90),Z546,Z546⟩,⟨Z1659,Z6878,Z1659,Z1659⟩,(R u121 (R u115 Z2547 115) 121),Z3716⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5382 u26 26) u90 90) u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1898,Z7163,Z1898,Z1898⟩,(R u62 Z2789 62),(R (R Z4254 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4790 u26 26) u90 90) u107 107),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z997,(R Z5669 u100 100),Z997,Z997⟩,(R u121 Z2128 121),(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R u71 Z365 71),(R (R (R Z5074 u26 26) u90 90) u93 93),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1341,Z6033,Z1341,Z1341⟩,(R (R Z2346 u110 110) u125 125),Z3531⟩,⟨⟨Z577,(R (R Z5283 u86 86) u107 107),Z577,Z577⟩,⟨Z1729,Z6901,Z1729,Z1729⟩,(R u115 Z2651 115),Z3763⟩,⟨⟨Z802,(R (R Z5401 u26 26) u90 90),Z802,Z802⟩,⟨Z1937,Z7283,Z1937,Z1937⟩,(R u115 Z2856 115),(R (R Z4302 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4811,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1073 u86 86) u93 93),(R Z5696 u100 100),(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,Z2204,(R Z3263 u125 125)⟩,⟨⟨(R u65 Z424 65),(R Z5127 u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1392 u92 92),Z6581,(R Z1392 u92 92),(R Z1392 u92 92)⟩,Z2441,Z3606⟩,⟨⟨Z620,(R (R Z5324 u26 26) u90 90),Z620,Z620⟩,⟨Z1787,Z6942,Z1787,Z1787⟩,(R u52 Z2681 52),Z3837⟩,⟨⟨Z859,(R Z5448 u100 100),Z859,Z859⟩,⟨(R u7 Z1987 7),Z7483,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u52 Z2890 52),(R Z4487 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4560,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z894,Z5462,Z894,Z894⟩,⟨(R u7 Z1996 7),Z7563,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R (R (R Z2926 u116 116) u118 118) u128 128)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4842 u100 100),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1083,(R Z5707 u100 100),Z1083,Z1083⟩,Z2242,Z3335⟩,⟨⟨Z436,(R Z5135 u100 100),Z436,Z436⟩,⟨(R (R u28 (R Z1415 u26 26) 28) u32 32),Z6705,(R (R u28 (R Z1415 u26 26) 28) u32 32),(R (R u28 (R Z1415 u26 26) 28) u32 32)⟩,Z2451,Z3613⟩,⟨⟨(R Z647 u78 78),(R (R (R Z5332 u26 26) u90 90) u93 93),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u115 Z1803 115),Z7028,(R u115 Z1803 115),(R u115 Z1803 115)⟩,(R u52 Z2686 52),Z3868⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4644,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z948,(R (R (R Z5523 u93 93) u100 100) u107 107),Z948,Z948⟩,⟨Z2044,Z7818,Z2044,Z2044⟩,(R u121 Z2963 121)⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4937 u26 26) u78 78) u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1161 71),Z5771,(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2258,Z3427⟩,⟨⟨Z517,Z5192,Z517,Z517⟩,⟨(R u96 Z1585 96),Z6764,(R u96 Z1585 96),(R u96 Z1585 96)⟩,(R (R Z2501 u110 110) u128 128),Z3675⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5362 u26 26) u90 90) u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u52 Z1834 52),Z7077,(R u52 Z1834 52),(R u52 Z1834 52)⟩,(R (R Z2767 u118 118) u125 125),(R Z4014 u107 107)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4759 u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u52 Z980 52),(R Z5655 u100 100),(R u52 Z980 52),(R u52 Z980 52)⟩,Z2080,(R u121 Z3057 121)⟩,⟨⟨Z334,(R (R Z5027 u78 78) u107 107),Z334,Z334⟩,⟨Z1215,Z5852,Z1215,Z1215⟩,Z2310,Z3498⟩,⟨⟨(R u28 Z554 28),(R (R Z5252 u86 86) u100 100),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u65 Z1692 65),Z6888,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u52 Z2561 52),Z3735⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5388 u26 26) u90 90) u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1914,Z7183,Z1914,Z1914⟩,Z2833,(R (R (R Z4268 u26 26) u90 90) u100 100)⟩⟩,⟨⟨⟨Z163,(R (R Z4796 u26 26) u90 90),Z163,Z163⟩,⟨(R (R Z1018 u92 92) u116 116),(R (R Z5678 u100 100) u107 107),(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,Z2164,Z3231⟩,⟨⟨(R u71 Z370 71),(R (R Z5082 u26 26) u90 90),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1378,Z6149,Z1378,Z1378⟩,Z2411,Z3550⟩,⟨⟨Z587,(R Z5308 u86 86),Z587,Z587⟩,⟨Z1746,Z6917,Z1746,Z1746⟩,(R u115 Z2658 115),Z3800⟩,⟨⟨(R u1 Z814 1),(R (R Z5407 u26 26) u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1951,Z7300,Z1951,Z1951⟩,(R u115 Z2864 115),(R Z4322 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4584,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z913 u86 86),Z5469,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u71 Z2012 71),Z7624,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u57 Z2936 57)⟩,⟨⟨Z267,(R Z4850 u107 107),Z267,Z267⟩,⟨Z1129,Z5735,Z1129,Z1129⟩,Z2246,Z3355⟩,⟨⟨Z481,Z5142,Z481,Z481⟩,⟨Z1464,Z6723,Z1464,Z1464⟩,Z2459,Z3644⟩,⟨⟨Z653,(R (R (R Z5337 u26 26) u90 90) u93 93),Z653,Z653⟩,⟨(R u52 Z1821 52),Z7048,(R u52 Z1821 52),(R u52 Z1821 52)⟩,(R u52 (R Z2690 u51 51) 52),Z3876⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4670,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u115 Z961 115),(R (R Z5530 u93 93) u100 100),(R u115 Z961 115),(R u115 Z961 115)⟩,⟨Z2054,Z7843,Z2054,Z2054⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4944 u26 26) u78 78) u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1169 71),Z5786,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2262,Z3446⟩,⟨⟨Z525,(R (R (R Z5197 u26 26) u86 86) u90 90),Z525,Z525⟩,⟨Z1598,Z6858,Z1598,Z1598⟩,(R (R Z2506 u110 110) u128 128),Z3691⟩,⟨⟨(R u7 Z722 7),(R (R Z5372 u26 26) u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u52 Z1838 52),Z7114,(R u52 Z1838 52),(R u52 Z1838 52)⟩,(R u62 Z2774 62),(R (R (R Z4060 u26 26) u78 78) u90 90)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4769 u86 86),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u28 Z984 28),(R Z5660 u100 100),(R u28 Z984 28),(R u28 Z984 28)⟩,(R u57 Z2086 57),(R u52 (R u28 Z3091 28) 52)⟩,⟨⟨(R u7 Z342 7),(R Z5040 u78 78),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1227,Z5869,Z1227,Z1227⟩,Z2332,Z3505⟩,⟨⟨(R u28 Z560 28),(R Z5258 u86 86),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u65 Z1700 65),Z6893,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u52 Z2576 52),Z3741⟩,⟨⟨Z773,(R (R Z5393 u26 26) u90 90),Z773,Z773⟩,⟨Z1922,Z7234,Z1922,Z1922⟩,(R Z2848 u51 51),(R (R Z4282 u26 26) u90 90)⟩⟩,⟨⟨⟨Z181,Z4802,Z181,Z181⟩,⟨Z1023,(R Z5684 u100 100),Z1023,Z1023⟩,(R (R Z2185 u110 110) u122 122),Z3254⟩,⟨⟨(R u1 Z392 1),(R (R Z5087 u26 26) u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1385,Z6249,Z1385,Z1385⟩,Z2426,Z3585⟩,⟨⟨(R Z595 u92 92),(R (R Z5316 u26 26) u90 90),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z1758,Z6925,Z1758,Z1758⟩,(R (R u115 Z2662 115) u116 116),Z3822⟩,⟨⟨(R u65 Z843 65),(R (R Z5415 u26 26) u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1974 u110 110) u118 118),Z7316,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,(R u115 Z2869 115),Z4348⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4608 u107 107),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z917,Z5486,Z917,Z917⟩,⟨(R u71 Z2019 71),Z7679,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u57 Z2946 57)⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R Z4869 u107 107),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R u7 Z1139 7),Z5741,(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2250,Z3384⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z5156,(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1553,Z6732,Z1553,Z1553⟩,(R (R Z2475 u46 46) u64 64),Z3651⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R (R Z5353 u26 26) u90 90) u100 100),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1825,Z7056,Z1825,Z1825⟩,Z2740,Z3880⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4720,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u28 Z972 28),(R Z5564 u93 93),(R u28 Z972 28),(R u28 Z972 28)⟩,Z2064,(R u57 Z3022 57)⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4950 u26 26) u78 78) u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1175 71),(R Z5800 u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2287,Z3456⟩,⟨⟨(R Z543 u107 107),(R (R (R Z5204 u26 26) u86 86) u90 90),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨(R u96 Z1640 96),Z6869,(R u96 Z1640 96),(R u96 Z1640 96)⟩,(R u121 Z2541 121),Z3710⟩,⟨⟨(R u71 Z736 71),(R (R Z5379 u26 26) u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1894,Z7155,Z1894,Z1894⟩,(R u62 Z2783 62),Z4177⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4785 u26 26) u90 90) u93 93),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u52 (R u28 Z988 28) 52),(R Z5665 u100 100),(R u52 (R u28 Z988 28) 52),(R u52 (R u28 Z988 28) 52)⟩,(R u121 Z2117 121),(R (R (R (R Z3123 u92 92) u116 116) u122 122) u128 128)⟩,⟨⟨(R u71 Z362 71),(R Z5063 u86 86),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 Z1276 121),Z6017,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R (R Z2342 u110 110) u125 125),Z3521⟩,⟨⟨Z573,(R Z5266 u86 86),Z573,Z573⟩,⟨Z1723,Z6897,Z1723,Z1723⟩,(R (R Z2610 u116 116) u122 122),Z3759⟩,⟨⟨Z791,(R (R Z5397 u26 26) u90 90),Z791,Z791⟩,⟨Z1928,Z7273,Z1928,Z1928⟩,Z2853,(R (R Z4292 u26 26) u90 90)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4807,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1049,(R Z5689 u100 100),Z1049,Z1049⟩,Z2194,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R u65 Z418 65),(R Z5105 u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1389 u92 92),Z6449,(R Z1389 u92 92),(R Z1389 u92 92)⟩,Z2431,Z3594⟩,⟨⟨Z599,(R (R Z5320 u26 26) u90 90),Z599,Z599⟩,⟨(R Z1762 u100 100),Z6938,(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R u52 Z2677 52),Z3829⟩,⟨⟨(R u65 Z851 65),(R Z5443 u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1981 7),Z7389,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u52 Z2884 52),(R Z4476 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4620 u107 107),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z942 u51 51),Z5504,(R Z942 u51 51),(R Z942 u51 51)⟩,⟨Z2030,Z7799,Z2030,Z2030⟩,(R u121 Z2956 121)⟩,⟨⟨(R u7 Z306 7),(R (R Z4907 u78 78) u93 93),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1146 7),Z5752,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2254,Z3390⟩,⟨⟨Z500,Z5176,Z500,Z500⟩,⟨(R Z1577 u32 32),Z6749,(R Z1577 u32 32),(R Z1577 u32 32)⟩,Z2485,Z3666⟩,⟨⟨Z705,(R (R (R Z5357 u26 26) u90 90) u100 100),Z705,Z705⟩,⟨(R u52 Z1830 52),Z7064,(R u52 Z1830 52),(R u52 Z1830 52)⟩,Z2758,Z3885⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4742 u78 78) u107 107),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z976,(R Z5584 u93 93),Z976,Z976⟩,Z2076,(R u121 Z3045 121)⟩,⟨⟨(R u71 Z330 71),(R (R Z4996 u78 78) u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1204 u32 32),Z5821,(R Z1204 u32 32),(R Z1204 u32 32)⟩,(R (R Z2292 u100 100) u107 107),Z3472⟩,⟨⟨(R u28 Z549 28),(R (R Z5210 u86 86) u100 100),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u1 Z1663 1),Z6884,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u121 (R u115 Z2548 115) 121),Z3719⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5383 u26 26) u90 90) u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1900,Z7167,Z1900,Z1900⟩,(R u62 Z2790 62),(R (R Z4256 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4791 u26 26) u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z999,(R Z5670 u100 100),Z999,Z999⟩,Z2136,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R u71 Z366 71),(R (R (R Z5076 u26 26) u90 90) u100 100),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u28 Z1346 28),Z6041,(R u28 Z1346 28),(R u28 Z1346 28)⟩,Z2401,Z3545⟩,⟨⟨Z579,(R Z5295 u86 86),Z579,Z579⟩,⟨Z1735,Z6905,Z1735,Z1735⟩,(R u115 Z2652 115),Z3780⟩,⟨⟨(R u96 Z803 96),(R (R Z5402 u26 26) u90 90),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R Z1945 u46 46),Z7284,(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R u115 Z2857 115),(R (R Z4304 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4812,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1074 u86 86) u93 93),(R Z5697 u100 100),(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,Z2207,Z3318⟩,⟨⟨(R u65 Z427 65),(R Z5128 u100 100),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u28 Z1402 28),Z6633,(R u28 Z1402 28),(R u28 Z1402 28)⟩,Z2443,Z3609⟩,⟨⟨Z621,(R (R Z5325 u26 26) u90 90),Z621,Z621⟩,⟨(R Z1788 u51 51),Z6979,(R Z1788 u51 51),(R Z1788 u51 51)⟩,(R u52 Z2682 52),Z3840⟩,⟨⟨Z864,(R Z5450 u100 100),Z864,Z864⟩,⟨(R u7 Z1990 7),Z7498,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u52 Z2897 52),(R Z4508 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4564,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z906,(R Z5464 u107 107),Z906,Z906⟩,⟨(R u7 Z1997 7),Z7585,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R Z2927 u116 116) u118 118)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4843 u100 100),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1098 u30 30),Z5713,(R Z1098 u30 30),(R Z1098 u30 30)⟩,Z2243,Z3351⟩,⟨⟨Z440,(R Z5137 u100 100),Z440,Z440⟩,⟨(R (R u28 Z1419 28) u32 32),Z6713,(R (R u28 Z1419 28) u32 32),(R (R u28 Z1419 28) u32 32)⟩,(R Z2452 u107 107),Z3620⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R (R (R Z5333 u26 26) u90 90) u93 93),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨(R (R Z1813 u100 100) u107 107),Z7031,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,(R u52 (R Z2687 u51 51) 52),Z3873⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4646,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u115 Z950 115),(R (R Z5524 u93 93) u100 100),(R u115 Z950 115),(R u115 Z950 115)⟩,⟨Z2047,Z7823,Z2047,Z2047⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u71 Z318 71),(R (R (R (R Z4940 u26 26) u78 78) u90 90) u100 100),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1163 71),Z5772,(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2259,Z3428⟩,⟨⟨Z518,(R (R (R Z5193 u26 26) u86 86) u90 90),Z518,Z518⟩,⟨(R u96 Z1586 96),Z6815,(R u96 Z1586 96),(R u96 Z1586 96)⟩,(R (R Z2503 u110 110) u128 128),Z3677⟩,⟨⟨(R u7 Z716 7),(R (R Z5369 u26 26) u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u52 Z1835 52),Z7078,(R u52 Z1835 52),(R u52 Z1835 52)⟩,(R (R Z2769 u118 118) u125 125),Z4042⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4762,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u28 Z981 28),(R Z5656 u100 100),(R u28 Z981 28),(R u28 Z981 28)⟩,(R Z2081 u100 100),(R u121 (R u115 Z3059 115) 121)⟩,⟨⟨(R u7 Z339 7),(R Z5034 u78 78),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u96 Z1217 96),Z5857,(R u96 Z1217 96),(R u96 Z1217 96)⟩,(R Z2316 u46 46),Z3500⟩,⟨⟨Z555,(R (R Z5254 u86 86) u100 100),Z555,Z555⟩,⟨(R u65 Z1694 65),Z6889,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u52 Z2563 52),Z3737⟩,⟨⟨Z758,(R (R (R Z5389 u26 26) u90 90) u107 107),Z758,Z758⟩,⟨Z1919,Z7190,Z1919,Z1919⟩,Z2834,(R (R Z4274 u26 26) u90 90)⟩⟩,⟨⟨⟨Z164,(R (R Z4797 u26 26) u90 90),Z164,Z164⟩,⟨(R (R Z1020 u92 92) u116 116),(R Z5680 u100 100),(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,Z2171,(R Z3232 u64 64)⟩,⟨⟨Z386,(R (R Z5084 u26 26) u90 90),Z386,Z386⟩,⟨Z1379,Z6155,Z1379,Z1379⟩,Z2413,Z3551⟩,⟨⟨Z590,(R Z5310 u86 86),Z590,Z590⟩,⟨Z1755,Z6918,Z1755,Z1755⟩,(R u115 Z2659 115),Z3801⟩,⟨⟨(R u1 Z817 1),(R (R Z5412 u26 26) u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1954,Z7302,Z1954,Z1954⟩,Z2865,Z4332⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4588,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z914 u90 90),Z5471,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u71 Z2013 71),Z7627,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u57 Z2937 57)⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z4857,(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨(R u7 Z1132 7),Z5736,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2247,Z3357⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z5146,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R Z1469 u30 30),Z6725,(R Z1469 u30 30),(R Z1469 u30 30)⟩,Z2461,Z3645⟩,⟨⟨Z654,(R (R (R Z5338 u26 26) u90 90) u93 93),Z654,Z654⟩,⟨Z1822,Z7049,Z1822,Z1822⟩,(R u52 (R Z2691 u51 51) 52),Z3877⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4680,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z964,(R Z5540 u93 93),Z964,Z964⟩,Z2055,Z3018⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4946 u26 26) u78 78) u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1171 71),(R Z5790 u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2267,Z3447⟩,⟨⟨Z531,(R (R (R Z5200 u26 26) u86 86) u90 90),Z531,Z531⟩,⟨(R Z1605 u93 93),Z6859,(R Z1605 u93 93),(R Z1605 u93 93)⟩,(R u57 Z2512 57),Z3694⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5373 u26 26) u90 90) u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1871,Z7124,Z1871,Z1871⟩,(R u62 Z2777 62),(R Z4108 u78 78)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4775 u86 86) u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u52 (R u28 Z985 28) 52),(R Z5661 u100 100),(R u52 (R u28 Z985 28) 52),(R u52 (R u28 Z985 28) 52)⟩,(R u57 Z2089 57),(R (R (R (R Z3119 u92 92) u116 116) u122 122) u128 128)⟩,⟨⟨(R u7 Z343 7),(R Z5052 u78 78),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u96 Z1228 96),Z5870,(R u96 Z1228 96),(R u96 Z1228 96)⟩,Z2334,Z3506⟩,⟨⟨(R u28 Z563 28),(R Z5262 u86 86),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u65 Z1701 65),Z6894,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2585,Z3754⟩,⟨⟨(R Z779 u32 32),(R (R Z5394 u26 26) u90 90),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1923,Z7262,Z1923,Z1923⟩,(R Z2850 u51 51),(R (R Z4284 u26 26) u90 90)⟩⟩,⟨⟨⟨Z184,Z4803,Z184,Z184⟩,⟨Z1032,(R Z5685 u100 100),Z1032,Z1032⟩,(R Z2186 u122 122),Z3255⟩,⟨⟨(R u1 Z398 1),(R Z5090 u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1386,Z6273,Z1386,Z1386⟩,Z2427,Z3586⟩,⟨⟨(R Z596 u92 92),(R (R Z5317 u26 26) u90 90),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R Z1759 u100 100),Z6927,(R Z1759 u100 100),(R Z1759 u100 100)⟩,(R (R u115 Z2663 115) u116 116),Z3823⟩,⟨⟨(R u65 Z845 65),(R (R Z5416 u26 26) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1975 u110 110) u118 118),Z7320,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,Z2875,Z4356⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4614 u107 107),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z938,Z5492,Z938,Z938⟩,⟨(R u71 Z2021 71),Z7772,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u7 Z302 7),(R Z4874 u107 107),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1141 7),Z5747,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2251,Z3385⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R Z5163 u107 107),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨Z1566,Z6733,Z1566,Z1566⟩,(R (R Z2477 u46 46) u64 64),Z3661⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R (R (R Z5354 u26 26) u90 90) u100 100) u107 107),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u52 Z1826 52),Z7060,(R u52 Z1826 52),(R u52 Z1826 52)⟩,Z2741,Z3881⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4724,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z973,(R Z5576 u93 93),Z973,Z973⟩,Z2070,(R u57 Z3030 57)⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4951 u26 26) u78 78) u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1182,(R Z5812 u107 107),Z1182,Z1182⟩,(R (R Z2289 u100 100) u107 107),Z3458⟩,⟨⟨(R Z544 u107 107),(R (R (R Z5205 u26 26) u86 86) u90 90),(R Z544 u107 107),(R Z544 u107 107)⟩,⟨(R u96 (R u94 Z1646 94) 96),Z6874,(R u96 (R u94 Z1646 94) 96),(R u96 (R u94 Z1646 94) 96)⟩,(R u121 Z2542 121),Z3712⟩,⟨⟨(R u71 Z739 71),(R (R Z5380 u26 26) u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1895,Z7158,Z1895,Z1895⟩,(R u62 Z2786 62),Z4179⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4787 u26 26) u90 90) u100 100),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u52 Z989 52),(R Z5666 u100 100),(R u52 Z989 52),(R u52 Z989 52)⟩,(R u121 Z2119 121),(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨(R u71 Z363 71),(R (R Z5064 u86 86) u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1277 121),Z6029,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R (R Z2344 u110 110) u125 125),Z3522⟩,⟨⟨Z574,(R Z5273 u86 86),Z574,Z574⟩,⟨Z1724,Z6898,Z1724,Z1724⟩,(R (R Z2611 u118 118) u122 122),Z3760⟩,⟨⟨(R u96 Z794 96),(R (R Z5399 u26 26) u90 90),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨Z1930,Z7275,Z1930,Z1930⟩,Z2854,(R (R Z4298 u26 26) u90 90)⟩⟩,⟨⟨⟨(R Z191 u100 100),Z4809,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R (R Z1070 u86 86) u93 93),(R Z5691 u100 100),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,Z2196,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R u65 Z421 65),(R Z5111 u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1390 u92 92),Z6465,(R Z1390 u92 92),(R Z1390 u92 92)⟩,Z2435,Z3595⟩,⟨⟨Z609,(R (R Z5321 u26 26) u90 90),Z609,Z609⟩,⟨(R Z1764 u100 100),Z6939,(R Z1764 u100 100),(R Z1764 u100 100)⟩,(R u52 Z2678 52),Z3830⟩,⟨⟨(R u65 Z854 65),(R Z5444 u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1984 7),Z7392,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u52 Z2885 52),(R Z4484 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4628,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z943 u51 51),Z5508,(R Z943 u51 51),(R Z943 u51 51)⟩,⟨Z2035,Z7808,Z2035,Z2035⟩,(R u121 Z2957 121)⟩,⟨⟨(R u7 Z314 7),(R (R Z4912 u78 78) u107 107),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1148 7),(R Z5754 u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2255,Z3422⟩,⟨⟨Z503,Z5181,Z503,Z503⟩,⟨(R Z1578 u32 32),Z6759,(R Z1578 u32 32),(R Z1578 u32 32)⟩,Z2487,Z3670⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5359 u26 26) u90 90) u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1831,Z7068,Z1831,Z1831⟩,Z2761,Z3886⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4749 u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u52 Z977 52),(R Z5586 u93 93),(R u52 Z977 52),(R u52 Z977 52)⟩,(R Z2077 u100 100),(R u121 (R u115 Z3046 115) 121)⟩,⟨⟨(R u71 Z331 71),(R (R Z5000 u78 78) u100 100),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1205,Z5826,Z1205,Z1205⟩,(R (R Z2293 u100 100) u107 107),Z3473⟩,⟨⟨Z551,(R (R Z5247 u86 86) u100 100),Z551,Z551⟩,⟨(R u1 Z1666 1),Z6885,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u121 Z2550 121),Z3722⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5384 u26 26) u90 90) u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1902,Z7174,Z1902,Z1902⟩,(R u62 Z2792 62),(R (R (R Z4258 u26 26) u90 90) u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4792 u26 26) u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1002,(R (R Z5672 u100 100) u107 107),Z1002,Z1002⟩,(R Z2157 u46 46),(R u62 Z3188 62)⟩,⟨⟨(R u71 Z367 71),(R (R (R Z5079 u26 26) u90 90) u107 107),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u28 Z1347 28),Z6081,(R u28 Z1347 28),(R u28 Z1347 28)⟩,Z2402,Z3546⟩,⟨⟨Z581,(R Z5299 u86 86),Z581,Z581⟩,⟨Z1736,Z6909,Z1736,Z1736⟩,(R u115 Z2655 115),Z3793⟩,⟨⟨(R u96 Z804 96),(R (R Z5404 u26 26) u90 90),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R Z1948 u46 46),Z7287,(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R u115 Z2858 115),(R (R Z4306 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4838 u100 100),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1077,(R Z5702 u100 100),Z1077,Z1077⟩,Z2209,Z3322⟩,⟨⟨(R u65 Z428 65),(R Z5131 u100 100),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u28 Z1403 28),Z6653,(R u28 Z1403 28),(R u28 Z1403 28)⟩,(R Z2448 u107 107),Z3610⟩,⟨⟨Z625,(R (R Z5326 u26 26) u90 90),Z625,Z625⟩,⟨(R Z1789 u51 51),Z7017,(R Z1789 u51 51),(R Z1789 u51 51)⟩,(R u52 Z2683 52),Z3854⟩,⟨⟨Z877,(R Z5452 u100 100),Z877,Z877⟩,⟨(R u7 Z1992 7),Z7508,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R Z2902 u64 64),Z4532⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27454 ok27454)

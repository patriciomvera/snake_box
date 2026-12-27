import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H4_R1_H4_R1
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
private def s28990 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 123154631229492) (lf 90117) (lf 90117)) (node (lf 12013854883) (lf 125351037042716) (lf 12013854883) (lf 12013854883)) (node (lf 1695947) (lf 1008906378532044854) (lf 1695947) (lf 1695947)) (node (lf 16577781943) (lf 7969732107153134878732) (lf 16577781943) (lf 16577781943))) (node (node (lf 83572548509830) (lf 123154631229526) (lf 83572548509830) (lf 83572548509830)) (node (lf 3288719403) (lf 5771788328) (lf 3288719403) (lf 3288719403)) (node (lf 66526963769429) (lf 123151745466440) (lf 66526963769429) (lf 66526963769429)) (node (lf 3440941) (lf 5903651740395191353366) (lf 3440941) (lf 3440941))) (node (node (lf 1812127763) (lf 1035911484024389656) (lf 1812127763) (lf 1812127763)) (node (lf 8120606761) (lf 1117015860944044072) (lf 8120606761) (lf 8120606761)) (node (lf 15772475619) (lf 9150621008329054142554) (lf 15772475619) (lf 15772475619)) (node (lf 3359083) (lf 8781442903887011250214) (lf 3359083) (lf 3359083))) (node (node (lf 119307280507017) (lf 8486529178191163850776) (lf 119307280507017) (lf 119307280507017)) (node (lf 98530627489893313900199942) (lf 112155286896692) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 69826572574827) (lf 7969759126551875895304) (lf 69826572574827) (lf 69826572574827)) (lf 100064886702108))) (node (node (node (lf 1204359) (lf 1026920779659116598) (lf 1204359) (lf 1204359)) (node (lf 15302172804) (lf 981901273039798300) (lf 15302172804) (lf 15302172804)) (node (lf 132505178595533) (lf 9150503894947532996662) (lf 132505178595533) (lf 132505178595533)) (node (lf 140204243271870) (lf 6493929535256949604372) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 112159850864778) (lf 1035953265466703883) (lf 112159850864778) (lf 112159850864778)) (node (lf 16040452267) (lf 1026920777309929512) (lf 16040452267) (lf 16040452267)) (node (lf 1794139) (lf 8043735291414593568844) (lf 1794139) (lf 1794139)) (node (lf 3522875) (lf 7453367393773962166294) (lf 3522875) (lf 3522875))) (node (node (lf 83418980732527781374738436) (lf 1116976278525083672) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12819292319) (lf 4832264236) (lf 12819292319) (lf 12819292319)) (node (lf 1892455) (lf 5682227753418909384712) (lf 1892455) (lf 1892455)) (node (lf 3473779) (lf 7674737351848366751806) (lf 3473779) (lf 3473779))) (node (node (lf 119857371897994) (lf 125351036780572) (lf 119857371897994) (lf 119857371897994)) (node (lf 48933166948361) (lf 1053954470104891444) (lf 48933166948361) (lf 48933166948361)) (node (lf 131407411994799) (lf 7674755336560062316552) (lf 131407411994799) (lf 131407411994799)) (lf 136348502523932))) (node (node (node (lf 10000343173) (lf 139647305891898) (lf 10000343173) (lf 10000343173)) (node (lf 1035927981061849222) (lf 1117012562409111580) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14295916739) (lf 1144014369366655030) (lf 14295916739) (lf 14295916739)) (node (lf 3211535) (lf 6125039689778361270292) (lf 3211535) (lf 3211535))) (node (node (lf 1433739) (lf 918817891967795224) (lf 1433739) (lf 1433739)) (node (lf 3959857203) (lf 126450682888232) (lf 3959857203) (lf 3959857203)) (node (lf 696349) (lf 9371954907919625748556) (lf 696349) (lf 696349)) (node (lf 3490121) (lf 7969714100451206758426) (lf 3490121) (lf 3490121))) (node (node (lf 84023517546404981246148614) (lf 918817891968155672) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 13356277955) (lf 1080963973643681836) (lf 13356277955) (lf 13356277955)) (node (lf 131407143526567) (lf 7305577260705321746440) (lf 131407143526567) (lf 131407143526567)) (lf 3473791)) (node (node (lf 4228112407) (lf 116553870114844) (lf 4228112407) (lf 4228112407)) (node (lf 129207314768067) (lf 128649974693940) (lf 129207314768067) (lf 129207314768067)) (node (lf 16175194321) (lf 5682272791614206427148) (lf 16175194321) (lf 16175194321)) (lf 123154631229480))) (node (node (node (lf 1368199) (lf 116557292945492) (lf 1368199) (lf 1368199)) (node (lf 90068884478223274941366282) (lf 100059182366760) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 48934106488855) (lf 9372062982216054931510) (lf 48934106488855) (lf 48934106488855)) (node (lf 3244321) (lf 7305658332095684329492) (lf 3244321) (lf 3244321))) (node (node (lf 5436088337) (lf 918817891967893528) (lf 5436088337) (lf 5436088337)) (node (lf 135802505322663) (lf 1035944469373550632) (lf 135802505322663) (lf 135802505322663)) (node (lf 6510223393) (lf 9150611997831264501844) (lf 6510223393) (lf 6510223393)) (node (lf 3490135) (lf 7969759141945038684196) (lf 3490135) (lf 3490135))) (node (node (lf 48930482233367) (lf 954846689658306584) (lf 48930482233367) (lf 48930482233367)) (node (lf 117111747289283) (lf 954863182198259764) (lf 117111747289283) (lf 117111747289283)) (node (lf 1925227) (lf 7969714090555602108424) (lf 1925227) (lf 1925227)) (lf 954846693215076376)) (node (node (lf 123705863954585) (lf 1008906378532012060) (lf 123705863954585) (lf 123705863954585)) (node (lf 936861435992506508) (lf 1053967664244621364) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2023543) (lf 7674539165976971395084) (lf 2023543) (lf 2023543)) (lf 116557292929068)))) (node (node (node (node (lf 155659) (lf 128652189450292) (lf 155659) (lf 155659)) (node (lf 8338730055520019054755) (lf 136347495497756) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1958095) (lf 954863182198407222) (lf 1958095) (lf 1958095)) (node (lf 16712130777) (lf 7453250294686092181516) (lf 16712130777) (lf 16712130777))) (node (node (lf 352267) (lf 1053962168901124186) (lf 352267) (lf 352267)) (node (lf 3154468903) (lf 126450682724392) (lf 3154468903) (lf 3154468903)) (node (lf 66526426865689) (lf 1026940568519524424) (lf 66526426865689) (lf 66526426865689)) (node (lf 3244337) (lf 6272631657866327261206) (lf 3244337) (lf 3244337))) (node (node (lf 14161191059) (lf 819738698689445912) (lf 14161191059) (lf 14161191059)) (node (lf 1405189057927249944) (lf 1117018059967332392) (lf 1405189057927249944) (lf 1405189057927249944)) (node (lf 15772442787) (lf 9150612004428334268512) (lf 15772442787) (lf 15772442787)) (node (lf 3162479) (lf 7305793449980110340134) (lf 3162479) (lf 3162479))) (node (node (lf 119307817394313) (lf 9150638986443679940632) (lf 119307817394313) (lf 119307817394313)) (node (lf 1035941177349128326) (lf 123151745351732) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 110620845065368920025317422) (lf 7969786148149640167432) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 112159514787868))) (node (node (node (lf 1335435) (lf 1116992772206690358) (lf 1335435) (lf 1335435)) (node (lf 56628540203047) (lf 1053958868151468060) (lf 56628540203047) (lf 56628540203047)) (node (lf 132505178579089) (lf 8412670160794827784246) (lf 132505178579089) (lf 132505178579089)) (node (lf 3318163) (lf 7969669061156398088212) (lf 3318163) (lf 3318163))) (node (node (lf 647185) (lf 1117019159478976523) (lf 647185) (lf 647185)) (node (lf 8781505959783715651750) (lf 1116992771199516712) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14698569883) (lf 8855392030659290234956) (lf 14698569883) (lf 14698569883)) (node (lf 3350935) (lf 7969885235038023893014) (lf 3350935) (lf 3350935))) (node (node (lf 954846693886673028) (lf 7822239225953552613400) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 140200551833775) (lf 123151745187884) (lf 140200551833775) (lf 140200551833775)) (node (lf 13208400238163494748198) (lf 6493884492663606050824) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3408249) (lf 7969885260326791331908) (lf 3408249) (lf 3408249))) (node (node (lf 18143888236557) (lf 139646432772124) (lf 18143888236557) (lf 18143888236557)) (node (lf 1663051) (lf 981901273039798324) (lf 1663051) (lf 1663051)) (node (lf 140203773452463) (lf 5903624713299868942348) (lf 140203773452463) (lf 140203773452463)) (lf 9328492584))) (node (node (node (lf 11074117765) (lf 116557561364552) (lf 11074117765) (lf 11074117765)) (node (lf 2751782949) (lf 1053965465221333020) (lf 2751782949) (lf 2751782949)) (node (lf 981901281160872082) (lf 9371927874227233570870) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3326223) (lf 7231844334202947633172) (lf 3326223) (lf 3326223))) (node (node (lf 1695879) (lf 1008889885857382424) (lf 1695879) (lf 1695879)) (node (lf 100067571941522) (lf 139646433034280) (lf 100067571941522) (lf 100067571941522)) (node (lf 15101288607) (lf 9372062994310682837068) (lf 15101288607) (lf 15101288607)) (node (lf 3342667) (lf 7305649331493499338784) (lf 3342667) (lf 3342667))) (node (node (lf 100615985504407) (lf 1008889885857742872) (lf 100615985504407) (lf 100615985504407)) (node (lf 13624729795) (lf 131948912115756) (lf 13624729795) (lf 13624729795)) (node (lf 131407143297191) (lf 6051207670890045292552) (lf 131407143297191) (lf 131407143297191)) (lf 83572212072472)) (node (node (lf 1319071) (lf 125351036878876) (lf 1319071) (lf 1319071)) (node (lf 8634058123378647646346) (lf 1008926169741606964) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 132507124760752) (lf 6493929530858903093260) (lf 132507124760752) (lf 132507124760752)) (lf 126453166161960))) (node (node (node (lf 40133852209157) (lf 1026937272333533268) (lf 40133852209157) (lf 40133852209157)) (node (lf 1053937981793255562) (lf 5771722792) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1777753) (lf 1117009263874179130) (lf 1777753) (lf 1777753)) (node (lf 3211559) (lf 7305703368091958116372) (lf 3211559) (lf 3211559))) (node (node (lf 11879456909) (lf 1008889885857480728) (lf 11879456909) (lf 11879456909)) (node (lf 1107989974220161190) (lf 1144030862041055272) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 15101272225) (lf 1008926169741606998) (lf 15101272225) (lf 15101272225)) (node (lf 3490145) (lf 7969786163542802956324) (lf 3490145) (lf 3490145))) (node (node (lf 2214797333) (lf 8486457120597125791768) (lf 2214797333) (lf 2214797333)) (node (lf 117111747289221) (lf 1026920777309929524) (lf 117111747289221) (lf 117111747289221)) (node (lf 1630361895557480490) (lf 6493992579054663139336) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 1008889888475185176)) (node (node (lf 15100813465) (lf 1080963973643681820) (lf 15100813465) (lf 15100813465)) (node (lf 1695823) (lf 1053968763756265524) (lf 1695823) (lf 1695823)) (node (lf 8121147447) (lf 6125039685380314759180) (lf 8121147447) (lf 8121147447)) (lf 126453166161964)))) (node (node (node (node (lf 548883) (lf 100064886734902) (lf 548883) (lf 548883)) (node (lf 55528894308389) (lf 981896874993221660) (lf 55528894308389) (lf 55528894308389)) (node (lf 62127843418185) (lf 1026920777310076982) (lf 62127843418185) (lf 62127843418185)) (node (lf 1720444884563640382) (lf 7231979437793722482700) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1400971) (lf 1026943869671735392) (lf 1400971) (lf 1400971)) (node (lf 7449468967) (lf 139646432870440) (lf 7449468967) (lf 7449468967)) (node (lf 66526426767385) (lf 1117015860944044104) (lf 66526426767385) (lf 66526426767385)) (node (lf 3391797) (lf 7674593214670058078230) (lf 3391797) (lf 3391797))) (node (node (lf 12013756563) (lf 954846689523826712) (lf 12013756563) (lf 12013756563)) (node (lf 1564735) (lf 1117019159478976552) (lf 1564735) (lf 1564735)) (node (lf 195719848542244) (lf 9372063005305799114848) (lf 195719848542244) (lf 195719848542244)) (node (lf 3342703) (lf 7969930279830390702118) (lf 3342703) (lf 3342703))) (node (node (lf 972865490711134344) (lf 3489988636) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 44535120453701) (lf 131948912115764) (lf 44535120453701) (lf 44535120453701)) (node (lf 132507192090831) (lf 7969849198544423469064) (lf 132507192090831) (lf 132507192090831)) (lf 119856096296988))) (node (node (node (lf 1597603) (lf 9328836666) (lf 1597603) (lf 1597603)) (node (lf 88859811120685952419553286) (lf 119852807929884) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1080978823360118928) (lf 9150539923744552026166) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 3211529) (lf 6493947549655459119124) (lf 3211529) (lf 3211529))) (node (node (lf 647215) (lf 1117024658312331376) (lf 647215) (lf 647215)) (node (lf 62125695672361) (lf 123151745237032) (lf 62125695672361) (lf 62125695672361)) (node (lf 794715) (lf 8486484170782192386124) (lf 794715) (lf 794715)) (node (lf 3293509) (lf 6051252716781923729434) (lf 3293509) (lf 3293509))) (node (node (lf 116558434312324) (lf 8412535036313332006936) (lf 116558434312324) (lf 116558434312324)) (node (lf 1564833) (lf 136347495333932) (lf 1564833) (lf 1564833)) (node (lf 15504007335) (lf 7969624018563054534664) (lf 15504007335) (lf 15504007335)) (node (lf 3506553) (lf 8781587036667273412678) (lf 3506553) (lf 3506553))) (node (node (lf 2214830101) (lf 116553870049308) (lf 2214830101) (lf 2214830101)) (node (lf 99740291233317385855918090) (lf 1053958868151468084) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 9372026984762365821102) (lf 6493920523659648335884) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 9328607272))) (node (node (node (lf 13221798021) (lf 126452897726536) (lf 13221798021) (lf 13221798021)) (node (lf 2751782921) (lf 1117018059967332380) (lf 2751782921) (lf 2751782921)) (node (lf 12544182333624451366932) (lf 8855446061760190873654) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3227927) (lf 8781370836397368541204) (lf 3227927) (lf 3227927))) (node (node (lf 7600842271574581133446) (lf 1080947480969052184) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 4228309031) (lf 1008918473160097832) (lf 4228309031) (lf 4228309031)) (node (lf 17114554527) (lf 8265123246295321624660) (lf 17114554527) (lf 17114554527)) (node (lf 3342673) (lf 6494001601647080685604) (lf 3342673) (lf 3342673))) (node (node (lf 819738705199775878) (lf 1143997876692123672) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 15235375299) (lf 1035951066443415596) (lf 15235375299) (lf 15235375299)) (node (lf 16711999717) (lf 7231799291609604079624) (lf 16711999717) (lf 16711999717)) (lf 83571943833624)) (node (node (lf 12819095703) (lf 136347495333916) (lf 12819095703) (lf 12819095703)) (node (lf 5436448843) (lf 1117012562409111604) (lf 5436448843) (lf 5436448843)) (node (lf 1666396739890462770) (lf 5903651734897633214476) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 131950724382760))) (node (node (node (lf 79791760605864921497911300) (lf 1053958870366240852) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 26941055131661) (lf 128649974349864) (lf 26941055131661) (lf 26941055131661)) (node (lf 48934106603545) (lf 112155958018120) (lf 48934106603545) (lf 48934106603545)) (node (lf 3326247) (lf 7453367392674450538516) (lf 3326247) (lf 3326247))) (node (node (lf 14026940553) (lf 1080947480969150488) (lf 14026940553) (lf 14026940553)) (node (lf 9076653868811560468630) (lf 136347495612456) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1859683) (lf 1035951066443415638) (lf 1859683) (lf 1859683)) (node (lf 3424613) (lf 7969930278730879074340) (lf 3424613) (lf 3424613))) (node (node (lf 48930482233353) (lf 9371900836136794882072) (lf 48930482233353) (lf 48930482233353)) (node (lf 954875284410613892) (lf 1116992771199516724) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 129207851638955) (lf 7969732104954111623176) (lf 129207851638955) (lf 129207851638955)) (lf 1053925885017407512)) (node (node (lf 2617548835) (lf 116553870163996) (lf 2617548835) (lf 2617548835)) (node (lf 5302214727) (lf 1117021358502264884) (lf 5302214727) (lf 5302214727)) (node (lf 7986798679) (lf 7231844329804901122060) (lf 7986798679) (lf 7986798679)) (lf 139647305891884)))) (node (node (node (node (lf 1138821) (lf 100064618528822) (lf 1138821) (lf 1138821)) (node (lf 15302172834) (lf 1080976068271767580) (lf 15302172834) (lf 15302172834)) (node (lf 101553310987325458780586000) (lf 1144014369366540342) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 17114783983) (lf 5682272796012252938260) (lf 17114783983) (lf 17114783983))) (node (node (lf 81000833945388945089052676) (lf 1080987064931844192) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12819243183) (lf 954863182198259752) (lf 12819243183) (lf 12819243183)) (node (lf 136904298930329) (lf 1144040757645852744) (lf 136904298930329) (lf 136904298930329)) (node (lf 3277113) (lf 7969786155846221561878) (lf 3277113) (lf 3277113))) (node (node (lf 29139004497941) (lf 1026904284635496472) (lf 29139004497941) (lf 29139004497941)) (node (lf 11732696719070832476190) (lf 1117024657037197352) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 15369789637) (lf 9372063008604333998182) (lf 15369789637) (lf 15369789637)) (node (lf 3457393) (lf 8781587021274110623786) (lf 3457393) (lf 3457393))) (node (node (lf 50031738740763) (lf 116553870016540) (lf 50031738740763) (lf 50031738740763)) (node (lf 44535120453641) (lf 112155958018100) (lf 44535120453641) (lf 44535120453641)) (node (lf 140203907735759) (lf 7969876220142187741192) (lf 140203907735759) (lf 140203907735759)) (lf 126453166161948))) (node (node (node (lf 2483101701) (lf 126453166161978) (lf 2483101701) (lf 2483101701)) (node (lf 127005875298467) (lf 1026940568519524380) (lf 127005875298467) (lf 127005875298467)) (node (lf 5839167571) (lf 1026920777310191670) (lf 5839167571) (lf 5839167571)) (node (lf 3326217) (lf 7674539170375017906196) (lf 3326217) (lf 3326217))) (node (node (lf 1302673) (lf 83566373601304) (lf 1302673) (lf 1302673)) (node (lf 16174686383) (lf 5771952168) (lf 16174686383) (lf 16174686383)) (node (lf 794709) (lf 9371927886321861476428) (lf 794709) (lf 794709)) (node (lf 3260743) (lf 7010483408616565243930) (lf 3260743) (lf 3260743))) (node (node (lf 47832447000599) (lf 918817891968040984) (lf 47832447000599) (lf 47832447000599)) (node (lf 1597507) (lf 1008906378532012076) (lf 1597507) (lf 1597507)) (node (lf 16577781959) (lf 6051198663690790535176) (lf 16577781959) (lf 16577781959)) (lf 3359103)) (node (node (lf 2214846487) (lf 100059182432284) (lf 2214846487) (lf 2214846487)) (node (lf 129206509478091) (lf 119852807929908) (lf 129206509478091) (lf 129206509478091)) (node (lf 62129856716849) (lf 7453151215494289850380) (lf 62129856716849) (lf 62129856716849)) (lf 116557561364520))) (node (node (node (lf 319495) (lf 981896878281670732) (lf 319495) (lf 319495)) (node (lf 3288670217) (lf 1117024657037197340) (lf 3288670217) (lf 3288670217)) (node (lf 118761551708356) (lf 9371972910223507357750) (lf 118761551708356) (lf 118761551708356)) (node (lf 3195163) (lf 7305649324896429572116) (lf 3195163) (lf 3195163))) (node (node (lf 2214731785) (lf 83566373699608) (lf 2214731785) (lf 2214731785)) (node (lf 105015642841255) (lf 116554004594728) (lf 105015642841255) (lf 105015642841255)) (node (lf 1144037465285836958) (lf 8634085149367948017748) (lf 1144037465285836958) (lf 1144037465285836958)) (node (lf 3359063) (lf 7453232293481722200100) (lf 3359063) (lf 3359063))) (node (node (lf 13745439023113) (lf 8486421091800106762264) (lf 13745439023113) (lf 13745439023113)) (node (lf 55531042054213) (lf 1144050653250650156) (lf 55531042054213) (lf 55531042054213)) (node (lf 16108011748) (lf 5903651732698609958920) (lf 16108011748) (lf 16108011748)) (lf 83572212318232)) (node (node (lf 53328528777241) (lf 918834384642424860) (lf 53328528777241) (lf 53328528777241)) (node (lf 114912724082885) (lf 1053965465221333044) (lf 114912724082885) (lf 114912724082885)) (node (lf 1859795) (lf 7010456379322219577356) (lf 1859795) (lf 1859795)) (lf 9328558124))) (node (node (node (lf 684626317392527492) (lf 1144030862913814612) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1351106279510458380) (lf 3892740136) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 66526426882121) (lf 981901273039798344) (lf 66526426882121) (lf 66526426882121)) (node (lf 3260715) (lf 7969885233938512265236) (lf 3260715) (lf 3260715))) (node (node (lf 7674638256168252833928) (lf 918817891967926296) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3691323417) (lf 1144034160575987752) (lf 3691323417) (lf 3691323417)) (node (lf 15504023779) (lf 1144050653250650198) (lf 15504023779) (lf 15504023779)) (node (lf 3359079) (lf 7231916401692590342182) (lf 3359079) (lf 3359079))) (node (node (lf 84122774184073) (lf 1143997876692238360) (lf 84122774184073) (lf 84122774184073)) (node (lf 1026937276964839556) (lf 119852807700532) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 129207784521898) (lf 7305658325498614562824) (lf 129207784521898) (lf 129207784521898)) (lf 9328492572)) (node (node (lf 11476967587) (lf 116553870278684) (lf 11476967587) (lf 11476967587)) (node (lf 14027448519) (lf 1144050653250650164) (lf 14027448519) (lf 14027448519)) (node (lf 16712130791) (lf 6125057699778824273932) (lf 16712130791) (lf 16712130791)) (lf 116557292929076))))) (node (node (node (node (node (lf 155653) (lf 125353654517812) (lf 155653) (lf 155653)) (node (lf 15235080355) (lf 126450682888220) (lf 15235080355) (lf 15235080355)) (node (lf 16040714443) (lf 1053942375476838454) (lf 16040714443) (lf 16040714443)) (node (lf 1144050661371723958) (lf 7305658327697637818380) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 1138699) (lf 126450683002891) (lf 1138699) (lf 1138699)) (node (lf 3288719399) (lf 119852807651368) (lf 3288719399) (lf 3288719399)) (node (lf 53332287332377) (lf 126450683002952) (lf 53332287332377) (lf 53332287332377)) (node (lf 3522861) (lf 6051252714582900473878) (lf 3522861) (lf 3522861))) (node (node (lf 10134659219) (lf 1080947480969183256) (lf 10134659219) (lf 10134659219)) (node (lf 8120606745) (lf 1144037459110920232) (lf 8120606745) (lf 8120606745)) (node (lf 15504007363) (lf 9150639022727563657306) (lf 15504007363) (lf 15504007363)) (node (lf 3391851) (lf 7305766428382346068006) (lf 3391851) (lf 3391851))) (node (node (lf 88520954912905) (lf 9150611964845915668504) (lf 88520954912905) (lf 88520954912905)) (node (lf 98531217785703672605851654) (lf 116553870278708) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 69826572574823) (lf 7231916385199915925512) (lf 69826572574823) (lf 69826572574823)) (lf 9328607260))) (node (node (node (lf 1335431) (lf 1035927978913873974) (lf 1335431) (lf 1335431)) (node (lf 1368103) (lf 1008922871206674460) (lf 1368103) (lf 1368103)) (node (lf 132506252353743) (lf 954863182332723254) (lf 132506252353743) (lf 132506252353743)) (node (lf 3187075) (lf 7010438369321756573716) (lf 3187075) (lf 3187075))) (node (node (lf 112159649513604) (lf 1117018061242564708) (lf 112159649513604) (lf 112159649513604)) (node (lf 12819226791) (lf 1035927976698888232) (lf 12819226791) (lf 12819226791)) (node (lf 6107521051) (lf 8265096220299510841420) (lf 6107521051) (lf 6107521051)) (node (lf 3244351) (lf 7674728322658879438870) (lf 3244351) (lf 3244351))) (node (node (lf 117108257235091) (lf 1143997876691959832) (lf 117108257235091) (lf 117108257235091)) (node (lf 17114325175) (lf 112155286732844) (lf 17114325175) (lf 17114325175)) (node (lf 61029808136231) (lf 5903588682303826657288) (lf 61029808136231) (lf 61029808136231)) (node (lf 3506547) (lf 7969885257028256448574) (lf 3506547) (lf 3506547))) (node (node (lf 119857170497674) (lf 126450682626076) (lf 119857170497674) (lf 119857170497674)) (node (lf 48933703852041) (lf 1117004865827602484) (lf 48933703852041) (lf 48933703852041)) (node (lf 140203773485263) (lf 7969930263337716285448) (lf 140203773485263) (lf 140203773485263)) (lf 136347495137291))) (node (node (node (lf 11074084997) (lf 112155286896647) (lf 11074084997) (lf 11074084997)) (node (lf 1035927981531652230) (lf 1144034160575987740) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14295916691) (lf 8265123229802647207990) (lf 14295916691) (lf 14295916691)) (node (lf 3244303) (lf 6272613642368306118676) (lf 3244303) (lf 3244303))) (node (node (lf 1695883) (lf 954846689523630104) (lf 1695883) (lf 1695883)) (node (lf 3959873587) (lf 128649974579240) (lf 3959873587) (lf 3959873587)) (node (lf 630813) (lf 9150611993433217990732) (lf 630813) (lf 630813)) (node (lf 3162443) (lf 6125057707475405668378) (lf 3162443) (lf 3162443))) (node (node (lf 84023517546408279848181766) (lf 954846689523990552) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 13624713411) (lf 1144014369366392876) (lf 13624713411) (lf 13624713411)) (node (lf 127008828350631) (lf 7674512142180183867400) (lf 127008828350631) (lf 127008828350631)) (lf 3506559)) (node (node (lf 10805829787) (lf 5771788316) (lf 10805829787) (lf 10805829787)) (node (lf 8043708269824413548682) (lf 131948912230452) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16175194289) (lf 5903633720499123699724) (lf 16175194289) (lf 16175194289)) (lf 125353386082344))) (node (node (node (lf 1630343) (lf 981901276328181844) (lf 1630343) (lf 1630343)) (node (lf 90068884532267569981440010) (lf 4832198696) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12618104419557713788998) (lf 5771952186) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3277089) (lf 6494019607249497178132) (lf 3277089) (lf 3277089))) (node (node (lf 5436219409) (lf 954846689523728408) (lf 5436219409) (lf 5436219409)) (node (lf 135802505322647) (lf 1053958868151468072) (lf 135802505322647) (lf 135802505322647)) (node (lf 53332287299617) (lf 9150621005030519259220) (lf 53332287299617) (lf 53332287299617)) (node (lf 3391835) (lf 7231916400593078714404) (lf 3391835) (lf 3391835))) (node (node (lf 1677910025) (lf 8043735262827291246616) (lf 1677910025) (lf 1677910025)) (node (lf 125907840311491) (lf 100061329932340) (lf 125907840311491) (lf 125907840311491)) (node (lf 61030076604459) (lf 8781370829800298774536) (lf 61030076604459) (lf 61030076604459)) (lf 83571944112152)) (node (node (lf 15100813471) (lf 1026920777309929500) (lf 15100813471) (lf 15100813471)) (node (lf 114362968260748) (lf 1080989262411497524) (lf 114362968260748) (lf 114362968260748)) (node (lf 8523817079) (lf 7969687071156861091852) (lf 8523817079) (lf 8523817079)) (lf 116557561364524)))) (node (node (node (node (lf 286731) (lf 136348502523956) (lf 286731) (lf 286731)) (node (lf 1351717) (lf 139646433034268) (lf 1351717) (lf 1351717)) (node (lf 1712209) (lf 100061330079798) (lf 1712209) (lf 1712209)) (node (lf 16712122584) (lf 7674611223571009454092) (lf 16712122584) (lf 16712122584))) (node (node (lf 614411) (lf 1117012563684425818) (lf 614411) (lf 614411)) (node (lf 4228243499) (lf 128649974415400) (lf 4228243499) (lf 4228243499)) (node (lf 66526963769417) (lf 1117012562409111624) (lf 66526963769417) (lf 66526963769417)) (node (lf 3260721) (lf 6493992586751244533782) (lf 3260721) (lf 3260721))) (node (node (lf 10403111059) (lf 83566776451096) (lf 10403111059) (lf 10403111059)) (node (lf 34638576050203) (lf 1144039658134208552) (lf 34638576050203) (lf 34638576050203)) (node (lf 8634112179769926238370) (lf 9150621011627589025888) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3244399) (lf 7674728331454972461094) (lf 3244399) (lf 3244399))) (node (node (lf 720660063086346376) (lf 9150666008041444212760) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 126457193447558) (lf 125351037042740) (lf 126457193447558) (lf 126457193447558)) (node (lf 110621361578709332299202606) (lf 8781442887394336833544) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 116557292929052))) (node (node (node (lf 1597579) (lf 1116992772475125814) (lf 1597579) (lf 1597579)) (node (lf 88858040197222780681601030) (lf 1080980466318344220) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 132506252353681) (lf 8486457137089800208438) (lf 132506252353681) (lf 132506252353681)) (node (lf 3350935) (lf 6051225691885624573972) (lf 3350935) (lf 3350935))) (node (node (lf 253963) (lf 1144040757645852683) (lf 253963) (lf 253963)) (node (lf 1450033) (lf 1144014369366392872) (lf 1450033) (lf 1450033)) (node (lf 14698504347) (lf 9150539935839179931724) (lf 14698504347) (lf 14698504347)) (node (lf 3547567) (lf 7674755344256643710998) (lf 3547567) (lf 3547567))) (node (node (lf 116558434312338) (lf 819738700836945944) (lf 116558434312338) (lf 116558434312338)) (node (lf 140200551833759) (lf 125351036878892) (lf 140200551833759) (lf 140200551833759)) (node (lf 13208400242012120989734) (lf 7231754255613330292744) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3424633) (lf 7969903274725300846660) (lf 3424633) (lf 3424633))) (node (node (lf 15944730714125) (lf 3490021404) (lf 15944730714125) (lf 15944730714125)) (node (lf 58829979623499) (lf 1008922871206674484) (lf 58829979623499) (lf 58829979623499)) (node (lf 9372026984762366017742) (lf 6051198665889813790732) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 9060122664))) (node (node (node (lf 13221601413) (lf 9328836680) (lf 13221601413) (lf 13221601413)) (node (lf 22542605918217) (lf 1080987063388209180) (lf 22542605918217) (lf 22542605918217)) (node (lf 1744981) (lf 8412724203990356328502) (lf 1744981) (lf 1744981)) (node (lf 3227925) (lf 7305631310497920057364) (lf 3227925) (lf 3227925))) (node (node (lf 1433759) (lf 1026904284635299864) (lf 1433759) (lf 1433759)) (node (lf 3557072917) (lf 954875276826345512) (lf 3557072917) (lf 3557072917)) (node (lf 17114603727) (lf 1008922871206690900) (lf 17114603727) (lf 17114603727)) (node (lf 3178833) (lf 6494001599448057430048) (lf 3178833) (lf 3178833))) (node (node (lf 100615985488019) (lf 1026904284635660312) (lf 100615985488019) (lf 100615985488019)) (node (lf 14161600707) (lf 1008922871206674476) (lf 14161600707) (lf 14161600707)) (node (lf 135805189808295) (lf 6124994647185017716744) (lf 135805189808295) (lf 135805189808295)) (lf 83571943735320)) (node (node (lf 10671579287) (lf 126450682724380) (lf 10671579287) (lf 10671579287)) (node (lf 8634058124478159274122) (lf 1026940568519524404) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 974947) (lf 7231799293808627335180) (lf 974947) (lf 974947)) (lf 128652189450280))) (node (node (node (lf 40134926082057) (lf 1026937272601968724) (lf 40134926082057) (lf 40134926082057)) (node (lf 128654538793098) (lf 123151745122344) (lf 128654538793098) (lf 128654538793098)) (node (lf 53332287348821) (lf 123151745466426) (lf 53332287348821) (lf 53332287348821)) (node (lf 3227943) (lf 7674638249566820237332) (lf 3227943) (lf 3227943))) (node (node (lf 14026940557) (lf 1026904284635398168) (lf 14026940557) (lf 14026940557)) (node (lf 1107989974220161174) (lf 119852807929896) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 15101206689) (lf 1035947767908483158) (lf 15101206689) (lf 15101206689)) (node (lf 3514795) (lf 7305793448880598712356) (lf 3514795) (lf 3514795))) (node (node (lf 1677893641) (lf 8634031073187070640152) (lf 1677893641) (lf 1677893641)) (node (lf 125907840311429) (lf 1035927976698888244) (lf 125907840311429) (lf 125907840311429)) (node (lf 131407411962059) (lf 7231862342004387381256) (lf 131407411962059) (lf 131407411962059)) (lf 1026904286984699928)) (node (node (lf 15100813457) (lf 1116992771199516700) (lf 15100813457) (lf 15100813457)) (node (lf 5436465227) (lf 1117019159478976564) (lf 5436465227) (lf 5436465227)) (node (lf 8523800679) (lf 6272613637970259607564) (lf 8523800679) (lf 8523800679)) (lf 128652189450284)))) (node (node (node (node (lf 548899) (lf 100064618414134) (lf 548899) (lf 548899)) (node (lf 55528894341157) (lf 1008918473160097820) (lf 55528894341157) (lf 55528894341157)) (node (lf 62128917192781) (lf 1035927976699035702) (lf 62128917192781) (lf 62128917192781)) (node (lf 210015244697662) (lf 7674728317161321299980) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 1663115) (lf 1035951068658057312) (lf 1663115) (lf 1663115)) (node (lf 7449600047) (lf 100059450884136) (lf 7449600047) (lf 7449600047)) (node (lf 136904298930389) (lf 1080989262411497544) (lf 136904298930389) (lf 136904298930389)) (node (lf 3424565) (lf 8781397859094644441110) (lf 3424565) (lf 3424565))) (node (node (lf 14161240211) (lf 83568655499288) (lf 14161240211) (lf 14161240211)) (node (lf 69823216705591) (lf 1144040757645852712) (lf 69823216705591) (lf 69823216705591)) (node (lf 1603336999258325028) (lf 9150666049822886068324) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3375473) (lf 7969786166841337839658) (lf 3375473) (lf 3375473))) (node (node (lf 972865490711117960) (lf 100059182333980) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 48933166964805) (lf 136347495497780) (lf 48933166964805) (lf 48933166964805)) (node (lf 132507192090799) (lf 7305793433487435923464) (lf 132507192090799) (lf 132507192090799)) (lf 123154631229468))) (node (node (node (lf 7158066364012550996100) (lf 123154631229498) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88859811120685952352403462) (lf 136347495612444) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1080987069898670224) (lf 9371900852629469298742) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 3227913) (lf 7010456383720266088468) (lf 3227913) (lf 3227913))) (node (node (lf 81605370723245044590002182) (lf 1144050654123114616) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11215841098488869093392) (lf 136347495383080) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 745557) (lf 8634058123372137234508) (lf 745557) (lf 745557)) (node (lf 3162439) (lf 6125039693076896153626) (lf 3162439) (lf 3162439))) (node (node (lf 1237015) (lf 8855256894083166552088) (lf 1237015) (lf 1237015)) (node (lf 12819243169) (lf 139646432870444) (lf 12819243169) (lf 12819243169)) (node (lf 16577847527) (lf 5534689829625983565832) (lf 16577847527) (lf 16577847527)) (lf 3187075)) (node (node (lf 1946329101) (lf 123151745122332) (lf 1946329101) (lf 1946329101)) (node (lf 99740291233317385788735498) (lf 1080980466318344244) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 9372026984762097385646) (lf 7010429357724455305228) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 9060286504))) (node (node (node (lf 7231862348606289805445) (lf 126450682888203) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 3288670245) (lf 1117019159478976540) (lf 3288670245) (lf 3288670245)) (node (lf 119311307530437) (lf 9150593966940080570422) (lf 119311307530437) (lf 119311307530437)) (node (lf 3277079) (lf 6272631656766815633428) (lf 3277079) (lf 3277079))) (node (node (lf 1187857) (lf 1116976278524887064) (lf 1187857) (lf 1187857)) (node (lf 4228309015) (lf 1026932871938015272) (lf 4228309015) (lf 4228309015)) (node (lf 139653010899150) (lf 9150566961834990714964) (lf 139653010899150) (lf 139653010899150)) (node (lf 3375445) (lf 7010510435711887654948) (lf 3375445) (lf 3375445))) (node (node (lf 819742003801809030) (lf 7822338305145354944536) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 1613893) (lf 1117015860944044076) (lf 1613893) (lf 1613893)) (node (lf 16712081639) (lf 7305586267904576503816) (lf 16712081639) (lf 16712081639)) (lf 83572212269080)) (node (node (lf 1302679) (lf 139646432870428) (lf 1302679) (lf 1302679)) (node (lf 44535388921869) (lf 1144034160575987764) (lf 44535388921869) (lf 44535388921869)) (node (lf 2023651) (lf 6051225687487578062860) (lf 2023651) (lf 2023651)) (lf 136348502523944))) (node (node (node (lf 79791760605869319544422404) (lf 1080980467862077524) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 24741897609229) (lf 136347495268392) (lf 24741897609229) (lf 24741897609229)) (node (lf 53332287348809) (lf 981896874993221704) (lf 53332287348809) (lf 53332287348809)) (node (lf 3162411) (lf 7674728321559367811092) (lf 3162411) (lf 3162411))) (node (node (lf 11879587985) (lf 1116976278524985368) (lf 11879587985) (lf 11879587985)) (node (lf 3691421737) (lf 139646433148968) (lf 3691421737) (lf 3691421737)) (node (lf 6913040483) (lf 1117015860944044118) (lf 6913040483) (lf 6913040483)) (node (lf 3457381) (lf 6494019617145101828134) (lf 3457381) (lf 3457381))) (node (node (lf 5972959257) (lf 1008889885857857560) (lf 5972959257) (lf 5972959257)) (node (lf 1026932878448541828) (lf 1144014369366392884) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 130857656139978) (lf 6494001586253917896712) (lf 130857656139978) (lf 130857656139978)) (lf 1080947482513244184)) (node (node (lf 2885984291) (lf 123151745237020) (lf 2885984291) (lf 2885984291)) (node (lf 7449731147) (lf 1144042956669141044) (lf 7449731147) (lf 7449731147)) (node (lf 7986798647) (lf 7305631306099873546252) (lf 7986798647) (lf 7986798647)) (lf 100064618266676)))) (node (node (node (node (lf 1204357) (lf 981884783653765174) (lf 1204357) (lf 1204357)) (node (lf 125355399856260) (lf 1117004865827602460) (lf 125355399856260) (lf 125355399856260)) (node (lf 101553901283135817486237712) (lf 7822338321638029361206) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 140204310388927) (lf 5903633724897170210836) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 112709673787525) (lf 1117015861950873696) (lf 112709673787525) (lf 112709673787525)) (node (lf 16040468655) (lf 100061329932328) (lf 16040468655) (lf 16040468655)) (node (lf 123159866671256) (lf 1080992560946430024) (lf 123159866671256) (lf 123159866671256)) (node (lf 3359035) (lf 7674701301061115166742) (lf 3359035) (lf 3359035))) (node (node (lf 46731190542357) (lf 1035911484024455192) (lf 46731190542357) (lf 46731190542357)) (node (lf 11732696719070564040734) (lf 1144046255204073512) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 15369789605) (lf 9150666053121420951658) (lf 15369789605) (lf 15369789605)) (node (lf 3482023) (lf 7674728336952530599984) (lf 3482023) (lf 3482023))) (node (node (lf 85232590957989897410068490) (lf 5771690012) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 48933166964745) (lf 981896874993221684) (lf 48933166964745) (lf 48933166964745)) (node (lf 140203907735727) (lf 8781532959386884407304) (lf 140203907735727) (lf 140203907735727)) (lf 128652189450268))) (node (node (node (lf 4630585349) (lf 128652189450298) (lf 4630585349) (lf 4630585349)) (node (lf 127005875364007) (lf 1035947767908483100) (lf 127005875364007) (lf 127005875364007)) (node (lf 6107603027) (lf 1035927976699150390) (lf 6107603027) (lf 6107603027)) (node (lf 3195149) (lf 7969687075554907602964) (lf 3195149) (lf 3195149))) (node (node (lf 1433745) (lf 819738698689249304) (lf 1433745) (lf 1433745)) (node (lf 16174686353) (lf 119852807815208) (lf 16174686353) (lf 16174686353)) (node (lf 794701) (lf 8634085144969901506636) (lf 794701) (lf 794701)) (node (lf 3293511) (lf 7231844337501482516506) (lf 3293511) (lf 3293511))) (node (node (lf 47830836371475) (lf 954846689523875864) (lf 47830836371475) (lf 47830836371475)) (node (lf 4765294659) (lf 1026920777309929516) (lf 4765294659) (lf 4765294659)) (node (lf 16577781927) (lf 6272559592575707807752) (lf 16577781927) (lf 16577781927)) (lf 3383707)) (node (node (lf 4228128799) (lf 3892740124) (lf 4228128799) (lf 4228128799)) (node (lf 120410282221763) (lf 123151745466420) (lf 120410282221763) (lf 120410282221763)) (node (lf 202317723713616) (lf 7674512144379207122956) (lf 202317723713616) (lf 202317723713616)) (lf 9060401192))) (node (node (node (lf 581639) (lf 1008918476045942860) (lf 581639) (lf 581639)) (node (lf 1400875) (lf 1144046255204073500) (lf 1400875) (lf 1400875)) (node (lf 118761551708308) (lf 8855473083357955145782) (lf 118761551708308) (lf 118761551708308)) (node (lf 3277083) (lf 7674584206371291693076) (lf 3277083) (lf 3277083))) (node (node (lf 3288473609) (lf 819738698689347608) (lf 3288473609) (lf 3288473609)) (node (lf 105015642841239) (lf 981901273039798312) (lf 105015642841239) (lf 105015642841239)) (node (lf 139653010800798) (lf 8855446078252865290324) (lf 139653010800798) (lf 139653010800798)) (node (lf 3408215) (lf 7674593222366639472676) (lf 3408215) (lf 3408215))) (node (node (lf 1677910037) (lf 8633995044390051610648) (lf 1677910037) (lf 1677910037)) (node (lf 55531042086981) (lf 100059450884148) (lf 55531042086981) (lf 55531042086981)) (node (lf 16644882660) (lf 6051252706886319079432) (lf 16644882660) (lf 16644882660)) (lf 83571943997464)) (node (node (lf 10625473221738958618640) (lf 954863182198259740) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 114912724082829) (lf 1080987063388209204) (lf 114912724082829) (lf 114912724082829)) (node (lf 1859763) (lf 7231817308207136849932) (lf 1859763) (lf 1859763)) (lf 100064886702124))) (node (node (node (lf 684626317392527492) (lf 119855827861590) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1351104630041640972) (lf 4832264232) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 48934106505241) (lf 1008922871206674504) (lf 48934106505241) (lf 48934106505241)) (node (lf 3309867) (lf 8781541973183208931348) (lf 3309867) (lf 3309867))) (node (node (lf 1204243) (lf 954846689523761176) (lf 1204243) (lf 1204243)) (node (lf 8120623145) (lf 1026943867054456872) (lf 8120623145) (lf 8120623145)) (node (lf 15772459235) (lf 8412724223781565628506) (lf 15772459235) (lf 15772459235)) (node (lf 3408231) (lf 7305703377987562766374) (lf 3408231) (lf 3408231))) (node (node (lf 119307280507029) (lf 8265123213309972791320) (lf 119307280507029) (lf 119307280507029)) (node (lf 1630279) (lf 123151745237044) (lf 1630279) (lf 1630279)) (node (lf 1071985919098699946) (lf 7674593206973476683784) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 9060122652)) (node (node (lf 12013838499) (lf 5771952156) (lf 12013838499) (lf 12013838499)) (node (lf 1712335) (lf 100060390441014) (lf 1712335) (lf 1712335)) (node (lf 16712130743) (lf 6272631652368769122316) (lf 16712130743) (lf 16712130743)) (lf 116557561364532))))) (node (node (node (node (node (lf 286725) (lf 126450682724363) (lf 286725) (lf 286725)) (node (lf 12013887651) (lf 128649974579228) (lf 12013887651) (lf 12013887651)) (node (lf 1695943) (lf 1116992771199549494) (lf 1695943) (lf 1695943)) (node (lf 2039929) (lf 7969741114352389636108) (lf 2039929) (lf 2039929))) (node (node (lf 106507) (lf 1008926172627337306) (lf 106507) (lf 106507)) (node (lf 4228259887) (lf 123151745187880) (lf 4228259887) (lf 4228259887)) (node (lf 66526426865737) (lf 136347495612488) (lf 66526426865737) (lf 66526426865737)) (node (lf 3178801) (lf 7969714098252183502870) (lf 3178801) (lf 3178801))) (node (node (lf 10403094675) (lf 1116976278525018136) (lf 10403094675) (lf 10403094675)) (node (lf 8120508441) (lf 1035953265466703912) (lf 8120508441) (lf 8120508441)) (node (lf 15504007331) (lf 9372063002007264231514) (lf 15504007331) (lf 15504007331)) (node (lf 3441003) (lf 7674701309857208188966) (lf 3441003) (lf 3441003))) (node (node (lf 119307817394325) (lf 9150620972045170425880) (lf 119307817394325) (lf 119307817394325)) (node (lf 98531217821735768159698950) (lf 5771952180) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 69826438324327) (lf 7305703361494888349704) (lf 69826438324327) (lf 69826438324327)) (lf 9060286492))) (node (node (node (lf 1597575) (lf 1053942377691824182) (lf 1597575) (lf 1597575)) (node (lf 56627600613411) (lf 1026937269984591900) (lf 56627600613411) (lf 56627600613411)) (node (lf 132506252353741) (lf 8043735279319965663286) (lf 132506252353741) (lf 132506252353741)) (node (lf 3195139) (lf 7231799298206673846292) (lf 3195139) (lf 3195139))) (node (node (lf 253969) (lf 1053968763756265483) (lf 253969) (lf 253969)) (node (lf 16040452263) (lf 1053942375476805672) (lf 16040452263) (lf 16040452263)) (node (lf 1558295504352788506) (lf 8486457149184428113996) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3277119) (lf 7969876227838769135638) (lf 3277119) (lf 3277119))) (node (node (lf 117108257235077) (lf 819738699897421848) (lf 117108257235077) (lf 117108257235077)) (node (lf 17114325167) (lf 116553870114860) (lf 17114325167) (lf 17114325167)) (node (lf 13208400242012121219142) (lf 6051162634893771505672) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3252619) (lf 7969930293024530235454) (lf 3252619) (lf 3252619))) (node (node (lf 981871590588432522) (lf 131948911853596) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 12101460473106039095364) (lf 1144026463994478644) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 140203773485231) (lf 5534689831825006821388) (lf 140203773485231) (lf 140203773485231)) (lf 136348770959388))) (node (node (node (lf 13221568645) (lf 112159514787912) (lf 13221568645) (lf 13221568645)) (node (lf 8486322024707295297670) (lf 1026943867054456860) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14698569923) (lf 8412697182392592056374) (lf 14698569923) (lf 14698569923)) (node (lf 3260687) (lf 6493974571253223391252) (lf 3260687) (lf 3260687))) (node (node (lf 1302663) (lf 83568655302680) (lf 1302663) (lf 1302663)) (node (lf 12282388643) (lf 131948912115752) (lf 12282388643) (lf 12282388643)) (node (lf 15101288655) (lf 9150621000632472748108) (lf 15101288655) (lf 15101288655)) (node (lf 3195211) (lf 6125057710773940551712) (lf 3195211) (lf 3195211))) (node (node (lf 84023517546408279781031942) (lf 83568655663128) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 14161584323) (lf 112155286896684) (lf 14161584323) (lf 14161584323)) (node (lf 135805726941383) (lf 7969660047360073564168) (lf 135805726941383) (lf 135805726941383)) (lf 9060286475)) (node (node (lf 10805829783) (lf 119852807651356) (lf 10805829783) (lf 10805829783)) (node (lf 8634004080183119200394) (lf 136347495612468) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 132507191877809) (lf 6051207673089068548108) (lf 132507191877809) (lf 132507191877809)) (lf 125353654517800))) (node (node (node (lf 1122313) (lf 1008922873824018516) (lf 1122313) (lf 1122313)) (node (lf 129204361715875) (lf 112155286667304) (lf 129204361715875) (lf 129204361715875)) (node (lf 12618104419557713788950) (lf 131948912115770) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3293473) (lf 7674611227969055965204) (lf 3293473) (lf 3293473))) (node (node (lf 9731940489) (lf 83568655400984) (lf 9731940489) (lf 9731940489)) (node (lf 135801968320663) (lf 1080980466318344232) (lf 135801968320663) (lf 135801968320663)) (node (lf 1585320401054597152) (lf 9150639019429028773972) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3539291) (lf 7305703376888051138596) (lf 3539291) (lf 3539291))) (node (node (lf 48929945346057) (lf 8265096191712208519192) (lf 48929945346057) (lf 48929945346057)) (node (lf 125908377182403) (lf 981884780365135924) (lf 125908377182403) (lf 125908377182403)) (node (lf 1630363545429098570) (lf 6125057697579801018376) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 83572212547608)) (node (node (lf 10805780625) (lf 1035927976698888220) (lf 10805780625) (lf 10805780625)) (node (lf 112713499443340) (lf 1117018059967332404) (lf 112713499443340) (lf 112713499443340)) (node (lf 8121147495) (lf 8781343810401557757964) (lf 8121147495) (lf 8121147495)) (lf 123154631229484)))) (node (node (node (node (lf 548875) (lf 136348770959412) (lf 548875) (lf 548875)) (node (lf 29140078370853) (lf 954875276826345500) (lf 29140078370853) (lf 29140078370853)) (node (lf 53331750412361) (lf 981884780365283382) (lf 53331750412361) (lf 53331750412361)) (node (lf 2089087) (lf 7969759128750899150860) (lf 2089087) (lf 2089087))) (node (node (lf 1155211) (lf 1144034161448697946) (lf 1155211) (lf 1155211)) (node (lf 7449468971) (lf 131948911951912) (lf 7449468971) (lf 7449468971)) (node (lf 53332287234073) (lf 1026943867054456904) (lf 53332287234073) (lf 53332287234073)) (node (lf 3309873) (lf 7969732112650693017622) (lf 3309873) (lf 3309873))) (node (node (lf 12013723795) (lf 83567715975192) (lf 12013723795) (lf 12013723795)) (node (lf 1414164371814629418) (lf 1053968763756265512) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1876069) (lf 9150639026026098540640) (lf 1876069) (lf 1876069)) (node (lf 3285391) (lf 7674737338654227218470) (lf 3285391) (lf 3285391))) (node (node (lf 972865490711134356) (lf 9372062965723380514840) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 126457663250566) (lf 126450682888244) (lf 126457663250566) (lf 126457663250566)) (node (lf 132507192090855) (lf 7305766411889671651336) (lf 132507192090855) (lf 132507192090855)) (lf 116557561364508))) (node (node (node (lf 1335443) (lf 9328721978) (lf 1335443) (lf 1335443)) (node (lf 88859811084653856798556166) (lf 1117009263874179100) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1080987069898670284) (lf 8634031089679745056822) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 3482023) (lf 6125012668180596998164) (lf 3482023) (lf 3482023))) (node (node (lf 385055) (lf 1117021359777448042) (lf 385055) (lf 385055)) (node (lf 26941189365801) (lf 116553870164008) (lf 26941189365801) (lf 26941189365801)) (node (lf 120410684874907) (lf 9371900864724097204300) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195205) (lf 7969930271034297679894) (lf 3195205) (lf 3195205))) (node (node (lf 954846693886673028) (lf 8043600154838469885976) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1144019320927797406) (lf 126450682724396) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 16040911075) (lf 7453115184498247565320) (lf 16040911075) (lf 16040911075)) (node (lf 3449251) (lf 7969930296323065118788) (lf 3449251) (lf 3449251))) (node (node (lf 1946378261) (lf 100059182366748) (lf 1946378261) (lf 1946378261)) (node (lf 99739700883462732043010058) (lf 1026937269984591924) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 9372026984762366017710) (lf 6124985642184786214924) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 9328558120))) (node (node (node (lf 11074183301) (lf 119856096297032) (lf 11074183301) (lf 11074183301)) (node (lf 3288670247) (lf 1117015860944044060) (lf 3288670247) (lf 3288670247)) (node (lf 5704933397) (lf 8486511180285328752694) (lf 5704933397) (lf 5704933397)) (node (lf 3162391) (lf 7674566191972782178324) (lf 3162391) (lf 3162391))) (node (node (lf 1695903) (lf 1035911484024258584) (lf 1695903) (lf 1695903)) (node (lf 1387137825643986964) (lf 112155958018088) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 17114603679) (lf 1117009263874195540) (lf 17114603679) (lf 17114603679)) (node (lf 3211601) (lf 7969885240535582031904) (lf 3211601) (lf 3211601))) (node (node (lf 6715326495144419672198) (lf 1080947480969412632) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 15235342531) (lf 1117009263874179116) (lf 15235342531) (lf 15235342531)) (node (lf 9076870067985174806694) (lf 6272568599774962565128) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 83572212170776)) (node (node (lf 12819095707) (lf 128649974415388) (lf 12819095707) (lf 12819095707)) (node (lf 1679437) (lf 1053962166686400564) (lf 1679437) (lf 1679437)) (node (lf 811091) (lf 7453160222693544607756) (lf 811091) (lf 811091)) (lf 131950455947304))) (node (node (node (lf 79790579942186610048679940) (lf 1035944471588290644) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 128654337392778) (lf 125351036813352) (lf 128654337392778) (lf 128654337392778)) (node (lf 48934106603593) (lf 1117015860944044090) (lf 48934106603593) (lf 48934106603593)) (node (lf 3260711) (lf 7969786154746709934100) (lf 3260711) (lf 3260711))) (node (node (lf 10805715081) (lf 1035911484024356888) (lf 10805715081) (lf 10805715081)) (node (lf 1107986125593821334) (lf 123151745466408) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 123709622460577) (lf 1117012562409111638) (lf 123709622460577) (lf 123709622460577)) (node (lf 3375461) (lf 7674737337554715590692) (lf 3375461) (lf 3375461))) (node (node (lf 5972893717) (lf 8855392002071987912728) (lf 5972893717) (lf 5972893717)) (node (lf 125908377182341) (lf 1053942375476805684) (lf 125908377182341) (lf 125908377182341)) (node (lf 131407411962027) (lf 7305649318299359805448) (lf 131407411962027) (lf 131407411962027)) (lf 1026904287253135384)) (node (node (lf 1008894837821472912) (lf 1144014369366392860) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 5436465223) (lf 1144040757645852724) (lf 5436465223) (lf 5436465223)) (node (lf 8523800663) (lf 6493974566855176880140) (lf 8523800663) (lf 8523800663)) (lf 131950724382764)))) (node (node (node (node (lf 77978150488493595035746308) (lf 954863185621057590) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 55528894275589) (lf 1035940071326973980) (lf 55528894275589) (lf 55528894275589)) (node (lf 62128917192777) (lf 1080963973643829302) (lf 62128917192777) (lf 62128917192777)) (node (lf 210015244632126) (lf 7969876222341210996748) (lf 210015244632126) (lf 210015244632126))) (node (node (lf 1155085) (lf 1035951066443415563) (lf 1155085) (lf 1155085)) (node (lf 11879702699) (lf 100060390408232) (lf 11879702699) (lf 11879702699)) (node (lf 123709622493337) (lf 1053968763756265544) (lf 123709622493337) (lf 123709622493337)) (node (lf 3473717) (lf 6494019608349008805910) (lf 3473717) (lf 3473717))) (node (node (lf 7748434236364146507923) (lf 981868287690702872) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 69823216705567) (lf 1080992560946429992) (lf 69823216705567) (lf 69823216705567)) (node (lf 1603336999258325028) (lf 9150639029324633423974) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3408241) (lf 8781505956480817807402) (lf 3408241) (lf 3408241))) (node (node (lf 1269787) (lf 4832165916) (lf 1269787) (lf 1269787)) (node (lf 40136939708425) (lf 139646433034292) (lf 40136939708425) (lf 40136939708425)) (node (lf 140203907735783) (lf 7453367386077380771848) (lf 140203907735783) (lf 140203907735783)) (lf 125353654517788))) (node (node (node (lf 1089541) (lf 125353654517818) (lf 1089541) (lf 1089541)) (node (lf 100617059360931) (lf 139646433148956) (lf 100617059360931) (lf 100617059360931)) (node (lf 1080987069898653840) (lf 981884780365398070) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 3260681) (lf 7231817312605183361044) (lf 3260681) (lf 3260681))) (node (node (lf 1187979) (lf 83565568294936) (lf 1187979) (lf 1187979)) (node (lf 91882494582086001678942224) (lf 112155286896680) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 745549) (lf 8855419052257054507084) (lf 745549) (lf 745549)) (node (lf 3211591) (lf 6272613645666841002010) (lf 3211591) (lf 3211591))) (node (node (lf 30238650343447) (lf 9150404799263056248856) (lf 30238650343447) (lf 30238650343447)) (node (lf 1450145) (lf 100060390408236) (lf 1450145) (lf 1450145)) (node (lf 16040911047) (lf 5682263782215928414216) (lf 16040911047) (lf 16040911047)) (lf 3219847)) (node (node (lf 1302559) (lf 125351036813340) (lf 1302559) (lf 1302559)) (node (lf 113813212455107) (lf 1117009263874179124) (lf 113813212455107) (lf 113813212455107)) (node (lf 9372022478413690945710) (lf 7231790286609372577804) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 9328721960))) (node (node (node (lf 73735) (lf 128652189450312) (lf 73735) (lf 73735)) (node (lf 26940786647049) (lf 1144040757645852700) (lf 26940786647049) (lf 26940786647049)) (node (lf 119311307530389) (lf 9371954895824997842998) (lf 119311307530389) (lf 119311307530389)) (node (lf 3293463) (lf 6493992585651732906004) (lf 3293463) (lf 3293463))) (node (node (lf 1140957193) (lf 1143997876691763224) (lf 1140957193) (lf 1140957193)) (node (lf 3691307031) (lf 1117004865827602472) (lf 3691307031) (lf 3691307031)) (node (lf 123159933730974) (lf 8412724220483030745172) (lf 123159933730974) (lf 123159933730974)) (node (lf 3473749) (lf 7231871364596804927524) (lf 3473749) (lf 3473749))) (node (node (lf 819742003734659206) (lf 918817892639277080) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 46734412161093) (lf 1144039658134208556) (lf 46734412161093) (lf 46734412161093)) (node (lf 16712081637) (lf 7674521149379438624776) (lf 16712081637) (lf 16712081637)) (lf 819738704125280280)) (node (node (lf 1564831) (lf 100059450884124) (lf 1564831) (lf 1564831)) (node (lf 42336231399437) (lf 1026943867054456884) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023635) (lf 6125012663782550487052) (lf 2023635) (lf 2023635)) (lf 136348770959400))) (node (node (node (lf 79791760605869320014209030) (lf 1080980468130512980) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 26941055082509) (lf 139646432804904) (lf 26941055082509) (lf 26941055082509)) (node (lf 66526963769431) (lf 1008918473160097864) (lf 66526963769431) (lf 66526963769431)) (node (lf 3195179) (lf 7969876226739257507860) (lf 3195179) (lf 3195179))) (node (node (lf 14027071633) (lf 1143997876691861528) (lf 14027071633) (lf 14027071633)) (node (lf 3691421721) (lf 1008926169741606952) (lf 3691421721) (lf 3691421721)) (node (lf 7181475939) (lf 1144037459110920278) (lf 7181475939) (lf 7181475939)) (node (lf 3506533) (lf 7010528451209908797478) (lf 3506533) (lf 3506533))) (node (node (lf 5972893705) (lf 1026904284635775000) (lf 5972893705) (lf 5972893705)) (node (lf 1026937276495052932) (lf 4832313396) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 130857656139946) (lf 7010510420318724866056) (lf 130857656139946) (lf 130857656139946)) (lf 1116976279800709144)) (node (node (lf 2886000675) (lf 136347495383068) (lf 2886000675) (lf 2886000675)) (node (lf 7449731143) (lf 1117024657037197364) (lf 7449731143) (lf 7449731143)) (node (lf 7986667575) (lf 7674566187574735667212) (lf 7986667575) (lf 7986667575)) (lf 9328607284)))) (node (node (node (node (lf 1335429) (lf 1008906381149601846) (lf 1335429) (lf 1335429)) (node (lf 125355399856260) (lf 1144026463994478620) (lf 125355399856260) (lf 125355399856260)) (node (lf 101553901350691461298454544) (lf 8043699250522946633782) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 17114783935) (lf 6124994653782087483412) (lf 17114783935) (lf 17114783935))) (node (node (lf 79174300680324) (lf 1117015862219309152) (lf 79174300680324) (lf 79174300680324)) (node (lf 11745452199) (lf 981884780365135912) (lf 11745452199) (lf 11745452199)) (node (lf 136354006204568) (lf 1144042956669141064) (lf 136354006204568) (lf 136354006204568)) (node (lf 3391803) (lf 8781505945485701529622) (lf 3391803) (lf 3391803))) (node (node (lf 46732801155093) (lf 1053925882802372632) (lf 46732801155093) (lf 46732801155093)) (node (lf 96114251522628260181950494) (lf 1144050653250650152) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15369543845) (lf 5460866824533992112136) (lf 15369543845) (lf 15369543845)) (node (lf 3359091) (lf 7674737344151785357360) (lf 3359091) (lf 3359091))) (node (node (lf 86871821664394) (lf 119852807553052) (lf 86871821664394) (lf 86871821664394)) (node (lf 48933703852101) (lf 1008918473160097844) (lf 48933703852101) (lf 48933703852101)) (node (lf 140203773485287) (lf 7674737322161552801800) (lf 140203773485287) (lf 140203773485287)) (lf 131950724382748))) (node (node (node (lf 1409392645) (lf 131950724382778) (lf 1409392645) (lf 1409392645)) (node (lf 819750800901554310) (lf 1053962166686400540) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 6107619411) (lf 1080963973643943990) (lf 6107619411) (lf 6107619411)) (node (lf 3244301) (lf 8781343814799604269076) (lf 3244301) (lf 3244301))) (node (node (lf 1695889) (lf 83566776254488) (lf 1695889) (lf 1695889)) (node (lf 131953275027600) (lf 123151745351720) (lf 131953275027600) (lf 131953275027600)) (node (lf 794653) (lf 8855446073854818779212) (lf 794653) (lf 794653)) (node (lf 3342663) (lf 7305631313796454940698) (lf 3342663) (lf 3342663))) (node (node (lf 84022336846697872777953286) (lf 1008889885857628184) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 5033730115) (lf 1035927976698888236) (lf 5033730115) (lf 5033730115)) (node (lf 15503777959) (lf 6493920521460625080328) (lf 15503777959) (lf 15503777959)) (lf 3408255)) (node (node (lf 2080595991) (lf 4832264220) (lf 2080595991) (lf 2080595991)) (node (lf 129207314784459) (lf 125351037157428) (lf 129207314784459) (lf 129207314784459)) (node (lf 202317723713584) (lf 7969660049559096819724) (lf 202317723713584) (lf 202317723713584)) (lf 119856096297000))) (node (node (node (lf 1122439) (lf 1035940071326973963) (lf 1122439) (lf 1122439)) (node (lf 58827026571307) (lf 1144050653250650140) (lf 58827026571307) (lf 58827026571307)) (node (lf 117112082825364) (lf 9150620988537844842550) (lf 117112082825364) (lf 117112082825364)) (node (lf 3293467) (lf 7969732111551181389844) (lf 3293467) (lf 3293467))) (node (node (lf 5435957257) (lf 83566776352792) (lf 5435957257) (lf 5435957257)) (node (lf 100617327796375) (lf 1008922871206674472) (lf 100617327796375) (lf 100617327796375)) (node (lf 139652608147614) (lf 9150593983432754987092) (lf 139652608147614) (lf 139652608147614)) (node (lf 3424599) (lf 7969741127546529169444) (lf 3424599) (lf 3424599))) (node (node (lf 18143619768329) (lf 9150503878454858579992) (lf 18143619768329) (lf 18143619768329)) (node (lf 97926090784102505085681668) (lf 100060390408244) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16644964582) (lf 6125039683181291503624) (lf 16644964582) (lf 16644964582)) (lf 83572212432920)) (node (node (lf 10625756950164884619280) (lf 100061329932316) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 112713566560397) (lf 1117015860944044084) (lf 112713566560397) (lf 112713566560397)) (node (lf 1728691) (lf 7305604284502109274124) (lf 1728691) (lf 1728691)) (lf 9328607276))) (node (node (node (lf 79174032212100) (lf 119856096297046) (lf 79174032212100) (lf 79174032212100)) (node (lf 1351106279510409228) (lf 112155286732840) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 66526426882073) (lf 1117009263874179144) (lf 66526426882073) (lf 66526426882073)) (node (lf 3375405) (lf 7674755343157132083220) (lf 3375405) (lf 3375405))) (node (node (lf 1543675923) (lf 83568655433752) (lf 1543675923) (lf 1543675923)) (node (lf 8120623129) (lf 1035951066443415592) (lf 8120623129) (lf 8120623129)) (node (lf 15369789635) (lf 8855446081551400173658) (lf 15369789635) (lf 15369789635)) (node (lf 3424615) (lf 7453277330577507614758) (lf 3424615) (lf 3424615))) (node (node (lf 88520954929289) (lf 9150566928849641881624) (lf 88520954929289) (lf 88520954929289)) (node (lf 56630687899719) (lf 131948912001076) (lf 56630687899719) (lf 56630687899719)) (node (lf 1957999) (lf 7969741112153366380552) (lf 1957999) (lf 1957999)) (lf 9328558108)) (node (node (lf 15235063971) (lf 119852807815196) (lf 15235063971) (lf 15235063971)) (node (lf 16040730831) (lf 954863182198292534) (lf 16040730831) (lf 16040730831)) (node (lf 17114783975) (lf 7231862344203410636812) (lf 17114783975) (lf 17114783975)) (lf 119856096297012))))) (node (node (node (node (node (lf 548869) (lf 128651921014836) (lf 548869) (lf 548869)) (node (lf 15235113123) (lf 131948912115740) (lf 15235113123) (lf 15235113123)) (node (lf 16040714439) (lf 1144014369366425654) (lf 16040714439) (lf 16040714439)) (node (lf 206716307161176) (lf 7010528436916257636364) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 221195) (lf 1035947767908483083) (lf 221195) (lf 221195)) (node (lf 7449485359) (lf 125351036878888) (lf 7449485359) (lf 7449485359)) (node (lf 48933972287513) (lf 139646433149000) (lf 48933972287513) (lf 48933972287513)) (node (lf 3211569) (lf 6125057705276382412822) (lf 3211569) (lf 3211569))) (node (node (lf 12013707411) (lf 1143997876691894296) (lf 12013707411) (lf 12013707411)) (node (lf 1405189058061467672) (lf 1080989262411497512) (lf 1405189058061467672) (lf 1405189058061467672)) (node (lf 15772442819) (lf 8486529217773582450784) (lf 15772442819) (lf 15772442819)) (node (lf 3457387) (lf 8781505954281794551846) (lf 3457387) (lf 3457387))) (node (node (lf 119307280490633) (lf 9371981900930087698456) (lf 119307280490633) (lf 119307280490633)) (node (lf 113263053914246) (lf 119852807815220) (lf 113263053914246) (lf 113263053914246)) (node (lf 69826438324303) (lf 7674638242969750470664) (lf 69826438324303) (lf 69826438324303)) (lf 9328721948))) (node (node (node (lf 1204363) (lf 1080963975187660854) (lf 1204363) (lf 1204363)) (node (lf 56628540153895) (lf 1035944469373550620) (lf 56628540153895) (lf 56628540153895)) (node (lf 123709085556881) (lf 8265096208204882935862) (lf 123709085556881) (lf 123709085556881)) (node (lf 3252619) (lf 7674521155976508391444) (lf 3252619) (lf 3252619))) (node (node (lf 385041) (lf 1080990363466727526) (lf 385041) (lf 385041)) (node (lf 16040583343) (lf 1080963973643681832) (lf 16040583343) (lf 16040583343)) (node (lf 14698569931) (lf 8634031101774372962380) (lf 14698569931) (lf 14698569931)) (node (lf 3309887) (lf 7674737329858134196246) (lf 3309887) (lf 3309887))) (node (node (lf 83572884127876) (lf 7527091320773662916632) (lf 83572884127876) (lf 83572884127876)) (node (lf 17114325151) (lf 5771788332) (lf 17114325151) (lf 17114325151)) (node (lf 13208400242012121219110) (lf 6272523563778688778248) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3375481) (lf 7674737355146901635140) (lf 3375481) (lf 3375481))) (node (node (lf 18143888236565) (lf 136347495235612) (lf 18143888236565) (lf 18143888236565)) (node (lf 12101460469257547055112) (lf 116554004594740) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 140203773452495) (lf 5682263784414951669772) (lf 140203773452495) (lf 140203773452495)) (lf 139647305891868))) (node (node (node (lf 10000375941) (lf 116557292929096) (lf 10000375941) (lf 10000375941)) (node (lf 26940786663461) (lf 1035951066443415580) (lf 26940786663461) (lf 26940786663461)) (node (lf 14698569875) (lf 9150566945342316298294) (lf 14698569875) (lf 14698569875)) (node (lf 3293455) (lf 7010483405318030360596) (lf 3293455) (lf 3293455))) (node (node (lf 1433735) (lf 981868287690506264) (lf 1433735) (lf 1433735)) (node (lf 12282388627) (lf 136347495497768) (lf 12282388627) (lf 12282388627)) (node (lf 17114603739) (lf 9150639015030982262860) (lf 17114603739) (lf 17114603739)) (node (lf 3244363) (lf 6493992592248802672672) (lf 3244363) (lf 3244363))) (node (node (lf 100615582834835) (lf 981868287690866712) (lf 100615582834835) (lf 100615582834835)) (node (lf 15235326147) (lf 123151745351724) (lf 15235326147) (lf 15235326147)) (node (lf 135805726941351) (lf 5903633718300100444168) (lf 135805726941351) (lf 135805726941351)) (lf 83571943637016)) (node (node (lf 12819112095) (lf 123151745187868) (lf 12819112095) (lf 12819112095)) (node (lf 8634058124478226456714) (lf 139646433148980) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 16174948529) (lf 6272568601973985820684) (lf 16174948529) (lf 16174948529)) (lf 126452897726504))) (node (node (node (lf 22541666164741) (lf 1008922874092453972) (lf 22541666164741) (lf 22541666164741)) (node (lf 95668988559498) (lf 116553870049320) (lf 95668988559498) (lf 95668988559498)) (node (lf 12618104419557713690646) (lf 1008922871206674490) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 3162407) (lf 8781415872393642328084) (lf 3162407) (lf 3162407))) (node (node (lf 10805715085) (lf 981868287690604568) (lf 10805715085) (lf 10805715085)) (node (lf 855784546461073558) (lf 1117009263874179112) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 15101272273) (lf 9150666041026793046100) (lf 15101272273) (lf 15101272273)) (node (lf 3318163) (lf 7674638258362913259556) (lf 3318163) (lf 3318163))) (node (node (lf 5972893719) (lf 8412670144302153367576) (lf 5972893719) (lf 5972893719)) (node (lf 125908377247941) (lf 1008906378532012084) (lf 125908377247941) (lf 125908377247941)) (node (lf 1630363545429098538) (lf 6272631650169745866760) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 981868290979348504)) (node (node (lf 123705863905425) (lf 1053942375476805660) (lf 123705863905425) (lf 123705863905425)) (node (lf 114362968211596) (lf 1144039658134208564) (lf 114362968211596) (lf 114362968211596)) (node (lf 8121147479) (lf 6051252709085342334988) (lf 8121147479) (lf 8121147479)) (lf 126450682658827)))) (node (node (node (node (lf 286739) (lf 139647037456436) (lf 286739) (lf 286739)) (node (lf 55528357437477) (lf 112155958018076) (lf 55528357437477) (lf 55528357437477)) (node (lf 53331750395977) (lf 1008906378532159542) (lf 53331750395977) (lf 53331750395977)) (node (lf 210015244697710) (lf 7969786150348663422988) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 1269899) (lf 1026943869403299936) (lf 1269899) (lf 1269899)) (node (lf 4228243495) (lf 136347495333928) (lf 4228243495) (lf 4228243495)) (node (lf 66526963769369) (lf 1035951066443415624) (lf 66526963769369) (lf 66526963769369)) (node (lf 3375413) (lf 6494001593950499291158) (lf 3375413) (lf 3375413))) (node (node (lf 14161207443) (lf 918817891967991832) (lf 14161207443) (lf 14161207443)) (node (lf 1414162721943142426) (lf 1080990361923141672) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 195719848542276) (lf 9150666047623862812768) (lf 195719848542276) (lf 195719848542276)) (node (lf 3309935) (lf 7969885243834116915238) (lf 3309935) (lf 3309935))) (node (node (lf 972861642219094152) (lf 2953117724) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1035941177349128326) (lf 128649974579252) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 140203907735787) (lf 7674701293364533772296) (lf 140203907735787) (lf 140203907735787)) (lf 9328836636))) (node (node (node (lf 1597587) (lf 116557561364538) (lf 1597587) (lf 1597587)) (node (lf 88859811120682653817520134) (lf 1144030862041055260) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1008921229322190992) (lf 8855392018564662329398) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3178761) (lf 6272586620770541846548) (lf 3178761) (lf 3178761))) (node (node (lf 647199) (lf 1144042957541720170) (lf 647199) (lf 647199)) (node (lf 26941055115281) (lf 5771837480) (lf 26941055115281) (lf 26941055115281)) (node (lf 120410617757850) (lf 981896874993303628) (lf 120410617757850) (lf 120410617757850)) (node (lf 3227973) (lf 8781587010278994346006) (lf 3227973) (lf 3227973))) (node (node (lf 116558232961156) (lf 8264961083723387158552) (lf 116558232961156) (lf 116558232961156)) (node (lf 1564849) (lf 131948911951916) (lf 1564849) (lf 1564849)) (node (lf 15504007367) (lf 7674476113383164837896) (lf 15504007367) (lf 15504007367)) (node (lf 3473785) (lf 7969930297422576746566) (lf 3473785) (lf 3473785))) (node (node (lf 18143888187405) (lf 4832198684) (lf 18143888187405) (lf 18143888187405)) (node (lf 99740291179273090748661770) (lf 1035944469373550644) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8855513644349823500462) (lf 6272559594774731063308) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 100064618266664))) (node (node (node (lf 13221666949) (lf 123154362794056) (lf 13221666949) (lf 13221666949)) (node (lf 26940786663433) (lf 1144037459110920220) (lf 26940786663433) (lf 26940786663433)) (node (lf 5704818709) (lf 8634085132875273601078) (lf 5704818709) (lf 5704818709)) (node (lf 3211543) (lf 7969714097152671875092) (lf 3211543) (lf 3211543))) (node (node (lf 1695919) (lf 1053925882802176024) (lf 1695919) (lf 1695919)) (node (lf 1499191) (lf 981896874993221672) (lf 1499191) (lf 1499191)) (node (lf 17114554575) (lf 1144030862041071700) (lf 17114554575) (lf 17114554575)) (node (lf 3244369) (lf 6272640672762163413028) (lf 3244369) (lf 3244369))) (node (node (lf 711652314142883974) (lf 1116976278525247512) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 14161633475) (lf 1026943867054456876) (lf 14161633475) (lf 14161633475)) (node (lf 16175128805) (lf 6493929528659879837704) (lf 16175128805) (lf 16175128805)) (lf 83572212203544)) (node (node (lf 1302683) (lf 131948911951900) (lf 1302683) (lf 1302683)) (node (lf 44535388921925) (lf 1080983764853276724) (lf 44535388921925) (lf 44535388921925)) (node (lf 811059) (lf 7674521151578461880332) (lf 811059) (lf 811059)) (lf 131948911853579))) (node (node (node (lf 79791760533807327459983364) (lf 1035944469373550603) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 26941055131685) (lf 126450682658856) (lf 26941055131685) (lf 26941055131685)) (node (lf 66526426882133) (lf 1117021358502264890) (lf 66526426882133) (lf 66526426882133)) (node (lf 3309863) (lf 7305793440084505690132) (lf 3309863) (lf 3309863))) (node (node (lf 11879456905) (lf 1053925882802274328) (lf 11879456905) (lf 11879456905)) (node (lf 1107989974220062870) (lf 128649974693928) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 123709555343520) (lf 1144034160575987798) (lf 123709555343520) (lf 123709555343520)) (node (lf 3391845) (lf 7969885242734605287460) (lf 3391845) (lf 3391845))) (node (node (lf 2214797321) (lf 9150539907251877609496) (lf 2214797321) (lf 2214797321)) (node (lf 1026937276964839618) (lf 1080963973643681844) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 131407411765419) (lf 7674584199774221926408) (lf 131407411765419) (lf 131407411765419)) (lf 1035911486239457304)) (node (node (lf 1335331) (lf 4832313372) (lf 1335331) (lf 1335331)) (node (lf 7449747535) (lf 1080992560946430004) (lf 7449747535) (lf 7449747535)) (node (lf 8523800631) (lf 7010483400919983849484) (lf 8523800631) (lf 8523800631)) (lf 136348770959404)))) (node (node (node (node (lf 1106053) (lf 954863185889493046) (lf 1106053) (lf 1106053)) (node (lf 11074289796) (lf 1053954470104891420) (lf 11074289796) (lf 11074289796)) (node (lf 62128917192721) (lf 1116992771199664182) (lf 62128917192721) (lf 62128917192721)) (node (lf 1720444884563640382) (lf 7969885229540465754124) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 42334217805837) (lf 1053965467167572064) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879702695) (lf 918834384642424872) (lf 11879702695) (lf 11879702695)) (node (lf 136903762026649) (lf 1080990361923141704) (lf 136903762026649) (lf 136903762026649)) (node (lf 3522869) (lf 7010528442413815775254) (lf 3522869) (lf 3522869))) (node (node (lf 1220629) (lf 1008889885857579032) (lf 1220629) (lf 1220629)) (node (lf 11732412989545260630046) (lf 1117021358502264872) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 195719848296484) (lf 9150666050922397696102) (lf 195719848296484) (lf 195719848296484)) (node (lf 3441009) (lf 7969885246033140170794) (lf 3441009) (lf 3441009))) (node (node (lf 50031738724379) (lf 112155286634524) (lf 50031738724379) (lf 50031738724379)) (node (lf 48933703852103) (lf 954875276826345524) (lf 48933703852103) (lf 48933703852103)) (node (lf 132507192058031) (lf 7674728314962298044424) (lf 132507192058031) (lf 132507192058031)) (lf 126450682527755))) (node (node (node (lf 1409359877) (lf 126450682773515) (lf 1409359877) (lf 1409359877)) (node (lf 127005338427555) (lf 1008926169741606940) (lf 127005338427555) (lf 127005338427555)) (node (lf 1728595) (lf 1008906378532274230) (lf 1728595) (lf 1728595)) (node (lf 3293449) (lf 7305604288900155785236) (lf 3293449) (lf 3293449))) (node (node (lf 1187975) (lf 83565836730392) (lf 1187975) (lf 1187975)) (node (lf 11216124826914795094032) (lf 116553870278696) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 745501) (lf 9150566957436944203852) (lf 745501) (lf 745501)) (node (lf 3227975) (lf 6493974574551758274586) (lf 3227975) (lf 3227975))) (node (node (lf 47830836387863) (lf 9371765728147973521432) (lf 47830836387863) (lf 47830836387863)) (node (lf 12752126112) (lf 954863182198259756) (lf 12752126112) (lf 12752126112)) (node (lf 16040911015) (lf 5903624711100845686792) (lf 16040911015) (lf 16040911015)) (lf 3416479)) (node (node (lf 2214846491) (lf 136347495268380) (lf 2214846491) (lf 2214846491)) (node (lf 120410416455883) (lf 1144030862041055284) (lf 120410416455883) (lf 120410416455883)) (node (lf 1974385) (lf 7305577262904345001996) (lf 1974385) (lf 1974385)) (lf 116557292929064))) (node (node (node (lf 188423) (lf 954875280517398604) (lf 188423) (lf 188423)) (node (lf 2751766537) (lf 1117021358502264860) (lf 2751766537) (lf 2751766537)) (node (lf 119311307415701) (lf 8855464076158700388406) (lf 119311307415701) (lf 119311307415701)) (node (lf 3326231) (lf 7231862348601457147924) (lf 3326231) (lf 3326231))) (node (node (lf 2214731789) (lf 83565836828696) (lf 2214731789) (lf 2214731789)) (node (lf 34638307581975) (lf 1144026463994478632) (lf 34638307581975) (lf 34638307581975)) (node (lf 139653010899102) (lf 8486511196778003169364) (lf 139653010899102) (lf 139653010899102)) (node (lf 3490133) (lf 7305658340891777351716) (lf 3490133) (lf 3490133))) (node (node (lf 1253401) (lf 8412634115505134338072) (lf 1253401) (lf 1253401)) (node (lf 55530505183301) (lf 1117021358502264876) (lf 55530505183301) (lf 55530505183301)) (node (lf 136355549855972) (lf 7969669054559328321544) (lf 136355549855972) (lf 136355549855972)) (lf 819738704393715736)) (node (node (lf 1318945) (lf 100060390408220) (lf 1318945) (lf 1318945)) (node (lf 44535388872717) (lf 1035951066443415604) (lf 44535388872717) (lf 44535388872717)) (node (lf 2023603) (lf 6272586616372495335436) (lf 2023603) (lf 2023603)) (lf 139647305891880))) (node (node (node (lf 84122371432581) (lf 1117009265149542484) (lf 84122371432581) (lf 84122371432581)) (node (lf 1351106279510458404) (lf 100059182432296) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 53332287348761) (lf 116554004594760) (lf 53332287348761) (lf 53332287348761)) (node (lf 3244331) (lf 7674737328758622568468) (lf 3244331) (lf 3244331))) (node (node (lf 14027202705) (lf 83566373732376) (lf 14027202705) (lf 14027202705)) (node (lf 8120623157) (lf 1117012562409111592) (lf 8120623157) (lf 8120623157)) (node (lf 7181492323) (lf 1144040757645852758) (lf 7181492323) (lf 7181492323)) (node (lf 3539301) (lf 7969759143044550311974) (lf 3539301) (lf 3539301))) (node (node (lf 88520954929301) (lf 1116976278525362200) (lf 88520954929301) (lf 88520954929301)) (node (lf 8412670172895966150788) (lf 116553870164020) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 130857655943338) (lf 7231871349203642138632) (lf 130857655943338) (lf 130857655943338)) (lf 9328459804)) (node (node (lf 11208532131) (lf 112155286896668) (lf 11208532131) (lf 11208532131)) (node (lf 14027448523) (lf 1144046255204073524) (lf 14027448523) (lf 14027448523)) (node (lf 17114800375) (lf 7969714092754625363980) (lf 17114800375) (lf 17114800375)) (lf 9060286516)))) (node (node (node (node (lf 1597573) (lf 1008906381418037302) (lf 1597573) (lf 1597573)) (node (lf 125355399856260) (lf 116554004594716) (lf 125355399856260) (lf 125355399856260)) (node (lf 123709085573325) (lf 8265060179407863906358) (lf 123709085573325) (lf 123709085573325)) (node (lf 17114718399) (lf 6272568606372032331796) (lf 17114718399) (lf 17114718399))) (node (node (lf 918813498284261508) (lf 1035953267681312868) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12819226795) (lf 1008906378532012072) (lf 12819226795) (lf 12819226795)) (node (lf 136354476007576) (lf 1144050653250650184) (lf 136354476007576) (lf 136354476007576)) (node (lf 3473723) (lf 7305793441184017317910) (lf 3473723) (lf 3473723))) (node (node (lf 46732801187861) (lf 1080947480969248792) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819292335) (lf 100059182432300) (lf 12819292335) (lf 12819292335)) (node (lf 125909249589412) (lf 5534653800828964536328) (lf 125909249589412) (lf 125909249589412)) (node (lf 3424627) (lf 8781541988576371720240) (lf 3424627) (lf 3424627))) (node (node (lf 981871590588432522) (lf 123151745089564) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 44535120437257) (lf 1035940071326974004) (lf 44535120437257) (lf 44535120437257)) (node (lf 131407411994831) (lf 7969885227341442498568) (lf 131407411994831) (lf 131407411994831)) (lf 136347495137287))) (node (node (node (lf 9463472261) (lf 136348770959418) (lf 9463472261) (lf 9463472261)) (node (lf 1035923583015338118) (lf 1080983764853276700) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14698586323) (lf 1116992771199778870) (lf 14698586323) (lf 14698586323)) (node (lf 3162383) (lf 6051252713483388846100) (lf 3162383) (lf 3162383))) (node (node (lf 1302667) (lf 83567715778584) (lf 1302667) (lf 1302667)) (node (lf 3691421747) (lf 125351037042728) (lf 3691421747) (lf 3691421747)) (node (lf 696397) (lf 9150593979034708475980) (lf 696397) (lf 696397)) (node (lf 3457353) (lf 7674566195271317061658) (lf 3457353) (lf 3457353))) (node (node (lf 84023517438318590189256710) (lf 1116976278525132824) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 5033746499) (lf 1053942375476805676) (lf 5033746499) (lf 5033746499)) (node (lf 131407143526599) (lf 7231790284410349322248) (lf 131407143526599) (lf 131407143526599)) (lf 3441023)) (node (node (lf 4228112411) (lf 112155286732828) (lf 4228112411) (lf 4228112411)) (node (lf 129207314800843) (lf 126450683002932) (lf 129207314800843) (lf 129207314800843)) (node (lf 202317723467824) (lf 8781316788803793485836) (lf 202317723467824) (lf 202317723467824)) (lf 123154362794024))) (node (node (node (lf 1237127) (lf 1117004867103031372) (lf 1237127) (lf 1237127)) (node (lf 58827831877675) (lf 3490021416) (lf 58827831877675) (lf 58827831877675)) (node (lf 118761551593620) (lf 9150639002936354357302) (lf 118761551593620) (lf 118761551593620)) (node (lf 3178785) (lf 8781388850795878055956) (lf 3178785) (lf 3178785))) (node (node (lf 3288604689) (lf 83567715876888) (lf 3288604689) (lf 3288604689)) (node (lf 105015642742935) (lf 1026937269984591912) (lf 105015642742935) (lf 105015642742935)) (node (lf 1843297) (lf 9371954912317672259668) (lf 1843297) (lf 1843297)) (node (lf 3473751) (lf 7231889378995314442276) (lf 3473751) (lf 3473751))) (node (node (lf 2214797335) (lf 9371864807339775852568) (lf 2214797335) (lf 2214797335)) (node (lf 97926681079912863791333380) (lf 918834384642424884) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16644964580) (lf 6493974564656153624584) (lf 16644964580) (lf 16644964580)) (lf 954846692946640920)) (node (node (lf 10805829785) (lf 981884780365135900) (lf 10805829785) (lf 10805829785)) (node (lf 114362968260804) (lf 1144037459110920244) (lf 114362968260804) (lf 114362968260804)) (node (lf 135255098540210) (lf 7453178237092054122508) (lf 135255098540210) (lf 135255098540210)) (lf 9328721964))) (node (node (node (lf 83572078723204) (lf 123154362794070) (lf 83572078723204) (lf 83572078723204)) (node (lf 1433647) (lf 116553870114856) (lf 1433647) (lf 1433647)) (node (lf 53332287332425) (lf 1144030862041055304) (lf 53332287332425) (lf 53332287332425)) (node (lf 3391789) (lf 7969903248337021779988) (lf 3391789) (lf 3391789))) (node (node (lf 5570207763) (lf 1026904284635430936) (lf 5570207763) (lf 5570207763)) (node (lf 3557105689) (lf 1080987063388209192) (lf 3557105689) (lf 3557105689)) (node (lf 15369789603) (lf 9150593986731289870426) (lf 15369789603) (lf 15369789603)) (node (lf 3457383) (lf 7969786164642314584102) (lf 3457383) (lf 3457383))) (node (node (lf 119307817394327) (lf 9150593950447406153752) (lf 119307817394327) (lf 119307817394327)) (node (lf 56630687883331) (lf 136347495383092) (lf 56630687883331) (lf 56630687883331)) (node (lf 62129856929895) (lf 6494019600652427411464) (lf 62129856929895) (lf 62129856929895)) (lf 100064618266652)) (node (node (lf 11476983971) (lf 123151745351708) (lf 11476983971) (lf 11476983971)) (node (lf 13893198023) (lf 100061329965110) (lf 13893198023) (lf 13893198023)) (node (lf 17114783927) (lf 7305649320498383061004) (lf 17114783927) (lf 17114783927)) (lf 123154362794036))))))
set_option maxRecDepth 524288 in
private def p28990 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x90211fc061047d090e030824284cf02441334269812209a2135c09104d53d160488f4484db0244136414d80be05320a9c05f02a5055602f815481030174040409f811a027a050c08d0141054602f8150829f017c0a7419f811e067a0cec08f0339068e04781a28717018c1c5438d80c60e321c3c063070d3dae1a48f6aa0cb03c47f04f63808a3d8a79bc0611e6d418e01f80e500f141862838032a0bf039c04ec08d0139417602f81c502fa053282dc28520b3037c15946738ce6098282bc2d10cd540260df805905ae40221c4c021005e0e2280cc1c909d207b21c7c063071d40560e484dc9f77093c7dd46a78dce1a9a7ddc0db203119ae1478059037e40543358fba8cdf0b54337466b8cd61c9435146c98d521b227bbc0431eed41561fe83e2a0a7023c0e79042a0a300bc00d83749eab010c7aa504f881240c2826c1470229412e0fb821a8ceb19d41314f4781223d1a322c0ed00f102ce32280b2a09303bc823c023003a01f2822c0f707f20342821c0f720830fec068503f8b72106a81ec0891fe940ee359862e8c5301540458629204940160309004a00f401c0ee501f867e407a81cc05502de0944036800504553f4e7e980b2a06f0a247dd503581ee3f62819c6b50d8b1cd43624fd981220a5406843c781260f1a31fc25100aa02cc31f87330c5e01c4002901a963703cc0f64b1581663f6409f43cb81260f2a587cb0f162a161458d503180c20a5c068502f89be1072816c3fb09b940ae16b866ea0530b5c7fa4c9d8afe3272812c3eb00aa0cfc812502780aa40961cc83828c87190c05950238d96106a7e0cfc10165190e321863300e1192632480b2a04301540ae813ea03f158c1d9501d8c7e02ca80dcfbd045940660b1866ea02f0154125803900d9405618583169fc718cc3444fc982ba036412782830cdf01547f186e70cde08ac00780051f913f8e02a86370caa3f8a7e9cfd304611a9638686a4a027171c15e467b8dce19ea808c05f03a6053a357c7250d5d1af635486bca01f07e410b46418c8202ca806c04d201707dc10b5009820204f27b7c0611edd1a7639b869ca00f3f7433050058a7a0e327f2c08d01d23f92801c1e909dd3eb614b823c9edf0a5c7d646e38e6e1b8a395c72d0e55191e32380b28e871b8437587428ce719cc7b782b29f3310942e446138bda184a39cc73b0e723e62800c17d00fd3ffe1fe80d09f97010403f462b81ca18aa33ac0b31f9619d27fec7330ce53fee021807e9ff307d429182329fef1c9433546338e4a18ca7fac05701663f640a24ff38d0a0ada34dc73b0d351a1e33a8687056918ee39a863a9fe33edc15a4fef9e7a1bb27f6c5111f8717447e186ec9fcb012404e4fd78e6a19d27e9cfd70cd5199e02c8fe48c57023401f809c8c531af4059862b0c91188e333866f0c4618a431786bb1fa53fae32180b29fa73f4c03846b78e4a1ada7f4c66f0dce1aea7f3c40109b93f960fa822c8ca3058c7da407b808201ea313c05701b609640b180b30c7e190c31186270c5e19447f1c06d000604f27f0c0431ea51a1e39a86869fbf024c1fb80d09fab3f540594fdd8e4a19427edc8f10b0223d27ecc6511faf1c943214fd58c8a3db409e468d8c521a327e9c00707053ece0468fb28c9b1ccc3264fd180ae00e406c815d1f6b01b40598fb50c5d196e386865a9f8b3f143334fcf837a04f27e6c7330ccd01e602e80788cb31cd432c46b38e661aca7e5c7350c813f067e086468343023c0d046538ca61c343364fc9827a01b47e3c64d1f8b1ccc3174fc38e761c72110c09104413da60498f689f8308ac7dfc6290cdd1c0e39b87029f7b19bc05986290c8d088614f826a8433086400e8220834b023c0d24fbb83ea08aa0d2c10b03493ee61598fb781661a147dac7330c7d3ece023809c9f6302e405d832c9f5f01841518fad83ee08f27d5c061054607dc11f47198e8216f4316c62d0e313ea62f186111e7f3cfc3034fa7803e00c410b4fa5808a3d3a7d1c08f03493e8620284dc9f3f16543104f9d8402080c2ef4f9b8bca181a7ccc5e30c251a4639b86909f2f17c41be84629f2b17ec3054f9383f600ca7c8c5ef0c253cc62c1837d1e611c7e38f85d09f1f10a42e44f8d8bee18827c5c06b08f6355a7c4c6d30db31cec36c4f878a16177a349c72d0d253e1615d82b901a1142e016802f0a153e0e14f82669f030a741344f7f86ce0f7a7bec3bd07bd10d630785bb0e721cec389442d885a02f421a4f7b803600bc1b84f7983f2099a7bbc05d01de01e203fc05d00fd3dd608381269ee7024c1ff8349079505de0bb8103024d3dc63338f6f8e661a120c1c0bd019a07b203dc05d01da060c03d4f6d8e1a194a29cc3890a5e14e42ef41fd8186032401941fb83f607f42ef4f6b80c60ffc1c34f6988020f2a7b3c40901a13d960e484d49ec703b402e818900f53d862fb860a9ebf13ac7aec3fb08653d6e2af8f598ab23d5e2fc860a9eab0174077807c9ea7017403e4f51853616ca7a5c09306863d2a26bc06306820e22269c4d7019a134a7a7c05d01e201f27a6c1c909d60fec26c4f4b87b20fdc1e14f4987f20e1a7a3c2a104d53d160ff82669e871ca4377c7370ddd3d062a48f369e7f1c9c79ec73b0e713cee24c860a833f044c0cf4f398882110c0194f3783fe0a741224f3588e6103c799c37d0749) (ReplayFast.packedGroup 6 0x2ada231c5cb0b9a118a87ec205040e177a87dc1f7047d40ce1f8833f070a40cc1d950f989d2136a87bc3f3067e148c1c250f58bd61842879c0f3038e0342878c0f303920342877c407071943b62e383f9086143ae14a8f788e731ce4393451589ea1452872c3d3079e36d2870c5bd21b318b439750b5a16a0e020b2cdbd02ca3692073c0f501ce36ea752c3a3073e3a926efc3ab1bbd435e048829f01a103f607e81011b4d2c5602b8b14a1a7014401950cf8c02177a866c0bd0176187c2d84261850207cc1378260a197033c05e8feda08e08fa78ac5b9056d22ae0e5810b02a91b8e1ff86e291530a5c15e48a584be160478a48a185320cb244ac4f30a2121be29387978df21bb2098c4f31fd904ae098801b0255082e2c08610810b1e5c10588a9098212f444a886f09260212443c43f08b1220e1508f7890a7124c35046e386920e3a042c0850dc6175422c90e0900b11643f3c5d50c15021604287e68d27143c1bcc6f10e09021642990d721c20d4c08b8367114220140428089042609ec34086930de20b342e7851486df0dbc00f8378813f03ac04f485390a6438242ec3590a1d214e22d85d50dc7082c30588a88417082c44188528d4310fc22d420b84161ca435088ab094b178c303420ba19e2284381820b21962292105d0d3110e433444a86e304161a8445585e30f2e130c26090d910ba21bc7be83bd094a0da41f1845b08d2027430380e90e4e172479e90e4910f433c3028556894b021c0458437087e129444350cf8416433c42e8797096e130444390e710dd43a621f845ca1cf10fc1b3845ca1cb15f4307420b8416438643784c10f2d43461de84ae8417082c35088ab0bc6214c303888388f2220a105c797098621748688887087e022c04280890e5219fc38187e704f6082c87083bd114a432c2b488a109e2438e1b3851ea1c31e5c25e889521a2221c25784c921bf04140ce50d5884a13ba41bc4fb0ae51b9627f84fd00651a8686a86e50d42021c0448836a1bb07340ce50db8b36034286ad0cd21aa225286cc4250986217286bd0cf10b94356043808b098e221c441843d0949434e44390d1896e1e5a867c4c30f2d433625e8796906f20dc40282c1061d432e0458089218d1cae3958704a1930fec21580d0a18f13d42b450c580b21aec35b8fbf1fd6002c11650c3811a039c06850c18036085a85fc5270dfe1c7218ec30b063942f61e383cb06860f9a81dc383207601c285dc1c901ea410285cc5010ae542de01d8395070642d681d806e807f00fc04f50b3853617141fe85aea163072c085819c833f12a40cf50af85a604f2856c0ef215701147a950a983820b5c09e50a78a3a0dca0e1c1c303391a1e13781f30d0d418615e80cf08613f060438059051e06fc7e045458a12418229fc53f0a8a177a852c2d7062d428e1a6834b0bbd19d6044828b061619d2850c2d72012194c115509f84a240da84ed01d06e1426e1fc838ea13307c480b8fc50455425e203838ea12b03a47d9509380be074406850918b6e1622847c0191ea542362c78576a1170a6c2e182bca1130b4481b50878b8e10c2842c0cf085d420e14c81d5208541c60ea9070a10316cc2d8907f8a0215e283ec4e3083141ee2c880d0a0f31aa433850778206055283ac02f070d41b6204906ca0e710148335071854e3d9a837c4050719192e27d85788c7b192c31e506d8c3e409a835c2d51f9d41a62db8558a0cf0d041c350398dd6192431786bd207141161d18074a07301c40038380a0471bac8115027854e16ca810c63300e1407e20384d68dc30cec1c1468785021a1c13045d18dc21742339c08904de19ca322c0430c8919ce0f98672a03b0d1c1a285dea03701b47e38fce9ff303d42174fd3849a08aa7e8c15d1f9d3f26075809c8e77012482f42e785ce175c17747379fd20e0a339c2810ce51cd602c901a8e6701647e9453980c614e2396c04100f11c9606c90388c530fc4314462380b6188a391c1b91fa11c86045901e8e3f016c7fc407d80c601f238dc06320891c460dc90208e1f06e47e4470d87da409a038c05500e101b602a806c80e70154039406f80aa01ba03ac05500e908ae02c822a84c30224130419b810e066a1c1c05b07050ebe04583ae8703016c1c0438580b60e12117c059045d08ce02c8232845b0164116423180b208c20a2c057028904fe02b813e8283015c0a0414380ae050a09ec05702790eb604583ac8763022c1d84099810a0262131c08904c50ece04583b28e131cb438f46fd8e5a1bf236ec72d0db91bc639686f08cff1cdc33f464b8e4a192a375c73320391b0e39987088d571ccc36146a18d561a8234bc6ab0d2d1a0e35586828dd31bac37446e18dd61b8236bc6eb0dad1b0637586c08e0f1c6c38346ff8e361bfa35fc71b0d7d1bce38d86f28c4b1cec31247018e761c0237cc73b0df11aa635487108da31aa436846e78dce1c3a34cc70d0d31198e3868662802b1cd400a46ad8e6a1ab22e8c7230ba11c7639085d08c4b1c742e840158c4a005218bc30b037e0a2c18b503780b240da7e7c10100ae3f3a802c3f920093eb60308fac9f0302447c04f8381223e0a7bac04d1ee93de60488f789e93018c7a44f5f81ea3d7a1e1c0930785028e04680a29e8301847a0423d80c208f21e2c09307890f2604983c8848b0184122424180c2)) (q (ReplayFast.packedGroup 6 0x12c051440f8126024483f43778a1a156212ec6f10e2d04a624b860a810704a4041883f220a2042041c1290fba204406180c1017e02d4049808d010600ac00c80910052023c40b8377081e1de441c8759065a1e042aa8e47106a086c3d8882d071e3d4c41d820f044e3b6476b8df91d9e3b0c6b283f106fa09740de810105f2035458a47818ef220e43ee80c3018202d40498091107a1ec415e87830562089c77e864b1de620ec2d785631e011d66094881106ee205c2078779107217cc41980c30182024c0488781107a1d647c6857d0b5e192c41a84f3105a10542dd87170dfa0b542934783906a20f43ee80c1016a006401487b1057a086c158820f044e3b423c0c7dd003200a42aa883504361ec4107822705a63b4a3bcc8330fba030c06080b5003200a42a985510f6220b441e82bd086620d410d82b1041e1054773475982520ddc06180bf09b51d5e36c8464881f04a41bb80c3017e103c3fd84d4881f04a43c18811102e1f747178027003220bc097808d0122103c3ab8e1d1b4a387c16882711c460ccc7104757823e1fd2207c08d011e370c45243778f060ddc24984c1105d0dde4188817102238bc06180c1017e009c00c860b0baa17e42fb8879107216d41968841107616141bb81390eb207a40c68337032242b422c812e86ef3a741688e9282531d5c2078377102e04a43bc860b10f21e043f547798ef2124c26087e28f03158471780c3018202fc2fc85f70fd216d419687f10b0a0c4c74e82d51e0d04a640b8e2f018202fc04887810f1e1e543cd825f0252182c2fb832d0f4e0c4c3ec4129816a009c00c809109261264094874900f204e470f816b1a991e563c780b5012600ac01380190122192c43c87950c16124c24c878d02521d243c3807906ea04e41ac8e2502d635423c0c8171c5e030c05f881f0942065c3c080270032124c24c812909d2229240fc8171c5e207c458825f10e221e430584932246218a43cc09301224452431ce2f011a009c00c8499025221e443e886310b21d9c04b811b0272369243cce2f018202fc263832d09d222ba438c8890ff61304438481f8626223440f84c7098221e2446c7fb09263d84446481f8622205c0158027111a11242fb881f09d2182a458c8171c5e030405f80910fb20cb42fb84c70c16124c26088628fb33bd416a8e9686ef103c3ab87d90186030405f80910fde1e941bb91171162370444587fb098e448c19688b30b6244844564dc1896e1e921bbce2f018202fc049808d012200a4047885f012e381c12f88ad0c960ddc4458197223e370412282d30a0237642bd859d06590dde451885f018202fc046802b00321fec263887706ee0cb4459835b06263842703ce2f018202fc0468091011e375c6e3819705a6222c70384c70659103e3ec840f113a384c3fd84b11115384e3ec840f113a382e25c88769b9f17f47cf4dcb8ff6030c05f84d4914b023c046911f1d6a0b547408e18905710442dd4825904a373c1e78dca904b0f4c1ea8ea2881f030c05f840f09a9207e0138019066e22bc0978127092e0644856845890371704219481781821f96014823c881f1fec20787e509721f8a207c81b018602d4049808d00560064048842f06e2205c3c6886710ae212404b840f1c16384c12f83572239205e25c88169037024c046802b0032440c06180b5012602342aa910c902f13043c947db855609f23abc757103e1f6c40d87fb0972205a3edc4b1103d1d5e3ec882b0fb638bc06180bf104a12843ab84930f03182c2fb84dc8eaf205c3c08197016a009c00c808f114a17dc30584990eae04a403c811b1a6a058c70c48a58942030c05f84dc904b1e0406180bf0126009c00c8091011e206c3fd84c7095e17542ec860b093243e4094857910491f663ec8781114a130440b48a58ff612dc40d47d98fb21fec88584b7221d21d60f4818c8fb31f64888910b018202fc89384c110ce12dc43184c7065a21e418988750986445c42b487590f2158406180c1012221d42d888a4a24f442c89388712246130c42b51278982442a892cf3d0c21448e04980910c96023401580192205448618988a4a23f370416a8dd4a22312f4888511d90e2192c43551158ba615e23ecc7db05ee1f62881c37507c938ce26184b710b122be4578e330616440a34ac6f30d29370e88a81a70356370a88dce3f035236aa881c08d011e440c7194e81835e3a0288cd119041a084c3e251198f5a083c401511781260234889c42507c537ae27a8510904b22bc12f80c1017e2224263832d104a38ca457c091115e37ac0d481ab1c8537ae457808d012236bc0d38dea8ff7024c04791128ec3445c3fd8753023e1d823fdc11b02321fea88bc7490efa04743c651159c3236940d48e1aa22710fc25751039d6a0b5c70c8e81035e3702846c4b711153ae629685de9d6b02340478eb31c5a06bc6ea4e2f817e009c0aa469f8e0e1a7a457c08d0122023c6eb8eb5035e38ba412c825062622ba446c88d0626206a723c09301224232719c08d011e37be71991031c8e06ac6f74e339c663ae2888d10b0f01443e17b87fca21b10cc1f1510b85ee1df26f0c1af034e3782884c093011a0f8a883c58f0b91441617b87f49c6738cc0d78dd8a207069c0d48db29bef06ac6fb5101853a07fc11f50ff9f8e04f22e6c29721f5172e56f8acb06ae) (ReplayFast.packedGroup 6 0x1efa447c4e710ff128426a487389563e8a436c1b901be2c52434c4490bbd21960d781a71bc521861258ee482430314010819c81af00f406b812090a3176422e484f8042005c0978495024d209e16b870e8f67160c29243a58f660e9240ac37d1e1d1fde06d824f05061bac58a862f000601b23f1c1f50e69199e14486668fc3092c84c47c780220e123dfc24711191eee6d083d51a5d1ede23185248f671b0439847738abe157427c851e8edf1b14334476b89e6143a3b4c28f205504860d781208ebf1d7c75e81ab1be51d7e0d781a71bb91b56326813c8d5b178c3074699877a15ca31ec12f031518c63188d371a3a06a469a46318c62348c0d58d588c6306bc0d38d208c13084c28b4121813218f409042ef8026001481d40378ee62144177806300c2017400b8023006e125c3ad87690aa615543a587630ed61d4410e82111dae0c261288d6c860f0d7c3568630806f370418485550aa200dc08b82ef0d320c1c432841510e50c1e428846905de0c1c20a86088d330bbc1cf87ba861300dc08b83090d321b542a984b910e51b5601b811706121a6436a84b910d11b5601b811706121a643e38037022e0bbc1848699004a005c1ba806300ba008c25c886d10c20df43db821b0fc2083c775839f1ad91b4e21c8f968d332144234884f10ca223c44c83590aa6182643f889308723e5c7c4845086130bbc4288037022e1824234806300c20c244278865111e0d6443f843908a21b5436986f30db21f8c2878f97112e13c4449854d0b3a1e2a184c4150f8d00de01b82ef004a005c6e0881b06ea15442aa8309082a0c1c439430980c6018402e887f0f7e224c1be8e6104a23502183c4b9113100de3b982ef00be01743af87f7031600dc3b782ef00c60184012801707320e7c78483750a3a0cd476b8dd905961eaa01bc03701ba1814031805f004a005c128806d0c6a1a641848307059e0b543d98375102a0e641cf8e9e902b211c08f87848fef1dcc3a5825105de018c0308025002e1d6c1cc839f0ed23c242aa83748ebf1d7c3b7c8470f0a047c3fb475f8ee60bbc031806100ba009400b88150ebe1da42a985550e961dbc1ba876b06b2364c6bb824d0a46360c2e18d9a902b017c02e818b0f760bbc030805f00ba009400b878b1a9a20546a588271aa120566a68814904f1ecc1ba481580c2017440a82d505a60cc46ba48158efe205408f87f28f770bbc06480c500c6018402f805d0722354c6bc82d509b6353440a87b30f75206e031881b07320e7c737481b80c601746a083911a7d1f3602f805d10351dce3b98d4d0f151f1e25c88468f671f1c3d987be8ee7055c3d747698ed210543b947b38aaa1ecc20a87cc8f8f15442aa87c71a8e10544138227114d381e2308e869bf30cec85b4dd980c6018402e8d791b873b5c12a8efa8f8f15443e34d8b848e092c6c44d47903a089c44942ef85de214606480c50c1617dc26d482382ce351a40dc813103605a4410c15f1a65206e02f881300ba20666a3815b1a6d204e0b7816b02c6386a3e1c2330ca60512177c2ef0f17032406284da8e8f1e2c3a342ef85de1f0a3b1c76f0eb60df43b147c79026089c42847c39a9a1ebe3d787c30e960bcc3a847c385ea0be43d547af8eaa1ebc17f87f28f770d6441042ef88d2125c06480b700c60184012801705de10cc40d85c70aa615541ba88190f8e208c44f87bb0f661edc3e1837d06b23c2244fc061113e096412b8ed0913f018402e8d7304a63592411c017004608723e3c025002e0dd4030805d10a221b444f87c706b235dc12c8ef89033009400b837500ba2064411886d113e1f1c1ac824d04a2360a411c05d1046148c1be87bb049a09446c5482390461eec3db87c308720d647cb83a50dbf1afc36f482380c6017412682511b092066031805d0f66214412682511b16148c6c242ef85de3e3441183231031370642384b9109d17462f885d11f2d208e031806100ba009400b8dc11e1a35ec6e183951e160dd428e8edb04ae1eec1be88229b871ecc17987f69b83018c02f805d004a005c16a8d551d4e3abc128852310460dd475183950f65208e2a887c69033017401280171026206440a8dc31b820df441185510f5e20841ba825106b2365a6e0c06300ba367412887ae85df17dc030805f0c3e0bbc6e088191b86370405b805d0f5e0934128908b1b0d370e409806300c2017401280171e1a35ec1be839510463c2c2a883749b8301846e082d305aa3c126e0c06100be3a441688e9a9037032405b881a9a9b018402f832305cd22c600e823c915f18d435c83990702001c03748a580ba3d4c040801903c20342446c2830e6919be0b1866e9113188c116488386760e4c1c0487983e221c6148822c90c71064420d0210d9d20f6022807e8d5f1abc36341fd83fa0e3a41cc5010af520d629e90fa90670d0c1e148318bfe1882080c1bd02020512417c3510bbd207e1448232902f013c1b9481186da013428f47f9880615ac1a883c48feb42f41f147f18fe21fd4465811d14491fd608c811f12cd1fc648c89c902362eb23a3c7470ebe047c3a8478b8fe21dec08e878a8fe3046c08c87f88fd7017c0a7802701a11fa6030823f005203423f1c3590fbb13d428747d986ae143a3cdc4fb0c96220c2b94795877a0f923c1c5810f0313d434985648ef315fc27b85648eb3))) (q (q (ReplayFast.packedGroup 6 0x1a3c28a844f059946fe31286ed1bd546f656884b515e946ee36086f4a27f44fc59946118c2246e627a8566a36f084c13d8deb0d061bda8dac20f11b1097612e85bea36713dc2f9857f2363089c29351a988123e32224c03108913cae851838e9c2b0d547968f2b07a63852640d1a918ee11dc4a1497392e632042388948a35f02f426d51ad819e13528d5c2b10b7925ce236848712e546a6239848d12c1469e37c8712a34b10041e251a38b0216ea8d0c01d00620dc2867c4f9219d467e1808abca33b0ac413b519b85ee2a62897c2f7153d3c1625c84b319fd11fe7828b9317ba11fc5da4f05a3363c14897519b971212145d551998802136a83fc415121911ae8cd846b20fe46628cdd19f233a466a8cfcccb19ba11e463d519d88de1214640519b992211b46795199999a11cc63e5197829e0b9a8cac4751709464e27b857f0acd46461888336a31f0aac19b518d8b02366a247c48f08ea122c4a2518ba31611f42488c80a317252423c8972a31302f426a5187851e1f8287cd0f907c946161b3918386860f12356c5810d5935661818d58a303178c8bfc583086945f617a897aa2f70c0c4964f3188223cc28bcc2f718a945de0fd8216a2eb12f425d8a16a2e70d0c1e44bd9939a12f45ec4cbb9976130c5245171897a274a8b7c213042229aa2e7c5cf059945b6300916b8a0a177a8b4c0e90b91459e8b28cff096e29328b2c4b1097a2902349c4f50d2644828afc5d90baa457a4e3d165138e12dc5e45165896212f44e2516385ee0c0455051619e86181a8afc2390a99457618188ba902f10fc40b47a1897a1e8240bc4590d420d0c40b515b86a6045c22e515997ba12f44e85157a2ae286c25d8a4ca2af130c25e8cbe9983455c66084c3149d455e25d84bd143945568aa8b9d0986271a8aac4bb097a26fa8a9c43f00a2013422e5151896e2ea28a7ccd516963a4456e4f9f9f3e09a28a6d14d096212dc511514d99a212f4510514b99a612c466e472b8e564482676c43919d9452626091489f3f13fc7cf5149896612e451b51478b0a17ac3075145950e0bec5b451438236248a8a0c7bf1b5944fe1088a74a27b00747d6513b8bf60ba289cc4b913c144de39786ff0a4944d627b85851f7544ce25e8cdca26312f45d5512f89162e0a66fc4bd19bd44b630082eca25712e44e3512989862e5a893c4bf137d1bc63788510a2470124051482f869e20ba88fc031003e447a890c4f70b0a159288fc3510686085c28f511d86e2147a509ca13223a283425d8a22a23b12f42618ca2942712fc25c84c11425445651684c31955444634a82cc9ca33d0c2524e3d9c7a39440d48dbea0430fdc810510f87b20fdc22c8441087e0f2a886c0bd0795442e1808992a20b0bdc1808aa6954b0c04552510392460bf45b950f987960fdc1f34ea7812600cc0938ea6a1eb0c1449150f386a20f2a876c5ff05d142de2fe854c834b072c0d250af81ea10ca853c7150b7542862f585830c1d426644a85bd048e149a7c5c28f0cdd3c1e09c8f8a91ab047c08e88d48907120c783507f88ea122c63b505b85f62d9a815c4212043100c2e44e1d9c3a0642805c303060223ba7ddc37d0a493e7e0fc851e9f13129430385e7178d3e0609984648e0f16047d446118e0e1d043084f458b0643d2395c72b1f353cfe17d89089e2b0bdc181830111b512060eb833688d711fc240846b19093c1e23f846b12893c1623f84811725218e06e88629e0301448534efd83a6055233ac1bf0ce938461ca8e108f6717ac3d948af81ba22ba452c0ed114919be128866e9df3038c78a431d85160c7277ac28f21413bce1418fba8e5b03c4396462981ba18a2775c0f721d93b9e14c90f29db3072487c4ed381ee404a767c1c1215d1c861f887208e3f0a3438f4dc180a237026a9c3eb1aa53b0e0c48d3689b3073c26c4873839e21ca760c0ef115101f6077807c9a5f14c46974ebd853e3de20cfc1cf033d3ad614e8f449d5f0f1c1e2843f1d4f0d0c22e4ea38a46222274fc4090542034274ec21304f53a6e249860a9d2f179c3034e93864620c2748c20f11293a1e14b82429d0307dc1204e6185de08ba717c0db1111384619d803b04a20b54708862f0d663f341c180b1046138a61188fc500d938962be8ddc9c473f1c0374e218bba0bb270fc043201538760a990770325386e07580a09c3309bc82d4e1388060a842b785ae91130bbc4444e1182c601ca6fbc1f1049208aa40fc1f5103d378e026812e942312cc26084bf142121964328df71d8134ce4098d5702b6351264ec5f10bce17b468c4c9992c612dc461416d82da34ca64acc95193a326264ac5830b0232521adc35b06b22ad26eec51704ba16f26e1c0b1015e08ac329814281cb07c4147822a807f039401f4dc18a3a07e410d4da1839e437a6cdc5e31e7e183a6bac3411e91356649b892305ee26326a9c33d079e0eb26a8c535212d351e0ff8f809a7f0a3c1688732895b044c2568fa290c3370c12788609a6f03b40404d3582de036403644d9880212ac26c49b59a6a34dc4d58211136934de106820f139134d64c789a1042626422d6c09300be0b9416e8f9d0bbe0d4401945ab8b56033c2d6486f89e622542c1886e9a5f174c2ec8f9d1a430a5c11f48a78096027244ccd4502c638a244bc0ef0101224e00f838690e3148c43847bf83e2) (ReplayFast.packedGroup 6 0xcf41ea830701aa01c275dc4090b5d38de15082689c5b0fe41c64df183a64a3426e831f1061376e6ed81ab034e37c26edcddb035e3aea3d3ce371b6d1e767168dac8f331e943d3879d23021e62718c1a91c614ae60788f491c9f007c7a94e3b9b7a38ec0d48e4e9c8338d40d48e489c6f392c0d48e369c5b38b40d48e408e6f36d46d68db707ea07c419d83930e6d2cee95c8b69041a2cea95cc211041e2c7a95bcc6105e62c7295ac56310a91f963f280d0a52f00e494b52b3807201ba958c2a70b613a660af816f02e6355a6c4cd8902e2057474c4d899b12353a746d2b102e23a326c4c1611b114ac66b881611a914abe0168f82a55b00b409352ab8b8e13ba954c45703214a9e86f84aea54b074c951c157029d4a8687e8266a53f1004419529d8886053a94dc537047d0d1e1a38372a4df14749375299a1fa3e0a7f1cfe305654a5e12a806c89030c442405295817203342185293892a064a948c10f02a9460e1fb9182a513006c944528f839e0672946c1d302a520860b481d710262082945c2df066d3ede1438fb71df119ce6d88dab0ce636ba944c02f06e54a1e4ef84b513b1401e0dc900702793ee6044828104de3ee2942d1110c114a0e749808291370b5444d528181e2020282ed05d0036400293fc1ff053a08f2909c10b242549f6862838324f700340098734a4f334bc2e6851ea0fb0e5c83e52778686469293ac10302a149ce1528242a4e30fac20d526f80a2087a936c5d9095e0d448d2526b88020f0a853c581214e37aa92fd1610a2d21be43782d124bd49a628090b91ed61532933cf3d2141164681085910ae549960ef926386420cda930c6ff0e810e961d28606a4bf3d147f78894a4bb16dc290925b8c0a157292cca8905ee2a8a92bc0511c1949565608ac30afe2b12717c2831c5d40fe071903e8c87015432152539f3a0902928c53d09ad493e0fb823ca13f0b5484f524d87da1184441504181e201740ea90408f4303b4277478b81220a74068438187e20cfc1c0420784d6099c10385728eff042c439477b89f615d201bc0c5006e1e843c5877b018a0bdc6a6877ea497125c7b0452b844e14aa746c15d1d19492606d8070a48f0fd40f88736a48b0c4439c4f0380c2017c173489b85a63c0a3bfc4bd0efd1dee06284bd0ef5207639786068fff176c2e982ec81931e5c29440c5806e226c06282f70ffd0316030805f103a0b9c40e80c9018a0c8c26d52438042005c09752418b1e20da84cc4f30e7a1cfc3a086ef0dfa18b484c514d90a2147a437c5eb10dd3be61438ef8863b06fc18e4ef385aa3bca8a4d149229942d62fd8f3a9fab015c7ea4fe985a20392457c52321ee3fa411847378a461cdc4384711873e00ec037401182ba22bc1cc8f6d0e22004400190b4a47f010c7c9523d8bfa16a4310523b9f0a17227ffc5f71e7503d607a8ffea473125422d50db8b32436a91bc29b21e148d6193832501a11ce639c84a4a46748cc181830514fd48ce488830111c548c62ba8eb50a99485e90b82bca45f023404983e4a45b023c04984aea1371b8c84d83dea457051c17645d78baa175c08a52299c1a12ba425c47d0922212a902c43f08863e8a64ec4ff240931fe64e8c7ea44f164c90b85c8a44b097c13b5223809a085a910c06b074d48261be8cf89e270d9c1f34ee186ca110422e4e0f8b1a15d2655ce0f19ba12ec6554e0f897212fc65f4e0d81264822700ce011e26383c1398ee89c03380413782751c19380670082711dc1487e1fd84daa43b0a54135521ba23e0f2a90cd11f0789485e14a829b0ae9485614a8266a427072c0a7521183f209b2907c2f905fe2dc244cc89902d6056c6ab520d8396042c0a6520b839a3e8a860c02d218148261a18032a4030d0c81083c2a1eb480487a43c9879213f41a1851ea40f0c0455b5205803a00c488e5203827e0024375520186020c0c47a51ff85da0ba40e8814ea3a702e48e945d1858217428fec2a3047d46668cc84ae9e3b0a9c2da4f1b89f620dc2bc81f923e5361e6c38f1b072a3c728e7d1a5095d33b68e78ced19a547ee30091eb0bbd47e63808566a3173bf40c5448f891e462a8fbc2ed23eb043c2ef4b7f96fe097c5f851f38af2164c13351eb858a47aa8f8d1ed0b9147be0e98190a3db02ec05e85b4a2fb45f47cb51eb858e00ca8f4c3fb085d479e152823e8fef01643fb4cf7887a3e5a640c5dd05d1120e2418c80821317ec6674107820e04242ef4ccf858e0ba2643cb7305f62a4233ac1f50ce931fe2f28cf688e331fc238848708da25e263fcccf12e211ec63f4471990e11c44a851e58b0210d28f1cbc308f22e428f0d1e323c2121c2388c84876b0f8c85e83b51ed12586242849112c1478e666896f08f631f28f0c94f08da25da8efc2f312fb0bd447947e78fce116a4aec97d096a25728eec3a90ad1476e109821114e547661a0838a8acb13d42b251d78b02438425251d580d635c27ddc57f1f75429e37790a69bbb0d646ee51c58bda471430751bf89ea084c15f91bea3a702f426e51d19f8622528e7c43b087a33328e6c427083e03428e5c11708b547265dd84791711471e1b0845ca38b1d0c23250f5a1ea2a428e1c20f1e851d5e3ab8726a3832a4417b8aaa9e87181c7a18deaa2fb1b64393513f842644fa892d1250e251a3e8be8c428a2b13d421c86250dda)) (q (ReplayFast.packedGroup 6 0x36fa15acdb104aa038c14385b922020ad4800c26f1b5d370e82380bd006214f41c741418f8e36b40768ec3215636f46da828302ce093416a8dc31b5641946dd924d0d721aec7b68fbf0282003c1154dc385aa059c0f88df71b8619c435e88828f8f06246df82a50a6e440411f90fb1d8636bc00e8dab1b7a40041378da504a611845344189a60e4c146d293091b6234dc0ab87c71b5a06246de83f501da42ac6da839311061ae435b8f6d0d9e450c16782d31b660a8c458514380ba05040a180fd036a07040478db3054641040688dbb0802450c81f47c7850e0fd497d852305aa08c433686711eda1af43e38140a6134c1c1fa90ad1b6a3b0c6de88830d721aec7b68fbf1a6e055c9848dad0522148c16a8233001e0502984c0ed26120b3c89e5309828607049805307a60e11847618dbc9ec710247b193079b4a4c160e293049ec711846de81891ec613a47b290e909354c16076817d029e006c03c530381ba01c2980c3331b654bfe1cc8397072234746de8f631b694bf62b78d46883b09bc12382b4801b0e643869025001a10746dc48b191623d4a89ed13d1ea53f3e7b58db69e5b057c7e744ad859e0c841998da9095a06e40af80fd02791f8e04487e2895301440da81bb037206dc6d98da51b4e0fec273805f011e042c26d84d51156187425482db03f63cb296fc2310e663f3400092dea5f7091c1278dab1a3a4bde97a90651b754bd612685b901c60fd497b92f525f3148c1fa86b71fee0e0c0098870a5ef49c468e80430522148c1cb807f1b7a06046d282d51df23dc4118527181c60a44127918387320c1a840c3d9230541e60ea83fb00ba03c486b82a70c3e41c404985c121013c061f883ed1b7236ec04990409de716241e6856107891dfe0df84ab1b4d1c2e7798da48d871dfc6d34687866236cc0df81c11b4e1dfc6d2441d87da107438586c30d6e1b2c1c1903f0672004c19d83cd0d0e36d220ec401012601840da82870b72038c1f685890b1615843068f0107061adc367903f083a0f3426f91a509b200bc6d381bf036e06f46d98da91b4a0a8c16f80d103ca0532780c3391ed212ac6d381bf036e36cc1988da88d0f100404982870b720fb494f91a5095615846d38f01037e06dc0de8dab1b6636a46d286871b5a148c123858920f208b2343c05f036a16e407182a305be03440768d1d04b21a1c811d27f1b5d003600682870b72038c1f6805b0c92408c3689270a5eb1b3c81f9271897610728fcc1d102a606548fc8d1d030236f41cb83931b763e946da51f983a20e6c1ca83991b7a36d46dd83fb09ce3bf426d84d5003600bc086810f0c3a177c28c837307b212ba796d01d00653ae67aa8e85849236aa6e4c52306760fd41c245338a663ae26d1d0df08b5366606890db07f617226b0cd611b320e647964d6187220e546d14823904635840b18e84904705d44114dc59b8a09cc1378dc89b8b37141388e8a92e323544b84d259a4a398c6d782751ca534967158d251b62036c339516ba2d647e44d8811d135547e608c811b164945ae47d88b7023e23da73ed0e51ce50f568a18e7d07aa36ea8a1c3d7079e36e2420c0dd108238ea88dc3911725423e1f684e3072e107275bc3cf1c76158c36686c5075d3ac612880749c7b013c0974e3b879e49c26ebc8cd144e04744e548d591aa450c4e94ca596ce2ce41098c4a98eb12e425e8998904304440ce4819903231d426189fe903312f425d89f69027204c41088188e870ef48e9460f8bd610e430787431f2d221626084c319491e262508885096a1e22433c1e9066d1e46719879090cb047c71e485784be024c0468091011e025c7048dd70756065c41d479390ca38ea3c6c78d0982130c25e8857222e219a3c6c78d097e12e43c491170f25221625e84b71c66445c4424e458f964bb43e24e3f86061d2242dc367245d216671f885b0962216271fc4b509762212715c27304e2395241cc093012220e233ed22504be47e433e4ded9c8a37b40d58eb69bd3446c7154de79bce3ac40d58e3e9acf030c05f87fb092613523d3c1ab1bd11d7e3af87a69a53359c692d08f1a4a09bc694508f84e209cc6b44d7f816a423a3d8c7cb0f52097c3d84d679a4e359c13a8d7e90a30d9c42890e293e717f48b549f1a5ea27cc25c89f0a5eb12f42608c66a5e700bc2229161a51e12ba3eed1610fb94bc651684b91499289625e84b914494bbe1f383e306a60ea43c152ed8122024c32552eba20234bc2ba50278806409a974c3b90ae50b2e0b582570596236282dc30120b54b9e2558f64a5cb2a145ea820f16512d3e8b78b4f041a2bea971c20f16494b8618088ea87b70f6c07583f708614b7e317806ca5bb121455c4fb781c63eda187c2c104be0c3a96dc5010ae94b6691b8e92a36317cc8d852d78a0216742ba52d585ce333c80852d3841e37aa968c34f094e0f2a967c2e905da07448fb814e92f725ec25b88c8a59b10fc22d92cb9b4212ba776cd6f07363bb2964c04701454b1e2ce8e92a58b0d9c22c5237881248da12ec25d0a2d4b0e204840121713c7e1f683ef1e3d4b0694b82551fc51abe932832310620cdc0f290da86bf0cf41d786af06bd4afe0278458a57b0c4c161830c9c1f140470752bb8b0617ac21a5181884a0f7a751c58d217137560d781a71ba932062ea8c80860f0fd475140d58076) (ReplayFast.packedGroup 6 0x3b020bec2d31b490506076817d1b6e06246df8141211636c20bec0ed02fa36b4727931882fb4cc46d9822301da3b0c85580811ea636f46da817d003e4c6c6d282e705ae2a541ce8f491b7505060c48dbf1d8636f40a083ed1b7617047af414181da42ac6da87c71b5a06246df93051ec6220c0a086bb1b4a3efc82e817d059e191499acdf71b554cc62029330a6673de46d5533180ba03b40e38fe11b56088c76190ab1ea636f400c801f01a209241538dbf070e1cda7fac0cf0196183426d84df09d6139c6d48dbd02c20772071c29d1b5e022414b8db1054a36fc02b827f019e032c07183ef0b72192432086a90cb216242c585630c1a36e426e84a10956369c07e8f718616066a3e1c1c100ae0b5c3e18feb1fea3fdc00782328f87002400587c2883b16e4071827f05460a7c6d68daf25ea4bec6d586671ee21072080c27f052e0a646d68db303ea0b5c119865302014cbe137825514c54cb62db85b9086636ea995c1b903764ca66d282df1b654c8e16f815523eb04348fa41f383e60a24125822ca05f03dc6dd932701a603bc68e80f31b524c8c6d680bb205e36dc994823e9e570b641708f2aa05f03cc6d480ef1a3a05740dc808900aa03dc6dd80d3017a02e41cc92b30c5e18e431986eb0da21a8c1468db31b7e41b430f85b7205e136a994c031017a0e3a993c3eb07da4c966dc86e31b6d4c8e0dc82890cdd4c860ab815d263f05346d241438c9a4c7c16782df1b4a058c0a1531f8a6e3cda98ec66f1b593a160788fe11d094c6e0218e84a4071b3c3658fdd24054c6629e90cb071d4c5e29085c30b654c5602e80ef01a13cb616782df1e5a3692989c399073636ec987c4e71b794c2e0438fc4a0fb014483e530981a602dc03a92b300de09446d580351b5a07dc70652fd80ca03cc0c5854102ae03dc6dd80d3017a412c8338db7204a0e6435e863900ea4acc03782511b5600d483e8daca09703dc6dd80d3017a02e46da90e50e220e7c31786390d561b446a984190942137c26a4d3583760a14375488d9b6209640eb806501f2064c0ab80d31a6a4a5c01a80051b5612a428e888d209636b2342c2df1b660a9416e82e50a82051c0a4805f059e024c20180d101a61a146de817f1b520a2c97e8dae851706ec044828b01661a9418b8fc5833a369a3fcc56f04d11c962e080f88d4702241458fea8d0b034c201809300ca0a940ab8469032603cc6d8828504b21a1431b868d056e16dc29b8e130b5e43ec2b086728a83052402f8157059e0fa43358d1d0a8236f498586a31b6e0fc41fa8fc51b7236fc6d68093054a0342351c3e9071a017c335854103264c246dd8d1d0a6a36fc1f98db901261c9485d823b1b5915063358d1d015202c41f48157059e15046dd83ed07d60fbc6db8db91b7e419c3718db50a4215243888dad0c5e09447e682308a8319ac68e80a901620fa40a4805f02ae38a46db83f107ea36e46df84e70d46024c26d84d51b5a17fc25382dd054a177c06887f90ad615042148eba9c530b3c8338e2d070e36d42908601214600ec16e8dad04a238a2335c1810cd51c967e786a380ca02bc05883e90816051c0a48157059e4c3c6d993131b52064c27384db0c1a0c6c35186331fee1c92989c05f21a6039c7e28dbca06b0a0c1448db1206a36ba988c3fd0c3e139c26d530f8292017c1f483f107ea36e46df80930c3e41c426d84e7261519ae0be93091b7619ac6d982db05c64c3c6db83f51e020a9c6df530fa1463d22985d30b032603c49848dbaa61b3dac6dc530b81ce4c261f683eb07de36dc6dc8dbf0a6a1b8a335c66b01e2064a335c66b03253f1605480b107d20e6c1f883f51b7236fc04980d105420a6c6d78db103ea093c1158fc500e919ae0a3814900be0b3c1f492b91b6e0fc41fa8db91b7e024c06882a505420a6c6d68daf1b620934335887390e6369a869c17f202121fe80e90d28d0b018494b806d1b5600d40fb803b006640746da43ad80b60fac04580e1075a0e441cb8db51b7a01148568db1260a38ec37586410cbe1a14362887f249a105415b824d04a636b4983cdab20fb14748254e3b836a06e40db8da51b4e0604085814e875b038419f805b07d6022c02e8e3b1b624c141d686c70d9e3fac0dd81b9036e36cc6d28da7021641f484791419b7a0604808507d811e0fac2db85b91b7e41c48668561076612840d24e3b81c20cfc1f5805d01de42b487288971c7606ec0dc81b71b6636946d38181011e36f4838907d1b7e1b3c35b83830a4622ac16f8dac9c7742b46da80ef01c20cfc02d83eb011645041c186b70d9e3fac71d827f0b6e0af28a0c40b075242b41f090e501de14847f08f53156a36ac00e82491a4236b21d6d3051fee0eb40dd81b9036e36cc6d28da711560b3c16f8dad1bee09341158dab03de010c10b43ada60a0fac19f86b707061484070805b01161bac320865f0d0a1b148a08dab1ff63f8492680bb017202f426f90fb09aa36b4250824d075a104c15b5141a60a016c04583eb01c21bac34282ab067e1adc1c1852103ae094c7db82b71b7e4c1c19b487f87d6022c7fd8dab228236dc98484df107a02046da80b9017a21fc6a95141a0de148429e9140a6130fac365883d1b6a43941c88418a60f16dc836530584fe0a0414182871b5e36b46df81ff253549360ab81dca28706046de50478812)))) (q (q (q (ReplayFast.packedGroup 6 0x71e0e381cb84a636aa0e3cfe1017643ec1268dac81bf04fc6db81411b520fec07881c71b7a38ec273843320ca171c6d58db104a605046d485c71b62037c2e08dbf050e0fd48328dab0b6e03c402d805d01b6072c6d6878b1b5e02241378ff08397171c6d885c11b7e0a1c8328dab01e2072a0e3c0f107f604fc6db805d01b641946d581c71b6242b46bf8db501a240c419d8393053636b46df8e85248d071e7d281c6839705046d481f101be017406d88710cda3fdc33186890f8e0adc6d7932d21ae137c6d981bb03b9071e15590651b5603c41fd813f0282017406d81c71b72024c0688253039636fc39b82a3066d072e0a082ab20f20cda0e3c13f1b6e36d41c99305028236a406f90651b5603c41fd805d01b6094c0e3878b1b5e09bc53141c79b6e0fc4045805b028236a46d687371b7e41e46d981bb1f7a3fa209fc13f257206d600f807d1b624c140a08da901be0d246dc808b068236d40178dbb07c20f541f581b51b7a138c1ce841910861b3436586c50dd634d46a981b71b6612849058da6836b4c140a08da901be41bc71d85350a7a36fc6d685b900b21bac1268ff2827f10141c340e19f7e207a06dc1b5027e36b406d8dbb01ba03840e38d1d028236a40e981d5039e36946d98da701fa0a3c16b808703963f5420690068397071c68e90491b6e033405c8157112601e20e3c0e101b636ec8248db7073e41cc6da40e181b636ec07083eb1b7241247e740e181c2347482488b11b6d03860708da901b636ec06e813f1b5a071c04380010012369c0e581cd1b4a36cc0ae8e232151071e09f8dad038e0a3c70c41c781b636ec06e905d027e36b40da863e81c3036c6dd80dd027e36b40da8141038a071c68e8da51f1636ca06ec0dd01c2220a82ec521209236dc066838ca0b309444445049a622036c6dd83ed027e36b40da81c91b5203840ea81cf1b66369c07e828f05ae021c7ea815702ba347405c8080a013007c03c465384ce36ba06dc13f1b5a194c6d8828301b5194e05c80cb2025036e06d8d1d028236a4329815f2621194e98881cf1b4e07546d9813f1b5a0b5c8048653027e36b406d8d1d20ca4cd206dce192622417409f8dad04a204fc6d681b501961da406d8ed31b613fb62e284329deb1fe46dc4dc381be036c441cda9028234723e3c28104de4162391c0db050a4b041378ef48a0b0e346db413f83a604fc05c87c7110614146df8da51b861c8c6db4dc38196370c4f9c53d047d141628292d0906b057c6d44505817200747a9813f8a0a04fc6d24505839236a209fcd1d0a0a03640ae89f31b7e4b440fb81ff1b5636bc01c806d0c5e18dc326868d027e20d46d9413f836a073482480fd027d27ce68e815d01b206d482089f31fda000400180391faa36ac143828d1b6243ac6d74fed82ba14144f980d9036a3fb4036800921fd3fb682e80550a0a06d406c89f320363ed46d38293039a36ca458c0cd0172224c7a948838172032c4584505a6223fb44418d1d02c614127f6c0b9019608f400e8fed02ae01e482e8d1c9fdb032c11e801d01723d4c28248839fda02e429b853d1b7e36dc39187c782ae0202391c2cf028236a43918dbb11061f1c6d9472381c21c8c70c4fed8172032c7f6531183a63692282c1c90a0a36a2968c0cb253538660ea8db2906b386441a8db0a0bb05bc6d481c502c63692827c16f1b5141061fa83f3261a36da4f9c1d505a636ca282cd1d0a0a3d8a41ac0b921151c8e0da829307ea073c6d380fd010e3f52282cd1d01b2032c0fb883521f636dc29085371b7e0fd46fc926f1b69075e0eb8f6f066d04ee8338db480cb07fc6d7808903ee36ac6d29041054607540f7852100ca41246df83f5209e14146dc813b1b76039c07b8da91b6209543914505817a08e40ff820105460754282905d13e60cb282ec57525a1413e6d58da503de00a4011801d01a20fec2008dbb1b7204ec35acf531a3904ee19f805b0072409431486b502760052824c53703fe36bc0fb8dab006200a401190971b6e11846de840920e2187c0ea902f1db24c4407c504183fe36bc0fb8dab0052008c1468dbf20e23ee61468dbf050236c429b902e83133ee40c48dba9f7342b46da82e505ba34bc2ef81411b520b7c6d9932b01c2410429e8fb9072236da820c297209208fa7dcc5210a7a14dc6db8dbf00b60fb419d829307061adc7f58087033e369a7b1c2571b553bd675a8dae845f13846d983ed045e36b415185211fda14841178dad028236a407081b900b603bc6d88fb9220236ba117c1411b52017411785231b7e0eb46dc8f6301de36c41418ef51bed3d8e0499070845f07c41178ef59ec619b2441c2a31afe410235cc4e11b6609241298d7f1b5a36c415180ef227a3d4c00e823f0a4212b48208dba895b34bc17082d90bbe42b46da833b05463c040a08da9075a0e446dc83830d723db425644e1910636ec02d81411b5206e40af83ed01c23bd46d682d31ec6413c7ee866109c1413e0a08da90372016c09e800901fa02cc04781cf050a0a4c6d88dbf01de413a7b1c1411b5203840af81b90cc6138627081dc9deb0b4c0f88249051e08ac760c66d1fee3db47f58e4f801204f2441c2d3028236a40af81b90f8e36b40f88249051e08ac77a866d1b4e1a9418d860d039e139c90f41db83ba12f40ed47c782820c4419b81898b8e) (ReplayFast.packedGroup 6 0x36da251c53f1b7e3dcc013802101b619d406880d3094636cc2a18dad0216369c053852307ea15b46d481b71fe515b6069814101ce4bfc1838d1c8a7f3dcc013802101b619d406880d3094636cc2a18dad00b2042c6d38087021e0434053802f1fd241142b090491b7214fc3458f670bbe15b41968daf059e07d481b86691fee3f5c3628feb04c606647e0468b81b6128c3458db28a7f036c086810f094636cc82290491b72148429f90071b6d41262b5868b0bbd41167f48675094636cc087810d0a663c72803cf73004e008406d867501a2034c2518db30a8636b40858da7014e0fc47f981b71b52050407392ff111234727f9c0870e6649f416791f89fe30b3c1964fe98946187c6d94fc18ac214041d99097067e36da7b9c675021e04340178f731f1714e46db4f73804e036c33a85431b5a3dcc6df92fb1b624c5471b4f73821a043c33a85431b5a14cc2518db30c3e16cc2e1824d1b611a2e30d82e3065919d62a18dad0cea10146db868b208d38de1288d1c8ceb19d433cc4051b6d19d61fd8dbb0a8636b471b86751b5e411c0fa801b10e2148c33886bd0cf20cfc7b8c4011b7138de06e8e368e1b0ccc6d4468ba5f636c41288eb91a3919d61f485431b5a042c6d380a70cea06dc6d48409080a0fec0a08dbf1b6e36ec68e852325fe416233ac4010ce919e61f480bd07061c341cb8d1d228601e233ac10b1b4e150c6d68409005a09a46dc8dbf07d2021c05380590c921b247f586b70c8e1b9c2b0840507f636dc6dd8523067e16241c18411075d128e33c84090cf2043c0868533004e008406d80d10d16196c33c8c030216369c0df85431b5a043c08680fb005e00b47b384a31b723dcc1348f691b5e12847b844a3805e19e484b8db71806042c6d38087014e06fc2a18dad00b2043408780270042036c0688f670c921b24345865b01f600b419f867504d236bc18584a3033519d602c80db0ac20ecc2508f8b0bbe15b433a4f8b8c3213727b9c0590ac215bc33ac6751b5d3d9e06d90971b6e0fb46dd8f6707e236e27b3cf73085210ac8d2858f09b51a2e33c8c030216369c0df85431b5a0164043810f021a029c059868b07da0fac6db8db90a7e1b8a345c02f021a043c33c810b1b4e06fc04380a70a8636b402c8c030166009c01080db07d20344345866d005a36ec82180f11b62347412782b70b6e3d9c6db83f11b723dcc29086670ff31fe46d74f738b5e16cc2b586190bbd3d9e29f90969807008401380db01a6037406883fd1b7519e6010802701b6393c6df86790a8636b402c810b1b4e021c05381bf1806191c7df802f071636dc29182d11a7e37dc97d82511b5636c4769cf551a39300e1fa83f3264919e66df85431b5a0164085802f01b6148433c85fd0c02054c6018e851b4e06fc04380a70166198c9618157037e008401380db01a2136c26f81e703ba36a2601c10b1b4e150c6d680a7005a09a46d782d1180519e66df810b1b4e06fc2a18dad00b2021c087810d014e03ec017802d0bbe14041348daf03ea0c2c33c82630ac636e476980b30cb6066c2508f689da700bc742c3ef07ea36ec7a48db68cf3021c05380fb0cf23f5c32d864103360fd41f984a11b6e3dcc6dc4c03837e0164043830b103e300c3368ff70d4a3fac2c3831c862f191c35383168a87008401380db0a86393e06980dd01a238de1fd8dba8a87150c6db805b0216369c72782df1b6606fc086810f05ca177c1678087014e3a146df8ed31b760fb432386a7005a0c5c6d7856d1c6d3b4e0858da71c9e0b3c16f8db30a8636dc7428dbf0042009c06d80f507fa034407b928a9d0b016c0df8087014e00b41fa86470d4e0c5c32945439c9e043408782e50bbe00bc2a1838a8a97150c2a585de9c9f00b411e40a7814e393c6df4e3b805a08fa053ce851c7609fc016857d014e42e411f40a79c7609fc016823d1d0a0a346d78571050e36c41498db31da636dc71d80b1015a029c13f80fb005a0b3c16382df05c2177c6d28447047e14847b38d1d0c7e12b46dd4f6782c637e409e8db51eda3d2c6e086351b7636ac1cc92b29da73b4c6dc83ff20e93b4e7428e3b07523b4c6df82871b6234bc2b94ed3805e152484b4e859c76393c6df828d1a8e36ba727ce3b04fe00b494d4e3b9b5a0a3c6d98289255e36ba711ce131b5d3866018838a9aa70b148af916c8e370fbc1fa83f31b7636dc6dc80930e3534d614d8f66916336a40698db102ba06e416782a501b622c409e8f6d0c6a4a5c6d5853721f522c607d819d01f9224e0e0863300ae03743518daf0c5e0024375828f1b5a14dc880465781ba1c446da901d00de0e646db853d0715001e0e0805701ba00040038003007204f46d586571fba173435e85210e1a36dc2a48dbf10870fbc1498fea8f8f01640fa80dd04a20b447e090371b4e3fdc35181bb038236a46d2810b21a64a948228dbc8e6f0a5476946d1849e4922366c5210a4644046d6407d880e036c14d9315003201f2365cdad1b6e07c4438866d1eda3fdc1fa829102ae01640a08da901be36ec06e86cb1b7a060471d8da51fd60b5472746cb81ba36b46db81f110e219c436881411b521cdc84785b9215a36c231fc0f7010210660ab80de881b1a8c6d743498ce23f3435e862f0706001c03941cd81b605046d48d7f075a36e42009031262a36b414d85231b7d)) (q (ReplayFast.packedGroup 6 0x55c02b8feb1fee1adc08a8dad071236dc3998233002607c41c18dab00d6150e7fd8d1c810b0e1408a8dad0166369c1c48db700b2369402b80a701f6008429180851fd63f5439986b71fee055c97d82331b62004c0f89053070636ac6dd83991eee3472042c3891b6e04546d685230afa02cc6d3802f0042009c06d8089011602146d78db9080212ac1e580d123a615c485b4385822a36b40598da7071236dc01780db019e0e14044808b1b5e36e415084ab079636fc26e85710a4642dc0424385870a36c405d81151b5a01646d28057014e03ec00d8feb1faa3fdc0ab85431b7e0a846d79037049e01e468e4543871236dc053852325f608c21c2c1151b5a0e246db80591b4a015c053829b052a36fc6d7852301123ef440f431b82ae066e03f8d1c822b066c14e8daf054a36fc04480a7052e36c46e180591b4a015c1518db303821924364831d0dd6197c32386a7019e03ec06d81151b5203d40e084d509ba137c30681dd02720c6a18ec0b31b4e0e246db84a109561c846dc411583360a746d78089014e0a5c6d88dc300b2369402b82a31b66070432486c9054a36fc06780b31b4e0e246db831d08c236f427481151eca36e42508720863b050468e819b052e36c46e180591b4a0a8c6d981c1053a36bc04480bb014e03ec58a81572032059218bc16300e9066e0598da7022600bc00d8021004e00b411e823f0a6247ea0cac4090c3e3b6208ac40125cd042e9808da8820300b4044808b1dea36ba07ac15f1629038e862927b070902ce0808db3004e04546d880f50042036c08580d101c636fc0598dad00b20e246db8da50c3e06541f68f0101ce34746d48ff10e1d06560718dbf020236cc30f81151b6203d406d8ff1022a36c46e1831c820304546d880b31b5a01646d282d7020104560718dbf016636b402c8da5037a029c01380db0536300c08593150cde3472085c0e3208d040607a8dc301c636fc0598dad00b236940de8087071236dc02b80a70042009c01680db0202190432383170d8a1a9c6d7840904d203442b0856f1b720cfc1d984a123a6183418d4101871236dc02c8da50042009c06d83e907da03446dd80f101ce34744138da881eb370c0718dbf016636b402c8da5037a0e246db80fb005e036c06782a7054236cc6d782d70616042c18b819b07e212846dc83cb0b4a1372071c0b31b5a01646d281bd010e0e246db80a70a460fd407a81011b62370c2a180e31a3a0b5c2a58db2820303d406783891b6e02cc6d6852300b236940de80fb01b60a5414c8daf1b66040418582d708c21c7c0718dbd0cd2037432c8dbb111e066a07ac10f00b236940598dad05aa038e1c48db707ea01646d281bd014e021c02b86490d7a191c7df80b31b5a148c07d8fd50e6608cc97d801303e236c41c18dab00d63b4a059c02d0166038c6e18d211b61038e05980e300b2369407a829d054636bc6d982d3062d03d60598e3a81c70e246db80591b4a0084013802d01b60fa41fa83ed1b7e36ec15280f52086091406880f111623472059c195071236dc02c8021004e00b406d80e30546043c0598db1047a0b3c1638115088e0c741f483f501a236fc30f91d2863b01646d281bd010e029c07d8fd50c4e057c44140b3805a3eb404380591b4a06f405380e30546043c02b83891b6e0c746dd83ed01663db4796870c863b038c01080272105043e010802701b6393a071c059032a175c01680e31b8636c47d682c705d5038e02c8da50a4236cc29b8dbf021e015c1c48db707ea06f405380870c8e1a9c375865f01c600b4329831780b2369404381bd014e015c18b40e3837a0a740718daf1b763fd418e454b85320a7c6d88daf1b86093c3f1453f84a236b229ccdb321ae36ba299c0591b4a008401380db210603dc6d9903105ae36b2251c2d51b590e26202907482fb05f40384319849e1b440bec0050455043e02c817c8217197435390a480b300bc18c8dbf021e016484b8db680b3128c18c8dbf053636c41528dad049a0a9c6d982a11b5e422425183191b7e0a946d680590216369c1538db3054236bc18581f5053636c46e18539019e021c05380fb005e19a47fb8fd70cb23fac131819b07e2158429f410f863236fc087810d0a650c6625183191b620a6414a82971b6636bc6d6854b0cd20e2429082d1103d0e262a5866909460c646d882971b5a0a646d982951b5e0e246db82d10e3d0e2625180cf0711152e0858da709460c646d882991b660a546d7830b052e36b40fa8539019e029c07d802f1fae1964131819b0ac2158c29fc4a1079636e218cc4a3019e043c086802f0a7e36b418c8db70a960e3a18cc0fb0216369c251853f1b5a0a8c6d9829d1b5e0c2c29c8dc3010e029c2b68d1d00aa0fd4059865b03361284352825905560c647db860d1b763d3419b456d894614fc6d682a30282463a29fc4a30176006c29f824f0d69150e6e185230f7e4bdc6d5453f805e3a1402c8dc30a72128c0858da7010e043c08680a7005e191c7df853f1b6614e40858da7010e128c067802f070e36dc2918d3e8a7f033c14f8daf03ea21c47c545398946033c05d810b1b4e043c08680a7005e008401380a5036e06fc6d48db320e2050477382a31b7e34746d88dad049e14e46db830724e20e6c1ca93131b7636f46da91e902fe0f642578df0894700bc33a84a3070e) (ReplayFast.packedGroup 6 0x3dc14b80db07d21c6c81880671b7d043e1558480820303cc6d4816f1d0e17346d5803901e636a407b8dbb00aa034c995825700da18cc88093271b5e1a8c817932881f7004c06d84611b4a0b7c0aa40f5849e0a0c6e1801301b618cc7fb80750632055c0b282cf0299039627d851e81c714d426b8d510aae0d3428f40b3854a14dc3f4407380e636c42e083fd081602cc05d80e701e236a468e80e31b5a03946d780f5050605bc6e182cf0fc24cca07acdb11b5234746d680f51b4a004c77e40e580e636c420580b301ce36a40788d1d07fa17040718dad01ea3694072801301f60b3c77e40fb80e636c4141825902de370c81b87e10cda3f346d586630c5e01b401d8db50952076a07ac2d50e1d03961fe85c10166102c07380f11a3a038c6d68db104b2004c06d8dbd032603d46d780e5206e427c167931e81eb102c05980e701e236f41fe85c11a3a038c6d68db104b202ec07a85210a6a36dc1cd8e2f07e20cdc6dc856f219903d62d98f610ab9038e6d882591b5205bc05d8dc30a6e43ec2d78dab0ac219cc79b88b10e464ca2059cdb10b820ff406d80e31b7a03d408080d1012236bc07d8dad0a6e16cc2d78f61016504066de805d00be018c68e818f02ca36dc1cd875a81f709346de80f50b820ff40728667206e148416882d50b6616bc6d98da51ec202cc84940e5849a0a0c6e180e481eb370c13f82a705420a946d98daf1b5a0b44126903701cb3fdc7e686890c5e0acc1378dab20ca34740ba807507420e6c6da8db706823542071c5c107fa038a070c70b1a3901ce2e083fd01ee0384290863f0a6e14d468e8dad1b6e10c4219930f04a20e6c0ba80731b6a0f646dc83f10692199c39b8dae80e700ec19d80db02ea094470880731b4a18bc02f86b3010a019c1c140e187fa03dc2e080e101c7139c21940e187fa17047a880e100ba017c0308d1d1b4a063c0b28dad05aa35343aa40e187fa17047a88f612166036c04280b3a5da155a054c297047a0b7c6d28163015236dc11f852101b614dc6df871b1bf2036438640a9852e27ca052d0dd1b4d016619f83f30d660e0c2918dad0a42016c3558ffd0116004c06d80591b5e1c842b184a1014a36c414b823f03de098c18580a79f46369a052cdc30dd607040df8da5034a369a02cc33f07e61acc3668382802b347405480af0162016403380db002a021614d904280cf004c01480190056024c6dc83f11b6e14d40fe405980c24c7200acda91a3a36c400a83e901b6034402c8dad00ce22c468e815d015202c40eb8dab0a6e4b0479b900080cf36a468e80591b5a0fa406d80150c3e136c06d90c90a6e41b202cc0a9015e02c43374015854a0a9c6d688271b65004e06d8027004200bc02c8da5071236dc0598da70222044c00983e907ea0fc41f68dbf1b7236ec25583cb078615ac2ef86191e9a13646d484e7239a36f4152829b054e05846d68db11b66037c4138d1c802702cc6d380591b4a029c07d8021004e036c009801500ce36fc080840901a202146dd80e720a603c46d48db11a3a05744364085802a019c6df8101021e004c02c8da5014e03ec0428da9037203d2042c085002a019c6df8101021e004c08a8dad071236dc02c8da500ae029c0108027028248dc97f8d1d1b6240e405286bb0d7a3efc31c8319026a01d2052c3891b6e4bfc0338dbf010a050468e80591b4a029c02b8013002a043c080903907021a1c6dc408580ce36fc08a8dad0042009c0428da9028248dc68e824f1b61021600a80671b7e04040878013071236dc02c8da5014e03ec00d81b900220c6c58a4067802a043c00980b31b4e0e246db80591b4a029c07d801b0042009c06d80671b62414c6dd80851b5206e40088d1d262a03bc20080791b72055c0458b14810b00540338db1002601646d281151b5a043c05383891b6e148c3e1930080cf0e246db81151b5a148c00a810f002601646d280a70042009c97d80e3037236a40a090bb1a3a49c46dd4015802604546d683891b6e01646d280a7002a02140338dbf0a461f0c6d98299053e36c46d792fb083a199c6dd86710d7a43dc6e48db91e9636d2042c0cf002604546d683891b6e01646d280fb014a03746e18dbb1b6214cc14d8295028a36fc6d786550a460382033c013022a36b402c8da5014e03ec15382a11b6636bc0e082d72079005600981151b5a02cc6d380591b4a029c07d84ab1b72022c00a80671b7e0a9c6d981c12051019e00a80b31b4e12ac6dc84a1002604546d683891b6e01646d280a70a461f0c8198db30ac60a7c6d74015819e004c02c8da501f6029406e8dc31b7636c4299829b052a05146df8daf0c9e1b1418e4013822a36b41c48db700b2369406d84611b7a004c06e8dc3021e36ec6d880cf09ce14cc14d829509aa36fc6d78523103e1dbc18e4013871236dc02c8da508c236f408a8dad014e00840138013037207046d48db30282065468e8dbf002a42ec6dd92ff04a20c1a00ac0cf064a3b62009c0591b4a04546d682d5002636cc1c48db700b236942308dbd014e03ec1c280851b7e04040ca88351fa9004e1c48db700b2369408a8dad00ae029c07d82d7070a02146df81011fd619047ea86331fee055c009837d06fe0054072817d0a8636aa00ac157022a36b402c8da500ae03ec00d8225002a019c0cd401380b2369405380fb1faa))) (q (q (ReplayFast.packedGroup 6 0x36c409a86671f9a18bc0c4807d1b7602cc03180571a3a036c1d483eb0f8e36cc14c80d10f9214bc29a857b1b7e158c3e541899b621014059417380fa36ec6d880b300c6015c68e80db1fb2066c6e083ff0b6e36d46dc803b073e210206ec07d1b7636c40598063026a015c68e80db01ba18bc7e681f310f236bc6df84071fb1037602b8d1d01ba004c06d901702ae058c0a2407d9b62036c05983f902e601f46d64173852e14f43f4407d8b8e01f2059c0b30b8e05cc6d6807d857a0a546d782991b66015c68e801301b60674128807c82e702cc0398dbf02e6015c06d8061052e1fa43f290311fb220e404780931b5e369c6dc856310760c2c6d982df0666062c409877082170f6421840b382e636dc09a80db1b7606246dc80b31b5e02447ec90311b5a017c6d280571a3a409435e8639073203740858629051e36cc19987cd1d61042e0dc81c1021502ce12d81891b7236dc02b8d1d1b760e640b980db036a36b469780b3206215ec95a8dbe836b04d402b8d1d204a1aec7df82510ccd06266dd817301b6024c8188dad1b6e04d40c48dbf0536034401187f907da015c68e839901ba0a2482c41a58d463fdc40f419b852a0af20c4c0571a3a0a4412880571a3a03748c1417d80ae38da0b9c0cf00ae34740b982bd04ae09446d58dad0432153c2e64173826a36dc02b8d1d02e636ec06e839902fa100c6dc90250d7a18e403a8335209d05f67b883e91b6e04d402b8d1d02e636ec1cc80dd05de188c6df88711b5a409435b86bd11521b3c31c85b702ca106c01a8039260e43920b9c0cf202505961cc9302829b102c1cf83d510820cf4981857f0c5e1aac1d74145829e36920a0d3211b5104fe2b1840b07e600ec1cf83d5067a0d7c75b850d20d104d609a8dad0a4205042e182b91b7e148c6db80db080a04fa0a0c1351b5a148484582bd1b7e033c14c82950a4636bc6db84d71b6a15742ac838f0dc63e3432583391b7205046dd83e51dd505061f980571a3a03741cf8c951d6d04fe03180d100560e3a09ac297026a404c6dd41358a4244046d780db211636fc14b87e9026a36dc02b8d1d1a5e0e6420085791b72158c02b8d1d0b9a36ac12b8ac2826b0a5c08740fd82ae053206fcf9d047d03669918db280fb415c6d3405b9f6e36fa02bc0df01b236fc02b8db7036a354202bc1411b52016c6d2815f01be36ec0a08da9075a36e4009817d028236a402d8da501be36ec06e807d1b624c141f681b900ae3fac35b813501fa237c0a28ffb1b5a091c6d540fd80fa36c4982805b1b4a015c0a08da90372037c6dd80dd07da3fac7ee86eb0cbe03646df83ad1b72100c06d924d09be135426d84ab0c3e03f47678db2826b037c6dd80dd07da016c6d28057028236a40dc807d1b624c14375865f0c8e1a3406c8dbf075a36e42018d7f00ba004c06d83911b6a0d0c41e924d09be105426a84db056e129c30c8253247e36aa06cc07d1b624c1406f8dbb01ba05046d4805b1b4a06e402b83ef0b7204fc6db80d91b7a05848478461240503666db80df1b7603646d692fb022a04d203ec1411b5235fc06f8dbb01ba016c6d281b900ae03bc03e8dbf07de3d547a9808102be36ac00f818d02ca36dc98c8dad05aa0a447608df682cb037c6dd805b1b4a0dec06c86b90d9501f606f8dbb028236a406d807d02ca36dc1d68db881bf016c6d281411b52057c06f416588060a6c98a405b8026036c0aa814f083236ec0a0813f1b6e36a41d68db902ca016c6d881891b5a42b46da80ef0126037433581cd0802069475c931504fe43120b2cda9036e1b0a02dc05b027e36da02dc01301b6016c1cb81731b79016e02d81411b52004c271914080b705046d483ad1b72004c02d8db500ba011470681ef260a102c06d819b1fee05540a782cf030205947e98dac8337037400980db0cc24a8c0ee405b8026036c02d81738302053a02dc391028236a41d68db907da016c98280dd1b7a138c0b9819b03ba36b433086650cbe093497c868d0dd649f415b8dbf011214842db8e22833705046d48dbd09c60eb46dc8391081605960a0809300ba004c0b282531b5607dc7f08043006602ec03f834f249e16b40c6416589de2af206cc1411b520eb46dc837b02ca06046d280d90d6e066c6d881cb1b6a069429090cb038e04d20e5c05d002601148558e0d017a07dc0e58134834b0fb41c886e083370fb485680ef1eaa44f46da8dab059e0e4419d86b9045e0e0a06cc165030236940a08da9075a36e4049805b01b603640cd8db1262a03bc7aa913d219636ac29084e1095a36ca0cdc1411b5206046d281b907da016c06e8013050e3fac0bec08710e505960a08da9075a36e41f68897010220f403f81451b6202ec05e8db5003a007c35d86b7050e16e41c8823f0dce1b3c81f85211de504d66db81651b5a4bd42918dab026a21e20b2c1411b520eb46dc80930b720a1c2be805d07da016c06e840b01b63be4344868d0d6e05140c08da50372191c91d87ce828b0fb4040883d00fe02ec6da801d07220cec11f8521070504566db8dad022a36ac0f884091b7e21c409acff70d123be208ad2f5208d043e70c89f281b30374151829d054a36cc6d78dbf03820224421406781b20b3c02a801301b6043c6d8829705161c6c0338dbf1b760fb41f58db71b721524371411384ae36ac29b85cc80cf) (ReplayFast.packedGroup 6 0x15c68e80550376016c6d6828f0fc236ac03385210a4636fc2e180731b6a412c3888db90c66384c20640738a3a1562033c00d01a6015c68e828f0fc236ac0798da9037601546fc8db51b8206946d7405b801a03cc6d481bb00b236dc02b8d1d01ee36ec1cc801301b605540a7854102ae034c02a81010a4237e497e8db51b724c2434286331b7e4c2c42140598026036c0aa814f0a82055c00680bd00ae347402c80e120ce016c07c904b2619016e00980db029e055c0aa800d01a602f405b80571a3a03dc7148db11e9238b481a82850a06180406c8dac80b3004c06d814f001a015c02c80e70325016600980db029e003402b805b00b236c202dc0570816004c06d814f001a0aac0f280f880b303cc0c9400d80b236dc20280591b6e015c68e800d1b5a016c0338da5038236cc06d806321ae36bc06e862f1f9a427a033c0731b76019c02c8db700c601f40068dad0506015c68e824f0026036c0aa82cf01ba18bc7e69037045608c46d780050a42024437184d701a236e46da82a1029a36fa06ec0731b7601646db80571a3a01f40068dad049e029c09d405b80e636ec03380591b6e018c03e800d1b5a0a0c02b8d1d049e370c06d805b1b5e03746da803b073e029c321862f0116002c7e68db904560ffc86b82d11b65037602c8db7068201646db838700b219e202dc0731b76019c02c8db700fa00346d6828300ae34741278dc300aa02243f18feb0a4218cc0538db50682425c02d40a780760e7c981407380e601646db810f01ba36e46df80591b6e0fe406d806301fa042c86b8daf0ac600346d681f500ce01f414180571a3a093c00986670cd219c47eb86c50d52098c2c485b708620f341d884a10332029a07ec0dd1b72022c02c8db707f2019c031807d001a36b414180571a3a093c6e180db022a1f8c07e8538822b01646db810f8a4238b207ec06700fa00346d6828300ae34741278dc300aa004c06d87350e66001416782d71f6a03f46d2410b9b660fe406d81bb1b5241bc7af84eb1b9e136a06ec0591f9d019e8208dbf00b236dc29a90ee80b3004c06d8059015e019c0a7854102a9016600980db00b20b3c06e81551b49037602c800d0945016606e80591b76015c68e807d1b8600346d68283049e02cc0398dbf11120e546da82310ce21aa40878115115e36e41fb908102161584848411582ae004c06d81370289043e0068dad00b236ec05980571a3a01f41278283046219c435480dd1b8601cc6df8889072a36d41cd8dbd0fc236ac2548da907f63d7c76c85b70c1a162a070c17f029d03760068dad00b236ec059807d0506015c68e824f1b86004c06d806702aa053c167815725bd02ce291807180e636fa033c07d001a36b402b80e080b30dec03e800d1b5a0a0c02b8d1d049e370c06d9271022a0e641f68dbf00b236bc04882a101a2017c6d280670e8a01543758feb0c8640e43178ff7000a01d409c822a80cf07040388db280b300346d680571a3a01f4127828307da370c1cc88890a4249c46df837b022a004c0fa80591b660a9c03380711b4a424c04780931b4e36e40db833f1b52187c8698f1d01ea158433b86c704c606641d94071854e036c0de8da7011e04840684067801a36b40fa808907da015c68e839900fa0a0c1278dc300aa004c06d86eb1fd640e43178ff700ea08ac0ab8139028901660068dad03ea02241f680571a3a0e6403e8283049e370c02a801301b601643758feb0c5e3fdc03a822b02ae0b5c0a2405980ae34741cc807d001a36b4141824f1b86004c06d81c11b4a01641158fcd0c5e4a8c03a4059801a0b446d6400d80ae347403e8dc3001a09fc1528dbf053a36bc02c8dbb016636dc1cc80671b5641f46da803b04b2015c0388d1c816701646dd800d053a36bc1528dbf019e01f46e180571a3a494429e8db50dc604fc6dc407182ca18dc3468ef880cf00e412a826f1fc601c202cc059200a36da02cc00d053a36bc04482a31b660a946df827f00fa370c02b8d1d00aa0fd402c80671b7242041a183d91e9615843bd83730efe01443238dab0cf60982033c00d053a36bc1528dbf0ac6016403e8dc3055602cc83e867280b300341528dbf054636cc13f807d1b86015c68e8db500760e540338db900b218bc12c807080cf015c68e8db5072a0374006829d1b5e01f40338e81265e36aa033c0571a3a36d41ca803b001a0a946df83f5053a36bc04482a31b6609fc03e80671b5209646e180571a3a190c3bf8e931e99037600682a51b7e0fd414e80cf00fa370c02b8d1d0a4214c411b80dd1b72043c6da803b06760e54059903a821f042c707908081bb36fc6d780571a3a0ea42b1857b01662b0c1ca8db524de36ac1378a708167015c12c8d1c801b018403e80571a3a036c0068dbb1fbe36e412c800d1b76018406d83a907f61e2c0688daf00e636fc2b180730aee1f2a006c07d00ae34740598db701ba148429b8dbf001a096402b8d1d02ca00d401d8039260e36d2006c0571a3a18bc359800c81bb02cc6db807d0556015c68e80db21f636ac01c825502ca18dc34682b5208e1fa2059c53d20dd01f66d880b300fa36b414b853d021d01f602b8d1d04a201f46dd8db10166018c09a80571a3a036c06e8dab02e636bc3338fcd0c5e06240cd8db90126034414d82991b7e36cc1f787c6833703746d581731b5e)) (q (ReplayFast.packedGroup 6 0x3a485e83e3098632ba044c5e70bca33aa043c4c113f901f62f385e50b3a33aa03ac02f003e049a039c073023604744e74073945604645d9407195e20bfc5e2406f80de389c0b58d5480df056c0b18d4280db0c0448f40698306136a033c5d50bba0baa032cd61073e367a02dc837068e15ca02cce991045015e21f85e30d42117423483530fb901561608213061e097c74e81ab059900ee2bf85ba806b097c95e4015877a15e2009c09d017603ac7be826880234bc42609132801f3c148a5400d87be3f241f2400b8bb6174c17440098afe13dc33e40079132059c0ba816c800b16ac2d984030af1000e1dc90b88003000c16780051b5a002c6d28001001a001c7b78dab1f72408a003c05700120004003800c8007015c0048001001a000c003cdb101f20a1c0384003800a36b4000800b1b4a003405b80b500ae34740098101000e36cc0018daf1f720a346d58dbf1ede07dc2a382d9001d000e0038db3000a36b4001800b1b4a015c68e80091b52057400680d3002607fc86e8da7203600d401c82171b55001e00680f71b7600146d680030016369402b8d1d001236a40ae8001016202b40698293000e36fc036862f11261b52002c00100260a3c6d980a50016369416a8001051236bc006800300ae34740048da902ba034c80d803b007236d46e08daa8007015c68e853f0002015c68e80031b660a141498db1022636fa001c0010162015c68e800500063d8a004c0010162003402b8d1d01e636c414182851b5a36cc004800504aa000c6d54009800200340798db1050a36cc1408daf050e36fc1418dad015a015c68e80091b6e0044317814301f606546de4011801a039c02b8d1d01e636c40048db70732002c6d280d3062d002600082851b660a046d782871b7e0a0c6d6800d017a15247958f408003002c6d2800d01a6015c68e8001015e002400a80e68013000402b8055001a03e40048db900223f3a004c00b1b4a015c1f9800880ab0004057800b1b4a003406980571a3a03dc6dd8015a63a00446db83ef1b7e1524837401180163694006805707da0fd46dd80e7001300546df4003801a02ec0fb823f0c0202dc05a80571a3a004c16c887f04b236d40548db08003003405b80b500ae34740098009000236b4001800505b20b8412c82571b6236ac0fb800f80de02a46da40058016369400680d30176015c68e823d04863ebc6d582551b6203dc079853d1b7636a46db80650021000e0058da500ae34740b18003001636940de8da70012004c86e4003801200046d680050016369400680d300ae347402a8fb5000600e47ea8dab059e0222002c013010e0292000c0571a3a002c6d281630012000402c862e800305f400680d300ae3474036800f0002001202cc64d00163694009906b0149003e006800b1b4a06e46d480e701a6015c68e871100ea36d497f90731b6d00160078db102fa002c6d2800d01a602f402b8d1d00aa1bac7f58fb50fee18bc7fb800500ea08b41be85210a09003e0058da5001a034c02b8d1d01e636a40dc866e8013002c6d2800d01a602f402b8d1d00aa36cc0e080091b6203dc0798dbb1b52057402c8dad05ae1f840078daa80b300246d880671b66015c68e8f6f1b5600e40068101001636940798da902ba03dc6dd81c101a601547d6927f040236bc29d86a30c66195a004c06700ae34740048255049e029c6d581f71b59002600680d300ae347402a800b1b4a36cc0e080091fd63fdc7ee86eb0c5e019c05e80731b6a01f46d682d70ed21ccc18c80590a4201a40b2805a80fb019c02b8d1d00fa00e46d5808983ee003405d823c80fb002c6d28db30382015c68e8055001a034c004865080e7015c68e803b00f900260338db30016369400680b700ae34740098089011600040048daf1b7201cc6d581f924ae36d4053807d0c5e19340b18ece814f003405d80571a3a093c11e8dac80fb003406980571a3a004c06d80a700da039c0a040739b66015c68e800b1b4a058c02b8d1d0012002c6d281c1001a034c169807280cf019c6d94073827a3f1c94b406780ce021c6d3801301b6067202cc00b1b4a003402b8d1d0026036c073805880cf002c6d281c100ae347416780670c4e36c2037c1f710fd019e00680d300ae347402a800b1b4a07047f58fdd059e004c06d80f300b336a47e88fc4801f01643758feb1faa18bc7fb8003001e1c4403782331b6a0e64290805b89ae36da02cc00d01ee36ec0058da501a6015c68e8089001236bc09e8dc11eda36d431a87108017003406980bb016e02d402b8d1d0026036c0aa814f02ae150402c8db700b636c40058dad05be0b9416e8db300ce36ac0fb887f1b6a37e429090fa80cf055c02b87231a39002e02d8db100b236dc00980db02aa053c2a08157059e003406980bd00ae347402a824f0506019c29180b31b7e36ec07c839903ce038403a80f50c5e3f3411584db0016187c7f58db3037e3f12033c05b1b620a0c02b8d1d049e01646db801301b605540a7854102ae0b3c00680d31bf2222411892df1b6a0e647e680ab01ce18bc4468da880b701646db801301b605540a7854102ae0b3c00680d300ae347407b8dbb0732016c6d982df1b5a094403a862f1f9a398400680bd0176148c6df861f262d016e00680f31b5203dc6dd80591b6e004c06d8155029e15040ab82cf01a6) (ReplayFast.packedGroup 6 0xc14223846303d2017c02e8161109e062a231c46305f611dc18087f288ef0c047818d4d0622203c23f873888c700dc0b8844786021d42222c32f1e05008e00b8023042d106e20d8251113d0186031806100ba21846ec8d85048e35b2221c49902c105c624a816180be01740f48190815302a46c4817102c23a341238d4a883b092c747441b80ba227c1248419849a35a2206c2551af9100e17b89bc80ab1bb437b869b0d061a5c02a43a789e60e9a1bcc3790ac90ffe5128cd5098229121fcc9ab097a2ca21fbcb4f25c906ae1fb8de8834f069c0d581a91c99069e00081a71be90fde6f381af034e374a1fac68324490fce1808aec8283179c0a043f18bbe0fbe22384450065042e412810b1b9a0f5c75543ed839213ba1f5cde31c7a147a1d3c6f30d7e1bfc28983a7049614a21f4c5fb02510f4e21585c887770df43af43b39d6a088417442998532286425e8cbc8763024474f43afa27e2a441d6c20f04222cca1cec4c312a50e264818907120223f479888f8870b2ccc5968b2f16463cc45934383a22a130425f8a1a870301cc468811f123d0dfe7318e670b7239921bdce2b00010dce91b862086bf03dc219435b891e324423b894e86ab123c4bb8c85091a33ca0cfc19f1b42116a1a7c3e3114e0f7a1a6c0751d5d0d2e2e1877a869312cc5204347868a13cc7e143418682286a1a2c4f30fb10d0625a8a40867f0ef485c410f821e153219ed2c50bb2438a19cc4b7179d0c7625889148637073c0d0431996ca0c5e25b89b8862b0e841c98d40861f12dc541430d91aa25c45178119176d0c2e48884c111710c1e25b89d085df25bc26088d285cb22e425b891485c3168485c42a99d020aa2151c0670546082216ccb5b13aa047c5fe42d79ef638f2166c4b71a090ade25b8bd2856b45c45ef429d98da12f44fa42998976130c525429599be28ba149c4c122550a464108f8703390a3e831883d25020f9a146c51f01ca49b2145c3131f210a262618a36850f048c0928032833717ac0cd428587764bca141c1e925250a0606591ac836b03dc0da407d89be01f2138c60504e109fe16391f684e3178c63f426382ea4782130c2f723bd0916162916c846f0d041a5845c84673dac6ba83e2846301347c9422f852e43c2116c1270256013c443422b83be0cda112c04b06860f741b942098baa3882032c0651ac20e6c1cb83931b2d0196032820907420e746ce42099e4e0e8c6c9406580ca3ca2100d1bb1e6907fe2ca8e9283af10dc7c0806680d3072403441bf837e2f620e0c239041106fe0df89cd03822fc4305849303ad06fe0e08bf1037e2fbc2f085fb0bee17e45b68bf317822fa485085830e7e1bf45c7837d0a562a2a0fec583213242820f7c49308b507360a790b502a9071e948907708b507060e0891d060a2a2a0e0c1ef03d212540e0819103a6273427781c7096e2f320e0c1c1024a12547a784ee838312540e68bf3037e2fbc40388090d42117c22d8193031a2f041a28443008a074c948803309ba3e84204915f17d2160c0e08d9a83eb1d5c30341cd898e07320f9c4f921c507c603a837283df2ec426089cc83bb012c82f41db866a17220ebc4c11761072e2208075238d071e44386a1087e420495341bf837e10945d084c3139906fe0e381bf099207320e3c4c5039906fe0df85c9100e20247c241bf978215f40e38bf10396366c0df8bf2839b2f3425b89cc8397071c0e08bf0837f201c40484c7099a165486d8bcd17822fa421e81bf03d613ba0dfc1c717e211a40df917d171d071e2a98bc1038e124c5d88439171e11a45f48f970db61bbc2aa8be109e621720e3cb8f038e15545f041c78aa62fa45e0837d20de071c5d0842509de07a4545891d08f601ac69b8d9e838f154c5f4837d09e617c41ab87d90dda1bd437c86c10a522a2c1138b6d216a247423d9220838311e45c741bf9d2e2f02032c0651e5d06f62ee82c5033a48a20ddc37500960f8a0dcc5110d2a059a0dbc1b71a2e161468d41b78b02160c68a41b587fa3fb20d2c1110385066e27b85850a4d06662ce90b8832b13cc85092610f6506262bc8573054216ca0bed1250b7505d60ba847912c105d60ba847d091231da0bac94308de25120b9c48312e631ec4b2847b1995044e0898dc51b8d05b68608de282cf0b04166416585d60bb415180de82bb0a8c122414d8b0604f20a2c4bd1361050e10986ef0d22173c288414188ea3d0a09fc63b062a190209ec7190c2904ee21f83bd25961172009c4fb002a03943ca81f90092004a09bc53724e504d62f886d90df21eda090c5f108c614a208acd9707a63652085c8251d4103f607e810b15a5044e04a8dc51d1209d474a410fa1460e1a085c5cb01fa0d5455f410184ea09c476f40fd86b6172a07dcdd701f6046c08f891a81f725a408c8bae81eb16048dc40e78b1e3a4a070cd3b1a7a09bc69c40dd87ee0f0a06dc25f2325036623c837d226e3e6a059c5670d3e0c32058c54d015f15f46cd40ad8bfa17dc2ad40ab8a120052054c0a90156357c1258eca815709541238d5c81533b1c6ad824f1d89029e20985ba814b163c310408b8b2641ea044c36908b901f6044807d0bce17a42f08621064630d203ec07d0113178c2f38cee80fb022403e808b0bce33a2045c5a70b52179c2f48c3510f621f419184cd01a207ac19b8a3101ee))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbdc54a46b7898227a235ac4c1097e2862359c4c10972267a357c4c10972293a355c4c122711aa626089c88d4f30a426089e28d4b0c045c54293852644c44e046a38bb60592194c3290b3620c2343c3650d0d1a7e23f86848d372b2c26189988d2b12fc4cb468b819602e415e46738ba6176c2ec81650206053c06581d10ce51a2657f84b915c91a1e27c836d0ca11a1614392388cfb12dc2618cb08cf707840c546798856108c849467785ce19d688091e70ae919ce27f823f001519c6190864c8cdf0c045f6466d89722ada335c4ff050d1086214842101a119a64658957012e23fa333c4bf1429199611686a08cc712f4501466195120c0c47640df80ce037a32fc4010cad19765ea830115f506361038576808306340c880411e9d10be2178ff901ee0cda32dc495200519660c590ab08b9195e21f92ca847702e48d7414b8c020ba4175823b02961faa01bc6050cae0c1401b88ea8caf4b8448c4655887e177a329c239259d194623f85328c9f2c2c1808be68c9b05241734649800238ac721464788f2124447243618c8e116c22c8361050d191e220847f050e0da422f464389b6073c2574641898612d4510463f83c2064231dd2bf08b518de2048e928b530b1c91545a78b52169c06845dd828e00ca2dcc11702cd164e26b85de8adf26bc2618b4485070a0c2c989fc833f15bc17b85710ade0bdc17e85dd137a24340cf85b88bbb0bdc5c184c1137915be2c489d70c6e17740cf856e8c73275c31bc4c1181118460f490d48acb097c308440386263cf47c8419f887e07a424a819f09de12bc40b83bd221d03d612f80f4879f16042b242918982275a08ac59f0b420342043c087080604542fb924b0a8e0f3c0738f9506463a4c8d48dcf1ace166c2e185c1066e07247b284a3087e0a44257834d050a0f9c1b484d701be44ea1a6c34d23490f3e08a808724960f3a31ac0a5064a0c9c2c786290a730cbc29c4633a1fa09b2317cabd097a2652314c2bb1f1d189e25e8a008c47133c26886158906148a2e5c4bd141115c64de84bd1711113e24f86a08807021c08a924b0ae212f425b84031292131c4a344038ae212f4227840305ea2e222b8c44f010e045492589bd05ea22fa227c087022a492c22785cb0ae21624749857d0c2a12f45c48949168e04640a187150b7a0ac455e4615937a22fc17f89948ae3124c2638f950ae1113e04381152496324c503894d182a2e4408c8e9318ca2d2410981b909ea13cc64d859d192d100e0438547022b113c2018115097a324417b8b88822b113c20184b70c2a12dc26381148807100c504444f8b96021c2278623097a11146484623889e206450489bd13fe26bc258821313fa27ec2f384750282181c502872902761bbc1a98608889f188c26684c7089e12dc6458b87109a0c0c4a3849503d21864277444f8c46131c266832314121e1c4de89fb13fa12d421e89f7135e27bc10982c1089e0c0c50188bf247a12540f484e109dd188e2c484c70ae118661918e93010a0cda30ac4c7191517765ae83031249175e75d86208b9f1bb438091b88b97280425e84b7191a131c64445b9896e2e1a2d6c5dd259d164e25a89f68b170084173458993ae12f4607457b811200ca2b8c9d70adf12dc606452d8a6e14b4967456d838a054a2b5d1010af10f3e2b58563079d0dce19983728ad729ec46f83d785ea2a521e7c90d05e6249200bc0170f760f3c1eb8d2c8ac70bfc17c8b5c8a970c8c04185208a8b151453d454988fa31c22a3c4931ec115161098a6285db135c1764543991e11d4641410f8bb2177408745418996120a29fc1eb01a114f607480a0876312c45c34007800e0ec21f8c00707e10fbe00383ee8463001c1184373800e0dca117c007045d0a1e0038286837b001c0de408b800e022a042c007010914ee0038d348a73001c6cc4533800e47ea297c0070dc914ae00392d88a47001c3574521800e48d2282c0072475140e00390da89c7001c70644e1800e473226bc00723d512b60038ea68953001c86b44a3800e430a250c0072191122600390708907001c7c240d1800e0342019c007006511fe0038f3888ef1c0c37d44639c3645a4050444f89e617c48e84447889e050a043c0870887111c2214449a40e2e0a223c4c1097227fa222d19f1711110e63d84bd13f1021e26380868837130450143f589de07a4131435d803e3da21adc50124610d561aa8dea810f021c63c84b713f1021e259808686ab0fd437b433b805a1122141c4c3096e31ca0ddc36d102211720b8c0a30eb201240724161800e151208ac2f7170d031e1ad8354816f06ec7be406386c21162030c60721b220aa01bcb0906062a1a012c0f72061008e081814e804347d40a74017822a34aa003c037000e008400b8443004a124c0b084e709d204b43e680230e8e018a012c037000e110c7ca87ae8047008c00380c7016e009400b83750aa215543b1874b057a01820b0c037000e124c0b0406f882a01ba0b0c84709821e12062c3951e15017e27b8fba80bb0cec1ae400782c2001c01b80c50fa60174141805e818b001c01b8021002e05c4093405f8f560c0c3a54007a486001c062816118e9001e20d816100be017422280070e95111624e841b80be01740f4818a80c7018c02e881b1cee39cc1ca8d4282c30584405802305e6106c222882882c3) (ReplayFast.packedGroup 6 0x168c13383c30af1011e87c80471f9202741ef80bd21e5240e8b0864194221902480d29f0ae521a680e886891630064458488188f2122c44048fd899a140a47cc09d01d20f5246ac08b0ae923160bf82e69183011c1f348b180560dd4917464da3a61374244864c854f366c37d429f854e0a7c2ba41618ff60582357c4f1111d149e2798526852b1abc14a48af9ed60d6a1ead1ed07a505860b0865482b3338c2608a5282170f5400b8159021522a6371901f0ae5141e20484dc859b0b3452e438f9312262c2c0898c80631b8c1c780310a0d229e8f78e1c8e5b01ec39648a18a020b847bc8578913f4a5426e489983a641da449c0f901a11cb639684ee8f1333943c48c688b6702ec05e85b28a0f141c27143498692334c25b8a2c87df0f041f79160911f15e41508572911b234c25e897e911312e446148859e4a36441cc8f22910712dc65b438f871e425c37180cf0319138e8f9857280b7138c8f9805a90f700bc43d487f8a6e15d23b2c76519c121f6133800490f70f048b047479932130425988c685331d1c14c915723ae330243cc41510b1139620a84e490e70d5c1ac8ca290e314742ad486d90ae0d7a42cc85904ae094476d485d8c62094438548599ade09246bd4857819e02f415e424b849618c242acaf7096e269a1d5c3ab162d213624485c883531d7c31883951bb6000442681a91c69213e3719097106d0f561ea8e7d1ce1213672483951c95212e7568ea51aad19ce27c8672908f16341ad484391f2130c45b424b8356092c38548419ed643bc41b483ba4fe04dc3bd448d94ae12dc68140c7891a031a41cc0b501820af21c8c0c5049a0e7c6c28d870722360a40dc39f1035202e41183368c8f191c405448d891e123241ac0e509c6192a002c0050ae920c67b58535106d03ce0799216905b22d426088e285430a8413345778aea15dc0498160881b10346c58d71049e3ba2206ceff081a3b72415cd711de20e6477742739056092c69882731b0120ae76e8e0504e63bda414c98f0982299a3efc1eb0a051e1e42a8845105a1f7c3c388571099209e4138d7b072e35e2413c39b07463c3240ccd7d1e1e0e6478840c5818a2062412ca5709823392411c0bb019607b240fc25904ae0944768481b9ada35bc1c88d6a903320646bd437986f237aa40ccd77072235e21cfc251018b03141cf83991e1103160628f0c901f347c0af8d22901723cc23d8af08f3b03dc830448d8f3a123423989768f3b25fc23d8cf287572b541d58af68f13097c5a6434989820d223b2c4c114a11d7614d85ae8797212c3b284790eb901f6141807d0f1219f43c883cb226a12dc50e4791995e12dc50740eb81d621423c4c4b50986290c5189135147519f633e8a148e471e243c84289897612d414443cb997231cc89a8cb081d70d9c77090f90092027405e80eb07963dfa320c6410e462832365c6cb09861e7203ec5e700fa12dc404c4b5141d0ade15b89d2900f201c4e284b31381201e26091508ff3274c2608bb68fef267425989988fe710fc3d98343095d1f9656884c3133d1f8e4cf84b715e91f8614284d681b3179c06c47d9810e2e523e9cc33098227b23e7c9e1096e310a3e6c85b10a2438c09181250a5d1dfe3bf84b9098229223dbc1170f6d1f2e27b858523611cde27c87368f8f1fec42c47c399f612dc52244858f86121423c8ba68f872e142378b828f7f122c23c8cf08f77287c513837d13f10ce619c89ce8f6f0d4c87440d989ee0362383c3130e0d1ece21f91ce8f5f130c45d47ab897a13044b2477992aa11e44a04381918a11e445f4073870201cc4b6403b882a00ea1e8c77907a200ea399c4c10e651b26364928683fb17ac0fe4407884a0f9a0dec2c70379038e20380e28f4f48146d1405f8be2017a3cec4b717351e3e2ea810e8f17121423c8c228f0b256c26188ce8e971d2c50b465f8cae197c1e2477f99b212f451447678e9212dc3b34771896212f451c476f8ede130425989de8edf309425b89da8ed31e3c25b887c8ec7278c25b8c448eb726b425e8b388eaf313c25e89e68eab279c2608c2c8ea32cdc26089ac8e9712dc2618cb28e8f45d465d473585f61cd23a2c9670982232a39bc5fd07e11cd68828b6e83a3075445041919c3a07440c84733897e2302391c4b719411b9637284b90982291a372ccd7097a289a333c6e5110a199a390c721224e2702390c4c122511c463888a29097e285a388c4c10986329a35ac6b50e211c7e0f481928e37292c25b8cfc8e331c6451584bd19b51c6625c84c114951c4665484c314551c3e1fe85b08e1b025c0cb8dde8e171e746ea87a71d651b862f286e08dcb221451346c18dca12f436046fb8df628bc25f8a1c8df713042618cac8dd724a426088ba8d571aac61384bd13b51b9e25e84bb132d1b964ec84bb13c11a6e34d86e50dce0bdc4e046e789860bdc5cb46e5898212fc17b89be8d371a6c60d84c313b51a6e26084bf13b11a5634d84c10d291ace3598c7515b91b862f385e918751b6e26189588dab13044f246d1897a282a367c6cf143212d451f46cf898612dc65a4035837e2cbc5be803517ed1b3612f80971c111b2e4df84b513891b2626184b718391b0e36182f705fa2362363c489066d1b164c984c3152d1b0e53b830311b51b062618c1e8d7f2a7c35ec4bd13251aee24a86108d73)) (q (ReplayFast.packedGroup 6 0x118c079807da1ea129439786ff0d9601f480540f38cfa1fec966914d2032131407940d580a602c40bc926501aa13f419185ff1d2618dc2eb8867066e0a947b2800b05d2320428f81bb037913f6058817900a60f24248d26503d2125432d83fb05e2280c1fed277110d03560bc83fd0646148c433802901a90ff6058817b02f2499402982f10793455418086e6872b136c90f84090b910bc624a865b259a40b2144c49f259905ee810921882cb1e4c69988b68207404417340d5a4ca0ca419186370a4608fc26a8c812459014e509860502f202c4144851f0bb6174c27f826d09fa176428683fd07920594029801b028e040c051807f07161274700916b1cba000473c8e6d1cfe351473a8253072a0352029c3fd0512147c2e985d902f2176c0b280b1079218142ae84ff04da13f417881e924ca219c945831f0646118c1ea849100a605ec4cf44919ea6060400c867920050bc614486050aba05e4058851f0bb613fc2488329064608fc1784491825618142ae851f09fa13fc23183d50102014e029878d00650ff614481790162147c2ed85d30bb249b416dd0b102c90a2692d91a1016205e4302875905120ca41918e93099a09a4433823f093a20f44ad87df11050a2605883d50c8242ac3ac82d7234202c40bc860504da0a2424e8e0122d639b46a282590d290a260f4833703160c7c16d82e3213a0064262909285070a2414141058f4e4662058c0b1020a1b2c18085f2820b03941fe836525da05e41b684d7087e433c27d86050aba041419785c30ae64bac1df82e7046b074c24141058c0a03941fe836525da05e41b684d7087e13ec32a85ff016208d42278127020a46640349262846b13ec30280e507fa0d94976817906da135c21f90cf0aba164432a85ff0162499426d4005846a00121feca13016303940bc83fd01610e061c0849108fa27ea0f0c77909221522058c60502f202c4392846901ca4bb416b89bd03c2011438f826280db01b447843a594aa296c5058a35143a10441be83a4816302c4072817907fb181427d836d25da0d9426b83fd0aba283c30086510caa1f9411c852d0b3e19321fec17109f64bb41fe89bf244e14fc2e189008a7f164407981e30a7d0ff61fe85c30b8e15cc26484010a090ff62c880f303c613ac0f5808b0b9103ce9318337063e0344215865b107a03e2058c3fd02f213ec302872502e20394976856105ae15748d08f7b137a18040f0804510620d6c2be85a10a6e099c2bc8a1901e612ac05889d51352130c56b4a19942e0c4419883211f5206744ea8a751a4a26a4548811f15d12756180824b13a51c960b884fb01ca4bb42a78c9d0cea3dec271834b13aa40840228a17063e0cc47c183210ef61c940684a17866e0b9c0f481e3029d26f627d855d234226f42cf85a11066099c2bc427b850209aa0bcc1790d3509e613c827a94232adc23c8ad8940f12f45eb47358e6a281a507c4cb0332131c41949f9a0b644bc54249758b1e1dea0bcc17912e9117e17d8b5e82f3283c4fc865b092a07a40208fa502f2117a507ca1105f60c141808a0f121128463618a0f892a28160f488a6861f0c3c4c840ef81de02048558f53092a2812506c4cd0a81281e55382f715192816092845e94070cdc0ea84dc8fbf078c3ef4a018b9213bc1f689fd83d6022a4fcc83d1f9645324fbca7d098626424f9cc51091630524f4cbdb09162e423c8c6a1098a221c8c286568e972e342458bd685071e4423c82828d93125433ec0750cbd15fe36482f70d95036614189e90e9619f43c8857f01b127a626184b500c228ec2bf8a3c93cf45e45ef49d98c0a356488149079042466241ad0fd2532485419b43fd898e20d21f7d1c9091646520f0cf7b23420fbc1b8419383c2079c045418f8326063c0e2815483130ef434c81890b660ff41a7483581ca13ec8d08f7b137a16944838267106927568d0805a88c702848f68462939b23bc46b88ed11e2036c46e49c195d213044d449bf8b823d2c41b427984a609e21a5d2150695211e7b58846937b1dec41b8267019e20ca404c66724ba1ad2386c23923fd0de61bc877e83eb07d4404885d0e1a29a2404c809146107d62f381f492b70234206895a8a5f479c19d8f9c8407080c29780c1047d256e70087a89107170c44142f18bfe0bc2251c4e112b6128c27749b1812e349a4d7c59d0ef50bc680882f0935b02e48c4499f881a38043d48a6514ce298c2508e149303269c56a809714e525be4308d79048e3612441c5c101f2140a2e7c5cf1bd5168e2d285a301a117ce4b791bc819317cc11380c91d210c96192923c86830d042618882887710ec50f843d144125d636082fb0dcd20c6418855e92e7263c25e8a6a915f2bec25e89a08fcb22bc41b46e78dce1f9221dc43b087228c2075d0e701d525c6258899c92df12c425d8ace8e1b2bac4cd8aef159a1c3455747f78fee12dc2608ada92d32c0425e89a692cb032c13347c395ce13044d3479b877a1e6a3a4c8130e9a21743a447718ee21f0a4b0c4bd1169232e52b84bd1a191c6e38d84bd096228fa1ddc8cb13020eec4ba495b89c20f8a4acca59097a343a4abc9b7097a2d4a4aad209193d254e434851e9293294425e8d08928f294c2618cc4928b3334671837d18f9250e2ff901105d525066ed8e41000124767a382210c41241e00f801d0b4a) (ReplayFast.packedGroup 6 0x2d844ed83030426050c37581b30fb6219a223c6ef098226e422386088c8316541e3864d13f219044fc84bd221626e2326c425076e400c2be84691b35192632484690e96221c1a986928c931cac50389ca8c830bec17b8635897a2642319c2f70be60a4a312c3bd0d5617ce966850f08d2394214cc2991651177e4dd825f1355175e24e90d48a1f10fc1de813b22c20d4c01686af0a1d0a0e212828321a902de1de80b6876f109426491170c5217241a783b7090516ae3e784bd0b5517163f184bd12e116ae25889de8b3f12f44f2440388062df22cbc1e313f9015602a8dea8b2b0fd4261859505ee442a2cac9b905f62642226c44d0c49162e5ce830115a10fd61fa830105ee2a5a2b9ca81164e3a445df456fa3820c0464341c5838a0f22295cafd06022f5a11ac1430f6e18220e2c07d0c0a157c29582350ade0c8c0e28e928adf14ac11a807d01e607a432d8495084601040a482f1102e13722a4c6cb06020c0c29fc8b5096e239a295c52b09fa0c144fb452d8e420c0c1cec733073a230a23ec30508fa2a02295c301060613fe47084c31169117e5cf84c3139510ee8b1914487eb117c53e4235846a1a6c21d81e9092a196c1fd83f5114d10ee27f843b05ee1ebc49344ff887613f648784c31171124624a88871f4a229a235c2fd060611f45b144418db6233221dc2fd060626e42618b5e87eb03c4218423587ea08d42cb8595078e10ec2e2865b0d3510ee1e381e9066e0754196423588760f1c0f4869b092a196c2118041010608d221dc3c703d20cdc2e4869b092a01040ea81c687fb187c19b43f580fa18142ad43cb849203f21e3cf150d860c1479f438987120e921d9c2f70fa50e962e484eb066d07c622d863b03e211621c4c3d30b92108c2a540c989e603221c2c43f10f5018e220806282970b1c0a54381864643b21a6ce470c690cce0f283368533097c5bd428d857e0b0454940a18eb24b2405090e923a50a264238ea285070cd45004273897a2722136c9ab09862c8a135c60109f24bb40728687058a194a134c3fb113d08be5cc84c31385080e1be8e1683eb177c335845a83c3221c8748287093d0706635848b18c505e65798301178d051e2e985db05d205940a3820282ef21844b78d6c82cb176435141078bae1d7440540d5a01606fa058cd4704d200b48cb407d82f201f401984690162181408380d508d6059431b868b038213520b2c60502f202c4019807d064618dc083846b08d20cdc0e08f6481ab05e403e8e930b86041c019848f0c0a05e40588033020e11ac03e8637243211a429192cd01a9041e0bc803300fa059419184690c0a041c0bb879d07e9041e433810682cb13347498323065205940e2c5c310cd059623483cb0fbe1284277407d816200cc03e816508d20a0c0e0c3fd259905ee1b2845880fb059403e8177806611a40bc817b10721e7442b84ef045e0ccc1738c8108b618ec0bb417b806611a40e24165806605d4509803308d201f40b2854f0f3a400a0b2c809006611a403e85c7200501f6019807d020f0e0426181e0820b078c931407d80fa00cc23480b102f249942488283087e041206cc43f120e195206ac8810f0d01f65098179016200cc234817503d213bc02083fb2162051c501926d07d60a347d2871e806701f42a784f9006602c40bc8605243a036441c80d50d0e1dca06ac0d51425038e08383ea81ab05e4058807d09f2035426384cd03420c9431b8e930066487429e86010a9e181441c879d0a564c540bd812b093a00840b287931a66038c29b88b5117e09cc415417b80fa153c01980d5064a0af40698179099a18dc41c93150a5602c426383c703423a4c191853d059e18140ab87730a6e0b5c173813302b610ec0fa415b835637bc31891870e15035603e80330162153c1558605053203540bc807d09f200cc058921d01b2153c0ad82ab107243d4343817b0d9e1b2c8eb900a82b71e7432d40d5816201f42a7803305561c4435a91d70df501f692d803302f201f42e18e9280fb0f24019832f02f200cc0e080d50162056c03e82b90fe642c4173823f005a13240ce41c5866a4aaa0e0c03301aa0f2432d80f707f6421a06ac03301aa05e4197815b8a3e49e4005410f838a0b9a06ac8091ef6468401980b102f20ae411f832f190249dc48140538d0e035406c403382f2014c30084f901e600cc1918e93066e147c29b836d05ce320413f90d302ee116a019c0530a9e18143b980530162043c079815b06da0d940bc80b109f2180493287c709ae19541d981a101b20a1c019847f2099043e029854f0c0a043c3b9417b8cfa43a2087c17900a603cc058810f02b705e427c80d501b21a1c3fd86cb1c6638fa087d26524ee0bc2079c69506021c8206cc2c5038103563008d4704d63d1c31980cf021d014e02980b102f2181406a80d9064617fc31b8337123a0d340e480f305121352089c2e7058a08fa079c323066e072431b8e930bfe07ac27480f30bae0a94005858a81e70ca447e88a50fd2256a06cc3c9016209c407980d9016203cc02980d504e219f421f87911dc243a41c587b306a61d64858838522c213a4273802d066e05ec136831102261ce41d2838902b6057c32443898986257a1c2c0d500a602c433e927721d105ee2d5856f07120c0c1c240d981b21b3a079c17900a6035405883d502f6))) (q (q (ReplayFast.packedGroup 6 0x346208ac43f2331015e28680570052024400c8027011a02d406081c10436087c0eb9119025a04540e28761222e000472982bd1c55087e3d483050e9d075e02b81c10ff61d9c181877d096e1ff20e0c1150a1a015c00c8029043e071445881c10ff602fc049850d05e2021c23c87688383143400c8029043e0714458865b081602fc04982f11d260c8c2be850d003200a410f81c5222e1fec3b487fb0bce181c394872f0e4e18b436c85bb03ae0ce40a187ec822b045402b850d003200a410f88b1038904566e5805780ae04540e08174822b015c0e08115038208c426390f5094a1ca437785e300ae143410c81c5246613044da8f430a2e144406a835309e20ada0a5c9ab09822c9202bc1c100ae11a40a582e5060611f20a5c2310a1a08640e281c1098e131444386a1259a124487a835307b208b41d480d509de1a4c0f5833102960bf202bc50d0432070411881c506d20c0c1828991090a12dc1fc84c721ea3e2453c87290dde1c0c02b43698382143424282c706d243d42f184a51e861ca406a86ef0a22145c27883530432071415b82e486d3070411884c705cb14fc18082e4858f084c8da40578a1e06fc27a805704be477432b4089887e454c0e2842506d223040444231858e070411842c7858e271c0e0830312f612c4247c4bd118d113e48b830515090fe6541830512290b1e0e0860507f217fc19184d1089e008c17582c7093e08b2242c48511ee0c1452f448586020c0c46b43f987f2070424743f9887e0704286821921ea178c25287290dde071428780d507f2470c0a183ad8c6a2a120e0c3ad0382100c0f4865b092a0fec02081490c3213721d6c1c10a1a08640e285df075a11ae242830108d50eb60e0850d043207142ef84c70c0a0eb4326855e8bbf12542cac4910ca5148e9228866856f0ef47be8795111e00747e442b58c4609120e0c1c10565091619186371eca13540a08e930a4626b484541c18bba143410c81c5056a11a41b0802d110e1a8412283ef06a6045c15b83010ed61bdc34b89730426059c0e0847515610e0616285ff1f3a0e0215ac5dd056a1294394843f0b2a0c040a18972856b0ad42eec5c50602271a15ac2b507f325cc18083f8856b10fc15a86230a1a16ae302855e8a872f6c25e89ce856b150c39481430569051625c814486f30ea41bc4595894a1ca437791550a1e06fc02b81230cae09141d486488a87181c2f38a35097a33d207bc0f701a2108c15e43ad8a1a150c5db8bc715221f641ac85e7075a497a2a1c301227e2b245748af306b2150a2bdc3b90319150e2f3925e82871bbc0a1915b0c1111be7f3834e88d7284423792dc8767097c78b432d897a26d217ec661060a0c0448d42e98c02135c17482eb04721772164c62b1fc203c41f342b78f7e150a036c06d060a0c0c54642b38d660c04149421d8052006410e429f819603342da4299829219ea122c43f050a0914143857a84630a4c18187ab1112232208ac7470606201a001c1150005067e0fd8231059220ba0a0c68b066d017602e82b30d1a1ac2055c1d5053e0cb201ac0ab02820bdc01a83b305320fbc23482fd05ee143415b891308f2067a15bc65b03d219aa14cc50d033e11e45e340ab82820bdc2f48595076602ac30387290dde1c0c4e3843f0a1e06fc3ee835321d24b2c1d490c70bbe12f414c40ab82820bdc05584c705f60c3a055c3b302820bdc01a859513b2020c4e982b7097a0a1421f89e70d0a196c32980ab04ca132427043b382820bdc14983b302820bdc26388068767050417b80350ff106662d192e882830ecc286814108d606642ca84690b5612461de92cc833317cc33c4141876616ac1d9846b0922066433c87570eb6190425e82130282277233cc50d189e2d9c60089e1194a015459c4641937212f45b341998b2a0ef428781990de61b8440e4491876600d462a84bd13d911ae35583b3876611ac24881e9092a196c320866b899a071a320c3b30c81071e0e380408c8300d44f684b7189111ae3b783b3806a165423583b30c82194e24a865b221e4b32320c4c713b10ece01a83b28c6726e4312c4c116c10ece26383b316e511ae2ca83bd098e27645b983b3092a4b321e7c49509dd00d623583cf006a16aa2f9c48b033d124624884b722ba0c62248d17b16c911ae17b82fb006a0c3a1e7c595079e181428683c703d2125486a855e888f22ec25b892c8807201c18087f6879f00d411ac76f05ee201a112c1bf05ee2a940df40f583d2124432d40358c821654286803501ea0bdc20181bf046a10fc02b92cb07520f3c2348887221e27a411292ee880716541de8632846b0bdc14940f58c82143411a86ab01ea11a49668887033e27cc1d4835309161e0c62740f58c82129439480f50eb508d63128594806b190411a82f708d606fc01a843f00ae4b2c1d483cf08d2478c44383530f050f3e25287290e4e1c0c1e78402806b12140df860d094a1ca4223869d0e0e00d2235c23505ee16541de85f3088e0c4c2428738888f26ec2608b76846b19042ca850d0ca611ac25287290e4e3cf422380f5167e1ab45a040f58e061bbc11a8b6f037e03d45ad4447894a1ca42f187550ea23d0c223821316c111ae234846b0cd64b340cf910f08f2196c49546538b2a0ef42f9850d0cd6194c3a8466b8f16067a329c4a50e721ca4188867f088e) (ReplayFast.packedGroup 6 0xcb44e8836916622a3c0a58375037e2dfc27a92d30dda1bdc38086830ad209e41d48095012e444c5d14369865a015c06b9158865b035c0a58057065a0bfc1b483758296035c28683750ab50da61b48904865b035c02b89a714e623cc08c832d14e6084c55981b909e62c441bac60105110da631f893e865b2c5c02a8ab286132fd417f898a856f2e4c17f894e84632f7417f897e8297035c286855e81af08c428680d7043a052c85a80c3018202d4049808d005600640148f53070e0dd415b83090aa608fc16585c707c2198440d8849097e2112184c0d70126143411880190056052c1ba808d016a030c85a843308a10ade3dc84b90f8108c61f4814b81ae0adc2fd860b09261e3415b85fb0c16124c118814b056e17ec305823109260baa15bcf950936035c3fd80b5003201e406180b5017e03043f580270032049c0f688130ecd08c606b80b5003201e4061808d0056023c2868f950462124c3bb812b0f6a0e1c1ba84e9035108c606b87c1046212e43dc42319ace3e5206bc5fb01ae08c42a98309056e182c24990b50a1a09f4286821904ba14341db80b70992170c8f6828f04360a94165425d8e420bfc1ce423181ae17ec30590b506120adc249814b8a1a08c426089b504ba0bfc4dd814b06d2273a12ec50d073a22dc45e88d1016e0ac41aa88ce8463097411882ff065a230a118c2310a1a2c945bb83698e420ac405b8355037d0cb628688fb073a244449d80b700aa25aa05bc285016d0c2606b82b70bf6182c2498469216a0c24260898f132a26444cd88b506b2047421c83690c110c2653f8a67155a143434a8999050a015405b8ae2856f0adc06b85fb0c16124c85a82eb8e8e0bfc40342b781ae17ec30584930fed0a56108820f164109f62fd8553216a1334194832301ce142c06f425d92da0bfc5d9423184224b8a0d7c4b9176505160a28b4b098226ca0d2d1ff1f5643ec17580cb029d048625e89a482030c2429440ff87ce284a06bc50d020217ec094832d01ae3a4c19182b5048a15f42ac859d0a6e16a4640837922c1035e08081a5065a17ec09482310aa6035c09080ff052904864ff84c118f503fe07f83590a2e1bb437b86970dca27c414984f30bd60b04226816681ff143410c8a2318ce335c56e8ccb17562d2c8a784f30bd60df402a86ed0dee06e466c86f90d0600c42948ec9049a06bc13e40d78aa63e5428682190bf604a40ab84690d660a5437284bb13e20a4c8a48a13097a051425c84f3112a17ac16082850f76287c0dc86f10dda04c41c586810db21be407f8ec90242035c126827c846314342ac86b3046227c4221829322921c64509825d098226cc15883551bba1dfc2be833e84bb284c8a489f114462d2c15880550efe140434c8e2506a6288c63d84b710e60adc66842318a1a156414a844322921c6450984bd028a12e4118841514520ac428082b706a609720d2c101034a0ad47ca85fb025205fc0ef833105d6019c4839148834b04047ca850d0ab205fc0ef85fb02520cc417382eb00ce14dc0d28e9304ff46648a442758832356c0b18e82822717ec016823f04fd04260df821314e104067ca827502120404089849a81bf17ec06f82e68227170c15c85531d2617ec28685ad02ca134c32a832f022516b62fd81d30a1509d6080868b10ae14342ac84db1d260c8c29b85ba820304042d682748ca7130453f45ad866e0c8c32b453181024a048f842759f2a126c2868101066e0c8c93185fb0ab2043e26985ad0a620362080c653021d03f61b780fd1dc604046fe421f8256087c000837b04ea398a12cce5504b234e2087c66b0662043a335c50d0ab214dc74980688cc3083c1248211018a2c82129c25304ae34f2084c1090aa617ec33082b90b864bac23e92a10015198608480e70ca6195e93183948ca73e542a9864990460cc4287c5fb06ee08fc087c10f0b750dde01682c50a1d0b2e165837684a33b141288d5a8833057c0b78d4886ef207c20c8d648597094c12482571ae50b1e16382ca82130ddc963837702121a2c58d85fb0c923ad4328c47d10691926345832f0a0221fc2dd43cb86de26d44a083cb0e150b2e46b821111ed087e8b582cb1a5104267ca83770a0204242fd821f058a1c3210fcf9506ee126c28081090bf61924190821e846f01d411b432d8a1a0cb41fb46498a020cdc41190d304ce21fc1734109805a006c01786510935040e08481028c8300b4162894280170cbc2ba92eb001518fe4c4805511a5188e26089d08be7434485881cf10420baa285c0210a16053a2d6c5ad01b1041e74983230c6e041a2f4c0d1011640840c645d98c6e13522ddc109232d16b62ec87ff242646622abc0cf09b9107e05e83b9083e0d3a05bc4e7016d14562498f948a230cdc931831f09c211be8e9846e8a1f434c175447d8bf617642d64345a426074c08a420186ae08041a2445187c2284a1f2c89d0962222c3fd8e0a85c3130428689f5136e274452e834914660b0410982850bda145441280b7077a0b842704055842601521b4c3e50de900ee1b4803a87cb1b5c22842339ed608cc1f243f99fde1daa1b4d1a700bd0d0620a92ba867313241a042e5829218fa118c415214d08b62868556843f0364269421b88420344815834e83af067408a41c1877a08ec7ae834e800f1a6400a90d10476073c003412d92aa)) (q (ReplayFast.packedGroup 6 0x45424f41478bba015a087c057007a22bc180827281cf015c00780e709721a241808bb281cf00f4007805701ce031c24580330e35039e583830117c5031e004855c816313ec0c44057801e002402b8d0f0162002458082b5046102c602b8009001e343c01e8d09149a02c45808231018e130466e40c78a9e342c679837d1a2217b45a98c6d018e34342c2825f09ee44d423b8566818f10fc5ee8b53160208342a78a4d09f621040038171037632fc0a48097233237fc860819c816300248b340578386015c004810f001e09fc5fa854f17d6094c2678bc5071a11cc1be832916620ad419184d101ce127c0588b7f1e2d015e0e182ff001e043c13f82530012015c129810f099e003c0e1827f0a9e0e341948009056a0c8c26880e704a2031c24f8977130a24fc058817f1311015e2ff83090646134452c84c119ce10fc0fa805707021dcc3e687f306da1a1c410814707e1043e004810f22b10a762f682ac821f0024008829d0012043c0e182ff04a62234152854f22ae045621f87cd01d6454c0a490df02290ab68a3926122690a9600481c305fe043c14e8253087e223427d80570376180415281498172052419081df045619c47a98659255249e2152c115033a00b426c84e2853b003c0048958851314dc8f3427f801200f412282b51a2509667bc88d4838700244b4410f897a0024087417f86fa0eca007c03d0386003c180817f089e2f5459485dd07de09fc5ef85ff056609641e4427f85620c0425291d70e5e06fc31685bf235610442be81030b1505fe0e1800f06020c1401e84bd0bba05fc2ff82b3079222e44e4825983ea1f320bfc301097a05fc4e940158f9a01f2007c1c3001200f400782311a1200442db800922ce455c3e6855d0c0207d2007c1c30012105425c825904fe32ac0078b4d176a0ac410685bf0e2a19fc8ce825b0f1213ec00a427f8012070c20a8253087e09644ab82b10b7e1c543489159041a455c14e83670b72117212cc5b70abd094e004916484a32cc417f890483eb10fc0fa424597ca0bfc4c141c3801200f40e18afb0d66171457685b7160211e42ae8033887e180427c81f521c600ca116c51d00f908762f385e519e107d68a99176838700f40048969097a07d42ee82b30dce0a140e189a083eb00244b484bd02fe26a20e1c43f06ce0e040f0417f89161054252872f0c5a16fc155848b094a1cc4374873909021392087c03d14a1040e27d869881ff10fc443863b06ca135c0fa406983ee19d202bc43f09f619541c281bb09ad00260048069007a15442fd805680d300240348e93064614dc0814069807a00242a883ff0012154c03485fb01fe1a2c42b84da81ff498c0874095865e1a2c2dd4009801202542aa8218812b00242fd8095025208640bf80ff1d260c8c31b8245066e1d743cd8a1281ff002404a82190a3a3e9c7ca85fb025203fc7d581811f563e9c04c832f03861aca0c0c04303020bb20e1c38b0886487c1c840ff82fe086428e85fb025203fa0bfcf950bf605fc0e18e9306460ddc8f382e683873e542fd90c1038605fc04c81290662019c13f4095812a002410c851d0a363e5410e849a81ff0cdc7f2886d01fd08762fd821d1f564b3c23e8f7508b9087619b868b0b9a16ea0c6c3bf031906ae0d582490e1505168fe82df003a00b431e413f827e05120e0c2510492095c6ae40d984920312004c00901b23a4c19182b50b86025419b4145957e06a44d040d9807a00242aa85fb00ae0362083c2df03020b2a06cc009020e03620a1c25304b103662fd85551f2a00f404a849b02860c84285816501b21dc20a1cf950936155401e83370572037c1a28770827f04fc42e82ff139104fe1dd894a820f002404a8657001717ec2e192eb0ca2002a004cf9500123a4c1918637020e04fc2d7875d054a231419b413f820e09142fd810702520c8c2ac84fb027e17cc509413f9902129c2b5411388222162083c3231d2617ec08385a501be4044016823f199d002609f81130bf604a400486b3028a0ac438c40098e321acc14989f1028a1b943bf820d0011044e2ac85fb0252039427d8143063e21f408982c5234206244a941439f2a156427d85fb028605fc1bb8676827f04fc2ac414b86c60dac26b413f9f2a126c09f914d0ce6147a09fcf950a3204fa0a1c5fb066e215c7a892eb0016320441a413f8bf6035e1b6845306ca164a04ac6491f29015e09483fe807b035c02b850d007a023c00c8027011a1f54406821d05fe08443ba809503d21e940d5812f0ff6423204ac05701ae0f9401ec13f007a025406b850d0646219c506855e827f015c06b813f13a200f404a850d00aa13045da413f812a00f406b80570296476c28680550ab61804144882506920e0c1db857d0992173c170878881331a2c932405583d2125432d804107f6052417884dd0bbe205a01ec0d700ae45640e0809501ae015c15a803d00222d4c5268c6d00aa343425b8cff087e001c8ab403d80220ad401e84bd14b900f68ed916722ae255c4b484bd053a12ec21f800702861e8c3cf8a3311961cf427a835504be46dc2e7861303720ab4157803d0132161c09f4007877a001c8688ea30bb6174c16d41c180ae035c8ac81c100ae035c8ed896912ae0a74465805506aa0ac452c41c180ae035c11692c722ce07048ab42798c462ed204ac0d700ae) (ReplayFast.packedGroup 6 0x17b4010840b020a00e405084f90c02015402983371f4e43047fd81f5063e3d240d1814f0a3a0374450870f0a9a4034409803123ca2622010c007020a002c0398009000200e4050800f00e213e430080c7066e0c4401080531f4e43047fd81f50346147407c926b09ba122441b84050a9a4034033881300620ac41c7813c818f001c004800b00a9019e479810b15a9015608284f900a643040a7851d00aa11740dd812680ab0cc4033405389f209ac0298772807318040f98367039607d401c868b10ae3f941c383e721f202141ad40398c020414288873b07ce08cc87c84e10b420d6a000c039000e0154000805b01c20ae403a800b070501de56a84b515ed005e5048a1b073e005a03ac65b092a03bc17280f680b70414433831f00e9000607080090072001c02a81e9001602e405e82bb08560f541e9838d10ce196c0b8857d062203e4801818700ee11a402d8fa72182387c28e8181033a17840008617025a1d7c52e40018e7e1b7406380fd000228cc51686d3141100063af870b128225141268ded0002047c88d8de0800338c400040fd95e22b9c3698ac680b713ec64e911d0a3e00bc02d40e18072001c02a842501be18ac07e834f01c23ecc2008299090503f6003800900aa00e406f862b03d2435423486bb00160aec31483d523a6219c2be879b028a0b2c5788b1d16222b9c3078ac681bf10941f1840101be038424184c90fea03ee2e1817e81c30414433831f0435037e15d874307a902de04c81e90cb612541fd84dd0bbe03fc3ce804105c6219a058d11f24d50156005805500e70bbc3e182ff04f10156003800900aa00e400982bb012a028419780090016001c03984c9057602542e380ef07da074c173927908ae204c4ae4073800e002415d809501de0ae40058071090601cc2e182b70802131441b820712ba0bfc0358ba313a22dfc4d84095884a0d9c1f38fe51f662142009c105066e0c7c00980a100ea10ac07c91d31f9620f4874407581a2108c426407380ae23cc54789a716222b54563811906fa025c000802300ea3f2c407838b02de37ca009c337063e04141b3821b0a22004c1ea4055866a0cc4004800703c600e40f5805100aa19cc011881105ce049c880802d11aa08fc33e855680ab001c0f581e300aa108c27680d108b64a741514055800e078c2e484e90d42141a028c1eb084a0d9c1f381db1f6603aa01cc55d0017001c00485510016145485a85fb099a131c74983230a5e16ea018c8d103522532005c00b000e42d428a825d0a2a1a52005c007216a145409580090aaa15442fd800b0072041419b828f06220c7c270846f098a034407c809b0fc2014401880b700e645ac18680fb05620532028d0c1034900e634590b50bf60cbc04a82971a5e008406f4031800e002400583cd216a145409585550aa2137c0828337051e0c4418f84e120de11bc8368829016208840188073061a03ec2c18f450e7a1c0c4e6816902d6358a018c0e100a2015401c826f0061015672c8e5b1cbe0e6492a405186fe2c3c73340319cd639a478f839910c5002e7ca85fb09da0cc40058377042e014439d83e680173e5427681e30aa242d42fd8331001616ec287837707ce44048f380cf06d6052c28c877b07e21fd2005c1dd20be147c00d90d302c900260058007007a00c4004855f03fe00f402a87648063001c01e90b50a2a075c018874505fe1aa205bc28f028500c626089a08017001c005855b04fa1562005c559016e156c0038515216a17ec10c803d0fe204ac10e800b08c600043348031017202040e98812806300c444b850b102500c6298850b043d002e00390b5043a00c400581048063001c85a80310a2a00f4095821d06de03f415c84830b86225c975853d031a068409f40fd800e145485a803d0fe204ac10e81c30bf6086419b831f0bd20f4c07e819d039a059410f807f0c5600741bd86751f060f2c729421f9026050c47540fd843200b400d91e71f0601fc05182cb043e03f205bc5590ab6001c21280b7043a08c48e983b5069e0d7447c4231876e13142e18f1d066d08762748f94816f145485a8f95016e107c0ed800b020a13720edc4250b2e076a0ebcadf175a0bfc4b341c394da2cac17f88fe822b2f4425a8ba2821f130c66140e789823382063cce3097e3312038c25114e5015e0388976801f2c745fc82ff131900261228b08800f003c01e805701ce04542f3844508ea031c303854f0e521c0c00382b51d26043c24282fd0afa035425e84f70ace097c4f74007807a003c02b80e7088a031c2a780090bba001c159417f85724bac2bd86710905052656483011729031e02b800f022a11d425c80c7089200f400780e70066177208acab906022e12073c6a5157d015e00780091922003c00485ca801f015c07381c3001e04540048149056a05fa0e1c47907e60fba0bfc03d0cba153c29582b3007a19742a7821d0c0e1c9c36c817f06022eec67b8007179105fe01e865d0a9e087430387270db22bb467b800715e905262278301060623a208acaff06022f6a087c5ff0b1e02944ba883706564a6420084a709a9039e08781150bfe015c07382b5097248cc2ee83c903ea214433990e2828f19bc589411580ae0acc0738009021e153c02b8147000f10fc003807d2182454c08a814903ad045624f81270d41001e21f92c5000e)))) (q (q (q (ReplayFast.packedGroup 6 0xb447a240b785a2149a05ac4b9170502ce0598001182902ce56282f3172102be18980b281534b6c93f9268814b2ae45c2800105e6302a050c82b1dda0e8c1cb8d6c813711ec8ea409381260f0414390e8813303b48554095812a023e000808e812b0c0400086b88123033412c408f982e2b1c1798b92811b2aa44be8a8e81132e8c1798c20810b1324241407580ea25d4042840121d6441c2c783a5085d021603a84fb0b1e01e44ba8dcf08021b8c049851f00fa20cc26884c709060d4c05285f71b9e17fc79b85e1220e102c1658b11158e2aa4578808506fa3ccc44d86df08cd02165638af108e62c0203cc0790a3e3e9485685c880f341947aa85c880eb46941a183510a3e3e9c8d24073852a1512038c001006901b61fc90a080cf13044f5405b896e27aa02bc2f318a5001688080050ce9015619d81fa805300a402a8057048e25bc2308d4a80af35b42308d4880ab218412a824f1c0d00a601484611d1610746a7405381521032028cd8d072e363a01ece87026e172201cc08101e21e82015c0bb210900a64b78ee4804318c401083990ebd00661c6838b017a4022008c951130e0df44bc400f90a201f2000c0010072014c007854f00220064191883910cd00660008027003200e4029800f0a9e0044014812f25da030c06085b1007207a427c86010002030c06080b5005600647a983870316153415e928a8053153c06180b510b610c432d40118072014c0078551002200040288052801f000401c805325da023400c80910052003c2aa8217007a445c03e885f107e203445687d50f4a1fbc04b825f041a37ea01ec053007a1554008403d8002030c05f87fb0bb21372007c0010072014c97680c3018202fc04985af1d2600f485a81e905e20154235800e807b000401c805325da030406185af1d2602d400c803d1ea6015a029c001007a200c3e28301114617ec79d83e900a62242007c027003204bc046808f001e442420584e70f261e6202ac027003204bc06180c10b6a0234047880d116621dc0db88650f49014e25c886a8073000401c80530aa2015402d830506021d4a02dc77505fe203202bc0b5018610cc06085af017e1fa400c80910052015c72287c90fa21f5c3e087b50f62161420a8f1880a7000405a801900f2030c05f80c10fd200a43f582e700a6015410b832f0595015e15e8217059501563d6874d06061f52029c001004e00640298127018602fc05a80c10fd21fac104808f012612bc0f782eb0f7a12dc3bb40538002030c05f80b501821fa43f580b5003201e405f808d004e023c09381ed0e91014642d87c6807300f40008803000200f43b682ff0f8900de5638b1115e2260432382028067012487c4021834e008475f402589822ada010c1a71bc238e200bc4b31575004615980108027036440d400b8bfe146406b4007892a1a7c23f817a8003005c0098001000e002c079865b0856016c15c80748027001c0098001002e002c010854f0d76109406f846b0c5600cc3268523004a11ba019c0070016004c00b854f0042000435d846b04e205240a3840302f2181c1db837d0e4e15f409a403191f2007c1b5918104623da2012d0950531005e0058099000e07a40008017098e186432d8402802f001c0058013000202dc235801701e5003e138800e802f005c003800b002602dc00080250ff20c044e040258026001c00580010c0a148c0188773059205b47f2871f09ce0f9a00bd25b0001004e003800b0002004c00b8021899a18dc30a40178432071401e86bb0c9e193420140138b560002007c6070e4e3cf437d866721421ad2005c00b1d260c8c007400b800e005c01e8001006e002c00981c5218243d401284a50e5214b4381854f087e022417e9161201e0ea489080d5015e15da00bc0010a92004e01e8001006e002c87a8007002e0edc264857d098a120c00981751b35004e2a780510025005e01e8001006e002c0038605084a005c2eb81e308dd005e02891d3012a1442005c001000e005c01081c52182002c012c4690cca05d2005c03d006e0714860806d21ea129429687290e5e10fc8a980330e061bfc3169161095a403c00581f70ef613147a89027142d00860008549002f008401e8001006e001c302801721ea05d430284c9098a01b424e925b004a463406a402582060ef42d084a28043001c01e8001006e1814201801780721572005c00b060609b4117845f037e017c06d8b748017210c220878501b60f4449c4009939212dc5e540018016001c00480010bfe13342638e93064618dc18d800f03d2219c30c85410a760a6c98a80e90cb6034c2ae92c70fea42f401087730a6e14d40b68025002e269a012c85d03522b1a010c4f902ae0b3c7bd82d710d2062c16e851d02b6269c52c8a090226286a007c5ff0c820a2496a4001801200042a7800b0042001c00780b7070500860038009001e00042a7809909f21804005802110ae00c43b98fa71fca0e1c1f38085004a1532018c36306d60cbc1744021813213e4433831f09c2400c23784c5050a0e1c068802107ce0f7c04d84a70a65008623484f90c020dac0a583f10a66457c11c84370afa4ac4896879b0266041c57891c51639003e00080090a9e00240058073000213e4300800f10ae1a2c26e843f0caa07d40dd81bd0ee5003e003800b00e60024000800f00ae) (ReplayFast.packedGroup 6 0x462a021c57d0062001c2e483d30a9e108c022807d2422010c025c5c9084600dc5014045800e00dc2be83d30aaa1724211854f008a0352021c4cd0086152c15484a0808b000419b8521008a012c2c28b1700a70bcc62f404b80024ada024c2cd0b0a1232022c1bf0b0a2fe2021c4cd06521282018c4250062133426591170a0a00dc01885c307f900c600380370a9e00c401b8425000e0ed42a783e30802132488b84830b920f54363403783d2155400f402f8bd617c467c402980023182011c00118bd007e0a2813c800f4bb40038425003e008c19a801f803e13ec00380291fca03a428f836b013900a600f8007084a13bc27d922725da101c1b3854f0aaa00a424e80fb048500a600380d725da13ec2129227005203440e981d5099a101c1b3801f215a13bc2aa82e7093a153c30180e30cf500a615d801f800e10942e4801f00520f8c1de84fb21c6155488384ef0b224bb48e984dd091208ac24e4029800e13ec00f90e30aaa109428f83dd09de15e42e482a1005a127431583eb0002462a00fc007084a441c28e8f7d080e01248e9809c800f13ec97680850b22001c00f8049008600a40178037244e13244494037805e021400f85c10ef63af419b402f89d600ba014c01f010a00a2017c08525da008e2cb85c8803f001c2aa801d010a153c27d8591071a4bb403e851f0cea0114025836d00a6172400f819304c61274053401f810a153c27d8591071a001c2aa807d003a19d406a851f008a014c011804b009e007c97680f9005e00da029c00709f6147c025804f008a1554042854f00fa035400e8675003616441c685c10ef6014c011803712ca0672029c4fb0a3e001c0228555010a153c00e867503d20b2c04640378496056c3af4007810a13ec0038f4f1ea601e488380ed00fe0f3c01b857d09de11a41534037800e01fc7a980ed1e9e0f3c2aa8382805313ec2c88164800f001c27384e9005202142e492ed02e203e404584c902c500a62aa8085000e139c2e484e925da01f40b880f90672022a011c9a7025a05da003c007010a4bb42758a00800f021427785c1000e07540584007810a153c27785c10ef6440441b842b013e155427d8591071a4bb403a80cb07821324068826502d214741b8807d000e1a8401b8023081a014c014897682d313ec807851e819717043bd84fb137e137428f80cb1ef102c627d85910ef60f4c254408582d24bb40588401010905a62e1883682cb3c6c7d383c282c702c478d415f86ce156a0adc0d515e20df45634159a28e49840cd403d8aa600f20a7cb3b14ee29841098aa0829b0ebc5858b55041a2f9a0a5c9d113d60bcc4d34105858e04120a4c3e3069e03a48f8414582ae05120a3c0010ac62a520a2c001078e483c046c001078e023203dcea902c6057c6cf807b1d99046e08d811916c1050e26089ca827f194c4c8413d80020f1c4908261126904ce2ce83250bfa04ca097c0010e69003687c809d221a0032057c8b9097a245c2b088b9096e245428680af098e248a057c919037e13d447b890b015e04ba09ac001026a0f1c49041358002154c48981350aaa246209ac8f71212246c46c80c906fa2432099c9af25863ad43c792a0825f0004484412d94660df4504411389822a62085c4f70b0a02ba083ca81041e2c9a082c8ff1232083447540af84be0b0c057405797ba015c580402f839e00bc045883681ff102430f8f1c81fb190c26940f788120342079c00101e300d421d40e18562083c1aa40df8bde0c4c2b240dd8526000435582f30d6503664cc8a7f0232238a06bc3b920aa20da06aca5301aa12f468540d581aa340425b8a5281ab2fac0008c5d128e05642ef82f5130902d600080d31255014644280b500a1034e06982f305f2244a069ca8105ea2392066c30116c5031e17982fb1789030657882f7150100be255926a803300648ec838b1c5a00bc0a8884a816f007495640b587460e6c79040a9904e2062053c40d006d005e00b8095002e2e4c0008b5d05f629ea00bc0010166005c5ae80a70bf23d5c2a88a7b08d21f642b185ef121a04a40528b83087202d405487170e261b7479e846505a6184a05aca7b05622c82054c5bd0afa160405481be814f000400b80b3171a29ec2b1890d014e2e247ff8b950b0602d48d58b20816b499c38940a7802e000453d8563121a2d74053924b0169029e0598b8d172a160c850873f0e821bf431691b12366029c27881bf170206241d84017802e029202ec001019a017200bc00101a6005c7ab805d092e031c05b82f305210176000892505e6237a00bc0b3002e035417980d300ba02de260899480bb237c24b8ab6802f02cc06a82f31ec2182c2ea801700ba2b2456090a10b061d0431680a7156a4b14336405d802e198c00b80b301aa189c7b086d109e617d417982bf2142160c05b819501824aec39f86ed0e2610e420984170dfa1dac44a85bd0a4e084c10a822900b9005e05980d505e6034c00b88df0c1617547b082f3000215649628abd01ea09a432d4017816603541798ab7083602cc06a82bf05e63d8421c8ac9097e182c2e980c109ee2ad45618189002d03560698001124a304c06a8c190b0642843a0862d152a46ac59a40d5a49618e2069c001019b0bfc1eb40c7800230241798ab6816f160c2f78f3d0df202dc7a240c18b0617bc38490bf0e7e)) (q (ReplayFast.packedGroup 6 0xfc6ed408d8aaa182c2f08f571f2a047c4c989e513ba037c4eb843909e60df4236808d0e3a0b0416c40e39f2a26e2070cf950c4a3e5408b811b023e24a443a80dc81bf2da408f89e281b708dc1c3406383ce109c1e7400d80c603ac1b38125110e0032023c1cb008d035e62d837d18790336066892e819f04a42ea92c50d81033617f8a9e819700b4013836120a1031600080cd187d030e02e802e80fb0cf403e405980b202fe1658070817b0cf486a8558815f02bc4cb84b5133902be25b84c3159d01c603288f5017a01c42a380c280cb20b4038806511d6000446d8105015e021c43788ed1eae124c06140af818a20b403888e5015e154c47080bf11d9031647788dd11ae000446d860d00e2019447580df021603147ed40bd91c6037425980bc817f019405f88ea818b154c476407191e6019403888ea80cb007c061806511ea131c47385470966238a032c0c311ca001c04385ed018a2384012828f105a124c1b380630aa2426c4768065081645fa062c8e50186001c04385ed004a10448bf855111d9030e4b088e8815f030c4728553015e23b2061c0c311ea17dc1a640c38c1a134c11d843f077a03f41fd834e817f02fc4748201004902fe1e685f1005e14342498515051a00940f88437068d02f626388e6815f13fc416853f0926131c012849111ea0a744774087810e048457f4095800215ba047c0010ac5021e04388f103d2023c020c499216a13bc4538f4f0082006c77e409183d2196c31d8f4f114d023e0978b18810f021c0008aa6810f0bd454640698002466a012c995004a021c53d8069092e0172043ca7b010e2b240348f95152a0afc2f7808f1eae029456080170aaa002c3178073026210e421e8ab701ea2aea047c05d14f5021e03480170aaa021a034c09514f5008e00580230002005c00385888047005c17b802280bf112c06e400b800230445c582f3157d0016057808f00be001427d8558800b2a145c4805f00d202f41fb80e5015e023c04b8bdd1002024441d91010cea00142fd8f950c963e7400584a70675024602f8069017a0fdc04780e511522ca40578bdb05622f5c048825717760df477d90ad1af102460348249017901a6057808f17ae017c10c8fa7109e01a405f886d1eaa024428e80c4817f023c02f82191f4e213c59480af17b60ac45eb800116ce089c77d837d177502f6057808f00be02fc05e8559000220ea05fc001015e21b4047805f1d0e02fc85680e50ab102fe057808f17ae017c2ac851f1152000442c8b67044e3b5c1cc8d64817b2ca40578bdb0562023c5eb8ed10123089c04840b185f200ba047c09717ba17e40008b670162023c48b40b185f22a1202fc05f012e2f7459480af17b62a140df807901c215445ea405f97ae02bc5ed81bf16522e2403c80db0e0a1bf402f8bba815f00045b3809717ba2ca4542855317ae2eec5c4837d019215545ea40a79d221e5c3e54097800227e2048c00116cd022627d8f1b223e0f0c06780bd012101e604b8ab116f601e47ca808880f301e45bd409798da000404b409f88b2037204bcb7b05ee300203cc08b00f1023e045860a811b0d641d3408b892e037203cc079127902261798c00810b49d4783407980020bd460040778bfa07d2029c0bf0bb2020a021d0e300f900be01780428093181400f4043803e000e09a891f0086000c83f8916800704d448f80491232010c20589230616124c1f684ef121a00e4208890f00a60d4c001901510a610fc6d084af21a20ea43c181be8007248c48c8135123e23640fe891b0ea602f400181bf0b0202ba029c065110e3e82024c04308160c2c09a891f0aa2243420a8411122e243c24984ef06ce0cf4031838b0c8a0192021c923122617b409a891f008624642a8917f1235010e46c8135123e248c02481bf008607f448d4049826a247c49189130bda4792021c4fd026a247c49189130bda010c48b84350afa0cfc18e40438bf23a6c18540378922134a018c4d10a0500be0178917097a22e2017c8b9096e131c48a40078086131c2a780070aaa01dc024402980022c5c02981be800f001c01b80238aaa023a003c0370aaa153c06a800706fa056c5e282f3000230fa003c007006e1554011803119922c742a780d500f241bc2318b59012e380c11380288047001c01880370aaa153c06a807920de00bc6638b1708c62d5c04b8e03044e008a017c54f006e155406a802f09ee161429286ff0e82451a03cca571412297414e8a3280ef010c21f80370aaa00c41c1403780ee010c01b84c70992131423580010ade020c39c8483232101de0188043087e001c03b84590d92117203bc0310459012e1798bd0809300043019252808b022456a40438092012c02181d5205a172400081d080871554022854f01aa012c02180070062012403b8463006e0cdc2e384ef06360454234807909ee007c1e78ced0002023c1798c3f0ba23012025c0490a0e001c2a7829e8093012450683890a9e283401b800701fe0cda022c54f006201f40248037000e484402284cb099a283402583fd07a5012e281854b01a23a4c15440458a9e001c022804b053e141a03cccc71a0631bc52b8b57012e065c6f2404980621c8a021c043018602fc26e857d2505010e2aa800700860114506854f00920352022c03100fa171c8608f55006e00041e383cf02da) (ReplayFast.packedGroup 6 0x42843a0862d23562c7a01dc223026e3cdc2ba8159037d00de01d80170046009c008803d005e0d0401b403b802200f40178023004e3d5c7b08f95178e2e540288a91044e00dc1be8473007606fc420883b1e1d014601380111ec22f1c5ca80230c16174c7ab8be700a20014100803b174a06fc0c484d280a300447b080b10ff100f6013803f1eae3e540ab801701a600660ab81390031008e01e80230022009c01f8f571f2a2dbc0178139016600661be847b00323aa493a8e78807b004401e80b10a8500f600881af002200de070800480472f0c008c011006e023400880371f2a008c35b8c2e8047008c40240378046182c2ea803700b200f422c8172807b016401e8051042200dc2aa8023007e182c2ea8459007204ac10c8e571a720e8402e4059807a014410880370aaa008c01f860b0baa116409582191cb9014601b8071007e008c012860b0baa014417a85551f2a11640958219029e3972028c48708f6116456c403d806e15547ca803d00be2a8201ec555006e3e5417982ff126100de30585d50046038404f4023806e01647ca8f61009e1554070802300163d5c8ec8091007a171c1158394807b155410c803d014202a402882d1029d016601b85550046002c7ab91d91f2a009c02c80d3187101661be805905ea0bcc47540598432053c498847b1ddd00de01b8011011900de01180111eae3e5462b8c3d1682147405991d9010e035c1068eef05fe11cc49980e118a1008e7ab91d91f2a3d840278023004e13cc2868353007e182c2f08219029e144c37686f70df21a5c0b38bfb15262ffc1be81008047009c279850d06a600fc7b08f95057e0bd4179804f00e2038405a818f1c7a008c012850d042645bc0a68a69053a0804084803714c9008e88885128023004403c80bc802300440428353004e01b47ab808523b201e4013803f1f2a008c02c8931187211ec1be8e79251a01ea02ccf950c1600fc013808500f23d5c8ec8099004600442db85d50a3a20f403280d906da07bc9628127005a090402c833505961b12032c12b00ca24ac17f8a9a80cb0df46a08e791cb211ec12b80648133026428680790022009c7ca80ca813300440428353004e3e5404c40cb80460d0406640799f2a01e407080cb019e037204cc06d00460d0462540918662064203cc0851ec23e5402782f300f1013e8568099009d01e606580e10b6e02447ab808523b2009c008860b0baa0cc401280e300a20c4c1a0807881c716dc21692c501b902467ca8090819716dc7ac40bd85e6017a048c19102823872008c01101223d841798b03097a26a205ac0cb2511013e19b8fb1215500467ab808523b2024401f8f61016a0044070872d01c5004605a8f57010a4764048803f1ec23e5405e80e3009e49d4093802d00223aa416982d51e46057478740e39cf2004617a8010816b02142db80b50a3a3d6a05ecf95140902d62db80851eb6182c2ea8f571ec23e54070883d08e203641b692c503de049c016824100b20cd4165802515e611ec038405980b21e742774091810a182c2ea8f571ec23e5462080b50a1a147401191d901c602f4236847b1866024449b40bd804e3d847ca8c410a1a008c1be80bd1555038e0138f611f2a310405a850d00460df45558f57010a476428e8c5508e602f6777820d168502d60138f611f2a3164279803f016a06e460340b584262d0a042c60b0baa3d847ca8085016a11643e940b58b6e005c0138583010a16dc01f860b0ba617547ab8f611f2a02d41be80bd01c6147c22c816d1f4e0e2c73c8e7b1cde16cc7f0831481c7175422c86a6817b009c1be8194816b02147ca8a9b05fe02d40708c370c16175426f809e810b182c2ea809f05e6038402fc2f500e1009e30585d5004e027c0428f571f2a0394071855506a6021401f8f571f2a017c04280e30aaa3e547ab803f004e0d4c05e82f30b3d039659e82f314dd017e551805f1609038e01380851eae3e540718c4d05e62bf2071cf570ab2009c30585d51eae12ec06e84bd258a285205ecc4d1a0e2d4402fc2bf04264a12013c05f004e02c630585d51f2a0242013c0850c16175402f845903de013c093802d24de009c7ab8f611f2a3f2c12080b105960cd427780bd0f3902c65898aa305ea0192013c60b0baa017c0f78459009e0d4c7ab8f611f2a155407080390432049c0f8802d004e02f42128241066a0a0c0a485c905960ea42be8b050f022c3201cc0e10071017e0428f571f2a02c402f8c2a81631b5426080b081bf0f148b040d98c1617540f78f951131021607180d91eae2ebc30585d503de3e545b580df171a2a240488039010a00ba071c0051eae12f44e540df9eae2efa06ccf57028502c617989a280bf0bcc570403f80be037c01f80b101b100fe01f80df05e60be401780b181c2037202fc03f00be038c07280e101610396260899081c7017c01f811d05e60384038408d85e6021a01fc0df01ba3e54046803f023e047445d80e183d2010201fc0df011a00fc30585d51f2a276c08c80e1125222ac06e81e90ede06b40d981b109de12bc1ed8dd081bf182c2ea91ca811b182c08b85d508b63e54046403f822e3e5401f87e7011b2d8426080e2807f045c3f38f95011a00fc4ed81191252184406e403f8aaa3e540468c291812045c60d836f06ae03744ed811901c224a445581e90e3e))) (q (q (ReplayFast.packedGroup 6 0xd400b876305ee002200bc0f3098e03742638605002e00c424f807c8063454c00b80310d4202dc10b40318062005e3fd843f0c0a005428e90e9110e061409192cb002e0c8c30e819e802f14748748017087e131c267833706be42548758f130aba4b5c01f4031898e181424f40278006004c03840178056009c00b836722e615541b680a30a32153c4388043000e09ec0184027802e1464015805106ce0d943d9865502224a3a00bc02b000e005c3fd8887087e43a4965911f0cbe133c2aa849f03c21f340c281fb009e0f9c7d986290c36009a027c5c70852148419b4049809a45da00bc0170646013c2cc800700560a047cf8053064e155490d805700b64534891804880b7005c191804f0b32001c01582811f3e014c19385552436015c964804880af10847bf404f800e3a4c041804f00a3187400b404f8502188419389ad0a7101260208031800600c2020c003012e12c40278a828057001c27d89750056010428f900f1ef2454c1404041805649044ba836d06ce01d47c1802d040a0cbc900861d02c100ae920858f12ea13ec003802b0a3e07e47bc8f830502040c03a402b800e4bb42aa924112ea153c438802b220e0aec1a58c9d0772148400b402b87b200ac8d08266806f062c00f402f8ab6001c2ae4011a5b60352001c00305f6004402491590082000c17c8011005e000407a80368083000c17c8011005e0bec06e81e9008209e2024c00305f2004402f802e80230c04008400380a2137c024860d0026015c02e80e10005015e0288001003e015c02d80f50c650126000804916e60254008404980a2131c032805b00910196009800100222dc47ff802e80a30004034806500a2015e180805680d31814008801300ce00ba008c05700ba137c033800105fe017425e801080cf016406e405d85e60bfc000805f125e000417982ff0016124c375405780020bcc17f893500ba30c402b803680bb0004179806680b3125c005405785e600044f5800101ea12f402b403780b2002c02d82f305f6274425b803680b70164000800b006e017402d402383d2000432d8023038d01760008301062d016602c805d00d20bcc036806480d3017418082f3006e0004034402383aa008a02ec037000201bc24a806b05f60172035c03700d601be002806d896200da035c49509662ed2034c495096630c2032c001012e314a02ec4b316c100de02e82f905e600bc02e82fb006e017e02c800a80bb000402e8c4706022d9202ec0010016004c49680598932022a027c30105ee2a72025c96305ea3092022caf9000231241798bd2807f3e9c86080de803300dc57b4017803200fc00b8855000200dc18382f300b500fe00b803d800200f417d8301063100f6000830f05ee2a7425b89928077000492c403980d229fa01bc0010096311a018c9a714e600841d580290d9a2aca013c2bb0665006600980011ec23e3409b80270aaa170c2cd8083066e086400c8ec303ca02fa013c017002600040138071005e0bcc2234027a352005c7ff84d500471a2c11540218002011200dc01b018e030200dc001018a2a6a00bc01b0042005c92581df03ca10fc3fd84c7004617f4056855d0a060cd42e491e902be4b140c2845c8047188401885a70ab9008600b84c70026000400f80711a6e002c2fb8f8d093604dc6b3837303ea0b2a00bc4c70026000400b801f018601c4017800b0bee3e3419b82f30936225c09b85c3036a24bc49981f510f1005e263801701b9006e26380dc802f000421f8337002e116485688a6802f133c3fd84d10906005c192924b0ab9005e92584cf0ff613442418017098e21b400080d1262a03a401190e9031641cc4558155004200b400d810d0aba000439b80f30295008e22b855d00ee1dca009c013004e008c17a8634804f008c17a8145000a004c0058493027d008e0a28037004e008c0098001097a2a7a01bc0230026000408940278926002a011c0130002264a009c00102ae0bfc17c801320c634dc03f8ffb01023f2c00e801b017602e411e819d035626e2009c2f905fe055c00089b90026008c409920d011e01ac318815102a6006c05c809c80470be40a3801302ae0be417f801f0016000401381830045009e4dc84930c49008e035815705f20bfc00f80010ada2d8c01185530aaa2dac0a7821906fa0e346b6402385fe001417c8001215e01bc5b7401382ae007c0058001016e04ac22b80230926208c0c1808f244608f406d82cb0026171c436402382ae000493a8fcb016e124c91182750046000417f82f9000a26e40a781d90aa209040e040238002124c35f82f5075900660e480f680230bcc45d400b804e008c008855500162ef42798a811f2a2d8c11380a51ec22f1c30585d31eae086459381070ae6029c06486ed0dee06fc37c8683236215f42ba825b1e6e09dc76e82ab07260b2c0278ed480170044013803f1eae3e540058a77004a006401780e10759002e011855500223e54005802f006e001401c821905f22d7459d809a806f0044005802f1f2a0be4028400b806e008c2aa8011004e182c2e98f571f2a038400282190076002c2b88473007a089c028c4bd137100f676e906f102a01ca005cb690016089c1be847320de3c3a01bc0230aaa00440138f611f2a2e545b98be706fa03245994023804600440138f611f2a00dc5b9858314ee) (ReplayFast.packedGroup 4 0x181c39787270c5a3cf41128007010e468c10591d7082a0c441558867012d001e1128015001202542f186070e5e1bfc00180f1000e025c2a7803b0b0a066c7d482d10d79004e00980158c0a005c23c801a8027181400480950bc6009c00180f1002e181c39386d90026006400d801506ce04ec0028cf7096200ec04b854f092a008a00ac60501e2009c00a8009004a04bc2a7860303ea0222012c3f501e2009c00a8009012a178c001801700c215f43bd883703f2147404980ae8033000c01c40138896037400480950bc6181c07884fb004e000c00381e9010e12fc1fa8013007a0cfc055857d066e0aac870401389f606242598004802312dc002400b8afa160c00840058002001400c801700162d941808a9c80170bdc004804517722de423c83130e71001600580050932124c012804b000a002c24c80130982231a012c9c509822ea2002c067004a1a3c00240258026123a007c49506c21424016801d099a018c0cc85a3001e034200bc0030049003e1328576801300040048017006a00ac018823500861f340078367008d00c60158009006a00c4860803301d60134093804908aa0032019cfa70056002401a8031002e015410b836b006500ae004802b0266496a01ac017000215fa018c0310c0a17f401740318bfe005c02040098002)) (q (ReplayFast.packedGroup 3 0xc4c39e869d257a096c005817d0816196a009c017005e00442128ea3002616347b5801d005a3e646a9865b024e05440778335006d000e0018032805f00bc00840178006005a01ac0010031005e01984c1002d00460018034800f001c0084009800e0022005c007001500860038020806b001c4b44033800e269a018c00714b100ae00389b68053001c4fa4025800e2972011c00713a1006e0038a328033001c4f54017800e2b9a00ac0070051004e707858d242a3e62003c001000d004652880e7003e29440088a511292196c24a8887259a0f64087400993d617d451940078106005400480950bc6009c00180170026) (ReplayFast.packedGroup 2 0x2000c0708026800703740008059004d0006000800309860082000c01f002e004424a80010b2a0012000c011002e1254005800d096e006c21e8001002a001c0048019004646fc015400b802e00bc008840f0026007c24a800f0922001425b80310052009401a84b7003617b400b80110516))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28990 : (runProg 6 (evenMask 217) (s28990,get4 s28990 0) p28990).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H4_R1_H4_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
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
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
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
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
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
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  intro h28 h46 h64 h84 h94 h96 h100 h107 h111 h116
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u110 := (R u46 Z2348 46)
  have u47 := (R u111 Z2401 111)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u93 := (R u126 (R u96 (R u94 Z1530 94) 96) 126)
  have u90 := (R u126 (R u96 (R u94 Z1539 94) 96) 126)
  have u86 := (R u126 (R u96 (R u94 Z1541 94) 96) 126)
  have u78 := (R u126 (R u96 (R u94 Z1542 94) 96) 126)
  have good : Claims4 f s28990 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4288 u90 90),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z851 65),(R (R Z4996 u78 78) u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u111 (R u71 Z2018 71) 111),(R Z5424 u93 93),(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,⟨(R u121 Z3059 121),Z6955,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),(R Z4596 u107 107),(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨(R u7 Z1132 7),(R (R (R Z5079 u84 84) u90 90) u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2254,(R (R Z5673 u100 100) u107 107),Z2254,Z2254⟩,⟨Z3530,Z7173,Z3530,Z3530⟩⟩,⟨⟨(R u1 Z398 1),(R Z4779 u86 86),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u28 Z1409 28),(R Z5176 u84 84),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R u121 Z2544 121),Z5830,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3801,Z7587,Z3801,Z3801⟩⟩,⟨⟨Z581,Z4889,Z581,Z581⟩,⟨Z1787,(R (R Z5352 u90 90) u100 100),Z1787,Z1787⟩,⟨Z2827,Z6825,Z2827,Z2827⟩,(R Z4064 u78 78)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4346,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R (R Z916 u84 84) u86 86) u90 90),(R Z5013 u78 78),(R (R (R Z916 u84 84) u86 86) u90 90),(R (R (R Z916 u84 84) u86 86) u90 90)⟩,⟨Z2059,Z5462,Z2059,Z2059⟩,⟨(R (R Z3259 u125 125) u128 128),Z7042,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z4675,(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨(R u71 Z1171 71),(R Z5096 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2295,Z5709,Z2295,Z2295⟩,⟨Z3596,Z7266,Z3596,Z3596⟩⟩,⟨⟨Z462,(R Z4797 u90 90),Z462,Z462⟩,⟨(R u96 Z1585 96),(R (R (R Z5196 u86 86) u90 90) u100 100),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨Z2613,Z6715,Z2613,Z2613⟩,⟨Z3839,Z7777,Z3839,Z3839⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R (R Z4915 u78 78) u84 84),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨Z1833,(R Z5369 u90 90),Z1833,Z1833⟩,⟨Z2864,Z6869,Z2864,Z2864⟩,(R Z4114 u78 78)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4420 u93 93),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z967 u84 84),(R Z5034 u78 78),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u121 Z2117 121),(R Z5480 u107 107),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3384,Z7069,Z3384,Z3384⟩⟩,⟨⟨(R u71 Z325 71),(R Z4740 u78 78),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u57 Z1242 57),(R (R Z5133 u84 84) u100 100),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u62 (R u46 Z2367 46) 62),Z5737,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3658,Z7303,Z3658,Z3658⟩⟩,⟨⟨Z517,(R Z4838 u100 100),Z517,Z517⟩,⟨(R u65 Z1689 65),(R Z5219 u86 86),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2652,Z6741,Z2652,Z2652⟩,Z3884⟩,⟨⟨(R u7 Z722 7),(R (R Z4942 u78 78) u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1914,(R (R Z5386 u90 90) u107 107),Z1914,Z1914⟩,⟨(R u116 Z2910 116),Z6901,(R u116 Z2910 116),(R u116 Z2910 116)⟩,(R Z4164 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4554 u107 107),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1046,(R (R Z5058 u84 84) u86 86),Z1046,Z1046⟩,⟨Z2198,Z5508,Z2198,Z2198⟩,⟨Z3471,Z7100,Z3471,Z3471⟩⟩,⟨⟨(R u7 Z343 7),(R Z4757 u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1385,(R Z5152 u84 84),Z1385,Z1385⟩,⟨(R u46 Z2469 46),Z5777,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3722,Z7508,Z3722,Z3722⟩⟩,⟨⟨Z553,(R Z4859 u107 107),Z553,Z553⟩,⟨Z1743,(R Z5317 u90 90),Z1743,Z1743⟩,⟨Z2719,Z6789,Z2719,Z2719⟩,Z4012⟩,⟨⟨Z791,(R Z4959 u78 78),Z791,Z791⟩,⟨(R Z1973 u118 118),(R Z5404 u90 90),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z3018,Z6927,Z3018,Z3018⟩,(R Z4214 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4300 u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z859,(R (R Z5000 u78 78) u100 100),Z859,Z859⟩,⟨(R u111 (R u71 Z2023 71) 111),(R Z5444 u100 100),(R u111 (R u71 Z2023 71) 111),(R u111 (R u71 Z2023 71) 111)⟩,⟨(R u116 Z3105 116),Z6976,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4636,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1141 7),(R (R Z5083 u84 84) u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2258,(R Z5681 u100 100),Z2258,Z2258⟩,⟨Z3547,Z7203,Z3547,Z3547⟩⟩,⟨⟨(R u65 Z422 65),(R Z4784 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R u28 Z1420 28) u32 32),(R Z5181 u84 84),(R (R u28 Z1420 28) u32 32),(R (R u28 Z1420 28) u32 32)⟩,⟨(R u121 Z2551 121),Z5841,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3818,Z7605,Z3818,Z3818⟩⟩,⟨⟨Z590,Z4899,Z590,Z590⟩,⟨(R Z1814 u100 100),(R (R Z5356 u90 90) u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2848,Z6835,Z2848,Z2848⟩,(R Z4080 u78 78)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4362,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z935,(R Z5017 u78 78),Z935,Z935⟩,⟨Z2072,Z5467,Z2072,Z2072⟩,⟨Z3326,Z7049,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z306 7),Z4703,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1177,(R Z5100 u84 84),Z1177,Z1177⟩,⟨(R u111 Z2334 111),Z5714,(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨Z3613,Z7274,Z3613,Z3613⟩⟩,⟨⟨(R Z488 u78 78),Z4803,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1597,(R (R Z5201 u86 86) u90 90),Z1597,Z1597⟩,⟨(R Z2637 u52 52),Z6720,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3859,Z7799,Z3859,Z3859⟩⟩,⟨⟨Z654,(R (R Z4920 u78 78) u84 84),Z654,Z654⟩,⟨Z1871,(R Z5374 u90 90),Z1871,Z1871⟩,⟨Z2869,Z6886,Z2869,Z2869⟩,(R (R Z4124 u84 84) u86 86)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4476 u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u28 Z972 28),(R Z5038 u78 78),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R Z2131 u107 107),Z5487,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3390,Z7074,Z3390,Z3390⟩⟩,⟨⟨(R u71 Z329 71),(R Z4744 u78 78),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z5137 u84 84) u100 100),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u111 Z2431 111),Z5752,(R u111 Z2431 111),(R u111 Z2431 111)⟩,⟨Z3670,Z7404,Z3670,Z3670⟩⟩,⟨⟨Z525,(R Z4842 u100 100),Z525,Z525⟩,⟨(R u65 Z1698 65),(R (R Z5255 u86 86) u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2658,Z6750,Z2658,Z2658⟩,(R Z3976 u78 78)⟩,⟨⟨(R u111 (R u71 Z740 71) 111),(R (R Z4946 u78 78) u90 90),(R u111 (R u71 Z740 71) 111),(R u111 (R u71 Z740 71) 111)⟩,⟨Z1922,(R Z5390 u90 90),Z1922,Z1922⟩,⟨(R (R Z2928 u118 118) u128 128),Z6906,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩,(R Z4172 u84 84)⟩⟩,⟨⟨⟨Z156,Z4566,Z156,Z156⟩,⟨(R Z1072 u86 86),(R (R (R Z5064 u84 84) u86 86) u107 107),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2242,(R Z5549 u93 93),Z2242,Z2242⟩,⟨Z3500,Z7121,Z3500,Z3500⟩⟩,⟨⟨(R u71 Z363 71),(R Z4761 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1389 u92 92),(R Z5156 u84 84),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u111 Z2487 111),(R Z5789 u107 107),(R u111 Z2487 111),(R u111 Z2487 111)⟩,⟨Z3762,Z7518,Z3762,Z3762⟩⟩,⟨⟨(R u28 Z558 28),Z4863,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨Z1756,(R Z5321 u90 90),Z1756,Z1756⟩,⟨(R (R Z2744 u54 54) u61 61),Z6795,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z4022⟩,⟨⟨(R u96 Z803 96),(R Z4963 u78 78),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1977,(R Z5408 u90 90),Z1977,Z1977⟩,⟨(R u57 Z3022 57),Z6933,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4236 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4316 u93 93),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z879,(R Z5004 u78 78),Z879,Z879⟩,⟨Z2042,(R Z5448 u100 100),Z2042,Z2042⟩,⟨(R (R Z3233 u61 61) u64 64),Z7001,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4652,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1148 7),(R (R Z5087 u84 84) u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2262,(R Z5691 u100 100),Z2262,Z2262⟩,⟨Z3564,Z7222,Z3564,Z3564⟩⟩,⟨⟨(R u65 Z430 65),(R Z4789 u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1553,(R Z5185 u84 84),Z1553,Z1553⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z5852,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3825,Z7623,Z3825,Z3825⟩⟩,⟨⟨(R Z597 u92 92),(R (R (R Z4905 u78 78) u84 84) u90 90),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨Z1819,(R (R Z5360 u90 90) u100 100),Z1819,Z1819⟩,⟨Z2854,Z6852,Z2854,Z2854⟩,(R Z4092 u78 78)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4388 u93 93) u107 107),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z942,(R (R Z5021 u78 78) u107 107),Z942,Z942⟩,⟨(R Z2079 u100 100),Z5471,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z3352,Z7057,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z316 7),Z4724,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1195,(R (R Z5108 u84 84) u93 93),Z1195,Z1195⟩,⟨(R u62 (R u46 Z2351 46) 62),Z5727,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3639,Z7293,Z3639,Z3639⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),Z4807,(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨(R u96 (R u94 Z1635 94) 96),(R (R Z5206 u86 86) u90 90),(R u96 (R u94 Z1635 94) 96),(R u96 (R u94 Z1635 94) 96)⟩,⟨(R u116 Z2643 116),Z6727,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3863,Z7826,Z3863,Z3863⟩⟩,⟨⟨(R u46 Z665 46),(R (R Z4927 u78 78) u86 86),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1895,(R Z5378 u90 90),Z1895,Z1895⟩,⟨Z2875,Z6890,Z2875,Z2875⟩,(R (R Z4136 u84 84) u93 93)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4494 u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u28 Z978 28),(R Z5045 u78 78),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R Z2160 u58 58),Z5491,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3425,Z7081,Z3425,Z3425⟩⟩,⟨⟨(R u71 Z333 71),(R Z4748 u78 78),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u28 Z1346 28),(R Z5141 u84 84),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u111 Z2443 111),Z5761,(R u111 Z2443 111),(R u111 Z2443 111)⟩,⟨Z3696,Z7490,Z3696,Z3696⟩⟩,⟨⟨(R Z543 u107 107),(R Z4848 u100 100),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨(R u65 Z1704 65),(R Z5293 u86 86),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 Z2694 116),Z6756,(R u116 Z2694 116),(R u116 Z2694 116)⟩,(R Z3986 u90 90)⟩,⟨⟨(R u71 Z748 71),(R (R Z4950 u78 78) u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u46 Z1926 46),(R Z5395 u90 90),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6917,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4180 u84 84)⟩⟩,⟨⟨⟨Z164,Z4576,Z164,Z164⟩,⟨Z1079,(R (R Z5069 u84 84) u86 86),Z1079,Z1079⟩,⟨Z2246,(R (R Z5654 u100 100) u107 107),Z2246,Z2246⟩,⟨Z3506,Z7146,Z3506,Z3506⟩⟩,⟨⟨(R u71 Z367 71),(R Z4765 u84 84),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1393,(R (R Z5163 u84 84) u107 107),Z1393,Z1393⟩,⟨Z2507,(R Z5797 u107 107),Z2507,Z2507⟩,⟨Z3778,Z7557,Z3778,Z3778⟩⟩,⟨⟨Z564,Z4867,Z564,Z564⟩,⟨(R Z1760 u100 100),(R Z5325 u90 90),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2764,Z6802,Z2764,Z2764⟩,Z4036⟩,⟨⟨(R u1 Z814 1),(R (R Z4969 u78 78) u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u7 Z1990 7),(R Z5413 u90 90),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3032 57),Z6938,(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4252 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4334 u107 107),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R (R Z912 u84 84) u86 86) u90 90),(R Z5009 u78 78),(R (R (R Z912 u84 84) u86 86) u90 90),(R (R (R Z912 u84 84) u86 86) u90 90)⟩,⟨Z2052,(R Z5453 u100 100),Z2052,Z2052⟩,⟨(R u111 Z3254 111),Z7037,(R u111 Z3254 111),(R u111 Z3254 111)⟩⟩,⟨⟨Z269,Z4662,Z269,Z269⟩,⟨(R u71 Z1163 71),(R Z5092 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2287,(R Z5701 u100 100),Z2287,Z2287⟩,⟨Z3585,Z7244,Z3585,Z3585⟩⟩,⟨⟨Z452,(R Z4793 u90 90),Z452,Z452⟩,⟨(R Z1577 u32 32),(R Z5190 u84 84),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨(R u116 Z2589 116),Z5868,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3829,Z7681,Z3829,Z3829⟩⟩,⟨⟨Z615,(R (R Z4911 u78 78) u84 84),Z615,Z615⟩,⟨Z1825,(R (R Z5364 u90 90) u107 107),Z1825,Z1825⟩,⟨Z2859,Z6859,Z2859,Z2859⟩,(R Z4104 u78 78)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4404 u93 93),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z958,(R Z5030 u78 78),Z958,Z958⟩,⟨(R u57 Z2086 57),(R Z5475 u107 107),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3359,Z7063,Z3359,Z3359⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4735 u78 78) u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u96 Z1217 96),(R (R (R Z5129 u84 84) u100 100) u107 107),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u62 (R u46 Z2360 46) 62),Z5731,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3647,Z7298,Z3647,Z3647⟩⟩,⟨⟨Z503,(R Z4815 u93 93),Z503,Z503⟩,⟨Z1659,(R Z5215 u86 86),Z1659,Z1659⟩,⟨(R u116 Z2647 116),Z6734,(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3880⟩,⟨⟨(R u7 Z710 7),(R (R Z4937 u78 78) u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1900,(R (R Z5382 u90 90) u107 107),Z1900,Z1900⟩,⟨Z2888,Z6895,Z2888,Z2888⟩,(R Z4152 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4524,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u28 Z987 28),(R Z5054 u78 78),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R (R Z2183 u110 110) u122 122),Z5498,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨Z3443,Z7088,Z3443,Z3443⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4752 u84 84) u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1378,(R (R Z5148 u84 84) u107 107),Z1378,Z1378⟩,⟨(R u111 Z2451 111),Z5770,(R u111 Z2451 111),(R u111 Z2451 111)⟩,⟨Z3716,Z7495,Z3716,Z3716⟩⟩,⟨⟨Z548,Z4854,Z548,Z548⟩,⟨Z1726,(R Z5312 u86 86),Z1726,Z1726⟩,⟨(R u116 (R (R Z2715 u84 84) u100 100) 116),Z6764,(R u116 (R (R Z2715 u84 84) u100 100) 116),(R u116 (R (R Z2715 u84 84) u100 100) 116)⟩,(R Z3996 u93 93)⟩,⟨⟨Z771,(R Z4955 u78 78),Z771,Z771⟩,⟨Z1951,(R Z5399 u90 90),Z1951,Z1951⟩,⟨(R u121 Z2961 121),Z6923,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4192 u86 86) u90 90)⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4588,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R (R Z5074 u84 84) u90 90) u93 93),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2250,(R Z5664 u100 100),Z2250,Z2250⟩,⟨Z3522,Z7154,Z3522,Z3522⟩⟩,⟨⟨Z386,(R Z4773 u86 86),Z386,Z386⟩,⟨(R u28 Z1402 28),(R Z5171 u84 84),(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨(R u121 Z2535 121),(R Z5816 u107 107),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3784,Z7580,Z3784,Z3784⟩⟩,⟨⟨Z574,(R Z4875 u107 107),Z574,Z574⟩,⟨(R Z1764 u100 100),(R (R Z5332 u90 90) u93 93),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R (R Z2770 u118 118) u125 125),Z6811,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,(R (R Z4056 u78 78) u86 86)⟩,⟨⟨(R u65 Z843 65),(R (R Z4992 u78 78) u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u71 Z2010 71),(R Z5417 u90 90),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z3046 121),Z6946,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4274 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4292 u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z853 65),(R (R Z4997 u78 78) u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u71 Z2019 71),(R Z5427 u93 93),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z3069 u107 107),Z6964,(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨Z194,(R Z4603 u107 107),Z194,Z194⟩,⟨(R u7 Z1135 7),(R (R Z5080 u84 84) u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2255,(R (R Z5675 u100 100) u107 107),Z2255,Z2255⟩,⟨Z3534,Z7188,Z3534,Z3534⟩⟩,⟨⟨(R u65 Z415 65),(R Z4781 u86 86),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u28 Z1410 28),(R Z5177 u84 84),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R u121 Z2547 121),Z5833,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3803,Z7598,Z3803,Z3803⟩⟩,⟨⟨Z583,Z4892,Z583,Z583⟩,⟨Z1788,(R (R Z5353 u90 90) u100 100),Z1788,Z1788⟩,⟨Z2830,Z6831,Z2830,Z2830⟩,(R (R Z4068 u78 78) u93 93)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4350,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z917,(R Z5014 u78 78),Z917,Z917⟩,⟨Z2064,(R Z5464 u107 107),Z2064,Z2064⟩,⟨Z3318,Z7044,Z3318,Z3318⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z4688,(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R u71 Z1172 71),(R Z5097 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u46 Z2304 46),Z5710,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3609,Z7267,Z3609,Z3609⟩⟩,⟨⟨Z470,(R Z4798 u90 90),Z470,Z470⟩,⟨(R u96 Z1586 96),(R (R Z5197 u86 86) u90 90),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨Z2632,Z6716,Z2632,Z2632⟩,⟨Z3840,Z7778,Z3840,Z3840⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R (R Z4916 u78 78) u84 84),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨Z1836,(R Z5371 u90 90),Z1836,Z1836⟩,⟨Z2865,Z6874,Z2865,Z2865⟩,(R Z4115 u78 78)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4469 u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z968 u84 84),(R Z5035 u78 78),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u121 Z2119 121),Z5481,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3385,Z7070,Z3385,Z3385⟩⟩,⟨⟨(R u71 Z326 71),(R Z4741 u78 78),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u57 Z1248 57),(R (R Z5134 u84 84) u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u62 (R u46 Z2368 46) 62),Z5741,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3661,Z7307,Z3661,Z3661⟩⟩,⟨⟨Z518,(R Z4839 u100 100),Z518,Z518⟩,⟨(R u65 Z1692 65),(R Z5221 u86 86),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2655,Z6743,Z2655,Z2655⟩,Z3885⟩,⟨⟨(R u71 Z733 71),(R (R (R Z4943 u78 78) u90 90) u107 107),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1919,(R (R Z5387 u90 90) u107 107),Z1919,Z1919⟩,⟨(R u116 Z2911 116),Z6902,(R u116 Z2911 116),(R u116 Z2911 116)⟩,(R Z4166 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4560,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1049,(R (R (R Z5061 u84 84) u86 86) u100 100),Z1049,Z1049⟩,⟨(R Z2210 u47 47),(R (R (R Z5523 u93 93) u100 100) u107 107),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3472,Z7107,Z3472,Z3472⟩⟩,⟨⟨(R u7 Z344 7),(R Z4758 u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1386,(R Z5153 u84 84),Z1386,Z1386⟩,⟨Z2472,Z5781,Z2472,Z2472⟩,⟨Z3735,Z7514,Z3735,Z3735⟩⟩,⟨⟨(R u28 Z554 28),Z4860,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1744,(R (R Z5318 u90 90) u107 107),Z1744,Z1744⟩,⟨Z2735,Z6792,Z2735,Z2735⟩,(R Z4014 u107 107)⟩,⟨⟨(R u96 Z794 96),(R Z4960 u78 78),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z5405 u90 90),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u57 Z3019 57),Z6928,(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4216 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4306 u90 90),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z864,(R (R Z5001 u78 78) u100 100),Z864,Z864⟩,⟨Z2030,(R (R Z5445 u100 100) u107 107),Z2030,Z2030⟩,⟨(R (R (R Z3120 u92 92) u122 122) u128 128),Z6977,(R (R (R Z3120 u92 92) u122 122) u128 128),(R (R (R Z3120 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4644,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1143 7),(R (R Z5084 u84 84) u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2259,(R Z5685 u100 100),Z2259,Z2259⟩,⟨Z3548,Z7204,Z3548,Z3548⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4785 u90 90) u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1461,(R Z5182 u84 84),Z1461,Z1461⟩,⟨Z2556,Z5845,Z2556,Z2556⟩,⟨Z3821,Z7607,Z3821,Z3821⟩⟩,⟨⟨(R Z593 u92 92),Z4901,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R (R Z1815 u100 100) u107 107),(R (R Z5357 u90 90) u100 100),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z2850,Z6838,Z2850,Z2850⟩,(R Z4082 u78 78)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4364,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z938,(R Z5018 u78 78),Z938,Z938⟩,⟨Z2076,Z5468,Z2076,Z2076⟩,⟨Z3328,Z7054,Z3328,Z3328⟩⟩,⟨⟨(R u7 Z308 7),Z4707,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1182,(R Z5101 u84 84),Z1182,Z1182⟩,⟨(R u111 Z2336 111),Z5715,(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨Z3620,Z7278,Z3620,Z3620⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R Z4804 u107 107),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨Z1598,(R (R Z5202 u86 86) u90 90),Z1598,Z1598⟩,⟨(R Z2638 u52 52),Z6723,(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3860,Z7804,Z3860,Z3860⟩⟩,⟨⟨Z657,(R (R (R Z4921 u78 78) u86 86) u90 90),Z657,Z657⟩,⟨Z1879,(R Z5375 u90 90),Z1879,Z1879⟩,⟨Z2872,Z6887,Z2872,Z2872⟩,(R (R Z4126 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4480 u100 100) u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z973,(R Z5039 u78 78),Z973,Z973⟩,⟨Z2136,Z5488,Z2136,Z2136⟩,⟨Z3415,Z7075,Z3415,Z3415⟩⟩,⟨⟨(R u71 Z330 71),(R Z4745 u78 78),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u28 Z1302 28),(R Z5138 u84 84),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u111 Z2435 111),(R Z5754 u107 107),(R u111 Z2435 111),(R u111 Z2435 111)⟩,⟨Z3689,Z7412,Z3689,Z3689⟩⟩,⟨⟨Z531,(R Z4843 u100 100),Z531,Z531⟩,⟨(R u65 Z1700 65),(R Z5270 u86 86),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2659,Z6751,Z2659,Z2659⟩,(R Z3978 u84 84)⟩,⟨⟨(R u71 Z742 71),(R (R Z4947 u78 78) u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1923,(R Z5391 u90 90),Z1923,Z1923⟩,⟨(R u57 Z2939 57),Z6909,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4176 u84 84)⟩⟩,⟨⟨⟨Z161,Z4568,Z161,Z161⟩,⟨(R (R Z1073 u86 86) u93 93),(R (R Z5066 u84 84) u86 86),(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,⟨Z2243,(R (R Z5552 u93 93) u107 107),Z2243,Z2243⟩,⟨Z3501,Z7123,Z3501,Z3501⟩⟩,⟨⟨(R u71 Z364 71),(R Z4762 u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1390 u92 92),(R (R Z5157 u84 84) u107 107),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u111 Z2489 111),(R Z5791 u107 107),(R u111 Z2489 111),(R u111 Z2489 111)⟩,⟨Z3763,Z7539,Z3763,Z3763⟩⟩,⟨⟨(R u28 Z560 28),Z4864,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1757,(R Z5322 u90 90),Z1757,Z1757⟩,⟨Z2757,Z6798,Z2757,Z2757⟩,Z4026⟩,⟨⟨(R u96 Z804 96),(R Z4964 u78 78),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u7 Z1981 7),(R Z5410 u90 90),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3029 57),Z6934,(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4240 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4322 u100 100),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z882,(R Z5005 u78 78),Z882,Z882⟩,⟨Z2044,(R Z5449 u100 100),Z2044,Z2044⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),Z7011,(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4654,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1149 7),(R (R Z5088 u84 84) u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2280,(R Z5695 u100 100),Z2280,Z2280⟩,⟨Z3566,Z7226,Z3566,Z3566⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4790 u90 90) u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1566,(R Z5186 u84 84),Z1566,Z1566⟩,⟨(R (R Z2584 u52 52) u58 58),Z5860,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3826,Z7639,Z3826,Z3826⟩⟩,⟨⟨(R Z598 u92 92),(R (R Z4906 u78 78) u84 84),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨Z1820,(R (R Z5361 u90 90) u100 100),Z1820,Z1820⟩,⟨Z2855,Z6856,Z2855,Z2855⟩,(R Z4096 u78 78)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4396 u93 93),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z943,(R (R Z5027 u78 78) u107 107),Z943,Z943⟩,⟨(R Z2081 u100 100),Z5472,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z3353,Z7059,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z317 7),Z4732,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1203 u32 32),(R (R Z5113 u84 84) u93 93),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u62 (R u46 Z2354 46) 62),Z5728,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3642,Z7294,Z3642,Z3642⟩⟩,⟨⟨Z493,Z4810,Z493,Z493⟩,⟨(R u96 Z1640 96),(R (R Z5207 u86 86) u90 90),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u116 Z2644 116),Z6731,(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3866⟩,⟨⟨(R u46 Z670 46),(R (R Z4930 u78 78) u86 86),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1897,(R Z5379 u90 90),Z1897,Z1897⟩,⟨Z2876,Z6892,Z2876,Z2876⟩,(R (R Z4142 u84 84) u100 100)⟩⟩,⟨⟨⟨Z87,(R Z4495 u100 100),Z87,Z87⟩,⟨(R u28 Z981 28),(R Z5049 u78 78),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z2164,Z5492,Z2164,Z2164⟩,⟨Z3427,Z7083,Z3427,Z3427⟩⟩,⟨⟨Z334,(R Z4749 u78 78),Z334,Z334⟩,⟨(R u28 Z1347 28),(R Z5142 u84 84),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R u111 (R Z2448 u107 107) 111),Z5766,(R u111 (R Z2448 u107 107) 111),(R u111 (R Z2448 u107 107) 111)⟩,⟨Z3707,Z7492,Z3707,Z3707⟩⟩,⟨⟨(R Z544 u107 107),Z4849,(R Z544 u107 107),(R Z544 u107 107)⟩,⟨Z1712,(R Z5296 u86 86),Z1712,Z1712⟩,⟨(R u116 Z2697 116),Z6757,(R u116 Z2697 116),(R u116 Z2697 116)⟩,(R Z3988 u90 90)⟩,⟨⟨(R u111 (R u71 Z749 71) 111),(R (R Z4951 u78 78) u90 90),(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,⟨Z1928,(R Z5396 u90 90),Z1928,Z1928⟩,⟨(R u121 Z2955 121),Z6918,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4182 u84 84)⟩⟩,⟨⟨⟨Z165,Z4578,Z165,Z165⟩,⟨Z1082,(R (R Z5071 u84 84) u86 86),Z1082,Z1082⟩,⟨Z2247,(R Z5655 u100 100),Z2247,Z2247⟩,⟨Z3517,Z7147,Z3517,Z3517⟩⟩,⟨⟨(R u71 Z368 71),(R Z4766 u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u28 Z1396 28),(R (R Z5164 u84 84) u107 107),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R u57 Z2509 57),(R Z5800 u107 107),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3780,Z7567,Z3780,Z3780⟩⟩,⟨⟨(R u28 Z565 28),(R Z4869 u107 107),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R Z1761 u100 100),(R Z5326 u90 90),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R (R Z2766 u118 118) u125 125),Z6807,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,Z4038⟩,⟨⟨(R u1 Z817 1),(R (R Z4972 u78 78) u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u7 Z1993 7),(R Z5414 u90 90),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3033 57),Z6939,(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4254 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4340,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z913 u84 84) u86 86),(R Z5010 u78 78),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z2053,Z5454,Z2053,Z2053⟩,⟨Z3255,Z7038,Z3255,Z3255⟩⟩,⟨⟨Z286,Z4666,Z286,Z286⟩,⟨(R u71 Z1165 71),(R (R Z5093 u84 84) u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2290 u100 100) u107 107),(R Z5702 u100 100),(R (R Z2290 u100 100) u107 107),(R (R Z2290 u100 100) u107 107)⟩,⟨Z3589,Z7260,Z3589,Z3589⟩⟩,⟨⟨Z453,(R Z4794 u90 90),Z453,Z453⟩,⟨(R Z1578 u32 32),(R Z5191 u84 84),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R u116 Z2590 116),Z5869,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3830,Z7707,Z3830,Z3830⟩⟩,⟨⟨Z625,(R (R (R Z4912 u78 78) u84 84) u107 107),Z625,Z625⟩,⟨Z1827,(R Z5365 u90 90),Z1827,Z1827⟩,⟨Z2860,Z6862,Z2860,Z2860⟩,(R Z4108 u78 78)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4408 u93 93),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z961,(R Z5031 u78 78),Z961,Z961⟩,⟨(R u57 Z2089 57),(R Z5476 u107 107),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3373,Z7064,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z321 71),(R Z4736 u78 78),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u96 Z1228 96),(R (R Z5130 u84 84) u100 100),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u62 (R u46 Z2362 46) 62),Z5734,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3649,Z7299,Z3649,Z3649⟩⟩,⟨⟨Z506,(R Z4816 u93 93),Z506,Z506⟩,⟨(R u1 Z1663 1),(R Z5216 u86 86),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 Z2648 116),Z6736,(R u116 Z2648 116),(R u116 Z2648 116)⟩,Z3881⟩,⟨⟨(R u7 Z713 7),(R (R (R Z4938 u78 78) u90 90) u93 93),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1902,(R (R Z5383 u90 90) u107 107),Z1902,Z1902⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6896,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,(R (R Z4154 u84 84) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4528,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1023,(R Z5055 u78 78),Z1023,Z1023⟩,⟨(R (R Z2185 u110 110) u122 122),Z5500,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3446,Z7090,Z3446,Z3446⟩⟩,⟨⟨(R u7 Z340 7),(R Z4753 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1379,(R Z5149 u84 84),Z1379,Z1379⟩,⟨(R u111 (R Z2452 u107 107) 111),Z5771,(R u111 (R Z2452 u107 107) 111),(R u111 (R Z2452 u107 107) 111)⟩,⟨Z3718,Z7496,Z3718,Z3718⟩⟩,⟨⟨(R u28 Z549 28),Z4855,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1729,(R (R Z5313 u90 90) u93 93),Z1729,Z1729⟩,⟨(R u116 (R (R Z2716 u84 84) u100 100) 116),Z6779,(R u116 (R (R Z2716 u84 84) u100 100) 116),(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩,(R Z4002 u100 100)⟩,⟨⟨(R Z779 u32 32),(R Z4956 u78 78),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1954,(R Z5400 u90 90),Z1954,Z1954⟩,⟨(R u121 Z2962 121),Z6924,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4196 u86 86)⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z4590 u107 107),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R (R Z5076 u84 84) u90 90) u100 100),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2251,(R Z5665 u100 100),Z2251,Z2251⟩,⟨Z3524,Z7157,Z3524,Z3524⟩⟩,⟨⟨Z387,(R Z4774 u86 86),Z387,Z387⟩,⟨(R u28 Z1403 28),(R Z5172 u84 84),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R u121 Z2538 121),Z5817,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3786,Z7581,Z3786,Z3786⟩⟩,⟨⟨Z576,Z4876,Z576,Z576⟩,⟨Z1765,(R (R Z5333 u90 90) u93 93),Z1765,Z1765⟩,⟨(R Z2771 u125 125),Z6813,(R Z2771 u125 125),(R Z2771 u125 125)⟩,(R (R Z4058 u78 78) u90 90)⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4993 u78 78) u100 100) u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u111 (R u71 Z2012 71) 111),(R (R Z5419 u93 93) u100 100),(R u111 (R u71 Z2012 71) 111),(R u111 (R u71 Z2012 71) 111)⟩,⟨(R u121 Z3048 121),Z6947,(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R Z4276 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4295 u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z854 65),(R (R Z4998 u78 78) u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u111 (R u71 Z2021 71) 111),(R Z5429 u93 93),(R u111 (R u71 Z2021 71) 111),(R u111 (R u71 Z2021 71) 111)⟩,⟨Z3071,Z6967,Z3071,Z3071⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4624,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1137 7),(R (R Z5081 u84 84) u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2256,(R (R Z5678 u100 100) u107 107),Z2256,Z2256⟩,⟨Z3545,Z7198,Z3545,Z3545⟩⟩,⟨⟨(R u65 Z418 65),(R Z4782 u86 86),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u28 Z1414 28),(R Z5178 u84 84),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u121 Z2548 121),Z5837,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3805,Z7600,Z3805,Z3805⟩⟩,⟨⟨Z585,Z4896,Z585,Z585⟩,⟨Z1791,(R (R (R Z5354 u90 90) u100 100) u107 107),Z1791,Z1791⟩,⟨Z2836,Z6832,Z2836,Z2836⟩,(R (R Z4074 u78 78) u100 100)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4356,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z921,(R Z5015 u78 78),Z921,Z921⟩,⟨Z2070,Z5465,Z2070,Z2070⟩,⟨Z3319,Z7045,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z304 7),Z4695,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1174 71),(R Z5098 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2321 u47 47) u61 61),Z5712,(R (R Z2321 u47 47) u61 61),(R (R Z2321 u47 47) u61 61)⟩,⟨Z3610,Z7268,Z3610,Z3610⟩⟩,⟨⟨Z481,(R Z4801 u100 100),Z481,Z481⟩,⟨(R u96 Z1588 96),(R (R Z5198 u86 86) u90 90),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R Z2634 u52 52),Z6717,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3854,Z7787,Z3854,Z3854⟩⟩,⟨⟨(R Z651 u93 93),(R (R Z4918 u78 78) u84 84),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R Z1839 u52 52),(R Z5372 u90 90),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2866,Z6884,Z2866,Z2866⟩,(R Z4116 u78 78)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4472 u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z969,(R Z5036 u78 78),Z969,Z969⟩,⟨(R u121 Z2126 121),Z5482,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3386,Z7071,Z3386,Z3386⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4742 u78 78) u107 107),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 Z1276 121),(R (R Z5135 u84 84) u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u111 Z2429 111),Z5745,(R u111 Z2429 111),(R u111 Z2429 111)⟩,⟨Z3663,Z7398,Z3663,Z3663⟩⟩,⟨⟨Z519,(R (R Z4840 u100 100) u107 107),Z519,Z519⟩,⟨(R u65 Z1694 65),(R (R Z5247 u86 86) u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2656,Z6744,Z2656,Z2656⟩,(R Z3927 u100 100)⟩,⟨⟨(R u71 Z736 71),(R (R Z4944 u78 78) u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1920,(R (R Z5388 u90 90) u107 107),Z1920,Z1920⟩,⟨Z2914,Z6903,Z2914,Z2914⟩,(R Z4168 u84 84)⟩⟩,⟨⟨⟨Z141,Z4562,Z141,Z141⟩,⟨Z1062,(R (R Z5062 u84 84) u86 86),Z1062,Z1062⟩,⟨(R Z2212 u47 47),(R (R Z5529 u93 93) u100 100),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3473,Z7113,Z3473,Z3473⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4759 u84 84) u107 107),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1387,(R Z5154 u84 84),Z1387,Z1387⟩,⟨(R (R Z2479 u47 47) u64 64),Z5784,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3741,Z7515,Z3741,Z3741⟩⟩,⟨⟨Z555,Z4861,Z555,Z555⟩,⟨Z1746,(R Z5319 u90 90),Z1746,Z1746⟩,⟨(R (R Z2740 u54 54) u61 61),Z6793,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R Z4016 u107 107)⟩,⟨⟨(R u96 Z801 96),(R Z4961 u78 78),(R u96 Z801 96),(R u96 Z801 96)⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z5406 u90 90),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u57 Z3020 57),Z6931,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4228 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4308 u90 90),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z875,(R Z5002 u78 78),Z875,Z875⟩,⟨Z2035,(R Z5446 u100 100),Z2035,Z2035⟩,⟨Z3211,Z6978,Z3211,Z3211⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4648,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1145 7),(R (R Z5085 u84 84) u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2260,(R Z5687 u100 100),Z2260,Z2260⟩,⟨Z3550,Z7211,Z3550,Z3550⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4787 u90 90) u100 100),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5183 u84 84),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2560,Z5848,Z2560,Z2560⟩,⟨Z3823,Z7613,Z3823,Z3823⟩⟩,⟨⟨(R Z595 u92 92),Z4903,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R (R Z1816 u100 100) u107 107),(R (R Z5358 u90 90) u100 100),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨Z2852,Z6849,Z2852,Z2852⟩,(R Z4084 u78 78)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4376 u93 93) u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z940,(R Z5019 u78 78),Z940,Z940⟩,⟨(R Z2077 u100 100),Z5469,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨Z3335,Z7055,Z3335,Z3335⟩⟩,⟨⟨(R u7 Z314 7),Z4716,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1183,(R (R Z5105 u84 84) u93 93),Z1183,Z1183⟩,⟨Z2339,Z5716,Z2339,Z2339⟩,⟨Z3633,Z7283,Z3633,Z3633⟩⟩,⟨⟨(R Z490 u90 90),Z4805,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R Z1605 u93 93),(R (R Z5203 u86 86) u90 90),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R u116 Z2640 116),Z6725,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3861,Z7808,Z3861,Z3861⟩⟩,⟨⟨(R u46 Z659 46),(R (R Z4922 u78 78) u86 86),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨Z1893,(R Z5376 u90 90),Z1893,Z1893⟩,⟨Z2873,Z6888,Z2873,Z2873⟩,(R (R Z4128 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4484 u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u28 Z975 28),(R Z5040 u78 78),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u46 Z2143 46),Z5489,(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨Z3422,Z7077,Z3422,Z3422⟩⟩,⟨⟨(R u71 Z331 71),(R Z4746 u78 78),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z5139 u84 84) u107 107),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u111 Z2437 111),(R Z5759 u107 107),(R u111 Z2437 111),(R u111 Z2437 111)⟩,⟨Z3690,Z7470,Z3690,Z3690⟩⟩,⟨⟨Z540,(R Z4846 u100 100),Z540,Z540⟩,⟨(R u65 Z1701 65),(R Z5275 u86 86),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2665,Z6752,Z2665,Z2665⟩,(R Z3980 u84 84)⟩,⟨⟨(R u71 Z745 71),(R (R Z4948 u78 78) u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1924,(R Z5393 u90 90),Z1924,Z1924⟩,⟨(R u57 Z2945 57),Z6911,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4178 u84 84)⟩⟩,⟨⟨⟨Z162,Z4570,Z162,Z162⟩,⟨(R (R Z1074 u86 86) u93 93),(R (R Z5067 u84 84) u86 86),(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨Z2244,(R Z5570 u93 93),Z2244,Z2244⟩,⟨Z3503,Z7124,Z3503,Z3503⟩⟩,⟨⟨(R u71 Z365 71),(R Z4763 u84 84),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1391 u92 92),(R (R Z5158 u84 84) u107 107),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2498,(R Z5794 u107 107),Z2498,Z2498⟩,⟨Z3775,Z7547,Z3775,Z3775⟩⟩,⟨⟨(R u28 Z562 28),Z4865,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨Z1758,(R Z5323 u90 90),Z1758,Z1758⟩,⟨Z2758,Z6799,Z2758,Z2758⟩,Z4028⟩,⟨⟨(R Z806 u78 78),(R Z4965 u78 78),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R u7 Z1984 7),(R Z5411 u90 90),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3030 57),Z6935,(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R Z4244 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4330,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z884,(R Z5007 u78 78),Z884,Z884⟩,⟨Z2047,(R Z5451 u100 100),Z2047,Z2047⟩,⟨(R (R (R Z3235 u47 47) u61 61) u64 64),Z7012,(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z247,Z4655,Z247,Z247⟩,⟨(R u71 Z1158 71),(R (R Z5090 u84 84) u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2281,(R Z5698 u100 100),Z2281,Z2281⟩,⟨Z3568,Z7227,Z3568,Z3568⟩⟩,⟨⟨Z436,(R Z4791 u90 90),Z436,Z436⟩,⟨Z1569,(R Z5187 u84 84),Z1569,Z1569⟩,⟨(R (R Z2585 u54 54) u58 58),Z5864,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3827,Z7659,Z3827,Z3827⟩⟩,⟨⟨Z599,(R (R (R Z4909 u78 78) u84 84) u100 100),Z599,Z599⟩,⟨Z1822,(R (R Z5362 u90 90) u100 100),Z1822,Z1822⟩,⟨Z2856,Z6857,Z2856,Z2856⟩,(R Z4100 u78 78)⟩⟩,⟨⟨⟨Z35,(R Z4400 u93 93),Z35,Z35⟩,⟨Z954,(R (R Z5028 u78 78) u107 107),Z954,Z954⟩,⟨(R Z2082 u100 100),(R Z5473 u107 107),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨Z3355,Z7060,Z3355,Z3355⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4733 u78 78) u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1205,(R (R Z5127 u84 84) u100 100),Z1205,Z1205⟩,⟨(R u62 (R u46 Z2356 46) 62),Z5729,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3644,Z7295,Z3644,Z3644⟩⟩,⟨⟨Z499,Z4811,Z499,Z499⟩,⟨(R u96 (R u94 Z1646 94) 96),(R (R Z5210 u86 86) u100 100),(R u96 (R u94 Z1646 94) 96),(R u96 (R u94 Z1646 94) 96)⟩,⟨(R u116 Z2645 116),Z6732,(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3868⟩,⟨⟨Z705,(R (R Z4931 u78 78) u86 86),Z705,Z705⟩,⟨Z1898,(R Z5380 u90 90),Z1898,Z1898⟩,⟨Z2877,Z6893,Z2877,Z2877⟩,(R (R Z4144 u84 84) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4500 u100 100),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z982,(R Z5050 u78 78),Z982,Z982⟩,⟨Z2166,Z5493,Z2166,Z2166⟩,⟨Z3428,Z7084,Z3428,Z3428⟩⟩,⟨⟨(R u7 Z335 7),(R Z4750 u78 78),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u28 Z1349 28),(R Z5146 u84 84),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u111 (R Z2449 u107 107) 111),Z5768,(R u111 (R Z2449 u107 107) 111),(R u111 (R Z2449 u107 107) 111)⟩,⟨Z3712,Z7493,Z3712,Z3712⟩⟩,⟨⟨(R Z545 u107 107),(R Z4850 u107 107),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1723,(R Z5302 u86 86),Z1723,Z1723⟩,⟨(R u116 Z2703 116),Z6759,(R u116 Z2703 116),(R u116 Z2703 116)⟩,Z3990⟩,⟨⟨(R u111 (R u71 Z751 71) 111),(R (R Z4952 u78 78) u93 93),(R u111 (R u71 Z751 71) 111),(R u111 (R u71 Z751 71) 111)⟩,⟨Z1931,(R Z5397 u90 90),Z1931,Z1931⟩,⟨(R u121 Z2956 121),Z6919,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4184 u84 84)⟩⟩,⟨⟨⟨Z166,Z4580,Z166,Z166⟩,⟨Z1088,(R (R Z5072 u84 84) u86 86),Z1088,Z1088⟩,⟨Z2248,(R Z5656 u100 100),Z2248,Z2248⟩,⟨Z3519,Z7148,Z3519,Z3519⟩⟩,⟨⟨(R u71 Z369 71),(R Z4767 u84 84),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u28 Z1397 28),(R Z5165 u84 84),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨(R u57 Z2512 57),(R Z5801 u107 107),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3782,Z7569,Z3782,Z3782⟩⟩,⟨⟨(R u28 Z566 28),(R Z4870 u107 107),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R Z1762 u100 100),(R (R (R Z5328 u90 90) u93 93) u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R (R Z2767 u118 118) u125 125),Z6809,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,Z4044⟩,⟨⟨(R u1 Z823 1),(R (R Z4977 u78 78) u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1996 7),(R Z5415 u90 90),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3034 57),Z6941,(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R (R Z4260 u90 90) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4342,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5011 u78 78),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2055,Z5456,Z2055,Z2055⟩,⟨(R u111 Z3256 111),Z7040,(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z4668,(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨(R u71 Z1167 71),(R Z5094 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2292 u100 100) u107 107),(R Z5704 u100 100),(R (R Z2292 u100 100) u107 107),(R (R Z2292 u100 100) u107 107)⟩,⟨Z3591,Z7264,Z3591,Z3591⟩⟩,⟨⟨Z456,(R Z4795 u90 90),Z456,Z456⟩,⟨Z1579,(R Z5192 u84 84),Z1579,Z1579⟩,⟨(R u116 Z2602 116),Z6713,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3833,Z7713,Z3833,Z3833⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R (R Z4913 u78 78) u84 84),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨Z1829,(R Z5366 u90 90),Z1829,Z1829⟩,⟨Z2862,Z6864,Z2862,Z2862⟩,(R Z4112 u78 78)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4412 u93 93),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z964 u84 84),(R Z5032 u78 78),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u57 Z2095 57),(R Z5478 u107 107),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3375,Z7067,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4737 u78 78) u93 93),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1231 u84 84) u86 86),(R (R Z5131 u84 84) u100 100),(R (R Z1231 u84 84) u86 86),(R (R Z1231 u84 84) u86 86)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z5735,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3651,Z7300,Z3651,Z3651⟩⟩,⟨⟨Z514,(R Z4819 u93 93),Z514,Z514⟩,⟨(R u1 Z1666 1),(R Z5217 u86 86),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 Z2649 116),Z6737,(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3882⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4940 u78 78) u90 90) u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1905,(R (R Z5384 u90 90) u107 107),Z1905,Z1905⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6897,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,(R Z4160 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4535,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1027,(R Z5056 u78 78),Z1027,Z1027⟩,⟨(R (R Z2187 u110 110) u122 122),Z5501,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3447,Z7091,Z3447,Z3447⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4754 u84 84) u93 93),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1381,(R Z5150 u84 84),Z1381,Z1381⟩,⟨(R u111 (R Z2453 u107 107) 111),Z5772,(R u111 (R Z2453 u107 107) 111),(R u111 (R Z2453 u107 107) 111)⟩,⟨Z3719,Z7497,Z3719,Z3719⟩⟩,⟨⟨Z551,Z4857,Z551,Z551⟩,⟨Z1734,(R (R Z5315 u90 90) u100 100),Z1734,Z1734⟩,⟨(R u116 (R (R Z2717 u84 84) u100 100) 116),Z6780,(R u116 (R (R Z2717 u84 84) u100 100) 116),(R u116 (R (R Z2717 u84 84) u100 100) 116)⟩,(R Z4004 u100 100)⟩,⟨⟨(R Z783 u32 32),(R (R Z4957 u78 78) u107 107),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1957,(R Z5401 u90 90),Z1957,Z1957⟩,⟨(R u121 Z2963 121),Z6925,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4200 u86 86) u93 93)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z4592 u107 107),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5077 u84 84) u90 90),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2252,(R Z5670 u100 100),Z2252,Z2252⟩,⟨Z3527,Z7158,Z3527,Z3527⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4775 u86 86) u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u28 Z1404 28),(R Z5173 u84 84),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R u121 Z2541 121),Z5820,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3787,Z7582,Z3787,Z3787⟩⟩,⟨⟨Z577,Z4881,Z577,Z577⟩,⟨Z1773,(R (R Z5337 u90 90) u93 93),Z1773,Z1773⟩,⟨Z2825,Z6814,Z2825,Z2825⟩,(R (R Z4060 u78 78) u90 90)⟩,⟨⟨(R u65 Z847 65),(R (R Z4994 u78 78) u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u71 Z2013 71),(R Z5421 u93 93),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z3055 121),Z6951,(R u121 Z3055 121),(R u121 Z3055 121)⟩,(R Z4284 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4298 u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z856 65),(R (R Z4999 u78 78) u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u71 Z2022 71),(R Z5430 u93 93),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6973,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4631,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1139 7),(R (R Z5082 u84 84) u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2257,(R (R Z5679 u100 100) u107 107),Z2257,Z2257⟩,⟨Z3546,Z7202,Z3546,Z3546⟩⟩,⟨⟨(R u65 Z421 65),(R Z4783 u86 86),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R u28 Z1419 28) u32 32),(R Z5180 u84 84),(R (R u28 Z1419 28) u32 32),(R (R u28 Z1419 28) u32 32)⟩,⟨(R u121 Z2550 121),Z5838,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3806,Z7604,Z3806,Z3806⟩⟩,⟨⟨Z587,Z4897,Z587,Z587⟩,⟨(R (R Z1813 u100 100) u107 107),(R (R Z5355 u90 90) u100 100),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z2839,Z6834,Z2839,Z2839⟩,(R (R Z4076 u78 78) u100 100)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4358,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z926,(R Z5016 u78 78),Z926,Z926⟩,⟨Z2071,Z5466,Z2071,Z2071⟩,⟨Z3322,Z7048,Z3322,Z3322⟩⟩,⟨⟨(R u7 Z305 7),Z4698,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1175 71),(R Z5099 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u111 Z2332 111),Z5713,(R u111 Z2332 111),(R u111 Z2332 111)⟩,⟨Z3611,Z7273,Z3611,Z3611⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4802,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R u96 Z1589 96),(R (R (R Z5199 u86 86) u90 90) u107 107),(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨(R Z2635 u52 52),Z6719,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3858,Z7798,Z3858,Z3858⟩⟩,⟨⟨Z653,(R (R Z4919 u78 78) u84 84),Z653,Z653⟩,⟨(R Z1842 u52 52),(R (R Z5373 u90 90) u107 107),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨Z2868,Z6885,Z2868,Z2868⟩,(R Z4120 u78 78)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4474 u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z971,(R Z5037 u78 78),Z971,Z971⟩,⟨(R u121 Z2128 121),Z5486,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3388,Z7073,Z3388,Z3388⟩⟩,⟨⟨(R u71 Z328 71),(R Z4743 u78 78),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 Z1277 121),(R (R Z5136 u84 84) u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u111 Z2430 111),Z5748,(R u111 Z2430 111),(R u111 Z2430 111)⟩,⟨Z3665,Z7400,Z3665,Z3665⟩⟩,⟨⟨Z522,(R Z4841 u100 100),Z522,Z522⟩,⟨(R u65 Z1695 65),(R (R Z5251 u86 86) u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2657,Z6749,Z2657,Z2657⟩,(R Z3974 u78 78)⟩,⟨⟨(R u71 Z739 71),(R (R Z4945 u78 78) u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1921,(R (R Z5389 u90 90) u107 107),Z1921,Z1921⟩,⟨(R u116 Z2923 116),Z6905,(R u116 Z2923 116),(R u116 Z2923 116)⟩,(R Z4170 u84 84)⟩⟩,⟨⟨⟨Z155,Z4564,Z155,Z155⟩,⟨(R (R Z1070 u86 86) u93 93),(R (R Z5063 u84 84) u86 86),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨(R Z2214 u47 47),(R Z5544 u93 93),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3498,Z7117,Z3498,Z3498⟩⟩,⟨⟨(R u71 Z362 71),(R Z4760 u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1388 u92 92),(R Z5155 u84 84),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u111 Z2485 111),Z5786,(R u111 Z2485 111),(R u111 Z2485 111)⟩,⟨Z3756,Z7517,Z3756,Z3756⟩⟩,⟨⟨(R u28 Z556 28),Z4862,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨Z1755,(R Z5320 u90 90),Z1755,Z1755⟩,⟨(R (R Z2741 u54 54) u61 61),Z6794,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z4020⟩,⟨⟨Z802,(R Z4962 u78 78),Z802,Z802⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z5407 u90 90),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R u57 Z3021 57),Z6932,(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4235 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4310 u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z877,(R (R Z5003 u78 78) u107 107),Z877,Z877⟩,⟨Z2041,(R Z5447 u100 100),Z2041,Z2041⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),Z6988,(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4650,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1146 7),(R (R Z5086 u84 84) u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2261,(R Z5688 u100 100),Z2261,Z2261⟩,⟨Z3563,Z7216,Z3563,Z3563⟩⟩,⟨⟨(R u65 Z428 65),(R Z4788 u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5184 u84 84),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z5850,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3824,Z7614,Z3824,Z3824⟩⟩,⟨⟨(R Z596 u92 92),(R (R (R Z4904 u78 78) u84 84) u86 86),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R Z1817 u107 107),(R (R Z5359 u90 90) u100 100),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2853,Z6851,Z2853,Z2853⟩,(R (R Z4088 u78 78) u107 107)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4384 u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z941,(R Z5020 u78 78),Z941,Z941⟩,⟨(R Z2078 u100 100),Z5470,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3351,Z7056,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z315 7),Z4720,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1194,(R (R (R Z5106 u84 84) u93 93) u107 107),Z1194,Z1194⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z5717 u107 107),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3635,Z7286,Z3635,Z3635⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z4806,(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R u96 (R u94 Z1634 94) 96),(R (R Z5205 u86 86) u90 90),(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,⟨(R u116 Z2642 116),Z6726,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3862,Z7823,Z3862,Z3862⟩⟩,⟨⟨Z663,(R (R (R Z4925 u78 78) u86 86) u100 100),Z663,Z663⟩,⟨Z1894,(R Z5377 u90 90),Z1894,Z1894⟩,⟨Z2874,Z6889,Z2874,Z2874⟩,(R Z4130 u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4486 u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z976,(R Z5041 u78 78),Z976,Z976⟩,⟨(R u46 Z2154 46),Z5490,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z3424,Z7078,Z3424,Z3424⟩⟩,⟨⟨(R u71 Z332 71),(R Z4747 u78 78),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1341,(R Z5140 u84 84),Z1341,Z1341⟩,⟨(R u111 Z2441 111),(R Z5760 u107 107),(R u111 Z2441 111),(R u111 Z2441 111)⟩,⟨Z3691,Z7489,Z3691,Z3691⟩⟩,⟨⟨(R Z541 u107 107),(R Z4847 u100 100),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R u65 Z1703 65),(R Z5292 u86 86),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2693 116),Z6753,(R u116 Z2693 116),(R u116 Z2693 116)⟩,(R Z3984 u86 86)⟩,⟨⟨(R u111 (R u71 Z746 71) 111),(R (R Z4949 u78 78) u90 90),(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,⟨Z1925,(R Z5394 u90 90),Z1925,Z1925⟩,⟨(R u57 Z2946 57),Z6912,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4179 u84 84)⟩⟩,⟨⟨⟨Z163,Z4571,Z163,Z163⟩,⟨Z1077,(R (R Z5068 u84 84) u86 86),Z1077,Z1077⟩,⟨Z2245,(R Z5582 u93 93),Z2245,Z2245⟩,⟨Z3505,Z7145,Z3505,Z3505⟩⟩,⟨⟨(R u71 Z366 71),(R Z4764 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1392 u92 92),(R (R Z5161 u84 84) u107 107),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R (R Z2506 u110 110) u128 128),(R Z5795 u107 107),(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3776,Z7548,Z3776,Z3776⟩⟩,⟨⟨(R u28 Z563 28),Z4866,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R Z1759 u100 100),(R Z5324 u90 90),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2761,Z6801,Z2761,Z2761⟩,Z4030⟩,⟨⟨Z811,(R (R (R Z4967 u78 78) u93 93) u100 100),Z811,Z811⟩,⟨(R u7 Z1987 7),(R Z5412 u90 90),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3031 57),Z6937,(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R Z4248 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4332,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R (R Z911 u84 84) u86 86) u90 90),(R Z5008 u78 78),(R (R (R Z911 u84 84) u86 86) u90 90),(R (R (R Z911 u84 84) u86 86) u90 90)⟩,⟨Z2050,(R Z5452 u100 100),Z2050,Z2050⟩,⟨(R (R Z3237 u47 47) u61 61),Z7018,(R (R Z3237 u47 47) u61 61),(R (R Z3237 u47 47) u61 61)⟩⟩,⟨⟨Z267,Z4658,Z267,Z267⟩,⟨(R u71 Z1161 71),(R Z5091 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2284,(R Z5699 u100 100),Z2284,Z2284⟩,⟨Z3570,Z7229,Z3570,Z3570⟩⟩,⟨⟨Z440,(R Z4792 u90 90),Z440,Z440⟩,⟨(R Z1574 u32 32),(R Z5188 u84 84),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z5866,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3828,Z7669,Z3828,Z3828⟩⟩,⟨⟨Z609,(R (R Z4910 u78 78) u84 84),Z609,Z609⟩,⟨Z1823,(R Z5363 u90 90),Z1823,Z1823⟩,⟨Z2858,Z6858,Z2858,Z2858⟩,(R Z4103 u78 78)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4403 u93 93),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z956,(R Z5029 u78 78),Z956,Z956⟩,⟨Z2083,(R Z5474 u107 107),Z2083,Z2083⟩,⟨Z3357,Z7061,Z3357,Z3357⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4734 u78 78) u86 86),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1207 u32 32),(R (R Z5128 u84 84) u100 100),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z5730,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3645,Z7296,Z3645,Z3645⟩⟩,⟨⟨Z500,Z4812,Z500,Z500⟩,⟨(R (R u96 (R Z1657 u92 92) 96) u128 128),(R Z5212 u86 86),(R (R u96 (R Z1657 u92 92) 96) u128 128),(R (R u96 (R Z1657 u92 92) 96) u128 128)⟩,⟨(R u116 Z2646 116),Z6733,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3875⟩,⟨⟨(R u7 Z707 7),(R (R Z4935 u78 78) u86 86),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1899,(R Z5381 u90 90),Z1899,Z1899⟩,⟨Z2878,Z6894,Z2878,Z2878⟩,(R Z4150 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4516,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u28 Z984 28),(R Z5052 u78 78),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z2177,Z5496,Z2177,Z2177⟩,⟨Z3430,Z7087,Z3430,Z3430⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4751 u84 84) u86 86),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1358,(R Z5147 u84 84),Z1358,Z1358⟩,⟨(R u111 (R Z2450 u107 107) 111),Z5769,(R u111 (R Z2450 u107 107) 111),(R u111 (R Z2450 u107 107) 111)⟩,⟨Z3713,Z7494,Z3713,Z3713⟩⟩,⟨⟨Z546,Z4853,Z546,Z546⟩,⟨Z1724,(R Z5308 u86 86),Z1724,Z1724⟩,⟨(R u116 (R Z2713 u100 100) 116),Z6760,(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩,Z3992⟩,⟨⟨Z758,(R (R Z4954 u78 78) u100 100),Z758,Z758⟩,⟨Z1937,(R Z5398 u90 90),Z1937,Z1937⟩,⟨(R u121 Z2957 121),Z6920,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4188 u84 84)⟩⟩,⟨⟨⟨Z178,Z4584,Z178,Z178⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5073 u84 84) u90 90),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2249,(R (R Z5663 u100 100) u107 107),Z2249,Z2249⟩,⟨Z3521,Z7153,Z3521,Z3521⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4768 u86 86) u90 90),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u28 Z1398 28),(R Z5170 u84 84),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u57 Z2518 57),(R Z5810 u107 107),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3783,Z7574,Z3783,Z3783⟩⟩,⟨⟨Z573,(R Z4874 u107 107),Z573,Z573⟩,⟨Z1763,(R (R Z5330 u90 90) u93 93),Z1763,Z1763⟩,⟨(R (R Z2769 u118 118) u125 125),Z6810,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,(R (R Z4052 u78 78) u84 84)⟩,⟨⟨(R u65 Z840 65),(R (R Z4991 u78 78) u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u71 Z2007 71),(R Z5416 u90 90),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z3045 121),Z6942,(R u121 Z3045 121),(R u121 Z3045 121)⟩,(R (R Z4266 u90 90) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4344,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z915 u86 86) u90 90),(R (R Z5012 u78 78) u107 107),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z2058,Z5457,Z2058,Z2058⟩,⟨(R u111 Z3257 111),Z7041,(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩,⟨⟨(R Z295 u78 78),Z4674,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u71 Z1169 71),(R Z5095 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2293 u100 100) u107 107),(R Z5707 u100 100),(R (R Z2293 u100 100) u107 107),(R (R Z2293 u100 100) u107 107)⟩,⟨Z3594,Z7265,Z3594,Z3594⟩⟩,⟨⟨Z459,(R Z4796 u90 90),Z459,Z459⟩,⟨(R u96 Z1584 96),(R (R Z5193 u86 86) u90 90),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R (R Z2611 u118 118) u122 122),Z6714,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3837,Z7717,Z3837,Z3837⟩⟩,⟨⟨(R Z647 u78 78),(R (R Z4914 u78 78) u84 84),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1831,(R Z5368 u90 90),Z1831,Z1831⟩,⟨Z2863,Z6865,Z2863,Z2863⟩,(R Z4113 u78 78)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4416 u93 93),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z966 u84 84),(R Z5033 u78 78),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u121 Z2115 121),(R Z5479 u107 107),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3382,Z7068,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4739 u78 78) u100 100),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u57 Z1239 57),(R (R Z5132 u84 84) u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u62 (R u46 Z2365 46) 62),Z5736,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3656,Z7302,Z3656,Z3656⟩⟩,⟨⟨Z515,(R Z4824 u93 93),Z515,Z515⟩,⟨(R u1 Z1672 1),(R Z5218 u86 86),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2651,Z6740,Z2651,Z2651⟩,Z3883⟩,⟨⟨(R u7 Z719 7),(R (R Z4941 u78 78) u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1911,(R (R Z5385 u90 90) u107 107),Z1911,Z1911⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6900,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,(R Z4162 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4548,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1032,(R (R (R Z5057 u84 84) u86 86) u90 90),Z1032,Z1032⟩,⟨(R (R Z2188 u110 110) u122 122),Z5504,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨Z3469,Z7094,Z3469,Z3469⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4756 u84 84) u100 100),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1384,(R Z5151 u84 84),Z1384,Z1384⟩,⟨Z2454,Z5773,Z2454,Z2454⟩,⟨Z3721,Z7504,Z3721,Z3721⟩⟩,⟨⟨(R u28 Z552 28),Z4858,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨Z1735,(R Z5316 u90 90),Z1735,Z1735⟩,⟨(R u116 (R (R Z2718 u84 84) u100 100) 116),Z6782,(R u116 (R (R Z2718 u84 84) u100 100) 116),(R u116 (R (R Z2718 u84 84) u100 100) 116)⟩,Z4010⟩,⟨⟨(R u96 Z790 96),(R Z4958 u78 78),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z5402 u90 90),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z6926,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,(R (R Z4208 u86 86) u100 100)⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),(R Z4594 u107 107),(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨Z1129,(R (R Z5078 u84 84) u90 90),Z1129,Z1129⟩,⟨Z2253,(R Z5671 u100 100),Z2253,Z2253⟩,⟨Z3528,Z7159,Z3528,Z3528⟩⟩,⟨⟨(R u1 Z396 1),(R Z4778 u86 86),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u28 Z1408 28),(R Z5175 u84 84),(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨(R u121 Z2542 121),Z5821,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3789,Z7584,Z3789,Z3789⟩⟩,⟨⟨Z579,Z4887,Z579,Z579⟩,⟨Z1779,(R (R Z5338 u90 90) u93 93),Z1779,Z1779⟩,⟨Z2826,Z6818,Z2826,Z2826⟩,(R Z4062 u78 78)⟩,⟨⟨(R u65 Z849 65),(R (R Z4995 u78 78) u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u71 Z2016 71),(R (R Z5422 u93 93) u107 107),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z3057 121),Z6952,(R u121 Z3057 121),(R u121 Z3057 121)⟩,(R Z4286 u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28990 ok28990)

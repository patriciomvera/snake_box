import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s14409 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8781541966586139164680) (lf 57349) (lf 57349)) (lf 368669) (lf 62129856929839) (lf 116561923440716)) (node (node (lf 30238650343447) (lf 127555697704986) (lf 30238650343447) (lf 30238650343447)) (lf 130306155323589) (lf 16510599358) (lf 7527109335172172431384)) (node (lf 15100813469) (lf 66526426882073) (lf 3211591) (lf 7896044227642150830124)) (node (lf 7449468967) (lf 1859683) (lf 119856968712216) (lf 8265096220299510841420))) (node (node (node (lf 4630814725) (lf 972858889278226444) (lf 4630814725) (lf 4630814725)) (lf 5570601027) (lf 1085498367650955440) (lf 123159932829786)) (node (node (lf 48929945329673) (lf 972878685722574886) (lf 48929945329673) (lf 48929945329673)) (lf 62128917192781) (lf 3244301) (lf 8265096191712208519192)) (node (lf 10846928735012479320070) (lf 14564368537) (lf 3490133) (lf 8412535051706494795828)) (node (lf 12550856883) (lf 9003056068993060733092) (lf 123155772080156) (lf 74771756843016))) (node (node (node (lf 253969) (lf 107764488110092) (lf 253969) (lf 253969)) (lf 14564253893) (lf 2007269) (lf 6346382606463792283672)) (node (node (lf 50031738724379) (lf 972886383511928902) (lf 50031738724379) (lf 50031738724379)) (lf 1744981) (lf 3195163) (lf 6862963500321660567580)) (node (lf 15637881009) (lf 15101305045) (lf 3391845) (lf 8412724202890844700724)) (node (lf 101717107957911) (lf 66527500755045) (lf 128654404042796) (lf 6125039683181291503624))) (node (node (node (lf 1220629) (lf 720657309206052884) (lf 1220629) (lf 1220629)) (lf 14564335753) (lf 16577781943) (lf 8412490000317058220056)) (node (lf 2214846491) (lf 47834326425623) (lf 3211569) (lf 7896161312436369653788)) (node (lf 3288703013) (lf 53332690018385) (lf 3424633) (lf 8043699252721969889338)) (node (lf 12416622745) (lf 130857723322594) (lf 837769590141796359) (lf 74771757088776)))) (node (node (node (node (lf 286739) (lf 81365605449740) (lf 286739) (lf 286739)) (lf 1564859) (lf 16175194343) (lf 136353133035596)) (node (node (lf 12215058583) (lf 972878685319921696) (lf 12215058583) (lf 12215058583)) (lf 129757137707204) (lf 3195139) (lf 8412553050711841521688)) (node (lf 3422855203) (lf 66526963769369) (lf 3342663) (lf 8855274919476792344620)) (node (lf 1369155862660497424) (lf 15504023779) (lf 126454038577176) (lf 9150548947436481200212))) (node (node (node (lf 581639) (lf 101165136265228) (lf 581639) (lf 581639)) (lf 11953868503918561476612) (lf 974899) (lf 136354072559706)) (node (node (lf 84122774184073) (lf 12348637226) (lf 84122774184073) (lf 84122774184073)) (lf 16174948557) (lf 3162383) (lf 8043744270026546003992)) (node (lf 11879637157) (lf 1794139) (lf 3342681) (lf 8412553066105004310580)) (node (lf 1387137825643986964) (lf 57731273252903) (lf 131951865233436) (lf 6124994647185017716744))) (node (node (node (lf 2214731789) (lf 118759604551692) (lf 2214731789) (lf 2214731789)) (lf 15638077639) (lf 8121147479) (lf 7822122132363240767512)) (node (node (lf 1286173) (lf 1044949475108126800) (lf 1286173) (lf 1286173)) (lf 1531272257522515988) (lf 3326235) (lf 7527082315773431414812)) (node (lf 1044936279761125512) (lf 14832803997) (lf 3391851) (lf 7527109351664846848054)) (node (lf 9076626847213796245654) (lf 136904835916005) (lf 837768490630152199) (lf 747672307753074696))) (node (node (node (lf 46732801187861) (lf 101165136298006) (lf 46732801187861) (lf 46732801187861)) (lf 972891882010476680) (lf 206716307161192) (lf 6715425574329711493144)) (node (lf 4228112411) (lf 119311441649815) (lf 3522869) (lf 8265105201110486532124)) (node (lf 129754184655012) (lf 1585320401457315920) (lf 3539321) (lf 7896161328929044070458)) (node (lf 4228341787) (lf 15906726117) (lf 126456051843126) (lf 8781442887394336833544)))) (node (node (node (node (lf 872488965) (lf 81366679191564) (lf 872488965) (lf 872488965)) (lf 12416589985) (lf 62129454063665) (lf 125358553464916)) (node (node (lf 1253401) (lf 101166210170918) (lf 1253401) (lf 1253401)) (lf 6376005711) (lf 3547567) (lf 7896125281440327368728)) (node (lf 55528894275619) (lf 136903762043093) (lf 3342667) (lf 8265105209906579554348)) (node (lf 1974449) (lf 1876069) (lf 94568469331996) (lf 8634085150467459645526))) (node (node (node (lf 1188959098322862084) (lf 4966268940) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 15369674949) (lf 2023651) (lf 136354475212896)) (node (node (lf 101715631349911) (lf 118753161986090) (lf 101715631349911) (lf 101715631349911)) (lf 1728595) (lf 3293455) (lf 8634040080386325397528)) (node (lf 12416589991) (lf 122060556427474) (lf 3277151) (lf 7896161325630509187124)) (node (lf 1098979476296204436) (lf 9076870068535266394310) (lf 102266124582956) (lf 8781325793804024987656))) (node (node (node (lf 3288473609) (lf 101165002080276) (lf 3288473609) (lf 3288473609)) (lf 15637995657) (lf 2040055) (lf 8633778871607937433624)) (node (lf 15944730714125) (lf 9003002018649834406084) (lf 3162407) (lf 8412526031313100505116)) (node (lf 32438747488291) (lf 105784551419033653416149022) (lf 3408241) (lf 8633913996089433210934)) (node (lf 101717107974297) (lf 1908967) (lf 116560312827956) (lf 747672309900558344))) (node (node (node (lf 117108525703317) (lf 87963749056538) (lf 117108525703317) (lf 117108525703317)) (lf 12175256455500821782594) (lf 1121531563521933496) (lf 8264952076524132401176)) (node (lf 1318945) (lf 9076770979996205891734) (lf 3350935) (lf 6715425585324827770924)) (node (lf 3288719403) (lf 123710025179345) (lf 3383707) (lf 8412679170193105797178)) (node (lf 12752216242) (lf 16175177901) (lf 117660227125306) (lf 999900281473581064)))) (node (node (node (node (lf 1409392645) (lf 882786895388639244) (lf 1409392645) (lf 1409392645)) (lf 12752126112) (lf 1657386792259289136) (lf 123159664394326)) (node (node (lf 48930482233367) (lf 882806693175001126) (lf 48930482233367) (lf 48930482233367)) (lf 6375989319) (lf 3260681) (lf 8633995044390051610648)) (node (lf 15369412773) (lf 136903762043033) (lf 3342673) (lf 6863008549512073887796)) (node (lf 3557187619) (lf 128108474179749) (lf 112160655638556) (lf 74768535617544))) (node (node (node (lf 42334217805837) (lf 87965896540172) (lf 42334217805837) (lf 42334217805837)) (lf 12027736546106338197510) (lf 1859763) (lf 131956831289446)) (node (node (lf 119307280490633) (lf 1044939579503476798) (lf 119307280490633) (lf 119307280490633)) (lf 5839151123) (lf 3277079) (lf 8634085116382599184408)) (node (lf 11879620745) (lf 15101305051) (lf 3440993) (lf 9150539922645040398388)) (node (lf 11437512784544503578662) (lf 9076870068535266164902) (lf 119858310889516) (lf 792708304429334536))) (node (node (node (lf 5436219409) (lf 6125039689778361270292) (lf 5436219409) (lf 5436219409)) (lf 15638143173) (lf 2023655) (lf 6862963498122637312024)) (node (lf 10738704532) (lf 1761367) (lf 3162411) (lf 7822257242551085383708)) (node (lf 26941055131685) (lf 15101321431) (lf 3539315) (lf 8486511180285328752694)) (node (lf 12416639129) (lf 2040041) (lf 126455917625396) (lf 8781397851398063046664))) (node (node (node (lf 116558702772373) (lf 101166210138138) (lf 116558702772373) (lf 116558702772373)) (lf 44535388921925) (lf 16376496348) (lf 9150395792063801491480)) (node (lf 10625473221738958618640) (lf 66526426882133) (lf 3227973) (lf 7896017206044386557996)) (node (lf 3154468903) (lf 123709622460577) (lf 102264782405656) (lf 8634085135074296856634)) (node (lf 483373) (lf 8855504637150434525356) (lf 126456320278586) (lf 7305793433487435923464))))) (node (node (node (node (node (lf 155653) (lf 936823494653067272) (lf 155653) (lf 155653)) (lf 1564735) (lf 13503516619794991923246) (lf 119860458373196)) (node (node (lf 47832447000599) (lf 118753161986074) (lf 47832447000599) (lf 47832447000599)) (lf 1062970472298815684) (lf 15973728446) (lf 7822257240352062128152)) (node (lf 15100813465) (lf 66526963769429) (lf 3227975) (lf 8264979109117012951084)) (node (lf 91277957943850287122169894) (lf 6913040483) (lf 123155503644696) (lf 8043744303011894837332))) (node (node (node (lf 73735) (lf 999880487445102604) (lf 73735) (lf 73735)) (lf 5033746499) (lf 1085497268139327664) (lf 126458467762266)) (node (node (lf 48930482233353) (lf 999900283486847014) (lf 48930482233353) (lf 48930482233353)) (lf 12396644407632502292496) (lf 3260685) (lf 8412670144302153367576)) (node (lf 10847144907794593103878) (lf 16711950553) (lf 3359063) (lf 7822257255745224917044)) (node (lf 102266796671155) (lf 9003074085041038983332) (lf 125354795368476) (lf 999873890375270408))) (node (node (node (lf 385041) (lf 108863999754252) (lf 385041) (lf 385041)) (lf 15637995717) (lf 2007253) (lf 6641530511643681980440)) (node (node (lf 10404224882845128286226) (lf 114361557975114) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 46734814781461) (lf 3244315) (lf 7822194192156302082076)) (node (lf 15637880969) (lf 15101305037) (lf 3506533) (lf 8486511179185817124916)) (node (lf 105015642841239) (lf 66528037642343) (lf 131952938975276) (lf 738665108498317320))) (node (node (node (lf 29139004497941) (lf 828753600833699860) (lf 29139004497941) (lf 29139004497941)) (lf 15638077577) (lf 16577650871) (lf 8486276976612030644248)) (node (lf 2214846487) (lf 52232641372183) (lf 3244337) (lf 8265096193911231774748)) (node (lf 26941055082509) (lf 53332690018337) (lf 3449251) (lf 8265060181606887161914)) (node (lf 1515673) (lf 15973843179) (lf 102266795671606) (lf 999873890375516168)))) (node (node (node (node (lf 548883) (lf 720657306387382284) (lf 548883) (lf 548883)) (lf 1564855) (lf 16040943847) (lf 117661971955796)) (node (node (lf 14362542231) (lf 828753601907441700) (lf 14362542231) (lf 14362542231)) (lf 1062970472298815684) (lf 3318163) (lf 8486340027006813945880)) (node (lf 6644080675) (lf 12691792317210438565912) (lf 3162443) (lf 7896161321232462676012)) (node (lf 1450157) (lf 15772459235) (lf 128653061865496) (lf 8412724220483030745172))) (node (node (node (lf 1122313) (lf 87963077918732) (lf 1122313) (lf 1122313)) (lf 11953940561512599404548) (lf 811091) (lf 125359358771296)) (node (node (lf 101715094462613) (lf 118759604551722) (lf 101715094462613) (lf 101715094462613)) (lf 132506252353741) (lf 3211535) (lf 8265105198911463276568)) (node (lf 12416508069) (lf 52232909840411) (lf 3391835) (lf 8486340042399976734772)) (node (lf 101716973625493) (lf 61029808136231) (lf 136349911810076) (lf 675614713715015688))) (node (node (node (lf 3288473613) (lf 127555697704972) (lf 3288473613) (lf 3288473613)) (lf 14027382921) (lf 8121147447) (lf 7895909108658213191704)) (node (node (lf 18143888236565) (lf 1044953873154637912) (lf 18143888236565) (lf 18143888236565)) (lf 119311307530389) (lf 3178785) (lf 7822230220953321111580)) (node (lf 1044936280432230536) (lf 14832738461) (lf 3244399) (lf 7822257256844736544822)) (node (lf 9076653869361651826838) (lf 15638257893) (lf 102266661453876) (lf 6494001586253917896712))) (node (node (node (lf 83417800140907063963435012) (lf 828753600967917590) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 1044949476048404616) (lf 206716307161176) (lf 6862999526919656341528)) (node (lf 6375596059) (lf 122609976533143) (lf 3359031) (lf 8412679153700431380508)) (node (lf 15839133869) (lf 1585320401457315872) (lf 3187075) (lf 8265096210403906191418)) (node (lf 3959840795) (lf 15906726061) (lf 136351656640566) (lf 891813890416492552)))) (node (node (node (node (lf 1409359877) (lf 792714901499052044) (lf 1409359877) (lf 1409359877)) (lf 104465954111648) (lf 1657386792662138960) (lf 126458065109076)) (node (node (lf 18143619768341) (lf 1071947978161602598) (lf 18143619768341) (lf 18143619768341)) (lf 7449747535) (lf 3178761) (lf 8265060162915189489688)) (node (lf 55528894275589) (lf 119311441764505) (lf 3178833) (lf 9150548925446248644652)) (node (lf 1466419) (lf 57731139018789) (lf 98966515908636) (lf 9150593984532266614870))) (node (node (node (lf 1188963496369373188) (lf 118753161592844) (lf 1188963496369373188) (lf 1188963496369373188)) (lf 125908377247941) (lf 2023635) (lf 126459138850916)) (node (node (lf 119307817394327) (lf 891813893100847152) (lf 119307817394327) (lf 119307817394327)) (lf 5839167571) (lf 3195157) (lf 9150548914451132366872)) (node (lf 11879637129) (lf 14899970267) (lf 3318163) (lf 8265096207105371308084)) (node (lf 1499191) (lf 9076870068535266394278) (lf 112161729380396) (lf 738665108095582216))) (node (node (node (lf 5435957257) (lf 891794094777647124) (lf 5435957257) (lf 5435957257)) (lf 14564335813) (lf 16712130791) (lf 8855139800492854706200)) (node (lf 18143888187405) (lf 9003002018649834406036) (lf 3227943) (lf 8855247889082935050268)) (node (lf 10994520702001000833058) (lf 12913148743045081579550) (lf 3457393) (lf 8855274924974350483510)) (node (lf 1515703) (lf 16175145189) (lf 119858847760436) (lf 7674593206973476683784))) (node (node (node (lf 117110136316053) (lf 101165807435802) (lf 117110136316053) (lf 117110136316053)) (lf 12175328513094859710530) (lf 1121531563521802424) (lf 8412526029114077249560)) (node (lf 53328528793625) (lf 9076798001593970114710) (lf 3547567) (lf 6862999537914772619308)) (node (lf 3288719399) (lf 123710025179297) (lf 85772107743256) (lf 8855401027962940342330)) (node (lf 1556667) (lf 15906676941) (lf 119859250413626) (lf 1044936277747367944)))) (node (node (node (node (lf 2483134469) (lf 891794094777597964) (lf 2483134469) (lf 2483134469)) (lf 12349472928) (lf 132507192074449) (lf 125358687682646)) (node (node (lf 48929945346057) (lf 891813892429758502) (lf 48929945346057) (lf 48929945346057)) (lf 7449731143) (lf 3326217) (lf 9150503878454858579992)) (node (lf 125906229502117) (lf 15101272277) (lf 3375445) (lf 7527091336166825705524)) (node (lf 3959873587) (lf 130307497435301) (lf 116558702215196) (lf 747672307484426248))) (node (node (node (lf 9887652997286160605188) (lf 90164919828492) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 15503909063) (lf 1728691) (lf 136354877866086)) (node (node (lf 119307817394313) (lf 107764488159300) (lf 119307817394313) (lf 119307817394313)) (lf 14430150867) (lf 3326231) (lf 9150593950447406153752)) (node (lf 15637815461) (lf 14832853205) (lf 3490145) (lf 8265105214304626065460)) (node (lf 11437512784544503578646) (lf 9076870067985174806694) (lf 123156845821996) (lf 101164196773896))) (node (node (node (lf 1543675923) (lf 720657307058569236) (lf 1543675923) (lf 1543675923)) (lf 14564237449) (lf 2023639) (lf 7822194189957278826520)) (node (lf 120957017759892) (lf 52232775721031) (lf 3309867) (lf 7896044218846057807900)) (node (lf 26941055131661) (lf 14967070935) (lf 3252619) (lf 9150593966940080570422)) (node (lf 16711622839) (lf 1925227) (lf 128654940913716) (lf 792708304429465608))) (node (node (node (lf 116560313385109) (lf 12348637210) (lf 116560313385109) (lf 116560313385109)) (lf 44535388921869) (lf 16040845503) (lf 7896026202248525037592)) (node (lf 87046200935750735069642768) (lf 48934106603545) (lf 3293509) (lf 8264952087519248678956)) (node (lf 4228243499) (lf 1013431976714764496) (lf 112160387203096) (lf 8855446063959214129210)) (node (lf 483357) (lf 1957999) (lf 128655343566906) (lf 882780298721918984))))) (node (node (node (node (node (lf 286725) (lf 999873890375778312) (lf 286725) (lf 286725)) (lf 1432179320012783646) (lf 132507192090855) (lf 123158993305676)) (node (node (lf 84023517438318590189256710) (lf 828753601639006240) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 120960239378628) (lf 3162371) (lf 7896044216647034552344)) (node (lf 123156108116120) (lf 53332287332377) (lf 3260743) (lf 8412553061706957799468)) (node (lf 1450033) (lf 7181475939) (lf 125354526933016) (lf 8265105231896812109908))) (node (node (node (lf 188423) (lf 1044916484389896204) (lf 188423) (lf 188423)) (lf 1613893) (lf 974947) (lf 128657491050586)) (node (node (lf 10330573015638421454868) (lf 1044936279760633894) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 12396716465226540220432) (lf 3293453) (lf 8855392002071987912728)) (node (lf 15503646887) (lf 15101272217) (lf 3178841) (lf 7896044232040197341236)) (node (lf 1482805) (lf 1892455) (lf 126454307012636) (lf 1071931485486940168))) (node (node (node (lf 9961593105864873607174) (lf 12348637196) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 13356277897) (lf 2007221) (lf 6862891440528599253016)) (node (node (lf 10404368998033204142098) (lf 118759604551754) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 48933972254741) (lf 3277083) (lf 7895981168451274506268)) (node (lf 828759099600830600) (lf 15101304989) (lf 3539301) (lf 8855446060660679245876)) (node (lf 7010591510958326464662) (lf 66528037642341) (lf 136350985551916) (lf 8191093033839028895752))) (node (node (node (lf 46731190542357) (lf 81368826855444) (lf 46731190542357) (lf 46731190542357)) (lf 15638143113) (lf 2039929) (lf 8633850929201975492632)) (node (lf 6375612447) (lf 103367511405016791359471638) (lf 3391797) (lf 8855392004271011168284)) (node (lf 130304007577765) (lf 53332689952801) (lf 3473785) (lf 8633995063081749282874)) (node (lf 2039993) (lf 15839617250) (lf 116560447045686) (lf 1071931485487185928)))) (node (node (node (node (lf 548899) (lf 738671705165299724) (lf 548899) (lf 548899)) (lf 12819308705) (lf 131957436268774) (lf 119860995244116)) (node (node (lf 117659959230615) (lf 90164919877668) (lf 117659959230615) (lf 117659959230615)) (lf 5436465227) (lf 3482023) (lf 8633913979596758794264)) (node (lf 2886000675) (lf 123709622509781) (lf 3195211) (lf 8265096202707324796972)) (node (lf 16174686381) (lf 15772475619) (lf 131951596797976) (lf 9150593983432754987092))) (node (node (node (lf 9739988966106397196292) (lf 2818785292) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 14295867589) (lf 679987) (lf 126458870415456)) (node (node (lf 119307280507029) (lf 127555697705002) (lf 119307280507029) (lf 119307280507029)) (lf 16175079633) (lf 3244303) (lf 8412679151501408124952)) (node (lf 11208532105) (lf 1558297154224275530) (lf 3440987) (lf 8265060178308352278580)) (node (lf 1098979476296319140) (lf 131407277777063) (lf 98967589650476) (lf 7305586267904576503816))) (node (node (node (lf 5435957261) (lf 747678904554307604) (lf 5435957261) (lf 5435957261)) (lf 15638143175) (lf 7986798679) (lf 8412417942723020161048)) (node (node (lf 18143888236557) (lf 1071984267011932264) (lf 18143888236557) (lf 18143888236557)) (lf 121510599237781) (lf 3244321) (lf 7896017197248293535772)) (node (lf 1044936280432214152) (lf 1826911) (lf 3285391) (lf 8264979114614571089974)) (node (lf 12416639157) (lf 15638257893) (lf 112162266251316) (lf 828753600028393480))) (node (node (node (lf 83418980732527781374738436) (lf 82468338483222) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 1044953874766020744) (lf 206716307046488) (lf 7822230218754297856024)) (node (lf 4228112407) (lf 9076798002144061571270) (lf 3522871) (lf 8634040082585348653084)) (node (lf 15839109284) (lf 1585320401457250336) (lf 3219847) (lf 8855392020763685584954)) (node (lf 3959775259) (lf 16175177957) (lf 112162668904506) (lf 101164197167112)))) (node (node (node (node (lf 2483101701) (lf 101165002031116) (lf 2483101701) (lf 2483101701)) (lf 12752191664) (lf 1657386792662138928) (lf 128657088397396)) (node (node (lf 13745439023113) (lf 828759099599880230) (lf 13745439023113) (lf 13745439023113)) (lf 5302214727) (lf 3211529) (lf 8412634115505134338072)) (node (lf 12148121765) (lf 16711885015) (lf 3211601) (lf 8486511174787770613804)) (node (lf 3691421747) (lf 1603338648727339076) (lf 100066027552796) (lf 134702523793446))) (node (node (node (lf 1188963496839159814) (lf 87963749056524) (lf 1188963496839159814) (lf 1188963496839159814)) (lf 125358554316997) (lf 2023603) (lf 131956697071716)) (node (node (lf 88520954912905) (lf 1044936280431722544) (lf 88520954912905) (lf 88520954912905)) (lf 6107603027) (lf 3227925) (lf 8634058094784834912280)) (node (lf 15637880999) (lf 14765744338) (lf 3342687) (lf 8412670159695316156468)) (node (lf 34638307581975) (lf 8781695141208057757862) (lf 116559775957036) (lf 747672307484540936))) (node (node (node (lf 3288604689) (lf 81368826724372) (lf 3288604689) (lf 3288604689)) (lf 15638077637) (lf 16712130775) (lf 9150287705672744402968)) (node (lf 2214830093) (lf 9002984002601856041108) (lf 3309863) (lf 9150395794262824747036)) (node (lf 10994736874783114616866) (lf 123710025195735) (lf 3359091) (lf 8265105215404137693238)) (node (lf 12416639129) (lf 1908965) (lf 123157382692916) (lf 7969741112153366380552))) (node (node (node (lf 117110136348821) (lf 87965896540186) (lf 117110136348821) (lf 117110136348821)) (lf 12175328519692063694914) (lf 1121530463204868280) (lf 8486313005409049673752)) (node (lf 53328528777241) (lf 1777753) (lf 3178821) (lf 7527082324569524437036)) (node (lf 4228259887) (lf 123710025113761) (lf 94568200896536) (lf 8412697184591615311930)) (node (lf 1532082) (lf 15906676909) (lf 123157785346106) (lf 1071957875511640072)))) (node (node (node (node (lf 4630618117) (lf 81368826675212) (lf 4630618117) (lf 4630618117)) (lf 4765294659) (lf 132507191877809) (lf 126458199326806)) (node (node (lf 18143619751945) (lf 101166210433062) (lf 18143619751945) (lf 18143619751945)) (lf 7449862223) (lf 3178765) (lf 7896161310237346398232)) (node (lf 125356406571173) (lf 123709622493337) (lf 3391829) (lf 7822239241346715402292)) (node (lf 12282405043) (lf 9003074085041039229124) (lf 117658213859356) (lf 74769609359368))) (node (node (node (lf 9887797112474236461060) (lf 101166210138124) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 15436792007) (lf 1108019663920054450) (lf 136355146301546)) (node (node (lf 7969822186296669536392) (lf 936856486981271620) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 14698586323) (lf 3490073) (lf 9150666008041444212760)) (node (lf 15637880997) (lf 14832853197) (lf 3514795) (lf 8412679166894570913844)) (node (lf 11437512780695877238806) (lf 1908841) (lf 125355869110316) (lf 891787497707880456))) (node (node (node (lf 1812111379) (lf 828750302298767380) (lf 1812111379) (lf 1812111379)) (lf 15637979273) (lf 2023607) (lf 7895981166252251250712)) (node (lf 14765260957) (lf 52232775720983) (lf 3408175) (lf 8264979100320919928860)) (node (lf 24741897609229) (lf 123160269373654) (lf 3375481) (lf 7822338323837052616762)) (node (lf 1515701) (lf 61030076604459) (lf 131953475846196) (lf 101164196904968))) (node (node (node (lf 954862087519273109) (lf 114361557975066) (lf 954862087519273109) (lf 954862087519273109)) (lf 42336231399437) (lf 16510730462) (lf 8412535036313332006936)) (node (lf 10805813401) (lf 66526963769431) (lf 3342661) (lf 8412526040109193527340)) (node (lf 7449468971) (lf 1013431976714764448) (lf 116558433779736) (lf 8855464078357723643962)) (node (lf 434221) (lf 62129856929895) (lf 131953878499386) (lf 891787497976676360))))) (node (node (node (node (node (lf 548869) (lf 675621309442588684) (lf 548869) (lf 548869)) (lf 12819325111) (lf 16175194347) (lf 128656551526476)) (node (node (lf 118209782161559) (lf 87965896622112) (lf 118209782161559) (lf 118209782161559)) (lf 129756332400836) (lf 3187075) (lf 8264979098121896673304)) (node (lf 2885984291) (lf 66526426865689) (lf 3293511) (lf 8486340038001930223660)) (node (lf 1369121227842879504) (lf 7181492323) (lf 1035911484024225799) (lf 8412679184486756958292))) (node (node (node (lf 319495) (lf 1071938082556772364) (lf 319495) (lf 319495)) (lf 55531042086981) (lf 974931) (lf 131956025983066)) (node (node (lf 88520954929301) (lf 108863999754282) (lf 88520954929301) (lf 88520954929301)) (lf 12396716473473078771728) (lf 3326221) (lf 9150539907251877609496)) (node (lf 15436529831) (lf 16711884953) (lf 3277145) (lf 8264979113515059462196)) (node (lf 3557072917) (lf 61029942616135) (lf 128653330300956) (lf 6124985639985762959368))) (node (node (node (lf 1140957193) (lf 114361557975052) (lf 1140957193) (lf 1140957193)) (lf 14564335815) (lf 8121147495) (lf 7526974227183351070744)) (node (node (lf 10404369013426501148690) (lf 127555697705034) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 1531272257522516036) (lf 3293467) (lf 6862999529118679597084)) (node (lf 1044936280432230564) (lf 14832804045) (lf 3342697) (lf 9150593965840568942644)) (node (lf 9076653869361651925158) (lf 1621361844068098150) (lf 100067638165556) (lf 8781388844198808289288))) (node (node (node (lf 46732801155093) (lf 972878684514615316) (lf 46732801155093) (lf 46732801155093)) (lf 1044953874766020804) (lf 1693419988264484952) (lf 9150359763266782461976)) (node (lf 2080595991) (lf 122610110881943) (lf 3506485) (lf 9150539909450900865052)) (node (lf 11812577444) (lf 53332287299617) (lf 3506553) (lf 8855355991966666555450)) (node (lf 1531963) (lf 16175177963) (lf 123157516910646) (lf 8191147077034557440008)))) (node (node (node (node (lf 9518817198302440767492) (lf 747678904554258444) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 12819243169) (lf 62129856913457) (lf 123159530176596)) (node (node (lf 14362787991) (lf 792723699337134116) (lf 14362787991) (lf 14362787991)) (lf 5436465223) (lf 3514795) (lf 8855274908481676066840)) (node (lf 1351717) (lf 14564384981) (lf 3244363) (lf 9150539918246993887276)) (node (lf 16174686381) (lf 128658297356515) (lf 136349643374616) (lf 8412724221582542372950))) (node (node (node (lf 9739988966106397196292) (lf 12348243980) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 15369609413) (lf 1666396739890462770) (lf 128657893703776)) (node (node (lf 88520954929289) (lf 1071965570347876394) (lf 88520954929289) (lf 88520954929289)) (lf 131956429430988) (lf 3260687) (lf 8486466127796380549144)) (node (lf 15637733541) (lf 1558297154224275482) (lf 3244383) (lf 8855355988668131672116)) (node (lf 1098979476296319124) (lf 131407143297191) (lf 100067101294636) (lf 675614715862499336))) (node (node (node (lf 2214731785) (lf 81366679240724) (lf 2214731785) (lf 2214731785)) (lf 14564253833) (lf 7986667575) (lf 8486204919017992585240)) (node (lf 2214830107) (lf 119311307415701) (lf 3277089) (lf 8264952078723155656732)) (node (lf 58827831877675) (lf 53332690034775) (lf 3309935) (lf 8412553067204515938358)) (node (lf 12416639157) (lf 16712016103) (lf 954862082686615559) (lf 7010510420318724866056))) (node (node (node (lf 99516339658901) (lf 101165136691222) (lf 99516339658901) (lf 99516339658901)) (lf 58829979623499) (lf 1121531563521933528) (lf 7896017195049270280216)) (node (lf 6375858207) (lf 9076798002144061571222) (lf 3277119) (lf 8412724189696705167388)) (node (lf 129754184655012) (lf 1585320401054597152) (lf 3416479) (lf 8265105217603160948794)) (node (lf 34638576050203) (lf 16175177933) (lf 116560715481146) (lf 972878683709308936)))) (node (node (node (node (lf 4630585349) (lf 855765297221763084) (lf 4630585349) (lf 4630585349)) (lf 12752191648) (lf 1657386792661942320) (lf 136353669906516)) (node (node (lf 18143619768329) (lf 855785095410728998) (lf 18143619768329) (lf 18143619768329)) (lf 6375989323) (lf 3227913) (lf 8486421091800106762264)) (node (lf 15369347237) (lf 14564384921) (lf 3244369) (lf 9150593961442522431532)) (node (lf 3959857203) (lf 1603338648727339044) (lf 102265050841116) (lf 666607512983797768))) (node (node (node (lf 1253513) (lf 101165807435788) (lf 1253513) (lf 1253513)) (lf 12027664488512300269574) (lf 1859795) (lf 136354743648356)) (node (node (lf 119307817394325) (lf 972881985465417790) (lf 119307817394325) (lf 119307817394325)) (lf 6107619411) (lf 3162391) (lf 8412724187497681911832)) (node (lf 12416589989) (lf 14899962066) (lf 3408225) (lf 8855392017465150701620)) (node (lf 11437260579116744491030) (lf 9076843046387410583718) (lf 117659287601196) (lf 74769609474056))) (node (node (node (lf 5436088337) (lf 972858889278275604) (lf 5436088337) (lf 5436088337)) (lf 14027366537) (lf 16712130743) (lf 6641602569237720039448)) (node (lf 121506840682645) (lf 9003002018649834291348) (lf 3326247) (lf 8264961085922410414108)) (node (lf 1417261) (lf 15101321435) (lf 3391859) (lf 8412724203990356328502)) (node (lf 16711622839) (lf 1974505) (lf 125356405981236) (lf 8191102041038283653128))) (node (node (node (lf 98966516727957) (lf 972865486348091418) (lf 98966516727957) (lf 98966516727957)) (lf 1679437) (lf 1941725) (lf 8855247886883911794712)) (node (lf 53328528744465) (lf 53332287348821) (lf 3195205) (lf 7822230229749414133804)) (node (lf 7449485359) (lf 123709890896033) (lf 98966247473176) (lf 8486511182484352008250)) (node (lf 483381) (lf 15906480301) (lf 125356808634426) (lf 7305766411889671651336)))) (node (node (node (node (lf 4630683653) (lf 936830091722391564) (lf 4630683653) (lf 4630683653)) (lf 5033730115) (lf 132507057660081) (lf 136353804124246)) (node (node (lf 48930482233365) (lf 936849888703545382) (lf 48930482233365) (lf 48930482233365)) (lf 1712209) (lf 3195149) (lf 8043735262827291246616)) (node (lf 1368103) (lf 16711885013) (lf 3424597) (lf 8264961099116549947444)) (node (lf 12550840499) (lf 9003074085041039229092) (lf 119857237147676) (lf 891787497707765768))) (node (node (node (lf 9887797121270329483268) (lf 4966400012) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 14027382981) (lf 2040053) (lf 136355548954736)) (node (node (lf 7969822190145161576584) (lf 1044942878038360132) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 14698602707) (lf 3162395) (lf 6641602571436743295004)) (node (lf 12416589961) (lf 14832853149) (lf 3375461) (lf 9150548929844295155764)) (node (lf 11437512784544503480342) (lf 62129454243941) (lf 126455380754476) (lf 74771756957704))) (node (node (node (lf 1812127763) (lf 7305631310497920057364) (lf 1812127763) (lf 1812127763)) (lf 15638143185) (lf 16577781975) (lf 8264916047727113371672)) (node (lf 14765236372) (lf 48934106488855) (lf 3178801) (lf 8412553052910864777244)) (node (lf 3020251149) (lf 1843297) (lf 3408249) (lf 7896125300132025040954)) (node (lf 12416622745) (lf 1630363545429098570) (lf 136351522422836) (lf 891787497708011528))) (node (node (node (lf 1237015) (lf 118759604551706) (lf 1237015) (lf 1237015)) (lf 44535388872717) (lf 16510730430) (lf 8486322012608304431128)) (node (lf 123705863938201) (lf 53332287348761) (lf 3162439) (lf 8486313016404165951532)) (node (lf 4228243495) (lf 1013430876934635680) (lf 963853888912556039) (lf 8855491099955487916090)) (node (lf 434205) (lf 62129856929871) (lf 136351925076026) (lf 8191246156226359771144))))))
set_option maxRecDepth 524288 in
private def p14409 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x6bc04780d900de02ac22a886783ee177a0c9c089011e064c2cb81af10ce02ac47984550bfd23ce0c985970112219c4898061011e0c4c2f785e30896037419f83450be617d415a830311e5219e04481930b2e11ce07e80d888ab115423941af815a02cc06c41938bc60224047807f12d60c642ff844b10ce0bd405680b308d61574275819312ae06ea0c9c193032a06bc2e5486792d6219c100895b0b61222643f8849019a2222433c96f011e02244b583190bfe040c489820f0bea219c18185ef05760b4c23b816b040216c24b7c96b042e023c044896b063217fc08189130bea219c18185ef057613b410a85ed0322062c2fe82af0b620a8401c88468633115418c847292d725ac4b6c1ff0b9525ae0f0808890cf219c43f80d1109125a613d8279103124be246856491a323442af84d9059110a61118295125e08da0dfc8210136201a0dbc1b7085206fa475c45511d5259e00884a584f600f20a9c15b007612940a94965898a128c01e4559803e15624b1c053005d2586162830a801f003c24a415582e2041c0ac815492bf0a6c1d3823881af085c06b847883e3081c0d081f092bb0e0c1cb44d1870613424adc18b043511d60f2847492b30d0416849578406085a4aac2bd05a1254e19d82bd05a5067e0cf81f4885713642a0839508560b1a4a8c23105760b524a7c23105ad06c608c81b0929b0aec1694445888a11e229bc101042d14b629b83688a3f147c296494b8322086a4a4c22b128f137428a49458abe11aa4a1c23f05a125061c5839e927f062c10a493d8696037249dc49f0a0124e61118937847224d62868030926712dc24e493180a200c2497c50d005d107620e840c925b0afc198457187ee0a221aac2bf06720d54198443d87d215c21c7c38f087924ae1a484789253142411b44ab82f612aa493c1b301112496008827f124700bc472c8e5007910be2178491037524861c5839c87c70f9c20383e2923f011c008802e923b0d1c23c491b871a0f9248cc30f057613b2483c21d046d15c61c583e48adb12d4250456b84fe00f22adc2cf00f51566162806c89ff13fc2814555843a08e22a7c2ad0845153615484228a8f01dc29ec07b0a770d2406e41cb8116118c0e341c5838a10d40e544b1804e12c2243c029090d11be02982a28063008c0184033804600ca017c023005d04860138120847300a411c4237805208da042c025010910fe21f846e896b156c25a450b8ad6241a242c56b090913ce2b5850a89d313cc27445358a7a14ea290c53d0a4112262b8848889e313c42a3453389e214d2294c4f10a511466278851889fb13c427e45318a66153a293c54d0a6113de2a68526899f1534267400f8ada003a26ec56d09ed10be2ac842e89131554217418389ba060a007c489001d1216242800e8a07009c281491181c2244223ac43f08e90e7e220839e85a7110c169439d88820e721d1c44107450e8622083a085af110c16b42d588860b52168c44305a106be22281ae836311140d841ad888a06b2238c43f08e111ce21f8472922f0fcc23c4915814603ea058c0b10111244e05380889223017406580c288df0c5422a846e90c3218406680cb1039218641c80d110c1243e1ba835c91ef0dcc082456f87d605aa288c4f10a2112fe2b584be895f08ec17842a788220a9a091c0270245011625780448a1b1304249450382f223da256c56d0a1912a602284a9095a15ac2ad84930a0615bc11b490d84de17ea277c011007d08162a684ef0409242e048808a9213103c28b490789520112258c4b1024515be00380308aaf15bc2ab842e802b008c00a4035881e138a016c0230069005600a802c91fb008c47e49018046005c01744db8a66136a47fc2e7011513e62ad84f88a1313c428444ab83de011425580c291f7008c023803b005e239620784a08ac707bc0a9432f856e0d3c19745618a3213c425344a589b614cc25240db81fa036a247c48f0a4114fe472836a8a5715bc295451d8ac6158226cc56f0a39135609481c689a715ac26c44cd8ab6134a24bc4cd081f156c24b4189881e062224fc56d093d13461cb842f11f614fa245c0271201121e26884d5090e122c249850711fd2416256804491ff23fc01849038ab6140a480c10d0245138601d8187093e15b427048ff800e08e225bc56b096d23f60168553808a154c24944c58a9a131227fc8fd09a1132e2b584d0898315ac27f44ab898215b425540f980aa03e40228553099523f62b58492896715b425948fb8ae2155247cc48b09a915262b7854889631354022848b096123de086812089bf061c02284df0aa715ac254448d891a154a141c29f050523d6204847e89db110c116834705a1124624884ec91e70b24290846b091f123c2b344e58ade1392478c445033a06ba477c457087e075c239451f8a3e0b22275c57109d50c4e22182bb06260d2403882d291db020c0dd48eb887e0794239451f8ac6147a25ec48f0979148e2b8852291d308a400784f50ad61212473c46706d223962b085630a71238e22281dd03592386053807691bf0bac1ae4001800e000c000828f05be08dc04288dd8a0a12e62a684b891b702bc082434386860a2a46cc43f08a211ca289c2a309fe15ac28948d788960c2423548d588d20e5c2af85418ade1502469c449060211aa468c44b08d5233e1a782b70659) (q (ReplayFast.packedGroup 6 0x1e2375c21f04f209c21c9c021072608aa2f8c0fd042d17be13f801d009a0a3c10e85ef120e140448184dd0a2e08a418282a28bdf09fc00e804d05f60bfc11489470545178e17d82ff06021e322e8c903046d147622383830a3a11a21bdc3ab06f51516194835c891700640248544807f058c01f446b889211aa218c17909150ee61c4839e876b0ee421883b48a8b034c2a2428b87ee0a2a2dbc53f08d915b611182708ac70cec23c4545807a15b40364539801a001449b445188a211c2287c22b09ba125226dc93b0079115e22b81d708e1131e26e8228890f082410c4123890e048a251c6eb05fa1bba1bdc1810245054e27c850e8013117423f400383de056c1bd80c3000600240a9437b898e131426d84a30ac6001401d415382e2054a1acc0a701150bb61ac830d06f60aec4a182ec8a3b157c2a0839489d3102422c847c88430e141ca41d183a223c21cbc1e508e10e1e1c4887a8703118c176436d87fa0e1c1ef41b1817a0db41de81b1031e17f40d581170bee0f141df85ff0ba217e21b6c5e3017a06c4087818b022a045c0b585cb0bee11dc1f581950bf60e141cb854509d206a40ff806101be165a0d8c84f017906b60b080bc82370fd408d816c82c3062c08a8166817b0e042db85ff06da17f40d585e3089616c407f80bd08d211ac1e285f7040207f42cb85cb020206c42fa8075060617ba05ec5b10402165c08085f503fa172c2b385350bfa02f428e834d10a217c422d847d02c206b41e88420835b0f142fb823b02320bcc21d81ac82c317f42fc83c30bf21594246855f0a8217f41fd840d082a10f40b0895d0bed147608085f506d60da407882a1127a17b205ec2f506120bf418185790be217bc01b8313017a165c039896c884322b40af884a86db06ac1c085b103220f5c43e812708420a7c2db85ff0bc60ab42fa821b01e2102422c847d069a0db429c851d0402235c2cb80fd0af121f60c883d703560e042d8814710fa0464455487d87ae06440d5814b070216dc2ff85b110fa17e4210840908b2092c1dc487d8bee06441e088ad1096056c45a4851869a0d3c42885f287030e042db885690f70f2c1ce486988b223d2210c1910812108242ec33f01b9214619f83328b6f06ac22885b68ba3114c23845b787b211c218cc1f906310e060fc83808ad3040c10d4483869a0fec24142c78a420b1a276c0fd01b9108e0c88422870306ac2d784ed0b6a0e0418c451b90ba2144066881486af0ce41ab4381889604042dd8381056a146c19f85b887030c0c235855f0ace136429a838105920b1c078806106de037c1a585b304fe09e442244ed8b5e06ac07f85d111620af42dc85750ad21644060882f10f621a404185b705762344186895910fe026c3dd84ed04ae16cc13d887c91a316442ba85bb020a03d4439456981be01d42b448b18ba207ec2c8883380e2037a2e8c349063307ec2c841ab81fe079441988b103560c640ee856983ee16b228dc2b1056a0cd42dc438181ba036419f80610ba216e218cc18b031e05ac0b383eb07ea0c640ee81f70bb90c6608781e303ba0e0418c855f0a8207dc2ed851b0bad0e062258380863311ac23482f5078a0f0c2c2863311a60c1c30d88d10c21084608b8166835722c42d881e51066178c0d582110b2d063e0c785e6842307744b641ab82020c642fa810f042201840d585cb032a06a4274856911ae078c2bc421181b2037c10888ed88ee05aa458c1f91161234615d84af88be12ba45bc26f103922c60ee88ab83fa172a42dc341061a25322f2c385072d0d5e1ab8332868b17941a280cd01a2216a1a2c5e51022032c41a4101868a040406e4889860a174615a82c8857b0cec15e457d911217442bb80690af9174603280630ba122262b9859300ce166a441c44f11d921de15982fb059120ce41985fe90af07e42e2453d8a7a0362419c1dd10cd0af615e83348633059c0b68211035f11dc06e40ff8112078c07f419382ce171207fc19301fe06bc0478089063220ca427c18b02cd20ce0fd85aa8bcf0fc40b545e5905a21c4069884e8923004414a893883db11dc2ca41af835e03fc0c981ed08ee07e42ca8590837706ec24884688b8f07e42c842bf857e0d6c19b4595831605aa28dc385078a0e5a1bec11502d907b60fd8192835f02240d78317011d06be04781af03da0df222ac44b0a350df60c980ff03f6167a0f6c08f011207b4081837c83db07b407f819308aa01fc047894d016207ec2ca85a10b360c0c2e382031155171e225819b0a35115604781ed129a03fc0c985c70b2a179406084548b8f023c4a6808900fe078c2e3445588aa215a2e3c9570bce066c0fd844b0b360c0c28dc1bb08d61246248856888ab21dc069883283db023c0d780ff03260224055891306fa146c22a806103da171c2f3c1fb0b41171e18181fb0b3507b60f681fb0b360ad4468451b8b3e07dc2e98073116e22221bec35906f9115603981fb03ee164a0f6c1fb0b2906be15f833481ff179c22a8089035e023c189819301fa24f407f80d901ba0184037833f03da0e060fb85c683db066c22581f70ba217342ea85d3056a0c0c164851b091207b41c083e50bb507b613788b103da220a45bc60d060618822f3c47701ba244c06f45e58bca0c0c2f340ff868a03fc06e48ab90fe22ac0f788b688ab02240c980fd0112) (ReplayFast.packedGroup 6 0x6c228863d0fba1fb409583dd0fe904ae00d87ed0f760ef4228847b0812061c3f886288037006c0eb82090355006e1de8235074a057c31b863d070a058c1fd847b081218fc00d87bf0f421f841ef88050a9203ac14c855102561f440bc810d0962012c0268416825704ac098883b0325006e11a863d02c611ec20481870c520e9414a822304721404283849f11f2076c218826f04d60cac3d187d7025604c43e2801b0fcd09ae3da8799025604c43d9801b0f71061e0c3833283b71edc3f181db06560ec20b1c3b5025604c40b385c504d60aa41ee879d0f86058c3ed42a98f4a1fa40b187c684d71e8441d87e0846b11641c6882e83b713a431f845908ee246c31e81870c52076c1a083470c620abc30482a104de200a0edc1db069616ac06088cf0bfd076e30b86370c1208d4113826f0ff5061e19c82bd067a0abc11a826a82bf0ef43fe87df0f7a057c1cb8637055211dc48d83150c7a0f74400847b030e18a415e833d03b6185a154c3d708b20aa423d831487af1eb43de43b1866618a218ac7bd0fbe1fdc0f981ef0bfd0aa63ef87fd10020ec41ee838d0c79076e304892b0fd5057e0ed815f03cb079418a415f8f3e1f7c3fe83bd0c6e0efc31f83e30c7a057c3fc826b04fa0aa4304415f92560f5c0af85c49257182411a826f057a18a23f5c2270ff11eb619981870c510c561de845083b70ef431d8475064e0c542c4808b0c3a1eb404185e903b61faa480c18f0179239e26085248a9b00cc286c50d11c50f5e1eb818d0a99234e26084f48a270a3c28988e289b70134471827b09b51b9e02989008dab1b9c03386d490e70c1c356436d87fa25541b6485f888624aa42cc20b127d10ae2158914905f102c1d8439f8816002201ac11707ea0e7a00ac0350029158e221856284e711241a788e682a7087c139815304550f861c683e086872164439882e85570aac1a1485981a620ba1cec3e90739214e14d88d28a1f005c10f827d0a1e10b6023803085cb10b4172484d909a206a41bc837101d213642f80cd10a520de42680cd10b120be41b80cb105d21ce0688872911b223420c44e1802213824ccc01100751ffe02f80848fe30cac3f841878ffe0cac3fe4035806a061a492c2df06151c260fb87088e2f13f42534369853a0a4c1b441bd87122492013c025004e06f2043c087017d1c3e14682a484db00dc136470b8e16197c181865a8ccf1c3c38b83050ccd1c2e18483070e190bee38582fa92ab09e4209403f831600fa4a0c119109124e60e688f0925f24e41ef483b82ba20ea491c299120d238e14a8223046d231613e892291830fa41ea894087b30f641e7488f82ae00ea446c92f08d121260ce88e2801f003c01847ef84620e1a1f3c0930fdd0f861f383e088470f5c211401b8096006a176c33b12a90a1e1a082ec850b0a1c23b82848fdf038c02d426d84760c5c136454b8806152c48182388007012c00147818fde212446288c10923011c248440586121e0217fc2ff0e2d0f8620283e0907720ec447815b111915ae00e856a932f07f40fb870280b7016c042494b86061a0a0e4c08b03911e0e0e8819d0397072c0e24713869615c20cbc197032a1d321f2c3eb07c91a7e34f82f9060e1aa234fc69f06021e0a385c70b05f20c1c32e470b8e160c0432d42fb8e1e1c4c17d866685e3022417841dd83ba252a28ac2250a39037e03d80de895b12b428a49958d6e0c043c7499385fa0c24356499185fa1e1a158c22505611d0e28e8742931f074c4b7442387de0aa4211498d85fa0c0c385498b861e25324c4c5610545251622589448d570c1c17c86aa8a4f01142938350930f0d3c1b549478712251a4c2c0671111260e0fe85b887430e241d049478476251a4c0c1fd0b69235e1ad88d68373065422581b890670d24419497d92fa19c4180873a92ff085c09b821892fb0c2417e866e85ff199c17f871292f708240f949798412085a4bbc6b104de1a423aac44908961d524bac45b119f082424048ab85760d24455452d869e14b44674543857622aa1f9c461024a0e241e683b285630ac4168422f87e608ba1cec3d507390b1e16385428a6314c42834945832a155c4a24973844e10aa365c6f704021b2a4b8c327116125be0c8821492db0e244adc46112b5255e223895692d70be4181878e92bb07f4361495b824a0eda47dc18d11f5255e1e08468928f117c1d846e985f21ba24a1c03700ed24f60fb87788a5b14ac296422f845e0e1a49dc55f08d924e62a48551082524de0c588fa925b023c05f416f831605ba492c3cd073d0e8e08b83a2922b157c23348fb822e05ba34ec2fd0d3919160fb86448dbb23ec0ff81f70db923ee39381fb0d9d1b6647d81f703fe1b6247dc6cb03f61c8a39fc0f1040608620bac30305ee1cfa001c175000512ae07484aa89c3012c270451d878214720b4c04f122900fe1f581688037006c01f456b809a15aa2a6c3ef0a9923d602689248dd70a34375428b86960a2a176c45b05d923ce1df895c91af0cfc49644ef808e13ba0e8c06f03a1234e1d5812291a310ec0fa48b585420da243bc877091e234a43bc06710ed22c61ec847491570c3c16843cf83ca11421cbc3cf08a60e5a004c20b001114e620c892f08d9048e29c812290fb231c46683dd11590b4e1a082d290f711841c483b090a3004447d478d8152))) (q (ReplayFast.packedGroup 6 0x18ca0c6c18d003500e609981dd026614f410280390b26063c0f3c2010b5900e60998039039f05e409fc939024d00e609981dd007102ae1f8837c807300e421182050266006c03b85d7056e0f041f085d88073108c1028133087a00e403b82b6807302ac1f6843d084604cc0cf811b027e0a240cf8133007216cc2e085750b6209bc060887501ea073c2dd4039833e04cc0f38267007209d42bc85fb04de20e407a81cf0be909d609980c1029e20ac2c580f5039e09d2133c5ed029e181a0f3c19f03ce17b42bd80c110e203d40e7860483cf00e441f882d04de03042fd413f833e16042cf86030b7200e409f883501ea18840e7c341088902ae21e8423040a04cc03c82b7033e046c055859f0b7204fc1a240ab826608142118079056e067c05585730b2e16642d3859104de053c4328887012621b445481cf011102ae0cf8133068a08f413380ab0c2a181c2fd85c100ca00e406088088157067c05581e6856f174c2c985cd0bb609bc11e42a9833e08040fd81610b610a262e38596840b07fc1024275803618bc21e83e10c560f043164267803616042bd826f0b1610f4133423d90c208f443a80d31061081610281330512036413a4289834a04cc2a3427583fa063c2c842678b0a0f841e08588847b218442a4205834a04cc00d83bd04ea0f0c11e820500f603640ff85a5071200d4119c1fd0b21081600d8275078608cc11e82a9057a069403b826703fe10f42d385a5045e081411885990b420e1c13782a108ee14b42a1859c84cf07fc2cf423d803609d41e28133034a07fc29e85a28467006c13a83c3078a069409983bd046601ec06c857d047a099c0ff857284cf10f418383090602184c2cd860b0c2a183c1c4822f06aa00d4300860d0b6a00e445b423d8b0a0c1c3084233803609d41e281a5077a0aa403b82330b0a0c24180862b10b6186a119c2f505120d044a88477046208cc1578387047a099a144c2f5129d08ce1a3823305110aa60d281330a7909d609981a503fe14f42d4426b83fe16a20afc34702bd08d600d85dd078a0f0c2eb822f0bb108461188542840b0d0418d894e83e717cc48685ec83cf09bc2d941e583fe168a099c1e7026607944bd81f3040a07dc0c9420581fe07920f9c01b0bba0f1407f85d683cb25ec09981ad835a07920f3c13303af063c4bd81d703cb16b40fc85ca83af063c0d6c1f703fa16c20c9c01b0bee0f142fe4133824e0674099418d87820f1431c4133824e21240e68133041e04a40e54187803616941e085a282fb006c2e183c50b7904c6106813082f30af442e80788037006c4bd85ff02f2058442b4179803625ec43385fe82cf063408e416383ea02f200dc3bd00360e5c21f823c82bf08b42b84127833e06b200dc3bd079e006c0cf816110ae17fa00dc1e50bbe006c0f881f70bfd006e00d81e50bbe049c0a3c1e3008a03f40af821a803707942ef801b024f07fc2d5401b8192006c0f285eb011200ac1de8045020218c429e820d041e052c09383a5028e229c459884302e2056c2704147877a006c015814d021e07940a3886f092220a20a3c5df0b1e065401580950136020c0d487810c3e139c18785210c2e037c444833f0c5104fe2f9814f0c4902ae0a785f304de17b200dc01b0156074c099c20b0429006e09f80ab003610f41de845703e206440c5863d0c7617fc206863f0b8a053c1fe87e5115e04cc1d48892827f02ac00d83bd12d902ae055811582be011207fc3f5126d02ae00d80ff041202aa07fc01b03e602ae10880bc808b04c40c9401b803601140f28637006e03fc31d8127077e18fc08a81c70c7e240431f819f0156179c08e40ab833e177c2c783bd028e083429e85ab00ee018c055411583ca18dc07f863b077e064431f40ff806e07941de80ff022a04fc0c9411583ca0ef401b80ff030e07cc0b385ff022a219a07fc0ff02bf08240c580bc81ff022431b82350c7a0e1422c82030b1e17ac07f83b5076e11ec21b833705e618a430f82b7089e020c10481b1033610ba07fc12d02ce031e10480bc81570d1441b884d075210c41e384f109ad012e19c8334808b082c1de8457008a263c31f404584160ef422b863708ba0efc31d81d302c5006e022801b077a012c22b863a8097012c02283bd01560efc22b85ff0c7e063c42b40ab88ae18da025c1f1008b006c0af8127008a012c3e487d104d61f6414a8223074e05f42a5404b877a0ea431d85e908ea012c16c808f064e162404187ab0f5e1ec40bc829504460f74201853112bd012e1d483bd087e1872022c0450752079431d4045824e1ed402287a90112012c02e87a701561f32025c127008a1ea404782d901fe079c3da87d1009611ec3eb832b01d60c52025c127008a075c3d44045824e1f4411182950f361ed43e4802900be039c15487d708f61f3c0bd81ef040a0b6416f87d506660d7419480c709921314288804504ea012c02683db0f9610743e9433386e20dcc3e987c1009a033425542058f921ed43e781ef02f6039c3e888e3040a141218ac7d104460a543da80c70ba2130a154c7b501ce1f44111829505c60cac1a985d10a5d09ae3e483dd0fb1076e06680fa83af07cc07f41c783e624020d5c46102c5006e1de8459003604c40b18193927e061e0f980bc82c704941db8439038d04c60e9812b83e606aa00dc3bd046a) (q (ReplayFast.packedGroup 6 0x19da11ec1ff0d8908e616f88e2846b23740df421585421062043c037062e021a102c32b052e149a032c2bb12b1018e10286d500ca018c39c42058d4e1954034867882ff0c1c202417b82fe05ec44840e981d21c940fd86cc81d307fc0fb86da80930384024400381d2000a0f7c2950ad9079e147890683cb02a403b41e187de0aaa0eec1d310b1076e1c5839c83a3004421641cf85b6248a0e6c3e91241072e1fa88fa809301240ed41bf81ce1ffa0adc15b133106d61138303085506be1a480710642253a0d2c3d104d9067e23f82031105029604180a4832714fc23540cf865e033c4c3418987aa0e8a0c0c1cb011105661a382d0812f221443580970f990486105812082ab00741148717007903ee07180fa8287101c004414185320d8c16d823711ce0c2a09ec3f10ac5031600e8049019a259406241358542104a052c46d014a12f42b34123917222b40f788808243067442481cd09aa0852076c34106fd019e03280670d9d02c6058806500ce1b4a058c6e500c61cda047c5e3011e0c1c1848784811f178c3c985e3060a1e22028c0510d761a9c17b86b280a3014435586a080a30c0c34e403187e2217a016c1f90e4d005602a813c800f048400a8007026a203c047808b0366024401684930996140c408402d82b21e5c0ee8140800f0484003801581da201a003c015103e00b4003881b026a203c0a0805102b21e5c17482eb1042208c1b080b1103a145c151803112d104860168141026a203c0b981590f2e0144011890502b21e5c0a08135101e005440f840f021a2064003881b048202c2086c017038d0056086801b0029043641380071036050409a880f02b21e5c0288249048e02c441284e3031100b60e881e1103d001e0d28135101e001c40f802d028205cc0ac879700a2048a059c0b3011500b61d583a9002a209a003c811026a203c0ac8797028206044138007102e00b440480eb08f6208a076c0e7101100b609a880f021a0a3c0ac8797028205cc02880230a1624142548493099a0b6401681210122020c0764007826a203c086828f02b21e5c0a0817300a2008c003850b120a12a424984cd05b200b40908091036a03b60458806800f0a3c0ac8797028204d4407817300a203b440381430242135c2658493126200b4003809101160b64494414381da201c0d98192826b04d40e741419026006c0a0413d82ee2412097c28f0aa902c60b98051081e133401680050122249c0df4031835e090c4124015904a050440988150062202c0288143027a1e5c406825f1042028c00a88108063014420d80311022124c26980b1025e203a018c1590f2e00c400b8255103102c62658503036602c40cf8806825f0eb4097840d102220341ed81548283050441241e18036207441282950492206a0cfc1b5033d0776028802c800b24c40028120831b013c051802e80a301440ac8796831305dc0c4405980b210440634159831a073a0a0c141102900560b8815900290746146881c839f006c41241c780a600c20d7c059054d00361d5829b1206133411c800d06f5060602c818110a5069614a881c8327064c40a4135826a20520c9c1930162202a0cfc20d102d064e0708808831b050c40a4187860e0c243c5417d8686146a0b3c70b0ccd058623182ee82a7054c0b086c300ce1afa0b0c06300ca1bda0a9c65b0c8201a432b414d84f2054a0a4c68903ee19ca09fc21d12bd031e13c870e8157059c0b6406f8ac20a9201ac2b50a3e0cb200dc149031e006c06381c68037006c0a4818f128207c40d6401b829200d400d83bd01560f040b0806f0b7e078c0c88037029605340928127023901be0b08149006a0ef401b806f023a078c0c8814c80df00d40f0803702920ef409f8127032201bc0a581250402061a0b0c18f029102ae05585d70292063c0fe85bc8157067c2fb8149015607e42de414982fa058401a817d0036064c1e28037031a0ef42eb814903c9064e0d285dd006a06bc0c985a8835f069415485dc834b09ac0d2803502fa00dc0c683bd0293051c0f18125029605240c5811c82fb03fc01a897b02fa06b20c9c06f08e505f609381d1033e0aa41444161833e064c0b0817c82f304cc0a7c1ff046504ce0f385928237046c17c83030c31046e30582fd0c1d0466150836e81b30acc17c82c8807307942eb403580360ef409982050072077421e8119023606bc2e985dd0bb605e41e180d90bb2164c1c48345006a053c2d641af8232077401c813300360ef409f817904ea189c1e1862307720e840d7823100f1046e08c81330236067c0e785f2823708144bd85ca823304cc19481190a8e08d208cc11b03ba10f401c813300360ef40cf85fd0bf60f0c2fc8119045e0ee41d085ed035e08c4137859700f208f208dc32904ce046c11ac13301b2077421e8039040a08d415b411b8266099c06c81dd02360c62133c1dd0072081413385dd023607e42e1426783f60774102813300360ef41e1826700f201ec0d7811b04ea0ee40fc85be84eb04640ee426784ce164c2ec81af0fdd099e03a85a5023208c41d041dd8072006c0ee819f0326099c1e2827503f616a213ac03903ba067c0c9813304e9099e01c81dd033e064c09982670b4609d60d7837d02fb07e40be4267807207740cf81fb0325077601c8205003617741e285d6831b006c0c686350786) (ReplayFast.packedGroup 6 0x2962a081f7032a112c1a484eb0efe179415881a7061e20cc3b9868f11061cfc05240b183fa06c4064835503ee17843a680f70ea102061f8800d07be11b42af8565091a1574275897307ea07f42b3853503620324040844b032a009c04181f700aa1daa041c39103ee0ee2040c39103ee0da200ac00d03fa16cc1f8800d03fa06c400a883307ea16bc1ef819508da07f42b385350aba13ac2b2848d0e12020410181f70cb2220c381870108b609ca040c3c50059005623680150abd015645a8215026a046404080f8802b25cc4c0400d88da157c2a081b100aa217c00683eb0bb61794087884e801b17341ef83f108da157429185670a6a01540d8883307ea17742758565091a055c225800d0336009c00a86fb0cae22d410a81350232020614e8081016100561f8846d07ea055c0d88565091a157427585230ace14d402a88330bba07e4006c7270cd6172445a8215026a0464139829d030a03c4079801508b60864392820301060b9400681b682af1bc40fc871880ab0fc423685670a6a1594246855f03620e2c0ab810102d606f422583ab0b9a25cc45a8215026a04642e7829d00a90e2e1f8846d0ace14d42b2848d0abe0fd40da816b037a07e422583ab0b9a25cc10a81190e4606141c5440983ee1a02203c37b06261a2a202c1f70e9110060d888330801100e2b385350aca123407c440185ea06c41a4897d05760b4417882250e850ffe4be82f10ce90fd608081b087e325ec48043038e4e0c0c39141b1824225ec1f881f703610fc62c981fb03610fbe18486688067125401941bb810606ea1f4c5650ace123429a827285af213c099417f82fe0c2416b43e18206078c01b832512590f7e104804487bb1be410086cc83b301dc4c5402d932e00b2043c1d9010d0b9622782e487b7048408e420581d60812062c0e101890f5e1f58594879f0af406f41bd837a1cba0dac6fb0dea06d437b40f7854211b429c85650ace123429a80f9026a22d408c840107fe039407b43b583ee1d8a19ac1ff0c89085e0fb833483ab075410b43a1876a0bf418486b085af1ccc16b8670837b1d140da873682df04840b783cf074206f4118847709da037a10dc0fd04350f3e1e7820b079e074c460896f08ba0c5a1e6c19107990f560908352838b022c0e243d383ee1d321e7c0ff076f25ec05e435b88b209ca016c02d0df505de1ad897480ab05dc02a80e509bd0dbe223844b0eb105be09983f502dd053e1b786ca8267053c090813286870edc0ff8342876f195c100864285af0c1c16b42ff876e0bfa1e6c3ed07a6153a175c2eb04d10f1e184894a878b04d424188b48787123429a80f8877b0c1c34341bb8896066c0dd43b98ef61d9c3be81b50ed909be1fe826f054224ba113c769044e1d7a1bdc37b06120bf434243b7876e0c2417e865c876f197c1808710876b1e4418086b8854b0974168428385060a921cac2250535049e1df86bc82430484093411b8236185c31882f70c3d0a0612d82590295026e450809b10d50576445883d02ba2242003c0130022001a133c28104cd0da63a5874d0e9e06d43a4416b8e3a1c7c0da871a81f30a8409a8119116a10641b4817701ca03e2055c3f1015605aa1bec37d0e620bf439942b1870a0e5415884888763192417c864a875b19b4181867087571ccc16b872c816305dc07b406980d202c435243a98c9a07fc3394173808e05ca1d3c20905e506d618181b481a30134068415b808e056a1d1c3cb128d003e011800e82e70074462400582e6001219bc33706060bf437043a1879a0e821cec39d05f20c1c342439d8d060c043b442e581060b94441439781e204621c5c0f1090d0cee4c9899485930cec16443878e3e0c0c38e437d86060be439d430d83160c320c4c23103110d3e3ba834f0ee10d161e086ac866725ac199431d8cc60c2438a4187830e0c72189c31305e3117c11d830f05760bc2196c34506590dee3b783010d0d0dbe0ff895c868707f4320433986720d0a1aac1f70ea50d4e1a981f903f607dc35f435386a61bcc0ff86c086a708040fe86c6868b07dc0fe870483130fd40c443438dfe07e44bd872a867307f40fb897b0e0d0cde37486e286630cc44398786866b07fc36f431d8d6e0c0c3514207840e263a076c31d020603b2199c9910f150cbe197866d06021cc2197c2f9060e19ba15ac1d50569085e1038216864f0c9c197433186020be4351432f8da207dc36f432d8e5207e437e432783f607fc39443198dde07fc3a0430d83c615a2032c30d00c9064e17e8192862f103423f4315868e0b1a182c305062a09ec13c8840862b22ec13f8844860b211c461827d11790bce10580bc85df0d7424040f781ee137a03ac07512710b26468833083270d3c0c942c787ee11e2113c3c5059106d611381b5084a109c163839485af25cc48a412188ba0482164c97312750ade22c840b08fd0ad610585f085670fac23c42ab843a08a2052c301014909ce45a8135069a0fec23e40ef85fa09ca040c08101de1152154c443068211e2153c3f510bd0106020802e81b311ac24780d8854b0ff420941db8462076a14dc383077e0e520efc07303be23c4093426b84d6104a144c98d0e220be4386408f86820b5a028c08f00a109d6162814081a3006406884a484db0b740df426b84f20f7a133c443123901a6058865300d2)))) (q (q (ReplayFast.packedGroup 6 0x33613f883c818b09340514073898e125201ac09d1132227410f82c10006024c450803500e601c441e801d04fa08a427a84fd0982126c48f87cd0496079444d823910d500d604e889d019a024c17688a1113200d400180c511b2035c41e827d0d260bf434d40d792ee1aa2066c899043e0b0400182d9107a007413e822909ea13f4260849b11c6247c44d824b0f9903161f182ae818709f441e40a1812220f204ec255014500d601a809b9136026612480a280f7087c1144035806a2284160800300f62214116889902b20bb410e82bb0282025e1ae88a280f700d4133807a812b0b7c048c50d123d01ee45080031132056417682bb121e0d64451887910d60b7411a81ce806b09dc160800304c20b3c3e68899002e091c44d82ab09fa126c010c91f1079004635783450d65000e03d88950042221401a87cd012a026c008889f000622440b8837511460d7c45080a110c60d6416c883d008e008c04b400381220084442883d00f6225408280c910f2026444b8003112102660108885006a1f3404a88a10142218c04d820b122501ee01a87cd012a2284050886300422214008889f01221e5403d82ad083e041410780d680f70084442807b041e004444f8021110a0dd4451835f006a1f3404a809b11420284431835905b220f40238023112e05ec04bc879040a227203dc021110a00d43e6809501362284050886306b2244c008889f012204141078783055e246403d40958022227c049c25f0145017e0908076806b004444f802584c6028a008c093006a2264008809b02321f32008c0910042221401a88990022024c435825b0f9a0254431820f059e009429b807c804b00440108885012621ac04880351132083c44b8025107a0414064887900be0134120889b051e12ac44840939216024404480a3006a2264049886304ba1f3405081b081270b640108885002200d444c883d0122028c12e889d0126032403b820f033a0602049c7cd009a259c25089030486238c44d406f82322262008c035113204640084059809a01bc01e4011806a2264090883d009a008444287cd028a052c00881c70732125424f80591142026c050886311c2032444783da80b300d41408898806b20f401a87cd04fe043424a849f0ad608042774035907a028c1328251114217bc44d4021812e1f3404e886b0132024c450824f04b6098444d8899113e0874147826500ae229443c805f107a033413f81bd0ad6027c062802106ca129c01a88950a320162010c09d10d6025c3e680991142096c44c8261113e093c44d821d00ae21e402f8265114a0a3c0718025030a04e44458021072613d427c84c1097e142c2428517027e079c09781090216041c151844d05c203d42ab80c303d2060a04fc27f02a9027604b87cd013a218c04f88a104ca028a0abc1570145027604b87cd013a046612e80a38036229204ec091024201dc03d88ab0115025e07880910056028c04b88a10392027203ec12100f9027601580f1014622840c58119113602744318097009e024404582d90242156c44c8017126a241a0e4c2e901150716090807a837b09fc4c4856a836f093c44d41b5848a226a06ac0d511e906c612c88a0834f033443c419b848a1f320c5c09111fe025a0a3c2b5028d05f60d3819b0242040403b817d0ade07c409081ac82fb074c090818b041e05f41198592834f0484186843d023a067e08082d6833704840e9893f087a047429b82d6832f143c425411388a6044a003c007005d031e13c80c7043e25220bfc029052a24120bac1f508720f920b5c167095a1baa0b3c28d04f211ba0b2c20b0389055e13282a481e710cc079411991360a644514113879211c207cc10100a103de2338565091a0a0a079c43b039102c63a381750e71029646982aa8107059416b40818242003200ac3bb049a0eca006c01b001a005411681b1001a1c4c1db40158362051c00a4027875a0c1c1848732802b06c4006834b01bd00361f8800d002a009c0d8818b01020404041885f07d625ec052830905fa02c42af846912ae112c33f82f10cf502c60d8854103ee1a3c203837b0536089445540a5816211a42af82f5014a24f2058c75505e20dba052c19703620d242a083d3089611a4158855c810706c40c58081020207dc1ef8055878e0ef43b54027802a06c400682f5020211940fe8027069220cc17f82bb05a2089428e83130639009e0808465028e059a00ac00d05ea06c400a818b010204044be80270692100415d830905a214541ff4027870e0eb4225817e802b00340d88101002a112c234855f0362003417a810107e215040138349106610044be8309057619dc1ff839505a1009e0d88101036a07e41ef8302802b0e1c38f883307dd003600681b1002a0154041885f07d60f7c0d88349080a07dc0ca846d0aba13ac22580270582157c2a08765070a179421082b1128a0444089822111d20c3c15c875e810706c400a818b01020fc4006805502020f7c236855f01060ed405281f70eb9029626c81b103ee1a044c28877044e235c3b0408183c6086a02ac015001a0fc404083df0362217c1f5846d0abe1594246855d09d60fd40c581fd0ace14d406480b10896065401380a500aa07dc22583490aba13ac2b2848d0abe15242a08779070a10841b6826b05621ddc1fd830f106611642c1819f0edd) (q (ReplayFast.packedGroup 6 0x2274001883d04fa0124245400b803201fc027800110c6004c448800f1142063424a849f107a034c01d815b02ba225400d800a8033006441e400f801e228a00cc00110c6034c003400f801e226c44e800110c601cc00e802105b20b9c471801910d50076000886300e6226400f889d001e226c111829500060d7c1b88323064a227c02b8279003a0a8c3e6851704ca240c27c88a5025e08ac1d2839101ae078407140218126226444e8003113e028c13287cd0dce124c27985450dd5003e44e800110c6000c1208899003e087c123889f00ae0a3412787cd0dce124c25f887900ba038448888fd001e0544448401991ba0f9a005c13b1149001e00088630092001c44f804d0002218c00c8003113a09ec01e84a1096a01b400580030002218c00c889f1142227413d80350f9a013401e84a70a320a3415182f709b606d2003c0290f9a227c026800110c60064001800700422142014c25b0017227c44c856b094212d400188f50f9a00044318019008e228400582c300b201ac0db856b094213e4481849d04fe00a401b821d03ce04bc1158485089a04441df819909a1016600088630093017443c400b8ad6128425a804d0032027c005806c808f15ac25084b5009a0b142ac800b013d00de147827f00b1008624a84b303fa01aa00ec6e71212059a000c001006e025c00e8899004221ac024889f019a017c3c6804680bf0d04032835906fd012603c809a804300dc43c802100921f3409089428093221400e8899012e2284000835f000601240454021803a226401b80010042228c1ba889f019a017c023c7cd008e20f202fc0b500bd008643c8097114200dc000835f00060b7413684bb097214a424c830b058200843e680b500f9008600180208117005c0c64079812e2284000835f000601e4160808b10d60b7c04e89248117000403c801d00ca22641af800306b2221443c808b01521f3400b804f005e012624c84cf009220f203cc01d113200dc001883d113a01e4435878d0f9a05cc04882d906b2069c4424079913a0a5400e8899012e228400182df120e01be28284b9037e21e200ec097114200041af800300de226c00e889f107a227403c87cd123e024424c82db099e228c1ba8107110901e603c801d80de226c00e8517014e227200ec06f11360a3c00e87cd0162227200ec06f014a00dc00e40b180020d7c02980ad817e0a8a053c0971142000c481840f11c60b6407a80210f99029644d80ad014e1f3404b80a51141029e160889b012e2284000835f000603d405340ad8582226c04b88a100020d7c00182d9014f0c2c04ec5250982238c44e406f833601bc11f889e80df20f4023827b1139011e001891f09361464023800106be01bc151409780020c6c01b832500f901fe12b87cc80f7094c450407984ae227a01bc101000100d648f804711c900ae1be80b0803b00dc03e4001803a00d400088a1015a01e40158899003a00d403f87cd002e227400180c9107a247c023827d11c90006051801d006a01fc3e6802b1132227410f80010006092444d8295107a247c13e809109260b6416d84f3114615141384035913a0004001886b0146097c12482631142226c3e682df014100ae04e8001803a227c04b88a100020d9c442802b014e0712015c02b1132025c450800310d6006c41e889d114a097412187cd012a226a000c89f000601ec01a886b000201be146889c800300ac44c80971142000416f806f1135000605b889b0002039c43c40bf84f620f205bc02b010b2264037c2430145000604b88a1113e000c0008085092601bc4b187cc80df00ac037407b80f602da042c4c1096e08dc0058084816f1f34442883d0006247c24c84cf020d00d605385828057025c450889f003a000c01588a306c20a4401a8885016e21ac03f87cd0dce126c28c80cd08dd02de02b829106c2000c43c826d0976146406682a2806b21e401588a3012e228444f803510d60b741488361000603ac13684bb0a660d44195889c806b0074053807f020a00d43e6402b844a025c450889f003a000c0158885016e21ac05f80b5020a22c406480f9107a21e416c856b126606fa05fc01d012e08940158885016e21ac450889f00061f343738493096e21e40df82d90173236408d40b786b201fc175402b844a025c450889f003a0d9c015886b00fe1f3413488df065205ac44e407f81520712015c02b0f9a01ee01b807a805701fc44f809711420d9c02b80f1003a000c01586e7017e126426780fb019201f204bc07300f602dc442889f01721f34001889901aa20f203dc01d038901ce12c80a2806b000c06488f51079007603988a1006a227c16080a300f6042444c82ed012e226c13480f5003a20f207ac2df01ea02a44354097800609443e686e70936146404b81671139025e1b08096821301ec0518073114200d444f825d04861f3444d80a5907a000c48f8499099e029416f886b06b222141b38107809221e2052c003014901ee01a80a300f6226c16c889f0582000c41e801d113209743e680a58122227200ec1e7003a09fc052407b913e0b04001825104861f3444c80170dce125444e830509ba01ea07ac2df011621aa071c6950d360f0434b40d78782049a039c2cf113200d444f82c10006031444d821d01ae038c3e6801700e61b9a071c2cd0596055a06bc2cf1132) (ReplayFast.packedGroup 6 0x484186814e8047040400ec01d024211940158023066605bc0fe81170511008e0908465003a00ac01181ff066d008e04082b50041007601088330046020401282fd003a048418c401d8242009417e85d50042008c00e819508920bd400d816f021e07dc23485f50abe13940d48061046200a2012c121004200940d7816f005f045c016c3dd03fa08f2014c8d105a9009601180810242008439e81ff1066128a011c121004200940f880230692036a012c021024201c40f880238dba0bf407440218042008c17a802500520484080803880530aa4090816f0736023c0808076804b0484232833b12fa05bc0fe811705fd008601083a10242176c0ff802506020404376402582021942010c0210242020400d8025089200a40f880e8805304040104025870a2354087819e804304844be808103e20082011c12100460cc4040832f03ee07c41ce402388ca04840b7832f022e07f417d402183ee0dea00fc1f70e79007600e89710eb500760408757035e1b5c0ef81ff0ba900660fb85f48023048407f802c801f14ec22c847f001e0af448c822d121e0a12007c00f0692217c434840b057a007449f83f8801f04c429d400d801a0c8418f858e801b0c84006858d0036003c1f683f10642048442f8577040e0cd2007c3f1001e0c84008864d03f607c434440118642003c1f8807512f60522007c08105ea0c84187800f0286004403a81d6802311b42b385350abe14ac2a082d7021e1794358865104021994067813d0d69003e190831b0b05003618d83210b060c3c18f832105ea007c006801903b60484008855f0a8215dc0fb800f0aee07f41d4866107d6217a007c8f3001e1a2a008c46d08d6004200cc01f021e05bc19081210aee00640fe803f0cc100661908121001e00562bb81f70af10036090801f0032006c010838d06420bd42058459001a008c00a400d88b2007c1c6840b002a04940064023823e15dc22484670aba13ac15b82030372049433e4021803e0c3c19082f508b20084348801b07d211b2010c22f0d5a0e7c040401f861e0c8417a801f00461a441a38020804704842bb857f003611b42b2856703fe0f0a010c321003e0c3c0908577088607f4163865c803f0c8417a8449003e008401281210aee00a40fe802280530c8417a801b08ce159424681210aee07dc20981ff053e00bc01486810c8e0a9c0f880810d2900a619082f5068e08b4014402f8aee07f44bd865880530fdc14580f70c9d009617a8321003e00840908577088607f401183fd0d2e0c5419c402388861a6418a86648043006c2248467054203bc090857703ee159c29a88b5069a008435a82c90d1900862b2848d026a0ff40ff85870805007e17a8449003e006c23385670a6a1594246835a803f0c8400f81210aee25ec0fb85770d1202040fe81dd0cb1007e190822f024215dc4bd8408803308c400c401d820208441ae401987960732009c31111d5003e0f88080800706cc3f9884b115a000c000400b86920842003c3e50239000e27f81d08003001c042800110c6002c3e68013000600cc000886300322284162800b0f9a227410f8013001d006606280068017001c12880a2800f001c01287cd0002218c009801d113a226c001854c800f002c06480071079002e00e80191136002c442889d0002218c001801f113e008446d87cd0026014c2144021803e227c00e889b113a0d7c41e804d04f6144a00fc01d0032226c0058885113a000c010801f01110086005888500460de400c80290042002c44280230052000449c837906ee218c4a6857c8053002c442801d0032226c44e8003003f02bc00f4023803a002c4428019113a226c00188db003f02843e6401d8016221444d800105b2007c45082db1146008c00e889f121e254c05c401d8032002c442801d0046236c3e680030002218c0098053005e125424f883d113a000443180d110f1008e44d801f11420b6c451801d05b2002c4428019113a0a541af8375113e008c3e680af011a008607980208047227400088630006004c029802f09361464056402180020b4c4508863000602340f888ef127221e4025806307621a7c060839c803f0b6400588850166006200ec2d90016221400c80fd02ca023200cc89b001622144358019003a0b8c16f88a3114202ec47b80c9107a0984003401d90d6227444d88e3000601ba00cc86b11362274000886300061f340098019003a238a00cc7cd003221ac44d82d905c60b7c45188a1001622141b9800110c6004c44e889b0006024c44f8053005e124c279854503dd006644e80190186226200ec5050a1212e424d804100b500664358019113e226c41e807f113a000c12980951141006605f889c8017006400580e5113a000443180030042226400f8023003a098412387cd1136013c017840f02fd0076450889d00422264005829701ca008c00e87cd0002218c162821f0006092c0a0889a8047008c005809911360b6c04988a08047010c01187cd0002218c0108899003e22740058297000600bc2498499098213dc483889b048e22841b18960804722740108899043e002c00088630006092c130889b04ea2282010c07b0042002c072800110c60d8c03f8013031a125c0b440218002218c0658878803b008c02785530115003e26e80c30451002e0008863001e22840058899058a))) (q (q (ReplayFast.packedGroup 5 0x6ec3c7401586d6064c00f834e801f03c4007801510fe0dac1a781f703d61c84441873c803b00740048020804b001c0f680dc804704040034017824207744bd81ac800f04cc4bd8006802705f418b40078242005a001c00712f6000c0908013002f0774014401392f604841a980078242051c19f83ce800b0484196400392f6000c07f80bc8007000c15a81dd07a9000e15e812100060cfc06f400382de045c15e8005000604841a9814f02ee03640164003857a04840018069039605e2001c2bd000a000c0b78357024203fc0a9834306a6053c10081fd02ee082403386c9005a11ac2b3897f0a6a0e5a002c35708ca0afc02840038882004a000c1d300360f2c1c4895b07960fcc1d78001118e00144648007048a000a003c3cb045e22fc13c81130c1100161e58391049608fc3f98197117d000600083a3004900061c4816f07960fec00b823b075e008c00088c902420014003801c802f0e241e5895a800b0e440d988cb0482093c45f87f3002e014c46380c7043e09e4236822b0aca13ec27e848d11f2126c0028414804b0e240b783cb0722118446683b310f604b401187f311920a4c01288cb048222fc00b887d029a231a012c43d0039008e123823f1196073400e40198046009400c897b01fe07dc3ba81dd010100961ec86288047260c00cc1210ba5004e19e8916801f00642ea40098012003c17880130242003c0f681d88027008c0098009010218ec1c1891908860d2408082bd00620acc00d86310c7e1824314826f0c79008e01183eb10be008c0ba80250462048419340238576110c00480250462116c4bd802280530204193400f801e00960f68542801f07b400783eb088611e2007c00f00120112011c38f0242068a007c2310576246400484430242116c14380ab055e06941c78209034500261eb80090312118c15d8443071e08ec1e8802280130674004801b001e14f403b898b08ee23b4014816c801f021c004c15f031e0f5c0f6830f057a06840ce82bb1316150c00481610702070c0e082430049002618782bb0012082c20684af001e2382003c43d000d00a609b8129027204ec00140258036048c0f988c68047082c0e981aa804302040c3401d8042078c00e8021020625e4014801d0042040c01183a70425008e010801d004600a4012844901da0a7c00d8185022a06441d38009081a22342fe83d1024500a60108023003a04042b480830551008e090801d004a0be40118021020600a439a83e103aa040410b4029804200740818121004a0be404081d502021b62012c121003a0404016801d061a0082011c02305ae0094090802e804b0074011802105f2) (ReplayFast.packedGroup 2 0x25fc1a6814701e20bbc005801b024200242db80108013009c0fb8054800f117421a8162800b005c040897b000a001c00b812b127d001e012820f0ade00941068209041e001c07e8203024223b406f8121000e03f400d80170046007423685670a6a1574275808101e2000c004800f001a006400a87570bea)) (q (ReplayFast.packedGroup 1 0x7dc0014001824200042ef40038bfe000600280ff12f602f400280030002082c1e680070025000e4bd812106a625ec179800502de25ec00380030902) (ReplayFast.packedGroup 0 0x1ec800112f6)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14409 : (runProg 6 (evenMask 217) (s14409,get4 s14409 0) p14409).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H4_R1.H4 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4013 := (m.poolC true [11, 42] [2] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4029 := (m.poolC true [11, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h64 h69 h84 h96 h100 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u69 (R u65 Z20 65) 69)
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u71 (R u69 Z318 69) 71)
  have u79 := (R u71 (R u69 Z324 69) 71)
  have u87 := (R u71 (R u69 Z325 69) 71)
  have u103 := (R u71 (R u69 Z326 69) 71)
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u127 (R u126 (R u96 Z3294 96) 126) 127)
  have u70 := (R u71 (R u69 (R u65 Z221 65) 69) 71)
  have u77 := (R u71 (R u69 (R u65 Z231 65) 69) 71)
  have u85 := (R u71 (R u69 (R u65 Z232 65) 69) 71)
  have u101 := (R u71 (R u69 (R u65 Z233 65) 69) 71)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s14409 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z6868,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u62 (R u30 Z1520 30) 62),Z2829,(R u69 Z4516 69)⟩,⟨⟨Z499,(R (R Z7360 u28 28) u77 77),Z499,Z499⟩,Z1962,(R (R u127 (R Z3260 u125 125) 127) u128 128),Z4815⟩,⟨(R u96 Z800 96),Z2252,Z3644,Z5226⟩,⟨(R u7 Z1148 7),Z2507,(R u69 Z4020 69),Z5710⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z6897 u70 70),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u1 Z1668 1),(R Z2929 u128 128),(R u69 Z4624 69)⟩,⟨⟨Z561,(R Z7593 u28 28),Z561,Z561⟩,Z2044,Z3375,Z4861⟩,⟨(R Z938 u20 20),(R u100 Z2283 100),Z3713,Z5321⟩,⟨(R u121 Z1274 121),Z2610,(R u69 Z4096 69),(R (R Z6725 u70 70) u101 101)⟩⟩,⟨⟨⟨(R u7 Z304 7),(R (R Z6993 u28 28) u70 70),(R u7 Z304 7),(R u7 Z304 7)⟩,(R u100 Z1846 100),(R u126 (R u121 Z2996 121) 126),Z4734⟩,⟨⟨Z609,(R Z7750 u28 28),Z609,Z609⟩,Z2136,Z3443,Z4923⟩,⟨(R u84 Z1014 84),(R u126 Z2386 126),Z3776,Z5397⟩,⟨Z1370,Z2668,(R u69 Z4240 69),Z6780⟩⟩,⟨⟨⟨Z440,(R Z7076 u101 101),Z440,Z440⟩,(R u100 Z1862 100),(R u121 Z3059 121),Z4778⟩,⟨(R u7 Z707 7),Z2204,Z3546,Z5012⟩,⟨(R u30 Z1087 30),Z2459,Z3860,Z5534⟩,⟨(R u84 Z1434 84),(R (R Z2766 u101 101) u125 125),Z4313,(R (R Z6823 u85 85) u101 101)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z6885 u70 70) u77 77),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u127 (R u96 Z1583 96) 127),(R u127 Z2856 127),(R u69 Z4548 69)⟩,⟨⟨(R (R (R Z540 u67 67) u73 73) u79 79),(R Z7449 u28 28),(R (R (R Z540 u67 67) u73 73) u79 79),(R (R (R Z540 u67 67) u73 73) u79 79)⟩,(R (R Z1975 u70 70) u101 101),Z3319,Z4820⟩,⟨(R u1 Z819 1),Z2261,Z3651,Z5232⟩,⟨(R (R Z1207 u20 20) u32 32),(R u121 Z2535 121),(R u69 Z4032 69),Z5759⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z6907 u28 28) u70 70),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1734 u36 36),(R u57 Z2941 57),(R u69 Z4644 69)⟩,⟨⟨Z574,(R (R (R Z7646 u28 28) u85 85) u101 101),Z574,Z574⟩,(R u100 Z2068 100),Z3382,Z4868⟩,⟨(R u84 Z997 84),Z2295,Z3732,Z5334⟩,⟨(R (R Z1312 u28 28) u58 58),Z2623,(R u69 Z4112 69),Z6751⟩⟩,⟨⟨⟨(R u7 Z336 7),(R (R Z6997 u28 28) u70 70),(R u7 Z336 7),(R u7 Z336 7)⟩,(R u100 Z1850 100),(R u57 Z3021 57),Z4741⟩,⟨⟨Z652,(R Z7761 u28 28),Z652,Z652⟩,(R (R Z2159 u46 46) u58 58),Z3449,Z4941⟩,⟨(R u84 Z1020 84),(R u126 Z2393 126),Z3803,Z5420⟩,⟨Z1391,Z2694,Z4257,(R Z6806 u85 85)⟩⟩,⟨⟨⟨Z459,(R (R Z7178 u28 28) u77 77),Z459,Z459⟩,(R u100 Z1866 100),(R (R (R Z3093 u28 28) u58 58) u64 64),Z4784⟩,⟨(R u7 Z719 7),Z2224,Z3570,Z5022⟩,⟨(R (R Z1124 u85 85) u94 94),(R (R Z2475 u46 46) u64 64),Z3864,Z5542⟩,⟨(R u30 Z1450 30),(R u126 Z2803 126),(R u69 Z4352 69),Z6838⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z6889 u70 70) u85 85),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u96 Z1649 96),Z2897,(R u69 Z4568 69)⟩,⟨⟨Z546,(R (R Z7568 u28 28) u85 85),Z546,Z546⟩,(R u7 Z1986 7),Z3339,Z4850⟩,⟨Z873,Z2271,Z3670,Z5278⟩,⟨(R u96 (R u84 Z1226 84) 96),Z2560,(R u69 Z4056 69),Z5798⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R (R (R Z6926 u70 70) u77 77) u101 101),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,(R u100 Z1752 100),(R u121 Z2955 121),(R u69 Z4668 69)⟩,⟨⟨Z578,(R (R Z7674 u85 85) u101 101),Z578,Z578⟩,Z2083,Z3388,Z4872⟩,⟨(R u84 Z1001 84),(R (R Z2342 u101 101) u125 125),Z3754,Z5373⟩,⟨(R Z1340 u94 94),Z2660,(R u69 Z4200 69),Z6763⟩⟩,⟨⟨⟨(R u7 Z340 7),(R (R Z7058 u28 28) u77 77),(R u7 Z340 7),(R u7 Z340 7)⟩,(R u100 Z1854 100),(R u127 (R u121 Z3045 121) 127),Z4747⟩,⟨Z657,Z2183,Z3498,Z4946⟩,⟨Z1034,Z2423,Z3827,Z5427⟩,⟨Z1423,(R u100 (R u84 Z2702 84) 100),(R u69 Z4276 69),(R Z6812 u101 101)⟩⟩,⟨⟨⟨Z479,(R (R Z7295 u77 77) u85 85),Z479,Z479⟩,(R Z1893 u5 5),(R Z3119 u128 128),Z4792⟩,⟨Z758,Z2239,Z3613,Z5193⟩,⟨(R u7 Z1132 7),Z2485,Z3881,Z5553⟩,⟨(R (R (R Z1495 u85 85) u94 94) u125 125),(R u126 Z2813 126),(R u69 Z4388 69),(R Z6845 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z6893 u70 70),(R u1 Z40 1),(R u1 Z40 1)⟩,(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R Z2904 u54 54) u64 64),(R u69 Z4596 69)⟩,⟨⟨Z553,(R Z7589 u28 28),Z553,Z553⟩,(R u7 Z1995 7),Z3355,Z4855⟩,⟨(R u84 Z905 84),Z2278,Z3696,Z5313⟩,⟨(R u57 Z1244 57),Z2602,(R u69 Z4080 69),(R (R Z6715 u70 70) u77 77)⟩⟩,⟨⟨⟨Z267,(R (R Z6940 u70 70) u101 101),Z267,Z267⟩,(R Z1788 u36 36),(R u121 Z2962 121),(R u69 Z4700 69)⟩,⟨⟨Z587,(R Z7739 u28 28),Z587,Z587⟩,(R u57 Z2099 57),Z3427,Z4885⟩,⟨(R u84 Z1008 84),(R u126 Z2377 126),Z3760,Z5380⟩,⟨(R Z1363 u28 28),Z2664,(R u69 Z4224 69),(R Z6768 u77 77)⟩⟩,⟨⟨⟨(R u7 Z344 7),Z7069,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u100 Z1858 100),(R u127 (R u121 Z3055 121) 127),Z4770⟩,⟨(R (R (R Z699 u70 70) u77 77) u94 94),Z2189,Z3517,Z4969⟩,⟨Z1077,(R u127 Z2433 127),Z3841,Z5489⟩,⟨(R u84 Z1428 84),(R u100 (R u84 Z2712 84) 100),(R u69 Z4296 69),Z6817⟩⟩,⟨⟨⟨(R (R Z488 u66 66) u73 73),(R (R Z7322 u28 28) u77 77),(R (R Z488 u66 66) u73 73),(R (R Z488 u66 66) u73 73)⟩,Z1925,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z4797⟩,⟨(R Z779 u32 32),Z2245,Z3635,Z5199⟩,⟨(R u7 Z1141 7),Z2498,(R u69 Z3996 69),Z5568⟩,⟨(R u62 (R u30 Z1509 30) 62),Z2821,(R u69 Z4404 69),Z6856⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z6869 u101 101),(R u1 Z5 1),(R u1 Z5 1)⟩,Z1553,(R Z2851 u63 63),(R u69 Z4524 69)⟩,⟨⟨Z503,(R (R Z7384 u77 77) u101 101),Z503,Z503⟩,(R Z1971 u101 101),(R (R u127 (R Z3261 u125 125) 127) u128 128),Z4816⟩,⟨(R u96 Z803 96),Z2254,Z3645,Z5228⟩,⟨Z1151,(R u57 Z2509 57),(R u69 Z4024 69),Z5753⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z6898 u70 70),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u1 Z1672 1),(R Z2930 u128 128),(R u69 Z4632 69)⟩,⟨⟨Z564,(R Z7594 u28 28),Z564,Z564⟩,(R Z2052 u36 36),Z3376,Z4862⟩,⟨(R Z940 u20 20),(R u100 Z2285 100),Z3716,Z5330⟩,⟨(R (R Z1282 u73 73) u81 81),Z2612,(R u69 Z4100 69),(R Z6728 u70 70)⟩⟩,⟨⟨⟨(R u7 Z305 7),(R (R Z6994 u28 28) u70 70),(R u7 Z305 7),(R u7 Z305 7)⟩,(R u100 Z1847 100),(R u126 (R u121 Z2997 121) 126),Z4735⟩,⟨⟨(R Z620 u5 5),(R (R Z7754 u28 28) u101 101),(R Z620 u5 5),(R Z620 u5 5)⟩,Z2145,Z3445,Z4927⟩,⟨(R u84 Z1016 84),(R u126 Z2388 126),Z3782,Z5398⟩,⟨Z1379,Z2671,(R u69 Z4244 69),(R Z6794 u85 85)⟩⟩,⟨⟨⟨Z452,(R Z7097 u28 28),Z452,Z452⟩,(R u100 Z1863 100),(R u121 Z3060 121),Z4779⟩,⟨(R u7 Z710 7),Z2207,Z3547,Z5014⟩,⟨Z1088,Z2461,Z3861,Z5535⟩,⟨(R u96 (R u84 Z1437 84) 96),(R (R (R Z2769 u85 85) u101 101) u125 125),(R u69 Z4316 69),(R Z6826 u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z6886 u70 70),(R u1 Z16 1),(R u1 Z16 1)⟩,(R u127 (R u96 Z1586 96) 127),(R u127 Z2862 127),(R u69 Z4556 69)⟩,⟨⟨(R (R (R Z541 u67 67) u73 73) u79 79),(R Z7491 u28 28),(R (R (R Z541 u67 67) u73 73) u79 79),(R (R (R Z541 u67 67) u73 73) u79 79)⟩,(R Z1976 u70 70),Z3326,Z4821⟩,⟨(R u1 Z821 1),(R Z2264 u36 36),Z3661,Z5268⟩,⟨(R u96 (R u84 Z1219 84) 96),(R u121 Z2538 121),(R u69 Z4036 69),Z5768⟩⟩,⟨⟨⟨Z141,(R (R Z6917 u70 70) u77 77),Z141,Z141⟩,(R Z1735 u36 36),(R u57 Z2945 57),(R u69 Z4652 69)⟩,⟨⟨Z575,(R (R Z7648 u28 28) u85 85),Z575,Z575⟩,Z2070,Z3384,Z4869⟩,⟨(R u84 Z998 84),Z2310,Z3735,Z5335⟩,⟨Z1328,Z2632,(R u69 Z4116 69),(R Z6752 u85 85)⟩⟩,⟨⟨⟨(R u7 Z337 7),(R (R Z6999 u28 28) u70 70),(R u7 Z337 7),(R u7 Z337 7)⟩,(R u100 Z1851 100),(R u57 Z3022 57),Z4742⟩,⟨⟨Z653,(R Z7764 u28 28),Z653,Z653⟩,Z2166,Z3469,Z4942⟩,⟨(R u84 Z1021 84),(R u126 Z2394 126),Z3821,Z5421⟩,⟨Z1392,(R u100 Z2695 100),(R u69 Z4260 69),Z6807⟩⟩,⟨⟨⟨Z461,(R Z7217 u28 28),Z461,Z461⟩,(R u100 Z1867 100),(R (R (R Z3094 u28 28) u58 58) u64 64),Z4785⟩,⟨(R u7 Z720 7),Z2233,Z3572,Z5023⟩,⟨(R (R (R Z1126 u70 70) u85 85) u94 94),(R (R Z2477 u46 46) u64 64),Z3866,Z5544⟩,⟨(R u30 Z1453 30),(R u126 Z2807 126),(R u69 Z4364 69),(R Z6841 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z6890 u70 70),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u96 (R Z1653 u94 94) 96),(R (R Z2899 u54 54) u64 64),(R u69 Z4572 69)⟩,⟨⟨Z547,(R Z7577 u85 85),Z547,Z547⟩,(R u7 Z1987 7),Z3351,Z4852⟩,⟨Z884,Z2272,Z3689,Z5283⟩,⟨Z1235,Z2576,(R u69 Z4060 69),Z5800⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R (R Z6928 u70 70) u77 77),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,Z1755,(R u121 Z2956 121),(R u69 Z4676 69)⟩,⟨⟨Z579,(R Z7690 u28 28),Z579,Z579⟩,(R u57 Z2086 57),Z3413,Z4874⟩,⟨(R u84 Z1002 84),(R (R (R Z2345 u77 77) u101 101) u125 125),Z3756,Z5375⟩,⟨Z1341,Z2661,(R u69 Z4212 69),(R Z6765 u77 77)⟩⟩,⟨⟨⟨(R u7 Z341 7),(R Z7061 u77 77),(R u7 Z341 7),(R u7 Z341 7)⟩,(R u100 Z1855 100),(R u121 Z3046 121),Z4748⟩,⟨Z663,Z2185,Z3501,Z4949⟩,⟨(R Z1044 u5 5),(R Z2427 u63 63),Z3829,Z5428⟩,⟨(R u96 (R u84 Z1425 84) 96),(R u100 Z2704 100),(R u69 Z4284 69),Z6813⟩⟩,⟨⟨⟨Z482,(R (R Z7297 u28 28) u77 77),Z482,Z482⟩,(R Z1894 u5 5),(R Z3120 u128 128),Z4793⟩,⟨Z765,Z2241,Z3620,Z5194⟩,⟨(R u7 Z1135 7),Z2487,(R u69 Z3976 69),Z5556⟩,⟨(R (R (R (R Z1497 u77 77) u85 85) u94 94) u125 125),(R u126 Z2815 126),(R u69 Z4392 69),(R Z6846 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z6894 u70 70),(R u1 Z41 1),(R u1 Z41 1)⟩,(R (R u96 (R Z1658 u94 94) 96) u128 128),Z2910,(R u69 Z4600 69)⟩,⟨⟨Z555,(R Z7590 u28 28),Z555,Z555⟩,(R u7 Z1996 7),Z3359,Z4857⟩,⟨Z908,(R u100 Z2279 100),Z3707,Z5316⟩,⟨(R u57 Z1248 57),Z2605,(R u69 Z4084 69),(R Z6718 u70 70)⟩⟩,⟨⟨⟨(R Z268 u5 5),(R (R Z6953 u70 70) u101 101),(R Z268 u5 5),(R Z268 u5 5)⟩,(R u100 Z1799 100),(R u121 Z2963 121),(R u69 Z4704 69)⟩,⟨⟨Z590,(R (R Z7742 u28 28) u101 101),Z590,Z590⟩,(R u121 Z2112 121),Z3430,Z4887⟩,⟨(R u84 Z1009 84),(R u126 Z2380 126),Z3762,Z5383⟩,⟨(R Z1364 u28 28),Z2665,(R u69 Z4228 69),(R (R Z6769 u28 28) u77 77)⟩⟩,⟨⟨⟨(R u1 Z389 1),(R Z7070 u85 85),(R u1 Z389 1),(R u1 Z389 1)⟩,(R u100 Z1859 100),(R u127 (R u121 Z3056 121) 127),Z4774⟩,⟨(R (R Z701 u77 77) u94 94),Z2194,Z3524,Z4970⟩,⟨Z1079,(R u127 Z2439 127),Z3854,Z5492⟩,⟨(R u84 Z1429 84),Z2719,(R u69 Z4300 69),(R Z6818 u85 85)⟩⟩,⟨⟨⟨(R (R Z490 u66 66) u73 73),(R (R (R Z7356 u28 28) u77 77) u101 101),(R (R Z490 u66 66) u73 73),(R (R Z490 u66 66) u73 73)⟩,Z1928,(R u127 Z3257 127),Z4804⟩,⟨Z780,Z2246,Z3639,Z5201⟩,⟨(R u7 Z1143 7),(R Z2501 u128 128),(R u69 Z4008 69),Z5569⟩,⟨(R u62 (R u30 Z1510 30) 62),Z2825,(R u69 Z4408 69),(R Z6857 u101 101)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z6871 u101 101),(R u1 Z6 1),(R u1 Z6 1)⟩,(R (R Z1577 u32 32) u63 63),Z2852,(R u69 Z4528 69)⟩,⟨⟨Z515,(R Z7413 u28 28),Z515,Z515⟩,(R (R Z1972 u70 70) u101 101),Z3317,Z4817⟩,⟨(R (R Z806 u72 72) u79 79),Z2255,Z3647,Z5229⟩,⟨Z1182,(R u57 Z2512 57),(R u69 Z4028 69),Z5754⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z6899 u70 70),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1712,(R u57 Z2939 57),(R u69 Z4636 69)⟩,⟨⟨(R Z569 u28 28),(R Z7595 u28 28),(R Z569 u28 28),(R Z569 u28 28)⟩,(R Z2053 u36 36),Z3378,Z4865⟩,⟨(R u84 Z952 84),(R u100 Z2286 100),Z3725,Z5331⟩,⟨Z1288,Z2613,(R u69 Z4104 69),(R Z6730 u70 70)⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),(R (R (R Z6995 u28 28) u70 70) u101 101),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u100 Z1848 100),(R u126 (R u121 Z2998 121) 126),Z4737⟩,⟨⟨(R Z621 u5 5),(R (R Z7755 u28 28) u101 101),(R Z621 u5 5),(R Z621 u5 5)⟩,Z2151,Z3446,Z4928⟩,⟨(R u84 Z1017 84),(R u126 Z2390 126),Z3783,Z5400⟩,⟨Z1388,Z2677,(R u69 Z4248 69),Z6803⟩⟩,⟨⟨⟨Z453,(R (R Z7112 u85 85) u101 101),Z453,Z453⟩,(R u100 Z1864 100),Z3071,Z4780⟩,⟨(R u7 Z714 7),Z2213,Z3564,Z5018⟩,⟨Z1115,Z2463,Z3862,Z5538⟩,⟨(R u96 (R u84 Z1438 84) 96),(R (R (R Z2770 u85 85) u101 101) u125 125),(R u69 Z4332 69),(R Z6828 u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z6887 u70 70),(R u1 Z17 1),(R u1 Z17 1)⟩,(R u96 Z1638 96),(R (R Z2874 u87 87) u103 103),(R u69 Z4560 69)⟩,⟨⟨(R (R Z544 u67 67) u79 79),(R (R Z7506 u85 85) u101 101),(R (R Z544 u67 67) u79 79),(R (R Z544 u67 67) u79 79)⟩,(R u7 Z1981 7),Z3335,Z4822⟩,⟨(R u1 Z823 1),Z2269,Z3663,Z5270⟩,⟨(R u84 Z1221 84),(R u121 Z2544 121),(R u69 Z4040 69),Z5772⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R (R Z6920 u70 70) u77 77) u85 85),(R Z162 u20 20),(R Z162 u20 20)⟩,(R u100 Z1749 100),(R u57 Z2947 57),(R u69 Z4656 69)⟩,⟨⟨Z576,(R (R Z7650 u28 28) u85 85),Z576,Z576⟩,(R u100 Z2073 100),Z3385,Z4870⟩,⟨(R u84 Z999 84),(R (R Z2316 u46 46) u61 61),Z3737,Z5366⟩,⟨(R Z1336 u94 94),Z2646,(R u69 Z4192 69),Z6757⟩⟩,⟨⟨⟨(R u7 Z338 7),(R Z7055 u77 77),(R u7 Z338 7),(R u7 Z338 7)⟩,(R u100 Z1852 100),(R u57 Z3032 57),Z4745⟩,⟨⟨Z654,(R Z7768 u28 28),Z654,Z654⟩,Z2175,Z3471,Z4943⟩,⟨(R u84 Z1022 84),Z2401,Z3823,Z5424⟩,⟨(R u96 Z1421 96),(R u84 Z2696 84),(R u69 Z4272 69),(R Z6808 u28 28)⟩⟩,⟨⟨⟨Z462,(R (R Z7232 u85 85) u101 101),Z462,Z462⟩,(R u100 Z1869 100),(R (R (R Z3097 u28 28) u58 58) u64 64),Z4789⟩,⟨(R u7 Z722 7),Z2236,Z3579,Z5025⟩,⟨(R (R (R Z1127 u70 70) u85 85) u94 94),(R (R Z2478 u46 46) u64 64),Z3868,Z5548⟩,⟨(R u30 Z1455 30),(R u126 Z2809 126),(R u69 Z4380 69),(R (R Z6842 u28 28) u101 101)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z6891 u28 28) u70 70),(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R Z2900 u54 54) u64 64),(R u69 Z4576 69)⟩,⟨⟨Z548,(R Z7578 u28 28),Z548,Z548⟩,(R u7 Z1990 7),Z3352,Z4853⟩,⟨(R u84 Z901 84),(R u100 Z2276 100),Z3690,Z5293⟩,⟨(R u57 Z1239 57),(R (R Z2581 u54 54) u58 58),(R u69 Z4064 69),(R Z6410 u28 28)⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R (R Z6934 u70 70) u85 85),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,(R (R Z1763 u66 66) u97 97),(R u121 Z2957 121),(R u69 Z4684 69)⟩,⟨⟨Z583,(R Z7695 u28 28),Z583,Z583⟩,(R u57 Z2089 57),Z3415,Z4879⟩,⟨(R u84 Z1005 84),(R (R (R Z2346 u77 77) u101 101) u125 125),Z3757,Z5376⟩,⟨Z1358,Z2662,(R u69 Z4216 69),(R Z6766 u77 77)⟩⟩,⟨⟨⟨(R u7 Z342 7),(R (R Z7062 u77 77) u101 101),(R u7 Z342 7),(R u7 Z342 7)⟩,(R u100 Z1856 100),(R u121 Z3047 121),Z4749⟩,⟨(R u30 Z666 30),Z2186,Z3505,Z4950⟩,⟨(R Z1046 u5 5),Z2428,Z3833,Z5474⟩,⟨(R u96 Z1426 96),(R u100 (R u84 Z2708 84) 100),(R u69 Z4288 69),Z6814⟩⟩,⟨⟨⟨Z485,(R (R Z7301 u77 77) u101 101),Z485,Z485⟩,(R Z1897 u5 5),(R Z3123 u128 128),Z4794⟩,⟨Z771,Z2242,Z3632,Z5197⟩,⟨(R u7 Z1137 7),Z2489,(R u69 Z3984 69),Z5560⟩,⟨(R (R (R (R Z1498 u77 77) u85 85) u94 94) u125 125),(R u126 Z2816 126),(R u69 Z4396 69),(R Z6847 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R Z6895 u70 70) u101 101),(R u1 Z42 1),(R u1 Z42 1)⟩,(R u1 Z1663 1),Z2914,(R u69 Z4604 69)⟩,⟨⟨Z557,(R (R Z7591 u28 28) u101 101),Z557,Z557⟩,(R u7 Z1997 7),Z3372,Z4859⟩,⟨(R (R Z915 u66 66) u81 81),Z2281,Z3708,Z5317⟩,⟨(R u121 Z1265 121),Z2607,(R u69 Z4088 69),(R (R Z6719 u70 70) u85 85)⟩⟩,⟨⟨⟨(R Z269 u5 5),(R (R Z6961 u28 28) u70 70),(R Z269 u5 5),(R Z269 u5 5)⟩,(R (R (R Z1817 u67 67) u97 97) u103 103),(R (R u121 Z2964 121) u125 125),(R u69 Z4716 69)⟩,⟨⟨Z596,(R Z7743 u28 28),Z596,Z596⟩,(R u121 Z2115 121),Z3437,Z4901⟩,⟨(R u84 Z1011 84),(R u126 Z2382 126),Z3763,Z5384⟩,⟨(R Z1365 u28 28),Z2666,(R u69 Z4232 69),(R Z6772 u77 77)⟩⟩,⟨⟨⟨(R u1 Z392 1),(R Z7072 u28 28),(R u1 Z392 1),(R u1 Z392 1)⟩,(R u100 Z1860 100),(R u127 (R u121 Z3057 121) 127),Z4775⟩,⟨(R (R (R Z702 u70 70) u77 77) u94 94),Z2196,Z3538,Z4972⟩,⟨Z1082,(R (R Z2449 u79 79) u103 103),Z3858,Z5532⟩,⟨(R u96 (R u84 Z1431 84) 96),Z2735,(R u69 Z4304 69),(R (R Z6819 u28 28) u85 85)⟩⟩,⟨⟨⟨(R Z492 u66 66),(R (R Z7357 u28 28) u77 77),(R Z492 u66 66),(R Z492 u66 66)⟩,Z1931,(R (R u127 (R Z3258 u125 125) 127) u128 128),Z4807⟩,⟨(R u96 Z796 96),Z2248,Z3641,Z5202⟩,⟨(R u7 Z1145 7),(R Z2503 u128 128),(R u69 Z4012 69),Z5574⟩,⟨(R u62 (R u30 Z1518 30) 62),Z2826,(R u69 Z4412 69),(R Z6863 u101 101)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z6884 u70 70),(R u1 Z7 1),(R u1 Z7 1)⟩,(R u96 Z1580 96),(R u127 Z2853 127),(R u69 Z4540 69)⟩,⟨⟨Z529,(R (R Z7428 u85 85) u101 101),Z529,Z529⟩,(R (R Z1973 u70 70) u101 101),Z3318,Z4819⟩,⟨(R u1 Z817 1),Z2258,Z3649,Z5230⟩,⟨(R (R Z1203 u20 20) u32 32),(R u57 Z2518 57),Z4029,Z5755⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z6900 u70 70),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1729,(R u57 Z2940 57),(R u69 Z4640 69)⟩,⟨⟨Z573,(R (R Z7645 u28 28) u85 85),Z573,Z573⟩,(R Z2055 u36 36),Z3380,Z4866⟩,⟨(R (R (R Z969 u67 67) u81 81) u87 87),(R u100 Z2288 100),Z3729,Z5333⟩,⟨(R u30 Z1305 30),Z2619,(R u69 Z4108 69),Z6735⟩⟩,⟨⟨⟨(R u7 Z335 7),(R (R Z6996 u28 28) u70 70),(R u7 Z335 7),(R u7 Z335 7)⟩,(R u100 Z1849 100),(R u57 Z3020 57),Z4740⟩,⟨⟨(R Z625 u5 5),(R (R Z7757 u28 28) u101 101),(R Z625 u5 5),(R Z625 u5 5)⟩,(R (R Z2157 u46 46) u58 58),Z3447,Z4938⟩,⟨(R u84 Z1018 84),(R u126 Z2391 126),Z3800,Z5401⟩,⟨Z1389,(R (R Z2691 u20 20) u36 36),(R u69 Z4256 69),Z6805⟩⟩,⟨⟨⟨Z456,(R Z7133 u28 28),Z456,Z456⟩,(R u100 Z1865 100),(R (R Z3092 u58 58) u64 64),Z4782⟩,⟨(R u7 Z716 7),Z2222,Z3569,Z5019⟩,⟨(R (R (R Z1123 u70 70) u85 85) u94 94),Z2472,Z3863,Z5539⟩,⟨Z1447,(R u126 Z2800 126),(R u69 Z4344 69),Z6836⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z6888 u70 70),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u96 Z1640 96),Z2885,(R u69 Z4564 69)⟩,⟨⟨(R (R (R Z545 u67 67) u73 73) u79 79),(R Z7516 u101 101),(R (R (R Z545 u67 67) u73 73) u79 79),(R (R (R Z545 u67 67) u73 73) u79 79)⟩,(R u7 Z1984 7),Z3337,Z4823⟩,⟨Z864,(R u100 Z2270 100),Z3665,Z5275⟩,⟨(R u96 Z1223 96),(R (R Z2556 u81 81) u97 97),(R u69 Z4044 69),Z5796⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R (R Z6922 u28 28) u70 70) u77 77),(R Z163 u36 36),(R Z163 u36 36)⟩,(R u100 Z1750 100),(R (R (R u57 Z2948 57) u58 58) u61 61),(R u69 Z4660 69)⟩,⟨⟨Z577,(R Z7672 u85 85),Z577,Z577⟩,(R (R Z2080 u72 72) u103 103),Z3386,Z4871⟩,⟨(R u84 Z1000 84),(R (R Z2318 u46 46) u61 61),Z3753,Z5370⟩,⟨(R Z1337 u94 94),Z2658,(R u69 Z4196 69),(R Z6758 u101 101)⟩⟩,⟨⟨⟨(R u7 Z339 7),(R (R Z7056 u77 77) u85 85),(R u7 Z339 7),(R u7 Z339 7)⟩,(R u100 Z1853 100),(R u57 Z3034 57),Z4746⟩,⟨(R u30 Z655 30),Z2177,Z3472,Z4945⟩,⟨Z1032,Z2402,Z3824,Z5425⟩,⟨(R u84 Z1422 84),(R u84 Z2701 84),Z4273,Z6809⟩⟩,⟨⟨⟨Z478,(R (R Z7251 u28 28) u101 101),Z478,Z478⟩,Z1879,(R Z3118 u128 128),Z4790⟩,⟨(R u7 Z725 7),Z2238,Z3610,Z5036⟩,⟨(R (R Z1128 u70 70) u94 94),(R (R Z2480 u46 46) u64 64),Z3875,Z5552⟩,⟨Z1461,(R u126 Z2812 126),(R u69 Z4384 69),(R Z6844 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z6892 u70 70),(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R Z2902 u54 54) u64 64),(R u69 Z4584 69)⟩,⟨⟨Z551,(R Z7588 u28 28),Z551,Z551⟩,(R u7 Z1992 7),Z3353,Z4854⟩,⟨(R u84 Z903 84),(R u100 Z2277 100),Z3691,Z5296⟩,⟨(R u57 Z1242 57),(R (R Z2582 u54 54) u58 58),(R u69 Z4068 69),(R Z6713 u70 70)⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),(R (R Z6936 u28 28) u70 70),(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,(R Z1787 u36 36),(R u121 Z2961 121),(R u69 Z4688 69)⟩,⟨⟨Z585,(R Z7737 u28 28),Z585,Z585⟩,(R u57 Z2095 57),Z3422,Z4883⟩,⟨(R u84 Z1007 84),(R (R (R Z2347 u77 77) u101 101) u125 125),Z3759,Z5379⟩,⟨(R Z1362 u28 28),Z2663,(R u69 Z4220 69),(R (R Z6767 u77 77) u85 85)⟩⟩,⟨⟨⟨(R u7 Z343 7),(R Z7064 u77 77),(R u7 Z343 7),(R u7 Z343 7)⟩,(R u100 Z1857 100),(R u121 Z3048 121),Z4768⟩,⟨Z691,Z2188,Z3506,Z4959⟩,⟨Z1076,(R u127 Z2430 127),Z3835,Z5488⟩,⟨(R u96 Z1427 96),(R u100 (R u84 Z2711 84) 100),(R u69 Z4292 69),Z6815⟩⟩,⟨⟨⟨(R (R Z487 u66 66) u73 73),(R Z7303 u77 77),(R (R Z487 u66 66) u73 73),(R (R Z487 u66 66) u73 73)⟩,Z1924,(R u126 Z3207 126),Z4796⟩,⟨Z776,Z2243,Z3633,Z5198⟩,⟨(R u7 Z1139 7),Z2495,(R u69 Z3988 69),Z5567⟩,⟨(R u62 (R u30 Z1507 30) 62),(R u126 Z2818 126),(R u69 Z4400 69),Z6849⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z6896 u70 70),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u1 Z1666 1),Z2920,(R u69 Z4616 69)⟩,⟨⟨Z559,(R Z7592 u28 28),Z559,Z559⟩,Z2030,Z3373,Z4860⟩,⟨Z917,(R u100 Z2282 100),Z3710,Z5320⟩,⟨(R u121 Z1268 121),Z2608,(R u69 Z4092 69),(R Z6724 u70 70)⟩⟩,⟨⟨⟨(R Z270 u5 5),(R (R (R Z6976 u70 70) u85 85) u101 101),(R Z270 u5 5),(R Z270 u5 5)⟩,(R u100 Z1845 100),(R u126 (R u121 Z2992 121) 126),(R u69 Z4724 69)⟩,⟨⟨Z597,(R Z7746 u28 28),Z597,Z597⟩,(R u121 Z2121 121),Z3441,Z4921⟩,⟨(R u84 Z1013 84),(R u126 Z2384 126),Z3775,Z5388⟩,⟨(R Z1366 u28 28),Z2667,(R u69 Z4236 69),(R (R Z6773 u77 77) u101 101)⟩⟩,⟨⟨⟨(R u1 Z398 1),Z7075,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u100 Z1861 100),(R u121 Z3058 121),Z4777⟩,⟨(R (R (R Z703 u70 70) u77 77) u94 94),Z2198,Z3545,Z4973⟩,⟨(R u30 Z1084 30),Z2454,Z3859,Z5533⟩,⟨(R u96 Z1432 96),(R (R Z2740 u54 54) u61 61),(R u69 Z4308 69),(R Z6822 u85 85)⟩⟩,⟨⟨⟨Z493,(R (R Z7358 u28 28) u77 77),Z493,Z493⟩,Z1937,(R (R u127 (R Z3259 u125 125) 127) u128 128),Z4808⟩,⟨Z797,Z2249,Z3642,Z5203⟩,⟨(R u7 Z1146 7),(R Z2506 u128 128),Z4013,Z5581⟩,⟨(R u62 (R u30 Z1519 30) 62),Z2828,(R u69 Z4416 69),Z6866⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14409 ok14409)

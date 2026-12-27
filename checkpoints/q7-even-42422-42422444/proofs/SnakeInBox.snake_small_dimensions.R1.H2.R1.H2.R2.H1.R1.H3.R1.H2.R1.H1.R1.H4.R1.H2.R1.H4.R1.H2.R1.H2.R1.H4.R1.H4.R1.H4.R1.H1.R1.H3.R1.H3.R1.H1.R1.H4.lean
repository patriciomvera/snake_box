import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s38961 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3244337) (lf 6272559594774731063308) (lf 90117)) (node (lf 126456052375714) (lf 963870381587218472) (lf 126456052375714) (lf 126456052375714)) (node (lf 127008023044291) (lf 900822184887844922) (lf 127008023044291) (lf 127008023044291)) (node (lf 135805324288167) (lf 1130534357481406472) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 112711552835717) (lf 3473755) (lf 828743700665794580) (lf 112711552835717)) (node (lf 1400999) (lf 1080990361923141672) (lf 1400999) (lf 1400999)) (node (lf 8707854107422429315212) (lf 1053958868151468096) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175177963) (lf 1130500273828397082) (lf 16175177963) (lf 16175177963))) (node (node (lf 10256777044239291965446) (lf 123151745286151) (lf 7305703376888051138596) (lf 10256777044239291965446)) (node (lf 105015777091751) (lf 1008900882987483180) (lf 105015777091751) (lf 105015777091751)) (node (lf 9076798001593970114710) (lf 8265096220299510841420) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2040053) (lf 1130504673351368752) (lf 2040053) (lf 2040053))) (node (node (lf 121506572181645) (lf 85770363207708) (lf 7305793459875714990136) (lf 121506572181645)) (node (lf 11732417495893935570974) (lf 1035926878798266420) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 15034212570) (lf 9150639022727563657306) (lf 15034212570) (lf 15034212570)) (node (lf 3318163) (lf 5682227753418909384712) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1335443) (lf 3522875) (lf 7305604284502109274124) (lf 1335443)) (node (lf 57727112224777) (lf 112155286831144) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729796874249) (lf 8043699252721969889338) (lf 57729796874249) (lf 57729796874249)) (node (lf 57731273498697) (lf 134699570298892) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 2214731785) (lf 3457383) (lf 8191183113528157863958) (lf 2214731785)) (node (lf 11216124826914660876304) (lf 6863008545114027376684) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 62128917192777) (lf 1035951066443415616) (lf 62128917192777) (lf 62128917192777)) (node (lf 69826438324327) (lf 137999447359520) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1515671) (lf 810733698323644444) (lf 8191264186018032074788) (lf 1515671)) (node (lf 1515577) (lf 8412535051706494795828) (lf 1515577) (lf 1515577)) (node (lf 1843401) (lf 9150611993433217990732) (lf 1843401) (lf 1843401)) (node (lf 16712130775) (lf 1103489673193881656) (lf 16712130775) (lf 16712130775))) (node (node (lf 6375858207) (lf 8855419025868775440412) (lf 8560289150480558047288) (lf 6375858207)) (node (lf 4765294659) (lf 8855274924974350483510) (lf 4765294659) (lf 4765294659)) (node (lf 6913024035) (lf 1117015861346893920) (lf 6913024035) (lf 6913024035)) (node (lf 3211535) (lf 6789122469836043321352) (lf 3211535) (lf 3211535)))) (node (node (node (lf 11074084997) (lf 3457353) (lf 7305676342096147333132) (lf 11074084997)) (node (lf 15772115115) (lf 1080973869248479272) (lf 15772115115) (lf 15772115115)) (node (lf 58829979639883) (lf 8634112156672061128762) (lf 58829979639883) (lf 58829979639883)) (node (lf 62129453998121) (lf 1130504671472320532) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 10403094675) (lf 3391859) (lf 7305739400187512029210) (lf 10403094675)) (node (lf 12282388643) (lf 981879282807078956) (lf 12282388643) (lf 12282388643)) (node (lf 14430134467) (lf 128651317035072) (lf 14430134467) (lf 14430134467)) (node (lf 62129856716849) (lf 1130525563267301412) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 85232590957989897477251082) (lf 8412526031313100505116) (lf 882796791798988838) (lf 85232590957989897477251082)) (node (lf 1531963) (lf 1116991671687970868) (lf 1531963) (lf 1531963)) (node (lf 9224371956933029675162) (lf 9150593983432754987092) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056413) (lf 1130531062570352702) (lf 2056413) (lf 2056413))) (node (node (lf 12013854883) (lf 9150638988642703196188) (lf 999907975236288582) (lf 12013854883)) (node (lf 55530505183301) (lf 9150485880549023481910) (lf 55530505183301) (lf 55530505183301)) (node (lf 13134550210374361710628) (lf 1117024657439916144) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3277083) (lf 6789194527430081380360) (lf 3277083) (lf 3277083)))) (node (node (node (lf 79791760605864921497911300) (lf 3293521) (lf 6125012668180596998164) (lf 79791760605864921497911300)) (node (lf 103915728511141) (lf 1117010363385823272) (lf 103915728511141) (lf 103915728511141)) (node (lf 44535388921869) (lf 1080973869248479296) (lf 44535388921869) (lf 44535388921869)) (node (lf 1117024664621465800) (lf 1103483073842315286) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 117110136283283) (lf 3441023) (lf 8560118000500578123808) (lf 117110136283283)) (node (lf 103915996881045) (lf 8633995055385167888428) (lf 103915996881045) (lf 103915996881045)) (node (lf 52232641372183) (lf 9150566955237920948296) (lf 52232641372183) (lf 52232641372183)) (node (lf 2023669) (lf 1130531060959739942) (lf 2023669) (lf 2023669))) (node (node (lf 18143888187405) (lf 7527109337371195686940) (lf 7305739412282139934768) (lf 18143888187405)) (node (lf 9224218816401005428890) (lf 9150548929844295155764) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 69825498701915) (lf 9150611998930776129622) (lf 69825498701915) (lf 69825498701915)) (node (lf 1040481) (lf 1103512763877933126) (lf 1040481) (lf 1040481))) (node (node (lf 810742502000967812) (lf 900818886352863272) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 8412634141899923931268) (lf 9150566945342316298294) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 61029942616103) (lf 1130500272620437512) (lf 61029942616103) (lf 61029942616103)) (node (lf 3309863) (lf 855758701360300040) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 155655) (lf 3391797) (lf 7231790286609372577804) (lf 155655)) (node (lf 57727112241189) (lf 1035927976698888232) (lf 57727112241189) (lf 57727112241189)) (node (lf 126458200129735) (lf 981886979388473402) (lf 126458200129735) (lf 126458200129735)) (node (lf 135805726941383) (lf 1130488178260787212) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 112161729912964) (lf 3318163) (lf 7305793440084505690132) (lf 112161729912964)) (node (lf 1958055) (lf 1117021358502264872) (lf 1958055) (lf 1958055)) (node (lf 6376005711) (lf 1008923970718318656) (lf 6376005711) (lf 6376005711)) (node (lf 16175177957) (lf 1130512368456482842) (lf 16175177957) (lf 16175177957))) (node (node (lf 14429905047) (lf 131948912050187) (lf 7231952429390097743908) (lf 14429905047)) (node (lf 135802102669479) (lf 8855473077860397006892) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101255881) (lf 8265105227498765598796) (lf 15101255881) (lf 15101255881)) (node (lf 2023543) (lf 1103490772168654896) (lf 2023543) (lf 2023543))) (node (node (lf 8117414157133615939724) (lf 900805695837372444) (lf 8560172056890246201400) (lf 8117414157133615939724)) (node (lf 12819325111) (lf 1080962875072053300) (lf 12819325111) (lf 12819325111)) (node (lf 6510338129) (lf 1117012562812010586) (lf 6510338129) (lf 6510338129)) (node (lf 3178761) (lf 7453115184498247565320) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1089541) (lf 3277119) (lf 7010483400919983849484) (lf 1089541)) (node (lf 57728185999369) (lf 123151745286184) (lf 57728185999369) (lf 57728185999369)) (node (lf 128106595147973) (lf 9150539925943575281722) (lf 128106595147973) (lf 128106595147973)) (node (lf 62129454243881) (lf 1130534357749841932) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 5436088337) (lf 3391851) (lf 891795194960723990) (lf 5436088337)) (node (lf 16107577516) (lf 9150404810258172526636) (lf 16107577516) (lf 16107577516)) (node (lf 101553901350691461298487312) (lf 123153758814272) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 13503521126143666995278) (lf 1130494776941264932) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 1220745) (lf 1080949679992406044) (lf 6789194543922755797030) (lf 1220745)) (node (lf 35737953558569) (lf 819754096684089396) (lf 35737953558569) (lf 35737953558569)) (node (lf 1794139) (lf 9150639015030982262860) (lf 1794139) (lf 1794139)) (node (lf 16577650871) (lf 138001057972280) (lf 16577650871) (lf 16577650871))) (node (node (lf 10625756950164884652048) (lf 8486511165991677591580) (lf 8560172060188781084734) (lf 10625756950164884652048)) (node (lf 5033746499) (lf 918834384642506806) (lf 5033746499) (lf 5033746499)) (node (lf 15369789635) (lf 9150639028225121796196) (lf 15369789635) (lf 15369789635)) (node (lf 3326223) (lf 6493992579054663139336) (lf 3326223) (lf 3326223)))) (node (node (node (lf 13221601413) (lf 3244363) (lf 7010591487311040937996) (lf 13221601413)) (node (lf 26941055131685) (lf 1008918473160097832) (lf 26941055131685) (lf 26941055131685)) (node (lf 99740291233317385855918090) (lf 8855491099955487916090) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 136904835916005) (lf 134700107169812) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 12013723795) (lf 3375481) (lf 8560145018799807512602) (lf 12013723795)) (node (lf 6863008549520194945170) (lf 1053936877918748716) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 8043744303020015894674) (lf 8265060189303468556360) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 132507124990184) (lf 1130500274633703462) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 120407060603027) (lf 6863008536317934354460) (lf 8560181054193896308774) (lf 120407060603027)) (node (lf 1414164371814629402) (lf 9150485879449511854132) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15101305051) (lf 1026937271729553492) (lf 15101305051) (lf 15101305051)) (node (lf 2007229) (lf 134703328395332) (lf 2007229) (lf 2007229))) (node (node (lf 55528088969251) (lf 1116978477951549468) (lf 55528088969251) (lf 55528088969251)) (node (lf 97926681079912863791333380) (lf 8265060179407863906358) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 128108474425509) (lf 1103464381204840456) (lf 128108474425509) (lf 128108474425509)) (node (lf 3440925) (lf 8560081958509419560968) (lf 3440925) (lf 3440925)))) (node (node (node (lf 106507) (lf 3424597) (lf 6051252713483388846100) (lf 106507)) (node (lf 103915460010125) (lf 1080983764853276712) (lf 103915460010125) (lf 103915460010125)) (node (lf 1495239061920104460) (lf 963882476215304256) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 58830516477995) (lf 1103490770423824406) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 12147925125) (lf 4295294983) (lf 882793493264105504) (lf 12147925125)) (node (lf 9002857884217955877012) (lf 9150539918246993887276) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12618104419007622332438) (lf 8486529204579442917448) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2007219) (lf 1130507971483648042) (lf 2007219) (lf 2007219))) (node (node (lf 1279039888305586188) (lf 837755301054070812) (lf 7305766433879904206896) (lf 1279039888305586188)) (node (lf 12685107357) (lf 9150566944242804670516) (lf 12685107357) (lf 12685107357)) (node (lf 52232909938767) (lf 9150639020528540401750) (lf 52232909938767) (lf 52232909938767)) (node (lf 991297) (lf 1103509465611436106) (lf 991297) (lf 991297))) (node (node (lf 8412526040113556504708) (lf 981883680853491752) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1630279) (lf 8855446061760190873654) (lf 1630279) (lf 1630279)) (node (lf 61029808136231) (lf 1130511267736879112) (lf 61029808136231) (lf 61029808136231)) (node (lf 3162411) (lf 7453376393276635529224) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 548875) (lf 3522869) (lf 8191020978444014092300) (lf 548875)) (node (lf 31338833174537) (lf 981886979388424232) (lf 31338833174537) (lf 31338833174537)) (node (lf 57729259987013) (lf 1053944574500143162) (lf 57729259987013) (lf 57729259987013)) (node (lf 9076870068535266394278) (lf 1130494775330652172) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 647185) (lf 3391845) (lf 7305631311597431685142) (lf 647185)) (node (lf 35737416605737) (lf 136347898544168) (lf 35737416605737) (lf 35737416605737)) (node (lf 7449731147) (lf 1117010363385823296) (lf 7449731147) (lf 7449731147)) (node (lf 15906676909) (lf 1130531060154433562) (lf 15906676909) (lf 15906676909))) (node (node (lf 10134659209) (lf 1035945568885194763) (lf 8560118002699601379364) (lf 10134659209)) (node (lf 135802505322647) (lf 9150638997438796218412) (lf 135802505322647) (lf 135802505322647)) (node (lf 1761481) (lf 981896877409255500) (lf 1761481) (lf 1761481)) (node (lf 8121147447) (lf 138000521101360) (lf 8121147447) (lf 8121147447))) (node (node (lf 2214846487) (lf 7896161312436369653788) (lf 8560181064089500958776) (lf 2214846487)) (node (lf 4362592313) (lf 7527109351664846848054) (lf 4362592313) (lf 4362592313)) (node (lf 15101321377) (lf 9150612004428334268512) (lf 15101321377) (lf 15101321377)) (node (lf 3293449) (lf 6789068426640514777096) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630585349) (lf 3195205) (lf 7231862344203410636812) (lf 4630585349)) (node (lf 10994520700901422022666) (lf 131948912050216) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 128106595147913) (lf 8265123232001670463546) (lf 128106595147913) (lf 128106595147913)) (node (lf 66528037642341) (lf 1130491477332590612) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1812111379) (lf 3539307) (lf 6125039693076896153626) (lf 1812111379)) (node (lf 3557187619) (lf 8043618180232095678508) (lf 3557187619) (lf 3557187619)) (node (lf 5839167571) (lf 1117018059967332416) (lf 5839167571) (lf 5839167571)) (node (lf 16175194347) (lf 1103483074781839396) (lf 16175194347) (lf 16175194347))) (node (node (lf 1515681) (lf 774704902110019612) (lf 7231952430489609371686) (lf 1515681)) (node (lf 66524816023605) (lf 954862082686713908) (lf 66524816023605) (lf 66524816023605)) (node (lf 1558295504352788506) (lf 1117004866230616140) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 1693419988264484920) (lf 1130531062167699512) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 1335331) (lf 1008892086894460956) (lf 7453376426261984362564) (lf 1335331)) (node (lf 15235326147) (lf 1008906378532094006) (lf 15235326147) (lf 15235326147)) (node (lf 15504007331) (lf 1117018060370149476) (lf 15504007331) (lf 15504007331)) (node (lf 3211543) (lf 8781388844198808289288) (lf 3211543) (lf 3211543)))) (node (node (node (lf 73735) (lf 3440973) (lf 828739302619283468) (lf 73735)) (node (lf 1351106279510458404) (lf 112158642372648) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 129207314784459) (lf 1080966173606936634) (lf 129207314784459) (lf 129207314784459)) (node (lf 136904835915977) (lf 1103512760522489876) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 7748434236364146507923) (lf 3506553) (lf 747685504442744864) (lf 7748434236364146507923)) (node (lf 11363446580124630417428) (lf 8855337969871575646252) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 1531270608053633044) (lf 8855392028460266979400) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 132506990739632) (lf 1130511269750145062) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 119857237680274) (lf 8264961085922410414108) (lf 7010591503803715354666) (lf 119857237680274)) (node (lf 103916399648939) (lf 918833288486420532) (lf 103916399648939) (lf 103916399648939)) (node (lf 15101305045) (lf 1053958869493825620) (lf 15101305045) (lf 15101305045)) (node (lf 1126034063100707004) (lf 1103512763743715396) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 55528894341157) (lf 1008900880973791272) (lf 55528894341157) (lf 55528894341157)) (node (lf 125908377182403) (lf 8412670160794827784246) (lf 125908377182403) (lf 125908377182403)) (node (lf 130307497435301) (lf 1130491476527284232) (lf 130307497435301) (lf 130307497435301)) (node (lf 3211553) (lf 7305739390291907379208) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1155085) (lf 3359063) (lf 7305631310497920057364) (lf 1155085)) (node (lf 8707655931444491223180) (lf 1035951066443415592) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 121509793849485) (lf 1035940071326974016) (lf 121509793849485) (lf 121509793849485)) (node (lf 1630361895557480490) (lf 137998776270870) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 117110136348821) (lf 136347495235595) (lf 6494001601647080685604) (lf 117110136348821)) (node (lf 34638441930775) (lf 8486484153190006341676) (lf 34638441930775) (lf 34638441930775)) (node (lf 16577716439) (lf 1026930674659786824) (lf 16577716439) (lf 16577716439)) (node (lf 2023603) (lf 1130512369530224682) (lf 2023603) (lf 2023603))) (node (node (lf 103914386186389) (lf 963856087936139292) (lf 7453376415266868084784) (lf 103914386186389)) (node (lf 851282596235411612) (lf 8634085131775761973300) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 69825364418639) (lf 8634085152666482901082) (lf 69825364418639) (lf 69825364418639)) (node (lf 3162371) (lf 138003608223824) (lf 3162371) (lf 3162371))) (node (node (lf 56628540153895) (lf 1053941275965161512) (lf 56628540153895) (lf 56628540153895)) (node (lf 56630151028807) (lf 8634112154473037873206) (lf 56630151028807) (lf 56630151028807)) (node (lf 108203214755541699262988326) (lf 1130514566271811592) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3309867) (lf 909801896888844296) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391803) (lf 6051225687487578062860) (lf 77978150488493595035746308)) (node (lf 26940786647049) (lf 1080966172666970152) (lf 26940786647049) (lf 26940786647049)) (node (lf 57729259986953) (lf 7527172404258653405242) (lf 57729259986953) (lf 57729259986953)) (node (lf 9076870067985174806694) (lf 1130507969470382092) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1140957193) (lf 3539301) (lf 7010501420816051503126) (lf 1140957193)) (node (lf 62125695672337) (lf 8264952087519248678956) (lf 62125695672337) (lf 62125695672337)) (node (lf 62128917192783) (lf 1080983764853276736) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856929895) (lf 1130500274231050272) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 12416458903) (lf 126452293746699) (lf 8191237164420267802660) (lf 12416458903)) (node (lf 9076653869361651925142) (lf 1116987274044571692) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16711852233) (lf 9150593979034708475980) (lf 16711852233) (lf 16711852233)) (node (lf 7986798679) (lf 1130531061630828592) (lf 7986798679) (lf 7986798679))) (node (node (lf 4228112411) (lf 954848891365916700) (lf 8781560007372927746104) (lf 4228112411)) (node (lf 35737953509409) (lf 8264979114614571089974) (lf 35737953509409) (lf 35737953509409)) (node (lf 6913040483) (lf 9150639026026098540640) (lf 6913040483) (lf 6913040483)) (node (lf 3244301) (lf 675614716265152520) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630683653) (lf 3260743) (lf 7231871351402665394188) (lf 4630683653)) (node (lf 11611234467) (lf 954873077803057192) (lf 11611234467) (lf 11611234467)) (node (lf 15638012041) (lf 9150566947541339553850) (lf 15638012041) (lf 15638012041)) (node (lf 66527500738601) (lf 1130496974890811412) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 5570224147) (lf 3309935) (lf 6789140494130157486106) (lf 5570224147)) (node (lf 12550840499) (lf 900814488306450476) (lf 12550840499) (lf 12550840499)) (node (lf 14698586323) (lf 1117019159478976576) (lf 14698586323) (lf 14698586323)) (node (lf 1974385) (lf 1103490771363348516) (lf 1974385) (lf 1974385))) (node (node (lf 50031738724379) (lf 9150359765465805717532) (lf 8191183122324250886182) (lf 50031738724379)) (node (lf 136901614297269) (lf 1026919677798383668) (lf 136901614297269) (lf 136901614297269)) (node (lf 122610245066907) (lf 9150566961834990714964) (lf 122610245066907) (lf 122610245066907)) (node (lf 2056427) (lf 1130512370872401982) (lf 2056427) (lf 2056427))) (node (node (lf 11208532131) (lf 8855473069064303984668) (lf 1044942872669454404) (lf 11208532131)) (node (lf 14161633475) (lf 1080963973643763766) (lf 14161633475) (lf 14161633475)) (node (lf 57731139264581) (lf 1117019159881777254) (lf 57731139264581) (lf 57731139264581)) (node (lf 3326231) (lf 7305658325498614562824) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1122313) (lf 3178833) (lf 7305793435686459179020) (lf 1122313)) (node (lf 103915728511147) (lf 1117009263874179112) (lf 103915728511147) (lf 103915728511147)) (node (lf 1053962173263995074) (lf 963880277192015936) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 136905372803273) (lf 1130493676490096662) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 10182981046450943836164) (lf 3416479) (lf 7010591498306157215776) (lf 10182981046450943836164)) (node (lf 101716973740181) (lf 7896125292435443646508) (lf 101716973740181) (lf 101716973740181)) (node (lf 14295802005) (lf 8265105225299742343240) (lf 14295802005) (lf 14295802005)) (node (lf 811091) (lf 137999850012710) (lf 811091) (lf 811091))) (node (node (lf 1286173) (lf 8855256896282189807644) (lf 7231979454286396899370) (lf 1286173)) (node (lf 105015911211163) (lf 9150539922645040398388) (lf 105015911211163) (lf 105015911211163)) (node (lf 14832803997) (lf 981902374967394390) (lf 14832803997) (lf 14832803997)) (node (lf 69826438225983) (lf 138001997496390) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 99517413499013) (lf 1116987273641295912) (lf 99517413499013) (lf 99517413499013)) (node (lf 125907840311429) (lf 8634040096878999814198) (lf 125907840311429) (lf 125907840311429)) (node (lf 9003074083391570215076) (lf 1130494775062216712) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3162407) (lf 8560117987306438590472) (lf 3162407) (lf 3162407)))) (node (node (node (lf 81000833945388945089052676) (lf 3490135) (lf 8191093040436098662420) (lf 81000833945388945089052676)) (node (lf 1450155) (lf 1035953265466703912) (lf 1450155) (lf 1450155)) (node (lf 1062970472097464516) (lf 963886874261880896) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 9224444023324234498218) (lf 1130491477735243802) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 47832447049751) (lf 1053941275965161483) (lf 8560036937906308562980) (lf 47832447049751)) (node (lf 34638307581975) (lf 981879285223211052) (lf 34638307581975) (lf 34638307581975)) (node (lf 122609976631495) (lf 9150639012831959007304) (lf 122609976631495) (lf 122609976631495)) (node (lf 1859795) (lf 1130525563669954602) (lf 1859795) (lf 1859795))) (node (node (lf 88521223348365) (lf 1035913683047809052) (lf 7305766438277950718008) (lf 88521223348365)) (node (lf 69823350956091) (lf 9150611980239078457396) (lf 69823350956091) (lf 69823350956091)) (node (lf 105785658223678075989245982) (lf 8855473103149164445786) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3227907) (lf 1130534363252768862) (lf 3227907) (lf 3227907))) (node (node (lf 10847144912192639614982) (lf 837769590141796392) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 98531217785703672605851654) (lf 1053942376819408950) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 135805726957799) (lf 1130525561388253192) (lf 135805726957799) (lf 135805726957799)) (node (lf 3457325) (lf 5682263784414951669772) (lf 3457325) (lf 3457325)))))) (node (node (node (node (node (lf 155653) (lf 3309873) (lf 6493920523659648335884) (lf 155653)) (node (lf 26940786663461) (lf 981884780365135912) (lf 26940786663461) (lf 26940786663461)) (node (lf 117661167575234) (lf 918836583665762362) (lf 117661167575234) (lf 117661167575234)) (node (lf 128108608413863) (lf 1103463281961631756) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 112711552966797) (lf 3490139) (lf 8191183112428646236180) (lf 112711552966797)) (node (lf 1564843) (lf 1117019159478976552) (lf 1564843) (lf 1564843)) (node (lf 1062970472097415308) (lf 1080980466318344256) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 15906726117) (lf 1130504671874973722) (lf 15906726117) (lf 15906726117))) (node (node (lf 84023517546408279781031942) (lf 123151745286155) (lf 7453277329477995986980) (lf 84023517546408279781031942)) (node (lf 105015777091735) (lf 9150611975841031946284) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101255893) (lf 8855392030659290234956) (lf 15101255893) (lf 15101255893)) (node (lf 2007269) (lf 1130507971886301232) (lf 2007269) (lf 2007269))) (node (node (lf 6936696433977169445004) (lf 7527172387765978988572) (lf 7453367412465659838520) (lf 6936696433977169445004)) (node (lf 11732696719620923932702) (lf 9150639001836842729524) (lf 11732696719620923932702) (lf 11732696719620923932702)) (node (lf 15034212566) (lf 1053962168028708954) (lf 15034212566) (lf 15034212566)) (node (lf 3350935) (lf 5903588682303826657288) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597587) (lf 3162431) (lf 6051252709085342334988) (lf 1597587)) (node (lf 31339370061833) (lf 116553870213160) (lf 31339370061833) (lf 31339370061833)) (node (lf 12101532530700077023300) (lf 8855355991966666555450) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 57731273498665) (lf 137998105182220) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 3288473609) (lf 3228009) (lf 8560117995003019984918) (lf 3288473609)) (node (lf 11216124835161333661712) (lf 819749694476828716) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 53331750363153) (lf 1053965465221333056) (lf 53331750363153) (lf 53331750363153)) (node (lf 61030076833871) (lf 1130525562998865952) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 12416458901) (lf 85766202261532) (lf 8560199067492894195748) (lf 12416458901)) (node (lf 35737953558581) (lf 8486322028001467220020) (lf 35737953558581) (lf 35737953558581)) (node (lf 2040033) (lf 1026932873683042380) (lf 2040033) (lf 2040033)) (node (lf 16712130743) (lf 1103490772705525816) (lf 16712130743) (lf 16712130743))) (node (node (lf 1318945) (lf 9150566931048665137180) (lf 8781695115361749106744) (lf 1318945)) (node (lf 5033730115) (lf 9150422830154240180278) (lf 5033730115) (lf 5033730115)) (node (lf 7181459491) (lf 8855473108646722584676) (lf 7181459491) (lf 7181459491)) (node (lf 3244303) (lf 7305631303900850290696) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13221568645) (lf 3490121) (lf 7453250294686092181516) (lf 13221568645)) (node (lf 129205167022243) (lf 1117002666804314152) (lf 129205167022243) (lf 129205167022243)) (node (lf 58829979607107) (lf 8855473085556978401338) (lf 58829979607107) (lf 58829979607107)) (node (lf 66527500509225) (lf 1103486372243030036) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 12013707411) (lf 3424627) (lf 828746999200677914) (lf 12013707411)) (node (lf 12282388627) (lf 1008900880973955116) (lf 12282388627) (lf 12282388627)) (node (lf 14430134419) (lf 1117024657037197376) (lf 14430134419) (lf 14430134419)) (node (lf 62129454063665) (lf 1130534359360454692) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 85232590957988797898440714) (lf 8633886960198017777692) (lf 7453376409769309945894) (lf 85232590957988797898440714)) (node (lf 34638576050203) (lf 98964502741044) (lf 34638576050203) (lf 34638576050203)) (node (lf 9224371956933029609626) (lf 1008922873220038740) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2056381) (lf 1130534361105285182) (lf 2056381) (lf 2056381))) (node (node (lf 15235080355) (lf 1053928083168247836) (lf 1071965570347958342) (lf 15235080355)) (node (lf 55531042054213) (lf 900819989488533558) (lf 55531042054213) (lf 55531042054213)) (node (lf 1603336999258325028) (lf 1130480481410842632) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3293467) (lf 7231916385199915925512) (lf 3293467) (lf 3293467)))) (node (node (node (lf 9740205152083120300038) (lf 3342673) (lf 6789095454835348815892) (lf 9740205152083120300038)) (node (lf 97318390243469) (lf 117656200593448) (lf 97318390243469) (lf 97318390243469)) (node (lf 42336231399437) (lf 1117002666804314176) (lf 42336231399437) (lf 42336231399437)) (node (lf 1117024664621449416) (lf 1130504671606538262) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 10537312389) (lf 810733698323546123) (lf 7231979448788838760480) (lf 10537312389)) (node (lf 9002857885867424759972) (lf 8855355984270085161004) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 65426780905495) (lf 981894678385999944) (lf 65426780905495) (lf 65426780905495)) (node (lf 2056437) (lf 1130534359494672422) (lf 2056437) (lf 2056437))) (node (node (lf 1279039888305635348) (lf 8043618171436002656284) (lf 828759093828583472) (lf 1279039888305635348)) (node (lf 9224227823600260169882) (lf 963869284760207412) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332690034719) (lf 1026938371241181270) (lf 53332690034719) (lf 53332690034719)) (node (lf 1040449) (lf 1130534361642156102) (lf 1040449) (lf 1040449))) (node (node (lf 1026919682631049378) (lf 918833285130780712) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 8412670170696942895236) (lf 981884782781349942) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 57731273252903) (lf 1103483072902791176) (lf 57731273252903) (lf 57731273252903)) (node (lf 3326247) (lf 8560145008904202862600) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 548871) (lf 3424565) (lf 7305577262904345001996) (lf 548871)) (node (lf 31339370061863) (lf 1116992771199516712) (lf 31339370061863) (lf 31339370061863)) (node (lf 126458200121538) (lf 1008908577555349562) (lf 126458200121538) (lf 126458200121538)) (node (lf 131407143297191) (lf 1130491476795719692) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 112161730035853) (lf 3342687) (lf 8191237155624174780436) (lf 112161730035853)) (node (lf 1958079) (lf 128651317035048) (lf 1958079) (lf 1958079)) (node (lf 7449747535) (lf 1026938369496236096) (lf 7449747535) (lf 7449747535)) (node (lf 16175177933) (lf 1130514567479771162) (lf 16175177933) (lf 16175177933))) (node (node (lf 118209782145171) (lf 136347495432203) (lf 7305739405685070168100) (lf 118209782145171)) (node (lf 105015642841239) (lf 9150620983040286703660) (lf 105015642841239) (lf 105015642841239)) (node (lf 16711950551) (lf 9150548943038434689100) (lf 16711950551) (lf 16711950551)) (node (lf 8523817079) (lf 1130512369932877872) (lf 8523817079) (lf 8523817079))) (node (node (lf 8117414155484147122316) (lf 8412634117704157593628) (lf 7453376419664914595896) (lf 8117414155484147122316)) (node (lf 12819316918) (lf 1116991672091082804) (lf 12819316918) (lf 12819316918)) (node (lf 53332689952801) (lf 8486529217773582450784) (lf 53332689952801) (lf 53332689952801)) (node (lf 3211529) (lf 630578719991365640) (lf 3211529) (lf 3211529)))) (node (node (node (lf 872488965) (lf 3309887) (lf 7305631306099873546252) (lf 872488965)) (node (lf 89464347826477860678582308) (lf 125351036977192) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 110514274869385) (lf 954865384040333370) (lf 110514274869385) (lf 110514274869385)) (node (lf 66527500755017) (lf 1130485979774369812) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 5436219409) (lf 3441003) (lf 8560181045397803286550) (lf 5436219409)) (node (lf 1466419) (lf 819749698637578284) (lf 1466419) (lf 1466419)) (node (lf 101553901350691461298454544) (lf 1035953265466703936) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 13503584177088541573198) (lf 1130496975964553252) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 1515669) (lf 1116978477548240924) (lf 7305703377987562766374) (lf 1515669)) (node (lf 66524816023607) (lf 8264979113515059462196) (lf 66524816023607) (lf 66524816023607)) (node (lf 52232909840411) (lf 1053954471447314508) (lf 52232909840411) (lf 52232909840411)) (node (lf 1117028512710705334) (lf 1103503966845255736) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 10625756967207516225552) (lf 8634085118581622439964) (lf 7453376422963449479230) (lf 10625756967207516225552)) (node (lf 13356277955) (lf 954863182198341686) (lf 13356277955) (lf 13356277955)) (node (lf 15369789603) (lf 1053967665586847844) (lf 15369789603) (lf 15369789603)) (node (lf 3195157) (lf 6789140484234552836104) (lf 3195157) (lf 3195157)))) (node (node (node (lf 11074183301) (lf 3260747) (lf 7231952416195958210572) (lf 11074183301)) (node (lf 26941055131661) (lf 1026932871938015272) (lf 26941055131661) (lf 26941055131661)) (node (lf 99740291233317385788735498) (lf 9150639005135377612858) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 128108608659657) (lf 137998642053140) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 14161207443) (lf 3408249) (lf 7305793443383040573466) (lf 14161207443)) (node (lf 1482805) (lf 1116987273641459756) (lf 1482805) (lf 1482805)) (node (lf 1744981) (lf 8855355999663247949896) (lf 1744981) (lf 1744981)) (node (lf 1085498367919587504) (lf 1103483074916057126) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 120409073885339) (lf 819740898383806492) (lf 8781541983078813581350) (lf 120409073885339)) (node (lf 1414164371814563866) (lf 900818889976905780) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 14832853205) (lf 9150621005030519259220) (lf 14832853205) (lf 14832853205)) (node (lf 1941725) (lf 138001863278660) (lf 1941725) (lf 1941725))) (node (node (lf 29140078370853) (lf 819749693805658152) (lf 29140078370853) (lf 29140078370853)) (node (lf 112713432342723) (lf 8855355989767643299894) (lf 112713432342723) (lf 112713432342723)) (node (lf 125909316706469) (lf 1130485978969063432) (lf 125909316706469) (lf 125909316706469)) (node (lf 3490077) (lf 8781442887394336833544) (lf 3490077) (lf 3490077)))) (node (node (node (lf 221195) (lf 3473749) (lf 6125039689778361270292) (lf 221195)) (node (lf 130303739076749) (lf 1117012562409111592) (lf 130303739076749) (lf 130303739076749)) (node (lf 1495237412451287052) (lf 981896874993221696) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1630363545429098570) (lf 1130512368188047382) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 14295670933) (lf 4295294987) (lf 7453376406470775062560) (lf 14295670933)) (node (lf 9002857885867424645268) (lf 954857687458938924) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14967038163) (lf 8634103157169387765832) (lf 14967038163) (lf 14967038163)) (node (lf 2056439) (lf 1103489672254357546) (lf 2056439) (lf 2056439))) (node (node (lf 88521223397525) (lf 900805692213428252) (lf 8781505959779352690736) (lf 88521223397525)) (node (lf 12685058221) (lf 981883683269722164) (lf 12685058221) (lf 12685058221)) (node (lf 69825364451415) (lf 1053959969005453398) (lf 69825364451415) (lf 69825364451415)) (node (lf 925793) (lf 1130531063375659082) (lf 925793) (lf 925793))) (node (node (lf 1026919682631049348) (lf 1008905279020367912) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 43435608825923) (lf 1008906380545622070) (lf 43435608825923) (lf 43435608825923)) (node (lf 65427854647335) (lf 1103490769484300296) (lf 65427854647335) (lf 65427854647335)) (node (lf 3195179) (lf 891787498379329544) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 286739) (lf 3359031) (lf 8559955859918876213260) (lf 286739)) (node (lf 57728185999399) (lf 1008908577555300392) (lf 57728185999399) (lf 57728185999399)) (node (lf 40136939708425) (lf 1080966172667019322) (lf 40136939708425) (lf 40136939708425)) (node (lf 8781695141208057757862) (lf 1130496974353940492) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 253963) (lf 3424613) (lf 8560009908611962896406) (lf 253963)) (node (lf 26941055115281) (lf 6715425585324827770924) (lf 26941055115281) (lf 26941055115281)) (node (lf 6375989319) (lf 117656200593472) (lf 6375989319) (lf 6375989319)) (node (lf 15906480301) (lf 1130534358689366042) (lf 15906480301) (lf 15906480301))) (node (node (lf 12416376981) (lf 1026943867054456843) (lf 8781478931584518651940) (lf 12416376981)) (node (lf 135801968320663) (lf 1053936879261270060) (lf 135801968320663) (lf 135801968320663)) (node (lf 2040023) (lf 8412724216084984234060) (lf 2040023) (lf 2040023)) (node (lf 8523800679) (lf 1103503966308384816) (lf 8523800679) (lf 8523800679))) (node (node (lf 4228128799) (lf 8486457122796149047324) (lf 8781541992974418231352) (lf 4228128799)) (node (lf 35738356162593) (lf 7822257256844736544822) (lf 35738356162593) (lf 35738356162593)) (node (lf 15101304993) (lf 1026943868799320160) (lf 15101304993) (lf 15101304993)) (node (lf 3326217) (lf 7305577260705321746440) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1409392645) (lf 3227973) (lf 8191093036038052151308) (lf 1409392645)) (node (lf 10994736873683535806474) (lf 136347495432232) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 15638012101) (lf 8486484160886587736122) (lf 15638012101) (lf 15638012101)) (node (lf 62129454227529) (lf 1103472078591655956) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 3422724115) (lf 3162479) (lf 6789122479731647971354) (lf 3422724115)) (node (lf 3959873587) (lf 8633913990591875072044) (lf 3959873587) (lf 3959873587)) (node (lf 6107603027) (lf 125352782102592) (lf 6107603027) (lf 6107603027)) (node (lf 16175194343) (lf 1130504672546062372) (lf 16175194343) (lf 16175194343))) (node (node (lf 1515657) (lf 7527046286976412385308) (lf 7305739406784581795878) (lf 1515657)) (node (lf 66524279119913) (lf 963869282075672628) (lf 66524279119913) (lf 66524279119913)) (node (lf 122610379350171) (lf 9150548947436481200212) (lf 122610379350171) (lf 122610379350171)) (node (lf 16712130793) (lf 1103512762938409016) (lf 16712130793) (lf 16712130793))) (node (node (lf 2617548835) (lf 8855464061865049227292) (lf 8191246189211708604484) (lf 2617548835)) (node (lf 13624729795) (lf 1026920777310011446) (lf 13624729795) (lf 13624729795)) (node (lf 15772442819) (lf 9150639029324633423974) (lf 15772442819) (lf 15772442819)) (node (lf 3227927) (lf 6494001586253917896712) (lf 3227927) (lf 3227927)))) (node (node (node (lf 188423) (lf 3457357) (lf 8560117989505461846028) (lf 188423)) (node (lf 1351104630041640972) (lf 963886874261880872) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 119860459299010) (lf 1116994970625966138) (lf 119860459299010) (lf 119860459299010)) (node (lf 136905372803301) (lf 1130534358286712852) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1220629) (lf 3539321) (lf 7305676353091263610912) (lf 1220629)) (node (lf 1387137825643986964) (lf 9150485875051465343020) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 186922681532436) (lf 9150539933640156676168) (lf 186922681532436) (lf 186922681532436)) (node (lf 974947) (lf 1103490771497566246) (lf 974947) (lf 974947))) (node (node (lf 119859250954395) (lf 8412535038512355262492) (lf 7231952432688632627242) (lf 119859250954395)) (node (lf 103916399648923) (lf 8265096207105371308084) (lf 103916399648923) (lf 103916399648923)) (node (lf 15101305037) (lf 1080980467258097748) (lf 15101305037) (lf 15101305037)) (node (lf 8523735135) (lf 1130534361507938372) (lf 8523735135) (lf 8523735135))) (node (node (lf 99517413499043) (lf 1035922479140667432) (lf 99517413499043) (lf 99517413499043)) (node (lf 125907840344261) (lf 9150539923744552026166) (lf 125907840344261) (lf 125907840344261)) (node (lf 9003074085041039229124) (lf 1103472077786349576) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3244321) (lf 7453313342881852227592) (lf 3244321) (lf 3244321)))) (node (node (node (lf 24740152582149) (lf 3408215) (lf 7010501419716539875348) (lf 24740152582149)) (node (lf 8707709976289488486540) (lf 1080987063388209192) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130305886871693) (lf 1053954470104891456) (lf 130305886871693) (lf 130305886871693)) (node (lf 131407411962059) (lf 1103503964563554326) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 117110136283269) (lf 837768490630152203) (lf 6789149506826970382372) (lf 117110136283269)) (node (lf 31339772698647) (lf 8634058105779951190060) (lf 31339772698647) (lf 31339772698647)) (node (lf 14967038103) (lf 8855473093253559795784) (lf 14967038103) (lf 14967038103)) (node (lf 2056419) (lf 1130514568553513002) (lf 2056419) (lf 2056419))) (node (node (lf 121506572230805) (lf 981870486714056732) (lf 891809488611885104) (lf 121506572230805)) (node (lf 1564735) (lf 8855446060660679245876) (lf 1564735) (lf 1564735)) (node (lf 105784551419033653416149022) (lf 1008926171754922074) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3187075) (lf 134705744511056) (lf 3187075) (lf 3187075))) (node (node (lf 10846928731713944436742) (lf 1080962874132037672) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 56630687899719) (lf 9150620988537844842550) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407277777123) (lf 134699301863432) (lf 131407277777123) (lf 131407277777123)) (node (lf 3326251) (lf 999873890375827464) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1204357) (lf 3440955) (lf 6125012663782550487052) (lf 1204357)) (node (lf 57727649128485) (lf 1116994970222805032) (lf 57727649128485) (lf 57727649128485)) (node (lf 57729796874309) (lf 8043681238323460374586) (lf 57729796874309) (lf 57729796874309)) (node (lf 1908841) (lf 1103489670241091596) (lf 1908841) (lf 1908841))) (node (node (lf 2214731789) (lf 3359079) (lf 6789149499130388987926) (lf 2214731789)) (node (lf 62126769446953) (lf 8633886968994110799916) (lf 62126769446953) (lf 62126769446953)) (node (lf 53331750395977) (lf 1117012562409111616) (lf 53331750395977) (lf 53331750395977)) (node (lf 69826572574827) (lf 1103483074513403936) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1319063) (lf 131949851967499) (lf 7453376408669798318116) (lf 1319063)) (node (lf 9076626847213796245654) (lf 819754092523339828) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1745097) (lf 1008918475173527628) (lf 1745097) (lf 1745097)) (node (lf 7986798647) (lf 1130534360165761072) (lf 7986798647) (lf 7986798647))) (node (node (lf 6375596059) (lf 8855401011470265925660) (lf 999900278654894136) (lf 6375596059)) (node (lf 4362543137) (lf 8412553067204515938358) (lf 4362543137) (lf 4362543137)) (node (lf 7181475939) (lf 1053965466563592288) (lf 7181475939) (lf 7181475939)) (node (lf 3260685) (lf 8559964864919107715080) (lf 3260685) (lf 3260685)))) (node (node (node (lf 4630814725) (lf 3293511) (lf 7453232280287582666764) (lf 4630814725)) (node (lf 12550774955) (lf 1008916274136809512) (lf 12550774955) (lf 12550774955)) (node (lf 1044945627757707400) (lf 981886981804605498) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 57731139051561) (lf 1103478675661520916) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 3422773267) (lf 3342703) (lf 6789149501329412243482) (lf 3422773267)) (node (lf 12148170915) (lf 918828887084367916) (lf 12148170915) (lf 12148170915)) (node (lf 14295916739) (lf 126452293746752) (lf 14295916739) (lf 14295916739)) (node (lf 62129856913489) (lf 1130514568150859812) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 50031738740763) (lf 774704906270769180) (lf 8560118003799113007142) (lf 50031738740763)) (node (lf 16711622839) (lf 1035926877187342388) (lf 16711622839) (lf 16711622839)) (node (lf 122610245001371) (lf 981901275455766612) (lf 122610245001371) (lf 122610245001371)) (node (lf 2056411) (lf 1130514569895690302) (lf 2056411) (lf 2056411))) (node (node (lf 11476967587) (lf 9150620974244193681436) (lf 909835981749305414) (lf 11476967587)) (node (lf 15235375299) (lf 1116992771199598646) (lf 15235375299) (lf 15235375299)) (node (lf 57731139018789) (lf 9150666053121420951658) (lf 57731139018789) (lf 57731139018789)) (node (lf 3162395) (lf 747672310303211528) (lf 3162395) (lf 3162395)))) (node (node (node (lf 40134926016521) (lf 3211601) (lf 8191237151226128269324) (lf 40134926016521)) (node (lf 97318390292621) (lf 116556688949288) (lf 97318390292621) (lf 97318390292621)) (node (lf 128657491845314) (lf 1008916274136809536) (lf 128657491845314) (lf 128657491845314)) (node (lf 1117024664621465828) (lf 1130494776001740822) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 10537312403) (lf 3359103) (lf 7231952427191074488352) (lf 10537312403)) (node (lf 103915996995749) (lf 8265060173910305767468) (lf 103915996995749) (lf 103915996995749)) (node (lf 9003002017000365523092) (lf 963880279876485192) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 811059) (lf 1103503965637296166) (lf 811059) (lf 811059))) (node (node (lf 18143888236565) (lf 9150404801462079504412) (lf 7453376411968333201450) (lf 18143888236565)) (node (lf 9224227824150620029098) (lf 954862085505450036) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14832738461) (lf 8412724221582542372950) (lf 14832738461) (lf 14832738461)) (node (lf 14093884494345342271550) (lf 1103503967784779846) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 125906229502117) (lf 94566456066088) (lf 125906229502117) (lf 125906229502117)) (node (lf 125908377182341) (lf 9150548930943806783542) (lf 125908377182341) (lf 125908377182341)) (node (lf 9003074085041038983332) (lf 1103475376321282056) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3211559) (lf 8781478916191355863048) (lf 3211559) (lf 3211559)))) (node (node (node (lf 81000834017446539126980612) (lf 3359067) (lf 6789149498030877360148) (lf 81000834017446539126980612)) (node (lf 1450151) (lf 1080989262411497512) (lf 1450151) (lf 1450151)) (node (lf 990904631520952460) (lf 1008922871206674496) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 9224444023324234301610) (lf 1130493676758532122) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10256632915856606773254) (lf 837769590141796359) (lf 6789167521225479897124) (lf 10256632915856606773254)) (node (lf 93696104730989123407855654) (lf 8412724198492798189612) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 118211661586583) (lf 9150666034429723279432) (lf 118211661586583) (lf 118211661586583)) (node (lf 1859763) (lf 1130531061228175402) (lf 1859763) (lf 1859763))) (node (node (lf 103914654638221) (lf 1053928081825726492) (lf 855785089639366712) (lf 103914654638221)) (node (lf 69823350956087) (lf 1026919679543509044) (lf 69823350956087) (lf 69823350956087)) (node (lf 123710025195735) (lf 9150621008329054142554) (lf 123710025195735) (lf 123710025195735)) (node (lf 3252619) (lf 1103512766159634536) (lf 3252619) (lf 3252619))) (node (node (lf 12282290339) (lf 100059853537320) (lf 12282290339) (lf 12282290339)) (node (lf 98531217821735768226848774) (lf 9150666024534118629430) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 131407277777095) (lf 1103509461182251016) (lf 131407277777095) (lf 131407277777095)) (node (lf 3522861) (lf 5903624713299868942348) (lf 3522861) (lf 3522861)))))) (node (node (node (node (node (lf 286725) (lf 3326257) (lf 6789068428839538032652) (lf 286725)) (node (lf 31338833174565) (lf 1008906378532012072) (lf 31338833174565) (lf 31338833174565)) (node (lf 126457260597442) (lf 954865381221597242) (lf 126457260597442) (lf 126457260597442)) (node (lf 131407143526599) (lf 1130484879725854732) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 94568470126724) (lf 3539291) (lf 8560117993903508357140) (lf 94568470126724)) (node (lf 1958059) (lf 126452293746728) (lf 1958059) (lf 1958059)) (node (lf 5436465227) (lf 1117009263874179136) (lf 5436465227) (lf 5436465227)) (node (lf 15906726093) (lf 1130507970409906202) (lf 15906726093) (lf 15906726093))) (node (node (lf 12282159251) (lf 126450682822667) (lf 8781442902787499622436) (lf 12282159251)) (node (lf 135802505339063) (lf 1026915281496997932) (lf 135802505339063) (lf 135802505339063)) (node (lf 16711868629) (lf 9150539935839179931724) (lf 16711868629) (lf 16711868629)) (node (lf 2007253) (lf 1103489672657010736) (lf 2007253) (lf 2007253))) (node (node (lf 8117288054694580748428) (lf 7822320292945868685340) (lf 882806687403638840) (lf 8117288054694580748428)) (node (lf 11732696719620923899934) (lf 1053941277307781172) (lf 11732696719620923899934) (lf 11732696719620923899934)) (node (lf 14967062742) (lf 9150666044325327929434) (lf 14967062742) (lf 14967062742)) (node (lf 3449251) (lf 6789032397843495747592) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1597603) (lf 3211583) (lf 6125039685380314759180) (lf 1597603)) (node (lf 57728186064937) (lf 117653516058664) (lf 57728186064937) (lf 57728186064937)) (node (lf 12101532526851584983048) (lf 9150503897146556252218) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 66528037642343) (lf 1130525561656688652) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 5435957257) (lf 3309929) (lf 7305793441184017317910) (lf 5435957257)) (node (lf 11216124835161333628944) (lf 8264961094718503436332) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 101553310987325458780586000) (lf 1080987063388209216) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 69826438324303) (lf 1130534359092019232) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1319061) (lf 1008892084880736284) (lf 8781695104366632828964) (lf 1319061)) (node (lf 31339772813353) (lf 8855256909476329340980) (lf 31339772813353) (lf 31339772813353)) (node (lf 2040009) (lf 8855473095452583051340) (lf 2040009) (lf 2040009)) (node (lf 16577781975) (lf 1130514569493037112) (lf 16577781975) (lf 16577781975))) (node (node (lf 53330676293661) (lf 981870489130188828) (lf 7305793463174249873470) (lf 53330676293661)) (node (lf 5570601027) (lf 837769594705231926) (lf 5570601027) (lf 5570601027)) (node (lf 15504023779) (lf 9150621013826612281444) (lf 15504023779) (lf 15504023779)) (node (lf 3260687) (lf 8560009900915381501960) (lf 3260687) (lf 3260687)))) (node (node (node (lf 10000375941) (lf 3162443) (lf 6789194529629104635916) (lf 10000375941)) (node (lf 1053944578930204834) (lf 109959619084328) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 99739700883462732043010058) (lf 9150620990736868098106) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 108807751488355205487591464) (lf 1130507970007253012) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 14161191059) (lf 3506547) (lf 8191183115727181119514) (lf 14161191059)) (node (lf 12550824099) (lf 1026915279751872556) (lf 12550824099) (lf 12550824099)) (node (lf 14698569923) (lf 131949851967552) (lf 14698569923) (lf 14698569923)) (node (lf 132507192074417) (lf 1130496976098770982) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 85232590957989897410068490) (lf 9150395794262824747036) (lf 891803991053746214) (lf 85232590957989897410068490)) (node (lf 32439015923739) (lf 7822320306140008218676) (lf 32439015923739) (lf 32439015923739)) (node (lf 9224362949183415074970) (lf 8855464092651374805076) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 2007277) (lf 1103490773510832196) (lf 2007277) (lf 2007277))) (node (node (lf 8338730055520019054755) (lf 9150666010240467468316) (lf 999910174259544138) (lf 8338730055520019054755)) (node (lf 55531042086981) (lf 7896125297933001785398) (lf 55531042086981) (lf 55531042086981)) (node (lf 1603338648727093284) (lf 1103463281693196296) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3375389) (lf 7305703361494888349704) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13490004101) (lf 3375445) (lf 7010456383720266088468) (lf 13490004101)) (node (lf 103915728511117) (lf 1035947767908483112) (lf 103915728511117) (lf 103915728511117)) (node (lf 44535388872717) (lf 109959619084352) (lf 44535388872717) (lf 44535388872717)) (node (lf 1925227) (lf 1130507970141470742) (lf 1925227) (lf 1925227))) (node (node (lf 12147990677) (lf 1053928081825431563) (lf 7305766425083811184672) (lf 12147990677)) (node (lf 9002857885867424759956) (lf 9150503889449974857772) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12618104422856248672326) (lf 9150593976835685220424) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 2007267) (lf 1130500274902138922) (lf 2007267) (lf 2007267))) (node (node (lf 1279039888305635340) (lf 8633913981795782049820) (lf 8560118009296671146032) (lf 1279039888305635340)) (node (lf 12685107381) (lf 8634058110177997701172) (lf 12685107381) (lf 12685107381)) (node (lf 69825498701911) (lf 9150621006130030886998) (lf 69825498701911) (lf 69825498701911)) (node (lf 991345) (lf 138002265931850) (lf 991345) (lf 991345))) (node (node (lf 1026915284114751620) (lf 954862082686615592) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8412670172895966150788) (lf 8412724203990356328502) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 61029808365639) (lf 1130504670667014152) (lf 61029808365639) (lf 61029808365639)) (node (lf 3408169) (lf 7305793433487435923464) (lf 3408169) (lf 3408169))))) (node (node (node (node (lf 155659) (lf 3473717) (lf 7453151215494289850380) (lf 155659)) (node (lf 26940786663433) (lf 100064014286888) (lf 26940786663433) (lf 26940786663433)) (node (lf 1646665) (lf 1026922976333267002) (lf 1646665) (lf 1646665)) (node (lf 135805189808295) (lf 1103472078054785036) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 918828892453707908) (lf 3514795) (lf 909808493958610964) (lf 918828892453707908)) (node (lf 1071961176731369638) (lf 1117024657037197352) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 5302214727) (lf 1035945568885194816) (lf 5302214727) (lf 5302214727)) (node (lf 16175177901) (lf 137999044706330) (lf 16175177901) (lf 16175177901))) (node (node (lf 117659959222418) (lf 8456241163) (lf 828752496758816804) (lf 117659959222418)) (node (lf 100617327796375) (lf 1035922480751755308) (lf 100617327796375) (lf 100617327796375)) (node (lf 1843415) (lf 963882478899740748) (lf 1843415) (lf 1843415)) (node (lf 8121147495) (lf 1130514568956166192) (lf 8121147495) (lf 8121147495))) (node (node (lf 8117414157133615890572) (lf 9150503880653881835548) (lf 891813886658396216) (lf 8117414157133615890572)) (node (lf 35738356228145) (lf 837769590544482358) (lf 35738356228145) (lf 35738356228145)) (node (lf 6510223393) (lf 8634103170363527299168) (lf 6510223393) (lf 6510223393)) (node (lf 3227913) (lf 5682263782215928414216) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1409359877) (lf 3350935) (lf 6789140486433576091660) (lf 1409359877)) (node (lf 1400875) (lf 126450682822696) (lf 1400875) (lf 1400875)) (node (lf 15638012103) (lf 9150548933142830039098) (lf 15638012103) (lf 15638012103)) (node (lf 66527500754985) (lf 1130488178797658132) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1204243) (lf 3457387) (lf 1044917583902015510) (lf 1204243)) (node (lf 3691421747) (lf 837764092986343468) (lf 3691421747) (lf 3691421747)) (node (lf 101553901350691461164236816) (lf 1053967664244621376) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 13503584177088541540430) (lf 1103478676735262756) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 12416458889) (lf 85770363011100) (lf 8560081975002093977638) (lf 12416458889)) (node (lf 66524279136297) (lf 900818886352961588) (lf 66524279136297) (lf 66524279136297)) (node (lf 1558297154224275530) (lf 9150666036628746534988) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 2039929) (lf 1130525564609478712) (lf 2039929) (lf 2039929))) (node (node (lf 15100813469) (lf 8855446047466539712540) (lf 891817185193279550) (lf 15100813469)) (node (lf 13624713411) (lf 963870381587300406) (lf 13624713411) (lf 13624713411)) (node (lf 15772475619) (lf 9150666049822886068324) (lf 15772475619) (lf 15772475619)) (node (lf 3227925) (lf 7305649318299359805448) (lf 3227925) (lf 3227925)))) (node (node (node (lf 13221666949) (lf 3342667) (lf 7305739392490930634764) (lf 13221666949)) (node (lf 24741897609229) (lf 1080976068271767592) (lf 24741897609229) (lf 24741897609229)) (node (lf 120410282221763) (lf 1053944575842664506) (lf 120410282221763) (lf 120410282221763)) (node (lf 136905372803303) (lf 1103503964429336596) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 12013756563) (lf 3449251) (lf 6789140497428692369440) (lf 12013756563)) (node (lf 1387139475112869924) (lf 94566456229932) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 186922681647172) (lf 9150503904843137646664) (lf 186922681647172) (lf 186922681647172)) (node (lf 132507124990128) (lf 1130504672680280102) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 120409073868947) (lf 7527091322972686172188) (lf 1044926379995037734) (lf 120409073868947)) (node (lf 1414162721943142426) (lf 7822338320538517733428) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 14832853197) (lf 1035944470984310868) (lf 14832853197) (lf 14832853197)) (node (lf 1941693) (lf 1130525565414785092) (lf 1941693) (lf 1941693))) (node (node (lf 55528357437477) (lf 94562295316520) (lf 55528357437477) (lf 55528357437477)) (node (lf 125907571876035) (lf 9150503894947532996662) (lf 125907571876035) (lf 125907571876035)) (node (lf 130307766132901) (lf 1130488177992351752) (lf 130307766132901) (lf 130307766132901)) (node (lf 3522845) (lf 7010591485112017682440) (lf 3522845) (lf 3522845)))) (node (node (node (lf 352267) (lf 3490133) (lf 6789122476433113088020) (lf 352267)) (node (lf 6936768500368374268044) (lf 119855223881768) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 121509793849541) (lf 1008918473160097856) (lf 121509793849541) (lf 121509793849541)) (node (lf 1630363545429098538) (lf 1130514567211335702) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 99516339626117) (lf 131948911853575) (lf 891800692518862880) (lf 99516339626117)) (node (lf 1499191) (lf 9150548925446248644652) (lf 1499191) (lf 1499191)) (node (lf 14430134471) (lf 8855464086054305038408) (lf 14430134471) (lf 14430134471)) (node (lf 2023651) (lf 1130511270018580522) (lf 2023651) (lf 2023651))) (node (node (lf 88521223397517) (lf 918820090991345692) (lf 7305793455477668479024) (lf 88521223397517)) (node (lf 12685058205) (lf 8412724202890844700724) (lf 12685058205) (lf 12685058205)) (node (lf 69825364451407) (lf 1080981566769725526) (lf 69825364451407) (lf 69825364451407)) (node (lf 925761) (lf 1130534361910591562) (lf 925761) (lf 925761))) (node (node (lf 1368103) (lf 1026919677798285352) (lf 1368103) (lf 1368103)) (node (lf 47833655337027) (lf 8486529194683838267446) (lf 47833655337027) (lf 47833655337027)) (node (lf 108203214782563847118798918) (lf 1130512367248523272) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3244331) (lf 8191246156226359771144) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 548883) (lf 3408183) (lf 8781316788803793485836) (lf 548883)) (node (lf 57727112241161) (lf 1035930175722176552) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729796874311) (lf 1116994970222854202) (lf 57729796874311) (lf 57729796874311)) (node (lf 9076843046387410583718) (lf 1130500272888872972) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 647199) (lf 3457381) (lf 6125057705276382412822) (lf 647199)) (node (lf 62125695672361) (lf 810742495222071340) (lf 62125695672361) (lf 62125695672361)) (node (lf 7449731143) (lf 1008926169741606976) (lf 7449731143) (lf 7449731143)) (node (lf 8855504637150434525356) (lf 1130494776672829472) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1237141) (lf 1053965465221333003) (lf 7231979450987862016036) (lf 1237141)) (node (lf 7010591510958326464662) (lf 9150666019036560490540) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101239497) (lf 8486511192379956658252) (lf 15101239497) (lf 15101239497)) (node (lf 8523800663) (lf 1130525564072607792) (lf 8523800663) (lf 8523800663))) (node (node (lf 6375612447) (lf 8855392004271011168284) (lf 909828285167910968) (lf 6375612447)) (node (lf 4362592305) (lf 7896044233139708969014) (lf 4362592305) (lf 4362592305)) (node (lf 123709958095008) (lf 8855473106447699329120) (lf 123709958095008) (lf 123709958095008)) (node (lf 3178765) (lf 7231799291609604079624) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2483134469) (lf 3162439) (lf 6789149493632830849036) (lf 2483134469)) (node (lf 10994736881380184383498) (lf 8456241192) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 13490495625) (lf 8634058113476532584506) (lf 13490495625) (lf 13490495625)) (node (lf 62129454227497) (lf 1103473178103300116) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 5570207763) (lf 3244399) (lf 7010483408616565243930) (lf 5570207763)) (node (lf 3691405347) (lf 9150422824656682041388) (lf 3691405347) (lf 3691405347)) (node (lf 6107619411) (lf 1053968763756265536) (lf 6107619411) (lf 6107619411)) (node (lf 16040943847) (lf 1130507971080994852) (lf 16040943847) (lf 16040943847))) (node (node (lf 828750302433935496) (lf 7822194192156302082076) (lf 7453313359374526644262) (lf 828750302433935496)) (node (lf 66524816023593) (lf 981883680853590068) (lf 66524816023593) (lf 66524816023593)) (node (lf 121510733373595) (lf 963886876946251860) (lf 121510733373595) (lf 121510733373595)) (node (lf 16712016057) (lf 1130534360702631992) (lf 16712016057) (lf 16712016057))) (node (node (lf 2885984291) (lf 1026906485403975708) (lf 8781541999571487998020) (lf 2885984291)) (node (lf 14161600707) (lf 1035927976698970166) (lf 14161600707) (lf 14161600707)) (node (lf 15772442787) (lf 9150666050922397696102) (lf 15772442787) (lf 15772442787)) (node (lf 3277079) (lf 6789149491433807593480) (lf 3277079) (lf 3277079)))) (node (node (node (lf 319495) (lf 3490125) (lf 7231979437793722482700) (lf 319495)) (node (lf 1351106279510409228) (lf 1008922871206674472) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 128656552321218) (lf 918844280247222336) (lf 128656552321218) (lf 128656552321218)) (node (lf 132506789388489) (lf 1130488178931875862) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 46732801187861) (lf 3187075) (lf 7305703374689027883040) (lf 46732801187861)) (node (lf 1387139475112755220) (lf 900814491930394668) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 14295916741) (lf 954873080621727816) (lf 14295916741) (lf 14295916741)) (node (lf 974931) (lf 1130512369261789222) (lf 974931) (lf 974931))) (node (node (lf 981886983818403986) (lf 8486322014807327686684) (lf 7305739408983605051434) (lf 981886983818403986)) (node (lf 103916399583387) (lf 8412670159695316156468) (lf 103916399583387) (lf 103916399583387)) (node (lf 15101304989) (lf 1117009264277127252) (lf 15101304989) (lf 15101304989)) (node (lf 8523735103) (lf 1130514570432561222) (lf 8523735103) (lf 8523735103))) (node (node (lf 125905692565667) (lf 1053936877918584872) (lf 125905692565667) (lf 125905692565667)) (node (lf 125907571875973) (lf 954863185017077814) (lf 125907571875973) (lf 125907571875973)) (node (lf 9003074085041039229092) (lf 1130493675550572552) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3277089) (lf 828737103596027912) (lf 3277089) (lf 3277089)))) (node (node (node (lf 42334217805837) (lf 3424599) (lf 7231862348601457147924) (lf 42334217805837)) (node (lf 8707709974640019669132) (lf 1117015860944044072) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 121509793800333) (lf 1117004865827602496) (lf 121509793800333) (lf 121509793800333)) (node (lf 129207851638955) (lf 1130525562327777302) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 7822230220957683957892) (lf 98960341893131) (lf 7010510435711887654948) (lf 7822230220957683957892)) (node (lf 34638307680279) (lf 8855419034664868462636) (lf 34638307680279) (lf 34638307680279)) (node (lf 16577650887) (lf 9150620998433449492552) (lf 16577650887) (lf 16577650887)) (node (lf 2056403) (lf 134701583564842) (lf 2056403) (lf 2056403))) (node (node (lf 103914386186381) (lf 1008892084880932892) (lf 8781695110963702595632) (lf 103914386186381)) (node (lf 35738356244535) (lf 9150593965840568942644) (lf 35738356244535) (lf 35738356244535)) (node (lf 105785658228184424664121374) (lf 1026940570264436826) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3195139) (lf 138004682096720) (lf 3195139) (lf 3195139))) (node (node (lf 10847144904496058220550) (lf 1116991671687872552) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 56630687883331) (lf 1035927978309894198) (lf 56630687883331) (lf 56630687883331)) (node (lf 128108608643271) (lf 137997836746760) (lf 128108608643271) (lf 128108608643271)) (node (lf 3375405) (lf 8781695088973470040072) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1335429) (lf 3473723) (lf 6789095450437302304780) (lf 1335429)) (node (lf 31338833158153) (lf 102263037575208) (lf 31338833158153) (lf 31338833158153)) (node (lf 44535120437257) (lf 8855337977568157040698) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129454243941) (lf 1103490769752735756) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 3288473613) (lf 3408231) (lf 7231952421693516349462) (lf 3288473613)) (node (lf 62125695639569) (lf 9150395803058917769260) (lf 62125695639569) (lf 62125695639569)) (node (lf 62127843418185) (lf 119855223881792) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856929871) (lf 1130507970812559392) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 12416376969) (lf 136347898544139) (lf 8191246171619522560036) (lf 12416376969)) (node (lf 9076653869361651826838) (lf 8043600170231632674868) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2040021) (lf 8634103159368411021388) (lf 2040021) (lf 2040021)) (node (lf 7986667575) (lf 1103486374658949176) (lf 7986667575) (lf 7986667575))) (node (node (lf 4228112407) (lf 9150548916650155622428) (lf 1044936275599687736) (lf 4228112407)) (node (lf 4362477601) (lf 8486340043499488362550) (lf 4362477601) (lf 4362477601)) (node (lf 6778806339) (lf 9150666047623862812768) (lf 6778806339) (lf 6778806339)) (node (lf 3326221) (lf 5903651732698609958920) (lf 3326221) (lf 3326221)))) (node (node (node (lf 9463472261) (lf 3342663) (lf 6789167508031340363788) (lf 9463472261)) (node (lf 129204227498147) (lf 1026930672914726952) (lf 129204227498147) (lf 129204227498147)) (node (lf 1663051) (lf 1008908579568877626) (lf 1663051) (lf 1663051)) (node (lf 66528037642313) (lf 1130500273425743892) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 5570256915) (lf 3482023) (lf 7010591495007622332442) (lf 5570256915)) (node (lf 12148170899) (lf 954857684640202796) (lf 12148170899) (lf 12148170899)) (node (lf 14295916691) (lf 1080992560946430016) (lf 14295916691) (lf 14295916691)) (node (lf 62129856913457) (lf 134701180911652) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 85231410240267290920763402) (lf 810733699129049116) (lf 8781478932684030279718) (lf 85231410240267290920763402)) (node (lf 16711622837) (lf 1053941275965259828) (lf 16711622837) (lf 16711622837)) (node (lf 120410684874907) (lf 8412724220483030745172) (lf 120410684874907) (lf 120410684874907)) (node (lf 2056379) (lf 138001460625470) (lf 2056379) (lf 2056379))) (node (node (lf 12013838499) (lf 1035913684658733084) (lf 8191264204709729747014) (lf 12013838499)) (node (lf 1613893) (lf 100064014368822) (lf 1613893) (lf 1613893)) (node (lf 1603338648727339076) (lf 1080992561886003306) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3195163) (lf 8560036922513145774088) (lf 3195163) (lf 3195163)))) (node (node (node (lf 9740061023700435124228) (lf 3244369) (lf 8560181039900245147660) (lf 9740061023700435124228)) (node (lf 95119232770189) (lf 1008923970718318632) (lf 95119232770189) (lf 95119232770189)) (node (lf 1679437) (lf 1026930672914726976) (lf 1679437) (lf 1679437)) (node (lf 1080992019110461640) (lf 1130496975025029142) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 12147925139) (lf 3383707) (lf 7305739403486046912544) (lf 12147925139)) (node (lf 103916265447589) (lf 8412634126500250615852) (lf 103916265447589) (lf 103916265447589)) (node (lf 1761367) (lf 8265123239698251857992) (lf 1761367) (lf 1761367)) (node (lf 679987) (lf 1130525563401519142) (lf 679987) (lf 679987))) (node (node (lf 18143888236557) (lf 819740902544556060) (lf 7010591507102250238000) (lf 18143888236557)) (node (lf 9224227824150620029082) (lf 8265105214304626065460) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1826911) (lf 8855446079352376918102) (lf 1826911) (lf 1826911)) (node (lf 1040505) (lf 1130525565549002822) (lf 1040505) (lf 1040505))) (node (node (lf 125905692565637) (lf 819754091852234792) (lf 125905692565637) (lf 125905692565637)) (node (lf 8412670172896167502018) (lf 963870384271835190) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1892455) (lf 1130496974085505032) (lf 1892455) (lf 1892455)) (node (lf 3227943) (lf 7231979435594699227144) (lf 3227943) (lf 3227943)))) (node (node (node (lf 95118293049477) (lf 3391835) (lf 7010555462912068419604) (lf 95118293049477)) (node (lf 1564849) (lf 1117018059967332392) (lf 1564849) (lf 1564849)) (node (lf 1062962225558880396) (lf 1026937269984591936) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 9224435015574619766954) (lf 1130494776270176282) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 10256777031044682629126) (lf 1008908577555300363) (lf 7231889378995314442276) (lf 10256777031044682629126)) (node (lf 93696104703966975552176150) (lf 8855446056262632734764) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 122609976533143) (lf 1080973870188331080) (lf 122609976533143) (lf 122609976533143)) (node (lf 1728691) (lf 1130534359763107882) (lf 1728691) (lf 1728691))) (node (node (lf 121506840682637) (lf 1080949679992602652) (lf 8560145035292481929272) (lf 121506840682637)) (node (lf 69823216705591) (lf 8855473082258443518004) (lf 69823216705591) (lf 69823216705591)) (node (lf 123160269373654) (lf 1035947769519194202) (lf 123160269373654) (lf 123160269373654)) (node (lf 3260675) (lf 1130534363923857512) (lf 3260675) (lf 3260675))) (node (node (lf 127005875298467) (lf 918834384642424872) (lf 127005875298467) (lf 127005875298467)) (node (lf 98531217821735768159698950) (lf 1080963974583681078) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407277777063) (lf 1130531058946473992) (lf 131407277777063) (lf 131407277777063)) (node (lf 3178801) (lf 6051198665889813790732) (lf 3178801) (lf 3178801)))))) (node (node (node (node (node (lf 548869) (lf 3375413) (lf 7010429357724455305228) (lf 548869)) (node (lf 22542605918217) (lf 1026920777309929512) (lf 22542605918217) (lf 22542605918217)) (node (lf 1035945575462789314) (lf 963872580610555962) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 127008828350631) (lf 1130485979237498892) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 112160656171140) (lf 3277151) (lf 7231979442191768993812) (lf 112160656171140)) (node (lf 1564839) (lf 1080992560946429992) (lf 1564839) (lf 1564839)) (node (lf 5436465223) (lf 116556688949312) (lf 5436465223) (lf 5436465223)) (node (lf 15906726061) (lf 1130511268944838682) (lf 15906726061) (lf 15906726061))) (node (node (lf 14429642899) (lf 128649974513671) (lf 7010591500505180471332) (lf 14429642899)) (node (lf 101717107859607) (lf 8634112148975479734316) (lf 101717107859607) (lf 101717107859607)) (node (lf 1761493) (lf 954875279644983372) (lf 1761493) (lf 1761493)) (node (lf 2007221) (lf 1130511270421233712) (lf 2007221) (lf 2007221))) (node (node (lf 8117414157133615939732) (lf 9150485866255372320796) (lf 8191237175415384080440) (lf 8117414157133615939732)) (node (lf 11732696719070832541726) (lf 9150666023434607001652) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 1843297) (lf 1080983765792981082) (lf 1843297) (lf 1843297)) (node (lf 3383707) (lf 7305541231908302716936) (lf 3383707) (lf 3383707)))) (node (node (node (lf 106663500726404) (lf 3244351) (lf 6789122472035066576908) (lf 106663500726404)) (node (lf 57727649128457) (lf 119852807749672) (lf 57727649128457) (lf 57727649128457)) (node (lf 13490512069) (lf 918836587021303866) (lf 13490512069) (lf 13490512069)) (node (lf 62129454243913) (lf 1103509461450686476) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 3288604689) (lf 3359083) (lf 882787995705966614) (lf 3288604689)) (node (lf 16174686381) (lf 8412535047308448284716) (lf 16174686381) (lf 16174686381)) (node (lf 101553901283135817486237712) (lf 1117015860944044096) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 69826438291535) (lf 1103473179177041956) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 12416360585) (lf 1026906483658653724) (lf 6789167522324991524902) (lf 12416360585)) (node (lf 66524279136309) (lf 9150404814656219037748) (lf 66524279136309) (lf 66524279136309)) (node (lf 1117015867253227720) (lf 9150621000632472748108) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 16577781943) (lf 134702523088952) (lf 16577781943) (lf 16577781943))) (node (node (lf 10625612834976808796176) (lf 8412724189696705167388) (lf 882809985938522174) (lf 10625612834976808796176)) (node (lf 6644342851) (lf 900819985864589366) (lf 6644342851) (lf 6644342851)) (node (lf 15772459235) (lf 1035953267077333092) (lf 15772459235) (lf 15772459235)) (node (lf 3293455) (lf 6125057697579801018376) (lf 3293455) (lf 3293455)))) (node (node (node (lf 11074117765) (lf 3195211) (lf 7305703363693911605260) (lf 11074117765)) (node (lf 1417261) (lf 954875276826345512) (lf 1417261) (lf 1417261)) (node (lf 99740291179273090748661770) (lf 1035930177333149754) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 132506789404901) (lf 1130514567077117972) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 10403111059) (lf 3252619) (lf 8560117997202043240474) (lf 10403111059)) (node (lf 12550824083) (lf 1035922479140831276) (lf 12550824083) (lf 12550824083)) (node (lf 14698569875) (lf 136347898544192) (lf 14698569875) (lf 14698569875)) (node (lf 132507057856689) (lf 1103478676869480486) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 102814874558611) (lf 810733703289798684) (lf 8191246172719034187814) (lf 102814874558611)) (node (lf 1414164371814629418) (lf 8265042163909842763828) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 9224371956382669815962) (lf 9150611997831264501844) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2007261) (lf 1130512371275055172) (lf 2007261) (lf 2007261))) (node (node (lf 1351717) (lf 1080949680932519964) (lf 1351717) (lf 1351717)) (node (lf 97926090784102505085681668) (lf 8043699250522946633782) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 128108474425541) (lf 1130484879457419272) (lf 128108474425541) (lf 128108474425541)) (node (lf 3391773) (lf 792708306576998408) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13422895236) (lf 3391829) (lf 7305604288900155785236) (lf 13422895236)) (node (lf 130304007577741) (lf 1053962166686400552) (lf 130304007577741) (lf 130304007577741)) (node (lf 1495239061920104516) (lf 954875276826345536) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 61030076604459) (lf 1103489670912180246) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 14295474325) (lf 94560953106443) (lf 7305793446681575456800) (lf 14295474325)) (node (lf 9002839869819446395028) (lf 918828890439909420) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12618104422856248672278) (lf 1008916276150272072) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2007251) (lf 1130504672948715562) (lf 2007251) (lf 2007251))) (node (node (lf 1279038238836817932) (lf 9150422815860589019164) (lf 7231979457584931782704) (lf 1279038238836817932)) (node (lf 12685107373) (lf 8855419039062914973748) (lf 12685107373) (lf 12685107373)) (node (lf 53332690001951) (lf 1035945570495938646) (lf 53332690001951) (lf 53332690001951)) (node (lf 991329) (lf 1130525565817438282) (lf 991329) (lf 991329))) (node (node (lf 1026919682161262724) (lf 963869282075574312) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8412670172896167501956) (lf 8486511180285328752694) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 56631493189671) (lf 1130507969201946632) (lf 56631493189671) (lf 56631493189671)) (node (lf 3522857) (lf 8191237149027105013768) (lf 3522857) (lf 3522857))))) (node (node (node (node (lf 286731) (lf 3506485) (lf 666609716033650700) (lf 286731)) (node (lf 57727649128487) (lf 102258876825640) (lf 57727649128487) (lf 57727649128487)) (node (lf 44535120453701) (lf 1035930175722225722) (lf 44535120453701) (lf 44535120453701)) (node (lf 9076870068535266394310) (lf 1130493675819008012) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 253969) (lf 3375461) (lf 6789095455934860443670) (lf 253969)) (node (lf 1450033) (lf 131949851967528) (lf 1450033) (lf 1450033)) (node (lf 6375989323) (lf 1080981565829988416) (lf 6375989323) (lf 6375989323)) (node (lf 15906676941) (lf 1130525562596212762) (lf 15906676941) (lf 15906676941))) (node (node (lf 10805764245) (lf 1053958868151468043) (lf 8191183121224739258404) (lf 10805764245)) (node (lf 105015642742935) (lf 8855491092258906521644) (lf 105015642742935) (lf 105015642742935)) (node (lf 16711868617) (lf 9150566957436944203852) (lf 16711868617) (lf 16711868617)) (node (lf 8121147479) (lf 134701986218032) (lf 8121147479) (lf 8121147479))) (node (node (lf 2214846491) (lf 918820094346887196) (lf 8191246182614638837816) (lf 2214846491)) (node (lf 35738356228129) (lf 7379535399074901999670) (lf 35738356228129) (lf 35738356228129)) (node (lf 15101321437) (lf 8855464099248444571744) (lf 15101321437) (lf 15101321437)) (node (lf 3260681) (lf 5903624711100845686792) (lf 3260681) (lf 3260681)))) (node (node (node (lf 2483101701) (lf 3547567) (lf 7010501415318493364236) (lf 2483101701)) (node (lf 58827831877675) (lf 128649974513704) (lf 58827831877675) (lf 58827831877675)) (node (lf 13490512009) (lf 963872583295090746) (lf 13490512009) (lf 13490512009)) (node (lf 57731273269289) (lf 1103469879568367636) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 1543675923) (lf 3506539) (lf 6051252716781923729434) (lf 1543675923)) (node (lf 3959857203) (lf 7527109346167288709164) (lf 3959857203) (lf 3959857203)) (node (lf 1728595) (lf 1080989262411497536) (lf 1728595) (lf 1728595)) (node (lf 132507192090855) (lf 1130500274499485732) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1319049) (lf 6641602571436743295004) (lf 7010591501604692099110) (lf 1319049)) (node (lf 35737953542185) (lf 918833285130879028) (lf 35737953542185) (lf 35737953542185)) (node (lf 1558297154224275482) (lf 1080976069211586636) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 8121032761) (lf 1103509464403476536) (lf 8121032761) (lf 8121032761))) (node (node (lf 15033704604) (lf 9150593952646429409308) (lf 8560181067388035842110) (lf 15033704604)) (node (lf 14161584323) (lf 981884780365217846) (lf 14161584323) (lf 14161584323)) (node (lf 15504007363) (lf 1080989263351119972) (lf 15504007363) (lf 15504007363)) (node (lf 3162391) (lf 8560027915313891016712) (lf 3162391) (lf 3162391)))) (node (node (node (lf 13221798021) (lf 3375437) (lf 7453313345080875483148) (lf 13221798021)) (node (lf 26941055082509) (lf 1117004865827602472) (lf 26941055082509) (lf 26941055082509)) (node (lf 129206375243971) (lf 9150666026733141884986) (lf 129206375243971) (lf 129206375243971)) (node (lf 132506789404873) (lf 1130525562193559572) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 14161240211) (lf 3473785) (lf 6789149504627947126816) (lf 14161240211)) (node (lf 1387139475112869908) (lf 8486403088396713525292) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 186922681647124) (lf 918844283602698312) (lf 186922681647124) (lf 186922681647124)) (node (lf 132507124957360) (lf 1130507971215212582) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 102265051635858) (lf 7896026204447548293148) (lf 6789194546121779052586) (lf 102265051635858)) (node (lf 105016045559963) (lf 9150503893848021368884) (lf 105016045559963) (lf 105016045559963)) (node (lf 14832853149) (lf 9150639019429028773972) (lf 14832853149) (lf 14832853149)) (node (lf 1810621) (lf 1103509465208782916) (lf 1810621) (lf 1810621))) (node (node (lf 55528894308389) (lf 900814488306286632) (lf 55528894308389) (lf 55528894308389)) (node (lf 125907840311491) (lf 918834387998048310) (lf 125907840311491) (lf 125907840311491)) (node (lf 128108474179749) (lf 1103469878763061256) (lf 128108474179749) (lf 128108474179749)) (node (lf 3178785) (lf 7231952413996934955016) (lf 3178785) (lf 3178785)))) (node (node (node (lf 614411) (lf 3539285) (lf 7010483405318030360596) (lf 614411)) (node (lf 8707709976289488486564) (lf 1026943867054456872) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 112713566560397) (lf 1026932871938015296) (lf 112713566560397) (lf 112713566560397)) (node (lf 1630363545428901930) (lf 134700241387542) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 117108525670533) (lf 131948911853579) (lf 8781541979780278698016) (lf 117108525670533)) (node (lf 34638441930791) (lf 963864886713696300) (lf 34638441930791) (lf 34638441930791)) (node (lf 14967038151) (lf 9150611991234194735176) (lf 14967038151) (lf 14967038151)) (node (lf 2023635) (lf 1103490771766001706) (lf 2023635) (lf 2023635))) (node (node (lf 86322065875085) (lf 954848888547180572) (lf 882802289357127728) (lf 86322065875085)) (node (lf 12684992669) (lf 8486511179185817124916) (lf 12684992669) (lf 12684992669)) (node (lf 69825364451359) (lf 1117010363788755030) (lf 69825364451359) (lf 69825364451359)) (node (lf 794689) (lf 134705073340496) (lf 794689) (lf 794689))) (node (node (lf 30239321546787) (lf 1035926877187244072) (lf 30239321546787) (lf 30239321546787)) (node (lf 47834058006599) (lf 1026920779055136822) (lf 47834058006599) (lf 47834058006599)) (node (lf 108203214782563847118798886) (lf 1103492968507588616) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3260715) (lf 8560181037701221892104) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 548899) (lf 3359035) (lf 7231799293808627335180) (lf 548899)) (node (lf 31339370061861) (lf 1053944574500093992) (lf 31339370061861) (lf 31339370061861)) (node (lf 44535120453641) (lf 102263037624378) (lf 44535120453641) (lf 44535120453641)) (node (lf 9076870068535266164902) (lf 1103483073171226636) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9961593097067841011718) (lf 3506533) (lf 6789140491931134230550) (lf 9961593097067841011718)) (node (lf 62126769446957) (lf 7822230229749414133804) (lf 62126769446957) (lf 62126769446957)) (node (lf 7449862223) (lf 1053962166686400576) (lf 7449862223) (lf 7449862223)) (node (lf 1957999) (lf 1130496975696117792) (lf 1957999) (lf 1957999))) (node (node (lf 10805764233) (lf 123153758814219) (lf 7453367401470543560740) (lf 10805764233)) (node (lf 9076653869361651925158) (lf 1080958477025542188) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1843413) (lf 8634085144969901506636) (lf 1843413) (lf 1843413)) (node (lf 8523800631) (lf 1103509463866605616) (lf 8523800631) (lf 8523800631))) (node (node (lf 2080595991) (lf 9150539909450900865052) (lf 8560199078488010473528) (lf 2080595991)) (node (lf 4362592289) (lf 8043618185729653817398) (lf 4362592289) (lf 4362592289)) (node (lf 1859683) (lf 1035951068054077536) (lf 1859683) (lf 1859683)) (node (lf 3195149) (lf 7305586267904576503816) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4630618117) (lf 3227975) (lf 7010510422517748121612) (lf 4630618117)) (node (lf 10994736881380117200906) (lf 918844280247222312) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 128106595131529) (lf 8855419042361449857082) (lf 128106595131529) (lf 128106595131529)) (node (lf 66527500738633) (lf 1130494775867523092) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1812127763) (lf 3285391) (lf 7305631313796454940698) (lf 1812127763)) (node (lf 12282405043) (lf 837764097147093036) (lf 12282405043) (lf 12282405043)) (node (lf 5839151123) (lf 1080990361923141696) (lf 5839151123) (lf 5839151123)) (node (lf 131957436268774) (lf 1103489671851704356) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 1269787) (lf 8412490002516081475612) (lf 828753596270444582) (lf 1269787)) (node (lf 12416639157) (lf 1008905279020466228) (lf 12416639157) (lf 12416639157)) (node (lf 122610245066955) (lf 8855419056655101018196) (lf 122610245066955) (lf 122610245066955)) (node (lf 1121531563521933496) (lf 1130511271360757822) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 2886000675) (lf 8634112140179386712092) (lf 999906875724660804) (lf 2886000675)) (node (lf 15235342531) (lf 1053942375476887606) (lf 15235342531) (lf 15235342531)) (node (lf 1876069) (lf 1080990362862747750) (lf 1876069) (lf 1876069)) (node (lf 3293463) (lf 7231871349203642138632) (lf 3293463) (lf 3293463)))) (node (node (node (lf 581639) (lf 3539277) (lf 7305766414088694906892) (lf 581639)) (node (lf 97318390292645) (lf 1026937269984591912) (lf 97318390292645) (lf 97318390292645)) (node (lf 128657491853515) (lf 954873077803057216) (lf 128657491853515) (lf 128657491853515)) (node (lf 136904835899593) (lf 1130491477466808342) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 10182836931262867980292) (lf 3219847) (lf 792721500716531744) (lf 10182836931262867980292)) (node (lf 101716973740197) (lf 7822338316140471222316) (lf 101716973740197) (lf 101716973740197)) (node (lf 117112149942421) (lf 8043744296414825070664) (lf 117112149942421) (lf 117112149942421)) (node (lf 974899) (lf 1130514568285077542) (lf 974899) (lf 974899))) (node (node (lf 119859250946194) (lf 8633895967397272535068) (lf 8560118005998136262698) (lf 119859250946194)) (node (lf 105015911276699) (lf 8634031088580233429044) (lf 105015911276699) (lf 105015911276699)) (node (lf 14832804045) (lf 9150566962934502342742) (lf 14832804045) (lf 14832804045)) (node (lf 8523604031) (lf 134703462613062) (lf 8523604031) (lf 8523604031))) (node (node (lf 125906229436579) (lf 1080958476085461032) (lf 125906229436579) (lf 125906229436579)) (node (lf 125908377247941) (lf 8265105215404137693238) (lf 125908377247941) (lf 125908377247941)) (node (lf 9003056068993060733092) (lf 1103473177297993736) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3293473) (lf 8191183105831576469512) (lf 3293473) (lf 3293473)))) (node (node (node (lf 80999653353768227677749252) (lf 3473751) (lf 738671708118220820) (lf 80999653353768227677749252)) (node (lf 8707709976289488437388) (lf 123153758814248) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130305886822541) (lf 112158642372672) (lf 130305886822541) (lf 130305886822541)) (node (lf 9224444023324234498250) (lf 1130534358420930582) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 1237015) (lf 1026919677798285323) (lf 7305658340891777351716) (lf 1237015)) (node (lf 30239992635415) (lf 9150566939844758159404) (lf 30239992635415) (lf 30239992635415)) (node (lf 14430036119) (lf 1035937873914544200) (lf 14430036119) (lf 14430036119)) (node (lf 2056371) (lf 138000118448170) (lf 2056371) (lf 2056371))) (node (node (lf 121506572230797) (lf 1026906483658850332) (lf 7231979461982978293816) (lf 121506572230797)) (node (lf 35738356244511) (lf 1008905281033994292) (lf 35738356244511) (lf 35738356244511)) (node (lf 105785658228184424395685918) (lf 8634112174264247173210) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3219847) (lf 1130531064717836382) (lf 3219847) (lf 3219847))) (node (node (lf 10847144912192706764806) (lf 98964502642728) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 98530627489893313900199942) (lf 9150639002936354357302) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 128108608643239) (lf 1103503963624030216) (lf 128108608643239) (lf 128108608643239)) (node (lf 3440941) (lf 5534689831825006821388) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 1597573) (lf 3506491) (lf 7010456379322219577356) (lf 1597573)) (node (lf 57728185999397) (lf 109955995140136) (lf 57728185999397) (lf 57728185999397)) (node (lf 57729259970569) (lf 900822188511789114) (lf 57729259970569) (lf 57729259970569)) (node (lf 66527500755045) (lf 1130514566540247052) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 5435957261) (lf 3424615) (lf 828744800177422358) (lf 5435957261)) (node (lf 11215908654132547092496) (lf 810742499382820908) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 62128917192781) (lf 1026943867054456896) (lf 62128917192781) (lf 62128917192781)) (node (lf 69826572574823) (lf 1130514567882424352) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1237129) (lf 774704900767809564) (lf 8781541981979301953572) (lf 1237129)) (node (lf 9076653868811560468630) (lf 8264961099116549947444) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16711950537) (lf 8855464088253328293964) (lf 16711950537) (lf 16711950537)) (node (lf 16712130791) (lf 1130507972423172152) (lf 16712130791) (lf 16712130791))) (node (node (lf 6375596055) (lf 963856090620674076) (lf 1071957873766563896) (lf 6375596055)) (node (lf 1597507) (lf 8633913996089433210934) (lf 1597507) (lf 1597507)) (node (lf 7181492323) (lf 1080987064327864416) (lf 7181492323) (lf 7181492323)) (node (lf 3162383) (lf 6789095448238279049224) (lf 3162383) (lf 3162383)))) (node (node (node (lf 10000343173) (lf 3408201) (lf 7231889365801174908940) (lf 10000343173)) (node (lf 129205167038635) (lf 1035937872303685672) (lf 129205167038635) (lf 129205167038635)) (node (lf 58829979623499) (lf 1026922978078392378) (lf 58829979623499) (lf 58829979623499)) (node (lf 66528037642281) (lf 1103483073708097556) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 10134659219) (lf 3359091) (lf 7231952423892539605018) (lf 10134659219)) (node (lf 12550856883) (lf 963864884029161516) (lf 12550856883) (lf 12550856883)) (node (lf 14698602707) (lf 1117021358502264896) (lf 14698602707) (lf 14698602707)) (node (lf 7584210993) (lf 1103503965503078436) (lf 7584210993) (lf 7584210993))) (node (node (lf 85232590831888008332066826) (lf 7822230220953321111580) (lf 7305793449980110340134) (lf 85232590831888008332066826)) (node (lf 136351858475188) (lf 1080962874132135988) (lf 136351858475188) (lf 136351858475188)) (node (lf 9224371956933029675210) (lf 8855446078252865290324) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2056429) (lf 1130525565012131902) (lf 2056429) (lf 2056429))) (node (node (lf 15235063971) (lf 8855491083462813499420) (lf 8781560015069509140550) (lf 15235063971)) (node (lf 46734412161093) (lf 8265042165009354391606) (lf 46734412161093) (lf 46734412161093)) (node (lf 1603338648727339044) (lf 1117021358905032810) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3244315) (lf 6789167505832317108232) (lf 3244315) (lf 3244315)))) (node (node (node (lf 9740205138888510980100) (lf 3260753) (lf 6051225691885624573972) (lf 9740205138888510980100)) (node (lf 103915460059277) (lf 1026938369496236072) (lf 103915460059277) (lf 103915460059277)) (node (lf 44535388921925) (lf 1035937872303685696) (lf 44535388921925) (lf 44535388921925)) (node (lf 1117020816129425608) (lf 1130500273559961622) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 99516339626131) (lf 3408255) (lf 828750297735561248) (lf 99516339626131)) (node (lf 103916265447573) (lf 8486421102795223040044) (lf 103916265447573) (lf 103916265447573)) (node (lf 47834326425623) (lf 8634058121173113978952) (lf 47834326425623) (lf 47834326425623)) (node (lf 1666396739890462770) (lf 1103509463195516966) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 15944730714125) (lf 837755296893321244) (lf 7231952435987167510576) (lf 15944730714125)) (node (lf 9224227824150619963546) (lf 8634040095779488186420) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 53332690034775) (lf 1008923972731666518) (lf 53332690034775) (lf 53332690034775)) (node (lf 1040497) (lf 1103509465343000646) (lf 1040497) (lf 1040497))) (node (node (lf 125906229436549) (lf 98960341893160) (lf 125906229436549) (lf 125906229436549)) (node (lf 7822338331541218279556) (lf 8634058111277509328950) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 61029942616135) (lf 1103478674856214536) (lf 61029942616135) (lf 61029942616135)) (node (lf 3260711) (lf 7305766411889671651336) (lf 3260711) (lf 3260711)))) (node (node (node (lf 112710479093893) (lf 3440987) (lf 7305739396888977145876) (lf 112710479093893)) (node (lf 1958065) (lf 125352782102568) (lf 1958065) (lf 1958065)) (node (lf 1062970472097464460) (lf 1035944469373550656) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 9224444022773874507946) (lf 1130496975293464602) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 10256777044238822162438) (lf 1053944574500093963) (lf 6789194542823244169252) (lf 10256777044238822162438)) (node (lf 101717107957927) (lf 9150593961442522431532) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804116066455) (lf 1117002667207360584) (lf 135804116066455) (lf 135804116066455)) (node (lf 9224480056518695862450) (lf 1103483075587145776) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 103914386137229) (lf 1116978477548437532) (lf 8781505964177399201848) (lf 103914386137229)) (node (lf 69823216705567) (lf 9150620987438333214772) (lf 69823216705567) (lf 69823216705567)) (node (lf 123160269373654) (lf 8855491117547673960538) (lf 123160269373654) (lf 123160269373654)) (node (lf 3285391) (lf 5460866824533992112136) (lf 3285391) (lf 3285391))) (node (node (lf 15503646887) (lf 954863182198259752) (lf 15503646887) (lf 15503646887)) (node (lf 127008023060679) (lf 1116992771602710582) (lf 127008023060679) (lf 127008023060679)) (node (lf 135805324288199) (lf 1103512759717183496) (lf 135805324288199) (lf 135805324288199)) (node (lf 3211569) (lf 6124985642184786214924) (lf 3211569) (lf 3211569)))))))
set_option maxRecDepth 524288 in
private def p38961 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x172087c051021e01740168e52a51b1cf41c5925d1d4a04b414386f70dd6045c18d525da3d6002c1318f1b04ba3bf492e80a7050e3b8c0db928d1c024914176929102663cd2946c28725073b8c181c73d071647ac00582631e36083412e8efd036e0154053824705da07cc94187d91cee1dcc18187fd1e6a0e6414f526791aa1f628f5c00b15ff09f43c2489f91ae1ef23c2c7430e7e0a0c139400b85063bf457f827d1e361e141258e2904923b0c023808502da3a4c0ac878505063bf457f827d1e36092c71482491d86011c04281791ca6022403680b124ce002c73b8053032e227c07d87b10f661ddc3bd87bd0f4604fc04b91eb1eda49d62428f748017499c3c282831dfa2bfc13e8f1b049638a41248ec3008e0214044806d001647ac7b6852b1ef213cc39d8584a3d7117439d8739241e11bc7b18f531eea015c24383a1081e050c7bc85810b0a161c26e91eaa4bf235441a4143890e015c0cd80970f3e1e8c3b9877b10b220dc252855f07ed002e78d824b1c5205e472980b100da1cec39c800b1eda483c7b18f7500ae121c0a18f79033604fc903c097192f1ef4425c8d70f41050e39d924880173c6c1258e2902f2394c058845d00da1cfc39d87391eea1b34242800b24be3de4903884b0efe1f040a1822f1afe0a5c64b520780da1cec22283a91ec606b4903400b827e1ef43e087770efe1e84425809700161112933c27d24ce3c6a44fd2751e6a0bcc44f52898f9e06a257fcea5251205649428aff1d254a261418efd24ea4914944830f1dc606dc1768ea524ba3cd49469291252709f478d529180aa082c1cc81f3034e1f6446a87cea51f069c04b924b0f9d4a369448ea50e861d0404d80a11c52380401e925b010a4a2e0888186a51349d492286f70dd64a1e143831aa50b1cf439d8152a4fb1dcc3c4805ca4eb1cf41c582831dfa1e1413e8f1b04923b0c1258e29008e02141438ee3036e49d4176830324fa39da941c05503e61f643b9878901464974941800300b949f602381e10042491c7498197016e49f494181271c014a0e02a820d250303ec0f9927f8f6a22dc3ef527d9d2602dc0cb80550e861d047298187025a3804016820d014649ee07d805d24f31ebc93bc8d50f1149d619b9244a4e71f44935c8d70f551e1639e838b24d61e14143827d1dc63c6c10582031e6a3b0c938c33703c549be46e88bea4a302b405b9250a4db1e043f0526b93b61d8c4e648a991b222a2934c7e1012e1e043d3525b8e7a1cec92d526781563dd2924c1ad0b0107ae9248f7483c7078c00e81eaa4cb1cf4931c3030715497639e873b031e064492e5261836e07ca92fc73d0e76067c0cd925d9cee3a4c92dc0c702ad495e14f924f812e1ff4925c8d50f3d492639d873901560a7c3fe87730f3e025c2428487159d2c1e0548f7495ff05640ad815d1ca638a4576c04501092b4639d87390926123c567cf63241e3db24e7c9d90eba276a3c2c73d07161cfc37986e30f0a38045688067087210d42e947858f0a1bac37189cf06761cda4e7c7850e6a194c79a89cf13ae1d7c4ed49cf8422227e1438ee28f0b273c57a8b1924961cec4e78af515ee2c6439c8b1106e62b4c5838e012492191c585859f0e262b3c44f878511c21d6c3b0856b15fe14345764acf8c362b3c2f6524d8aba1652583cad100cd2bd63ae8adf8ed22b32568c73f0de61b8c02080430bb12b3e20b8f74939f1cfc37986e30ba6493c92b89cf0d922b424e7cf7d0dc61cfc37985d30dd61894567860f084e273a568c73b0e722b445878af507a60f349268ae2959f1cec39c8acf160e2bc41e983cd249a2b7a92bcf7d0e7e18f432186c913ad493e37986e30e7e17542e9804f249e495a92cc3011e69495e5698f7d1eea10840338e00a49f1cec57b873916220f4c1e6924ea4ab007c929c02503c149469238e92a493492458c524f95ca493622c843f1ed9492e32a92498ebe2c52923c73d0e76055a922c73d071548de91b8816a48707040e186fea483042418d480991b2202291ec707247948fe38c83f309c948f615b82e4a4770da4072923a90272374409523b8e020ae419e82e4a4731964364523791ba201a91ac4b3099d230e46186dea4671f24434c8cd10d121ee3a686cc8f0f1e1c43d852ca463220c446881ea45f2194916c8dd10f548ae29792298dbe21fc46688c2a44f1394912c86510e32374438480b919a202a911c4b50a5d4886342854d08a211e290fc71706f60bea4e7c63d0c7e273a90ec4b10999486e00d802307bd48660de81bb2411485e1ae92158506482227cc4fd09f20342909c3b308a54846277857ca41f0ecc22d520d8542482e3ec88d50ff90d8639e836706c1482639e8360a40f13f42be482391aa208a902c839240722dc3da5201880a17fe2fa85ff0dfd47fe1b282b905c547f60de81bf0dfd47ee39c845aa3f31b248fbc27f0da147d62a9847ea3e7154c24151f1959a0d9c60b51ef8e721cf462651ed886e019a8f5c3f7094a47a641a88d510b1479e06e81d3004d47966f8852b1bf1478e0ef81d7004d478634986f50dce477e2ad836f0ea147762ad8750a3b7232c448c8d91121476637a86e70d26475e2a98750a3ab10fc29848db91ba236a8e9c0cf02a147461598375068d473e2af91cd896a14b28e5c1f1065208aa8e4c49d094234628e3c3f30845) (ReplayFast.packedGroup 6 0x1cec92d86a7001607b414186f30dd61cfc39c87770cce47ac34d86a113aa483c30c86cd1611275674f81911cd91a9e04981230e761ce439e8af313aa2acc101813b0d4e1ffe096811d13a51a9e39e873915660c841b987430dc61bdc92380210036030435382e915361dce15793188d4f1cf40f083370715024e091809300aa0a0c39d87390e7a1a9c57989d5156608341079321027637746fe8dcd036e491c11980210036008c05680c10fda07948fd8dc7118e173c6f887791bd20e8c01c80188d4f048c00582830ee61ddc3ff86a693a74c3472a818f1cad1ffe005828302461dcc3bb866703da1cec37986eb24b6274c0cd818f1d4637442c284fd041a1ffa4e9c1ed0e761bcc37587391b9a3a2c106920f0fff18644e947779d2e063c0c88e7f24b639723b9c1230126023c005828324ca1a9c9468ddd041a1dca353c1ed00aa1cec37986eb0e72199c353820d13a6276c2ee86190d36483c90646a78e761ce46e58df1032e116c6e68023248d048e0058055050649948f592cb0ffe08343bb812d0246372c6ee8dc700da06dc05780fb0f6a22dc94b86a68eef1ffc106800b050649740998ddd25761dda087c10f0d4d239e07d80b7015e38b2353c0550f4a1f7c04b86a703f11ffe8f5800b03da015439d86f30dd61ce44e989d511ce186434d86a5241e4c1c99587ff014e04b43338e9ea62b025c42587ea8fd323543f451eb8e7a0e2c19d8adf95be2c62707d3151c1e384a3bdc4950922122c9898f648eef0154005806d012e1e8c3bd87dd0f421ddc3f581b70e7a08cc33392630bd247ac0fc53318e761ce4779920f1de149160db9244a65f231c3ee532d814602746e1532b81461ffc3338df093af1ce437986eb13b6274c4ea86110c9a1a6c4eb5321840608346ea5315849e092c75552918fa61e36463878ca4c71cec39c8df1241e37b2587c055041a4a42181c73d24c60a1c990931500161cfc39d87391cb60c0c0c881971d2a39f492392950506008c3c28e110d9a3b64762845b04961b0476b8667161d4c8603682831d894c5605393211d290c0e1438e5b262a014c00593250e7a0c0a994c6671dad4c9e76b920f1da94c962458ed8a647014c04b92ad02054c86051931f825a376298ac0ad016e4c5298ec73b09ba13842c28edca63702ac04b5319859a48dc1a4531791ba205a98ad2471cf94c4e39d8739241e3d62988c0a701463742987ccbf0eba33023ffc283014e028c74b812d1bb91dce1419247018238e4942815900aa1cf439c92950716384c176803300ee1e543cb87730eee1f643ff81f705421a6434f8b12a61b06440cb8e78a56f1fac95b82a09c1f0924707530b9dae17a47aa530991ae1e5a983d24f05414c1639d87391cfa3a2c2f4920f1d114c0e7ac92cd1ee149be36f926f111d4c0634f86991b054bfe0238084a5cf4b9c97552fd80da01540db92d304661f6c97dc8d70fd54aae95587dca5f3015496952f78d3635f297ac13b1885483676b8df125a6028c90652f3831e0574978c09700f24bbe3cf88d50f294bb604e824f05414bae01e8084a5d31cf439c8c470d363102973c7430e82045c94552e58e861d0401e803f03154b8e24884951ea94a7e41e8783812e1e0c3d447818fb21f843b987810f1220ec94f52e18ef64b7e3d18096a5bb025c3cf87a30ee61dec3c48837253f4a7c03052db87424b6604b83f90f464b5e4638836a5ab015402b8ed4a5a706dc0fa52d187520ff2967c31b07154b3639d92c6a5971cf48f552c9a52a3a62963c4fd0b094b1639d873909221254961cf0d241e3c2a58bc73916122c3c3508b16a583483c7ae52a980a64aa295fce89241e3a2a95ec05d000603ea951d2a3012d4a9695292bb891637d295cc797256f235c3ff52b580a603ea959d2ad012d4aa69548096a563231c3d952af8e72331465e86a1196d4ab63d992ab918e1e8a954c10f0f494a9e0528f10a54b4a5c6fa80970d824a8e3d382a310071e0440152a1832e066c73a529f800e0fe294ec6671cd94a6e035806d1cfd4a5e05580a31be94a4e74081971cbd4a3673f81971cb94a0e0bc8aeca50323543d7527780ba492e04b924b0f11497605380ab1d410c0e04b87a30ef61ecc181838a8f8322dc3e049d38e7227544ed86a113a5496601e8b078872019a005c00b25251dfe5838ea4821f1dfc3da80fa8017043c00587430e7e0a3c141826ea48b015439e80970f461dec1c587dd05da07ca8f5c2ed07150c0e17680fa821f0a1c087830302623a92181d24525063802087d2451c023b8c08783031d49043e8f5800b04c63c6c9228e010146097477e8ee3036e4a3439e838b1dc6015437b86eb05da0c6c0f9810f24a349dc3ec5245a3d6002c12e8efd1dc606dc946925902b24a14749925d1e6a491402a81171cee494417981972501491692c8159250a3a4c92e86f70dd63a94922815b06360444729528da4b205649428e9323d6002c1318f1b050e3b8c106820b1c023cd492ec12d024e3a940ad8e52a4b347ac00582631e364a34700924524ba083411192591dc549768f5925d1d4a4a54749924505da4a3470080510016097477e92970ee61ebc3ec92611dc60c3c73b92512533065c07d5297a48a47ac00582631e364a3470080a300a2497475286f70dd61e2402e810f005a394c0919286a52b05b49425291805a)) (q (ReplayFast.packedGroup 6 0x3ace9b0809684af3b9c12b8eb2a6f72364460c8c10dbd27e61bc89f8a6c71cec39e936306ea0dec61d53798e761cf45d78c9d06fa30229bbc051040e00bc02e537586860e029b9c78d1001492e9258062a6e30284106927a9d873bf412b8ec2a6df199c7b34e37805600b47088af31c6d2ace39d873915654db677482f11dcd4dae1c982a4a6d33cec1788f24a6cf104c1fc53658b1612aa93dc051257a22243f081f30026001493d52bd80a21e443db92bc95a3125c56852aba55607da9b1c73b0e7a2f8c1bc8b96a6c31e949afc8b710514d762478096a6b73c0c17c8e5ea66f4cdc608484b8032025c42587748fe322243f85359a6b23a4a12bc1bb04ad4d661a18efc9067231c419483d905a20f29abc8890f854bbe9778096a6ab011c12e9353837607829a7c7a1012d325e1a18097192e04f29a2c02d00a202840ad805f0f571eac06b53399dca0d0c78142578e721cf412b8244a5974a440d351eb80a2026403b805f1d5f1e343cc4b85816e03ea57fc3430461274e3b38ce691cf01b4118415382a6205c15189d311ce496c3a186f70dd61cfc94a8aff26ad2d7e39f86c891cf1d74473415393a61d740a94b13a48e03040c6415382a64d3c151925b102e4d1437b86eb16260c64759827d04463aba589c9d32672205a0a9c9d30546205c3a186e30e761bdc39c873d16264b2c0f08b8511ce054c0b582e506722d7a5c2c75d13a52c4e39d873d0036055a4e9c2a3102e1d0c371873b0dee1ce439e89d302a605ac5898b8505ca0ce48f54b138546274c94a87390e7a31349a7925b102e1bdc37582cb26aa2c4c9a8935926a60c629acc7430dee1bac39f83210ee60dcc9abc31f050209ec1395355a48e006c010929524b61bdc3758247261a07847078eaf04fa09ec18f534f85464d143a186e30e761bdc39c873d038e4d3c4e98153252a05ac1749351170a072c589534f8eba4d140e382a30e861b8c39d86f70e721cf44738153252a05ac174934f03964d44564cb130ec62b229a8c7430e7e09dc13c8274a69f1ce499ecb850ec62cf2473c9d3102e0a8c02c88e726730cec39c8b5f8ec632fa4e9c81705460164473833b0e7247aa473d25b0ffe04d240cc8d910310a8e1518e2d11ce04a46e648e7a68a0a8c71688e71d02088c0958e829287218c416879c91cf09f41518e2d102e1bdc375812b022a0c62151cb5f02620a8c74087430e82034c0c38b5f102e0cec4738123263239ec4a1827b16be4d1473e933d040e04746e6494385462d92473c73912f61da44e042a38e861d0406981871cf2205c5af833706424d1439c873d0546250c4bd896507261dcc7428203060239f2151c0d3024639e4053881716be0cdc17693450e7204840998e5513a6373402988e7043208343d78e7b1cfa2354023830103721ff474281e10726091c151925d8ebe33025afc0d3102e4d143a187410e723a0c5af832f066649740c38cbf12f6147406a8c80a633098c97f525d9d061bdc375812f0236373418c822316cb09f47404b5f81a61bdc3a186e305ca1ce45af8b830eba2e125afc73b0e722d945c285130a462d7c2bf856b1d1d1e0e3c18862a3df39d43ac8e7697b3006c01e818d02a9205e40b9337267d205e39c873d102e47bc3b18c10902f1ce440b8bb7102e1ce439e82b317b24d3c0e3838b26720c8492e93191679497699c8739067a497299cce850e861b8c39d86f70e7a3c7c99c935105c94d4e13e87430dc61bdc3ff9247252a0b94010801b0f0a0782181c3031d914d3e3a186e30dee4d3c174873b0e7a0e2c742935181ba03940aa534f97b2205c9a286e30de61cfc39c873d26720e2c59e8f1f1d6a0cfc0e78cad0baa194c3af8cbca6734d1439c832d064a2e0c291876116e121f646c887c97b3205c39c8cc0902f4d1437186f30e7e1ce439e838b17b23c7c99c82b30692205c46e88070ed24d3c19e8763170a0b340e381cf1b5617543298dbca69f1ce43b18dbea69b1dbc6cd53398e724ce29a5d2b10fd92f6639e838b0e761ce419a832917ee2fe45ef85130a462f642bf856b1e7d4d1639c934515154d263d38096a68f3a1492d8e64a68b1d8c517486791b2219a9a1c2af059d4cee1578348a66f1ce439e933b266e47ba99fc7390e7a4cfa9a0c6c118914cfe99d8c10a67b39f474286f70dd61ce439e8e55063e0be45cf933b8e724cec1ba837d19814cee39c8bf906f22eda99cc76317f136f63b68dbca66f0dec5cf53358e7e1b32999c7651b794cae15782cca61b1ce439e82452597008492352bb83620912946c0c102ad49763ae8cbea3d73304798c7691b7d2bce39d873d15e53aa639d873d005600b470c8e4515e703040b7815493af0acc1be83488f571eac46b878a81270a2c00582870126276c4eb8af2962f39fc3338e8a81270a3c145828700161bcc375873f0126082c112821704463aa47708dd90082019c3668b171db1024e14582870016024c7668203041a083c7598de51e62010414786f30dd61cfc03386cd1e522c5e21886c10c322c5a8f2ce7d04163a0a796d1e51b9938c6796820b1db915be09d856f1d1d2bce3ae89d89567124c24793269537086475447ff8182491a049c28f01260a2c18146a78256061a091c1230d4e38140ad8e088d4f05840ae8e2c824738c473c815f1c15024e1458093025a0a3c09180930ffe) (q (ReplayFast.packedGroup 6 0x3b460528f70942f3b747bc86f30dd61ce439e8f5d0c3215be2f48c4087074f0c0a18f791ece12441c18f3f05063be4333856f0d7f0a1c76e456f82860a0c77c806b026e1ce439e827d1e2a083454592450ade285a1c1d3c302863de41c18281271e3be21c1d3c302863de4248806b0332014404b87a111ae1fac76e83831df2199c1a181b7046d0e0e0a18edd27863de4248806b0332014413c8f15041a1afc04b879f11aa4f5a0a1d3c326c2050c76883831e8e02941438f3c9e8f050c9e193611da20e0c7a18ad1033601ac02880970f3e1e8c3d388d5118e222442c883711724a9c1438f0327523cf49e986c11e8e1aaa953c27b1da13d1e028873b0e72105c95386991e8d4a9e20b80510e761ce49b34f478956129c2af845d07ee0e7c22c4383833601ac1a1827b254e09ec5688051012e4b843cf87a30f4a1d6446a88c7116e216441b882907064e8439f873d0d9a3d1c78853a18e721cf4626873b241e2b44028873f0d9a314434c86c11e16105c9b3d3d107f60e7c2af93a108b14b865688051012e1e9445b88290f46231c41b879f11aa216439c873b241e1cfc39e8f631e363dd49e986cd07063d1e628829b14393b460a1936127863d1c9f193c326c2050c7a38f430e761ce422d83ad073e483c568819b00d6014404b879f0f4623544638789106e4d9c13e93e125c217a476483031da23b340188413044601829b3d3c31e8601449d48ecf26ce3cda7a3c73b0e72116c1d6839f08ae1174375920f0de61864568819b00d6014439e83431e8e025c05293131eea1d649be8c469e8f1bac379861903361ce439e87a5116e20a49ee8759070e311c62686991e8e28740f88ed8a7bb1e9445b88290f46231c41b86eb0de6186456880511dc63d8c7a993dd082615ac1fb53e38146029479e827d1e214f8679c8ed527b23c2a9e9c051082e4f4a9eec73d188e0e1c0f88a1ca7a71cec39c856b0ac20fdc252839f08ba11620a1c14327a60a041438ee8a7a74f0c0a18f4326c22b440cd806b0e761ce49f0828304f2116c9d48ecf1e060eb42f480a3041a4f4c79b4f4380163d0a0a1d3610e761ce422b845b08ba0e7c9ee828102854f769b0873b0e72116c012873d27c209e412293dd254f028c95353dda7861bac39c873b26c2483c379861908b60eb422b8ad1033601ac02880970f3e23543c493e30eb21d0439f87390e7a120c366808327ba04e46268c470d3231429eec73927b94f8e0288ee31ec63c6c7a9820d0062104c03053e1a6c21cec39c845b073e115c22e8143a74e050c77b53df805601ea9eec9c713861a644de53db82320c5a9e3cf6d0de61bac39e93daa6c34f0c2958ad1033601ac0288f65014a025c3d288b710524f1c77993611e760a1c13e8ed71e1a4f661069244a6c314ac7b28f6d0e7e1cf41a1875926c209ec9ec53618a564d847b653db8c324c2c62353c795a201ac0cd8f65014a014404b879f11aa1ff47b68283050209e479d8ed71e1a1b0410693c6a7b31b3478686c118a14f2e7b287410e7a165474f858b18794d861a1819b0eb20e1c2958ed726c20be41778e9f275e046479253c38e761ce49e193cb241e116c7ae83ad1e9a00c42098f7100d60144052848704fe0a241458f151dba3cfc106819927794f2e9e18f6700d6014439c8f71014a121413f828905160a1478a8edd1e7e3be410681b703324f2a9e4d3c90f3d4f5e3fe93c6a79b121402883a927994f4602893cd882e0fe2970c05109264b849e64e158146026470a53cd80a220dc3ee83f908263b4478381b7041a07d29e1c28b0a561cec39c93c327523cec79e845708b611741cf8142a7870a2413f852b033601ac028873b0e724f0c9e6920f08ae116c22e839f075a4f442ee86b70d723d1c76c8f111eb23d2c10680a3092600c420993bda77a025a7a3c19b00d6014405284890286025c7a3879f083a23549eac859094d4f460cd806b27a23b647888f591e960834051849327a7104c96e53d1833601ac02880a50912050c76a8f0b036e4f3e1068ee6a79b014439c8f651e1a3b5c0528489036e08349e5c0971dce1e7c2ee93c991aa1adc3fe86b9278f0e5415253c3850a14ac9e153859c3e09cc1259384a78b000c02f53c3a66214ac39d8739277e115c22d845d073e050c9e0c2851ded050e03580a5082e050a9dfc2851de54ef63d1878d00c14eee26e80fca7730a0477b53b79ef2138473b53b39cee4ecc7a153b58ede32729d9c0b7068605129d8c00700bd4dbe3ac936e8f531ea404b538f86861ce439e938ea75f39d42958e6ca75b3de42958acea75739dc2488e6c959f1cec39c8acea7531cec39c8f391e7e483c2958f3aa74f4cc42958ef8a74b138407e51efa5361cec39e93a51876051405b91eea74b4d641a18e5d1df21d642708578a747117422b53a188ba12929cfc05101f94e760a98b17962e3a4a9cdc66708954e6639d87590a5626929cbce870062104c02f539589ba4e4e05b80fca7231e3442e538f8cce1d54626538d8686005400b8145088608da9c5c22708324b7602892dca713483c7b352e3a5c63d8c2468f6ca70f1e7c04b538587260d0c5565383a53639fc0db8ee6a57f1cec39c848f09264afa9c0cf190bf63c2a9bfc34318614b069608f66a6cf17a49b3537d8bd23b629b0c75906860e5c1c152698cce30d2773d26903e9) (ReplayFast.packedGroup 6 0x49942bc8257033201ac028827f012e1e8c46388371eea4df439d858509ba15741c193808af3095c76c819900d6014412b827f012e050c39d87390e7a15e49078f751e960d0c61a936f187520d60ae93988af3050c39d86f30dd61cf430c93e70af217a46198d7d06861d6460d457982861cec39e8f791c620d0c3ab8c3a84af3cdc2bc8ecf04ae050c03580510e7616142c0827f09ba161c7a193d30e761bcc375873907d2105c1fa85e90c3220d46be8d7711aa1a6c42c84aaa3df235c42345798af23cde243848b090a09fc567457984ae1cec2c284ef0e76161426e827f00d6066402880970f46231c41b83f51daa0e0c2798e6a87eb014420b93d684af050c03580510e761ce41fa844b04ae3cfc7678f390336483c79d827f1e86025c3cf87a10f46235446b88c70f121ef442387b327c60e7c00a8f37081a100c26e84f701fa3992225c73b0e72122424292c084af0fd40a1873b0e7a09fc9f382571dba3b8c3ac8c3b06864f7212bc7390e76483c035819900a2025c3d088d7108e050c39e844b04ae15e41a18c3b27b6066403581430f42235c3de937f02364eca2bcc7a5116e221c3d088d7108e06640a1806b23de38c212bc40d00d6066402880970f4a22dc44387a3118e1f743d088d70f7a050c1cf8015002e101420181450bba13741a181f91dce0e0c71882ef040e15e412b81211ce9112e3d088d70f7a1e7c46a87890332050c035805108964fa41a193c5a78a05129edd39b27b54fa639d87a111ae211c0a1806b1c62306c3ac8ce304f24cc4222842708be3bb29f3c73b0e7a3d747b1875918760d0c13c8ef0a7cb014404b879f11aa1e2403080051dcd4f8e9cd93e184f23ba279bc7390e76483c79d814300d601443a0873f073e001c00a83a300c204fc79b8215040e05647a08eb50852173c027931908fe0f829edc7591ecd47be60d87590aea126c22282792661306e13c8ef88af31d642bc444b8f3e23543c492dc87eb050c03580510e761bcc375873907d2121c20b827f0c320fd479f8ecf1e86066c2f480971afa35dc3cf87a30d3623544638859106e12ac2b293d687eb09fc20b8487028601ac09b80510e761bdc37587390332025c3d087a30f4a235c46388b70f7a20dc44393d709ba112c1fa845b004609e48f793db02190fd63d188c7106e1e8446b88470dd60fa43798619090e050c03583f527a2306c98585e927364f7613c8ec498371e8c4638837090e050c37583e90de618641fa93d10f42235c423841700d61cec39e8f6d1dc638c422285e30686117c7be8c1b08663d4a1fac73b07520fd47b38f6d0eb235f2225c487082e09fc3d188c7106e1e8446b88470f3e235442c878902861cec39c937f0896115c22d845d073e129c98093d08897105c24383e9028601ac96e93d1261617a42258edd1d2a1a649b2537f8e8216540a1873b0e7a3de47528e310b164dfa9ebc3e907ee0fec1cf83a923f64c2c7b653c380a24f0a543c73f0d9a1bcc37587391daa3c2c30c820d0d822a1a9e9cf39259a399405b8197255b025c95680fca787017c00383f6a77f105c243805105160a147748ecf1e0606dc10693bf07ee0e7c1d491fb1e754efe39c88351076235444488590fc212ac0fa86b90bba1ada0a1c73b02864ec62c093a18a1a16128f4c5dd23d14df624a83e90e76161426e805126fa0e7c1d491fb26164b841fd51fb8e7647ea9bec4950e76161426e805126fa0ff28f4c3fb23d212aa543ca81150e1a845474c438e7a4ba46214f4b84f23bda3ecc48b05122b3a089c73b0e72116c1d6839f04fe01ac0288ed91e223d2c0db820d0062104c030878911aa1dc43ec801924c202c405b82ef1c9639c40898f28a72b1074252538b872630429c0d3031ce14d9e02885dd1dce083410a9380870706640358382a6c313bc7b152e1882e3d9296ec05127614a9e2c384aaa54310f4998927b890e3bda932c0510e763b549668e5b272a1612080c05126b6040472f52458752014404b87a3118e20dc39d85e91d860ff27bbc73b1e8f13bc2c24ec389ba1612718c79f11aa1e2477e82811dc64ddc76146bf8512066413f86bf1c624b341428ec51dca3974768c20d1d830be493d4e319c623d542428f589c6312342438f648d7f06640358051012e1e8c46388370d7e285439d858509ba066403592cd050a3b141c18e5c942b0a1477846bf8e76161426e8051277e0ea41fb841727810e0e05b82f92645050e39d86f30dd61ce439e93c302863de41c1920f1eba4a9c7688ec11e7e1afc950813b04fa499478a82871c623b7430c85e914291afe7bc86bf092a01ac02881b704fa17a49228ee69d833b44035819906863de47a387390e76483c7ae849500a2025c3cf87a311aa231c3c4883725c24d8478a8ec11ee23d3639f87390e7a1b043668c510d423122760c051012e1e8c46388370f42235c3f592dd07f24e2c10c801707423ddc76082311e9a06e42e7804f048e07929b0c7390e76483c7a38f791eba125402880970f3e23543c487a3118e20dc13d92e19ef23d7424a80511dba17a49d883f8a54f4f0c0a18f790e721cec1c1920f1eba12540358ef905023b742f492e105063cfc0cc92a6a5c3050c77c80a304f23c52953c2811dba3d1c39c873b241e3d7413c92dd248b083478a4f478e721cec9078f5d082e3dc21c1c1430706)))) (q (q (ReplayFast.packedGroup 6 0x1124181806302861cec39e8ed9017a3cf2224c06327810c0e03182571e21018e12b81430e761bdc37587390e7a018c243848b090a112c56787d9051602ec224920f259a3cec76b83030d7d11262458487090a2b3c0a1873b0e7a3b5479c8f55041a0a149bf92a086070c7c736834305f22e5a05ec20d26fd02ee39d87392585018e12b81430e761cfc05d86cd017a0a1c00580630d8229a4080c223041a0c0c766406380c6095c05d80bd050e002c543873f0d9a01ac09b80511d92040404b819b25264b3478a41018f42235c423810105063b92080c7390e76483c786814300d6199c9cd844914ce35fc1d18215093a3c1c78c842919bd02f612b873f01761b34031814300d6014439d873d020202f41408eb50332025c3d188c70f6619a436087a7186e49a41a1936f0b0919a605d80bd050201ac028814300c6095c39f86cd02023ad40cc80970f42235c42387eb0f7a1e7c46a8789026e1cec39e88c0817b040412b873f01761b3403181430e7619a450a8199032e02f479b4a158176040412b873f0d9a018c0a1806b00a21ce439e8a151e863b3c75a86c127b608342ee93071dce3bb612392ba942b02ec0358051012e1e8c46387b30f3e23543fe810104ae1cfc366806302861cec39e8a150d821e9c6c38c3706f20a9410692651db9285605d806b00a2025c3cf88d50f12050c03182570e7e1b340808669159e3b8c1068a1500c2103420e8f530756100c26e84f7070639da50ac06b00a2025c3d088d7108e1ef40a18029000e000c002802b088a04fc50a8e2908ba0564123808c9d6b1cec39c8f431e723ba4360920f27ad23065678efd26b24e3446093d2942b01ac02880970f46231c3ee8143041a495c0f982ed26c5230661b849d08891e9e39d86c10eb2361a334c6f30dd63d8c30c93da8203095c39f80bb0d9a018c0a1806b00a21cec39c8f031e163c6c9d98199241e0a0478680971d921e8c46387b302023c543ac86690f4d040639d858509fa137408047a7833201ac02880970f4e222445c87a5116e221c3d088d7108e1e7c46a878902861d642ba86ad0942127c96e84448cd3360c34c8d8681770a2c14480630e7602ec0cc81971e6e3ce405ed2c71cc902ee031866904ae050c03580510e761ce405d8f391d9e483c142820d1e763ba404b81b70f424d9c46b86b70f7a211c35c9307048e092c1248e191d6a011c044808508ba0564224822f028102ee031869704ae050c03580510e761cfc39c873d012e1e8446b87bd11821b4430d8a15068630d461d8145002602f405d8eed1866167c38993278bda4bde9bd889c9ddb17ec9b38ed4942b095c39f88c10da2018c33482851de24f742fd840d083a10141d58eec918301ac02880630cd2025c3d088d7108e1fac3de879f11aa1e2412b81430e761ce439e86b711820d0c9e98145186e0054009849d26ce111499348c180c619a439c86b7050a28549ee85fb08423bea334c69704ae050c03580510e761cfc39c873d1e063c2c0cc920f050a3c341448ee526723b240db8c3518764d9c04b86690d6e30cc3d086d10e26235c30d85ed0f7a22740a288d9017a02ec460406384ae050c39d86f30dd61cfc39c83e9277e1b340318287001618649ed93891d9217a48f4d2f71aed018e12b873f277e1b3420b814300a21cec031828127664e8c0cc8f371e8616142c086c127b613742c391e8a7474efc03182810286095c39f86cd2766105c03580510e761ce404b879f0f42235446b8859108e4f147a18ee90d824aac25393a31e754f169df8063050201ac02880970f42235c3f587bd0f3e235442c87890286095c39f86cd2766105c9e2834327a54f1639d8efd0d82361c25587590b0e160477c406384ae1cfc9df86cd07d2050c03580510de61bac30c8063012e06647a193db1e05018e1f486eb0de6186439f86cd082e1cec3cf87a311aa231c3c4883707ea13742c293c500c64f6e360938880c701440318ee2a78b0fa437586f30c321cec7818ec91e363c543ac85e91af94efe145825705121cec9e281991e6e16142c084dd0b0e4efa9e2c41700d601449ed80970f3e1e8446a88d70f121ef49f193c506863b3c031c20d00c54f160a1806b00a24f129f1c06b00a2095c04b87a111ae1ef43cf88d50f1208b40a1933927894f6e9ed8417050a4f760358051012e1e8c46387dd0f42235c3de879f11aa1ff43c481430e723b14774820d27ca01842ee8003000a1adc0a281f30d720dd415253db84ae0a1477253d79e76199c6bf53d3828601ac028873b0e7a051461b80030026018414a8230a7671cec39c873d26723c6c61a8c3b27571a6c61b53939e2a138472f53898e761ce46c38d7f0d4235e29bfc3431421095e13d8256a6fb1cec39e83430eb230ea9b7c4dd00a23bc427e93931cb949a639d87390e7a3d7477c8f79241e0d0c9348f66a5570ea49cd4f378332066c79f4e3180a2018a12bc27d04ad306e95580968af3162c0d5425784ae15e479e4af19e863b3c39d86f30dd61ce439e83e90bd218646bb8c331afa1a6c13c8d791dd20a9c1178af08af3095c0a1873b0dee1bac39c8579183609fc7188f59241e4b3418f93ab1eea4c9417c8be30d4a2f7a718c4951ee9306e39d873904fe2b447bc849509224e249f345798332095c03580510af209fc04b87a3118e20dc3d98f7526fa) (ReplayFast.packedGroup 6 0xfa497180511c7a23040878f0d00da06dc98593ce942b0fa437586f30c324b8c031873f1d263a047458e7d0bd228543668e8d18861b041bf8db6942b17a403780631d02083405192451d1e1d6454240bd8512392c080926524b63d640808e4b24ca496c70a873b0e7a055c0608285015a014405e858509ba2acc7628e5b1dae01b407e87af0f6a235445b87890f4a285404b4ab38e7602f42c284dd0202392c932925b1c2a1cf40ab80ad156608342778e6a95673c349ad8e5f00de4c8c2428f10942b04042428a14817b040472592651c2a1cec39e8157050a008c02880bd1d923b1476a8e371dba01b49348ab30bf6025c770879f044e49f205ec1011c96499492d8e150e761cf40ab8285015a008c05e820d24f639ac9348e751d8239b2934c73924d21ada735cec11cd549a639f8405085a1b4273ac1b700da01442ee936725a6123c3f08e7511120be495e40bd82023c34785935b1cbe02f4037932324d213742054ed19da239aa93dcec11cb949a677280bd036e4d9a932c0630e763a047458e891cfa028c10692650b0a13f472a819d1d81499603182851cfe06dc0378e81041a028c028873906063a3c95f809726ce4f22725c2891c96496c7ac81011c2a0a1471e8f0d23d33b5c7688e6c9eb3018c39d819d03260c0c72b8f538b22160270ac0a101464b2470a4e3d87521234037873b0e7a055c056925b00a2025c3cf87a10f46235446b88c70f121dd43d987dd1e3238f47a5ce5b263a03f271ec73b0e7a055c06080ad24b601440db8019005a38f4715820d05f2498278cc73b0e7a055c0608ee51c722c3c7624e4b80c63a2c144810100c63a0439d86f70dd639f472585850b0213cc28485911caa0c7c7468e7905f2105c1c98ba69c97018c73e820d050a39fc0db848d00de028c0a980510e761ce439e8303012e3b9c3cf87a30bba235446386b70ffa21643ee86b905420a940f98e8d045e0dec20b84a7087e30ea50ac8471db2392c5878f108203018c0a9873b0e721cf413f81011d0a3d0c0ab8023142a199c75ac45b1e7528569f0810184f6018c39d87390e7a040450a920f19bf116c744802302ad2856080827f00c6054c39d86f70dd6285492d831f04f2337c2c28e231d6a199c2778f549d6b496c7798e5d033a30ca711c73b26c2161266fc2790e761cf40ab80ad24b6018c0a980510606043c619933108923b5c73681b70eb20be45d280fb045e1ed455588b7054e1f7c5fe869903f130ce39d873d02ae02b492d806302a6014403784910cce3b1472e82f901f61ed445b87a5012e028404c8e97252a384a087c06306061cec39e8157015a496c0288efd1ef22b3c0368ad10f6a22dc3d2810f012d285613c8d7882031cec9d886eb04fe1bcc1f4861900c6014439d87390606040421e845b00460e7c1d692471d0e3a4c7479305082612543ac83f9123220dc46387a3108e025a080c6eb04fe1bcc1f4861900c6054c37b86f525c6040466f925b063e140413c88c100da0fd4333930b1ece39b43ac8c3287eb1cec39e8157015a496c03183031cee4edc77182f92646043e05080991429040613f83e925c6018c181815300a21cec37b86eb0e7a0294080925b02ae0c7c05682791182043c03680970f46231c41b87b307ea2b3c270929c820302941f492e300c63a4c73e8e8b0bd204026bcc063273935de036932299bf018c7464c3389c2359a460c6eb0de60fa430c8ef914222302567c0511cee29947714a87833a39dc7368a678cce3972532c2f901f5285675292951c51043e031830307d21bac379861900a23de477c8edd1cea01b42f481b705f2043c5fa4a119dfa17a476248c19dfa3b1472e875905f22fd2423c063014202640528ea11c464a5474647a7a4be1e22181c19d034239d492d8e8e82030144037929f2799018e03180a3014a3c4413e810082873b3c7a1873b0de61bac39c86191e7217a46bb41018286018c05180a502021cec37986eb0e721cf47888f3d1eea3d2c1a18c351876199c3508f651866483c089c27b0c31040603180a5014609fc788406380c60c0a05ecf0d091e3c52031c28b0606040405e806302861cec37b86eb0e721cf479e828906863b640898f59241e3d94247938126060be418f8b96822702f41448063091a044c7b246bfa6c64de2080c1010605112e1c9937888931cec39c92c0860702f4031873b0e723dd424a84911eb2483c7b24257a58a3c6a080c0bd050a3ba493d9331087a123c35f8ef8817b095c0a18303017a112400582870896040402880590e761bcc37587390e7a28445368a670d4208bc333869b14ca48349078618889702f403182831ded112614580bd80c63cf405e844900c6095c0a183430e7a1cec61d8739186a1cfc36693ab1ee902f603193b90179112614480bd80c61124181806b00a202f404b879f0f42235446b87890f7a112c3d38f3d0286018c39d87390e7a0d0c61a9313108e4ca4771484780c611240358143068605140018051041a01723d3c0631e7a018c76c8063089201ac02880bd0606095c0a1820d0e761cfc39c8ef70d9a3dd43d385dd26024e223d3c0970f3e23543fe87390e7a306c77382ed03624d8c1228247053d112e03180bd04ae050c2254669848a091c983444b8dd61bcc1f486190e761cfc39c8ed90d9a3dd42f491e91af111260cc8f3c817b)) (q (ReplayFast.packedGroup 6 0x211c96683e908923cec9d48f430cce1dde79f8e9d0e821cec39c85951e7a162c6b84449a59a0fa43d78343136e4e3c3bb8448936f4b341f493ad0d473de43a086a2908f054c08b86eb0de618640a987430e821ce439e88471e763b3c79c8f4315e217a43338c4102724a2c4db48478dd61bcc30c873b0e7a0d0c4238ed71eaa3db49e385e90eb23d9c2c28c0f06f604245ce48478e76211c2798584908f0d0c39c873d108e199c6268759142d211e3a08f790a561a8e2ca86a31ee91ebe58b82a28f573b8c1778f348eef1d649e546a38e761cf41a1937d1862162c752456f8cce285a0a9c0630e761bcc37587390e7a37646f38df11c020d0c3338c351e5a4b3430c856f1bd9043e7b280a91d3d02fe0318dd1015237d205ec063023e377205dced705de3c92031c0bb050e1cec39c873d021e1f6405d8063017a0a0c73f40bd817a018c7408e7d041a1ce439d810f241e3a2421e80bf012a023c05d805114ca002c98292d30f02105c746410f81760a0c39d873d021e055c00d802124b602f405d806302a6299400588c10d464a543c280931c1e078416587770cce092c70f47778e761cf40ab80ad250a05643ff80bd017e023c71c8f19005a1eaa351c0bf00c6054c3bb866713a902fe05d8847050e1a8c39d87390e7a1f6435180bd0e721cec90780bb00c6014473e8e891d02083405f800b092a17a414193828d4702ec14380bb0d461ebc13e8e148f5f028c05d806316c91a8e05d82830f5e02f405d806302a6014402c873d14ca002c460849509224c94351869d0d4a4cc41068a1d045e4832532c28b01751ebe05d82830f5e01b40378ef28f5f018c0a980bd0176043c141828b1182002c02880970f3e23543c48f190cce4f6476b4303890a3a32087c0bb05060a2c6bc40bd84fa02ee031873b0e721cf405d8e8502ae008c75a80630176054c05e8ecf02030a04774866705123d0a05ec06f00c602ec9a38e850e761cf40ab80c11c8a4a140ac81011c2a3aa47818b0f0f16235c3cb80bd03223a7479e92951c32118403c40bd820202ec7818063268e3a1439d873d02ae03047228e15161e1e2446a87af0f3e01bc0568051012e03f424784dd0b0a3cfa05dc10100c61cec05e80bb05020a2408787390e76483c031873d19be1ce439d873d06061f645324a678d82129a532c06300a21cec7408e5525363a4c0518495012e1e8c463883723f60e7c1d68e8708260fdc26e84e10b0a3a3a181c06300a2496c740929b1d26028c24a80970f3e23543c491fb075a4e5a05dc73b00c602ec087c3030b0a13cc7ac40bb82021ce439d80bd241e10f4031810f01763a2476a80a324b63b42087c101017a1ce439d873d021e1f660ab83f58046116a087c0bf087a018c0288e931d0239f49828495014608348fd83ad1d0e104c9f28781001e07d205fc7390e76483c0318051050a47ec01183ad248e3a1c7408e891cfa4a6c018841301460834030878911aa1e7c04b84871d1902f60318153017a02fc1408d7924b62a1c05e80bf050235e439d873d02ae030405680230202385492d83f500a2043c7aa8e6d1c8e3bcc016806d14ca025c3ec8f6494cb01443cf87a311aa231c3c487b314c9043e05e80bf050235e439d873d02ae030405680230202385492d806302a623041fa805100de043c4888096821f018c0a98281142a01443cf87a311aa231c3c487b3021e199c7788e39005a299602f80fd081a19a626e8402821f1e8c46387b30f3e23543c480511ca63d8c016805d00be03f4113840d09ba3df43018406817f0fd405e810100c61cec05f925b250a043c0ce81930606492472b410f820202f41fa80bf1c2a496c08791e90175043e05e810107ea02fc92d86f70dd60c7c08786691223124493a4669a61a091c037873b0e7a055c056928502b2385492d8051012e1e7c3d188d5118e1e543c487b3159e19a44888e3700ee384402e825d153524460378051012e1e8c46387dd0f3e23543fe8795048e018c0a9820d0542495c34c93631dce07dc21f800503660be403d8e5904ba381a334c0511cbe2994764410f9866388c08740bf80c63a4c6bc8e811d163a2473e806f092202fc0ce8303259a395205fc20d0146018c0a980510e721cf404b879f0f46235446387890fba02fc72a82f9183607cc34c81b10cd102fe10680a300c6244405f8b0f1c592446031805126ee017473d8029006206ec01383ab1d0d0fd605e810100c6054c1fa82811af2496c70a8a871af21cec39e815701820fa497180511222299c7798e4700da00b404b879f11aa1e24970805e94cf1cec39e8157015a496c031815300a201bc50a80970f46231c3d993bb0b0924466bc873b0e7a055c056925b07d24b8c031815300a2244403780970f46231c3d98a1514ce199c9db80fc94cf01449d28ef8942b299c73b491180a23bcc7368f6700da138495648c19e1a3b943338f1a87eb02f40808a1524b63d6439d93b1017a040450a925b1c2a1cec39e8157015a0fa497180511222025c3d188c70f663d2c05e8101142a496c488873b0e7a055c05686f70dd60c7c70a83e925c62304559930d048e0fd2488c6f50dd60fa428086f30c3201bc7b68e6d1ece4c2c270891087eb08341f486eb0de6186402883f524ae4c1c2f492e906ea306a559cf0d26b6397c9c9806f2645230650a925b1c2a) (q (ReplayFast.packedGroup 6 0x1dde99f86c10d363ca41778bbc8283049c031931f00d606640398a65024e1cfc36681eb092205041c88af1025a018c37b86eb0e7a37d43608119063e372c17c8ba106f22ff21c8c6f70dd63b244b983171e020bbc1c88776889311241bc8bce84631ce439e8343136d07ae0cc806b0e721cf478d8ee31eea015424280ab012e1e843d188d7118e1ef43f587dd046223ec3d58f35071a082c0f58eed03e508c60318e01033201ac77e9359036e08c4123824b1c524bac941815912ae394a578c12d00c61ce439e8dd9252e37d402a80970d824a943cf824711aa09143fe81bb26420a92568c0630e721cf46ee8df50686199c9a0497380c604b46f048fb80c604b470048c18406495a3f7c7390e7a230499c93368f6b1cec39c873d1812304429586671ef1049e0398a65033201ac39d81271dae3c347b68e9f00aa0e4c05387b51ece160422587d5116e1e943bd80968f6b3a7c7b6819900d61cec39e8ad10eb2025c64e8c170f3e04e446a87cf034d049e039873b162e4ec409347778eaa2ef2225c5870355049e0398a65024e1fbc3bb844b15e23b723bbc6f70dd61ddc751444b807a112c578839311f61bcc37587b50286184247dc6f30dd618647ae85e90eaa32ea225c6f70dd63de4295844a8fdf018c39d8e011ba23cb46fc83930eb23272093c7430e8206243f789730e861d040c487ef1d4a3a8c295939911f6049c0914973872625cc5788e2502ba1d544c049738e763de4714852b02ba25ca3dac7410e7e1b342ca87b51d4a3a8c750852b27b51ed639f86cd07261ed457892af0d823dc23dac73b1eea1ed47bc47ef80c638046e887ef1bf12c5e031873b1bc22bc49d88f1495e31bdc3758776959f1d844c04ab380c61ce439e8e011bba37443338343271529961428a64956300f4557c64f00cd299603980630dee1bac39e81411be23c34779834314ca04b418b8f2501762a6e1c68b8c950f02ac244809694cb3bcc1a18f0d0e763a7c1c993b10e761cf46048c171ece15ac2b08c070a1a302a50bcef31e1a1d0c39f873d270925363d280968eef14ac47d856f0d7d112e22588fb0adf047418f414180e61cec2b781410eee3d4c4a68edc8eef0504762834300e63b2439d873d1d2a0e4c604852b27623b720a0c0730ade1cec0a08f530eed211e242931a8eef01540cc8777108e0d0c0db894d1ee212140358f150156025c3d088d70f7a1fac118824725d64a0c0ac8e4f12af02c409e4847929a3be23bbc7430e821cec39f873d04e611fc3bb834312ae211c7888f71049614ac55849579c4a2536295812d11f71bdc37583170d7d211e39d873d08c22abc610824b0a563c523bbc73b0dee1bac39e8e131df23bdc2958461184234441be812d062e2f1a0a0c0730ade1cec3bb93b100aa06640358835068606dc42387a111ae1ef43f58231048e4bac9738159028204f405b93ae908f211c7888ea11ee2029c9ae4847890a025c05580a91d3120d63a085950e763b9474b8ef91dee0e4c3dac52b0b1632523bbc74300e61d0439d86f70dd61cfc23f81890f6a1614279831f0eed1ed63a1873f04e61d0439d873d0b2a20d41a187b50a56258c6108c3118122ac403a81a51c1520d63a085951dca384c74b8ef91dee11841c9858b18d915be0cc806b00c637646fa8ddd1bc201540558485068606dc04b87a10f4a235c45b87bd0fd620a41188247049609246e18dd5008e15bc9418dc7010a02c40ac813c8adf0d0c0cc80630e7637442b783930b0a4dd417c84f31b951fbe41a8dc28d4714ac9be86a28eef1d0c3a0873f0e7a11fc0c487ef0686112442382f91db23a543bb8e10908f1cf472b8e710eee381a3f7cef71d2e3b147098e5d08c2057417c894c8f6b1cf47128ea31ee21dde0ae846112c115be3a0859500c61cec39e8f2d1bf237d46e8858b1861112639d87390e7a2e7c5cb843f1721110e093818687070824773407384f201ca0a1c43100cd02f6977807a80e71bcc37587390e7a01cc13f87af0332065c79b8f3b1d9e3ba47a18e65259a199c30c8f39028617a409d8c4080e74a6c031873b0dee1bac05e831f04fe1ebc224856f00e6379c79d8ecf1e863994333838305e63c7c0968f4707d24ea43bb4383816e06dc02a80631bce0fa439d87390e7a2e7c5ef81392752255c2c292e509ba040c3da88b70fbe07e42f0806708623d02039c6f70dd60c7c39d87390e7a0d0c0398ed71cda3db402a81b7016e0be45d28b9f0eb21a847b381f90b0a1f8426e88890f6e040a039c6f70dd60c7c039884705f24e3c73b407386861cec39c873d11f62e5c5cf84410a5628543338443016e3b8c7bc81b70b0a13741c181030f6a1ecc45b88c70efa1fbc3df8019046204f40148073048e05640428e288adf112413f86f70dd602f418f80630de61ce430c856f1bce3cec7678f391e8639942f4866717e20bcc0998f1e8adf1bac13f86f30c3211243d786f7017a0c7c39e83430ade3b5c7368f6d26160be45ce456f889209fc3d780bd0ade284639d93b0929325241bd895e936f199c99b4847a71e3b8a2b7c3430dee1bac18f86bf0a5615bc7bc444984fe1ebc37b86eb017a0c7c7748ec51cba3bf417c844907d23ddc39d8ef9274e1d645f144499dfa1bcc3758ef10c3228443aa8bf482a7396c1778e62817b02f413f87af02a6045c05e827f0f5e) (ReplayFast.packedGroup 6 0xa24178936d0cce3cd205ec7430e7e0a04139806f0e7a398c72f8e2b1c0e39741c68033013a092c1c18acd155a0dfc05e410f80e604dc37b86eb24b6050418c8817012e4a543a0873f02a611fc2bc409780e602ec0a0810f012e1bdc375925b063204dc9a38e9d1e3e3c0c1cc8231086e3b3a118c2f3041627ea087c0730176050404b8231026e1bdc375925b0632205c0878437a48e10dc37986eb00420804144806708721a8a221c7410e7e11fa118c073086e1d0439f8067086a11e204bc063012e379a0a0c0bb00e6018c0a0812d1be2379c037928502d6056494a925b00c637846e5932d1b86371c029819d006608c403b879711ae1e844238df48463018c123824b261a37720a0c0630462018c0a080bb00e604cc04b438385021ce448382891429025e92d80631bc24c446e58dd1033a0e4c3ff8dc7015e018c92d8dcb00a601bc39d928502b2069c3e987d5118e22dc3d987a501fa025c26e848f0b0a37e20a0c1331be103ee05780fa817709ec13c8073017604dc92d86f70dd60c7c40b814108863cea0a0c73b0e7a055c0569295026e205c92d844902a609fc0a087410e7e11fc1c18ef31eda39b47b28e1f00da067407d848b013e4aca2bcc7770d7d054e2bc8152889304b435f80630e821cfc6ec8df11b960be421f847f089102ee03980bb1e7609e409b925b0dee1bac18f881708873ba4333827f1e8508c60998de682471db40d5410f88861afa05dc27900e6496c37b86eb063e048c13f8137102e08c405d877b0e7e1b24087477b960e10de01f8436821f496c3a1873f055209d4579803d00ce149408740bb824604dc40b925b0e821cfc02080670ef61b24557843123da11e41c18e9f1eda3c9405d930b071e2ed23bdc73b0e7a4a343d744378e861d0439d873d17b10e0e35f8a15087e1e7c224410f828200f421b877f1dae2754779810f1eda3aec7b581b700da1dec2f083828eff05040378a15122206743da86671ca61dfc05787a28f6b06747628e971dfa3bdc7558efb05f202a42f08209183510de03386e30de61bac39f8143086e18642ec865a8f5f1d0c3a082a904c6063494247a3828201bc50a8911012e1e8c46387b301f61e7e17c8ec50cce3b8a221c43f088615e42244777887e11222bcc2f105f23b32224c4491751110e72d8e571cc60e3c1778ba8846304cc091414180a6015472d4123826e205c0318df104fe380433382791bb901ce039828102460a243d741238282048c031812f1bcd050622183430282048c03982810dee1bac39e8579025a045c18c82890fde1e7c11887771cd91e7e39e8f351cee0e341788b8c8eef3c949b48a9a8d4710bc3074579828201cc140828900c637846f8873f1c021b34568444380e6048c0318281025e3772091c1231e7601cc1408ee902820a247a186671d3a3c0c0318de70e861d0439d873f0e721cf43668f3d0d8232f46248d7f073204e478f8443137d0e466b987631929048e0a080730502018c39f87390e7a048c6f88f0d1d3e3bcc50b8393068600f460b8c1105123db434d86a11826303c55786ca860706e40f2412380e60504181828107221a8c1a18123050215e4033873b0a4214442bf46a38e7e1b347728efd1d2e3bdc1c986c10eaa33122bcc8350d460d0c78a8ea307261ed2091c7410e761cfc39c873d007e00f49728043024612044b18965087e25821c8c28900e50c0e14080631bc20a2455942a3828610c430181eb803e10120a0c27b00e5049e98a823680e71bdc375873f00e6049c7428e8b1d0205041518e930d9a07ac18b8e83071a1dda151ce811d1a018c6e68e7d00aa01bc74282a3108e067408b8e548547018c6e687a3118e1f740968e7d00aa3a1474191e505de49841c841eb80c604b46e64141824e3a2c0398e851d0239e41c9814103d63a4c7408e850dee1bcc375873f0d9a3a3436092af0f7a1864966831e83d73a1473e8303014e064c02a806f012e1e8c4638837054607ac74642a3814e064c02a80970f4a22dc414879f11aa1ff41c9936b25460a8c1c8c2851cfd0a8e1078e9100c63734151873d045e092c1c08c131c1207c45588c0e83d71cec39c86b90d861adc74885dd0bf616140f58e88828301cc0938e851cfa3a0473c80a71d1601bc0c980551d1e4afc04b879f11aa1f3c1c98e8f1cf2029c2bc8e8c824f01cc031873f00d6049c6f38f3b1d9e3c0c02a8141072225cc79e86cd0fd6211c47d87a312ae3c7a3f5cf431d9e1bcc37581971cca4b3430c8f3927b617a409d8c4287233b3c781805500c6379c0358973025a3c7c1058391032e26da1c8c73b0b02161c79e80ab090a018c6f388470f3e1e8c46a88c710b220dc1c89307095206b412384610fd525ce7818ecf11f625cc78f49b7822e39924b9cf3f1e6e018c6f3805500d63cf454387a312af231c3d981171cca02dc17980fa91f7018c0968de68283049c0398f3b142205023f5d2eb1c310e5602080668723121439d87390d721b0c35b8f410bba17ec2c28f3903d7137496841419d3a3c0c79f852b0e821cec79e85950b160e7464a412780d601cc031819914ca049c0a08df11dae3c347b68f6500aa122c05580970f46231c3d98117025a39b405d8b8482832994039873f024e1b3437b86eb03d60e440a08317072a1dde3de86c10eee3b623dec73d0f57304c662837d1771))))) (q (q (q (ReplayFast.packedGroup 6 0x1da71bc049010d38b622b845b075a47ca3d3c3f90f4e018207dc03300a6026c71480fb1c574a043ca4e2982c201da712c3930701388e2d686769c3f0e4c9a48153070138662aa818c9c2b00c420983f91c271e9c02f4e11807a021a707c0c7029d382e34984808a7314e48e94e098d76177c3544e0780ee1f440d44e01819a0ae40a74dfd808647b26fcc6ff23fa009c2d481e89beb173c21983e09be312fc2a4857b0a7d37b6279810c9bd3078c1b681e303ca0aec1724bc78d062f1a583c041160d09c60db834305f209c22bcc5b50af1379e6f38489092646ea6f3d1c5090e46f2304c0230186031420586058c0a182437f4de58e9a1b226f0c5590ea137761db83b50dfd325e0368c969bb30db4171412780da0d0c0934dd58aa611e26e8d25103e937364ab83de9b9721fc2964dc7a69608da138c271046d370e259852c9aff157c0d44d79856e0b8a1c1c38304a135c624584872332462c688c5fb19bf10a42024c4d89122232624c02b083a119402f8c439d5e01e2620c79310c612aa61ac6850cf930ce940928898630e841fb4c21905a1f8a60dc1a900f21f4698487d09813255c1f14bf183ea005c1fc4bdf86220c2c37f4bd98bc21af43544bc78b4e19f25d2c7ad0f312e8694881a8973f0abc1a34b978d7219725c2c46500f12d96015805c962f00940f34b0f8bf6102a57fc2d703cd2bce07e927f03f1006607e920300312bc61d583de95a300941f04ab38e021d42558c4e102052abe4469288953722349ea4a87a4320782532c84d0d55285e1d5840a942b13742ee840a94231e340304a0387561012483c77d100d09c648387ec84db09c43a6826c93ab4adc11949bf875610a41f149b7808e09a44b9c17b01092596272887990f21b7a488c07712221e624b1c78d1c6125861d583e282fb05ec0be875092af0ec41d786fe84d7011c1358477011115b6135856c92231e3402e4907a65e20aa18ec7350cc10c5618a86f1063905ae0d0816a91f7015477348dd80aa306a46cc09b25e51e0602b878091af03a48f3410f80aa043a46ac06d15fd23360529394918f12249b248c5851e3d32461c06f273522fe03792aa917b02c49a248bb80d247aa45cc73d242d03ee0c880fa916f06449cf48b383224dc2456c48727a1229e03493de80c7018c796406180a2018202ec05100b9017e028805e83e701540f9407b80d201ea119c06d046504fe035813e828b01ac0a243f980ae0fe203bc06900ed111e037844687ef015c1fb43fd80ae0ff21fdc05707f507e602a81f883eb01540fa41f780aa07da081c053020503f602980fc81ff014c07f444580de111203cc06900f108de0368236846b01b411a48a5919a230a43ac8cd10e9224e46688928f8f23643e34779918e1de2451c8c711451eb646387ac911b23549c3477191aa1dc2422c8d5116520be46a8844904320bc4104811905e20423fdc82f0ff51f9e41787e68f9b20bc3e64883911a220a43cc88d10f121b6446886c90ab223442a4843911a210a3e5c88d0f95228645e88ac913722f44504853917a214a420c8bd1081225645e88948efb23743be488b91ba229a444c8dd113520b641688ba910f20b44454863905a218a426c8891171211e44488a4906f22dc44347d5916e1f523bac8d70ee920c646b88308dbf231436f477d917e1b7a00cc77d00311de63bc80188eeb1dd400c47718ee20062351c0a100a21a8a41ac34303320e02415c05524c120a605b8053253104f60c7813c902f164490845d58e061752173c70705cd0ba638382e88cf31ce433c435d8e7a0d722a0c73b0a8119f639c867c8a871cec2a145458e76151229fc73b0a7d174e38185d28bb71c0c2ed45d78e06175a2ecc7030bb1136e38284da8cf71ce433d467f8e7219fa33bc7390ced0b9638382e485d71c1c17542e38e0e0b8a39bc7010e6d0d8e39e836286bf1cf41af435b8e7a0d6a2a3c73b0a8d1ffe21e80ba8ff3018c93147ef8e0e47fa3f5c3b308051f860318e008fbb018c6fa47bd80c637c23ddc0631bd91ed60318de88f67018c6f247af80c637823d2c0631bb91e8e0318dd88f43018c6ea479f80c637423cbc0631b951dfe0318dc68ef7018c6e1477780c63732371c0631bcd1afe0318dfc8adb09a43a8439d831e0e742b646a3a596017209ec06b0162056c09e45798b66009a2b6c0a302b64b2c58744498d0a1d42221d32b086f094c1c1c80d030b22f43fc4183830a1d3c0c1437f8d2609ba118c69308f105ae0b59323020615b43db8153070d05ae2b585691d660e1a0a9c8891055040602a819926ea04049304141a6ae1f82087c199068649841c381018fba231c41340bd905a213205dc27d00e5025e46a87ba80e7018c3a186e30dee1bac39f873d00e604dc92d80bb02820c6440b80971be23cec7868f251cda4da41c68b8d017a0a04779822f021e09cc1378af3007a06e4172820100ce27ec0f382250c963daa05ec6f70dd601cc92d8141063202ec04b8e6d1e1a3cec792838d04623b5a04bc073026e1bdc375925b02820c6440b80bd020202f47678141017a3c7c05d8f03041601cc09b934705e61cec04b92950dee1bac92d8319102e110c501843f13f9043e39e8aa315420de455540bd80e6496c05d8141012e4a54942816b026e1bdc3758319102e1afc220843f021e0a0405e84430af2) (ReplayFast.packedGroup 6 0x44029c2c161013601e29c1c0d90f5a1efa60dc16118352e96019809b17494e0637c84da90871cc4421842491670be4459537f8e4a1402443c24f00f51ee62d285d28ae715cc44387b8a6fb04c40c653798f0612a29bbc22f23a14dd61b48150a6e721bc40882d48aef1ee44438576a6e31e2402e4f459eae10747a2536f836e23ea9b6c2d526d349142e253678d1a1d427f8c20311f51ffe3ff87bc9f173fc42318f8aa25b44b42f65365a1be105c86e50e9a1ce105c8744ba197424dda9b1c2072219477641c92d724064b7c00680fc91b316942ea48d18e0e4772421c84311a1185e03588d88c27185c3768612a6c300ac93b535d882646125d2c1611749408681090b702be40aa810c16102b640827cec4510ced3e3e349808309053e361d484449eef065c7bb4f83839e4caa7c0cf811f1e3dfc0ae8f8c9f033e047c1815f1f393e060b0815b1f012e9603c8ba501b14d6e345868108a94d6699c8fd09e533ca402f47a7802e00143d353578b3e4c129a5c5130b054c7e1b4931ea68f1a242e953458062017c1e488310f154d062cc85bca67f12c491f5339882e10748c05337894a1dac25353318d221d42895c86d243938561d08e14a1ef43dc10c912a9de33aac778532da6e60a82994c2ad039e1664778871b24dd4c9641883c6a6431c8c39b4ef386de3bca98fc54f0296061a98ec3650ea147761b691dca637153c3a85315a3ca4d0a912c4e7244a1332989c20d040e43fa988c69103b63aa4171530d87e64522985c5a50c294c1638c8879247d4c0e3c78839082e4f0a712c1931c491e063c081f4a6031be437e81c4a5fb0afc97bc36706b94bce0d981f49423284442e484990662122977c46f25d30eb422952e78b2206ba947c193071e4a3a971c38d044a0a92970c08501124b761b491dca5a714ac0a25217832e02dc08147f382da021214ec3bb0dfd0a6629d921285270674081423380de199c0db823311f607d497e87e3053220b43544233852608cc3f992fb105a4d3c14e86a885270a5414992170d514b4633992cd87761152965c8a111014b264458806a58f10f433545b9900e20443be88d30b721cc2915c2b3027248aa94cc07525314b1639486fea5870f0c269886b10de225440885c30db60b42960c3c323cf166c2de46d58daa1b5c8f352bf8aaa165277bc3371ded4aee1e086370b794ade145800aa5670f0c74f52af8e9a1d2c0c48187008a02225e3c5a7178e4ab61428676a557114424052898b4a4a2242ac855112d3ace2ea85d3009e3aca767c59b1d9e19aa952c2bd01c20ba2951c59b111e4a86445866aa53b0dbc349808304e54a6e1e683d5004d4a660b4923309a14a560e6829104a94a4e024808ca51b166c2df8eab9d562262945c71f0ca21cda6e8cdd100c143d617890f4a513192c2e95283839a171293ec71f0e6d49ee0e69030a4f3407412690b8a4eb0f14934c6df24cb21b4266526390da1b7a930c6890ea1495e2ad847ea0c741b4831815d20094196832880ea49316fc922c8951019486615682cea42f21349a45211a0d205747fe520d839a47fe2cd85bea3db166c117866ca3d7489426751e9887e19c28f3c4cf059e4796408886e8be717cc37f51d3914220728ccc8950b7941be0e68ef0a03f407c814d19920de057c81450b59032205280fd01f2169419643684cea03f41940b0901ea333056c0ae900694af49e495a4a478092022251cca57148e0f0451c512d8da61b642724f7d80da4d227bcc5910b05337e1d58cde9eef02dc7924f7588aa116c2a68ee09ee301bc247888c9edb068496f4f6b81d20baa7b3cf671f9208448964f67844a082c1118fbc99e718dc3188cf29e9b1d947a64f658c4a18ac30f8cec9ec71d943ae8cfc9ebb3d4c7accf590ebe1d8c6614f599b821db46634f559aaa1d8c6424f538eca1d747a6c76919893d2e25f8e6c9e8f166c2e14c09809e30227a0c46108be402279fc8691155384e70983f68cff19fc34284529e7b00ac23080789e7714ac2224f39814a12147924f37a41e484c79ac6850cf13cb605780b71ff13ca63ba878a9e4b014c9564f1f809e009a78dc5af1e331c9c37f4f158bb21a3c348808c9e1b06d412482329e0312542ef83f89dfb1b041524efb818e043277cc4ef08113bde15b836d05c9099e13380889de7156c041818c9de316642df4eed8962133a774c8910b7d3b9e07282e49dcb15443a84ee38e46194c39b4ee1897e150276ec0c1029d3b6634087509daf0ecc2024ed58d1a1972768c80b26853b3e2de8ec5912622aa75dc73b0ea10f9e34486d087bb0f7400f83e69d6b01242378eb3875a0f7a755c81105993aa637d85d89d4b194c2e94ea391023a86429846a9d3f219c44885bd0db2133274ec1db05d13a5e32a85d29d2b1ca418c4e9190d21332747c6f90baa174c02783af07bd3a3615b82e69d0f222c3fa4e8587ae176273dc69b0cdd39e6434881a9cef169c33b4e758a9a114429f4e718a9e39b60a585409cd716ac0134e658b5616a40134e6386ce1d4272ec7cb02cf03540b347c5a62e1f1272dc23f0cf13966157834c9caf01bc03689198b3619c2482c9050ec6246272ac4b30a61394e02a883b25ae49b496f800f03e9393e03784911119392e00d81e09c8f1d343a784789c8b15342a24e3d8756109c2014e39a5ee17ba3e8c1a70fa2)) (q (ReplayFast.packedGroup 6 0x9dc0278e889eb33d643b1876f1b253d666598ed18ec2327a73cc7630ed2314a6ded3d91c761d8c5bb4db79cb248dc9954d5383760a9c13b4a13a3c2150240ec54d103a15043738a1327ea320e6a98c870ebe320a6a9c7630eda354a6a1cdaf0ec61dbc6a14daf98f61d846434c819aa21d8c6404d6d96b61d8c5984cc587e617b2509c81d1da20a042a68541098e1be437786e7095e3b84226873b045a10f46de93fb27ea0a145098b71004e06ec2ec83bd07a6100c30c82470ea233143b1875f18c2304c6478e79196e0abc3ab9356998b33146d7876d197635b48f84daf98a236dc6b6c2af243a167c38c9262998b324c3b68d6c942708b41238751198a1db43b4876318a23d646b68daf055e49742cd8db70ce21c645094cc5998a1d7c6098c8f195e0abc38a859b27ff22944558670998b331465991f119261d942cd82af1eb219c492e88ab19761c6445253e7a7fe1db43b793e6a7ff4ffc3b0875f19494ffe662876b19514ff6649876119114fee46093f58a9a1cec9f9c75104b309649ef534d9c762ddc3b18b369cf3304c5cf8e7924394cce1e1921c9b7b20742a68dbd0a81497630c86110ca2100a6dec54d0e761b9c3a8825927be32f665e87631b7932f692e8cbc9b3f367c83ec7632699367e6cf8ca29da3153473dc5410dce1cec7314e2f864648626cfc761198134fe193921896e30f640ee85d8903b20744d7c22d135e08ec1408d4105062dc43b1875f0eba148c6614b719c1e04dc69f8c511aa6271c5b88e5901aa0c5440d83211da134fe3b285231eb12dc66288cc517fa354c4e382af1cb20c8c06a881b10160b3a595cb2b0ebe1d746dd4b2ba66636fa509c8a5115526be6a088c191821d7c3b68b4291832e243b18b3e903f0f64241481d935e230409b854d0e7610f411d8e2f050638cc50987030ea2096459593df045a2dc49b98e591036207440f880b11421f2c69f8e7b27e534fe15789ad1a7e367c65280d506f20b3c0b1839920f94dce61e876318152dc66cd876319452cae5958b3716e208b421e8b7706f20d2c40e88a11cf64f7c5b94a138506153421e93f5045a04dc707828126e6120c1de8d4127f6284c6c9875f1b1d284e2cd8671115622c444988211e8e073c72c8a12a7f7366c3ae8d98a7f31da465153f58e761534380875104b24f7c9f3875f27e71db465453e79b3e1d8c652537396562db45b8859b0ce222c4410834d05560acc58f831f0e464fd2919c0d509a648cc0b14edda6e6134a4d7c23b1c5e26ba728cc871c9b1d746424e498eba32ca721c067026938ee3b78761168538d614286ca9c5f006c0a749af8a9a1cec4d787031c5e1d42719c0c101e926be46089af1c5f09649f34d4184f24f7a4d7c27904ee06ec0f348c18a9a097412d825f27e61cec12387510e0208ec9fa88c11a821d746a148c18e0226bc141828505023b740d78e511c6a38cc7268e491c8638ec717849700aa06840558393118126be06a89af27ef1d744d853f596ea1d745bb53f384b64f9e14287610ed61dbc3668cc4a7bf0a1436653d996824f5e3ae8b42a5c31cf49704df5809e37d2703c09b1c0d325e0cc8c96824f06640934c1b8136306a981c0a526053bf60558efc9edb01547b65385814206a2704c4951c114dae37d93d8910f00d4443531384224c4a5e3c74d178d4b4e0cd92d2a55715349554cf38c3e33ca5c2c09f170938a60198e289f1f1a2c3684c49813e3122463c0a9118d231634b88c49e97029c9b548bf891a22fa45dc02b11753b9e0e093d6888b12142224e9386da3b9a745c03327093a262ad8f8e9cff153c7a548a78132229a73ec06b0e721cec0378e8b241e3a240368e7f050239f41428e930de61bac9f34ef785724f7a73bc6831ced24560728ef6922700f403348fd922623f448a93e923a6395a9f8c68d0d021a2c9f880889cdb115c22a8025077239b412253f1803e11529f7c5e90f014fb63a6874b27d7052c2a086fd24114fa6035806d1cb14f9e2f486191209246e2778e3c9213246c3b18908a7c71d7c3b6890ca7c3074412953df86ca0d6a837c62320dd4f76010801b03cd4f661428362a7af0bfc10053d5837208029e9c5a70d06175233fc67f0cf14f4605187808f4f1bf418d47818f4e1e029e7c1b703f14f2e02580f4a7930f147a353c78e321c3c38a8db88c8318cc32053c58e521c9c203463d8c66189c31e8da4a7871904677863f14791906320863d14f93d961e283c3146d24de30e86330c6233d249accef1eca33a2488c02b122124ce4998937078a24d29e0c1bb03c94efe2a493bb897215029dcc6ff12ae4ede2d88026888b0e8c22f8444a70f17ec20248dd85de2372488c099122143de87b820d270d4c4601d841b0b760f224a0c53b0b0124be1b59310924f0cf439b49218d0a16cc2278676923f247c490892f039e24da490c1cb039a250248fc91f124e074449053678aaa0dbc9b353b3809202129d8c5e903e94ebe2ad818ca75b155c26d53ab8dce1b8428053a9881e3fca9d3c16d010d4e9625984cca71712cc9c54c1b8066306a7f8c1b31fe14e8e29d8150a73f06440538f24a73b07842ec539b91ce1fc47be47d182c2026c3e853998a5211129cbc4c90dfd4e5628b81aea72711741ef538f833e138407e538d89960f7a9c5c86709994e262a6847ea60b12c49825387840e) (q (ReplayFast.packedGroup 6 0x26be32386130a6b09ec36743979bca03546a087c504b210f457a8397154a1d8483a874f0a9214d41af920906e60aac37886fb057e346403a89af1b222f9438b908b059e203440388a1102650cc17d8d8b03da193430a508b864a29ba68cc7611a324f8c5e493f90b36074438b880d100e1df444a84b11e8e34241e1850f199141d612c8de5154a1d8c1cb843d15ea03540ac907500ea26bc42b83bf210f3d64658851f18b941d63b18c6f20e7074444282590e7a23d45598455004a007c1dc80f503d2150483c834f0eae41ca552c397087a09646a08de515ea0354552874f0a9214d490482ab057e41d403a89af1b262fbc84382cf101a203c42987cb08d311a42c68168a10f0c9453f50759a62348ca0b81d1101a203c44a886d1e8e3bb41e18d0d0a1e333a552c397087a09646f28af501aa05644428aa500ea26bc42b8db1077e33c428f8f58954b34c469181d118ee1dbc22a8d1b004a007c1d680f503d241d41e1851f199d0e5e12c8d411bca0354a1b83970e9e152429a920905560afc843876115f62a9484582cf101a22549e49233839e2742845c32513a1421e5828aab078a421c6ccc2cf1b32203a843c32513b50e5e12c8de5087a2bd4a1b80d502b20e5c3b18ac5078a1d8c44282590e7a2b2c5598455003e0ee41d680f50a82422c1a78757210d0e5e4428259286e03540ac873d16322c1455983c5159a115400f83b9075a03d42a08137069e421c1cb923290af0354235885110ae21a43e684d102ce12bc09b8540a86f2b9c3b18aba95eb1da43ae8af518ee01d465989af83a20f144d74e5d826e39744074de584b23794a1ac455273b009400f939ca867167c350866a9bcb37942a4934c9bcb096439e843d28362acca17859b16a20f14a18807508d621444278893111616f4335861b0d2e3792a18ca9f0ec62a525a8cb510ec62cbaa17cb390ec62deaa16c07508d550ae2de8e639cc619aaa14c541284f1b9c3a84d518eba35424d5c761135550964da8761134d345e68b87611a55508e40882d2a7f3505c3b08bc927f22b6aa0bcae7179e4fe60e882ad05a54f8e68987611a454e761dd83ad27390d862ec85d50caa0f7a12cc36704b20d8411d93e2a7ef1d9c9fb53f391f24d5e3b493569cf7225c44c881110da39ec16953e9839e28d29f1c2a708aa09cc00f8086a3b31a8459d4e7b8dba1342731c6971caf186c3644d9990da134a509c70f192526be9e4885508d525ae3b18e2f17d5243e3b78761130231dc06a83c509a524261928a3291ff366447ec76727f123e64e488f78ec625fa47acc750ec634c2479c331066628ba472c3331441238e2d286470ba922c619a89e2910b131c0a6854090430f1490e47c5876611521b0c54f029639ea0b2c16506ce0d8438187c51c690d860b2836706c21f1623882a704e50d860b2825906ce1cf421e8ab31c6a506ca058e4d138e1ba41b0813727f639541de88850a42120c3e6807102ce1f143b1876913911f164bb83c312d509660b2854d04b10fd664e91cf192509661b38e350dd20d6c153823985161b320b2c2390e76153450983f502ca4f8c48441658472153439d81650e064fca0b2c3f504761f1411c822d02ca0d2c12c88fc86971dbc3b0890c82cb01ac03488e311ee23cc72b88b10f9a20840b2834b072e23d23e2c06b00d223e4472890f11fe059c3e293e884b315344d7854104b2476271ac73d1cc52076321862b14f111b64498f4687eb207411cc46d0ab60dbc0418c5107ea055c0c481ad27ce502c71a823898a3156c1b7873d0ea21c040418e2d2815271e46087630eba326a460cc9d0ed23622236cd4119063504236822d087a23044e3876d0ebe32744c09417182d271e4e3876318263264a0b897c938f271c6c3941718a148c6918834ca843350c2918e4ca83b28ec3b78a1e88db11b41b3873d1a86154c5598e4da61e1d8c726530f990e1da46aa446d86ce1cf42368f5d0e021d442a993e696e72e245b9875f16ed2e263b0876b17113cfe79f876d0ed21dbc6ce4f3f9e7e1d9c3b28ca49e7f330c3b58ca688db0d9c39e822d087a5074236855315661d443818f31261e1d8c3b48d891b623cfc4e4530fa61e1d744bf8c9b01aa5082987c981193a32cc79fc0d509663cfc48c4f31a61e1d8c798446d9b3e11b4a05d40b283f1d9c3b4875d1951502e64a87631d4b1dbc6d04c95998e1d84653446d86ce1cf421e8ab308da144c64a87630ede35cc4d884b301aa133c43588a1123219c47ac85971d4932569fe84b1281632a44ba8c95283e0354267540b8ec2260464e80d52815508625984cf283f21ac43288a1245a19bc3a9852c9b3332fc3b78d98a83b1cf49a685531566506ea0d93d78ed24f5aa0dcb8b0ec62d0211cc08306de156c11c53519142246211ccab30472116c9a89419803e079aa0bc1391caa48c472c541589a2504e43688969c6b194c13c8e34a8230f4c944540f818e0542a06c8cb1012219c16786dd099d502e8e7922f1dd93cfe79f84cea80f19242d294068f7319243dc54098e6a3e82a03c71f0c1d501640582d4a8070cbc1918a0ca803130c37f53fb896639549fad22f09994d5e3ae8980a4bb02ac54d5237865e0cc454451e18dc21d4240ec73b0a9a2074509c36f14261d446a9c7011eb9284e6a9854d1425354e226808306de05246a9802704f2) (ReplayFast.packedGroup 6 0x21444a381630d121d2c21e807510ae0efc23487630eba421a234c1630e9621444a3893b087a01d442b83bf01aa1a246788ccf1b62147c2878d931ac63bb4435886f10a61f342344ccf82c61a243b48cb29277058c346868b1a7e24ec428894702c61a2c3448ccf1a4607445a883c30ec61d846fc875d11e9395e258877c9bf31a2c62a851f18d9348e3b18c6e999f1a2c3448d2303a2276c6988b510786333c28f8d1b0ede31da5a8c0d51cf63d1a4edc76918ed251e0b189470ec21d743b1868d1cae2b2a4a3c1630d1a2b34346876f0ed22c042918b18927b073c4ed48519bf2058c346868b1a7e4fc421e8e6316a20f144a3893d168601d4235941b0eba4d34428851f10d247624a3c3c50d161a24346876328364d344a3851f00ea078c4fb83dd24f52d463458b509cc71a24a174df982c61a34a184d3f8e9639b49f64cc5896241924d7c89b110b167c3508cc48f93176c2ea83d91cd5058e0b194208e5f0ab4166434fa48a0b520b1c34f0e5e058c1a9935712d623e21a9c3690a9a052c65685410dfa0a0c1ae42598df622e20b1c34f0a9a1cbc44282590e7a10f43e483530b2a068c28687eb12d604c408d8f312836035473181630eba324425884cf10d62284a198cb90d6626ba0b1c0d5198e324c25884cf10de1f3440881631a7e04dc6fc8bbc9cc703543b487631ade12c4267886f0f9a20440b18e2f026e2ffc6fcc541057e0e24377831892d7194c8fb8aa48f971c9c18d43538e7a0d3c2a688850e5e1c0c226843d269a502c6cf875101aa194c4b58e630ec21f2c25f87211dc21cdc1a983210dfe16ac2d2802719420f64a1985db1156071ca0247cb8ec2502c32993fd0f9612c438a8bb1099e0ab4432886f0efa20446fc4e6392d6502c9a680d50a26502c32993fd0f9612c47768bbd10de21b4156871d10221b7c6fcc2d30b2e071c2ea496ba8164d3428987630ede03546af87cb096241944b54931a0ca48623e5c33b1dc51f261e986550ba61bec38183d30caa120c2e985db0df21bb40238df88e5f0d3c2a682590e5e1f2c731897726ae24c43e4893c9cc70d3c2a6872f0f962b3c3b487630a462722567ce5d159e25d272ec7630ede26c23e4c1d112f610f42cd87c9111e222c33586970d9225fc4c0864d286625e2405c59b0c3619342df89a9111e222ca1947cb8e7a0da40a594288f93166c7a385bf077a186c24186c90da201c434b828f0cd63a1c12a472f8e5e2bd43e48cbf0a46367a3e4d07d0a463cc2397c259069e40cc06a854d087a1cbc3e4880b0f964fe40e88e630b2a068c9f184d3099e0ef425786dd0906150416980711cb9398e06a843d1cc650ac16982ad177a1d845d84e6381aa1534a0b47cb8ec61dbc73181d1287616540d187cb0646148c5ff543b8ede1d8c2cd80d5281625ac406889511423d1c33583c30d2e48e46734e6381aa2aac58c8b011c5e147c4078ad510da0f0c269480b8b36035421e880b27f20744a0b87232872203444a88a11cc616faa15c59b101a22843358697112a3d1c1e1942b0ec250cc6508eab18b550e616a82d306421b7439b861b099e504c2df542b901a203c44a886d1e8e3bb41e193fd0a1e3192a0bd40b0b2a068c9f184d3099e0f0c2588c630a1232429f1c86b10de22543e693e31e8d1f2e06a82d51dba203c1de87cb090601c40b453f98e7a0d045658ab323e21d8472bc5231585202e21e87630ede202c0e88e570a464b0e0e8859b14ee0cbc16a880d112a22847a3906f0cd60f0c6cb86971d56339a72bc7632816395c1978a909caf4b0c2908cfe90172c64580851f13b62b5419781cf25851f263e48cb30ec232c42918c9e8f931d8c7ac85231b611cbe06a843d0ed21d74659859b0f922b340e8880b0d2e19ac39788aa9017166c06a880b101a225472b85be901734fc16a833314191f262cd875d0ed21cb42a68acd03a21f24397c80b11260b5439785be8f930afc2cd843d0f9222ac48c866b045a1a5ca0585950d9a068c13e8163026e0d8a9f5c64d0e6d4f8e0b483bd00e2120a8eccb2d16820f0c90e851316654466326908b86761cda83ad1d9168541ce31b92c0a067506c291934c9d57193c3644de5855a0c8c1664d6d855a0c8c0e882cc90ab11ac42a85c29a2f0f1403a88569333166c44a88a128550e5e34b866a869f35046568397069e25be4cc876312dd0d3e12c9435072e35b41a78d169b23011c046434f8ec6350465682590e7a39346a18abd18ce31f42a4845500ea07445598025003e0ee404681e90a8240cc1a78757205d345e1cb82591a8225b46b68cad1a0e35545758d4900ea07446a48d071a861154012801f075a02340f490310782147c66a496d8e5a39321cbcd41195a0e5c4b6898f93861d8c4bd496d84b250d412c8d41195a0e5c68b8d91126210f449d896d0ec625dc2cd81d1078a4f2422a888f004a007c1d6888b03d244643a9866a92db24ec4e489b5130207441e2876f279226c444b850b10da48744cf493b931e1d8c4b6493192761d8c4984d91995a4d5a68cc3271d564f2268bc9470ec624f2656c54f06d24faa1cbc259286a09641cb933d01aa056421e8af51a2e2b2403a8d190ec6367c6568549078a215a68ccdab078a215c2a48d9e9a2f096468b94371a3a34ac2a49072853b0ee414e4af58e5a3cc21cbc259286a0e5a552c6530d91)))) (q (q (ReplayFast.packedGroup 6 0x2dde9da8dca920f35cc580859b17d6357c5bb81d1055a12d438e89071bc94ed6156871d114924f649e8a9ea2331c7c88c539d8e460ce49f5534b8d162aca96ec59b0cd94b0e0e8825324f647fa738c14b06d239c437e88b89ce3160c73852a184a649ee3fd8898a46f052c91b52739bca49148ff508783e217ba6a4d2cb0cd534ae0e8872e90a310fc1e293a527f621ac09b88a110a24822640d22d111d2a1e6ee840a9103504c2e24259878a21a20b4d40b02d2341c6a483690e7a367c9f38d431a56153c1c884b324ca10fc2928259026e475444088a127f64f9c1de9087152e320212cd23b27ce194c344836904b22a1a932cc6d0ec6346a1a9c323145105a66a48d431a0e0d4ca05876f0ec2367c0b48c7723b614946325261896249a21a9d40b26960d4a260c4c123c548e626086fe9a4748b48e74999855a072c4cc46a782621a9a543cd23150e17524e8d23915860a6c4e85239852e0a545144543877e48721a9c14b0a9e0d4c2a14e978d123a5a91bc369117148ce34488e2a3ef1a242ed4a87809e2a1a8edc4b3087e0efc24d84cd08cf119c429c85310d5476621f93faa39f12cc8ea51b7803a00941ef4f198e06169478c50879a360efc673507d879e176221bc437059941e683c832b065a277a83cc9dd066a2c6a40fc55b0d1e01fc40f4e63a0ee24267318323121141de1988333064e27ea832c3310666288a53ac331065e29d282dc2c506b53fce38587110e1a2fd279ccb43066a27da74fc35d058b0b1416380269cdb01bc79c4e6b8b560712731ca0b065e2eea72ec76d176137e606c9273035136ae38192609b530f5c6c6c3ad08a935262ac83690e061cf43a8868927cd34fe324927c9a571a245594d2384b2174a68ec4030c29345e34794109a0f1c0c34787f2995b04dc29843538a9e32b41a98e6c99e320244394ceb875a116266ad1b72382104c7f94ccf8d1a38d25aad237197d058e0b1851d16a932063b19433194131ce0e8923298a309ec36545b18e4e16c437f4b57866a279a1fad22d07e92d5642a816296a31bec1ad4b4d86620ccc51a4b45a3b61cc2564c68928692a9658081cb14ed2a5e34485a50c8e174a4d2cc7700ea2b321a7c34f1e8d215628b940a8f9b1c9c9dc45898a9612e4027804b09b50596344939c82c71f3442a89a502ca058c39e868b0b12350a3e6c8550d16269438087cd1c6926d63448aa493571c0439e82bf0e461bfa4d2c1651c99251e15f836290d321a48f348ab89620f0c9608869a4ca225a405c4b11aad11a60e881cf139907a61e293fa82ef05dc13a416582c60594345845682d34ed46b9416582c605940f4873d08d216220b2c16302ca07a4380816910d2202c4d548698e02270c405c7f308ad11a60b181e90e0238d43e6845683d33cc40b2c1630e7a07a4380816510aa154c71a858882cb07a4380816902c610f442a87f302ca397423494250b36202c34b866b115622bc4348883128e1d844ba4999864a0b324a3c9b1134a251c8e7850f133d202ea12859b0d9248e430d891f0b7e225c43689470ec2202a4a3c9a5131223de25983c309991fce39e92dc8f9b156c0b241e982c607a42348163128e502a0f4c16902c61f34a0581e90aa61fcc2ca41e9a8161164012801f075a07a4a0d89b5152e1d8c39e88f7159623d44cc8cb0952f1cf46988db1163226644e449b58ed21d7439e93f3159a31dc659899986d215541e281d11d6e1d424b7ccff0ec233923e6c16902c610f44e384b327e631444b788f50f9a263e6d88763196125be3ae876919661f3463b49478e0638d42a984568fe7116c716801f12e64b843f9893f8dd222e249dc04f07c5215e1e28e9e8f9b0f144cc886b09991d4e0e38071045a09d20b4c93b02d2058c39e8f311b3e16263a9845682d324ec0b1816908d34e7422d416990aa24ec0b4885701aa058c39e843d0b121d8c3b087cd0aa611a406a8cb115960744a0b47cd9eb2502c561859b03a250ac1699439055a1c8c5d8458990aa24ec0b4885702c61cf40ac843d0f9a116c0128023003e07a407a87530b1111a623485948b1303547ac893f03a241e483b8589258632a249fcacd0ede2c023e6c0d5138e502c6d88b190966154c0e8859503464f8c267416990ae058c396845701aa271ca0584b30aa616540d184cf10de1f340b480711c5924ee0ac816302ca115a234c5531566116c2348e2c921f0cc4515485782b2058c39e885502ca506c3a9934c90ab058c22b484f8dc21b94307475388b638b42a98595156611a600f897282c711a464081630d1a1a2c69f846912de1d4c0b18469087a213c2cd885703a2243c03a88550782350c726851f19aa1d8c62b490f8d16341c3b18c6690af1a3457587631579213e3448d490ec631f23a9c1630d1a1a2c69f84690d124fc421e8a97169a2d5c49f8b5b16aa01d42cd875d16b21d845a9851f07ba2d141e0846b20b6213c3a992a090a308b448c446982c61a2c346843d1a7e11a44c7868b0e964cf442888571a2e34ac3b18c7290af1a2c344874b1a3a36ac03a875d0ec2215c6d48d8d077e147c67548518d1a2b22234c1630d1a1a2c69f8851128e24ec23481d1078a4f245a8889710da243c3b1875d0ec225fc2918974921f25dc3458523121e26c24bbd357139111a60b1868d0d1634fc3448469136a1d8c4bb44699276) (q (ReplayFast.packedGroup 6 0x37b44594f398a1a273ea178584916722cc75d89ce961b041c09a4b018d124f7a577c6b11ced2bae3b18aca95ab2c645758ad515de2c3439884b1160248fa75dcf39286136a63448ebb04ba172ca218eb5257636a2a26c2890516513401354558586009aa29c37b06fa283aa21c7030d120dbc75d85cf04c6502c83c86cb20eb0a2c0394ebb81060dbc3448703288641d475a83ad0ab23aec22c4b5786622d5a952c0f12549514660a837d1775513e05d8750a0eb0dbc3449075054e09ba952d2a505d20aec013507586de1a24381828300e651025bad075167929d653a8b74a33f467c3ac917aa3a3307c8e88bc2a8870dbc34487032885513608283149e7308641018fb4969b3ce45a68a91065e331a8b2cfd922ca083489d544b896a15ac91f5449946a32ec3178c64a88f1d84514544582ae062aa21c73928831d44a1fc555281550aea158c84a87b33fc1df8d54a877319463b83bf190d49063949240a873020c92b543581ca0baaa19c6fd062d2e561bc837b172950c689493131f8150be2638544975730141be8baaa85729641978b58a8530dec1bc8ba2a84b2f5461591d1190d33f667e849b1a5d3d9e7b38229044a084c7d954178186031437f54118d0e1ce43a854058e161c5a961d2c3225208547e04f399e722e2a705c55b1c15422e391908aa80727dca018a34994f194ca054a7594ea329c1998a2896eb2dd44f58335166d4fe639a9184a7db2a341978cc2a6d31c346b352c3841e089c7da4909a0ee242295dc6790d624f9c3818b278d0e0dbc39c9078921324245938b41065227d283cc5550ea141de83b9078a4eb1c943085237a6d20b32881c59b257543360a585449cff093c488493d927a4752716c7131ac9367e5dd8d198ec62ffa641c1d1039e2762635c3ab080d22ce7d5909721e643fc88388b321992cae3108db4963718dc31c863114812b0621f8d0a864f0c9c28b816890a31cb4595450b91961cc2193c50b0e5a3cc442882bf05721ba4155850b0b364fb43b48f531902320c58d8ac109660c9c5518ba903a2367a560cac1175e31ac0e88d1896372cd458d8b2f09661c4493a4c838e7a05a42aa86e906d21d446408e2c90a3142c3968f310a161da428588510eba2b32428cc830a164fb473f923702d21cb42aa83690eba271ca0d885103a21a2c28283bd078611e463281632586161273fc7690e0e32041b48e7f10a31cb43ae89c710a231da73fc1691cfe1d746498c770962440c12c53ed92da142a193c59b064d320e7a9850a962318e4518450b8a16320c58893f89eab0f149f64b118e7a05a42aa86e906d21d4464082bf057238b47aa941b1622271c9fd81d10a0a35b61e288f496232c446948d8117ee32fc1e28d6ca7f3320c7ae4e2d82d2052c0d692ae9adb35b4630d1e52749143e67e876318c1142e287850b1e62143c9fc850b280a05a473f83691c5a271c428876318e95016287850b1c9939fe2bd8e7ea7f3143c2858f3127f24fee565876316314fe691b8e4d1eba1a2c39e88d1138e506c0e892c30a0a0f0c9faccff26971d8c63145058a0a4e92961c50902d1372e2108dd28a17142c0b4450f8a1e320c6e54e2d9b1221446984dcb86d2393491b89c71e62214447a4c99839a2a42641c52302d1143e6418f3106d205a439e850f1eba1a2c46892371c5a01c44e393b928361d8c5658c9103a215ac64c81370a5e21fc8fc88931b953266904822d23f2186c96147178e2a1c5c5ed450f8e7a2c646b78d5509623d7434588d11716074464c8cff0786143a716c68b197b38b48fa4c998a4205a2641c73d06d205a42aa934b197a326464184b302d21cf41b48555269622e409b851f27f24fec3b18c8f18c215ac1e193f50a5d4fee67e83c310d218ec54753f98eda1d7c63283c30c6621a2641c73d06d205a42aa934b190532660b483690aaa1cf491b934b19321d8c9f8c76d1b0d326664e875f19314fb61e18ccca7c70f0c9f153eb87824f8e31d9282a25744ac40753b9896612d469952cba5964752891d12305994ede2d793b6864f1c4419352658b62009a91dc04f07c2476e01281e4a243326c1978a6aa20718e451a4e579cae223a0b4c169281539c634584829b97186c8ff4d9f878a4f24a0993a49a47348c4474ccb836e4e6a2dcc0ab0d824c1a193c2ad064e1df493485b911920b342dd873099031a2c3f94b0190e22322552c71f27d524f66408f468dbf1c7415686de920f074449e4695878a0f0c66543f5a8264f220b4c1691eb2144c91d8e7107ea1c040b483690e7a241c2ac87510d2a372c6cf9265072215fc9a6843f02c614640f191210ec62c045528a772206339a890cc89195211a42b59120a24749147a35103852218ec88186c722452dde0e881cd13d5241e91d8e7107ea0da46e58d9f1a8649941c884b3087e241c15f8850920f166c9a68391120e1d8c6448bb10ad62dda483c907195137961e283c31991143e2668505a8263d1a1fac70102d20da439e87610ede0fd42ac87510a1e1a546e58c9d18ee367c21f923b0a0a1d843b78acd1686074464e93fd0afe157c0b181e32241143e1fa855906d21cf46f243f58ede1d847388d431b9648ec64e8c771686367c56691db078a10fc2cd81d118ca170c28783f5111d1e1e3c3888ea76b10fc88b4e7186d21cf42ad8de5a6964f9a6e5c5131ce1) (ReplayFast.packedGroup 6 0x24e141809304961e9201bc03717092fe60dd824482cb05945774ba185720b925adc2790d12169c57786790d8a3aca5a5c0211c952b066ab8ac11ad12c4e1dc84c883132c4c0c44ad5875a009a459c4590b521ef61d685d88eff007401283608e2f02bc07e416582ca114a353d43d1a6113062478de6834f02840d3444398c24caa1ced1fb00e505d6a05851702e905ee38193650e0651542604175a88222cc54b89130d121ae4381940b02ea0b2c1b6907901ca1ed40d6877f00721f742aa858702b24afc05f81871df2496c3dd8797090e103c05784ab01ae49ac42d4175a81615544598a970d121c0c0bd8321169a24241ce85d90df21bcc37d85a720f205d474a875d086e2d342ae854108850e76381868911662a5ca05817b035a15543de804703c216ac2e9839d274216521cec04703c206e40129355169a1554489873b20f205d40bf89b70b2a1574202857b086e19e491086c50eba50ac3b18c7518c632e464883bf07e6422487390cb22da44fc1ce8fe4886f2d343ae942b16aa1d8c6318b41182a4c1465c430595060cbc5bf417ba81615543de88b3152e1a2438183050bb2176c2cb86f30b5216ac2d39079048a05d40bf817b086e1a9c38b875d0ec631d464d8c631682305465c8c85077e0abc38984b324d11c5e22d8e468d4f116c23c86a716322a445c58d5519fe34c46d481cb077e43f2353cf31138e506c3b48acd146a31dca1d81cb27690c163de804703c2009418244eba78e38b2221c9c70ec615ac6484437848a186c37d86f90aaa161c0ac85410a8a1574202857b08aa01fc275802701a204840828201086e2c645488b8b1b52072c87d44378716244c0388ff308862b5439884371196232440c887128ca1a9c5a181cb14691a9e5fc91551f7e454c20991d089d7186c37d86f9122601c43ae802701a20484082838b04021c5c221843728522d0451981cb159510de85e8fcd225e4364050818f17410c7e18b8121063d0c16a0585550f7a22cc54b89130d121c0c02381e1004216ac2e9861b060a10dc3a189b70b2a13ac02389b70b2a15743a181e10042071c26491fd0e122d6c5a587311b1236e45c58d5518a633fc3538d6e96b71d743b18c9b18c62d0460a8cb9190a3244353c4b3265633c491f44378aaa41e435387b2860b011c30d81e100424d540e38555122601c439d907902ea05fc4db85950aba10142bd8305026a04345ad86ef0e120c442a2844308a219e4362843715aa2d2c3988a911a62331c148943d22bd2d6e39d8047248247f2182c55d0e76186c02381e126aa071c038833f248247f42a28709060a110c22886790d8a10dc56a8b4b0e622a446dc8cff1a62331c6b7829107e650f48b644378eba1d8c63a8c631682305465c8c8519222b2c1df82af07e610dc8d283432195110ea2b8ad516961cc45c58c531b52110a5a5c8cb11922024438946526562d8c5ad8b81267e2d2aa32cc471856307c99f8c2ea8af1d8c3ae8c63168232fc60a8cb9190a4c1664882af0b3e4c12920c53708f2022206fc36d01bd3a560849241050e3a526d4cda91631514e629837517fd4d9615b92c4a577113423c516f866a0cac5064fc79f8e45bc2099172a54b4d947d047bd91661a24381836f01061ef4a05855520f21ce4379873b0bb2116413192a490174ee44058d388f7b020c1b788b312261a2438185a90bb2076c12e92bb2816155483c873b0f4a514c3d98b4d08ae50bc3de87e10cce1d745aa54538aaa008c353d2470d4d51462f48e14916722cca20c6890e061cf41b49440a2a3191c8fc40dfa3c63ce406f50758e4e50c437f4cf7a8525142459c689116647e206fc0df05c92e3e1bc8b8e960300b402f49e196864cac60b49cf866227824b9ccf70c5a2912459c8b3048e012448986890e06171c2e789730112156c23783cf04f209ec3ff89ce92e7173c344870312e60db45808eb5281615549524b0180922c025fcc375045e2fe24b9d40b12e6145c75a4c978162325a4b9c8b3048e1a24a0586cd0aaa173c2e3804912261c0ca17907502ea25cc2ca94650eba0a14044828905160f3ca2b833f12123aec8a894531415519645982470d12502c366855500921c0ca1789730b2a05d483a85cf0b8e244c5a6828501120a2c14483cf28ae0cfc75d9151143b283450e8375146927e6a2989f913f545468a891070492457275dcebb1f564c4c879546396c22e0e530832f19212d565aa8b82a8c32d5c599945f86662892832d06516620cd44f2545d83964caaa2dcc8506f230a2a2cc31b01961bfa8cfd431062d36a66df822f18a522ce34488b323f12c368cf919a89e310542108fd089d713ac27891fc9167244c6d4804911660224237827b0ffe09e41e7855b0d121c0c2e385cf139f23443a8817502fe25cca05859528ae0cfc4e78ded0269273e4e7833f1619515ea1881c5004e273ca2ac729280122ce34488b30da1513606f8026916736a4459846f148d510e0ba8750916722cc1b68da90d121c0c523855b254b50bc3664f3985760af40134b0186da0f4495248b39602173c2e380490d123ce41e788b306422424a1886cd289a0a240e2543185825152a17d0750ea122ce34488b30d993ce66d48a46916736a458085cf0b8e012448986890e0602242ad83cf281641d43a8817512e6165414582891e72009c0e282c1067e))) (q (ReplayFast.packedGroup 6 0x254449281f1135150be2d286490ba950a61d9840aa807004400b88fa863b10cc18e52538d06494aa00c4511c894efe06a9218a65b028c9968060a77b121425353bb83fa07829dacf39004e0374172538b86ca0ba2573cae70ec22b6a9bec33926413a5615b8e94a59b1be49668544a6d30bec17e819d01f913ae38384eaa6cb16b430851538b36225445091530b7d3a5619b8e94a6ab17a42f091908483500c1208325065e2ef2120cb4306522ca211dc241047605a2982c0ab14cd4c0e02893bca487490c10052c98c06337a773c0ab0542129c431880482eb00b4058815b014204fc0ba805e950f3b9c2058a87004a0c2410052c585e6084441552ab8766483c79b85ad081549d624683a907ed498606393a29563067c55852538b4e19e2920c54b277520fe433883e998b331490c523981460182273c78f00bd12de05784b709cd02e605c80af099d47f625884e4a3bb0abc3be51d19f6a17a47e8515585660dd417d5153a5ba071c116826e9cb7396c11f8b509cb71a1c72d515183ce07948a7c36b056e0cdc1725101890e4c0a260c55d09814336340914e9c17020c70550bd86da50d2844c54f21992dc63498b709d0b1a3c7424887813a221a81ec685255538a604d8e2882cb15240b24ba186ca2e820b5c05302d5387e0c98e1e9ae312146b8447d80a6477223dc47d0e9611ea7bbc1910e2d384e20e803100bd22de9818417240622dc00a80031c253a4e0358f769be3110c0b44c6190d622549414b858b5e100a5b4c8910b892d6e489826c969f0dac3a84b35809a0f7a597c67905021862577ced708f12baea1894549593041418d4a278dde1bc406849e1825e0632471c5db0baa16a41ef41898df61bb418c4175913e1e2a078c8e30ab203c41b781750d121c0c0c4940a939f514c66348e5a25e081c7e648e381e20dbc0ba86890e0650fc4718189835a0622471c52711b71434a05477f8b561dfa469c729247110de9e3936881e321540ba80f1086e234ca1f88db152e0f3c34488e3009e422246dc0f1086e234c34488e3152e013c2d2864707be0eac1908e930de21acc30748d38d12238c54b804f0b4a191c48481e10e4e07f4359861081bf077c06f443781e20c8421b940b06da1a2438190790dee3a4a3b9c773066a273a3b9cb2d0666287a21bc0f1169a50fc0ba86890e06502c221877323e647d41de875d035a1654286855d0ec650ac6318cb9192210dc2588451247e1a9c9c588728ee7502c0788b4d287e1dca468c75d16991dce3ae942b035a14343b187728ef72d3c1978a4e8ee7318c65c91d1192212c490e886510e2493491f475791ca2cba353d12116d1162659a8333144d13ae15b8f1a897f1ac471686cc87071ac433c4251845e09420b2c57b1dc103c634491510e061a24a05844302ea059407891f323ea0f3c8fd88d10d4e0e0a078c1650e061a24a05943f01e20db483c873b08ae1622078c7030d12502c221816501e20e0e25f8cc716322a445c58c531b520a440e5838328b912fe3b49449097d03c6a05817509d61d5c1b680f1035a38623abd40b02ca1c0c34484430d4f1d745758f3128361d8c65c8c151466167c350822f28ba4b2433644eba4821a9ca0581650d121c0c39d907906da2b246f884430eba13ac798941b1c9a1d8c65c8c151922167c157926081271ebc049877a8d4f4904344940b02ca115c3818443287e1d748aa836d0b131a24381942f289e1b32221c73d06d241e20b2c85502ca502c34487030e7241e41b6836902ea16248f991f5077a11443538d5516322a445c58c531b12072c22146a78ed2321c4f08c61193916260b2940b0d121c0c39c907906da0da45ad858928761da435345898b4e1a243b98b8515de174c76b861b0b12331c58c8a9119fe36e4148875722d91dce2ec85d50c36337c2c48cc716322a4467f8db917160a440e591010eaf14343aac3f31add16263b484bf99762784386881111a61cc20b2d43f02ea1a2485e816507ae120a0b2d0bd2816059434487030e7241e41b683690eba1d5425f876318c632e43178a32897f12e439c87030b1207848fe87090b4e1a249a986790d2e06f40e3941b0ec6318c65c8c150ee64cac3ab837d101a201c5dd889b10e212fa3aac5a70e721c0c2ec85d507a20f6c30d8aeb28361d8c6318cb9182a40f4389932b101a201c44d88710ee61d543ab837d177650c425fc4bf19220fcc8964773a656201c98b88db0ee62e7c09b822d277e19e42ae86970eb5059634487030e7241e41b68164a17b169ca0581750d1242f42ec91f328161a24381873920f22bbc0e3836d287e05d40b2915324831d743b191d1990a318c1df8c74a2a70db4a0d8e4d1dba034c8a950bda8161a24381873920f20db41b48175077a42f48fa84510eba4556a0d87631596321460a903d0886326a85ed40b0d121c0c39c907906da50fc0ba8b8502ca42f45779153835a060c29d8594a29f1abc33c50d98eb2441a865c7252801422679c9088a07b2d040e58a328eff1a243bf424fa29e43ec127903ca17b169c57787bd8d12176402687bca1130db4072937d1d251ef634487bd06c12a861bd837915413efe30992750fd5392e321862b150927865a18a35159a072c4f044bf897e4b120c4c1890ea138b613c827f0cf1355e117834699e34574824824f220d2e16027925307bd) (q (ReplayFast.packedGroup 6 0x2f6442688609beb3fec08d8ff69ba300040078dd0895b17ec809860b1ffe083c2ee828b050a1ad4803900100da06dc97c88fb0fc64cbc4318801095a403c361848525c6403480287eb09fa04b44a08f7e895b10341ff85830b0e403c3618485095a403422e87c4984338c47bf49419d823fda1cfc487128222d442292d710b20fe4982839f002e0e8422e8c212011250636080ab090e1aa43328e0907f24b5c42e84ab0b0e25046fa4e09873e116c29d8df59ff2066414390069843228c80986c1090e4ba422a853b0cca3fe46fa81991ffa401c1438fff0bd2080c3548c2103e9311e1d0900900220e7c45190130d8202ac24380570f524d2454d882d0fe2117462386a90bd23ffc6fa8ffd1e1a4aba451c6c10156121c02b841520c6228c77e8227044a083c7bf90051ffe04b41438ffb200e064ca728f01073e00441d487a915364034416845d1c12539e3328454a9cb418c4518efd044e3dfc1129005025a3fec1078fff050e401c0c980ab090e015c96b94e1a5be01b4957c2812001228e4518227044a083c7bf90051ffe04b41438ffb0726401a451c6c10156177c20a84871146217445a84ab0ec21ab2451c6c10bbe105445187690c89418e20a848710021ff440292d7108a218c7808e09260a311e1cf83a90cca117422a900c823304647fd4c3f987e404c1098bb4987f2ed41028c0d960e3ff24eac1b713aa402c9d8820b176b047480249d5836e10c41ca8ffd040609240fa85dd1dae4034333900f0d8227525d9c4f7080517e635d900e8be717e42f94b9d8d164aba553caa720c52e6e5da8c4706ea2fd255bcbef19660dd461f4aad955a2ecc1be8c0c955b0dec1bc8b9a95572ed41bd837917392a8e27a94e095432a845518aad06fa2b32550caa115560dd455b49d5815627524e7ccf7139d302e5d8837d1815538e75e8eb708ca3832a70c4ed0dfd537ea1485111dad05c60b88750a9bb32144bf80d5168113fe27f86fea9b712d4296508da9b64234231900ea9b7119422f900c9423029450893bca9b30e8478054d78ec22d32a6ac0af2551534e03692a8a9a3045418d54cf8912068444654cd809e0f92a65c04501e9532622f93bd0cce216c8f78446a98f013407a53bd88be4ef2a62c521281535fe0cb92030f821f5407e8d7f027d530e4a184a6a90f0124a4353658e3e1abc9b254c19e4a11f487cc01507ed082610491112276081c7ec4209a1f208541048faaa1f343cc1108fb48453530487c82291f4d530610e821f1f7945967b392c322c92e661bc837b1731511e3b19446925b1d8449654bfa97252f63b78761146952ee066814ea97328a43b18a76971f0dec5c754b797aa30ac1ba8c86985f30bc5ee8375192552d64ef8469145552cea598c650ede339aa59c7630ec2316aa58c33b062952be0218066a95b148c289857ea423007401283e2a3bf0cdc7464d498aca1392296c43f1a9214b2857c68b1d5541a634991dea0bf1bc437d860ea04f484482f5023a04642bc0af9068a04b057c8125021a042409aa55c5490a8952a60ae81a8a94f4b5c1fc47c98d1e1f22a52ced708fd0b2601280230591528e34785d2a7031a345594e9f8aae0f5c9c08e84829b009c0a68e9ea9431d2c364549f8eba358aa4ec3c523cd52666fd94991ee5526e381870124f71b143314eaf84aa49ec2e148a79d5e229aa4cc4171ebd525e057819f01f9517e3ae8c9296af1c04a4a8b5717072e0c198945e96af1c043838b6116ae2ccaa4ac70111b53c3e29d857c98e702940518f0e96db1d7452d4a9993d62db40e68a98962f013c58b83e295f731cc57d81cb14dd524e050805e923f058448f526f8b3249bc2de5491832a306aa47c19d0e2d52360528e12a9171b943a28382a913010c4b054878e061c144b054858e02502a5bfc0d516fd520e3b18d6ea49f02ac92750878e36421aa40c28918a151fe19c8ee29bc31c141b78de0a8fb073c19282ad251951ee27787ea8a6f0ee429b845a95a300745685479808a0232a3bc2bb05c551d634885d495d72bac01347cda8621f32a39c1f105660beaa38cac7196a08bc60750d7814a028486b546f80a2028c4a6505b804a00741b4905a9bf302bc0c88df8a8db1d2c3a7827290930e8c2238849079151ae01e8088a7df0e741d680728f0f12cc2cd83c50b7a10fc3c35227a43a12c491350cd86fa0acc1a350b38b5a4332553d3ef154e057c85954698d1e176a26dc55909b550ce3578e22a7df0584553501b82c2056c80d51558e0e0b943a186fea0e31bbca194bb59976303c1be8bb4a0d712549f75067832602a43d450618e3607c48aa5027a04e402a80ed01d1ffd409e838815d20cd4076830815d20d52a9e813815b20391896312946914fa2a3430e8a82950329f44fa81d113b118fe0e581cd16f1189631f8a8114f6189453c4a9395262c840e58aa69527073c0e68a929503187c3188a808c7f18b431c863f1b4551a6a348dad0c523692a34c6230c6a36d2a33c63b1b5951060179440a8cb089c718545d805e017a03bc02b00ed515e05b80fca8ab14ec97454538eba298aa27c3b107c151262fb86fea883086402e543da50a1ddaa1dc02b00bd0d261598348a49f493c77e4271a00e3fdc7fc8fff04e2400284ad09705de4252a1ac15d006a01e259bc04103ce078434885d292a30ca41928b36924b) (ReplayFast.packedGroup 6 0x380c11382232026401418382010c0251220a1c0c71ff2041c7ff8287200e0a04800834301920d8c831806b003600840978ffb072621840a180672016041408e8057092a08048028e1f065a089460a865120252186803812f1ff60e4c507414380465414809811d044a4012083c01b020e0834a73820f1efe402c0a19012820f418ca9980c71ff201ac01188612022125c0838f7f11ba402c4ea85dd0bc2544c20249d591ba402c0978ffb00aa418c9a488031fe24dbc7fe90010506401c7a586bd2a260e5246ed0630bd23fc4a724107aa6601540638ff900d64d249368107201649fc9d84107aa6601540638ff900d64b7c3c68023020e38c4206840290c33b0402a90632a66031c7fc806b019603240119349100649b4430900711ba3dfc0978ffb1e961b0480748ddaa66031c7fc806b0046275480585e911ba54ea4eac4fd0816100c2ee840d27c9218683182831c12400480981b713aa4ec47bf8861201554ce0638ff9031e54ca430ce051c06218427e90130bfe102aa9dc121200954e60cc80ad004606dc1a1936f25f2051424687db0a52403497d845b0cca08da339c45b08aa15342a044ff881619cc27f553789fa102a796c8b5201d1a8e06480c7092e125424890112016403427c94288c1b181c30686fe8ce719cc7ba4003832202b40018f2d2a061a8aa9ac2892029543e24592de9beb015445a821105de20ac997919f032606746fa4119a00e06747fb81930231529e24a85e907f148e61069238a8a3402480583a1090e015c20688b504fe4054a288ffb04f609e413e8fff2002401c2f48193294e467aa28d00b090e402445a812f1efe09eca288ffea9df3ffc80581b327621f7c901932f092a01540978ffb201e22d4099811f29de40147fb92df05e6543aa99c11b1ff54b6e20792da88fb11f41fb5531803e050aa97d52b2a5b007c033552b89de100aa94ce132011549e3b688c6aa4b218c25248b5814a02a445a552388664022a90c05f000e0fe2a8fc40f18615476249900b092e123c80a900d07664e1a9b8c42126e122d645a8ffaa883028ca20551b884202949b8c489260549fe446800526e12186141828704fa40047ff900300da06dc93f80a311f62184210900eaa3306748cf551786d648f2a8ac4850746111aa89c431202500360069007040a0a1c7ff400d801a403a178c27b2005003602b812f1ff6064424380a92a263ffc178838f2a2a003495894e0801b04bc7fd819100ae4ad4006894caa2b04bc7fd80a903221f542c681aaaa270bc4a88c1b3040a07cc3ef932f24064b7ca87c00d2569087e7fe821f200953de206841f080a0eac804527f8bc253da749c5dd1767403c416c281200201b413d90030512405402980ab09161b043d4934f105a227c35486ad0cce1d6480690110b0a14a429d8ff91e5a0d0c0a24af3a02a1b0424580ab0bba13741ff8bb31fee014c0ce80131ffe0a0430390011efa213435486ad0cce1d6480690111d263cda009c19d00a60be400792df26464cbc00981f8801f00340078af2802f1b04055828705063ffc800801729ce3ff497c920b10892ece2008bb29d27543426e84fd1fee177429d8ff924fe400c749900ea4ff09ec13e8fff200e06dc17c927e9d2702ac749527f83f249fc90b525d8d824972a86cec1202908ce2488232aa170e4c44687cf2692054c17683071c4a20d47fb83411ff24aa40d380ad2a0554260c881931fee0c3c80355078d86403a953d2a70b05541621886030809540e0ac814eaa03064c446528f871e064c036894d251e4d7c0ac883507023fe41a0814ea33f01b496f406580ca3dfc048810905da0484802900f090e1214245900b201a405471e9429201217743058e131ffe1e24108926703ed0196807811d0212121c242848b2016403480a83b328521faca7f87270c1601948cf525183e6494471854ff891653da78fc9571e3d01767028e03288201747fe8029037200c40138957201153f61c6819d200a0c1c7fb4a37946e53d62078dfd201128de51b94f5200553ee1b48e18a9df0644a774a37887a37f423d8f41087204cc5838a37200a3ff410294f984f63ffaa7bc28b202953d66068439026640141cc8217143d53ce099900529e30e640d554ef823e3fda623cc47095553b60528060a79b02ac36184aa916b04bc7bf48458492080c1504805802e3ffc0dc80ab108a21644168805116a4b5c426849500ae105c2558c470bba0a0480082871efa401c0ce8ff7279a08041839004a79b088c1c682a4988f105c24a88ad279a0fec623900d0ace0e7c80854eb87520e8c8059009085652baa74c27d20054dbe036936ea9cf080ca72cffd201e005e8358f7f002e082c982c1332009005e36085e9092a4c1400b8801116a3bf43b186ac802f17a424a92d7265e0fe400b93b0a60b41ac7bf840d072941ae055820d082e41aa971c0a7032a3822957c487201d418e055900e9e030a0c80092f90fc620b435486650cce40345ecc53b241d218604785e1041e4be43f1882d17b2199c430900c97b32f64760c48b201d19163228769054938262f0820f1d8201b47044ec191f606dc704c2832001218610786bd0bc2025480788a320160ecc4308e09200e0a0c80092f90fc6218c41693050d521174a734e0983420664808853b1ff121861d986bd2426116c22e8665094e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3447fc80cf004208049bf8e92801f032c7fb800f05f208cc803400f8122402c07f90150bd2032c7fb819f09c202b4796800f264508ce048900b01963fdc0568283200201b4796819f09c23c9207fc0ff028b09fc80140ff81963fdc0cf809120161384056906301fe40540a18f2481ff418c0658ff7033e024480584e10bd2539c07f414380da041e142900081ff394ca0183fc81a303fc80a80d11ffe032c7fb819700d6024480580ad1e5a403c2438233255103fe0688fff01963fdc0cb806b0122402c24a810701a23ffc0658ff704fa401c17c8f2d01fd041e46e900281ff02440a2900a81a3034483182f081a3034407f80210286041a07fc09120161254a9a40d1850e177480380d1202617dc2fe80fe828b1254083c0cb1fee01ac0cb8103815a4aa207fc0912016405424a80cb1fee065c0358053015a008c13d900320c60a049a787a92002227c41e8343028a14a433f845b201a0ea496983fd1d864042068c0cb012204dc30d8289144e417c30786f901a102461388f7f01fe177404880cb1fee008c0838fff05f2401c081808f033e4044141827d2002400c0db820d03ea499c3c48e31081a54aa081c0cb1fee02440838fff05f2401c1388f7f020603fc2ee827d0506400c8009063041a4dba083c2711efe040c07f809101963fdc029860b0c0609ec14090152026400c80082870d7a418c1139007033a041c7be837510060a92138c0ff0bba02440658ff7025e3fec0c88293200e0be47ff827107fe2eca149c27101963fdc0978ffb0322040c218900f202622d4145827d050e40548018e091ffd09c600d8066846b403c2449010820702440658ff7201e122c80a81031ffe08ce17c81418516401a07fd00f0046102c09388b5004610140658ff7033e122407f842f1efd03fe0118405081a102c26e80cb1fee02b407e8f25240600042734091a01e008c048840301fe049e277901081ff22d40118091080a177420184c309ba032c7fb80ad1c0a380c0cf8489264601ac0078ff91ffe03343064091881a03fc901878f085e3dfc0488fff04f6400c80790631c26519480492c92025040e2459534812310bc7bf80ff24061e3c3db926d081a050409390030122040a093c40d024e085480984292a52403a093c12700c105061069239024f00140f940ff881a032c7fb8127200e05040478095033e06440cb810320223fec7fc9003025e03340678f7f050e3ffc10680ff0466403a07fc0cb1fee02b426e80fe8467040c80180231c0a380c20585dd0c0a07dc80a87e30d82218c953416b8b0e160a0a0c0cb1fee02b495a412781963fdc056819d2569040e0658ff700a602b4011827b04fa09e47ff90072002067403681031e5a4b7a083c107200653e40658ff705f206dc0839003033a01b402980ad0046040c3f6882725be08dc1c386a5021709fc80a410781963fdc0ce806d00a602b4011810b201a041c7ff82f902064b7c242900e820f380c70281071ff20334067860d0216403403684ff092254d2085c1071ff2033c066806d004600847028e0302163ffc306840b080a13fc26e840d0286032c7fb819d015a0a4c3d887b724064bec0a9878f07020e1c7128ffb025e3dfc0938237046a00141488060824f1a94a9a410b820e3fe40658ff7033a01b402980ad004606dc17c81030fda209c96f823711ce0e041c3866505222f6441590110fbe15c4901829282074ac49978103142a4f3a083c0cb1fee06741b9822d00a602b40118137020e051429481411ffe06dc0b5900d241e19941388127041a083c0858f7f202610c49c3416b815a032c7fb819d020e0514036852902823ffc17c816b202206dc02980230466102c26e9323242e11046e342338bba08cc9e790150fbe12b49af8e251ff5050603680cb1fee0674029822d026e05047be884d0512405427f85dd0c0e180c79b9013201a1af433386a889ff032c7fb819d015a008c010840b09ba13e6991814385da08020a0c2890217405424b8491202240349558f370df613e2083c0cb1fee067403680530f8225340838fff05125432083c7c302a61fc43df932f036e0be446a81f3052220d2065c0ad0046381470180c70192032c7fc806b2a66041c80a827f05160a141449003200e40047ff9063068601540a0810b201654dc80884ff201a4b4c24792068217041c80a827f20060a247ff81430516401c1429001021620ac2f9c2ef2a75050e106820b176a3dfa085c107202a0a247ff8055018e3fe41459007050a40041a181b704fe400c831953300d602b401187db265e4bec44f92df046e0514246866502150506083901505123ffc1429001036e09fc80190630516401c0638ff9019603247028e030bba18142f9900b2026083ca9c814103e9041ea9980c71ff201ac06580c91c0a380c083900304f209ec8008fff02861f6c35185dd25f230fc7bf8215202621842ff900a90c33ffc02a849510c11a8e083900304f63ffc02a9533018e3fe403581430d462186796934e8287031c7fc8107200609f4803827920020d0c13d8fff036e54cc056802325f6227c11b81450cca199c085c52908b64032083c0cb0192008c0108e051c06041c7ff814320161834205810b0401050e0638ff9020e3ffc14390072a6601ac0a18f7f00a2125401080c9019621840909005071a493c80748619c0a) (ReplayFast.packedGroup 6 0x9fc80a800d1efe09e48008f2d25f2499c3c481432016125407f4143801a3dfca7b800d184103fe20c8780812b00347bf821529f100360a18095202a054c0a28fff001a404c10780ff2016178c04a9015025e3fec142828b2002401c97c920b1e95054e006901302a6541c8014153812a042a0a1c0952a69043e01383ab07664024806841b277903fe04a901504fe400c0069013025e3fec144828505163ffc8009007041e06dc07f85dd03ea4cbc40095071e9503fe0978ffb012a4054145900703260a14800806d04fe400c006901305123ffc107805520c6403c3618f4b10021ff4997888d1056121424482f9201a40447fb83b32a6d02560069013012a17742ef900b085e03fa080c249054103fe0f58066812b403c04a900b001a404c20a80ff020204cc1ca821f147d040604a900b001a404c4519003086a514207fc09520161a5c00686132026228c1784095801a404c0078e051c06025407f9003041e086c1128fff1ffa401402081b9004e0eac1da83b7166e0b5c30686ff04021ca454340ff812a04bc7fd827904f6400413e8fff00da06dc61f900700aa3fdc0c982f9201e07e445a932f2a1d025604a8fff05e202547ff812f1ff60a1c80381930726403c245800d20261af41478697201e1b3c47788ed249d02560069013025e3fec04a9011032a03fc803810f2006418c35e81011e95043e04a9011025e3fec0ca849704f2050c80040ff892e0034809812f1ff64b8ca744095801a404c0978ffb01fe02540c9818f200e3fe42fc8f0081ff0034809812f1ff603fc80190630d7a04047a590071d823822080c055001e20043fe932f1c9e07d4979900d03623ff41d98041004d03fe13c900104fa401c07f82ef05f2401408e8ff681ff4be43ef935f0fb647bc007810102a6043c07f838682a74be43ed92fb036e0de411b86a502873cb49b74101801e04041c080ff9ff20d040ab85290a76403424894eb1185034624384150bc64f3442e92d7265e2fc2006c0d1202a003480584312a624e1a006d00f025e3fec51b900d023e3fdc00780ff09ba1384808800d00d63fe49d1853b0afa53ec0ab400d801a400c08f8ff700a604bc7fd8191201e22d4243888d0f9e03fc270901109ba05aca7940ff825e3fec08f8ff7201e22d4243819101fe53d4a6040ff81a2050c80a40d1801a400c0a9900b201e03fc7ff94e701a1054e0998431201e122c0069003116a04bc7fd811f1fee06440299005073254bc808858b02a61f5c3e78803111a3bf4036820b20020a047ff400d825e3fec80788b5023e3fdc0c8805304fe405424581a702660e5403390051ffa007c006900b2a0a3ffc1799510801b403c08f8ff707d203fc00694ee834f37f4807843128a1054e83194f0820713dc80540ff87d204cc802827b2006034410b8c0c81a3402c0978ffb090e015c45a80d11006047c0998ff7200a06441cc88eb269103460978ffb1dfa0e6498240cd916a0a1c1408289200e400480a819d00da543a02ec91b00ba13bc77c9009285210b4018900d202609ec80182270d86284202ec40d08420344809400385e208b4036950901420bb4028800f051e000c1138219019a404c7fe950b037201740a9805f01fe4024027810282a7003c01480312012040e56a92c9201a1234805405d87261e2402e88230682389207fc40d08265474805901101a3180c77c405d801e1e243c788230faa20d40d395031ff1000e800950905da400c831800f01fe401c1c980d102060c1c18482ff1fee01740018a56820703fc066900681ff068c02c830f060204d2068d50905da418c0078341057e389441381530f1a4af402e83131fed0336801900503460bb4831805100b2003c94780650269032e106906312c502f67fb819d128102462d385d8802f0eac6884013832a3dc2007c09120164abc00780bd1ffe024480580cb1fee3cb406690150bd2004c803827d2006005c80740cd801e02f47ff80cb1fee02b41458285200e40040ce82f91aed003e79680cb1fee13740079011019a06447bc8ffa819b02f47ff809120160334803827d05060a2c8019001202a01b40db85e929ce23ea066c0cb1fee137405e8fff05f2003c80880d11ff20334037900d019f14ec2c240cd8196040c7fb40bd801e40440658ff700a60a04143827b051240048039003202a01b40ce90630f5202f413882931ff6033426e85910af903361498ffb025e3dfc11985dd01963fdc029827b2006418c140900100da0a1c803819d25be4b5c0688ff9019e0334048900b1c0a380c74983fb0e4a106407f4293801e4044140900105124054036827b2006418c0658ff700a60a1c803819d0f5202f4138888d0f9e02b41c982931e4908ce007901105024004144901500da09ec801906301963fdc0298287200e06743d480bd04e222343e780ad004208cc7fd839309f20a4e0ce84dd089615f2138c0d11ff2024480585290a7622fc806423385024004036827b2006418c0658ff700a60a1c803819d0f5202f41449015001e40440688ff90122402c11984dd0b223c3c2be900d0a5222fa119c27b2006418c0658ff7050e401c0ce8281200201b4056802109f103fe37f85f72025003e0078fff050e401c048900b015a032c7fb80ff15624ac40078fff033e014c79694e081ff003c7ff82ed01963fdc0cf80910aba)) (q (ReplayFast.packedGroup 6 0xe7e2478f3a868f19b48e98346873b0a14145835a870f0adc2759264870303040a84377808a021a1b9cddd080d0d0675482e88613131c26291e285ff1c1c79c839d0dfd08a65ca8bac84270bfc30e862714790826104821304510bfe51f863314f1017602e863d05fe18dc3158da285ff18f417f8dac860f08241148211040a3eba180c6851f390bfe2db863d16550bc60128245050a2482177c1cf03e60b5216bcfc122c610748af42a5a9b2125494f429f8d1a2e72149c02100360792138c3bb08b108de34591d6846b1ce476c42339dd21f92112c36b1e720ba210fc3c50b7907e635790ae83ef0adc19b80e905cd07d61b7818683e749142e041eb8b5e100430741b5a2fa455c1a190c6834f073c946416b8e5a271a0a9c36b1d390516142826c82870eb422d4141a6ea0d6a093c6ef0dfa0c6208cc7032661043e3408e77289e19da085c0d5262a134a083c73b0a9a040e3838b4e81ff1a442ec40f9845e4332066c1371cb1032e343823f0cf902f62288c34812b11bc67540658152313202ec93519e624dc67d400f8e6a0cfa006c2b9271500162c88f0e80070174805800d1efe02540018fff041a032c0028ff7033a401c1459015201e1b041419001019a418c05e87890f22499c401882b258a4be477e82a1108a03e480285dd048e3ff4a14840b142e1da492a900d08f63d0419e8d0a800b0334807806500ba402c04a80031ffe00347bf820d001e043417680bd0f12499c41581f303ee400400285dd2852285c8069009050a03fc80a40bd819a403c02e900b001a3dfc04a80031ffe083483180bd1c62402420681018756100a066c0cb00ba402c0668ff7033e049a066c05d0205032e807806500ba402c04a80031ffe00347bf820d20c6032c8048031083a4c0c6e8806f0bba537c80640cb819a4004807806500ba402c04a80031ffe00347bf820d20c601441d580cb25be01bc8068283200e0a1480a81010bba2bcc6e8840d0fd5040602e900b00063ffc66f89050bc2404a065c0cd2002403c02e900b012a032c20282830806401c1428af2819b403c032805d201602540018fff001a3dfc106906300a201b49b792df0bba1e3405e900907561014065c00d1efe02540018fff081a032a05ec031083a53b2032d00f012a000c7ff9063001a3dfc1068065017a53fc803406580ba402c0078065021a13f411a405da01e02540018fff001a3dfc8359015020e000c7ff800d1efe0254835901500ba0502030c53302a101760018fff036e01b4243800d1efe105c04a820d20c60144925800d1efe105c04a80031ffe08348319251033a3fdc00185f31ffd000e04a9063001a3dfc028800f1c0a380c1448281050e4054800900700da403c24586c100ba402c20b88a300c2404c7fe81b9100a000c2ee8601019a1ab435482230eb2199c8029011201a054c1cf92db2011000e0068f7f012a418c1449015050240041439007201e0174805841700c23ff44519013051e000c036800f034e4f5480480310202088c80287350cbe198434486cc820300347bf84170916418c085405d8006403c14090010512405404a9063001a3dfc02e92c90c06402476b8143201901760018289202a025480786c1051e00347bf90130d9e089c2108a4080070a2480a8095201e1b042458281200201b4143900720c600347bf800f081a01847fe81b900060404805842d2026043c808805d0bba0ffc0ff810d1fee0674416410f801a3dfc028800f03424dc4446802910b2043a080c40d0916418c0068f7f1146404c06685dd27aa0404085c14526061e44a7e88031df904060068f7f0062548a066c8a320261b040858118800700347bf809520c60a2480a828120020a1c803840d00c23ff40dc800f1c0a380c113822320264014216900b000605ac3008152800740240068f7f012a088c8029063051240541409001050e401c20680611ffa403c2458051074204049ea8003060e3fec7fb80cd25ae0fdc26e84e11ef24042080c00d1efe01442ee88ad02424b5c0668ff680c301b4028802f043209240da80610f121e443f488031e1a239c080829f06ee1a7444641a78372013c2e793d5004e197c0f383b1075e1c8c15b833922a905ae0068f7f001e3814701821904463ff480281b927aa0c240a9c04f0b9e2bfc78f4119a0c600347bf81450052001c018802f115a40247fe883b0b9e06e440181e5048e0a82085c6c1090e00347bf841720c61e243c9925f10c6311a04ad00329f2403c80180950916042a04ad003012a05ac800900f116a00347bf805102a601b496f932f279e0464108900504fa401c17c81211fed054e0068f7f023208448028153200504668018279034e40148079003012a400497c932f200201b445a800d1efe014413f827d202a0464a8741a7a01e400c0068f7f02d6400413f827d202a401c2458df482d709e4801415384fa04620a2c41729d903fe20e908d14220e8ca7686990f1220bc2234095a01e09e445a8095202609fc80a827b1ffe17a480585dd01fe3b5c806800d1efe40040a18cdf2011050e33384910062107484683a3109253242db8b9681ff02542169012812b53e404a85e10215025604a827f202a186c0068f7f01fe09ec7ff861304f24004796827d00da4be4803932f24ce1e24718800d1efe107c804891b1d823db480840ffa9f2) (q (ReplayFast.packedGroup 6 0x3f5c2c58fd499ef104c87647bf878616643df4cf58c464ca2679c623268133b62a4823499bf121c1fb4cdd8a52114a66bc36f01061a4c13b4cd1811e017a623c1950351308e2a48594983b30748854c1f84163ea260ec5e922253066346810297e30d9411b4bad975a2fc46d2863b19e92fc6317862319dd2eb65218a7d0c422a0a59bcb371832127c60e4b37893612846114b1b8b3218ec5f84b158c46472a4a1d3af0ab61d3424145359286182c151853495f704bc2ca4a9995f62a6253dca7b204d2bae70892eb0aa608c253dd02302c2056c80c4a25944a41440559044944b027404f91629287100c289850d1e7d239e829816121c11fee3fd82508c83190458d93c319da190c53d46418c8233eca338a8c8c8319049e186351485125e245849709224712124c249205923661f183df0d1e2362064c0410192019a169c6a301aa0b4a03dc07b095111f620781b880235304008847c828305040ab435b86ce0d6a469c43f03d112566488cc70ad6326a195c29105362c52181c70f11cd01ee4a1807a85b701b4034806f208507ae3b28cae83730e8424a418991a62baa088c111031232441968a2483130cac1948a60823b1d94518411194022f6c19a8bac819310d40dc8041160e0624088811d166e311c18180c9056e0b6c9da828903d6043259bc11d022206e402093d5020a45447328b36831304a45838cd127aa06e41438435008245440998189166f307c59b449580ae125496c4cd1837210d45838c47008210bc094813306060a2482f4c4d856e0cdc18c44c78e761bfc262c4c7098a009a623c04103ce169459b44eb877213aa181c30305ca1d349444945928a24ac197897e970f4fb45c3477b8ef631d261fc487091612148df430383720c0c0f3836b05c93086661875f198d0a5e54689d9052e28ca588ccaf1622330a0cec19d29a5307e91e874d0ba530369e594c70bb12fc644a88411136170421282070be12efe1f99020828305041b1435786ae52ea4b4c41727a125265df8be707e62f5a49ac949126a25a257fc599039e2bfa5ecc5610abe336a5dac2f321e92ece0ca819f21252a7e41689f7039a073c54f4b9da3464d5489d4117822e4b3a5cbc48b24b91a761e585b08d371a6c34e4b6580da01a48204b5f814202648154b558aa62cf25a7d247004647ea59ec47f276611e2306c4b502721832595c36f11f12bfe31185c095e70cbc7c1434982720d2255bc349156342d44614aad96e20dbc12f82691e2a3ad461a4a878a1a507a443c88725724bb253ccb8f183d295e32588d8949709f411c4a39850209ec1364a378046007c07a4a27845a42ca50bc6b51c45285615386cc9423049c14387a6937f013c2e789be92972ef43ae8bba9293252449ac935129626024f8c75d19ed252e1be894a93ab02645b249638a1a144ca05434d90320d324a0ccf71b8124de85190970b7642721a4c375069124d61bc837512b924863b08c76920f1bec30e4905a2f64574360917e834f0abc0d348b1866222c2315c4d323ca18aa169d1e505a523ee2d3874d1d662f1a479c3bf021523be5568ab691db032408648eb829e1512473c7110e162f7246ec5170a3a502a46ad4050e3a2ffa400c1af02691f3608287cc8bdf063c400420f8e2617ba0b4c5f902d105d60c7817481a3083c06848c38652418245fc06d28dd22de04d9434916b12347c648a388be54523f2c6e50fc91c96243951e820f1a4c08343fd8d120ff20f5c72503d51e16326936481271e14049489f8d163752430c0a321ad212604c943a886f1cb421b48458d0250ca41dc64f16bd20d616194588b73122c2dc43618d120d82416c2cb120d16c62a692ba897f1a0425f44378e1610da160c2c10b61207631b881c9057103c7f0482799ae338c2b28cdc8ae715cc38b48238fd611fa402c1e303ce06eca364801813652a23fec5071d691fce0cb945680ef092c03b417380920eb423783e080c303040b980608fe314ec22d47a78dde1e9a3f6d35923191f9637686fb0de60dca354c5990c3e1aa20b4c7e502d11fa631d871d07e616640f885f08fcb1a4c3f947e38e3651ca3efc5ab0ba91f6e38f940705124c2a354c6a9243910c61f984308faf0dbc9c047c383fa07123e0c3f3244d1efe35493328f531fac11847818d2638d23acc599210d1b3e1e286a910411af63828ee48d5b154c2ca46a9a33221aa352c62f03e24522351c0d509a51a7e5aa88f313e20cd459e469b8d3636d43508dba8d371a6c34f8db28d3b36e46e086991b7d12062a6868f089a0f3c240469580d2014404c93608bdf167c35085ee8cff321c06a89808ccf0f4c74b463da55a19f2164c2c91bb918ce329860e8c570abc169461da50e0c62307c6890ba9183621f92cb0cd5181e09c83488c03166410f417b856e05ea2fcc6850fe5024634180908bef0acc9bd44a7a47a35e40748302860f121c25342a580ae0a92104c209060d17ce879910705f2425a2dec43507b915c634a8cd10782340a299c75f152113fe24388b689fb06440d444f9855e48da273c5a7017a1a3c048903d008e097404244c387a651a2256c61f1de110c638c8871111244b2214c4290862292a22cc0710496093a225cddd080511060108025236e1f241f14431947210a41df8a3c88533d9451c43ff81aa3b721fec6550ba90eee1ba837d18c9) (ReplayFast.packedGroup 6 0x83c9df89df20122cb2107c923041e25e20f5c1eb1665142e2858b4f8eba3e82285cefd283e288c388864312da142c4489073168b14845c74a238a2e507a0a9c6fb02a525c662b8c7f200e288a0f5d3bf12e1061ea0f81ad0aaa07ac1908b4501ca0db40c681871df604d42908912968b41dc0f54999879e3ce23e4c8ed23c61f22193c691020507aea0f81eb0a420c9c7a9434d90ce12c49bd859f18be150c63843278e5a03c20f5d41f0aaa06b43888643064e0d344cc836d030e3b6439888cb1122219c5a28b4f1ec641cc0f54b4f86da1c1c5f8868b20f20e2c5a7807293330c9c321941f035a0d3429087110e62232c4488867168a3bcc4048998968b132c62e92c11ba90d36388864301a60394290873111962244404921916724b045964327a83e15540d687110c8631bc645836d030e04dc2908b450a2e31f41938731180a3a7c46582b30699322e321941f0e2231bc2908b450e62232c40485171a552d160d68ef30a2e2d148098c7c98df039c0728c7d166251f45114c5d98fa322c62e854318dd404e633910318ad130e32a84c28b631a3c1e785b0a023073c397500f88ca4de236bc2cd0dae1cc2806cf3905c5335e66b82790701083e0f8820f1301402e1e88f38a0132cec803c59f200b07c41f985f0a00709ec14486cc9edb08349964f3b8e76152460c4a95841a45724ccca9514562b144cc8b38952b47fc234c469296a073454a4e9f980a08bc55e4e818eba31da695cc7d157a34ac5984dbf8e0e3cea070ce8501c23a7a1a8c73d06a117e62ad85f8975b1cec6df435586aa2eb246ac70f11a901de04c807689ff028427f47c991da1f225a8c36716a123b62d48f6c86170c2c476403d807a4b9272fc18f1d02064492d8e5e807b006c94287430e821cf439d803d007e5112800c05124ed3ffe24294c8870f1c1c1c34d7f816e35fa3edc6490fb5116614784588883007422040ed814e5402032c19500c9037e06f80ec9ffb1d7479b4ffb8d1a1af27f1d1af1fc6104c8d44ff988aa152a7fbc95707cb01341f24ff1a4663d7226bc6ff12ae135c59a4a79877a29e2131c2630111266e90e899a973748d47768d5895572aac5cd4fe1a03a406c81290b09f5f1bec15d82bd1d2f4a6c74b462d8c5a187c31c8a2c9c4712cc7114fa9979e309e63b8375184d03b61b68dd905d603b479c4da39b460ba2321ced90c853e868b78a35065a2ef27cec13923b135262588d489f1b1da47c5c75d17793e261568d989ca70acc729446b90a611aa7c1c75d1379366606a8d989eff03ac00644f189e23f5420c918c9efb201c409921e8c873aa43218b8e99b71d8c66d4f718a9223aa169c2af05a527de4fb876113d5347e1df8d1e9edb0f3ca514f658b4a4c2c1d58d1c9eab0f5ca514f4b824a16524b9c9731ea53d062b5922681c316a42d580e09e770db483c4f378ed226949ab4973a83e14844b94f2d854e0f9a5c2c68923f1024e039827d012525ce5c289730c3616947864f2985020a2433c4f0d8e4e1acc0ff86109e03077c0fb4e4b8df61bb430e4da78abe365a4b9c75d1c9625ca5aace5b0d16369c5aa4e058e7a381277ec7691c912fc639e8bf09de31a2c8fc4da78d2e4b1a487c5490ea1207648789ec8c5b32ac3168a2a83cb009400f81e486b30d6453f862d1b4d0d6630f863915090d5640e8359103a0d522a5c4b90a96151647580c10a893ba634086af0d913b96382873b09721bfa76cc72d298915be2b7831691a31cb44684ecf8e9a1b2a760c7450da13aa63ae8e9d8ed228d25c2c75d0ed228d431c8cb281c303cc07046138c262e143084e5b8d161b22564c11b0b290386070802685870b0c5644e03820a009a46bc36b056e453c19b88d705c533661b38e5a98032e3c9fa49d38eba274a2b0c8270ac215ac66c4b8f8eba1da46324b2f8aa6380a53cc55b165d0eee53c8ba714f20eec6004a7994f20dd45c78bc29d270acc727c22f1c9d39666ee92009ca708bc9ff4ce9855a12b21aac35519d1393e21f84b5027248c42984e25911e222c96e4e238272475270fc0eb23bd246611789189c17382c70f846108be412a70fd18308ca413a709cf8b08be11947c44e0ba0a24654231918488db11b440d48d3a8620c6a1c0c36f11a50a4e0a883810526003258ad24515fd1f9e0e6906f052222643f38b149c1322a444e4bf18e0e2fc2702c55506d24d9c11a83269c071a4c08145f98f0217e41934df589621c642cc92688ddf1bbc9e44dd598aa208462c4cad8e0e0db411a485790ae142a606c0e51de52ade09c8ab6965f0dbc0418e0b031610f46564a3f8b5a2cba51ec6ef23fd05363b5814c91a71a4c04182748ff741bc0e682910ddf1fec44c43598c72187c51f43558c5a28f21a2c59b087e12cc1e288d3104249a4435834526a1090e21f8ece83d310f40f4414d8eda316a05ec703029a1bbc05e414d88a2169c61a824328020d64910835507b20f3c0a644e781aa30340014359a8021144340835909cd2d4611f8b51019537460469293008e02426e3cdc706b250026e3c68508a2139e145867a817b1a0c1a885a71b7e02f4273435186d24c6a05ec0bd07b2090c1a884c699df334c7aa8cee9b7f15342244dbb806202847944da58d1647ca6d1c0ed28992ed620991408be717cc5da9095213135de1d083c69a23080c6eb4d039f42)))) (q (q (ReplayFast.packedGroup 6 0x183415985f7114a32e440d83488c1b311431182588bef0acc2cf85f7114a205443f88c31936388c4bf4607984a26346938c75156e343a299c1530e36202c29989671776167c3038bdb1746256c5fd8bcd0c1a2f82303c59f12820acc34c88a50c52181a5ddcecf1b691a660f8859f1c72229434c86079036181a299c1530a652c2e10093d528ed1c6e38d8bdb0e322fca38dc71b0e3a359257bc3db01212a0e6588a3315ee32124e0c1d71505259e0a98bf7197e259c4e04af795ee2b2a4eccab105e126ee4dd892a9347268c4ec4af7977632e46488c1505661c6c2cc8e5720dd2ad60998c709507399474b49bb9512276450d8a4f14862a0c117807520810c763838683121e0b749e9831d01211a961f986a4934729ac544892b14c2282c50d8e93149d259e57b8c4a85e3268c4c6899d12ce26ec4ad89c1277210fc38c82f095632aa45e98ab516160acc57b9377156235ea585cbc1179a2f845fb83bf1f392bde6c08ab71b652ad66228ba31872309462581f1087e01d4045903a9553276449ccaa916162ad449c8ab715ed2f4e69c8bd31a96296455b8c2885e3167c72942bd9f8e339c637407f86da0ba4342855b06da1bec15e82f10c7a01fc22894449b0b39e460a4cf79a8e1d8c627c3f319211d563aa8cfe938b33dc2ec4941982a1db46274607938a313c4a08bfb0c0e36127efc68f0df63ce41ec85d89fbb33b4a0546798dda19e27e1cd331a960fcc6694d6d9ada3932727c52327cd33be6908cee9af7393c6224349988a26ec6bd834917e5327e64f876d0ede363a727c9bb1aca35ec6938e4f1615327e64f876b195d152e7fc829d0a953c6e565897f177631d46488c1519363a4c65f4ecf8eda32e2306c6990c19347e37f92d111d533de4ab9396981702146d2498b877e0f0c4c5467985160a0c33c4b99878a49ba1a3c153139e2b2c65c8cbf1776331c1a38c1486eb0dd45cc8c0a99c343a420e8cf6987b33e4666843f19c130be60b82b31779087e1e29415043d107e20f8fe2981b407c567441f883e3f7420c91a4883f107c2088fde97532ea41dd4c038d5e42cc13c8ece975323bc5558f1b17261efc11443db87b6402a5c8d0e522d20e648bc437d97220df41bd8c0297232e441bc8ba893330f644cc4bbf926a0eec1148bbf1555301e8ac9115049a41522b8c5711a3d2e566a78c0d18510dd661e8ca906ea2faa4f0d46b13c108a6617822906fa2e546034f6399721d8c6dc4d478eba4d2a690cf631a42351a7d2cefd131d3e060a9898e97574fcc3b18acb00ea31d25c9d4b717560de41bd8b929a430efc1e18d209ec70f041e18d04991747246454c698b26040a5e2cd0d178a0dec63444498e721122487c73b121d3a7e80f93f285e30ae479c82f11d3d3c6e555862111dd3bb634086b10ced043e56a86b1021d3a7e37d8f39186b113c61a4347856608bc35083468a0310b42804dd585d600fc03347218e421cda68fcd1f1a8934f669e83bf1a2534b68a090a705e64fe2680c3c107863402695c5cf0cbd0be684f917b05f244da3cbc20b0fd91dde0c781910eee496c3cb4c7198e23e0262ecc5d151131e60278c78905734ac4158413083a46b2695d1a71fba105c8d24d0ba5d218f2673c41d082e45b2672c02307c52936672849b09422932672ca73093a2922645ccfb199a127c6724c7f93b218ec5814a3f8d5e28fa638ca7b040e3f82415c82b1fbd178e63f8fb48bc3342c698856b1a1d082e413820b18e23f147e3840f1f85177e2ef85e10bc6464a2efd1330bbe44f2546d0b324a6197a299c533151931fe8998417226d274e7f393a91fd9182e305840892df274c4b74bb5a1e640d41269126904f2ed44134c79a3b60f8a111c223043a0844878482798f23eea2b0c561104e2f646734c7da54647fa63ccfb7081e3ee2638c211176b2ed420e8417227d2ed65da9144800700b4015800298df3f0c2078fc498bf02840d54a79896a29e2541ca6107e62a0a543c7dd0f6a103c3dd499193222a1c210841b1f9d2a1e7ec841d231113c62788c5e8fdb1fb4543935d1fa9317e7ec919d082e464262eca4f087e29aa233c43f08cd315e4448864981b08bc5744c05893634b257ac9ad0ebe26c2543d339081e3f3a53cc3f3264d29468c9913d0bc6468a4c9c3c311024cca4c8d19d1faa107c8c24985a8123e924b8c75d14a122a678d93b720e905260a4802682a7054c7c6422586d608940ed892f05c603a44cc45578aae1c143c0466f8db213420a9c15315e919ae91a93a501a629e2112c1db0d260ba411286fb20f908960ed82e9044a1bec5b84341a46a4e9406983bd0681054e54381528a17148407843d58e764c6a0a9c76902a50d360d68c0c841f097423d41eb9322264c1f98984830f076c1b5892f05c60f341ea8f3882a73d4c3ae8fa10eba288ca0f850b03d614840c387110c861cc40a98c93119622a4433875d0d121c44321872d1c9a12c490e8eed077a034c54b8b8f041e0d345f88da5113e4c6421e86cd0d2e19ac337859f28e10d3646588670a86233c44d834d18e2288436d9004841f1a242ec800d0b2e17dc60b415383b648cc64981db119e226c46588670e2225c490e8eed077a034c0a980fe83d71cb4484850b283e061c38886430e5a145c29087311196233c40488671136083c0f58c78841f393490e83bd152e) (q (ReplayFast.packedGroup 6 0x1da459f833302390ff603a843f1d410fc63768907020a39921edd0f70c1a3eb2077c559003603bca2243739b1a52aa1acc12913c10d2672585d4868f035436a940d0e610d06429942c80f7027c03d42fd914e275217dc22907760fcc55542e986fa34ba16cc74f04ed07ae0d28c5481cb1ac436640b98866149a03fc07f01721bec07f80e5079e3f7a072c0b9056e01fc37d80ff07b63d4c7d7815328ea1bdc38192330dfa1bc4921836b01ca0b643de8dd51cee1b143ae840a81cb1cb4a05807f06d60bac1908f531e761d747a992330e5a02e415b8ff30c861cc4465886700fe1bec07f83db0d220dac0728341138d03963b48c86817301fc1b582e302560ba2048c3371af101fe38180b906da2454072800d05d2054c0f586f701221a0c03f863d0ea2153c97441eb86da1bec2d485ab1b4505560fe87c3050641c205cc0b924663d4a05cc0b90e5a055417d83fd1eb905563ae872d01720cdc8ef82fb02aa35e40f588db0e5a502c21b83bd0e9e3d2c2ae8769190e32ec63287c119250bee2d585a9057720548ef41eb9c3e02e20aac5d70bb21a2433040b98172003409587ee81731cb407980e10c86054c3328091077a0f4c3ae87690eca3aa47c68f5d1c9a3e84617871124661cc465d88cb119e23240f888671136204c17d82fd099a487405c86d915560eec0f890870be24da41f88a650f6d03ce46d815503d603cc42a82ba86131a0451f42bb86e62eac3b182bb1ada32c2178c5490a8103ce0aa89cf071607ac07986fb1eba3ebc34492330bb24a4c6358bab0ec6351c7b18c4f20ad0a76682807515d107ae0aa89c91a622c6403a81eb1b620bc414e8d55078a0aee1c589cf205e4a4c88a429d998e145c75241eb82aa03cc15d86fb139234c458c807515222ffc1c589cf198e1db46e08689246617641008db9252607c481b4155969e07ac42a829d02a90c0e34086af1d5505563ae830306b23e8477e8e4d0ed205520f5c0f303d6054c04893d30c362d3c1de875d06061cc446588671c9a1da490e8c9284e3239488341eb95ee054a079c0f3003602340f5838b139e131c079801b03d621547ae8023004248cc1b085970b4e09141a394c5139e0e2c04683df0ec634c458c8d5519fe0efc60341eb90aa03cc06e815305d20b9c1908271061216b47ae8c0321661abc422864f045a0a040f5430990aa03cc13880dd05ce0e2c18481530e720d2216fc19f0ae509c607980dd05d21d340a988550046006c2d3809127a60d8490d864b1a1609c479f40f381e60b7ca3c841f0716273c7f884c7898e0dcc5d5902e898f27246988b1905e201d4817441f883e0b7c07980e902a64edc263875d02a63e847ae86810d5e42cc422822d05023aac0f5cc011f7e186c0f544c781221a0c52b91b715aa285a20fc0eb05bd102e7d08ebb1d390b7e07982e7071621547f882df139e502c1b9852107ba33bc88a437385e21d8c519881b15950bc66d88c9916310b7e190829d82a63d748598ee9045a186c3278c0103d70c0c3ae873111962064a1292b31df9055642b8c7681e71c1c39581550e7607ac079829d1fee0b7c1c58f8102a61fec4e78a831c9a0c741e291150ec6073458c42df8e0e07ac395815501e61cec14e8ff71eba0bc454182df063a0ca468c431d8ec62a4216fc9cf07161c1ca058ced05be1484677917685e32d3c1c5947906120bc47fe904885e31c1c16f8fdc853b1cac0aa81eb01e61c1c1c582f102a6273c14e877f01d2131a178c72b02aa07ac39d87070b4e02449e9843309ad03ce39d870701e63b942bc854a83d7055417482e703d60bc41c5873b063a273c1a4d4c507ba0d2218ec15505d20b9c0f582f107161cec18e8309298a0d26395870706e6300432f8133083d0c264778b9306121d741e28fa8863b53141ee430991de2aac11486a917250bc6a05815505d20b9c0f5838b0e9a1cec395870704e2054c4e7829d0efe14842638201048a0dcc00f84551ee20c2494989bb02a6053c0988ab511f10a7615486b7052e1a6c8b5427185ce1cec39587071ba2169c37f831d0a423bb41b9853d071604c45df8e9e83d71d3c3a6873b0e561c1c28b8ee50972146c47588831a3e19d479f8a8d0d91055613881550e561c1c1788f5d01d207ac39c857905390bc6075815484e30554395870701d609c40a985331e36268c344877f155222cc10082f115620cae32a91f884e31ce44524155a8160b9c17488c304e2145c0aa81eb82a63e04726880b13460d244b34155871605543958707065616cc205852118020d5432f83dd1752107c86491af23524bac0969029131607aa195c7430e9a1bfc589867c84e30ba43a1874d0e561c1c19585210a2e2714452877f04e2054c1008f1b1346276449c48c385d2230c7ae429d8dfe132414e8eec91870a1413c887a86570ba43a1872b0e0e145c4528532852f0cac14b48a58d06169c4e24387898a0e1a263ce65098d1fee5728d271a52293c63a87fb1849220e0a792cc8c1b43dc7dc82031f890cae1958cc30656183240dc1cd1961205606e80e9004d1c6e71291fe8d330efc1f9905885270ae41b28293241118a663a8cbf087e326a131c04704c50f961f294cd05d1183614a8aca8c0f1a3450a45f791064752184c6f9061217621a4c34917e62e8c4ad8bcd17c2188c09c8d2329390d262cd871b0c0e) (ReplayFast.packedGroup 6 0x7f2184c72706123d7218bc22311ca113c19085b711aa15e415b87071af21fbc7468e1f03ee1d343a180dd0d5222a49db8027070e0ed41d783b9062e0a0433e831d1eba148444f8cef0cf2445c87e86290ec636a233cc1cd27f5196e11b868b0e7632f22bcc57911aa088c22781c70a2e14843e18e4c8af3235411188e5089e16dc1908d7903ee0dac2bc865b10f60c74290865f00ce08222bcc8e506423a346bc874d120e15e433c8115062915e647281f706423a3406e857911d635e2483ce8d01ba35e40fb82b729a215e4475c74d1e51196e312865a90f70a2413d887a8cb7196c14b82a911d50c7618e8a3291d71adc34d917491cb088ca0d88d50a42088c5a6844f11ca23541118b4d089e145ca158223089e1d8c6a38a33039e264c2868b8291cb1d8c6a3863b1465236e1118f5c86130c0c18448d5a816088e29182228f7f1efc453ca8f0ec628c23dfc75f0eda28d2111c22306421efca8b8723022a0adc44447bf8a4a1efa441cca9065e29da3dfc723064214749f391190e6e144c30d88a711061efc46a8b47065e316a46ac3c311aa2d745b788a5a6660fcc38c88a491ab0f0c1978ca1191222c657f941326651efe5388a5d0f7e28ea441c88314a9229ea5988d5297a4d3419087230e6e186c289832f1162229a46ac51d1a8522c60e7899291072d4c1978c7a8ff71fec5394631905a18c2111c5250446422c30d851d0a2622c444194b31a86264c3b18d5e91874ccc452cb1b10d5088e1908223056e1c8c0e38e8d022a22269438c4c8447088c28e851306421c8c39b861b114a2224458d4b30ede350c4c988a78ec2324a452d4bd147629544c98a5c9113220c1978b4716ba264c5a9488398b631ec4c98c8890a7196439b42238b6e11a410ec76f1531085e3b58761151d08161028223183e3e9a102c217040a08747d9482d8ed61fee3af8a7687eb0fd434147c39ec6206c3fd87c31a8d206ea418c908ff733fc6b78db90f8718844c947b79aba1dbc647477b9a620f146aa47598a463d723abcc8b1b3a301467d46f18eaa36e2227c72d11b6113c4b9872d0eba1da4a058ea919262b340e685171c9a264c5a246a991524edc0aa45b38e16284a184c8450fd60c22234c5b708d10e0e3408382889f507c468836b064235e4383875712e6113c2908f53046e0e5435f444f889e25cc46883212a2e0dac6bc8e95283e1d647a9444f91a23a5446b8a230e5a3b647a984eb0eba1da45c78e4d192632ec37886a8841f16cc227820e870f1cec1c347659226019c021848283fb1c9ca18831f063207f470146318c622a3a299c53306620cd44f740ef80fa03ba3abd41f0a1a3d4c3b2941f11a23cec1b58091038e0c84a8b80eb01a625cc46b875709d71ce427588448ecb507c39685b70a42197a3accf3b038e03ac06987578eb21d743ab47598e5a21ac44a91ff1e6117f62fd85fd062d1d5e5cd8c87066a296a388c33513d10c5e393831705161862378c3c30782319a36ac28b0806186235ec129025e3bca332c665211e067c8624665832e066c850462d8156028c7ea45738dd6478211fc75d105908ce012941884572d3c3968f5d0e5a08fc38381530e7218b42b9875d0ed23aa47c6940b165e08dc33f8acd039a32ec30f859903e2223c119822b11120a3c332869710f5187e65d8a3520de2b3211fc72d1eba08fc2b9c61f0c6e054c316875d0ed215cc5c74685851e3e3a2b9c1f9197508fe7a9872d281615cc31681530e5a16dc2a98301047e1a147f986d512c614545c786bd0d2e271c3ae8769197630bc649859914f11b5631681530ae61a14180872d138e3934a0d875d0ed23e342598a3519ea32ea342c6850d5e285211fc23f2916333a180c5530d0a1144180847f04ca039235ec65f1cb515ce0a9875d0ae619fe2d684be86032eb437286b1060118e634b90ae819711440658b510df2371a316c5b70c5918c63b08a728c5b1cb4a05867f0d7a18c431b86390c591af628b8f8d0e221d747d0872d10ae3932079c32b01e63bf2256c56b29b503ce25680f31d020cd44b840f3a83e1d7425680f30daa387c35e46d58ed21d74256832101e625cc39686bd1af214347268c93146a0dac1e2882118c22b3235ec72d16991a0e1e284d0895b12b433fc7691d0119d603a9294895b12b407987690eba3aa419b809103ee0dac0468ffd159a073481644ad8e5a215407989730eba1cb49eb87691c9a19fc1e28a35039e4db2079cea901e60cb47c640f38ed23a043b48f8b1d5218e4396875d01e60b2c0e782ad0c960cfc88884ad101a22542e283c1171e3d743278cba81e71cb4754875d13023e2c3888b431eba502c079852118c903ce0a986810c721ce420683c101e60dac35e8857190d03ce195872d134a03cc566800d1efe0734a3c83dd206118b63b481530e5a18b45888303143d15ce39687691f1a506c65d85731599199631187588c970c94808463d864640422cbc20d0b2d183626e88d48b6716cc61a45d780a236ea05ec739017910462d38aac854b104415245ab87463ffa2cbc48712d1135e26b877a8ae70744674454b88a6032a29ec3c50b89107e6808d3c85871bb41618e6486571cb47ae841f0e5a1a2419580f08a6728b41998b3a89af22c43ab441f9446107c03f88d0898f12d48ee441f80fe190c396840ba83639341a39356823b))) (q (ReplayFast.packedGroup 6 0x7dc03346a399b6316234fc4170005087610e84688d3319549fa4679970a194c315c65518010eee31587ed077518ae8bb912f22f23f348ae803108263db20eec1dd03aa009a001c00300bd18a606e8908858b0b141b145fd86f2516c5a0810b12fd06e6344896a80db01b40dc45f180ae01bc24692de88d311a4a5a8b3903962b12102c2051d75176e166941a8ba33f4c7eb852b1f3d16de65085898ec232ea2bcc22f04a23a1c96e4545962a2bca274c9131ce1134e3628208889f188c2cc85f08823105c8bc43f18bf610221cdc48508be2332183c40f060d0cc6940925f09c2124c87c938e862f00c402f948d01424342182c9f914390b0e3b78a34848b0a041438ef683ff1cf41c58073087a1b8c17d87f883fb287c3b18a4483bf006c67241d79f3e430c20b90c081d741347c2841720a103a602880571fa10386678824f068649e206ec96301ba03840748a970c8e03ac9f7827d07cd03ae06e872701d2169418282b70e0e03849198a9703ae0c8478f81ff106903a60fe830501ba03849ce83f081c30c8406e872701c2113c7ae40e19eba148c18b40dd860a24541828331058603840ef80dd06420c1419884d701c203a46c880eb048a25cc1cd83fd8eba1da42048578873736442e78c6b0eba1da42ed4245860a0c84198841101d203ac070824509ae10246c884eb1c99091619880e10ba2173c20882c31eba520418e8321025204547b3827d062903a619880e905860c1407081df01bb104406e852113823cfa075c2c301d60c12074c321060a0cc420882c301c2075c0ef84d701ba20543e483cf01d21982087cbf1281503a6605940a81c316dc29082c306420c1419884d701c251e420887ef00fe35e43a7874d01a6387c07480dd11c6399433085d9021e10243bf87bd06c20ef41d782450a8a202c1a0829d27f623d41cd93f2853b265c7e18b95053a41021a0cc63190a31d44bf8c91159618a41a040e1860a0c846bc874f0e9a0cc403f82c30822038407480dd1cca17641de83d328163d2c2ae80d31c9a0ff4274886509a513a643887631ade36e499f8cfe87fb318c65c87c119210b0e1988305056e0c8417381df0b6e0b9426b8ba1082214843ac84e91b22102416189730b120ff419a875d0bb71dcc65d4589860a0adc1908331082216dc3ac84e905ce077c28b84d717420b9429082c3081236442e783fd066a1d742bccc871976324c4c08c65134a1a6463b43fd860a0adc1908331082216dc3ac84e905ce077c26b8ba105ca148475482c38e9a102428b8e4d0af2520474788fb05863acc9a393fb077a486c7b8880b099a23d49f98f31138e0ff443545799b22173c275d3fb0af213ac67f45799a8e13ae40d88f527e63d8c1f98075077e4162274c2b705ce077c26b8c0b0b9e3bc226bc36b03b635e2208c331060a51fc72743f186920fc44c7433183fa0cc47d243f1866a39221a4ca7f0eba29f2198c52309d50c162bc85210af2148c18281fd0bfa0cca182c1fd0af2148c19983050d52191c5c243058af214342bc8523060a19e42c481fd06661a4438183210d4e0fcc38c85db0a6612c435484110c3625cc31783f1128a27d41de80d50d46219443884e901ee0d240e3862b1436333c1988b4c88231aa42bc85230cf21a9c2ed8533060a1c641f981fd066616245a683310f86104426b83bf249a489a208c67907e61c6429983310e061ab42ae933f10ee226c442869f046a104436a8da48663154c2a484d706620efc7a047c38af216240fe852306661a44525832102360c541448a148d5315e4291811d0ebe2d322edc5170af10cce19986a88af315e4a6b8a7487e31a442ed85d303ba0fc2353d46128c514ce832942a86630cc435343058a660c1465c411d823a2e1a2d7c5af19a91c46526941c8b5f274c20b841d2365162646885ae8663162419887108ee71da45c78f3719260fcc82e45af8b5e1dcc2db85230bfb142c7ae43418a860efc1a045af8b6e14342d785b70ee61d6429085fc8b5f16dc28685ae8eb31d642db45af8b6e148c3e185210cf2518c4a2881d0a2e135ca158b4d0a862194a0d8f630b5e21c4a25855d1846448240ed463128a148435686790a2e15742d7942a8f9712c446f88e110ce21d4267933f16fd16be258941b0b5e3d8a3e1c7730b6e148c7ae83210f9609f413d87c28f971a24366828b05121f0e08d83148f834f1c3e0410f8b4e1a243bf83610bb2008c08747738b6e07f429186a887370e6c94c46d5877a489a354ca7d16f20cbc65846798ee6290c5a4832f18c50cce40e833506662ce232dce090cd917f63938a970c8e48cc7b2804f277516de2bc940a8b5f48fc06a91ea8af30c842758ee327cd13ae0fe8f58894f1f9463585d2889f192439b43f58082047c4694387879e0f64a18431783fa327a111cad508fd07f646a850d11ca245446a82b704461c1c22783210af207f4a8b836b11ae034c06e80e901d635e401285af038e0e1c40588db09d60c5c1dcce4d1e620fd447a4317846e196c98c8f8f0bfa4cd20fec57911aa239415b8223089e16dc190831703fa48f425381150f950c2639386d50c9e3c320fecf5d0b6e0c240e3891506ca2fe429081fd1b2248ec28b85b719de4fec726881b27e63cc447a8f4700ea225c81f886d1b52150c6a341fd8a42145c3a7874d03ca24ec73880471496) (q (ReplayFast.packedGroup 6 0x40d40c090bb02de01847878aed04620dda0c0c4ff09be138c0c88051015201ac05b88290eea0ad42d0950f1c71053622e846506ee40d2060c27503020304112814c81830304898845d06ee40d42329136829b060408a909b051a144c351814d199207ac4c1414d818244c426e814d074213b20a6c14d09ba04a47da80c1226200c4050805f0f1620c43c4882f0302034c1e384b1099e2194438829f22661fac89a82d3217638041cf8561091e4e621cfd13309ba3b2c766913923fa3be429c87090c0a17fc30942d3905e4a04414839f0e3a47f214fc1291f6a030489880310142017c3c4882f029a0a341989139295a14a445a91351e1e113485d881500d602dc0d885d6829b11f40c08115213606441468513146e04a47da80a1018244c4018805101a644dc262948d0d461e243c58793250220c4431829f008a0ddca658e3308ba02b485d92b500d61c7416991350fd644cc0a6830685a720bc1d188a3088a0f241e387710b3612cc91a82b524c50a7e8989137291a1e4c43180a1206a06dc2019132830304a47da828d018244c40ac91370302312481a4181898a05640d18ecd02fe05bc0c090bb053e01ac0c7850f025202a47da8051291a1e243c787d503521264446429f853e2aca146c96f044b030489884c5226d05c61568f7d1c5d03060b88125219e045484d81291f6a0304899913709fe13842c19138837b1b0c35d82d3225105c6060913309ba04a47da8125022a433c84d84ff226d0306026847d1d963b344b080c101b6030c50185a52196505c38f8526818b031406183ab1d963b342e385ff282e13d420340db809a25841d583df0d1e531c3e48f3923c601cc11282e315da1d3ca5286490c8e0a5c15491288183036c23e804d12c20eac0138e6508fa01344b083ab07be056406090bb1d963b3448d8129022a049489c86651f6a426c86780a11afe05c44df81bd154631ac293871f1ec905c63cd80a100a201ac22e90f3088222dc00b9035227a3ad424b894c818311f4026896107560f7c3478ecb1d9a0304146817101e90a361d58f3923c60a320b8c55b02e111f628d856f08ba141c23e456fa26e136489884c50996141c0948fb5006252343c588311aee0f1c276d13307461fac89a44c5883a12060948fb488fb136489891370996120489981290fd63ed489a841d0062523422f83a308f9120626c9131226e132c20783a101ce04a41bb8fb5206a00c4a46846508fb4c943c543e7813e530c03c43d3850a449a1bfc11b21350d0e24582d384fe44f2146cdd90fde053a13ac125219d096e294844484af064c0c8912f0616426a0eec4852269075685d9455226906de2438465266d062e21684f509da3962000c05110ba21643c680650002017a0a4c16118663dda0a3d34f032204ee08f909a825b4f048934117890e0294252885d25ae1e34a9040cd8caa03c205fc18b045a033204ac32313c901ce8f1807e80db391498084c480c734cc616810b16c1002e3798b71028e4a1439d87390e7a1a4400588ed28ea3d542e981c703b60ef41e9806d2632025448983e70f5e1f7435f86c30a1e10543dd891b00c634dc61b89a105a62d9a036c0670e761ce422d809280171d04348800b00da173c12e848280db002c0a392851cfa1d0c37b86f30dd61bd4348873f079e37f4a1e87a100da09dc8fd87fe80db1cf439c82810f46015439d8247012a096c03987dd0f5e080c036828b0fc101b634b86c10b721b34534813b1431002e3798b710e861cec39c81470d22002c13a8f1506fe02546fe87fe80171d0434885cf0906051c98c86910e82173c12384790016095c03692b708f901b639d8739241e4b5421e943d0f4a1ebc3ee87f9252e1e8c3f08487036e0a2c371834303324e6a005c73b0e721d042e7869108f2483c21e800b028e4c6434b86cd017e0a1c06487b5287a1e943d786e3150e1f743fc92970686066403640bf8e761ce43a085cf0d2211e4907843d028e4c6437b86eb0e7a117405f8149025a045a0a4c6970dd61bcc30c92d5250a39f439e943d0f5e1f743fc87a302921b049ed85e925e902fe34b814726320a32005c1470de61bdc37587390d22002c05f81dd122603242b78d170cce195c23e81530d3502fe0a38691048e002c39d87390e82173c23c920f087a075412b92d5017e11f637b86f30dd61ce439e89130ade345c333865702a61adc4e78f42817f50f43d286e30fba02fc3fc87a30686121c6654257851203243f041d5a6321cec39c87410b9e11e4907843d250a39f412b81d501921ed4a1e87a50dc62a1c3ee80bf0ff20d0c036c8c500d9095e34b87af1e163c4474c8f0704ae3c0c06480570742103c8338ec9107a529a005c73b0e721d042e78479241e4c649428e7d0516002c14384811e163c4474c8e5f1e0e3b242f480a908f9120600581d524b207763bb879e83ab1cec39c87410b9e11e490792d5250a39f422e8b0702932a1c5cb87dc828f156c1b787030892020c2ad836f0d22207c7449257079e12040c58cd703aa07740a3814889033a241e780db03ba335a0a4c7d9090205223e1c5c30cdf21b433747c181422aba39fc7030bb21cfc37f47bd8a76114a3bfc4d507c51046208917a8ee714a42bf463f95021dcc31f8c8315391dce53e863f16051d662d286490e3e34741448403280d1b560ed807e8d53) (ReplayFast.packedGroup 6 0x18412d84dd01b244cc1359131025e0054867811f226a426c2308f771c5601e2135c48704d5036604f804b20f600cc21784ef09ee44e484d816d015e1ec4984926b006e01e406c913108ba132c0218af084b7018435c9137013e012c83d803304b644cc21787eb226a118424280790f2a1e74417886309520a34097891b219e162c89c428d8b0e10bc3f59135226e44c422285290afe44e42c58275825e433a12dc6b9226e012c83d8033090e096c898826b88ca103c1f3425b80c208c621a94ae80c31ae489b809f009641ec0198fb5189244c4030884901fa1e243c9845d08c2218c89a801503d644cc24384ab0b0e089489c8f0f25d201de85d852900ed0896463833106fe433a0f5c4270fd5018689b8fb5189244c435c809f081a178c21080610756246c89d91351ae244e479e84610f321e7495888630952161c0b68c6b0c9a2374293416d809641ec26e84f7292e426a060cfb521e644a41028e7e802b0eb426e8069018210342138435086644cc7da80e9226e44ec0528849090e001c3c4885d24be0fdc1fd80150bbe07ac84d84f3044a44e2060c3ad09ba012c83d80c100c251ec27b91392136067c38b87b124064c243c788491f6a010c09790cf0a0e4e4c74540c1a26e05b47da8507018105b604f816d2266121c025907b00660eb426e805f0f121e4c92f886307ee00540f5909b09e644e412d8231219d096e025907b02c2162c015423189ba0eb4899816d013e012c83d803300be1e4c43184870f12497c1fb801503d60dfa112c28b299e44ba0f5d1012406121c025907b0fe6523c9c790bb225e44e43de828b04fa117489e8a672251030675a903502da0eb4899848709ba010c1ef845d009641ec097811f219e426c745819101821e520b6c3ad09ba012c83d840d0bc6010c3fe812f0a0e0f7c81a90cf023e1174745909b0f324ac47bb406183d6103489c816d295e01820b6c40d0fd608c49098529226e1374025907b091213dc84d82df0946162c11290cf206a05b471b4231881a1fac26e846f226e40d404f8489044a426ca5781d4844b01a4025907b015e067c79240619f6a07ac20687eb09ba012c83d802d2176089422e846f226e075481a809f2136057c0308078844b3b5c1d687eb1eea16b4909816524823b841ef83dd0e9644dc027942f1d660cac323875683d71034a3d4077809641ec0af80b10f121e2c04b9309027e012c83d815f033244bc141827d00ed060605784e10aee4e3a0bcd09b015e4e3a09dc4e10275036e71e80da829b117423083df009240d206dd1310b0e44dc0a685912272122406d816f825e3ed206dc41d291a029408b8793226a218c3f59429119a12ac216845d2276036c3e2414da262161c89b90cf029a3ed408b91350a421faa0a6c42f0fd604ec8989137226a117c242806f0152161c025907b00a6064460d903515d605645574117a91a4e441cd40db8d761ad489e40c588a64bbc22e9035013e1292061c46f226a1214206842b1f6a02943c181dc809705bc0258ecb1d9a045c0628179029a44c402684d90756036c4b08b350186154c3478823294a1694865414da26e05e408b81291f6a05342448485227251ec89a40c5a26e012c0b783770aa62bb408b80c50a2a140c26c87a8818b012c0b783770aa62bb408b81291f6a03148988231029a122489c852128f503160c0816f008a045c1d5842701b60f8c50180c511b10606025816f06ee154c5768ecb1d9a15b208bc04b02de04a47da85871d9a44cc0bc91370bc6121c052814d226213640c0845d022e12942ee885d0f1a001c424945d206a43cc57684770aa6173c1348ab30cbd06060a69131014a05bc02585871c6e2cd481a83ad109244d43c984612a4905e6290804a829b05bc0258587029a52349c888cc82df012c2c38159030240d40bc816f219e42ec0c781eb226244dc05481a90fa61e34a46848083d712040c0903502f2433c0b790bb031e012c2c38159226e02a40d487d30f1a05fc7658ecd03d65174879826b20f1077622e846f03ba12920f5c059030240d40bc82250095060602581590b0e060489881291f6a07ac8679137044a00ae04c884900561e3c89c87d5188d01de89380772251089695f891b0bc507ae0d6804a83ab13dc2f141b7832e22320c0c12902b23ed4624913681fb212404c8c428183497c94083f7002a03f2015c0a9005621243c5878f26121f5403c8f3d0bde11740ea400181520002030ce2b0fe5012e89b80c10a2204940948115219e3ed484d80612266109c2169131227652343c4882f036e44e40c0804b217506dea46879310c61e3c3ea80a90b16122427e88cd02b205320c0cf0f226a038e12d857c809752343c588310f124a040189133032201440548ecb1d9a01ac05b87f310521c74032888d0916121489e9135051618241d9912f05ea06043ba81b1004e012c07190f3029a4c420c0c3a5074e2592030c125219e045484d819102523ed4028913701520304288840d090e13fc270913900c210cc0c090bb00d64b7c003d13b07d23ed496b878d00be38c40039165115a09fc2ef41819f6a03042068f0f226a17c43c688491c6240d48b2820902de4c62030c11521360494867913702523ed427f84e12272121c1f480a9018214442069131087600c4a4683a11c2a186c3c4878b0f261e349408863036e))))) (q (q (q (ReplayFast.packedGroup 6 0x44dc2c580a9091e117c08b84a51f6a217400a92d719bd001e2068061206a000c89b858b0152065421a8433000e1f4c42e8009035101ae0ac8e36802b04ec0014011805a524c9489384801305640ee8e36800744e40018009002201842f1891320690046025907b227201ac7da802d0142017c3c48001226a000c899848d00ae01bc008909b03222232008d139002a018481a80490012004435180032266000489a848d0752012c83d806b1f6a00b4050805f0f12497c1fc871900ae01bc7658ecd010e063c12b8193217644bc0638efb05160c4489e89570bca009c0d88771016602d443c84b6810f000489a848d00ae01bc446406b802a0024a57402b92263ed200ac001226a000c899848d002244c401580150f16015c0d1806f226e0c5c05481471f6900ae8988001226a000c899848d009641ec2c391370152117c08b84a51f6a216c42f93090faa3a2c81a8aeb02b2047c27e909a802b000489a8005226d00460019133000244d4025801520f500260019133000244d4025907b081a00442908009002b13742799275015a426a008c40d000244d400191330752123402b804b20f610d421991371f6a44ec054802d00be001c3c4925f07f2177c145912f0326467c1e94009a262000489a8003226e002421c8fb5291a1e2441780e2801344c40009135226e117c0549133227606f4183885b000b47bc071400389de036c27785828003012c83d8009219e000401590348003258c00291370012433c00891390b16122400191330152117400a87eb094a10bc0008fb48023000c8998009219e012c83d947b09de0044206842f21763ed40ba85290b09004627780ce800700248678005226e1174025907b000644c400890bb00d6063c0ad840f090e015c0548a9b0ed62aba008c00508e611c47658ecd2886021c29d9137000644c420784870012433c0549261213606447618010810f001489b80032262103c2438009219e02a422e91390b16129442e800125ae021c7da4005a26e002486780032262012c83d8005012e137427784f32266426c243840f186202b69028f76812f001489b8009219e012c83d8015012e44cc90987eb053214a421790bb02ea3ed204bc0050012012c76580971f6a3844a35836f015a163c0fa94110a76115a056c0971f6a51ac70880050012012c78781f50a9e15f204bd137090e000c89883a100ae0054002855d0012433c054804b20f600e421e948d1c2a1e2492f80970e4a1c6405685871e1e42ec03580b1031e056c45e813f027a1dc48e684b5055e168491440ada26e121c02b80050012433c025907b015a033c85d40ad80d6063c0ad87c0800b002486791370152000c8989139032a162c00281a9035605647088fb5083a0004a934005800644c43e987cf0f1a0014a468fb5015a44cc21787ea815b000c89887d30f1a52347da92d72272021e09d8724802b000c898840d081e1fac8994009a26e00240978015226650a43f5842d2276046c84d85dd000644c47da948d0f22211c401878d083a02940288087225245943618644810f0d0c13e8279225e5464893401586fe121c0048015000644c40978fb5291a1e24940878d014a01449c791390b223c3c85d806b032e4b7a00ac04b20f602bc1bf4009800644c40028789291a05ba002c4dd000644c492f92810e4a44cc277816d2271000e025907b010e40d400a81eb226644dc004809f02c2057c86790bb025e3ed42f180030f12046c84d8331000a44e2043c04908de021c977854f08de291c0248087075a11541b78ecb282101e61b7941080ef523489b40698162056c9c1813c80c3012c83d802b82c20026025913700c2096c034804f00f23ed40049129005644ec8b284210d8624444948a41048e092c6f49127079a037c9a9402b801244a403c8fb504b601a4027804b20f600ac05890bb015e426c2e780771176091c125812c80ef013c7658ecd081a178c0ea83ab137e101c77d84d50f99002603c804b20f600ac057909b04b601dc03c8fb504b601a4027804b20f600ac05890bb001202b489b809f006603f4424845d08c21e3489a83ad15aa1ef40dd9139224e122413e912f0342467a03cc25b00d2013c03c406984b608c40344079886a019a034c0691f6a012c83d802b015e426c12d88bb00ef10342f181d5020101a603880c104f22ed2015c25b226e027c025907b006601a47da802b226a118479e80fd0f3210342f192b10756246c89c816d080500ae0348fb504b644dc04f804b20f600cc038801503d644cc2f1869f01fa1e243c9928110c600ac867807900ee44e49c7837e80ef012c04f8071002a07ac899869f0f26218c24383ad0b220314787807680f3433c00a81eb2266127c1128f79227100ae89b825b0b1a00aa034c25b077a44dc04f804b20f6010c21a812f219e047c84d80d92266121c0349135075a035c00a807881af06440198c1b1bf211749c6407980c244dc2c3858b22723c3c85d80790936127c287407980a6012c83d80330c2d01a62438053013e00cc0348461075201e45d287990f2a1eb49588779105e035c7bb82b1088e137c27185a324d1036612d812f219e047c84d8191226e012c83d891b01b244e40f5858b226a118460d425ba26e027c8988c49006e3ed43cd87d5025e047c867909b0b1a13f2030c6b9226e027c025907b0066) (ReplayFast.packedGroup 6 0xe2c290812f0b22143428b81250dc60b9c63486fd0df6380418e85d905e2266419483408297052c91980e500fe1a24290812f026214349fa8a4b1f9a1024208414b81ca01fc3448593028e273c19b81251d19051e39e80ca827f167c32d85ec827b1f942ec40e581ca18a434486c90caa1b34919812f026214341958f6308120c7413d802b02020002072c12f026209fc195828901c904ee34487030a1a161407e890e825b1c4c38c8d6e824716a42ec4119997e326c64884ad18e9041e86c910e81d74a94075815d03ad03f60038370810f021c7c18f62810f021c21b875d0e62267c21888c8819f3334569898700ea334c34480cf09ce2d22072c2050639021e495808707b5037e06f868901c9038e7f6848f1fd1037e2d386891c59036e2a480d78af61652067c01b00462d2c1b040c387160eea060ca951f9902d64ed8d30808f4fcca0d8d991c9901160228047001901862ef8b9c801f01845064007816a001c345800f0e76153406581e323f202f62e792ff1ce1003e2a6873b02960da40674007801e02f42a6868b001e1cec68380cb016a001c0608163017d030629d80c0800f1534345800f0e06030c0a984c31a0e48cc39d80cb01b618a419f8f6301be016407186f90dda16a406b9243080a000400381010b8e1fb452140e3a4661a2c0a980db1ec60cfc31484c30c1e3a142ec83bd079e0f6420280fd01c604040028281050e0b12080c2071839038e1de80e281fb0a2436280012626038e505892b13ea3e2452c40df801e48cc061854d0d16054c39d80cb01b63d8c19f8629098616c48fc84052006037c2ec83d91bfa00ac14582850589037e06b85c709d200aa06dc633136a035e145936a818715340078d07016a02fc00780c307b216c4345854d0e76032c0b187f107121a2c6a082c48187003c2d8868b0a9a1cec6d580cb1c8e17640b187f107124dac4a382790d99003e007868b200502de54989dd13960744503400f816a003c39d854d0d16032c2348763009b2a7c53f8b0503962dea007c68b0a9a1cec06b80df0186032c0b1844d0fe2040407e854d0d16035c06f80c30e76032c0b1844d0fe202d406d8e71001e0a2c1b182c5058e013402191f925ce041c071400f8d161b3413e868b0a9a03f4738873b01ae037c06180cb02c611343f880b501b60d8c16282c7009a1a2c364854d1ce237f4083800f06424b9c09a400f801e17cc85c910d220e43ec88990971f5602dc052848b0339041e086850d035e29ec56740fd8d16153439d80d701be030c0658163089a1fc406c80b5020e03f4970801b1bd9041e061868b0a9a1cec06b80df0196058c22687f102030e244a340fd816a1a2c06b80df01b64bac061854d0e76032c0b18aed23f24b9c071c00f0269037e34584510d6219ea06dc14b1be203663a486e92411035e3458d40819f24fc3a840cb8e0e4c72061c54d016a1a2c06183511679031631f876908d1030e3739089016a03062a680bf8d162cf205ac68b06ce0a9c05a93df04dd02d605a868b0a9a0d9c39d8751017e09749c440bf854e1ba4345823906b502d605a83670d16153439d853b0ea20d9c374921525ed02d605a854d0e760d9c34594270a7d02d6065810702c502ce06e8d9e816303743b08bbc815b2c940f889f2812f013c1f085192999021e4ce83f3130d01de06a89a680d712cc33540658ab60dbc04180bf070101863b08a0480bf2ffc1948cc6809727bc5168323141100ae8e88fda802b1ee4a1787db009e2bc2008c4270fb5002600480111fea08648924011844e086c7d84009a2ea3f2c1109104800f4d5452840039c16293c0f88bcc80030014206804b20f600247da802d000e000c8678001226a01bc2168427226e44ec89880a5291a045c22f83a3268a1e243c9882f10c611149de85290c6a205c89c85632a35001600a9139000a004489880091f6a001c0b692030f1e01da00ac00509de001a002d137000244d4008913100123ed420e948d022e1e243c58587105e00142228bd92271004600383ab0cd2012c83d80091f6a001c0009135226e004448d84f72272426c057819f1cd9004608080078006433c08d80070013000c13a4007a13644cc0009135009641ec7da802d000e178c0049274800f3ed4003909b2266137427091390bc6000c8678591009641ec0168001226a44cc89b80a500be1e2441787731169001e84d8007226d002641c883d24061e4c6688716800f117400091350006433c230845f206a44c402493a72176001c052816e800f012c83d8001226a44cc24680570006433c037812f1f6a178c016805f036e1e22001c04b20f6000c0ca913700c202a42c59035001244c400a845d1c6e05640d487d32562001c899801102f1001e89b8061206a0024898801508ba38dc024808906de001c00091351d9a0eac0a683e10ab2046200ac061206a001c00a80510055005600191370b1602a40009135091e0654037806526f21f3c0914011a266004408f85e28023000489a83a90f1a4b5c89b80a9009641ec66f801516023ed2004c00700c240d400191370b16000489a81170055001e00191370b16000489a8007226600248988117085e3ed2004c007226610340309035000644dc2c58195000244d4037804b20f610ac7da80510022030c0354007881a002400391308013000489a83a90006)) (q (ReplayFast.packedGroup 6 0x1b54023403180160cac5c285c90caa00c428b80df0c86000c0a980dd0656364454b872d0e76102c0bd83fc806300c4005832b009e173c28b80df0e061a2400185490a42486c8db8e8f06e6053c66781e08063002c19585cb0b9e145c34480030a921cec065852124363a3c7598f708007004c5c280030a2e194c30d8031008f234420540318a1a002c00185210656076c5c280130c8e145c2e7808b07f9004e5c286530199000e06f8521170a194c32380030026002c7b1803119f20fcc2868d6880633d8c2cf86a10ec6143408c4013970a194c00186470a42143437840058e261a8409f4003970a000c32385210a1a1022001d3a10016037c00184571bce130424291c080072e143298647000a3d8c00185212742002c04980df008e1b14018805b00de30f462e8063057a0a242d78797104e004c090812b041a07c47cb94d51f25018e2e7828907b5016e0498003170a011c36280310016037c22b80050ca64e8435c858722e23fa487591bd2376004c03f80632362450c2e7820d223623c40179000808f00145c286532742002c04980df0d121ae42c386cd04f6011c02d808100da023c00991bd238233ac03f91b2810345148a180a500fe33ac89f406d80da173c675911b21d6081c01780a111e24002036c58700da43b487380a500fd01b6050858700da01fc22b91ba80db115c8d8405b808e002c34486cd04f6000c9d0809301be1ae42c38fa31fda3fa47f58fb9002622cc67580a900aa09e41318fe51f0e2d94807404780161a24366827b01264e8495f80030d72161c03780471f463fb47f58fb9002602a402a937908c2117c7c38e371fc9011e06f800b170a194c0028c5d0a4230f434486cd04f6000c9d080470b5e451c2e782072239011e5c2800b0c8e1a24366827b01be14843298005187a317402d850d1ec6161c009804680b7452c8e18207083a447c2e791b4808f194c62e8c3d00b60144560806f0d724d244a6884d106e011c2b586ab087e1782031c28122b622fc3ea8c5f07260a1c8d540479b021a842ba403180623e8c0538fc48063028c05090d48027024c3448703032a066c0cf90b72122031c0ab8443281d0016009800500a22e14005832b0b9e4e8404986890d72161c95f806d008e13043668861051200c48d8916d227e439c037820d032a1a549839059048e3642018c861098200c4031807f22e646ec876820d00de0654800407fa91a10746204063a286045c8a240478d72024c5c2800b0656173c00280130d8a09e41318b5f00c6161c9d0806d032a011a036d1b3237a045c8e0406399c243ac87390d321de16ac8764047a742004c5c286c5008e024c002800b0656098c5af827905b601442e786b90b0e223442c806319c212ac8764063800a01442c3801300160cac131827905b64e845c286c5008e024c5af888d0f9e1da462f4047987e13048e040138016037c22b40058016037c22b809300063e8c9d08fed032a2e14005832b0b9e3f9435c85871fd2038c037800504c609ec7f58f871c26027c7dc4005a742000c0718fe9170a0cac2e78fe51fda024c7d186890d72161c7e280a71fd61b3422f828909523ee442c80550025000e290800b0d121c0c00180050baa47dc37986fb0dda010c28b8dcc800b14841ca40038a420e546fe93a1012616543a7812902660bac08f800b0e82191c329832b1ec6037c34488b30a42244c38185d90df21bb472592430c52000c002400b8372142c2a980df0d121c0c05d8047121e1d442b986f50de61bdc005873f028602fa023c0bb0986024c35692331df2154c06f8689017a011c04292eb017e007c1ec845b000e018c03f81f71496273c41593f480c7037c2a98047017e02f4042801f01fa116a023c689017648cc05e80710e86130c04986ad1df215742a987030d72091c1938ccf04ca02044b1825f12262e1431486cd0c361a5c14585850512030c1de83d71d6a171c03681370a7252ec37f8709008e1cc43ae88cb0f8e021ca0d81671c99011e4b18b2b00c6033c6c285fd008e1d6c5a487cb16b1011e1578046819f314c6aa810b1715030e2ec86fb0dda0c7c314833f018502f605d8689017a0a9c0a286cc817b02ec2618da501261ab406f8689197a036c919855308fe47e42e394af000e0f641d687f10a6e3be405e86cd050a0a2414580cf0275021e0438988819f0f6417f89990e5639ac15d40bda46609f41b8807f05fe1cac06e833727ea03ac47c40bb8d1202ec6d285cf23f102ee05e85530d1209a405d40bd8aa6037c3448703121e1d4465e800b01774c6405e86d081271a2438180e503722e1432a85cf0126154c6d289b70ea203c400580bc8127164c5c280e50caa0e542e781b90d1202ec366809303b618a44b183f1019e19e2049c68901761b345c280e50caa0e542e781b9012618a492a93870c56033e09887ec812703945c281b9019a4bfc05d86470caa0e542e7862b019e2a1c76b8092819f1a245c286cd028e292c07282890caa0e542e78dab05ba033c3f6882b0416037418240cf8a1a0fc205dcb8501ca19541ca85cf0b92191c0dc80df0d1209e413d8263017636ac130827d019a4e54098811b0a1a0c542048153019e051c275829c819f18a43f680ce81771cec22b80ba813f027c02a937881cb148c06f8689035a039403f814b0642037405987ef139e) (q (ReplayFast.packedGroup 6 0x393a045c1151741018e031836b201a074c9da406386d607647b54009801214840584009813a2154031805f065a0ca404e8cb118c618ec0048707190a027c05980a50962022c39d8c9519da08dc65f825918e9022e04e80a500c6017c196832919620f0c31d80e1092a4e9404588ab10ca3d8c65f922d108a10f46e140b38a1a02c604e940a813f18ec02f832d0652331c1b6836b06ca25fc5658c15039a4f8c4c9888f1922502c98b89d7026e04e40b280e0813b018c2918f590642148c552805f065216dc289852300be0ca49fe805f0a4614741948daf00be148c29294b301171fa462b93328013002404586590c51022e02f809d00c60cb4194832116722d045968aa50a262cec59987e9113a219c999851d166100261908009154a18a2004c0090a4a18a2004c05f013a0ca406e808b05020a2410093d504f600740e1838300ce2dd4004408b80be0274031832d06520c8459c8b4116762cb431d872103e22ccc204930c80c7018c040c0032815018e344800300be0ca41908aa50ca61c84a4085250812018c3b080811941018e6328cbb0d4a324a02fc06301660cd402f80dd1db22e9a031c52500be03740458bc280bf017c031875d0165018e291806280bf018c06e809f0a46017a031c0dd013a018c5948063029202c420680dd06422ff45528bf50c5e05ec3448653124e1c84a4084a70dda2f749a383f302ed05ee06e814900c614745ea832101622ff45528bf517de144c1e188a517b9018e0a480b1081a037419080630a3a1d845f48d43154a2f9c317871302f62f9428983c317ae2524461417b86422a9406e86890ca6249c3909481094e1bb44a4934702ef452410894af1fdd018e04e8e3b00c50526059875d013e02ca058c0dd0ed6397204ec09d02920c9419780b082930b2c291806c82831d845f740e181ba05045d7832f163a1d8c0704141865a0ca408ccc9b0a4600443b0839081e3244c08c4011993a05ac6c480110292338a070cc9d02d6362407087230022338c19c885327e103865368be301e205ac6c4801119c60cf49458d7d03e20004065828127aa080413d828703820db41b58365003a00840a08af91876021407040f186523272008c8c101e21c7c289851d1a7605ec3268011124e35d40bb8c9c82f7361c291818e81e335f40bd8d750a26356428e83f30e3229b40788d3a82f735f4536840d02f6361c34486532116144ca408be31ab2129c352418f8ed635ca0bdc76d1939052628f814882f30dac19e80ca82ef2dac4e38a6d0a4a338c1e1817717c644642898d7d116235620bbca6d0c76073c3259273101a360c44a800b15fe35f20a4c76f1ae5026e1278459049a43fa01bc14d1226414c033803f210a00dc8d081492322124c08f812f21462ecc87080af09c2026c7924149806e4684033803f210a007c4899053023e04bc8518bb321c2100c04d84dd0292162c8ce403780ce00fc4898037210a04bc473403780ce007c01b952b232100de8ce814d295e46241d0805700ce00fc8428395222200a4489905308ca00dc207879903fa20cc1e4811f126e0724057877882eb362c53781f117c905c619983c30a6505be1e28ea3239d0196069806482db4a849e44167872a1aa2022c045011905360a68769029a1d74486414d829a242c3b1891c829b148c1a589030ec6245a053c6f9097a12e425d814d0a96029c013415d92e6037439886d70da649220adcd9503e22fa20a6c0250d0e16d411e814c82ab019c3d9414d88a619f20a5d16122f20e4c86e4147820200aa0a2ce3f1c821d420a1d4050c1a35ba09fc7190e3a2822056c0ad16f904ee2e68ed503c504b62e78c08824b073c1e282d1101a203c44a87c2823309dc0208804822307c419280008217359c5fa8d4d150a12c4192893081fb26f406a8d4c808f011c4d440f18786230a077cb2101aa254a075c763191903969b18fd481c70dac0ed82e281bf07c45e440db85360a4457e40d781ba0e2a067c36f0e9605da066c5990c96073c311924881972c2c00040c781aa030e0e782d505de19bc40740bf839e2da200ac75f114d004654b8011002902f6191817081770ebc3bf40a786de03ba052c0dd0221028e06e824081431c34096409f81ba3e8204ec0dd1cc5024e37e8154811f0a2c303406f8c6e22aa00ac68900de2a5c3ac83d10029022e3b18ba6810f2ec43b18bea8103316c3528c8880ff0d1c6a1406f8c9a23b43ac406d80c60374502835313d5018e06e895117620cbc58f405b83a2166c157822f265636dc891880d100e00e40c288a1262e4f84128866d0ce22e7c04e815f08c612440cc92f0808f03546a14031867a42f2009cfc10e6a3f22005c64d0d021abc6288784800b154c3c040038006152404980d7170a194c01886471ec6195428b800519ee1d52002cb850ca6002c009803101be000c344861b0caa191c7b193f30a92102439d804700b63cec065808b063a23d403180051e61018e58c8da9198e01d4820829104f2411a002c59f025a1a8400285ed172a227443385431035016e5c286530c8e00c47b180470016004c06f80030e06186c9f985490c52018c66788f5025a016c72683bf1036150c43589af019d018e314831d11ea3934a0d83bf27f6072c1ff405b9a9e4cf44798c4a808f2e143298699006300c4396850a8063190c39685170062) (ReplayFast.packedGroup 6 0x3b6432f40c58e061c041a4406f805e1d143668ec10c361c0c38086af0c9e013c1a487010e0a01bc52c88ab151101be382875d14b601bc54540a98e0202a405bd45314c102a60178d530e8a1b3401dc289007502260178c730156377a03dc0ef17a101663b180e8809b351406a89b2807700ec0268dd3041a3a9a026c2191a2100ee0178ddf1d5a081c763402f805e02dc0c9804f0e061c0432082a70c8631fa017c03b03261c0c380927b0326525401d80590c1600bc0264059805e064ca4a86e50dc2016403d8d1d2a5a37ea03dc03b0326526a02cc02f0326525438187010812197c026cf5f1bf6244c1ca80e0807700bc0c994950e061c04383803b0cbe0d546fd8f7b00ce007c13d84071dbe3d7c2f48f6311a204cc797403b80b2186c0178193009e525438186e50dc21c043838663054e078c13d861907d21fac03d8dff1be6374c6eb8def092218fc02a81b311a201346f1870b024204c409588431b92373c6e283a3007602bc0548191012501ee0c99495032a019a02cc02f03261c0c37286e10e021c1c308884f00b237ec3208643054e078c31f8dd280b3019c00f8534805f52540c9802f0fd61d1c3a2805902ee208a02cc05900f652540c9802f0fd602dc38187010e0a0f74293858701121904153943681133da47b981171e9d016603d9495032600bc3f587030e021c1422e83dd00b20a9c3208f691ee6117c7a740598e0a52540c98701009e01ec02c870308ba0f74293870703c6044c03894e30c7e2344079818f031501eea4a8193005e1fac3a387030e021c143a287070cc6197c153884503c6022441183dd00f60314a71418f8e9206b40958e1880f702dc0c9804f292a1c0c380870515ae2b9456e8ae100de2b62017c0b70326013ca4a87030e021c14383818f1eae3d1421083dd1ebe117433185270d720a9c362858703c63d8475c8113091600bc03d418f8326013c38187010e0e105c20c8f730cc60a9c0f180c51d7902de3818707048e078c05b4177a90e11e205bc0b7048e064c3a387030e921c043828177032e37f4489818f1c3633bc1ac80f2832f091c05b81130e061c0438380c51ba5044e0bb8193009e52543a387030e0a1d140448e21082e107470e8e1b10460f72044c1930e061c0433186c50cbe1b943708113032652543a387450fd6521c23c8089032b007c20141778326013c0ca8f731c4e244ca4c8dfb290e05da0cac193009e1c0c38087070c8618fc7068ebd1226372a05bc279016d038602787470e061c143a28f731bf6103c7a783dd03be11040218222816f1d1c0c994950e8a01c43818705016e0f744118197009e52bc07084171dea093475e40e19bb609346e940b780e2064ca4a87470e8a065405b88230332065a05bd49503261c0c380870519de091c07080b68333065403887470e8a120c0c9804f0826091c3a387030e921c043828cef01e6066412683591ba506663a3874906b2376a0cbceb9049a3bba0caceb7049a3baa0c9c5212909063e3a387450ec9062e7978f270842378a05bc7070e020cfc314870303c63ac423480b704fa01341bd8f1c83131e4c43188c682f71c04383862882ef10747a741679e4e105c79141658a2a502a0b1c129025e244c553404f809e3002083c107222500de09980368137093c04d82492089057e54881cd1b61057600181b9281505561618a7682972e440a5838d071e43520a7c009297a01b20a6c0330ede1f4207ec0fd1701052609983f48217042c7964125800e16040b1410b8006329a075c0eb1acd04263b180a281fb03f408540eda6fa196401140e99ca2148c6a140e18162232c43388910ed21d747548b8f1dfa03849f58c7681c32aec55e8abf0a862ae205cc75d185502ce0018f52816325cc06e87310ed21d743968f5d2816000c65985b30162506c9f4815c81631424011405b829a016a00cc14d003102960a682a4813305340764093829a212a046c14d273d01ce0a6877080d305344464061829a4c1a016cb3726e5008e0168023009f148ca59402d80464fd45c78023866e0374016802302ce1fb2016c073014a01cc08a80dd066e01cc030811f0f66013c48a8707229e2e848a88c792782383c0df84cb0a3a046c05d82c117be197c1aa8fd9210a43840da90c7005a01a2030c073023e01cc19b82b700c204541724061866e135c780891501620f3c0468073056e03743d9870712ae0c4c39183b1075e2f7c1d68093004603a40828365029e02cc69582e1178e2fe40308973232e46447ec90c722fa414c8429157091a02640af8c9680c33d8c18e806104fe4592059c0a500e502c6039810523c6029608a91de81270cdc08282b70e0e1c9c2d28f1912ae478c8ef8093102901ce03987270e461ca4052865f0cc234ac0018e1f01710296a578337004603742784073989a0cdc15b928680470adc01183ab278a01cc19b888880e7008c0b383ab278a0adc38380dd066e04243d9844a804701cc1db83b5003e008c01282b70e0e037419b8155031222a42044073866e01ca04fc18b08050276754831c80e7059c15b870701ba1ecc4c88073080a17fc2fa860320e21e9c27d830880e7393c06e89910f664f1415b87070cc2198c2d2860301c620d415482d700e60a5a02fc3c5039e002409286db0dba170ca0986828013017c194832d013a0024610409d8012)))) (q (q (ReplayFast.packedGroup 6 0xdac11581990122083c46b4199a7ae020c0c9822b0796235a0cbc53f0021065638784c68327065411f819327ad06560c9822b0162232c404889112e6037439685bf0db6176a0c9c22b0162232c448897303261da43ae8acd1982483451a4193810608ac05888cb11221da47a983030eba187a0c7c2ed06fa309a0c5c3bf009d06262aa80c51eb906062368d5682fb1a2c055417ba63e00420a2c68d028905de8e3804e800b0014a054171a30e460c29590be82d7074416a4169a2ee459c1cc90e282cf1d2c16c41658eda054e9fe852302a501969959343038e01920a9d45f1921020e0118082800f001c593409f800e027a096c0070259054600382c880f3001c03c4145800e0f52095c007089104860038e04823b001c2254119800e08da08bc0070469044e003906881df001c0be40e1800e37c206cc0071b9903460039416818b001c66740bd800e377205bc00712ad02ae0038750815314640b240a5800e05a204cc0071c6901fe3968dbd00fe4fda044c54d0021020e3ae808302ba3d32041c22b1df901be0049191042a3f42035c627009d01a6346943880c3001c2fc405d8d2e186c72d4057800e3202028c49d009d0046008816b023100ee0f880bc805f0f0c02740118ec60042002c0070009005e00383650e7a000c4878dbf0525001e00b811f000d005e030803b002e213c00b802f0e8a1b2c00387030e021c1c09986250c523cba01dc051002e001c01787470e061b9437086e90e021c143a28707085e246c77c947b09de013c33b84790d9a04cc094803b00ae0a8c18d81531a423c847a48f510d82047202bc017000e1b8430980c91226015a01dc02f1e0a00ec77f40578e021c1c3148745005e1d2413b80070e8e1c0c3838eb1028a385c0978e9b031a247a028c017000e00bc38187010e8a1b340358051002e001c37286e100de01a49d58057080214d4308405780ae013c00b802f0e8a1b343a387030e021c1402e8ed71ef63c5c7b98f4f08f21b042b8406f802e00bc3a286cd000e1c0c380842f1ebe213c312406b80c20fa49d580070e021c1c0348435026618a400b802f1e6639847958f271e5e3c8477f819f01560292034c0070e8e1c043828afb0a4d018600b802f0e8a1b3400387030e02014621c8662802f001c099817b000e00bc77f801700a23cbc2178ec11e4e1b0c797802f1dfe001c38186e50dc21c0431288a70c2a086c0648eb080a310e4003401780a2001c3a387030e0a1d1402780611e5e3c9c0348f23002e17ec1f88f211dae13bc23c812f1e56107c2c58e9a80d33c9c0278069081e3c82034c0070e8e1c0c382874500860f741f183ad122611fa030c04f00c23c8c20a8f2680c3013c02b8f2108363c9a02bc0070e061c14a444051800e1c0c3828f2700ae013c028841b082a3c84a448f2280a3015c02887030e02198c7974057800e015c21c8f2e80af00bc77f8f2700a2161c00387030e021b0c21784351e463c84068800101923ac42dd86431b590146003802f0e8e3b0421c80511e4617ec77c8afa80a300bc76080070872013c77f8f2701561ae42c387030e0a015c243840f1e4216f4097845d1d3612a442c828b01323c72003d49500a2160c00340518a4200bc6a987450d9a3b0402887030e02197a028c6b31aa500ee38187010e0a1c1c0b8400780761374028800716ae378a003c051000e04846e44051805e354c76087450d9a001c01d805109ba144427b8121009e2d5c0b340518dc21b9c73785012756013c00b841d1ccd00ee0038d53005e3b0435c803b081a01840288c7300d639bc7398489085a10cc7348e67291a1e243c9925f10c61c94255856700d101ae0308d53005e3b0401d840d0d721c0438384330242046c3148f211e563c9c74d8189291901860038dc90e021c1c09086291bc500ee0038d53005e1d143668ec10e8e1c0438283f10076372456485268077013c3a387010e0a149c2ca811b1cde105c734400781ee354c01787450d9a3b0438186e10e021b9c0038501275617ec32f400780a6354c01787450d9a1a5c760861b0e061c043838007038e078c9ee82330512091c58780610d4e01bc0cf803b011201ac04186e5097d020e38087031ac21c1c5b0802f0e8e1d243a286e71ad2069c63e871b185a10f411680d90a7e09cc0a88083158101ae38087070d4e1c0ca4f869700d61d743828493033e1c1c69a8b630ece060402f406b8e0a1c1c3ae8b631a1a08ac0588d35068e267c01787490e8a1b9c46588cf10ce21f48a98d6b1cea01ac00840898e0202da037c7010e0e1a9c0178d531d82186c35c87030e0a3dbc6fb8f131eb63b6c20b8487041a165c7738a5f14c2294c2f5885680c300bc6a98ec10e8a1b343838703000e08cc58781e3048e0a2430d86b90e021c140308f6f1bee3c4c7ad8edb082e121c10685971dce01bc2f380c50d9e2962037c7030e0a1c1c468870f0e62232c448875d14b6180453f406180a6067c270803b9aa61ae40178f571e1237ac76980890912083403040079aa600bc3a286cd015200ec0178ec10c361c04382806f018a038452c8f630b321b3c527870100de3d8c01787030e8a1b343a487071522001c75f863f050a09ba003c7190e0a1c0452c84b10e0e27d401787450d9a1a5c760861b09c215ac9938a6b055e001c50d40e1805e3b04381806f0e02) (q (ReplayFast.packedGroup 6 0x67c38a84b102da01141b282b9002e3cc40d0859b2792034c447800d17421df40f288b9048a49c41f28efb129640e417b9016802f027409280811f4a02d402c81230292051407383c512c6067ca05816d0962073403a86810302005c0d5822d254233ca0b6c4b1039a01d41e2819302da3cc40c081ab0b32188c367416d845e05b20c0c845060610f423581b682471d8c05ac125013a2b7c4bb80b500ea4c3c09582910ede048c0018fa500ca06a433a8eaf0fee1b647484125813a50fc1b68257030202d40958adf261e049414880811f4a019465686ef1e6106060408e4d1f4a50fc0c0825a81f30bb44f88193028a075c07c90cd0356289c798418186da095c17689f103461d8c0ce81b3195a064c1e28f310566060212dc763122a252a12bc73d1b56048212ac009013909360ee811680d7487441f806a847f082c272406b841601ac11f40d78216087a029c73d0f66014c06b80dd060a1b8a120d27d0c9a393a0c4c24d0ba2089c8c790c10a56462a0a1c0eb0ad6369a09bc137044208c47ea413784823f62085c08f1f9e089c8c0408f846a08947e840059eba0014a0581dd018900160a1813704b63cc47ae808f02163e941b3873d03123bdc1168005033a06562cd91e92816258c4578ffb032a17da0c4c143026e042c7d2825b1e62062412b8255000a258c0ca8e4d033a1a0c91791d484af3d741b3873d04ad09560cc876304a9050e7ae808f06ce0d7c116835d05564bf40858fa504b63cc42cd873d2816258c0028ffb028606540ce843f27fd096e7ae808f0d62336212bcffb2815042e0858f5c84ab03cc987425184a2502a10fd1851faa08ac8c641b781d2062c26640a1a87e06ac0db825504b6095c04e83c5096616643a7862319e6087c44793f312c6067c069922d027202842978b990ad60aac15982e5066e046212dd40b0aa6067212bd40b0aa2393212ac1dd28150486a058fa502423d720c4c18928150936126919484a3000c7d2424f805e37d2079c0f301aa25da039c0730f2909368cd852b2185092e3b18152849309240598215140d0926504821117d90906113919c809f1094027423f8846013a11ec3ed009d08e61f7804e846f0fac0274235881e013a118c415009d08ae209804e844f105c0274225883a013a111c421009d088620c804e842b18bc02742118c76013a107c4a1009d082e1f9804e83fb14a426441578a52055a008c541002107de2a3801083eb114400841eb8a9e00420eec5490021076639d8010834f00240d341d780121f8a0eac0092585014e00487b28033014c00c410180120402060c0090181074e0048270808f011c9a640fd8ec203f20e4ca010646279a0e1cec5123107065168b3b1956303c0d38cb4837f1cd486e41bd8ede054a0a8c151080906160e8834f02d60ef44068da5112a061403891ff04aa186c34241bb8966166c3c3852d0c361a5ca5041b79cf2064a0dac5c310de1b6ca1141b3839a02720d6c49b009d057e0e780b881af1cf406b87b280cb01940af414380ca050a0d5c0651ec506a6032877a834701949fd41a180ca0ee20cfc0651035067603288f4833701944e7419980ca53720cac0652771064e0328c148293019463a414580ca2b2a095c065198d04960328c52824701946d0411980ca2ffa079c0651715039e032897e8173019451940b38c42013a058c68f079e048a054c0c90291029e2a9812a81230a04100828720b5020e0418b0905362b1a041c291052a32da03fc291177101a64cd899480cb1cb4a0580b31dfa019406e822a80cb0194034807f045625cc05888cb1122020c05c80f2810702a40418069032602443468065014e2142054c22b0162232c448807f00d2440c05440918326020c37a8de100d1020e115809100d2020c28a941e812301a4032811901e6039c092809100d2019408c80f30162232c448897309b60ef48f3933d039e1da4517412580d2019408c80f30ab201e40c941198162232c448897300fe01a405cc1c70b8a0f04054c51b009d024603f89730162232c44885c500d20f04027851523fe23f2034c22b1ea61cb472689730162232c4488069038e14f403fc76900ca3a02034c0b11196219c76c804f00d20664008406983260194079836f028901960c9822b12e6024416580a900ca1cf41b380b91ea60464092806900fd02e60c9855700cb258c0ce875d00ca064c05c854d0e761a4c123876923e202aa05cc22b0162232c4338ed9009e4ccc3878091101222444648973055e4d0c06980b90b36479c3b4877d077a12bc9d680e8817308ac05888cb1db2013c433933301521cb43b480e90a2e23fa032c0a9012208ac05888cb10fa206440488c905da11740c98011017201940cd8195096a166c2ce875d0ed2270c09c9223267614c42b481a1070a111c8f78824833702e40cd875d012208ac05888cb1012141c99581cf14c506763b48152833708ac05888cb1012024405c932b039e219c76c804f002223dc5b640b981721d9c28b9372817308ac05888cb10ce3b64027801111ee02e2054c72d01523d720ccc8f712d902a639688551db2013c11580b11196219c0c9872d283e0c0400888f71c9902469eb81930456235c11589730162232c448819327ae0dac04881c723fe0664041914f01a602a405888cb10ce1a4c34e8011246a35420ccc19327ae) (ReplayFast.packedGroup 6 0x3f54a2087911006086431686b90541038e07390511226038c00185230a26160c13e827f161a02f2076c40901ad039e12380d11faa0214071c0e504f60002042c0030a3a021422e82fc81a3047c094812f04f6427c84090df04fa0be407d40cd88ee03ba065c0030e66171c06840c3841e33f205ec05d02a902e628f800280af1dbc005c00327ce06e46c9800b042229da005c0030a3a000c05a934d11064f9c0dc8d931a8600bc0058a77039e031c4d880571a3614f444b889910da204416686dd0999002e00193e70372364c6a1802f016a4d349b98a77000606e46c98ca90a8a069c6cb800b1b35025604a89fe816b000c19e800e814f159411f40a192b204444dc409f801200bc061407780ee350a04ec8812439022e00e802101e902161ee84292309020620280d680ff3e44113907e80eb06e410b406f835a014457e4063841e01445244045a4fa000a007c00300ba0114007401784020084086400f802e003c3b080090585005e007800900ba52e2007c003002e1494007838a8063089c8bc4017800600c403280171f9a144c8bd8225044e45dc71e9178809f07c40a14031800600c402e804581da4f9a018c003009e34fc00180750062013c0dc8045060a0024555806f055209fc03181db125e05e41d5810080df000c0228305009e01d403f8031001201bc04081ed05022c2c9ea820102f20db400e8aa1010a026a040c0090002081410685cf22be08948b1406f801201ba03fc003037200240c3865725160aa4037c06f22c901d60018525002d01c669f800280df07b406593d504021d343ef4031809e00c4497818701c6266403740318006013c0dc8045060a00241548aa100623f02037c003009e06e40228305001201741ba806f1fa9013e001804500ba013c5558aa527cd01be0d6820f05d1013e00185130006019402288ef060a147411487190bba0bec2cc8211172600bc25884cd10d62254420889b0b82013c103844e80cb1494001404580061494007403f852a01fa018c29505221eaa011c0091f9a441c10c915c802f005c19e8002802f000c00b83950061005e007839500ce00fc17394bb0006019c01f812f0a46244c0078023071630340078023060a24d40048162801f000c19e8ba100ba022c0948003067a011400b824500ca01bc0388075001e04dc8c84075a156089c8564071a29a089c8a4406f80060cf400b82451fb23ef40078f9a80cb000c19e8017048a01940378231026e3eec0078f9880df000c19e8045048a3f447dc800f1f2d0196001833d008a09141108223228a42a48c6800f85e6003a02ec523000501660048001026e01ba022c003067a000c00b872100060ae4022871f0811011639e811c802f000c15c873d0e66144c08e80030e6a2e8409482b906ca1cf41718733002e035c02280030a46003a022c0030e7a0ae41b2832105c62e843998017048a144c0948115008a0164696822700ba0bcc08e90a480bb047489f40599f2a0bcc7db404580060c845d081150252144c39982b9048a1cf4022805905e601741158fba80bb000c399851306422e8409481150e7a0ae4122804500b20bcc08e914480b33e6411582b90e7a0474854404580061ccc11a822500b201147cb405980061ccc1798fb9008b02f404f400f8012008c007401789b204b2006d34d0ec21d8c6508bb1019a28a2003c15d27cd000ea0585170005001625887150ef9000e7ae8017001a001ca0d940b1c9a1d8c02c8003169a21bc7d28811008a39e40028121034603cc0b54045a816000c7d28af30139005e006800701d204ac9ec80170326258c0cf940b09621c540018fa500b22194437931723ba20442cc859b03563cc4859822d173e01140cd405992c648740cf404580063e9400b8193000e4f6406e815f2655005e074800512c6054c2588145000e4f64006940b00063e9409081d1033239ec0da84d0801b3934a0580031f4a14840174007801a001412a940b1c9a005c0ce80451cf2001c798805903b2077460c4059a816000c7d2859b002e06744b1819f096202741b5868d087e01640818821068a096443593c7042222841cb883a80b310fca0580031f4a0f144b1819f09621a343a0855527e604e40ca893d0ea605ba003d40b00063e941b58005000d011612a800d1c9a005c0ce940b00063e944b1819f06d600140958193008a3cc4003c117049a001c05093f3108a04e40f440458e2a000c7d2868d008a040c1a281d8808b07742b581ba802f502c0018fa512c6067c258836b000a2cbc053834d03b24a1479893f30b36005c09581930e2a15ac09c922b1d060cdc4a54017a50a076473c8139287a04cc741400d801a005c0d1809d0ec6502c72682910aa6000c5f88fa500ca39e402c8f31195a011202cca3d00ba15e2022c977000601947d2805903561f9c03a8118802f094405c8145001a073400b819301023cc4022807128161a2c8f991f5077a10f40e18f468103005c074800d0d161ce40408dbf281502060c981450172073409580e700b206ac837940b111e204c98b80f9129601d6290802280b3211421e81f50272395443f81f9112600bc10885c4808b051405c81cd01d2003400b8193045e094c3fb87f51126222c8378f4723da06ac31c802e802f043c006c09d024a02d40408fa500b2048c0a4814501ce0f1403a81cd12c6))) (q (ReplayFast.packedGroup 6 0x14c0048205060a45748838887209203bc014403d8026229c10780148027002402e80a50012156c02e8019003a014c1c58013050209ec9ea8201253a008c01284051542035c04d8477019a02ac014c17f0269004e2ad801d00a6044c000838b055203040ea9165040a2aac550865d01ca173c0f88aef007e004c8b0822b22bd0076007814e8033002402e800f00ca23744b18129025e244c00c815d0086005400e806d035a043a00ec8dd00ba00240328963025204bc00c891302ba010c1ee803d1a860564007839500ce00740148201000205d46f2909d21b6412c884819116ee381a01ec015035a019c00f8407007a0e2c025403d802a244c007836902f606343b9803d04fa04445e280f5231e08d48c3403d8e960da40ae80f10d9a1ac4070403b802a083c1ba89048037006c01d8063041e037c68a403b914e34940f88bca803706b4028815b114d0066033803d003e006ca5783951226060c00c803a808f003c00a80f300de026c023403b880e060c0078015128603cc01d818d06de0da4037804701360a0c025c0e30221011e56d820f15c500ee3a5874f03d6059c0ab8cdd0476038433e867b0df60e7200cc2a904f2033c00c400991ba0022010c38b0219002601d8071007605740109421001e258c02e80470012012c00080ad02b60134094812f0142035483681a502a633145dc404d8096258c02e803b008e01940ff88010012003c51b840700b2013406580d6809b002400794c701ad012e032800f0402022c08b402192c6017401d804700ca003c0258071009a04a451b81ff080e0054004806500e2003c047810b269a350c76e94c7038e008406582010411013601d804700120174032804b00e2258c007811700020054107934d1a862494204907f046a3e244a4404b807601c4069804700ba0194004800f022e000400a820f269a350c06a8924808f00ec0ae87be80770174007803b001201b401980e700ca258c0178035243a12c44328871105a229c06480bd009604fc053403b80ba01340328963008e52fc03d8d4300ee3314075803b042a027c6b1403b82a600ec075407ba97e003ca108249269a027c08c404780ca013402e800f01a6045c00080372842011c06a89f6808f24b449240378002258c00780bf008e508403d8249005e00dc8c48b17041102fe007861b008e508403d80fd269a00bc06a80bf124a253c4ae887304161c546a440fd964603544aa404783e203f4023411780ba08040d7801d1c850136064807500ba010430d806b12c601343188077022e508408cc11917ca33146ad4119828233140de4117813e508203bc00f269901a600780c91711013602e80c90c6201740648075008201ac0078b7300ba01a400a8077041e0132034c05d12c601a408b801480d3508401780d500d225f44ac886f102218f208bc20f1a86035457a4111a2ee08d48bc410f8012043a025c0090095043e510800913c60c8c4fe410d8002074c0a38aaa806700cc07440e7801228ac4f68323140d01be00780f3035a014403780e7194a229c148915e80c7018c00a410982d2457c1c990da82073b5c5018478820332dc1078ca081f706b407140f3801203cc03640f980de2b9a071c18f06fa2f3a001c61b01c6089c00140f58abe15ac0054035806a054a079c20f114d039e0c58d4281cb1a2c347865c800706fc00140e3930a000a068d08b0005004e009800281932a940014097812e000a057d321000502563eb800281274fe4001408da962000a042c9ab0005020e399800280fb1c8c00140758e3e000a039c649000501ae328800280ab193400140418e6e000a01cc33b000500661b78113031a02ac03e8266802b005400c800f021100d600480dd039100ce00480dd012900560198019001e002400a80a28067000c0dc8525154a258c0a980030a3a148c0748f59005e487443588410b6e02cc0bb40198006149400c40118b06004200cc003006a144c01c80710812463400c821f0b9e04da00cc0030a2601ac01c8071081246340dc800100aa047c0948913025e034484f908120a2289486f9163015e00cc0c88041003208dc11e808c8083047c84f812f21be06440949081122641440198161006a01040358001001e06c40f0824701f6381c0f780748033024c11c80188073000c035800100aa00d4289851d001e2c5c11981e3230a100c123918d01ae0e8408f8129122604bc020909f2102414486f81e7015e00e471481b100e501ae00180350482000c0648513001e4f54845813b2006102432e85cf01ad00d60018035037201ac041916301a20394042800081a30aa4123891301a24142042c08304f6458a041c003010a01ac01a8d3f0372443410d82030432038c8ce80011faa020c151820b2319038e035910d051e080c10c80011faa0a045ad4085800600d404285130372148c3db40858006144c0b2406b800600d40dc8513114e05940018035037234fc0428691114e148c28e851300ea350c538820b00d646341de813c80eb01d400140858006229c29182a922c652f44e8403580064434291800f006a0872021c943275e010c0ef92110e9a2b5492b4035a21a091c071916301ce414401a80851faa047c094812f213e420486f816103220534703408584320212073c24712263f5410c80e701e6090400140f3914e1974109919c81cf) (q (ReplayFast.packedGroup 6 0x8a002c8dd039e03a430d805500d600bc00c897d00c200546094003802e001446e800d2066005c00081cf001e03a42ad8061181e002c4068895000600bc1089283003e01e45634003800632ea002c00d19760044001c76101723282000c00f002e00340008a2d20662374012867f01d202f451789230b3603540029447055e000c2a98a0f018a2732000c00f002e40cc030801b0002009433f80bd145e23a4507859b055e0014069801d1de62732002c8dd01d200244b180048037003451640138d720092007c06500ba003a008c8dd01d200bc0069033145a25e41088018801f005c0128013001e06b4490400f91ba03a4017800d2066328463680550cfe328c00780110d1a25d43648a2900361a5c10882428027237400b80e9005e00348198013194231b433f8ca3001e00444ba801b08ce4e92008c8dd01d2035402f8a28801f23746518001120203a48198ac303a2003c008850501a600744ba817b26e5004e46e83dd002e03a40178013005246e41088021004e02f2014c00d0b11004e46e83dd002e03a40178012802f32cc02e8ed0801b0034015805d1eb100360148007002e00345de876f00ba021a006c5dd00ba0032002c153000a201a00bc065206600b400b89630495005e01780b30b3202f40e78016805b40cc156824e80570574012401b83b2006a013c8dd00ba19fc0328963004d00a646e9420804f054c074802f096248744368027267a277c1088868804f1b7c2cd87611945008e02e934d00ca19fc3b18b8d13f62edc10881a68043001c4fd401783e6005a001c0030309007e00181c0803b000c02d40198006031a00bc0030e5d005600184f88027000c049401180060ffa007c0031db9002e001932a8013000c167400182620002003c0390001000e190800180ba004c4b180650812001c08a8065002a002406e801100fe035c08d810501a21ecc46e807d001e160c00082bf016e002c1ee80d902ba171c024934d010a000c0fe81ad00a205ec6a180d51359002e00480dd0022019406b8001000e160c08a801500fe046c06888dd08ba029407280031d6a11d404c8b3c800300240038583022a019400a80dd002201fc06b811b020a005c000845d0016000c0b9804901760062001c00900ca034400a80dd000600741138fd71a0652447c2401d801203748c7904d0b16524200cc00901ba008c70781570ab6065a005c00900ca00440688017002a001c06e80d70b06000408280b107b2171c005801906160a0c0e280268033019400480dd01ae01f41c3831e80170044032800901ba035c00b8015000e160c00083d9016204140fd80268003002406e87b311ba019403e800f07ba0574005934d005a1c44000830d061e0a0414480d9020e09ec02481cb04da03e2000c00901ba0004102827f04fa041c0e9820706f200ac08040078012019400880dd0032102406b806511ba001c1ee40198012019400880dd01da0024068806501ca002400c801f062a292c00e401f81ca0a2413d86cd003b0e1c32e4019801201f430e40118012047c725801114220212008c009023e392c0948065122604bc00b807d01ba00440468319024e0a04204828904f628e42c1809b295e019c00f80150032007456181ad1575007679a847b128652ec3394011802e160c00880651226002408f8e4b295e019c00e807d050e0c6c3d3801f025204bc23d8943015e0d5c32e84bf0ce500469f38a4b002e01944898009023e392ca578067003a01f4143831b0f4e007c2c18129025e237406e874b0e9a02bc0c6865d06ae1a34363935b02c600440b88283013624ca00ec8dd00ca05742ec80ff04fa1a3c1418046802f001c46e8065001201f406e800f162e08cc20380a901ad0026032805d11ba258c012815d001203dc0078017014600cc01a806d01ce00bc00e4017804a03240048963002e047c0ff811b022a017446e803102ba003c01d8029007a00dc0bd81eb012a078c0108204807b01fc00a402980760094064800912c6005c0008efb0236045408f805d11ba00c40ae87730052060c01b9083009e01ea01dc05d297d00a601480d6806313dc204402982e60622012c05d27cd008e0c481f6803b1c5425885652449006e0f580948033052c11a81088017002c0618014802703249f34009802601d400d801900260324004805d004601c446e8d4312c6003c9a680250052005401880511a1231b45e4801d1a2500c65f48ca51b1e00746ae4025801e01b415481e31532009487f80db194900a62ad836f0d7a1a4c02980aa804b003c03682a903c62a644e890fe804728a43b1800a803b00bc895863c80331dbc00c401b80d6010200cc01911ba03a200cc0130192017400c863100ca01144b181530192186c039876b195e00bc0e7809c803301a4009c06500ba52fc02e800900320074009801b02ba003c011823302ba025c040402380ba006400480130036057401188dd07b9008e02e80090032004c00d801d02ba008c102820901061b14363805301ae3b5c007840502a20edc33b82a701c1008e100802515a2020200dc01d002a006c000828704f60a249ea80910076229c01180fb06e9004e02e8029007a004c3fd40298012156c22e805d00320074029800f0d720574345817d012a02940f1838b002a400c014810300420c140188fcc8043134c01040298716) (ReplayFast.packedGroup 2 0xca02d4015805d00021d8c02b400191ba40cc0748017001e004c00081cf00060014012867f000e01940178211003225ec2cd81a71e8e14144af888f0112222c0628b55159d001e03288dd001e005c030800320660004012867f039e03a40178211002a305c608947d000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38961 : (runProg 6 (evenMask 217) (s38961,get4 s38961 0) p38961).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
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
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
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
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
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
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h64 h76 h84 h87 h96 h104 h108 h127
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u12 := (R u76 Z546 76)
  have u23 := (R u87 Z1129 87)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s38961 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3547,Z6889,(R u1 Z4 1)⟩,⟨(R (R Z967 u67 67) u84 84),(R Z5093 u84 84),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1805,(R Z5509 u96 96),Z1805,Z1805⟩,⟨Z2648,Z6028,Z2648,Z2648⟩⟩,⟨⟨Z292,Z3738,(R Z7132 u104 104),Z292⟩,⟨(R u87 (R u71 Z1167 71) 87),(R Z5184 u84 84),(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,⟨Z1975,(R Z5613 u96 96),Z1975,Z1975⟩,⟨(R u126 Z2800 126),Z6252,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R Z518 u12 12),(R Z4441 u96 96),Z7515,(R Z518 u12 12)⟩,⟨Z1372,(R Z5297 u127 127),Z1372,Z1372⟩,⟨Z2241,Z5710,Z2241,Z2241⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6496,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z696,(R (R Z4990 u96 96) u127 127),Z7741,Z696⟩,⟨(R Z1574 u23 23),(R Z5411 u127 127),(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨(R (R (R Z2451 u79 79) u103 103) u127 127),Z5833,(R (R (R Z2451 u79 79) u103 103) u127 127),(R (R (R Z2451 u79 79) u103 103) u127 127)⟩,⟨Z3326,Z6715,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3596,Z6925,(R u65 Z31 65)⟩,⟨Z986,(R (R Z5116 u84 84) u96 96),Z986,Z986⟩,⟨Z1837,Z5534,Z1837,Z1837⟩,⟨Z2669,(R Z6082 u104 104),Z2669,Z2669⟩⟩,⟨⟨(R u7 Z339 7),Z3789,Z7254,(R u7 Z339 7)⟩,⟨(R Z1205 u23 23),Z5208,(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨Z2047,(R Z5633 u96 96),Z2047,Z2047⟩,⟨Z2836,(R Z6332 u104 104),Z2836,Z2836⟩⟩,⟨⟨(R u108 (R u76 Z582 76) 108),(R Z4905 u84 84),Z7554,(R u108 (R u76 Z582 76) 108)⟩,⟨Z1394,Z5321,Z1394,Z1394⟩,⟨(R u108 (R u76 Z2286 76) 108),Z5741,(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,⟨(R u121 Z3047 121),Z6538,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z725 7),Z5033,Z7766,(R u7 Z725 7)⟩,⟨(R u1 Z1663 1),Z5428,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2522 57),(R Z5852 u127 127),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3384,Z6783,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3656,Z6975,(R u65 Z64 65)⟩,⟨(R u87 Z1064 87),(R Z5135 u84 84),(R u87 Z1064 87),(R u87 Z1064 87)⟩,⟨Z1885,Z5577,Z1885,Z1885⟩,⟨Z2685,Z6132,Z2685,Z2685⟩⟩,⟨⟨(R u65 Z418 65),Z3835,Z7355,(R u65 Z418 65)⟩,⟨(R u121 Z1276 121),(R Z5239 u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2123 121),(R (R Z5649 u96 96) u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2888,Z6392,Z2888,Z2888⟩⟩,⟨⟨Z623,Z4946,(R Z7607 u104 104),Z623⟩,⟨Z1447,(R Z5350 u96 96),Z1447,Z1447⟩,⟨Z2344,Z5772,Z2344,Z2344⟩,⟨(R u126 Z3198 126),Z6596,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u65 Z851 65),Z5052,(R Z7824 u104 104),(R u65 Z851 65)⟩,⟨Z1724,Z5452,Z1724,Z1724⟩,⟨(R Z2584 u58 58),(R Z5872 u127 127),(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3446,Z6829,Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z164,Z3694,Z7055,Z164⟩,⟨Z1113,(R Z5163 u84 84),Z1113,Z1113⟩,⟨Z1928,(R Z5595 u96 96),Z1928,Z1928⟩,⟨(R Z2717 u84 84),Z6194,(R Z2717 u84 84),(R Z2717 u84 84)⟩⟩,⟨⟨Z476,Z3883,Z7451,Z476⟩,⟨Z1331,Z5264,Z1331,Z1331⟩,⟨Z2207,Z5685,Z2207,Z2207⟩,⟨(R u121 Z2949 121),Z6444,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z663,Z4968,Z7690,Z663⟩,⟨Z1498,Z5388,Z1498,Z1498⟩,⟨Z2404,Z5805,Z2404,Z2404⟩,⟨(R u64 (R u62 Z3267 62) 64),Z6650,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨(R Z911 u84 84),(R Z5076 u84 84),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1761,Z5486,Z1761,Z1761⟩,⟨Z2620,Z5988,Z2620,Z2620⟩,⟨Z3505,(R Z6851 u104 104),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3564,Z6893,(R u1 Z9 1)⟩,⟨Z974,(R Z5097 u84 84),Z974,Z974⟩,⟨(R (R Z1816 u67 67) u103 103),(R Z5513 u96 96),(R (R Z1816 u67 67) u103 103),(R (R Z1816 u67 67) u103 103)⟩,⟨Z2656,Z6040,Z2656,Z2656⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),Z3756,Z7145,(R (R Z296 u69 69) u72 72)⟩,⟨(R u87 (R u71 Z1174 71) 87),(R Z5188 u84 84),(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,⟨(R u7 Z1986 7),(R Z5618 u96 96),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z2809 126),Z6268,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u76 Z529 76),(R Z4459 u96 96),Z7523,(R u76 Z529 76)⟩,⟨Z1376,Z5304,Z1376,Z1376⟩,⟨(R u108 Z2273 108),Z5718,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3018,Z6506,Z3018,Z3018⟩⟩,⟨⟨Z702,(R Z5001 u127 127),Z7746,Z702⟩,⟨(R u87 Z1590 87),(R Z5416 u127 127),(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨(R u64 Z2462 64),(R Z5837 u127 127),(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3351,Z6725,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z35,Z3610,Z6937,Z35⟩,⟨Z990,(R (R Z5120 u84 84) u96 96),Z990,Z990⟩,⟨Z1847,Z5549,Z1847,Z1847⟩,⟨Z2673,Z6100,Z2673,Z2673⟩⟩,⟨⟨(R u7 Z343 7),Z3803,(R Z7273 u104 104),(R u7 Z343 7)⟩,⟨(R (R (R Z1234 u72 72) u84 84) u96 96),Z5220,(R (R (R Z1234 u72 72) u84 84) u96 96),(R (R (R Z1234 u72 72) u84 84) u96 96)⟩,⟨Z2054,(R (R Z5637 u96 96) u127 127),Z2054,Z2054⟩,⟨(R Z2848 u23 23),Z6352,(R Z2848 u23 23),(R Z2848 u23 23)⟩⟩,⟨⟨(R u108 (R u76 Z587 76) 108),(R Z4918 u84 84),Z7578,(R u108 (R u76 Z587 76) 108)⟩,⟨Z1399,(R Z5326 u127 127),Z1399,Z1399⟩,⟨Z2295,Z5748,Z2295,Z2295⟩,⟨(R u121 Z3060 121),(R Z6552 u104 104),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R Z780 u12 12),Z5037,Z7774,(R Z780 u12 12)⟩,⟨(R u1 Z1672 1),(R Z5432 u96 96),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2541 121),Z5858,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3390,Z6795,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3665,Z6992,(R u65 Z68 65)⟩,⟨Z1077,(R Z5141 u84 84),Z1077,Z1077⟩,⟨Z1895,Z5581,Z1895,Z1895⟩,⟨Z2694,(R Z6150 u104 104),Z2694,Z2694⟩⟩,⟨⟨(R u65 Z427 65),Z3858,Z7368,(R u65 Z427 65)⟩,⟨Z1282,(R Z5243 u96 96),Z1282,Z1282⟩,⟨Z2131,Z5656,Z2131,Z2131⟩,⟨(R (R Z2925 u104 104) u128 128),Z6408,(R (R Z2925 u104 104) u128 128),(R (R Z2925 u104 104) u128 128)⟩⟩,⟨⟨Z632,Z4952,Z7616,Z632⟩,⟨(R (R Z1470 u30 30) u61 61),Z5361,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u126 Z2377 126),(R Z5778 u127 127),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R u126 Z3206 126),(R Z6610 u104 104),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z868,(R Z5056 u127 127),Z868,Z868⟩,⟨Z1735,Z5457,Z1735,Z1735⟩,⟨Z2590,Z5962,Z2590,Z2590⟩,⟨Z3454,Z6837,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3710,Z7068,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1119,(R Z5169 u84 84),Z1119,Z1119⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5599 u96 96),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2738,Z6206,Z2738,Z2738⟩⟩,⟨⟨(R u76 Z480 76),(R (R Z4137 u84 84) u96 96),(R Z7463 u104 104),(R u76 Z480 76)⟩,⟨Z1339,Z5275,Z1339,Z1339⟩,⟨(R Z2213 u44 44),Z5693,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u121 Z2953 121),Z6460,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4978 u127 127),Z7698,(R (R Z678 u30 30) u46 46)⟩,⟨(R u126 Z1536 126),Z5395,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2412,Z5812,Z2412,Z2412⟩,⟨(R u64 (R u62 Z3277 62) 64),Z6666,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨Z915,(R Z5080 u84 84),Z915,Z915⟩,⟨Z1765,Z5491,Z1765,Z1765⟩,⟨Z2632,Z6000,Z2632,Z2632⟩,⟨Z3517,Z6863,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3570,Z6898,(R u1 Z14 1)⟩,⟨Z978,(R Z5107 u84 84),Z978,Z978⟩,⟨Z1821,(R Z5517 u96 96),Z1821,Z1821⟩,⟨Z2661,Z6052,Z2661,Z2661⟩⟩,⟨⟨(R u7 Z306 7),Z3776,Z7195,(R u7 Z306 7)⟩,⟨Z1193,(R (R Z5192 u84 84) u127 127),Z1193,Z1193⟩,⟨(R u7 Z1993 7),(R Z5623 u96 96),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z2816 126),Z6288,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u76 Z574 76),Z4603,Z7529,(R u76 Z574 76)⟩,⟨Z1386,Z5308,Z1386,Z1386⟩,⟨(R u108 (R u76 Z2277 76) 108),(R Z5731 u127 127),(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,⟨(R u57 Z3022 57),(R Z6516 u104 104),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z710 7),Z5012,Z7752,(R u7 Z710 7)⟩,⟨(R u64 Z1613 64),Z5420,(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨(R u108 Z2487 108),Z5841,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3357,Z6738,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3633,Z6951,(R u1 Z39 1)⟩,⟨(R Z1044 u23 23),(R (R Z5124 u84 84) u96 96),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z1854,Z5559,Z1854,Z1854⟩,⟨Z2677,Z6112,Z2677,Z2677⟩⟩,⟨⟨(R u1 Z392 1),Z3809,Z7294,(R u1 Z392 1)⟩,⟨(R u57 Z1244 57),Z5227,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u57 Z2086 57),(R Z5641 u96 96),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u87 Z2855 87),Z6362,(R u87 Z2855 87),(R u87 Z2855 87)⟩⟩,⟨⟨(R u108 (R u76 Z591 76) 108),(R Z4924 u96 96),Z7589,(R u108 (R u76 Z591 76) 108)⟩,⟨Z1407,(R Z5342 u96 96),Z1407,Z1407⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5752 u127 127),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨(R (R Z3095 u44 44) u58 58),Z6564,(R (R Z3095 u44 44) u58 58),(R (R Z3095 u44 44) u58 58)⟩⟩,⟨⟨Z811,(R Z5041 u127 127),Z7797,Z811⟩,⟨(R u65 Z1695 65),(R Z5436 u96 96),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2548 121),(R Z5862 u127 127),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3424,Z6805,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3674,(R Z6996 u104 104),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5147 u84 84) u127 127),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1905,(R Z5585 u127 127),Z1905,Z1905⟩,⟨Z2700,Z6166,Z2700,Z2700⟩⟩,⟨⟨Z436,Z3863,(R Z7418 u104 104),Z436⟩,⟨(R Z1312 u58 58),Z5255,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5669,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R (R Z2930 u104 104) u128 128),Z6420,(R (R Z2930 u104 104) u128 128),(R (R Z2930 u104 104) u128 128)⟩⟩,⟨⟨(R (R Z647 u69 69) u79 79),Z4959,Z7643,(R (R Z647 u69 69) u79 79)⟩,⟨Z1478,(R Z5372 u127 127),Z1478,Z1478⟩,⟨(R u126 Z2386 126),(R Z5785 u127 127),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨(R (R u126 Z3210 126) u128 128),Z6626,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨Z882,(R Z5066 u84 84),Z882,Z882⟩,⟨Z1746,Z5467,Z1746,Z1746⟩,⟨Z2605,Z5972,Z2605,Z2605⟩,⟨Z3470,Z6841,Z3470,Z3470⟩⟩⟩,⟨⟨⟨Z247,Z3716,Z7075,Z247⟩,⟨Z1125,(R Z5173 u84 84),Z1125,Z1125⟩,⟨Z1959,(R Z5603 u96 96),Z1959,Z1959⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6216 u104 104),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z485,(R Z4183 u84 84),Z7490,Z485⟩,⟨Z1347,Z5287,Z1347,Z1347⟩,⟨(R u108 Z2221 108),(R Z5697 u127 127),(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨(R u121 Z2957 121),Z6468,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z684,(R Z4982 u96 96),Z7712,Z684⟩,⟨(R Z1547 u96 96),Z5399,(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨Z2418,Z5819,Z2418,Z2418⟩,⟨Z3317,(R Z6680 u104 104),Z3317,Z3317⟩⟩,⟨⟨Z926,(R Z5084 u84 84),Z926,Z926⟩,⟨Z1771,Z5499,Z1771,Z1771⟩,⟨Z2637,Z6008,Z2637,Z2637⟩,⟨Z3524,(R Z6869 u104 104),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3591,Z6918,(R u1 Z18 1)⟩,⟨Z982,(R Z5112 u84 84),Z982,Z982⟩,⟨Z1828,Z5521,Z1828,Z1828⟩,⟨Z2665,Z6068,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z335 7),Z3783,Z7206,(R u7 Z335 7)⟩,⟨Z1198,Z5201,Z1198,Z1198⟩,⟨Z2038,(R Z5629 u96 96),Z2038,Z2038⟩,⟨Z2826,Z6308,Z2826,Z2826⟩⟩,⟨⟨(R u76 Z578 76),(R Z4707 u127 127),Z7543,(R u76 Z578 76)⟩,⟨Z1390,(R Z5312 u127 127),Z1390,Z1390⟩,⟨(R u108 Z2282 108),Z5736,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨(R u57 Z3032 57),Z6528,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z719 7),(R Z5020 u127 127),Z7758,(R u7 Z719 7)⟩,⟨Z1623,Z5424,Z1623,Z1623⟩,⟨(R u57 Z2509 57),Z5848,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3375,(R Z6759 u104 104),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3647,Z6963,(R u1 Z44 1)⟩,⟨(R u87 Z1050 87),(R Z5128 u84 84),(R u87 Z1050 87),(R u87 Z1050 87)⟩,⟨(R u108 Z1864 108),Z5564,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2681,Z6124,Z2681,Z2681⟩⟩,⟨⟨(R u1 Z402 1),Z3824,Z7310,(R u1 Z402 1)⟩,⟨(R u121 Z1268 121),(R Z5235 u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2115 121),(R Z5645 u96 96),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2878,Z6374,Z2878,Z2878⟩⟩,⟨⟨Z609,Z4935,Z7594,Z609⟩,⟨Z1424,(R Z5346 u96 96),Z1424,Z1424⟩,⟨Z2334,Z5766,Z2334,Z2334⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6576,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u65 Z840 65),Z5048,(R Z7810 u104 104),(R u65 Z840 65)⟩,⟨(R u65 Z1703 65),(R Z5440 u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2563,(R Z5868 u127 127),Z2563,Z2563⟩,⟨Z3430,Z6811,Z3430,Z3430⟩⟩⟩,⟨⟨⟨Z141,Z3689,Z7009,Z141⟩,⟨Z1104,(R Z5155 u84 84),Z1104,Z1104⟩,⟨(R Z1922 u69 69),(R Z5589 u96 96),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨Z2709,Z6180,Z2709,Z2709⟩⟩,⟨⟨(R Z462 u12 12),Z3875,Z7444,(R Z462 u12 12)⟩,⟨Z1317,Z5259,Z1317,Z1317⟩,⟨(R u108 Z2177 108),Z5673,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u57 Z2945 57),(R Z6432 u104 104),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z652,Z4963,Z7652,Z652⟩,⟨Z1487,Z5380,Z1487,Z1487⟩,⟨(R u126 Z2393 126),(R Z5795 u127 127),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3231,(R Z6636 u104 104),Z3231,Z3231⟩⟩,⟨⟨Z907,(R Z5071 u84 84),Z907,Z907⟩,⟨Z1757,Z5477,Z1757,Z1757⟩,⟨Z2611,Z5980,Z2611,Z2611⟩,⟨Z3498,Z6846,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z269,Z3722,Z7092,Z269⟩,⟨(R u87 (R u71 Z1158 71) 87),(R Z5178 u84 84),(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,⟨(R Z1971 u104 104),(R Z5608 u96 96),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2767,Z6236,Z2767,Z2767⟩⟩,⟨⟨Z512,Z4299,Z7499,Z512⟩,⟨Z1358,(R Z5291 u127 127),Z1358,Z1358⟩,⟨Z2226,Z5703,Z2226,Z2226⟩,⟨(R u121 Z2961 121),Z6484,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z689,(R Z4986 u96 96),Z7734,Z689⟩,⟨Z1557,Z5406,Z1557,Z1557⟩,⟨Z2427,Z5829,Z2427,Z2427⟩,⟨Z3321,Z6708,Z3321,Z3321⟩⟩,⟨⟨(R Z943 u23 23),(R Z5088 u84 84),(R Z943 u23 23),(R Z943 u23 23)⟩,⟨Z1788,(R Z5505 u127 127),Z1788,Z1788⟩,⟨Z2644,Z6020,Z2644,Z2644⟩,⟨Z3531,Z6885,Z3531,Z3531⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3550,Z6890,(R u1 Z5 1)⟩,⟨Z971,(R Z5094 u84 84),Z971,Z971⟩,⟨(R (R Z1813 u67 67) u103 103),(R Z5510 u96 96),(R (R Z1813 u67 67) u103 103),(R (R Z1813 u67 67) u103 103)⟩,⟨Z2649,Z6030,Z2649,Z2649⟩⟩,⟨⟨Z293,Z3739,Z7134,Z293⟩,⟨(R u87 (R u71 Z1169 71) 87),(R Z5185 u84 84),(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,⟨(R Z1976 u104 104),(R Z5614 u96 96),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u126 Z2803 126),Z6256,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z519,(R Z4443 u96 96),Z7516,Z519⟩,⟨Z1373,Z5301,Z1373,Z1373⟩,⟨(R u108 Z2269 108),Z5714,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6500,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z699,Z4991,Z7742,Z699⟩,⟨(R Z1577 u23 23),Z5413,(R Z1577 u23 23),(R Z1577 u23 23)⟩,⟨(R (R (R Z2452 u79 79) u103 103) u127 127),(R Z5834 u127 127),(R (R (R Z2452 u79 79) u103 103) u127 127),(R (R (R Z2452 u79 79) u103 103) u127 127)⟩,⟨Z3328,Z6716,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3606,Z6932,(R u65 Z32 65)⟩,⟨Z987,(R (R Z5117 u84 84) u96 96),Z987,Z987⟩,⟨(R Z1839 u44 44),Z5539,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2670,(R Z6084 u104 104),Z2670,Z2670⟩⟩,⟨⟨(R u7 Z340 7),Z3795,Z7255,(R u7 Z340 7)⟩,⟨(R Z1206 u23 23),(R Z5209 u96 96),(R Z1206 u23 23),(R Z1206 u23 23)⟩,⟨Z2048,(R Z5634 u96 96),Z2048,Z2048⟩,⟨Z2837,Z6340,Z2837,Z2837⟩⟩,⟨⟨(R u76 Z584 76),(R (R Z4908 u84 84) u96 96),Z7555,(R u76 Z584 76)⟩,⟨Z1395,Z5322,Z1395,Z1395⟩,⟨(R u108 (R u76 Z2287 76) 108),(R Z5742 u127 127),(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨(R u121 Z3048 121),Z6542,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z758,Z5034,Z7768,Z758⟩,⟨(R u1 Z1666 1),Z5429,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2525 57),Z5854,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3385,Z6786,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3658,Z6976,(R u65 Z65 65)⟩,⟨Z1067,(R Z5136 u84 84),Z1067,Z1067⟩,⟨Z1888,Z5578,Z1888,Z1888⟩,⟨Z2686,Z6134,Z2686,Z2686⟩⟩,⟨⟨(R u65 Z421 65),Z3837,(R Z7357 u104 104),(R u65 Z421 65)⟩,⟨(R u121 Z1277 121),(R Z5240 u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2125 121),(R Z5650 u96 96),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2897,Z6400,Z2897,Z2897⟩⟩,⟨⟨Z624,Z4948,Z7612,Z624⟩,⟨Z1461,(R (R Z5351 u96 96) u127 127),Z1461,Z1461⟩,⟨Z2345,(R Z5773 u127 127),Z2345,Z2345⟩,⟨(R u126 Z3199 126),Z6600,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u65 Z853 65),(R Z5053 u127 127),(R Z7826 u104 104),(R u65 Z853 65)⟩,⟨Z1726,(R Z5453 u127 127),Z1726,Z1726⟩,⟨(R (R Z2585 u54 54) u58 58),Z5956,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3447,Z6831,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3696,Z7058,(R Z166 u12 12)⟩,⟨Z1114,(R (R Z5164 u84 84) u127 127),Z1114,Z1114⟩,⟨Z1931,(R Z5596 u96 96),Z1931,Z1931⟩,⟨(R Z2718 u84 84),Z6196,(R Z2718 u84 84),(R Z2718 u84 84)⟩⟩,⟨⟨(R u76 Z477 76),Z4059,Z7453,(R u76 Z477 76)⟩,⟨Z1336,Z5265,Z1336,Z1336⟩,⟨Z2209,(R Z5686 u127 127),Z2209,Z2209⟩,⟨(R u121 Z2950 121),Z6448,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4971,(R Z7692 u104 104),(R (R Z675 u30 30) u46 46)⟩,⟨Z1499,(R Z5389 u127 127),Z1499,Z1499⟩,⟨Z2405,(R Z5806 u127 127),Z2405,Z2405⟩,⟨(R u64 (R u62 Z3268 62) 64),Z6652,(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨(R Z912 u84 84),(R Z5077 u84 84),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1762,(R Z5487 u127 127),Z1762,Z1762⟩,⟨Z2623,Z5990,Z2623,Z2623⟩,⟨Z3506,Z6854,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3566,Z6894,(R u1 Z11 1)⟩,⟨Z975,(R Z5100 u84 84),Z975,Z975⟩,⟨(R (R Z1817 u67 67) u103 103),(R Z5514 u96 96),(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨Z2658,Z6044,Z2658,Z2658⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),Z3757,Z7149,(R (R Z297 u69 69) u72 72)⟩,⟨(R u87 (R u71 Z1175 71) 87),(R (R Z5189 u84 84) u127 127),(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,⟨(R u7 Z1987 7),(R Z5619 u96 96),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z2812 126),Z6272,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z535,(R Z4463 u96 96),Z7524,Z535⟩,⟨Z1379,Z5305,Z1379,Z1379⟩,⟨(R u108 Z2274 108),Z5723,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u57 Z3019 57),Z6508,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z703,Z5006,Z7748,Z703⟩,⟨(R (R (R Z1602 u79 79) u96 96) u127 127),(R Z5417 u127 127),(R (R (R Z1602 u79 79) u96 96) u127 127),(R (R (R Z1602 u79 79) u96 96) u127 127)⟩,⟨Z2463,Z5838,Z2463,Z2463⟩,⟨Z3352,(R Z6726 u104 104),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3611,Z6939,(R u1 Z36 1)⟩,⟨Z992,(R (R Z5121 u84 84) u96 96),Z992,Z992⟩,⟨Z1848,(R Z5550 u127 127),Z1848,Z1848⟩,⟨Z2674,Z6104,Z2674,Z2674⟩⟩,⟨⟨(R u7 Z344 7),Z3805,Z7276,(R u7 Z344 7)⟩,⟨Z1235,(R Z5221 u127 127),Z1235,Z1235⟩,⟨Z2055,(R Z5638 u96 96),Z2055,Z2055⟩,⟨(R Z2849 u23 23),Z6356,(R Z2849 u23 23),(R Z2849 u23 23)⟩⟩,⟨⟨(R u108 (R u76 Z588 76) 108),(R Z4919 u84 84),Z7581,(R u108 (R u76 Z588 76) 108)⟩,⟨Z1401,Z5333,Z1401,Z1401⟩,⟨Z2310,(R Z5749 u127 127),Z2310,Z2310⟩,⟨(R Z3069 u127 127),Z6558,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R Z783 u12 12),Z5038,Z7776,(R Z783 u12 12)⟩,⟨(R u65 Z1689 65),(R Z5433 u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2542 121),(R Z5859 u127 127),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3413,Z6796,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3666,Z6993,(R u65 Z69 65)⟩,⟨Z1079,(R Z5142 u84 84),Z1079,Z1079⟩,⟨Z1897,Z5582,Z1897,Z1897⟩,⟨Z2695,(R Z6152 u104 104),Z2695,Z2695⟩⟩,⟨⟨(R u65 Z428 65),Z3859,Z7370,(R u65 Z428 65)⟩,⟨Z1288,(R Z5245 u96 96),Z1288,Z1288⟩,⟨Z2136,Z5660,Z2136,Z2136⟩,⟨(R Z2926 u128 128),Z6410,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨Z635,(R Z4953 u96 96),Z7617,Z635⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5362 u127 127),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u126 Z2380 126),Z5781,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨(R u126 Z3207 126),(R Z6612 u104 104),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z875,(R Z5058 u84 84),Z875,Z875⟩,⟨Z1739,Z5461,Z1739,Z1739⟩,⟨Z2596,Z5964,Z2596,Z2596⟩,⟨Z3456,Z6838,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3712,Z7069,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1121,(R Z5170 u84 84),Z1121,Z1121⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5600 u96 96),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6208,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u76 Z482 76),(R (R Z4139 u84 84) u96 96),Z7468,(R u76 Z482 76)⟩,⟨Z1340,(R Z5276 u127 127),Z1340,Z1340⟩,⟨(R u108 Z2216 108),Z5694,(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨(R u121 Z2954 121),Z6462,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z679,(R Z4979 u96 96),Z7704,Z679⟩,⟨(R u126 Z1544 126),(R Z5396 u127 127),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2413,(R Z5813 u127 127),Z2413,Z2413⟩,⟨(R u64 (R u62 Z3278 62) 64),Z6668,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨(R Z916 u84 84),(R Z5081 u84 84),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1766,(R Z5493 u127 127),Z1766,Z1766⟩,⟨Z2633,Z6002,Z2633,Z2633⟩,⟨Z3519,(R Z6864 u104 104),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3572,Z6899,(R u1 Z15 1)⟩,⟨Z979,(R Z5108 u84 84),Z979,Z979⟩,⟨Z1822,(R Z5518 u96 96),Z1822,Z1822⟩,⟨Z2662,Z6056,Z2662,Z2662⟩⟩,⟨⟨(R u7 Z308 7),Z3778,Z7200,(R u7 Z308 7)⟩,⟨Z1194,Z5193,Z1194,Z1194⟩,⟨(R u7 Z1995 7),(R (R Z5624 u96 96) u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z2818 126),Z6292,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u76 Z575 76),Z4651,Z7530,(R u76 Z575 76)⟩,⟨Z1387,(R Z5309 u127 127),Z1387,Z1387⟩,⟨(R u108 (R u76 Z2278 76) 108),Z5732,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨(R u57 Z3029 57),Z6522,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z713 7),Z5016,Z7753,(R u7 Z713 7)⟩,⟨Z1614,Z5421,Z1614,Z1614⟩,⟨(R u108 Z2493 108),(R Z5842 u127 127),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3359,Z6741,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3635,Z6956,(R u1 Z40 1)⟩,⟨(R Z1046 u23 23),(R (R Z5125 u84 84) u96 96),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R u108 Z1858 108),Z5561,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2678,Z6114,Z2678,Z2678⟩⟩,⟨⟨(R u1 Z395 1),Z3818,Z7297,(R u1 Z395 1)⟩,⟨(R u57 Z1248 57),Z5231,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2089 57),(R (R Z5642 u96 96) u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u87 Z2858 87),Z6364,(R u87 Z2858 87),(R u87 Z2858 87)⟩⟩,⟨⟨(R u108 (R u76 Z592 76) 108),Z4926,Z7590,(R u108 (R u76 Z592 76) 108)⟩,⟨Z1409,(R Z5343 u96 96),Z1409,Z1409⟩,⟨Z2325,Z5759,Z2325,Z2325⟩,⟨(R u108 Z3105 108),Z6566,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u1 Z814 1),Z5044,Z7800,(R u1 Z814 1)⟩,⟨(R u65 Z1698 65),(R Z5437 u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2550 121),Z5864,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3425,Z6807,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3675,Z6999,(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5148 u84 84),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R Z1919 u69 69) u103 103),(R Z5586 u127 127),(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨Z2703,Z6168,Z2703,Z2703⟩⟩,⟨⟨Z440,Z3864,Z7427,Z440⟩,⟨(R (R Z1313 u30 30) u58 58),Z5256,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z5670,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R u57 Z2939 57),Z6422,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R (R Z649 u69 69) u79 79),Z4960,Z7644,(R (R Z649 u69 69) u79 79)⟩,⟨Z1479,Z5375,Z1479,Z1479⟩,⟨(R u126 Z2388 126),(R Z5787 u127 127),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨(R u64 Z3219 64),Z6628,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨Z895,(R Z5068 u84 84),Z895,Z895⟩,⟨Z1750,Z5471,Z1750,Z1750⟩,⟨Z2607,Z5974,Z2607,Z2607⟩,⟨Z3471,Z6842,Z3471,Z3471⟩⟩⟩,⟨⟨⟨Z259,Z3718,Z7086,Z259⟩,⟨Z1126,(R Z5175 u84 84),Z1126,Z1126⟩,⟨Z1960,(R Z5604 u96 96),Z1960,Z1960⟩,⟨Z2757,Z6222,Z2757,Z2757⟩⟩,⟨⟨Z486,Z4259,Z7491,Z486⟩,⟨Z1349,Z5288,Z1349,Z1349⟩,⟨(R u108 Z2222 108),Z5699,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R u121 Z2958 121),Z6472,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z685,(R Z4983 u96 96),(R Z7713 u104 104),Z685⟩,⟨Z1553,Z5400,Z1553,Z1553⟩,⟨Z2423,(R Z5822 u127 127),Z2423,Z2423⟩,⟨Z3318,(R Z6682 u104 104),Z3318,Z3318⟩⟩,⟨⟨(R Z938 u23 23),(R Z5085 u84 84),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨Z1773,Z5501,Z1773,Z1773⟩,⟨Z2640,(R Z6010 u104 104),Z2640,Z2640⟩,⟨Z3525,(R Z6875 u104 104),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3593,Z6919,(R u65 Z21 65)⟩,⟨Z983,(R Z5113 u84 84),Z983,Z983⟩,⟨Z1830,Z5524,Z1830,Z1830⟩,⟨Z2666,Z6070,Z2666,Z2666⟩⟩,⟨⟨(R u7 Z336 7),Z3784,Z7217,(R u7 Z336 7)⟩,⟨Z1200,Z5204,Z1200,Z1200⟩,⟨Z2041,(R Z5630 u96 96),Z2041,Z2041⟩,⟨Z2827,Z6310,Z2827,Z2827⟩⟩,⟨⟨(R u108 (R u76 Z579 76) 108),(R Z4727 u127 127),Z7546,(R u108 (R u76 Z579 76) 108)⟩,⟨Z1391,(R Z5314 u96 96),Z1391,Z1391⟩,⟨(R u108 (R u76 Z2283 76) 108),(R Z5737 u127 127),(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,⟨(R u57 Z3033 57),Z6532,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z720 7),Z5026,(R Z7760 u104 104),(R u7 Z720 7)⟩,⟨(R u64 Z1625 64),Z5425,(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R u57 Z2512 57),(R Z5849 u127 127),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3376,Z6762,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3649,Z6965,(R u1 Z45 1)⟩,⟨(R u87 Z1051 87),(R Z5131 u84 84),(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨(R Z1867 u104 104),(R Z5565 u127 127),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2682,Z6126,Z2682,Z2682⟩⟩,⟨⟨(R u1 Z404 1),Z3825,Z7322,(R u1 Z404 1)⟩,⟨(R u121 Z1270 121),(R Z5236 u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2117 121),(R (R Z5646 u96 96) u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2884,Z6380,Z2884,Z2884⟩⟩,⟨⟨Z615,(R Z4936 u127 127),Z7595,Z615⟩,⟨(R u76 Z1430 76),(R Z5347 u96 96),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2336,(R Z5767 u127 127),Z2336,Z2336⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6580,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u65 Z843 65),Z5049,(R Z7818 u104 104),(R u65 Z843 65)⟩,⟨(R u65 Z1704 65),(R Z5441 u96 96),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2576,Z5869,Z2576,Z2576⟩,⟨Z3441,(R Z6813 u104 104),Z3441,Z3441⟩⟩⟩,⟨⟨⟨Z160,Z3690,Z7013,Z160⟩,⟨Z1105,(R (R Z5156 u84 84) u127 127),Z1105,Z1105⟩,⟨(R (R Z1923 u69 69) u103 103),(R Z5591 u96 96),(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,⟨(R Z2714 u84 84),Z6184,(R Z2714 u84 84),(R Z2714 u84 84)⟩⟩,⟨⟨(R u76 Z467 76),Z3880,Z7445,(R u76 Z467 76)⟩,⟨Z1319,Z5261,Z1319,Z1319⟩,⟨Z2187,(R Z5679 u127 127),Z2187,Z2187⟩,⟨(R u57 Z2946 57),Z6438,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z653,Z4964,Z7667,Z653⟩,⟨Z1495,(R Z5381 u127 127),Z1495,Z1495⟩,⟨(R u126 Z2394 126),Z5796,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨(R Z3237 u61 61),Z6642,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨Z908,(R (R Z5072 u84 84) u127 127),Z908,Z908⟩,⟨Z1758,Z5479,Z1758,Z1758⟩,⟨Z2612,Z5982,Z2612,Z2612⟩,⟨Z3500,Z6847,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z270,Z3733,Z7097,Z270⟩,⟨(R u87 (R u71 Z1161 71) 87),(R Z5180 u84 84),(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,⟨(R Z1972 u104 104),(R Z5610 u96 96),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2769,Z6240,Z2769,Z2769⟩⟩,⟨⟨(R Z514 u12 12),Z4313,Z7502,(R Z514 u12 12)⟩,⟨Z1363,Z5292,Z1363,Z1363⟩,⟨Z2230,Z5705,Z2230,Z2230⟩,⟨(R u121 Z2962 121),Z6488,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z692,(R Z4987 u96 96),(R Z7736 u104 104),Z692⟩,⟨Z1560,(R Z5407 u127 127),Z1560,Z1560⟩,⟨Z2428,Z5830,Z2428,Z2428⟩,⟨Z3322,Z6710,Z3322,Z3322⟩⟩,⟨⟨(R u87 Z954 87),(R (R Z5089 u84 84) u96 96),(R u87 Z954 87),(R u87 Z954 87)⟩,⟨Z1790,Z5506,Z1790,Z1790⟩,⟨Z2645,Z6022,Z2645,Z2645⟩,⟨Z3534,Z6886,Z3534,Z3534⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3551,Z6891,(R u1 Z6 1)⟩,⟨Z972,(R Z5095 u84 84),Z972,Z972⟩,⟨(R (R Z1814 u67 67) u103 103),(R Z5511 u96 96),(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨Z2651,Z6032,Z2651,Z2651⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z3741,Z7135,(R (R Z294 u69 69) u72 72)⟩,⟨(R u87 (R u71 Z1171 71) 87),(R (R Z5186 u84 84) u127 127),(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,⟨(R u7 Z1981 7),(R Z5615 u96 96),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z2806 126),Z6260,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u76 Z522 76),(R Z4451 u96 96),Z7521,(R u76 Z522 76)⟩,⟨Z1374,(R Z5302 u127 127),Z1374,Z1374⟩,⟨(R u108 Z2271 108),Z5715,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6502,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z700,Z4992,(R Z7743 u104 104),Z700⟩,⟨(R Z1578 u23 23),(R Z5414 u127 127),(R Z1578 u23 23),(R Z1578 u23 23)⟩,⟨(R (R (R Z2453 u79 79) u103 103) u127 127),Z5835,(R (R (R Z2453 u79 79) u103 103) u127 127),(R (R (R Z2453 u79 79) u103 103) u127 127)⟩,⟨Z3333,Z6721,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3608,Z6933,(R u65 Z33 65)⟩,⟨Z988,(R (R Z5118 u84 84) u96 96),Z988,Z988⟩,⟨(R Z1842 u44 44),Z5540,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨Z2671,Z6092,Z2671,Z2671⟩⟩,⟨⟨(R u7 Z341 7),Z3799,Z7265,(R u7 Z341 7)⟩,⟨(R Z1207 u23 23),Z5215,(R Z1207 u23 23),(R Z1207 u23 23)⟩,⟨Z2052,(R Z5635 u96 96),Z2052,Z2052⟩,⟨Z2839,Z6348,Z2839,Z2839⟩⟩,⟨⟨(R u108 (R u76 Z585 76) 108),(R Z4914 u84 84),Z7566,(R u108 (R u76 Z585 76) 108)⟩,⟨Z1396,Z5324,Z1396,Z1396⟩,⟨(R u108 (R u76 Z2288 76) 108),Z5744,(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩,⟨(R u121 Z3058 121),Z6548,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z774,(R Z5035 u127 127),Z7769,Z774⟩,⟨(R u1 Z1668 1),(R Z5430 u127 127),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u121 Z2535 121),Z5855,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3386,Z6791,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3661,Z6982,(R u65 Z66 65)⟩,⟨(R Z1074 u69 69),(R (R Z5137 u84 84) u127 127),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z1893,Z5579,Z1893,Z1893⟩,⟨Z2691,Z6136,Z2691,Z2691⟩⟩,⟨⟨(R u65 Z422 65),Z3840,Z7359,(R u65 Z422 65)⟩,⟨(R u121 Z1279 121),(R Z5241 u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2126 121),(R (R Z5651 u96 96) u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2911,Z6404,Z2911,Z2911⟩⟩,⟨⟨Z625,Z4950,(R Z7613 u104 104),Z625⟩,⟨Z1464,Z5353,Z1464,Z1464⟩,⟨Z2346,Z5776,Z2346,Z2346⟩,⟨(R u126 Z3204 126),Z6602,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z859,Z5054,(R Z7834 u104 104),Z859⟩,⟨Z1729,Z5455,Z1729,Z1729⟩,⟨(R (R Z2586 u54 54) u58 58),Z5958,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3451,Z6832,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3707,Z7059,(R u76 Z182 76)⟩,⟨Z1116,(R Z5167 u84 84),Z1116,Z1116⟩,⟨Z1937,(R (R Z5597 u96 96) u127 127),Z1937,Z1937⟩,⟨Z2719,Z6200,Z2719,Z2719⟩⟩,⟨⟨(R u76 Z478 76),Z4107,Z7454,(R u76 Z478 76)⟩,⟨Z1337,Z5266,Z1337,Z1337⟩,⟨(R Z2210 u44 44),Z5691,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u121 Z2951 121),Z6452,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4975,Z7695,(R (R Z676 u30 30) u46 46)⟩,⟨(R u126 Z1533 126),Z5393,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2407,Z5809,Z2407,Z2407⟩,⟨(R u64 (R u62 Z3275 62) 64),(R Z6656 u104 104),(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R Z913 u84 84),(R Z5078 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1763,Z5488,Z1763,Z1763⟩,⟨Z2625,Z5992,Z2625,Z2625⟩,⟨Z3509,Z6856,Z3509,Z3509⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3568,Z6895,(R u1 Z12 1)⟩,⟨Z976,(R (R Z5101 u84 84) u127 127),Z976,Z976⟩,⟨Z1818,(R Z5515 u96 96),Z1818,Z1818⟩,⟨Z2659,Z6046,Z2659,Z2659⟩⟩,⟨⟨(R Z298 u69 69),Z3763,(R Z7158 u104 104),(R Z298 u69 69)⟩,⟨(R u87 Z1177 87),(R Z5190 u84 84),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u7 Z1990 7),(R Z5620 u96 96),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z2813 126),(R Z6276 u104 104),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R (R Z545 u67 67) u79 79),(R (R Z4467 u96 96) u127 127),(R Z7526 u104 104),(R (R Z545 u67 67) u79 79)⟩,⟨Z1381,(R Z5306 u127 127),Z1381,Z1381⟩,⟨(R u108 (R u76 Z2275 76) 108),(R Z5724 u127 127),(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨(R u57 Z3020 57),Z6512,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z704,Z5010,(R Z7749 u104 104),Z704⟩,⟨Z1611,(R Z5418 u96 96),Z1611,Z1611⟩,⟨(R u64 Z2474 64),Z5839,(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3353,Z6732,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3613,Z6949,(R u1 Z37 1)⟩,⟨Z1023,(R (R Z5122 u84 84) u96 96),Z1023,Z1023⟩,⟨(R u108 Z1852 108),Z5557,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2675,Z6108,Z2675,Z2675⟩⟩,⟨⟨Z387,Z3806,(R Z7285 u104 104),Z387⟩,⟨(R u57 Z1239 57),(R Z5222 u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2056,(R Z5639 u96 96),Z2056,Z2056⟩,⟨(R Z2850 u23 23),Z6358,(R Z2850 u23 23),(R Z2850 u23 23)⟩⟩,⟨⟨(R u76 Z589 76),(R (R Z4920 u84 84) u127 127),Z7586,(R u76 Z589 76)⟩,⟨Z1403,(R Z5340 u96 96),Z1403,Z1403⟩,⟨(R (R Z2316 u46 46) u61 61),Z5750,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3071,Z6560,Z3071,Z3071⟩⟩,⟨⟨(R u76 Z797 76),Z5039,(R Z7777 u104 104),(R u76 Z797 76)⟩,⟨(R u65 Z1692 65),(R Z5434 u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2544 121),Z5860,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3415,Z6799,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3670,Z6994,(R u65 Z70 65)⟩,⟨Z1082,(R Z5145 u84 84),Z1082,Z1082⟩,⟨Z1902,(R Z5583 u127 127),Z1902,Z1902⟩,⟨Z2697,Z6158,Z2697,Z2697⟩⟩,⟨⟨(R u65 Z430 65),Z3861,Z7401,(R u65 Z430 65)⟩,⟨(R (R Z1310 u30 30) u58 58),(R (R Z5246 u96 96) u127 127),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z5661,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R (R Z2928 u104 104) u128 128),Z6412,(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨Z644,Z4955,(R Z7625 u104 104),Z644⟩,⟨(R (R Z1472 u30 30) u61 61),Z5363,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u126 Z2382 126),(R Z5782 u127 127),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨(R u126 Z3208 126),Z6620,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z877,(R (R Z5060 u84 84) u96 96),Z877,Z877⟩,⟨Z1741,Z5462,Z1741,Z1741⟩,⟨Z2599,Z5968,Z2599,Z2599⟩,⟨Z3458,Z6839,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3713,Z7072,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1123,(R (R Z5171 u84 84) u127 127),Z1123,Z1123⟩,⟨Z1955,(R Z5601 u96 96),Z1955,Z1955⟩,⟨(R (R Z2741 u54 54) u61 61),Z6212,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z483,(R Z4177 u84 84),(R Z7469 u104 104),Z483⟩,⟨Z1341,Z5283,Z1341,Z1341⟩,⟨(R u108 Z2217 108),Z5695,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u121 Z2955 121),Z6464,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z680,(R Z4980 u96 96),Z7705,Z680⟩,⟨(R u126 Z1545 126),Z5397,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2415,(R Z5815 u127 127),Z2415,Z2415⟩,⟨(R u64 (R u62 Z3279 62) 64),Z6672,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨Z917,(R Z5082 u84 84),Z917,Z917⟩,⟨Z1767,Z5494,Z1767,Z1767⟩,⟨Z2634,Z6004,Z2634,Z2634⟩,⟨Z3521,Z6866,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3574,Z6900,(R u1 Z16 1)⟩,⟨Z980,(R Z5110 u84 84),Z980,Z980⟩,⟨Z1824,(R Z5519 u96 96),Z1824,Z1824⟩,⟨Z2663,Z6060,Z2663,Z2663⟩⟩,⟨⟨(R u7 Z315 7),Z3780,Z7202,(R u7 Z315 7)⟩,⟨Z1195,(R Z5195 u96 96),Z1195,Z1195⟩,⟨(R u7 Z1996 7),(R Z5625 u96 96),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2821,Z6300,Z2821,Z2821⟩⟩,⟨⟨(R u108 (R u76 Z576 76) 108),Z4659,Z7531,(R u108 (R u76 Z576 76) 108)⟩,⟨Z1388,Z5310,Z1388,Z1388⟩,⟨(R u108 Z2279 108),Z5733,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨(R u57 Z3030 57),Z6524,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z714 7),Z5018,(R Z7754 u104 104),(R u7 Z714 7)⟩,⟨(R u64 Z1615 64),Z5422,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R (R Z2504 u104 104) u128 128),Z5844,(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,⟨Z3372,Z6756,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3642,Z6961,(R u1 Z41 1)⟩,⟨(R Z1047 u23 23),(R (R (R Z5126 u84 84) u96 96) u127 127),(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨(R u108 Z1859 108),Z5562,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2679,Z6118,Z2679,Z2679⟩⟩,⟨⟨(R u1 Z396 1),Z3821,Z7298,(R u1 Z396 1)⟩,⟨(R u57 Z1250 57),Z5233,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u57 Z2095 57),(R Z5643 u96 96),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u87 Z2864 87),Z6368,(R u87 Z2864 87),(R u87 Z2864 87)⟩⟩,⟨⟨(R u76 Z593 76),Z4927,Z7591,(R u76 Z593 76)⟩,⟨Z1412,(R Z5344 u96 96),Z1412,Z1412⟩,⟨Z2330,(R Z5760 u127 127),Z2330,Z2330⟩,⟨(R u108 Z3117 108),Z6568,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u1 Z817 1),(R Z5046 u127 127),Z7802,(R u1 Z817 1)⟩,⟨(R u65 Z1700 65),(R Z5438 u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2551 121),Z5866,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3427,Z6808,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3677,Z7001,(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5150 u84 84),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R (R Z1920 u69 69) u103 103),(R Z5587 u96 96),(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,⟨Z2704,Z6172,Z2704,Z2704⟩⟩,⟨⟨Z459,Z3866,Z7437,Z459⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5257 u127 127),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u108 Z2164 108),(R Z5671 u127 127),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u57 Z2940 57),Z6424,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z650 u69 69),Z4961,Z7645,(R Z650 u69 69)⟩,⟨Z1481,Z5376,Z1481,Z1481⟩,⟨(R u126 Z2390 126),(R Z5788 u127 127),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨(R u64 Z3220 64),Z6632,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z897,(R Z5069 u84 84),Z897,Z897⟩,⟨Z1754,(R Z5472 u127 127),Z1754,Z1754⟩,⟨Z2608,Z5976,Z2608,Z2608⟩,⟨Z3472,(R Z6843 u104 104),Z3472,Z3472⟩⟩⟩,⟨⟨⟨Z267,Z3719,Z7087,Z267⟩,⟨Z1127,(R Z5176 u84 84),Z1127,Z1127⟩,⟨Z1968,(R Z5606 u96 96),Z1968,Z1968⟩,⟨Z2764,Z6224,Z2764,Z2764⟩⟩,⟨⟨Z491,(R Z4263 u96 96),Z7492,Z491⟩,⟨Z1353,Z5289,Z1353,Z1353⟩,⟨(R u108 Z2223 108),Z5700,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u121 Z2959 121),(R Z6474 u104 104),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z686,(R Z4984 u96 96),Z7732,Z686⟩,⟨Z1554,Z5401,Z1554,Z1554⟩,⟨Z2425,(R Z5827 u127 127),Z2425,Z2425⟩,⟨Z3319,(R Z6688 u104 104),Z3319,Z3319⟩⟩,⟨⟨(R Z940 u23 23),(R Z5086 u84 84),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z1779,(R Z5502 u127 127),Z1779,Z1779⟩,⟨Z2642,(R Z6012 u104 104),Z2642,Z2642⟩,⟨Z3527,Z6883,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3594,Z6922,(R u65 Z22 65)⟩,⟨Z984,(R (R Z5114 u84 84) u127 127),Z984,Z984⟩,⟨Z1831,Z5529,Z1831,Z1831⟩,⟨Z2667,Z6074,Z2667,Z2667⟩⟩,⟨⟨(R u7 Z337 7),Z3786,Z7249,(R u7 Z337 7)⟩,⟨Z1201,Z5206,Z1201,Z1201⟩,⟨Z2042,(R (R Z5631 u96 96) u127 127),Z2042,Z2042⟩,⟨Z2828,Z6316,Z2828,Z2828⟩⟩,⟨⟨(R u76 Z580 76),(R Z4731 u127 127),Z7549,(R u76 Z580 76)⟩,⟨Z1392,Z5319,Z1392,Z1392⟩,⟨(R u108 (R u76 Z2284 76) 108),Z5739,(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨(R u57 Z3034 57),Z6534,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z722 7),Z5027,(R Z7761 u104 104),(R u7 Z722 7)⟩,⟨(R u64 Z1626 64),Z5426,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u57 Z2515 57),Z5850,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3380,Z6764,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3651,Z6972,(R u65 Z62 65)⟩,⟨Z1056,(R Z5132 u84 84),Z1056,Z1056⟩,⟨Z1871,(R Z5571 u127 127),Z1871,Z1871⟩,⟨Z2683,Z6128,Z2683,Z2683⟩⟩,⟨⟨(R u1 Z405 1),Z3830,Z7353,(R u1 Z405 1)⟩,⟨(R u121 Z1271 121),(R Z5237 u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2119 121),(R Z5647 u96 96),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2885,(R Z6382 u104 104),Z2885,Z2885⟩⟩,⟨⟨Z620,(R Z4939 u96 96),Z7596,Z620⟩,⟨(R u76 Z1436 76),(R Z5348 u96 96),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2339,Z5768,Z2339,Z2339⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6584 u104 104),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u65 Z845 65),(R Z5050 u127 127),Z7820,(R u65 Z845 65)⟩,⟨Z1712,(R (R Z5442 u96 96) u127 127),Z1712,Z1712⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z5870 u127 127),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3443,Z6816,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3691,Z7020,(R Z162 u12 12)⟩,⟨Z1108,(R Z5158 u84 84),Z1108,Z1108⟩,⟨Z1924,(R Z5592 u96 96),Z1924,Z1924⟩,⟨(R Z2715 u84 84),Z6188,(R Z2715 u84 84),(R Z2715 u84 84)⟩⟩,⟨⟨(R u76 Z469 76),Z3881,Z7446,(R u76 Z469 76)⟩,⟨Z1325,Z5262,Z1325,Z1325⟩,⟨Z2189,Z5680,Z2189,Z2189⟩,⟨(R u57 Z2947 57),Z6440,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z654,(R Z4965 u127 127),Z7688,Z654⟩,⟨Z1496,Z5383,Z1496,Z1496⟩,⟨Z2401,Z5799,Z2401,Z2401⟩,⟨(R u64 (R u62 Z3265 62) 64),Z6644,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨Z909,(R Z5073 u84 84),Z909,Z909⟩,⟨Z1759,(R Z5480 u127 127),Z1759,Z1759⟩,⟨Z2613,Z5984,Z2613,Z2613⟩,⟨Z3501,Z6848,Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z290,Z3735,Z7119,Z290⟩,⟨(R u87 (R u71 Z1163 71) 87),(R Z5181 u84 84),(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,⟨(R Z1973 u104 104),(R Z5611 u96 96),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2770,Z6244,Z2770,Z2770⟩⟩,⟨⟨(R Z515 u12 12),Z4395,Z7504,(R Z515 u12 12)⟩,⟨Z1365,Z5295,Z1365,Z1365⟩,⟨Z2233,(R Z5706 u127 127),Z2233,Z2233⟩,⟨(R u121 Z2963 121),Z6492,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z693,(R Z4988 u96 96),Z7739,Z693⟩,⟨Z1566,Z5409,Z1566,Z1566⟩,⟨(R (R Z2449 u79 79) u103 103),(R Z5831 u127 127),(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,⟨Z3323,Z6712,Z3323,Z3323⟩⟩,⟨⟨Z958,(R Z5091 u84 84),Z958,Z958⟩,⟨Z1791,(R Z5507 u127 127),Z1791,Z1791⟩,⟨Z2646,Z6024,Z2646,Z2646⟩,⟨Z3545,Z6887,Z3545,Z3545⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3563,Z6892,(R u1 Z7 1)⟩,⟨Z973,(R Z5096 u84 84),Z973,Z973⟩,⟨(R Z1815 u67 67),(R Z5512 u96 96),(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨Z2655,Z6036,Z2655,Z2655⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),Z3754,Z7137,(R (R Z295 u69 69) u72 72)⟩,⟨(R u87 (R u71 Z1172 71) 87),(R Z5187 u84 84),(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,⟨(R u7 Z1984 7),(R (R Z5616 u96 96) u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z2807 126),Z6264,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u76 Z523 76),(R Z4453 u96 96),Z7522,(R u76 Z523 76)⟩,⟨Z1375,Z5303,Z1375,Z1375⟩,⟨(R u108 (R u76 Z2272 76) 108),(R Z5716 u127 127),(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6504,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z701,Z5000,Z7745,Z701⟩,⟨(R Z1579 u23 23),Z5415,(R Z1579 u23 23),(R Z1579 u23 23)⟩,⟨Z2454,(R Z5836 u127 127),Z2454,Z2454⟩,⟨Z3341,Z6724,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z3609,Z6936,(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z989,(R (R Z5119 u84 84) u96 96),Z989,Z989⟩,⟨(R u108 Z1846 108),(R Z5541 u127 127),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2672,Z6094,Z2672,Z2672⟩⟩,⟨⟨(R u7 Z342 7),Z3801,(R Z7267 u104 104),(R u7 Z342 7)⟩,⟨(R u87 Z1212 87),Z5216,(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨Z2053,(R Z5636 u96 96),Z2053,Z2053⟩,⟨Z2842,Z6350,Z2842,Z2842⟩⟩,⟨⟨(R u76 Z586 76),(R Z4915 u84 84),Z7568,(R u76 Z586 76)⟩,⟨Z1398,Z5325,Z1398,Z1398⟩,⟨(R u108 Z2289 108),Z5745,(R u108 Z2289 108),(R u108 Z2289 108)⟩,⟨(R u121 Z3059 121),(R Z6550 u104 104),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z779 u12 12),Z5036,(R Z7771 u104 104),(R Z779 u12 12)⟩,⟨(R u1 Z1669 1),(R Z5431 u96 96),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u121 Z2538 121),(R Z5856 u127 127),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3388,Z6793,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3663,Z6985,(R u65 Z67 65)⟩,⟨Z1076,(R Z5138 u84 84),Z1076,Z1076⟩,⟨Z1894,(R Z5580 u127 127),Z1894,Z1894⟩,⟨Z2693,Z6148,Z2693,Z2693⟩⟩,⟨⟨(R u65 Z424 65),Z3854,Z7360,(R u65 Z424 65)⟩,⟨(R u121 Z1280 121),(R Z5242 u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2128 121),(R (R Z5652 u96 96) u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2917,Z6406,Z2917,Z2917⟩⟩,⟨⟨Z631,(R Z4951 u127 127),Z7615,Z631⟩,⟨(R (R Z1469 u30 30) u61 61),Z5356,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2347,Z5777,Z2347,Z2347⟩,⟨(R u126 Z3205 126),Z6604,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z864,(R Z5055 u127 127),Z864,Z864⟩,⟨Z1734,Z5456,Z1734,Z1734⟩,⟨Z2589,Z5960,Z2589,Z2589⟩,⟨Z3452,(R Z6834 u104 104),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),Z3708,Z7061,(R (R (R Z190 u67 67) u72 72) u84 84)⟩,⟨Z1118,(R Z5168 u84 84),Z1118,Z1118⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5598 u96 96),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2735,Z6202,Z2735,Z2735⟩⟩,⟨⟨(R u76 Z479 76),(R Z4123 u84 84),Z7461,(R u76 Z479 76)⟩,⟨Z1338,(R Z5267 u127 127),Z1338,Z1338⟩,⟨(R Z2212 u44 44),(R Z5692 u127 127),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u121 Z2952 121),Z6456,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4977,Z7697,(R (R Z677 u30 30) u46 46)⟩,⟨(R u126 Z1535 126),Z5394,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2408,(R Z5810 u127 127),Z2408,Z2408⟩,⟨(R u64 (R u62 Z3276 62) 64),Z6664,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R Z914 u84 84),(R Z5079 u84 84),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1764,Z5489,Z1764,Z1764⟩,⟨Z2629,Z5996,Z2629,Z2629⟩,⟨Z3515,Z6860,Z3515,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3569,(R Z6896 u104 104),(R u1 Z13 1)⟩,⟨Z977,(R (R Z5102 u84 84) u96 96),Z977,Z977⟩,⟨Z1819,(R Z5516 u96 96),Z1819,Z1819⟩,⟨Z2660,Z6048,Z2660,Z2660⟩⟩,⟨⟨(R u7 Z304 7),Z3775,Z7178,(R u7 Z304 7)⟩,⟨Z1182,(R (R Z5191 u84 84) u127 127),Z1182,Z1182⟩,⟨(R u7 Z1992 7),(R Z5622 u96 96),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z2815 126),Z6284,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u76 Z573 76),Z4575,Z7528,(R u76 Z573 76)⟩,⟨Z1384,Z5307,Z1384,Z1384⟩,⟨(R u108 Z2276 108),Z5730,(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨(R u57 Z3021 57),(R Z6514 u104 104),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z707 7),(R Z5011 u127 127),Z7751,(R u7 Z707 7)⟩,⟨Z1612,Z5419,Z1612,Z1612⟩,⟨(R u108 Z2481 108),Z5840,(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3355,Z6733,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3620,Z6950,(R u1 Z38 1)⟩,⟨Z1032,(R (R Z5123 u84 84) u96 96),Z1032,Z1032⟩,⟨(R u108 Z1853 108),(R Z5558 u127 127),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2676,Z6110,Z2676,Z2676⟩⟩,⟨⟨(R u1 Z389 1),Z3808,Z7293,(R u1 Z389 1)⟩,⟨(R u57 Z1242 57),Z5224,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2083,(R Z5640 u96 96),Z2083,Z2083⟩,⟨Z2852,Z6360,Z2852,Z2852⟩⟩,⟨⟨(R u108 (R u76 Z590 76) 108),Z4921,Z7588,(R u108 (R u76 Z590 76) 108)⟩,⟨Z1405,(R Z5341 u96 96),Z1405,Z1405⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5751 u127 127),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨(R u64 Z3089 64),Z6562,(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨(R (R (R Z808 u72 72) u79 79) u96 96),Z5040,Z7780,(R (R (R Z808 u72 72) u79 79) u96 96)⟩,⟨(R u65 Z1694 65),(R Z5435 u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2547 121),(R Z5861 u127 127),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3422,Z6804,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3671,Z6995,(R u65 Z71 65)⟩,⟨Z1088,(R Z5146 u84 84),Z1088,Z1088⟩,⟨Z1903,Z5584,Z1903,Z1903⟩,⟨Z2698,Z6160,Z2698,Z2698⟩⟩,⟨⟨(R u65 Z431 65),Z3862,Z7413,(R u65 Z431 65)⟩,⟨(R (R Z1311 u30 30) u58 58),Z5253,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z5662 u127 127),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R (R Z2929 u104 104) u128 128),Z6416,(R (R Z2929 u104 104) u128 128),(R (R Z2929 u104 104) u128 128)⟩⟩,⟨⟨(R (R Z646 u69 69) u79 79),Z4957,Z7633,(R (R Z646 u69 69) u79 79)⟩,⟨Z1476,Z5371,Z1476,Z1476⟩,⟨(R u126 Z2384 126),Z5784,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨(R u126 Z3209 126),Z6622,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z879,(R Z5061 u84 84),Z879,Z879⟩,⟨Z1744,(R Z5463 u127 127),Z1744,Z1744⟩,⟨Z2602,Z5970,Z2602,Z2602⟩,⟨Z3469,Z6840,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3715,Z7073,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1124,(R Z5172 u84 84),Z1124,Z1124⟩,⟨Z1957,(R Z5602 u96 96),Z1957,Z1957⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6214 u104 104),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z484,(R Z4179 u84 84),Z7473,Z484⟩,⟨Z1346,(R Z5284 u127 127),Z1346,Z1346⟩,⟨(R u108 Z2220 108),Z5696,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R u121 Z2956 121),Z6466,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z683,(R Z4981 u96 96),(R Z7707 u104 104),Z683⟩,⟨(R u126 Z1546 126),Z5398,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2417,(R Z5816 u127 127),Z2417,Z2417⟩,⟨(R u64 (R u62 Z3280 62) 64),(R Z6678 u104 104),(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨Z919,(R Z5083 u84 84),Z919,Z919⟩,⟨Z1770,(R Z5498 u127 127),Z1770,Z1770⟩,⟨Z2635,Z6006,Z2635,Z2635⟩,⟨Z3522,Z6867,Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3589,Z6909,(R u1 Z17 1)⟩,⟨Z981,(R Z5111 u84 84),Z981,Z981⟩,⟨Z1825,(R (R Z5520 u96 96) u127 127),Z1825,Z1825⟩,⟨Z2664,Z6062,Z2664,Z2664⟩⟩,⟨⟨(R (R u7 Z317 7) u23 23),Z3782,Z7205,(R (R u7 Z317 7) u23 23)⟩,⟨Z1197,Z5198,Z1197,Z1197⟩,⟨(R u7 Z1997 7),(R Z5628 u96 96),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2825,Z6304,Z2825,Z2825⟩⟩,⟨⟨(R u76 Z577 76),(R Z4671 u127 127),Z7540,(R u76 Z577 76)⟩,⟨Z1389,(R Z5311 u127 127),Z1389,Z1389⟩,⟨(R u108 (R u76 Z2281 76) 108),Z5734,(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨(R u57 Z3031 57),Z6526,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z716 7),Z5019,Z7757,(R u7 Z716 7)⟩,⟨(R u64 Z1616 64),Z5423,(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨Z2507,(R Z5846 u127 127),Z2507,Z2507⟩,⟨Z3373,Z6757,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3645,Z6962,(R u1 Z42 1)⟩,⟨(R Z1049 u23 23),(R Z5127 u84 84),(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨Z1860,Z5563,Z1860,Z1860⟩,⟨Z2680,Z6120,Z2680,Z2680⟩⟩,⟨⟨(R u1 Z398 1),Z3823,Z7300,(R u1 Z398 1)⟩,⟨(R u121 Z1265 121),(R Z5234 u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u57 Z2099 57),(R Z5644 u96 96),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R Z2872 u103 103) u127 127),Z6370,(R (R Z2872 u103 103) u127 127),(R (R Z2872 u103 103) u127 127)⟩⟩,⟨⟨Z599,Z4931,(R Z7592 u104 104),Z599⟩,⟨(R u76 Z1423 76),(R Z5345 u96 96),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2332,Z5765,Z2332,Z2332⟩,⟨(R Z3119 u128 128),Z6572,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R u1 Z823 1),Z5047,(R Z7809 u104 104),(R u1 Z823 1)⟩,⟨(R u65 Z1701 65),(R Z5439 u96 96),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2560,(R Z5867 u127 127),Z2560,Z2560⟩,⟨Z3428,Z6810,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3679,Z7002,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1103,(R Z5151 u84 84),Z1103,Z1103⟩,⟨(R (R Z1921 u69 69) u103 103),(R Z5588 u96 96),(R (R Z1921 u69 69) u103 103),(R (R Z1921 u69 69) u103 103)⟩,⟨Z2706,Z6176,Z2706,Z2706⟩⟩,⟨⟨(R Z461 u12 12),Z3868,(R Z7439 u104 104),(R Z461 u12 12)⟩,⟨Z1316,Z5258,Z1316,Z1316⟩,⟨Z2171,Z5672,Z2171,Z2171⟩,⟨(R u57 Z2941 57),Z6428,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R (R Z651 u69 69) u79 79),Z4962,Z7650,(R (R Z651 u69 69) u79 79)⟩,⟨Z1485,Z5378,Z1485,Z1485⟩,⟨(R u126 Z2391 126),Z5794,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨(R u64 Z3221 64),(R Z6634 u104 104),(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨Z899,(R Z5070 u84 84),Z899,Z899⟩,⟨Z1755,Z5474,Z1755,Z1755⟩,⟨Z2610,Z5978,Z2610,Z2610⟩,⟨Z3473,Z6845,Z3473,Z3473⟩⟩⟩,⟨⟨⟨Z268,Z3721,(R Z7090 u104 104),Z268⟩,⟨Z1128,(R (R Z5177 u84 84) u127 127),Z1128,Z1128⟩,⟨Z1969,(R (R Z5607 u96 96) u127 127),Z1969,Z1969⟩,⟨Z2766,Z6232,Z2766,Z2766⟩⟩,⟨⟨Z493,Z4291,Z7494,Z493⟩,⟨Z1355,Z5290,Z1355,Z1355⟩,⟨(R u108 Z2224 108),(R Z5701 u127 127),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u121 Z2960 121),(R Z6476 u104 104),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z687,(R Z4985 u96 96),Z7733,Z687⟩,⟨Z1556,(R Z5402 u127 127),Z1556,Z1556⟩,⟨Z2426,Z5828,Z2426,Z2426⟩,⟨Z3320,Z6704,Z3320,Z3320⟩⟩,⟨⟨(R Z942 u23 23),(R (R Z5087 u84 84) u127 127),(R Z942 u23 23),(R Z942 u23 23)⟩,⟨Z1787,Z5504,Z1787,Z1787⟩,⟨Z2643,Z6018,Z2643,Z2643⟩,⟨Z3530,Z6884,Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3595,Z6923,(R u65 Z23 65)⟩,⟨Z985,(R (R Z5115 u84 84) u96 96),Z985,Z985⟩,⟨Z1834,(R Z5531 u127 127),Z1834,Z1834⟩,⟨Z2668,Z6080,Z2668,Z2668⟩⟩,⟨⟨(R u7 Z338 7),Z3787,(R Z7252 u104 104),(R u7 Z338 7)⟩,⟨(R Z1203 u23 23),(R Z5207 u127 127),(R Z1203 u23 23),(R Z1203 u23 23)⟩,⟨Z2044,(R Z5632 u96 96),Z2044,Z2044⟩,⟨Z2830,Z6328,Z2830,Z2830⟩⟩,⟨⟨(R u108 (R u76 Z581 76) 108),(R Z4904 u84 84),Z7551,(R u108 (R u76 Z581 76) 108)⟩,⟨Z1393,Z5320,Z1393,Z1393⟩,⟨(R u108 Z2285 108),Z5740,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨(R u121 Z3046 121),Z6536,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z723 7),(R Z5028 u127 127),(R Z7762 u104 104),(R u7 Z723 7)⟩,⟨Z1659,Z5427,Z1659,Z1659⟩,⟨(R u57 Z2518 57),(R Z5851 u127 127),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3382,Z6769,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3653,Z6974,(R u65 Z63 65)⟩,⟨Z1058,(R Z5133 u84 84),Z1058,Z1058⟩,⟨Z1879,(R Z5576 u127 127),Z1879,Z1879⟩,⟨Z2684,Z6130,Z2684,Z2684⟩⟩,⟨⟨(R u65 Z415 65),Z3833,Z7354,(R u65 Z415 65)⟩,⟨(R u121 Z1274 121),(R Z5238 u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2121 121),(R Z5648 u96 96),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u64 Z2887 64),Z6390,(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨Z621,Z4942,Z7605,Z621⟩,⟨(R (R Z1442 u84 84) u96 96),(R Z5349 u96 96),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨Z2342,Z5771,Z2342,Z2342⟩,⟨(R u126 Z3197 126),Z6592,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u65 Z847 65),Z5051,Z7822,(R u65 Z847 65)⟩,⟨Z1723,Z5447,Z1723,Z1723⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z5871 u127 127),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3445,Z6819,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3692,Z7054,(R Z163 u12 12)⟩,⟨Z1110,(R Z5159 u84 84),Z1110,Z1110⟩,⟨Z1925,(R Z5593 u96 96),Z1925,Z1925⟩,⟨(R Z2716 u84 84),Z6192,(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨Z472,Z3882,(R Z7448 u104 104),Z472⟩,⟨Z1326,Z5263,Z1326,Z1326⟩,⟨Z2204,Z5683,Z2204,Z2204⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6442,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z657,(R Z4966 u96 96),Z7689,Z657⟩,⟨Z1497,Z5386,Z1497,Z1497⟩,⟨Z2402,(R Z5801 u127 127),Z2402,Z2402⟩,⟨(R u64 (R u62 Z3266 62) 64),Z6646,(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨Z910,(R (R Z5075 u84 84) u96 96),Z910,Z910⟩,⟨Z1760,Z5484,Z1760,Z1760⟩,⟨Z2619,Z5986,Z2619,Z2619⟩,⟨Z3503,Z6849,Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z291,Z3737,Z7130,Z291⟩,⟨(R u87 (R u71 Z1165 71) 87),(R (R Z5182 u84 84) u127 127),(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,⟨(R Z1974 u104 104),(R Z5612 u96 96),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2771,Z6248,Z2771,Z2771⟩⟩,⟨⟨(R Z517 u12 12),Z4407,Z7512,(R Z517 u12 12)⟩,⟨Z1369,Z5296,Z1369,Z1369⟩,⟨Z2235,(R Z5707 u127 127),Z2235,Z2235⟩,⟨(R u121 Z2964 121),Z6494,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z695,(R Z4989 u96 96),Z7740,Z695⟩,⟨Z1569,Z5410,Z1569,Z1569⟩,⟨(R (R Z2450 u79 79) u127 127),Z5832,(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z3324,Z6713,Z3324,Z3324⟩⟩,⟨⟨(R u87 Z961 87),(R Z5092 u84 84),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z1799,(R Z5508 u127 127),Z1799,Z1799⟩,⟨Z2647,Z6026,Z2647,Z2647⟩,⟨Z3546,Z6888,Z3546,Z3546⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38961 ok38961)

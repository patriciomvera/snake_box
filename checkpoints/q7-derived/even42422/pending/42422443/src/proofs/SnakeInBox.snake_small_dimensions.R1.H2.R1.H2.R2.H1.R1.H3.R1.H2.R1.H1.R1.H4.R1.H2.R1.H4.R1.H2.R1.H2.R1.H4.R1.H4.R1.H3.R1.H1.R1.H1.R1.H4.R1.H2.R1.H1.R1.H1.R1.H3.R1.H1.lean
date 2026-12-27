import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1
import Mathlib
namespace Q7.Orbit012556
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
def fstPort (b : Bool) : Nat := if b then 0 else 26
def sndPort (b : Bool) : Nat := if b then 36 else 56
def common (b : Bool) : List Nat := if b then [4,32] else [24,58]
def exclL (b : Bool) : List Nat := if b then [1,2,8,16] else [10,18,27,30]
def exclR (b : Bool) : List Nat := if b then [37,38,44,52] else [40,48,57,60]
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
    (degree : ∀ p ∈ [0,26,36,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012556
namespace Q7.Orbit012556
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

end Q7.Orbit012556
namespace Cert012556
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
end Cert012556
namespace Cert012556
open Q7.Orbit012556
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,26,36,56]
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
  if b then [7,11,13,14,19,21,22,25,28,31,35,41,42,47,49,50,55,59,61,62]
  else [3,5,6,9,12,15,17,20,23,29,33,34,39,43,45,46,51,53,54,63]
def which (s t x : Nat) := if x = 4 ∨ x = 24 then s else t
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
end Cert012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 26 36 56 = [0,1,2,5,5,6] := by decide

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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,26,36,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012556
open Q7.Orbit012556 Cert012556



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
private def s41828 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408175) (lf 13153894448) (lf 57349)) (node (lf 11611218053) (lf 1116999922857476160) (lf 11611218053) (lf 11611218053)) (node (lf 1679555) (lf 8265105209906579554348) (lf 1679555) (lf 1679555)) (node (lf 1639378441399468076) (lf 135804584968262) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 7379454317793767399556) (lf 3539287) (lf 1062934181703188506) (lf 7379454317793767399556)) (node (lf 16040452239) (lf 131951865495580) (lf 16040452239) (lf 16040452239)) (node (lf 52232641470535) (lf 1080987069293789256) (lf 52232641470535) (lf 52232641470535)) (node (lf 2056403) (lf 140746616209416) (lf 2056403) (lf 2056403))) (node (node (lf 31338296188937) (lf 107214061830190) (lf 1153029265336860732) (lf 31338296188937)) (node (lf 12416524441) (lf 1135032460087623780) (lf 12416524441) (lf 12416524441)) (node (lf 12839492374438441811996) (lf 806229005090111500) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 70926889558125) (lf 122055186694156) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 34636831121423) (lf 878300894658461736) (lf 34636831121423) (lf 34636831121423)) (node (lf 70922862567473) (lf 7084324430306089467934) (lf 70922862567473) (lf 70922862567473)) (node (lf 7181475939) (lf 15838576691) (lf 7181475939) (lf 7181475939)) (node (lf 141304358969569) (lf 9530114062) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 872488965) (lf 3506487) (lf 13153910852) (lf 872488965)) (node (lf 11745435815) (lf 1026937276360065108) (lf 11745435815) (lf 11745435815)) (node (lf 1062970472097415308) (lf 9371846805035894243374) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 9298226494919463764140) (lf 130853897093200) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 918828892453732493) (lf 3211625) (lf 8117450185926272122912) (lf 918828892453732493)) (node (lf 417827) (lf 837764098355052588) (lf 417827) (lf 417827)) (node (lf 16711868617) (lf 9372081006510169096264) (lf 16711868617) (lf 16711868617)) (node (lf 7852433461) (lf 990866690986606600) (lf 7852433461) (lf 7852433461))) (node (node (lf 32437673631771) (lf 878287699444989976) (lf 8191345268403510935620) (lf 32437673631771)) (node (lf 33539064504365) (lf 1080987066072563736) (lf 33539064504365) (lf 33539064504365)) (node (lf 9298167940976408625308) (lf 990890333708189708) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 141304224719069) (lf 720652910891106316) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 122606218043535) (lf 963877534184423468) (lf 122606218043535) (lf 122606218043535)) (node (lf 140750441873568) (lf 9150539910550412492830) (lf 140750441873568) (lf 140750441873568)) (node (lf 1099008066820260036) (lf 882803943993278496) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 9482770506747171700928) (lf 882783596853985294) (lf 9482770506747171700928) (lf 9482770506747171700928)))) (node (node (node (lf 4764852231) (lf 3547567) (lf 15972810832) (lf 4764852231)) (node (lf 12416524425) (lf 131956428505155) (lf 12416524425) (lf 12416524425)) (node (lf 53331750412361) (lf 8265006138411358617658) (lf 53331750412361) (lf 53331750412361)) (node (lf 140203773452495) (lf 5682227753418909384712) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 79724190736521) (lf 3506547) (lf 8781641058972081029152) (lf 79724190736521)) (node (lf 1564857) (lf 1035930178541109306) (lf 1564857) (lf 1564857)) (node (lf 1117010369560772760) (lf 9150621013826612281444) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 2040055) (lf 1071931485487415304) (lf 2040055) (lf 2040055))) (node (node (lf 981886983952629915) (lf 1144021517937393688) (lf 1153043558988234822) (lf 981886983952629915)) (node (lf 95507501207548606221221916) (lf 9297933718055750565916) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 140202699579551) (lf 98415820537870) (lf 140202699579551) (lf 140202699579551)) (node (lf 115457138711701987074490430) (lf 882782498147827724) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 53330676293661) (lf 1135014320159031342) (lf 53330676293661) (lf 53330676293661)) (node (lf 8412670172896167502018) (lf 8486403086197690269736) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 8121016361) (lf 12013142064) (lf 8121016361) (lf 8121016361)) (node (lf 3178765) (lf 1071934784022298638) (lf 3178765) (lf 3178765)))) (node (node (node (lf 92918464454791) (lf 3342667) (lf 1071941381091885082) (lf 92918464454791)) (node (lf 1941677) (lf 138554572242955) (lf 1941677) (lf 1941677)) (node (lf 51132995625029) (lf 1080987068756918336) (lf 51132995625029) (lf 51132995625029)) (node (lf 974965) (lf 639585918575034376) (lf 974965) (lf 974965))) (node (node (lf 2080579607) (lf 3441021) (lf 122052099489840) (lf 2080579607)) (node (lf 3825639465) (lf 131954818285640) (lf 3825639465) (lf 3825639465)) (node (lf 16846151899) (lf 16577003528) (lf 16846151899) (lf 16846151899)) (node (lf 8389615675) (lf 7231763265011608305676) (lf 8389615675) (lf 8389615675))) (node (node (lf 88521223397517) (lf 1144021518205829148) (lf 8781713149551467921500) (lf 88521223397517)) (node (lf 12953575611) (lf 9150485866255372320796) (lf 12953575611) (lf 12953575611)) (node (lf 70925010313249) (lf 2023472) (lf 70925010313249) (lf 70925010313249)) (node (lf 70927023841377) (lf 1152998479011381260) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 88521223381137) (lf 954870335869190202) (lf 88521223381137) (lf 88521223381137)) (node (lf 44535120453641) (lf 9372080988917983051816) (lf 44535120453641) (lf 44535120453641)) (node (lf 16846266603) (lf 135802839941188) (lf 16846266603) (lf 16846266603)) (node (lf 3522841) (lf 10335420442) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 90119) (lf 3211569) (lf 14898937904) (lf 90119)) (node (lf 15369412781) (lf 963880284506996808) (lf 15369412781) (lf 15369412781)) (node (lf 1794255) (lf 9150593961442522431532) (lf 1794255) (lf 1794255)) (node (lf 132507057823949) (lf 135805658841158) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1155085) (lf 3293533) (lf 9445723842328297963546) (lf 1155085)) (node (lf 26941189365801) (lf 756691608480841758) (lf 26941189365801) (lf 26941189365801)) (node (lf 12618104422856248573974) (lf 8486529204579442917448) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1728691) (lf 720650710391455752) (lf 1728691) (lf 1728691))) (node (node (lf 1261038683667218440) (lf 109964250185800) (lf 1071977664975962172) (lf 1261038683667218440)) (node (lf 1531963) (lf 1144040758854008934) (lf 1531963) (lf 1531963)) (node (lf 121510733455517) (lf 135799081664524) (lf 121510733455517) (lf 121510733455517)) (node (lf 68727329366109) (lf 5903651734897633214476) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 86441664369572614550798358) (lf 963877533915988008) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 96718788228421268288241712) (lf 1080958479172468766) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 6778806341) (lf 17181892736) (lf 6778806341) (lf 6778806341)) (node (lf 141304358772929) (lf 130851414065166) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 1122437) (lf 3440955) (lf 129755526299716) (lf 1122437)) (node (lf 15503581351) (lf 1135023667417153620) (lf 15503581351) (lf 15503581351)) (node (lf 7449747535) (lf 9297996781644673400884) (lf 7449747535) (lf 7449747535)) (node (lf 69826438291503) (lf 140746079264848) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 9961593097067773902854) (lf 3244397) (lf 87966299504672) (lf 9961593097067773902854)) (node (lf 1466515) (lf 131952939237420) (lf 1466515) (lf 1466515)) (node (lf 16711950549) (lf 1080990368768245846) (lf 16711950549) (lf 16711950549)) (node (lf 16712114357) (lf 990866690986704904) (lf 16712114357) (lf 16712114357))) (node (node (lf 85232590957988797898440714) (lf 878300893584719896) (lf 8781713136357328388164) (lf 85232590957988797898440714)) (node (lf 68723570860077) (lf 7379454319987958022172) (lf 68723570860077) (lf 68723570860077)) (node (lf 69825498701855) (lf 1062926485121556492) (lf 69825498701855) (lf 69825498701855)) (node (lf 1153060609606975724) (lf 882782497342357516) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 8191210140627843104918) (lf 131954482970668) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1614019) (lf 1080990365010149406) (lf 1614019) (lf 1614019)) (node (lf 7449927751) (lf 87966299349024) (lf 7449927751) (lf 7449927751)) (node (lf 9482761497348356702400) (lf 882783596854083598) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 10134560903) (lf 3260741) (lf 130856648556636) (lf 10134560903)) (node (lf 12483674284) (lf 1144037463741677664) (lf 12483674284) (lf 12483674284)) (node (lf 184724396580942) (lf 9371846811632964010042) (lf 184724396580942) (lf 184724396580942)) (node (lf 9372026984762366017710) (lf 630578719320277000) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 720655664502898824) (lf 3408249) (lf 8781713116566119088160) (lf 720655664502898824)) (node (lf 1564851) (lf 1144016569598197818) (lf 1564851) (lf 1564851)) (node (lf 6376104027) (lf 1135039062928752742) (lf 6376104027) (lf 6376104027)) (node (lf 2039929) (lf 1062924286098538504) (lf 2039929) (lf 2039929))) (node (node (lf 18143888236557) (lf 878300893853155356) (lf 999920069864292432) (lf 18143888236557)) (node (lf 95509714816837451367415836) (lf 6862999529118679597084) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 9371954918371161129118) (lf 98415820800014) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 141304358887647) (lf 8781532961585907662860) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 10625756967207516225564) (lf 900827139937992756) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 8412670172895966150788) (lf 1080987067146305576) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6778593321) (lf 129749620252720) (lf 6778593321) (lf 6778593321)) (node (lf 3293453) (lf 1062927584633421838) (lf 3293453) (lf 3293453)))) (node (node (node (lf 110512261111943) (lf 3260753) (lf 882790194058133530) (lf 110512261111943)) (node (lf 26941189316623) (lf 1135043458626453624) (lf 26941189316623) (lf 26941189316623)) (node (lf 1531287651155091538) (lf 1080989267780206656) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 1007699) (lf 9445372551661757775880) (lf 1007699) (lf 1007699))) (node (node (lf 10268893331) (lf 3408255) (lf 122052099571760) (lf 10268893331)) (node (lf 4362543129) (lf 1008922874427998292) (lf 4362543129) (lf 4362543129)) (node (lf 9224371956933029675162) (lf 882803942382665736) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17114833147) (lf 8190993956846249820172) (lf 17114833147) (lf 17114833147))) (node (node (lf 87971467575436) (lf 900827138461597726) (lf 87971467575436) (lf 87971467575436)) (node (lf 12819325103) (lf 1080987066340999196) (lf 12819325103) (lf 12819325103)) (node (lf 15101321437) (lf 16577495108) (lf 15101321437) (lf 15101321437)) (node (lf 70927023611969) (lf 9445723834631716569100) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 123705863938193) (lf 1035935129162006586) (lf 123705863938193) (lf 123705863938193)) (node (lf 4899512329) (lf 9297969755648862617644) (lf 4899512329) (lf 4899512329)) (node (lf 1958123) (lf 990899682174271556) (lf 1958123) (lf 1958123)) (node (lf 3490077) (lf 130852219371546) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1106053) (lf 3375413) (lf 13153894460) (lf 1106053)) (node (lf 125356406571176) (lf 131954818703432) (lf 125356406571176) (lf 125356406571176)) (node (lf 1925339) (lf 1080990365949673516) (lf 1925339) (lf 1925339)) (node (lf 132507057627309) (lf 120954265763920) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 9887652997285959254020) (lf 3318163) (lf 87966299324448) (lf 9887652997285959254020)) (node (lf 11215908654132681343016) (lf 131951999713310) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1108007568553951382) (lf 9371972920119112007752) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8121131109) (lf 720650712538939400) (lf 8121131109) (lf 8121131109))) (node (node (lf 10805780631) (lf 125357412974692) (lf 1062957271447289924) (lf 10805780631)) (node (lf 12819325083) (lf 1135043455203901560) (lf 12819325083) (lf 12819325083)) (node (lf 139103322218701) (lf 1112496869495832588) (lf 139103322218701) (lf 139103322218701)) (node (lf 114852675792889672658288700) (lf 693631313126834188) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 122606352326811) (lf 131954482937896) (lf 122606352326811) (lf 122606352326811)) (node (lf 96718788228420168508112928) (lf 7084387480700872769566) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 13134604257418382426180) (lf 84667764465690) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 141304224686305) (lf 720654009731645454) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 1613957) (lf 3195197) (lf 14764703814) (lf 1613957)) (node (lf 26940786663433) (lf 1035945575126450262) (lf 26940786663433) (lf 26940786663433)) (node (lf 5302181903) (lf 9298023803242437673012) (lf 5302181903) (lf 5302181903)) (node (lf 13503584176538181550126) (lf 1112518865097424988) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 96217938927759) (lf 3162479) (lf 1071944679626948640) (lf 96217938927759)) (node (lf 1387172460663054386) (lf 837768496401563700) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 16711852185) (lf 1080990369439334496) (lf 16711852185) (lf 16711852185)) (node (lf 16443547861) (lf 8117450172732132589576) (lf 16443547861) (lf 16443547861))) (node (node (lf 120407194837147) (lf 954870333587488792) (lf 130849266335814) (lf 120407194837147)) (node (lf 68723839311925) (lf 9150341751067296202780) (lf 68723839311925) (lf 68723839311925)) (node (lf 69825364418591) (lf 1112519959240359948) (lf 69825364418591) (lf 69825364418591)) (node (lf 1153060609204256988) (lf 999876089398820876) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 1318945) (lf 878307492130979886) (lf 1318945) (lf 1318945)) (node (lf 55531042054213) (lf 1080958479843557416) (lf 55531042054213) (lf 55531042054213)) (node (lf 1108016365720846502) (lf 1112511164489383968) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3416479) (lf 882783596988366862) (lf 3416479) (lf 3416479)))) (node (node (node (lf 747680011046158471) (lf 3211591) (lf 130857722298476) (lf 747680011046158471)) (node (lf 15704998062) (lf 1135032463510175844) (lf 15704998062) (lf 15704998062)) (node (lf 14430150867) (lf 9298167921729048674362) (lf 14430150867) (lf 14430150867)) (node (lf 9372022478413690945710) (lf 8707493781512778776584) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 87970662154376) (lf 3506553) (lf 107756837699632) (lf 87970662154376)) (node (lf 1564823) (lf 131954281414720) (lf 1564823) (lf 1564823)) (node (lf 6376087579) (lf 1144052859924365436) (lf 6376087579) (lf 6376087579)) (node (lf 17249018101) (lf 8781641045777941495816) (lf 17249018101) (lf 17249018101))) (node (node (lf 51129237069837) (lf 954870333855924252) (lf 1062971565098647632) (lf 51129237069837)) (node (lf 4362592287) (lf 7379535384781250838556) (lf 4362592287) (lf 4362592287)) (node (lf 53332690051153) (lf 1062947927880466446) (lf 53332690051153) (lf 53332690051153)) (node (lf 140203773386943) (lf 999876089399001100) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 106113677910173) (lf 1026927929504596020) (lf 106113677910173) (lf 106113677910173)) (node (lf 98531217785703672605851654) (lf 1080989266169593896) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1621361843262521384) (lf 12013060156) (lf 1621361843262521384) (lf 1621361843262521384)) (node (lf 3244303) (lf 8707854072781503954958) (lf 3244303) (lf 3244303)))) (node (node (node (lf 110511187435657) (lf 3391829) (lf 84667764621338) (lf 110511187435657)) (node (lf 11142112670088899641358) (lf 711654512695427100) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 14295916741) (lf 1144046259633373248) (lf 14295916741) (lf 14295916741)) (node (lf 2007267) (lf 9127297032) (lf 2007267) (lf 2007267))) (node (node (lf 10671546515) (lf 3211649) (lf 1071977664975962160) (lf 10671546515)) (node (lf 8120639513) (lf 131955757809750) (lf 8120639513) (lf 8120639513)) (node (lf 68725987057749) (lf 74774777298952) (lf 68725987057749) (lf 68725987057749)) (node (lf 17114816747) (lf 84671790792716) (lf 17114816747) (lf 17114816747))) (node (node (lf 120956816408716) (lf 1026927928028200990) (lf 120956816408716) (lf 120956816408716)) (node (lf 17114325167) (lf 9150620974244193681436) (lf 17114325167) (lf 17114325167)) (node (lf 15101321377) (lf 655411) (lf 15101321377) (lf 15101321377)) (node (lf 70926620958785) (lf 8781713105571002810380) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 123708011454617) (lf 1144021520219095098) (lf 123708011454617) (lf 123708011454617)) (node (lf 647235) (lf 8486367059599694495788) (lf 647235) (lf 647235)) (node (lf 68726792478821) (lf 1062957276212330564) (lf 68726792478821) (lf 68726792478821)) (node (lf 3522847) (lf 10737991712) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1597575) (lf 3522869) (lf 14898937916) (lf 1597575)) (node (lf 1368103) (lf 1144024264971190339) (lf 1368103) (lf 1368103)) (node (lf 13758931085) (lf 9298276000423524368428) (lf 13758931085) (lf 13758931085)) (node (lf 9298240007368016167116) (lf 129749620490291) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 112711552966797) (lf 3490145) (lf 990879885126238240) (lf 112711552966797)) (node (lf 1369129474381430824) (lf 900812294115098664) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 14430150809) (lf 1117024662405972040) (lf 14430150809) (lf 14430150809)) (node (lf 8389566549) (lf 9445453616455050592264) (lf 8389566549) (lf 8389566549))) (node (node (lf 12416458905) (lf 16107724944) (lf 999906875724660804) (lf 12416458905)) (node (lf 35738222026805) (lf 1080956279746527256) (lf 35738222026805) (lf 35738222026805)) (node (lf 8265136760400524181660) (lf 76971183071244) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 141304224768237) (lf 8707556834106585333772) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 122606352326799) (lf 878300894926897196) (lf 122606352326799) (lf 122606352326799)) (node (lf 140750441922744) (lf 8486403080700132130846) (lf 140750441922744) (lf 140750441922744)) (node (lf 134706081079493) (lf 1062947928685772826) (lf 134706081079493) (lf 134706081079493)) (node (lf 141303956250817) (lf 8117288046444081840142) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 2617319431) (lf 3375425) (lf 17180917830) (lf 2617319431)) (node (lf 3825606697) (lf 1144031966183538774) (lf 3825606697) (lf 3825606697)) (node (lf 16040845519) (lf 1080987067951611956) (lf 16040845519) (lf 16040845519)) (node (lf 140203907735759) (lf 1112519965682810988) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 927828394321764486) (lf 3482023) (lf 1062937480238071840) (lf 927828394321764486)) (node (lf 417815) (lf 1135006071808557108) (lf 417815) (lf 417815)) (node (lf 16711753881) (lf 1144046261780856928) (lf 16711753881) (lf 16711753881)) (node (lf 991351) (lf 74772159971336) (lf 991351) (lf 991351))) (node (node (lf 120409073901723) (lf 1035935126880305176) (lf 1071977664975962182) (lf 120409073901723)) (node (lf 33538661785629) (lf 7379472334386467536924) (lf 33538661785629) (lf 33538661785629)) (node (lf 140202833862871) (lf 12013649934) (lf 140202833862871) (lf 140202833862871)) (node (lf 69826438225983) (lf 76970512056332) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 53328528793625) (lf 1026927929101942830) (lf 53328528793625) (lf 53328528793625)) (node (lf 97926681115941660810297348) (lf 9150449844055423057960) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8121016421) (lf 12013060144) (lf 8121016421) (lf 8121016421)) (node (lf 3178761) (lf 78070694854670) (lf 3178761) (lf 3178761)))) (node (node (node (lf 9740205152082650513412) (lf 3162443) (lf 8117288053041151606810) (lf 9740205152082650513412)) (node (lf 59926672416781) (lf 1117019164512288870) (lf 59926672416781) (lf 59926672416781)) (node (lf 14430134419) (lf 1080973874617188416) (lf 14430134419) (lf 14430134419)) (node (lf 16175186156) (lf 5903597689503081414664) (lf 16175186156) (lf 16175186156))) (node (node (lf 14161207443) (lf 3219847) (lf 1062957271447273520) (lf 14161207443)) (node (lf 2023575) (lf 963880281084444744) (lf 2023575) (lf 2023575)) (node (lf 14832853203) (lf 1112466082901360648) (lf 14832853203) (lf 14832853203)) (node (lf 2056315) (lf 78074720927756) (lf 2056315) (lf 2056315))) (node (node (lf 51131384602653) (lf 1035935127148740636) (lf 1153051255569743952) (lf 51131384602653)) (node (lf 8523341883) (lf 9298023790048298139676) (lf 8523341883) (lf 8523341883)) (node (lf 53332689952801) (lf 10737836064) (lf 53332689952801) (lf 53332689952801)) (node (lf 9445881518900173848766) (lf 990868890010124300) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 123705863954585) (lf 1135014320561684532) (lf 123705863954585) (lf 123705863954585)) (node (lf 44535120453701) (lf 1117024660258488360) (lf 44535120453701) (lf 44535120453701)) (node (lf 8255283307) (lf 130849266171955) (lf 8255283307) (lf 8255283307)) (node (lf 3375385) (lf 10335158298) (lf 3375385) (lf 3375385)))) (node (node (node (lf 7379382255801213173892) (lf 3359063) (lf 1071941381092065306) (lf 7379382255801213173892)) (node (lf 11745419407) (lf 900805697045331996) (lf 11745419407) (lf 11745419407)) (node (lf 16443416773) (lf 1080980472223924296) (lf 16443416773) (lf 16443416773)) (node (lf 2023651) (lf 120955406614536) (lf 2023651) (lf 2023651))) (node (node (lf 14429642887) (lf 107212853870620) (lf 990899676335603772) (lf 14429642887)) (node (lf 16711622837) (lf 1117015862554853472) (lf 16711622837) (lf 16711622837)) (node (lf 12839492374438441861204) (lf 1112467182681440268) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 9372081034554964132026) (lf 107761535320076) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 18144022454287) (lf 1116999920575774750) (lf 18144022454287) (lf 18144022454287)) (node (lf 70922862583841) (lf 9298275991627431346204) (lf 70922862583841) (lf 70922862583841)) (node (lf 141302345474209) (lf 14764703795) (lf 141302345474209) (lf 141302345474209)) (node (lf 141304359002353) (lf 9529851918) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 8265006124671624773776) (lf 1008913531800387648) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 876611) (lf 9371810775139363586092) (lf 876611) (lf 876611)) (node (lf 1639378441399517284) (lf 16576544838) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3293473) (lf 129753110380576) (lf 3293473) (lf 3293473)))))) (node (node (node (node (node (lf 90117) (lf 3440943) (lf 573488) (lf 90117)) (node (lf 15369347241) (lf 1135014321366990912) (lf 15369347241) (lf 15369347241)) (node (lf 1794253) (lf 1080981569856520236) (lf 1794253) (lf 1794253)) (node (lf 139104396091627) (lf 129754385449030) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 106507) (lf 3178845) (lf 1071941381092147226) (lf 106507)) (node (lf 131403384938639) (lf 1116978479159509020) (lf 131403384938639) (lf 131403384938639)) (node (lf 52232641372183) (lf 9150593976835685220424) (lf 52232641372183) (lf 52232641372183)) (node (lf 2056371) (lf 693629114103578632) (lf 2056371) (lf 2056371))) (node (node (lf 10330428900450345598984) (lf 107214464483380) (lf 120952453644348) (lf 10330428900450345598984)) (node (lf 16711622825) (lf 131956831551590) (lf 16711622825) (lf 16711622825)) (node (lf 139103322218715) (lf 806232303625043980) (lf 139103322218715) (lf 139103322218715)) (node (lf 70926889492573) (lf 129751768203276) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 52229017165839) (lf 878307491728326696) (lf 52229017165839) (lf 52229017165839)) (node (lf 70922862567457) (lf 7895981169550786134046) (lf 70922862567457) (lf 70922862567457)) (node (lf 15504023779) (lf 15839158380) (lf 15504023779) (lf 15504023779)) (node (lf 141304358969537) (lf 120955809267726) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 4630585349) (lf 3522871) (lf 13153992772) (lf 4630585349)) (node (lf 11342766215) (lf 1035944475614822484) (lf 11342766215) (lf 11342766215)) (node (lf 1695823) (lf 7084387492795500675124) (lf 1695823) (lf 1695823)) (node (lf 9298240007367613317292) (lf 135805658841168) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 918828892453707908) (lf 3309929) (lf 8707745996286051516448) (lf 918828892453707908)) (node (lf 417811) (lf 864785696119324716) (lf 417811) (lf 417811)) (node (lf 14430052505) (lf 1080987070099095636) (lf 14430052505) (lf 14430052505)) (node (lf 16980582645) (lf 1062924286098276360) (lf 16980582645) (lf 16980582645))) (node (node (lf 85231410240267290920763402) (lf 878288798956634136) (lf 8707854102468317904964) (lf 85231410240267290920763402)) (node (lf 33539064504349) (lf 1080989265095852056) (lf 33539064504349) (lf 33539064504349)) (node (lf 1826911) (lf 1112510063635562508) (lf 1826911) (lf 1826911)) (node (lf 141304224653533) (lf 720652911562194956) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 122608365592719) (lf 1008913530458210348) (lf 122608365592719) (lf 122608365592719)) (node (lf 1597507) (lf 8486511167091189219358) (lf 1597507) (lf 1597507)) (node (lf 1892455) (lf 87965628260384) (lf 1892455) (lf 1892455)) (node (lf 9482770506747171569856) (lf 78070023585806) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 4764917767) (lf 3178821) (lf 17180917840) (lf 4764917767)) (node (lf 101166412513416) (lf 131956429316192) (lf 101166412513416) (lf 101166412513416)) (node (lf 1513262256791076936) (lf 1080969476167958586) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 140203773452463) (lf 630578717843881992) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 88520417992845) (lf 3539315) (lf 9445723845626832846880) (lf 88520417992845)) (node (lf 1515687) (lf 131953878761530) (lf 1515687) (lf 1515687)) (node (lf 1117015867253129368) (lf 1117024664285020260) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 2089207) (lf 1152996279988043784) (lf 2089207) (lf 2089207))) (node (node (lf 981886983818403986) (lf 878288799225069596) (lf 1071986461069115462) (lf 981886983818403986)) (node (lf 95509714830349899919687724) (lf 7379481341585722294300) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 9371954918371161194702) (lf 882803942785318926) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 141304358985967) (lf 8117450174931155845132) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 53330676293657) (lf 1144021519413788718) (lf 53330676293657) (lf 53330676293657)) (node (lf 7822338331541218279556) (lf 1080973873006575656) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6912811049) (lf 16576544816) (lf 6912811049) (lf 6912811049)) (node (lf 3195149) (lf 1152999578522927118) (lf 3195149) (lf 3195149)))) (node (node (node (lf 110510650499207) (lf 3178833) (lf 882790193923850266) (lf 110510650499207)) (node (lf 15906218125) (lf 138554572243011) (lf 15906218125) (lf 15906218125)) (node (lf 64327672045637) (lf 9150593972437638709312) (lf 64327672045637) (lf 64327672045637)) (node (lf 1007733) (lf 639585919246123016) (lf 1007733) (lf 1007733))) (node (node (lf 5838675991) (lf 3539325) (lf 129749620408368) (lf 5838675991)) (node (lf 3825639449) (lf 1117002668415320136) (lf 3825639449) (lf 3825639449)) (node (lf 14967070875) (lf 806229004821676040) (lf 14967070875) (lf 14967070875)) (node (lf 8523833435) (lf 639588117598289932) (lf 8523833435) (lf 8523833435))) (node (node (lf 121506840682651) (lf 878294296917508126) (lf 121506840682651) (lf 121506840682651)) (node (lf 12953575599) (lf 9298059818845317169180) (lf 12953575599) (lf 12953575599)) (node (lf 70925010214945) (lf 491571) (lf 70925010214945) (lf 70925010214945)) (node (lf 70927023841345) (lf 8191345237617185357836) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 106113677893785) (lf 963877535123947578) (lf 106113677893785) (lf 106113677893785)) (node (lf 4899528713) (lf 6862999537914772619308) (lf 4899528713) (lf 4899528713)) (node (lf 1941739) (lf 107764152664132) (lf 1941739) (lf 1941739)) (node (lf 3162395) (lf 120956614574106) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 155655) (lf 3244337) (lf 15838576688) (lf 155655)) (node (lf 15369347205) (lf 1008916280780783688) (lf 15369347205) (lf 15369347205)) (node (lf 1925327) (lf 9298167914032467279916) (lf 1925327) (lf 1925327)) (node (lf 132507057823917) (lf 140754065293382) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1206980094170578948) (lf 3342685) (lf 8781713113267584204826) (lf 1206980094170578948)) (node (lf 35737416622125) (lf 837756401773658142) (lf 35737416622125) (lf 35737416622125)) (node (lf 14967038163) (lf 1080989268317077576) (lf 14967038163) (lf 14967038163)) (node (lf 9224480056518695862450) (lf 720650711196762120) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10330428900450345598984) (lf 116561319952468) (lf 107757508804676) (lf 10330428900450345598984)) (node (lf 34638710399003) (lf 136355549151352) (lf 34638710399003) (lf 34638710399003)) (node (lf 139103053766813) (lf 76969840893964) (lf 139103053766813) (lf 139103053766813)) (node (lf 68726792364093) (lf 693631311650439180) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 86441664369572614550765582) (lf 1008913530189774888) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 96718788228421268288241696) (lf 9371720695450234617886) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7852630117) (lf 84666422288410) (lf 7852630117) (lf 7852630117)) (node (lf 141304224751857) (lf 693632412638461966) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 13221568645) (lf 3473723) (lf 130855037943876) (lf 13221568645)) (node (lf 15503515783) (lf 1144030866671910996) (lf 15503515783) (lf 15503515783)) (node (lf 5436465167) (lf 7896071253637961613364) (lf 5436465167) (lf 5436465167)) (node (lf 13503584176538450182222) (lf 140754065293392) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 9961593105863866925062) (lf 3260781) (lf 990879885126320160) (lf 9961593105863866925062)) (node (lf 1482805) (lf 900815592649981998) (lf 1482805) (lf 1482805)) (node (lf 15101239449) (lf 9150621006130030886998) (lf 15101239449) (lf 15101239449)) (node (lf 16980549861) (lf 999873890375663624) (lf 16980549861) (lf 16980549861))) (node (node (lf 85232590957989897410068490) (lf 878304192119652376) (lf 120952453726278) (lf 85232590957989897410068490)) (node (lf 68723570860061) (lf 8412471988117571960860) (lf 68723570860061) (lf 68723570860061)) (node (lf 69825364451415) (lf 1062926485860220940) (lf 69825364451415) (lf 69825364451415)) (node (lf 1153060609606975708) (lf 76970511958028) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 8191210140627843104910) (lf 1116999921515298860) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1728707) (lf 9150620975343705309214) (lf 1728707) (lf 1728707)) (node (lf 6912794663) (lf 98417028759584) (lf 6912794663) (lf 6912794663)) (node (lf 3227907) (lf 78070023684110) (lf 3227907) (lf 3227907)))) (node (node (node (lf 11208302727) (lf 3293509) (lf 140752253354076) (lf 11208302727)) (node (lf 15704899756) (lf 1035953271707844708) (lf 15704899756) (lf 15704899756)) (node (lf 184724396580936) (lf 8412670162993851039802) (lf 184724396580936) (lf 184724396580936)) (node (lf 8855513644349823500462) (lf 630578719991365640) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 79724123619464) (lf 3424633) (lf 9445804910420125663264) (lf 79724123619464)) (node (lf 1466535) (lf 900825488254632000) (lf 1466535) (lf 1466535)) (node (lf 6241869907) (lf 1144046262183510118) (lf 6241869907) (lf 6241869907)) (node (lf 8658034805) (lf 1071931485487497224) (lf 8658034805) (lf 8658034805))) (node (node (lf 33537319477275) (lf 878304192388087836) (lf 1062970465587003472) (lf 33537319477275)) (node (lf 95509714830349899516968988) (lf 7084360458003596869660) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 9371954918370892693662) (lf 990890333842407438) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 141304358887615) (lf 9445615748240659480588) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 10625756967207516209176) (lf 954870335466537012) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 56630687899719) (lf 9298167911833444024360) (lf 56630687899719) (lf 56630687899719)) (node (lf 8120770601) (lf 107764152565820) (lf 8120770601) (lf 8120770601)) (node (lf 3326221) (lf 1071934784022380558) (lf 3326221) (lf 3326221)))) (node (node (node (lf 110510650499205) (lf 3293521) (lf 882790194729222170) (lf 110510650499205)) (node (lf 34637904994319) (lf 1144050657881211000) (lf 34637904994319) (lf 34637904994319)) (node (lf 1531287650685304900) (lf 9150611986836148224064) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 111830139851395718072385586) (lf 84671522357256) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10671562903) (lf 3441023) (lf 129749620490288) (lf 10671562903)) (node (lf 8120705081) (lf 131955623592020) (lf 8120705081) (lf 8120705081)) (node (lf 1810525) (lf 98415418064904) (lf 1810525) (lf 1810525)) (node (lf 16980599019) (lf 8707502790911056789516) (lf 16980599019) (lf 16980599019))) (node (node (lf 990879889489084556) (lf 954870333990141982) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 12819325087) (lf 8486529180390187106332) (lf 12819325087) (lf 12819325087)) (node (lf 141302345490653) (lf 573491) (lf 141302345490653) (lf 141302345490653)) (node (lf 70926889590881) (lf 8707863078881247084556) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 123708011454621) (lf 131954483085370) (lf 123708011454621) (lf 123708011454621)) (node (lf 5436416009) (lf 7084387488397454164012) (lf 5436416009) (lf 5436416009)) (node (lf 1925347) (lf 1112510067393658948) (lf 1925347) (lf 1925347)) (node (lf 3408159) (lf 10737811488) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1204357) (lf 3391797) (lf 573500) (lf 1204357)) (node (lf 125355869667460) (lf 1117002671837872200) (lf 125355869667460) (lf 125355869667460)) (node (lf 1053962173398220994) (lf 1117024660526923820) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 139104127590605) (lf 135804450734160) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 95117487743109) (lf 3375457) (lf 1071944679626768416) (lf 95117487743109)) (node (lf 11215908654132681343016) (lf 1116979578671136798) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 15101255893) (lf 1080990367828721736) (lf 15101255893) (lf 15101255893)) (node (lf 8121131093) (lf 8117288043145546956808) (lf 8121131093) (lf 8121131093))) (node (node (lf 10268893321) (lf 126456924602470) (lf 1071964470836248644) (lf 10268893321)) (node (lf 138001528610971) (lf 1144050654458658936) (lf 138001528610971) (lf 138001528610971)) (node (lf 139103322218653) (lf 76970511982604) (lf 139103322218653) (lf 139103322218653)) (node (lf 114852675792889672121417788) (lf 693631313797922828) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 88521357582479) (lf 1116999921246863400) (lf 88521357582479) (lf 88521357582479)) (node (lf 141300197744801) (lf 1080966175753977886) (lf 141300197744801) (lf 141300197744801)) (node (lf 130307497681093) (lf 98416626106394) (lf 130307497681093) (lf 130307497681093)) (node (lf 141304224686273) (lf 7231844330904412749838) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 1105927) (lf 3277117) (lf 14898937926) (lf 1105927)) (node (lf 3288670247) (lf 131955758227542) (lf 3288670247) (lf 3288670247)) (node (lf 7449862223) (lf 9371810779537410097204) (lf 7449862223) (lf 7449862223)) (node (lf 140203907735787) (lf 1071977669606621276) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 113810124972175) (lf 3285391) (lf 1153009474127577120) (lf 113810124972175)) (node (lf 134152768102578) (lf 864790094165835828) (lf 134152768102578) (lf 134152768102578)) (node (lf 16711950537) (lf 9298194964217533874272) (lf 16711950537) (lf 16711950537)) (node (lf 16443547829) (lf 8191237149027105013768) (lf 16443547829) (lf 16443547829))) (node (node (lf 102814874558611) (lf 963877532842246168) (lf 140746078945350) (lf 102814874558611)) (node (lf 35738221912093) (lf 6641602571436743295004) (lf 35738221912093) (lf 35738221912093)) (node (lf 105785658228184424664186958) (lf 1152998479011143692) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 2089087) (lf 1062926485121531916) (lf 2089087) (lf 2089087))) (node (node (lf 18144022470681) (lf 900827139535339566) (lf 18144022470681) (lf 18144022470681)) (node (lf 11953940565910847266882) (lf 7822257249148155150376) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 135255434215590) (lf 1071955128343183392) (lf 135255434215590) (lf 135255434215590)) (node (lf 3514795) (lf 882783597659455502) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1122313) (lf 3227975) (lf 720660606801412122) (lf 1122313)) (node (lf 1417261) (lf 1144039662764933220) (lf 1417261) (lf 1417261)) (node (lf 14698586323) (lf 1080989267377553466) (lf 14698586323) (lf 14698586323)) (node (lf 141303419363565) (lf 8781280757807751200776) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1204243) (lf 3539321) (lf 107757508788272) (lf 1204243)) (node (lf 2023615) (lf 1116998270368809024) (lf 2023615) (lf 2023615)) (node (lf 6107586587) (lf 630578718045208584) (lf 6107586587) (lf 6107586587)) (node (lf 16712114361) (lf 8707863076682223829000) (lf 16712114361) (lf 16712114361))) (node (node (lf 51131384569883) (lf 963877533110681628) (lf 1071978764487606352) (lf 51131384569883)) (node (lf 8523358271) (lf 7379562406379015110684) (lf 8523358271) (lf 8523358271)) (node (lf 70925010329693) (lf 1112518859862933518) (lf 70925010329693) (lf 70925010329693)) (node (lf 9445881521099734106334) (lf 1062926485121712140) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 123705863954589) (lf 1035935128759353396) (lf 123705863954589) (lf 123705863954589)) (node (lf 98531217821732469624815622) (lf 9150611973642008690728) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1925227) (lf 7986528316) (lf 1925227) (lf 1925227)) (node (lf 3260687) (lf 8707863079980758712334) (lf 3260687) (lf 3260687)))) (node (node (node (lf 110512261177481) (lf 3424597) (lf 990876586591436826) (lf 110512261177481)) (node (lf 11142328850567662002214) (lf 756690508969213980) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 121510330785989) (lf 9298276011418640646208) (lf 121510330785989) (lf 121510330785989)) (node (lf 2007251) (lf 107761266884616) (lf 2007251) (lf 2007251))) (node (node (lf 14429642899) (lf 3309953) (lf 1062971565098647600) (lf 14429642899)) (node (lf 12953526453) (lf 1026943870007279712) (lf 12953526453) (lf 12953526453)) (node (lf 53332555767837) (lf 1112510063367127048) (lf 53332555767837) (lf 53332555767837)) (node (lf 17114816731) (lf 87970325725196) (lf 17114816731) (lf 17114816731))) (node (node (lf 120957017759884) (lf 1035935127282958366) (lf 120957017759884) (lf 120957017759884)) (node (lf 17114325151) (lf 1117024659453181980) (lf 17114325151) (lf 17114325151)) (node (lf 141302345490593) (lf 1466448) (lf 141302345490593) (lf 141302345490593)) (node (lf 14167680482238421270592) (lf 9445804899425009385484) (lf 14167680482238421270592) (lf 14167680482238421270592))) (node (node (lf 123708011454609) (lf 900827140743299136) (lf 123708011454609) (lf 123708011454609)) (node (lf 745551) (lf 1080969475228434476) (lf 745551) (lf 745551)) (node (lf 59930565189677) (lf 1071964475467087940) (lf 59930565189677) (lf 59930565189677)) (node (lf 3178785) (lf 10738073632) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 1597587) (lf 3359031) (lf 15838576700) (lf 1597587)) (node (lf 3154452519) (lf 1144024269602144328) (lf 3154452519) (lf 3154452519)) (node (lf 15906611405) (lf 9372062976718496792620) (lf 15906611405) (lf 15906611405)) (node (lf 9298240007368016167084) (lf 129754385449040) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 774704907479523460) (lf 3514795) (lf 1071944679626866720) (lf 774704907479523460)) (node (lf 1369129474381414440) (lf 131952670801960) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 15101255881) (lf 1135039060915486792) (lf 15101255881) (lf 15101255881)) (node (lf 8389566517) (lf 882780298319101960) (lf 8389566517) (lf 8389566517))) (node (node (lf 12416393353) (lf 136352529252472) (lf 1062957271447371844) (lf 12416393353)) (node (lf 35738222026797) (lf 9150395792063801491480) (lf 35738222026797) (lf 35738222026797)) (node (lf 9298167940976811344028) (lf 98415686582284) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 141304224768221) (lf 9445426597056309575692) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 122608365609119) (lf 878304193461829676) (lf 122608365609119) (lf 122608365609119)) (node (lf 1153027620231119008) (lf 1080973872335487006) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16443613413) (lf 1071941381091909658) (lf 16443613413) (lf 16443613413)) (node (lf 141303956119745) (lf 8707583856803861233678) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 4764803079) (lf 3408193) (lf 14764703824) (lf 4764803079)) (node (lf 3288670217) (lf 1026943873429831776) (lf 3288670217) (lf 3288670217)) (node (lf 14966972559) (lf 9298167918430513791028) (lf 14966972559) (lf 14966972559)) (node (lf 140203907735727) (lf 1153057310131617900) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 927837190414786694) (lf 3359091) (lf 1071944679627030560) (lf 927837190414786694)) (node (lf 516119) (lf 864793392700719162) (lf 516119) (lf 516119)) (node (lf 1117015867253227720) (lf 9298276029010826690656) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 1040503) (lf 990866690986786824) (lf 1040503) (lf 1040503))) (node (node (lf 120409073868947) (lf 131954482806808) (lf 1153042459476590662) (lf 120409073868947)) (node (lf 68723570810925) (lf 7822194192156302082076) (lf 68723570810925) (lf 68723570810925)) (node (lf 140202833862863) (lf 16577052686) (lf 140202833862863) (lf 140202833862863)) (node (lf 115457138711704186634747998) (lf 990868890009960460) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 53330676293663) (lf 1035935128356700206) (lf 53330676293663) (lf 53330676293663)) (node (lf 11953940565910645915652) (lf 9298023796645367906344) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 6913040457) (lf 7986528304) (lf 6913040457) (lf 6913040457)) (node (lf 3211529) (lf 990869989521670158) (lf 3211529) (lf 3211529)))) (node (node (node (lf 9740205152083657170950) (lf 3195211) (lf 84667764441114) (lf 9740205152083657170950)) (node (lf 59927477723149) (lf 1135033563021803622) (lf 59927477723149) (lf 59927477723149)) (node (lf 14698569875) (lf 9150485886046581620800) (lf 14698569875) (lf 14698569875)) (node (lf 140753663541484) (lf 639585917098639368) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 14161240211) (lf 3375485) (lf 1071964470836232240) (lf 14161240211)) (node (lf 9076653869361316282518) (lf 1008916277358231624) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 16846135515) (lf 806222407751811080) (lf 16846135515) (lf 16846135515)) (node (lf 8523849851) (lf 5903597691702104670220) (lf 8523849851) (lf 8523849851))) (node (node (lf 51131384569869) (lf 131954482839580) (lf 1153052355081388112) (lf 51131384569869)) (node (lf 4228243487) (lf 8412616103305648078876) (lf 4228243487) (lf 4228243487)) (node (lf 70925010329633) (lf 12013797408) (lf 70925010329633) (lf 70925010329633)) (node (lf 9408965512754617893054) (lf 999876089399083020) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 106113677910161) (lf 1144021519816441908) (lf 106113677910161) (lf 106113677910161)) (node (lf 4899528773) (lf 1135039058768003112) (lf 4899528773) (lf 4899528773)) (node (lf 8255299691) (lf 135805658841148) (lf 8255299691) (lf 8255299691)) (node (lf 3408153) (lf 10335256602) (lf 3408153) (lf 3408153)))) (node (node (node (lf 7379454313395251101828) (lf 3408215) (lf 1153006175592693786) (lf 7379454313395251101828)) (node (lf 16040452263) (lf 954848892573876252) (lf 16040452263) (lf 16040452263)) (node (lf 134705007206597) (lf 9371900862525073948744) (lf 134705007206597) (lf 134705007206597)) (node (lf 2023635) (lf 122054918258696) (lf 2023635) (lf 2023635))) (node (node (lf 7895918115861830975622) (lf 107212988088350) (lf 999906875724562492) (lf 7895918115861830975622)) (node (lf 12953526441) (lf 1135030261064368224) (lf 12953526441) (lf 12953526441)) (node (lf 12839366271999406669852) (lf 9395658764) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 2072701) (lf 9395814412) (lf 2072701) (lf 2072701))) (node (node (lf 52229017165851) (lf 1135014319085289502) (lf 52229017165851) (lf 52229017165851)) (node (lf 35738222010417) (lf 9372062967922403770396) (lf 35738222010417) (lf 35738222010417)) (node (lf 17248821409) (lf 14765416540) (lf 17248821409) (lf 17248821409)) (node (lf 141304359002337) (lf 9529950222) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 8265006124671624741008) (lf 1026927930309902400) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 876635) (lf 1080973873275011116) (lf 876635) (lf 876635)) (node (lf 1639370194860933164) (lf 120958292295750) (lf 1639370194860933164) (lf 1639370194860933164)) (node (lf 3326241) (lf 130852622024736) (lf 3326241) (lf 3326241)))))) (node (node (node (node (node (lf 155653) (lf 3457327) (lf 655408) (lf 155653)) (node (lf 15369412777) (lf 1144021520621748288) (lf 15369412777) (lf 15369412777)) (node (lf 1925325) (lf 9371909854331165917228) (lf 1925325) (lf 1925325)) (node (lf 139104127639781) (lf 135805524607046) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 122891) (lf 3195229) (lf 1153006175592775706) (lf 122891)) (node (lf 131404458745999) (lf 1134992877669023772) (lf 131404458745999) (lf 131404458745999)) (node (lf 12618104422856248672278) (lf 9298167929425630068808) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1859795) (lf 693629114774667272) (lf 1859795) (lf 1859795))) (node (node (lf 1261025489527685128) (lf 107214867136570) (lf 122052099489852) (lf 1261025489527685128)) (node (lf 16711622809) (lf 1117019161089736806) (lf 16711622809) (lf 16711622809)) (node (lf 123709890977949) (lf 76969236889612) (lf 123709890977949) (lf 123709890977949)) (node (lf 70926889492541) (lf 130851279847436) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 52228882915343) (lf 900827139132686376) (lf 52228882915343) (lf 52228882915343)) (node (lf 70922862469153) (lf 8264916051025648255006) (lf 70922862469153) (lf 70922862469153)) (node (lf 1053968771944571074) (lf 16577822828) (lf 1053968771944571074) (lf 1053968771944571074)) (node (lf 141304358904033) (lf 122055320911886) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 4630618117) (lf 3359035) (lf 120959433146436) (lf 4630618117)) (node (lf 15503532199) (lf 131955624009812) (lf 15503532199) (lf 15503532199)) (node (lf 5436465223) (lf 8264979113515059462196) (lf 5436465223) (lf 5436465223)) (node (lf 1957999) (lf 140746078945331) (lf 1957999) (lf 1957999))) (node (node (lf 1171471) (lf 3178861) (lf 8781532972581023940640) (lf 1171471)) (node (lf 1482931) (lf 900814493138354220) (lf 1482931) (lf 1482931)) (node (lf 16711868569) (lf 1144046260975550548) (lf 16711868569) (lf 16711868569)) (node (lf 16712114405) (lf 882780298319200264) (lf 16712114405) (lf 16712114405))) (node (node (lf 85232590831888008332066826) (lf 878294296514854936) (lf 8781641078763290329156) (lf 85232590831888008332066826)) (node (lf 68723570860085) (lf 1080990364607496216) (lf 68723570860085) (lf 68723570860085)) (node (lf 69825498701911) (lf 999897532962947084) (lf 69825498701911) (lf 69825498701911)) (node (lf 139104664527069) (lf 8117288045344570212364) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 7010483411371519295630) (lf 1026927928967725100) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 565315) (lf 1080987066475216926) (lf 565315) (lf 565315)) (node (lf 7449927779) (lf 98417028677664) (lf 7449927779) (lf 7449927779)) (node (lf 9482770506746634698944) (lf 990869989521489934) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 4765048839) (lf 3195205) (lf 122060555403356) (lf 4765048839)) (node (lf 12550791341) (lf 1117015865977405536) (lf 12550791341) (lf 12550791341)) (node (lf 1513262256791076936) (lf 9298023806540972556346) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 140203773255855) (lf 630578718649188360) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 88520417992841) (lf 3252619) (lf 8781650066171335786528) (lf 88520417992841)) (node (lf 1515671) (lf 1116994971833925690) (lf 1515671) (lf 1515671)) (node (lf 1117015867118911640) (lf 1135039062794535012) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 2023655) (lf 990866690986868744) (lf 2023655) (lf 2023655))) (node (node (lf 981886983952621714) (lf 878294296783290396) (lf 1153051255569743942) (lf 981886983952621714)) (node (lf 95509714830349899919687708) (lf 7895990175650529263644) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 8265145767599913156766) (lf 98415820718094) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 141304358985951) (lf 8191237151226128269324) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 10625612834976808796184) (lf 878304193998700596) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 8412634141899923931268) (lf 9150485872852442087464) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8121000009) (lf 120952453488688) (lf 8121000009) (lf 8121000009)) (node (lf 3244301) (lf 990869989521752078) (lf 3244301) (lf 3244301)))) (node (node (node (lf 92919001325703) (lf 3211601) (lf 84667093450778) (lf 92919001325703)) (node (lf 15906218125) (lf 138554572824700) (lf 15906218125) (lf 15906218125)) (node (lf 12544308438262509879364) (lf 9298167925027583557696) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 958547) (lf 8117206978352254140424) (lf 958547) (lf 958547))) (node (node (lf 2080563219) (lf 3359103) (lf 130849266253872) (lf 2080563219)) (node (lf 8120639541) (lf 1135017066924834888) (lf 8120639541) (lf 8120639541)) (node (lf 14698569883) (lf 1112477078017802248) (lf 14698569883) (lf 14698569883)) (node (lf 8523833403) (lf 639588118269378572) (lf 8523833403) (lf 8523833403))) (node (node (lf 121506572230797) (lf 878297595452440606) (lf 121506572230797) (lf 121506572230797)) (node (lf 12953575583) (lf 9371846795140289593372) (lf 12953575583) (lf 12953575583)) (node (lf 12987084341976450695200) (lf 2023484) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 70927023808609) (lf 8707854071681992327180) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 123705863938201) (lf 1008913531397734458) (lf 123705863938201) (lf 123705863938201)) (node (lf 5436416069) (lf 7084360466799689891884) (lf 5436416069) (lf 5436416069)) (node (lf 16040943843) (lf 135802840023108) (lf 16040943843) (lf 16040943843)) (node (lf 3195163) (lf 122056126218266) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 548871) (lf 3309873) (lf 15972810800) (lf 548871)) (node (lf 15369412741) (lf 1026930679290298440) (lf 15369412741) (lf 15369412741)) (node (lf 1794243) (lf 9371954890327439704108) (lf 1794243) (lf 1794243)) (node (lf 139104396091597) (lf 120952453726259) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1206988890263601156) (lf 3162463) (lf 882793492458635296) (lf 1206988890263601156)) (node (lf 35737416622121) (lf 900806796556959774) (lf 35737416622121) (lf 35737416622121)) (node (lf 14967038103) (lf 9150611991234194735176) (lf 14967038103) (lf 14967038103)) (node (lf 2007157) (lf 7231844327605877866504) (lf 2007157) (lf 2007157))) (node (node (lf 1261038684137005064) (lf 117660831580246) (lf 990899676335620164) (lf 1261038684137005064)) (node (lf 11585104751533025091634) (lf 138554572406908) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 139103322218709) (lf 98415686418444) (lf 139103322218709) (lf 139103322218709)) (node (lf 114852675792889672658419804) (lf 693631312455745548) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 88521357615255) (lf 1026927928699289640) (lf 88521357615255) (lf 88521357615255)) (node (lf 96718788228421268288176160) (lf 7084360459103108497438) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 7315693637) (lf 882803943590625306) (lf 7315693637) (lf 7315693637)) (node (lf 141304224751841) (lf 693632413309550606) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 1155205) (lf 3506491) (lf 140750642741316) (lf 1155205)) (node (lf 1035923583082487942) (lf 1008923977362178134) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 6375989319) (lf 8265006135112823734324) (lf 6375989319) (lf 6375989319)) (node (lf 13503516619794991923246) (lf 999920075568562268) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 9961593105864873598986) (lf 3309933) (lf 999887084515278880) (lf 9961593105864873598986)) (node (lf 11363716799950966136882) (lf 1026916382216585262) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 16711852233) (lf 1144046261109768278) (lf 16711852233) (lf 16711852233)) (node (lf 16980549845) (lf 882780298453483528) (lf 16980549845) (lf 16980549845))) (node (node (lf 87421711769747) (lf 878307490654584856) (lf 122052099571782) (lf 87421711769747)) (node (lf 35738221977645) (lf 8486258964412544385052) (lf 35738221977645) (lf 35738221977645)) (node (lf 52232909938719) (lf 1071933684510515212) (lf 52232909938719) (lf 52232909938719)) (node (lf 1153060609606910172) (lf 76971183046668) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 8191210140627843072142) (lf 1135014320024813612) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1859779) (lf 9298194927933650157598) (lf 1859779) (lf 1859779)) (node (lf 131407143526567) (lf 135800424103968) (lf 131407143526567) (lf 131407143526567)) (node (lf 3252619) (lf 990869989521588238) (lf 3252619) (lf 3252619)))) (node (node (node (lf 10134610055) (lf 3342661) (lf 129757271130206) (lf 10134610055)) (node (lf 128655344124076) (lf 131956697751652) (lf 128655344124076) (lf 128655344124076)) (node (lf 5839167571) (lf 9150539925943575281722) (lf 5839167571) (lf 5839167571)) (node (lf 9372026984762365821102) (lf 8117197971152999383048) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 87970662170764) (lf 3449251) (lf 107756703416368) (lf 87970662170764)) (node (lf 1466519) (lf 1008911879311720512) (lf 1466519) (lf 1466519)) (node (lf 6241869851) (lf 1135043461646352504) (lf 6241869851) (lf 6241869851)) (node (lf 8658034745) (lf 1152996279988125704) (lf 8658034745) (lf 8658034745))) (node (node (lf 51129505521691) (lf 878307490923020316) (lf 1071977664975962192) (lf 51129505521691)) (node (lf 4362592315) (lf 7379508363183486566428) (lf 4362592315) (lf 4362592315)) (node (lf 9371950412022486253726) (lf 1112510063769780238) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 141304358756543) (lf 76971183226892) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 88521357631641) (lf 963877534721294388) (lf 88521357631641) (lf 88521357631641)) (node (lf 98531217821735768226848834) (lf 9371954888128416448552) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1621351947657871400) (lf 135802839924796) (lf 1621351947657871400) (lf 1621351947657871400)) (node (lf 3162383) (lf 1152999578523009038) (lf 3162383) (lf 3162383)))) (node (node (node (lf 92919001325701) (lf 3342673) (lf 8117450182627737239578) (lf 92919001325701)) (node (lf 61027123601455) (lf 1144052856904466556) (lf 61027123601455) (lf 61027123601455)) (node (lf 1531287651155091524) (lf 1117024661869101120) (lf 1531287651155091524) (lf 1531287651155091524)) (node (lf 2023669) (lf 87970057289736) (lf 2023669) (lf 2023669))) (node (node (lf 10268893319) (lf 3506559) (lf 130849266335792) (lf 10268893319)) (node (lf 3825541145) (lf 1135023663994601556) (lf 3825541145) (lf 3825541145)) (node (lf 68725718605909) (lf 135798813409288) (lf 68725718605909) (lf 68725718605909)) (node (lf 16980599003) (lf 8781289767206029213708) (lf 16980599003) (lf 16980599003))) (node (node (lf 120957017759898) (lf 963877533244899358) (lf 120957017759898) (lf 120957017759898)) (node (lf 17114325179) (lf 9150611967044938924060) (lf 17114325179) (lf 17114325179)) (node (lf 123710025212065) (lf 1466438) (lf 123710025212065) (lf 123710025212065)) (node (lf 70926889590849) (lf 8781650055176219508748) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 106113677861009) (lf 1116999922454822970) (lf 106113677861009) (lf 106113677861009)) (node (lf 13490495625) (lf 9297996777246626889772) (lf 13490495625) (lf 13490495625)) (node (lf 2056427) (lf 999906881429028932) (lf 2056427) (lf 2056427)) (node (lf 3440927) (lf 10737909792) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1597573) (lf 3424565) (lf 655420) (lf 1597573)) (node (lf 125356406538372) (lf 1135017070347386952) (lf 125356406538372) (lf 125356406538372)) (node (lf 14832738501) (lf 1135039059036438572) (lf 14832738501) (lf 14832738501)) (node (lf 139104127590573) (lf 122057803939920) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 95118293082253) (lf 3408225) (lf 882793492458733600) (lf 95118293082253)) (node (lf 1369121227842879528) (lf 783718703803252776) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 14430150857) (lf 9150620998433449492552) (lf 14430150857) (lf 14430150857)) (node (lf 8121131061) (lf 8707583853505326350344) (lf 8121131061) (lf 8121131061))) (node (node (lf 101715631349897) (lf 16107307019) (lf 1153029265336877124) (lf 101715631349897)) (node (lf 16845856923) (lf 1144052853481914492) (lf 16845856923) (lf 16845856923)) (node (lf 139103053717661) (lf 98415686500364) (lf 139103053717661) (lf 139103053717661)) (node (lf 114852565098911132447113276) (lf 8117261023746805940236) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 122606352326807) (lf 1135014319756378152) (lf 122606352326807) (lf 122606352326807)) (node (lf 141300197695649) (lf 8486367051903113101342) (lf 141300197695649) (lf 141300197695649)) (node (lf 15906676963) (lf 135800021450778) (lf 15906676963) (lf 15906676963)) (node (lf 141304224555201) (lf 720654010402734094) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 1006706695) (lf 3309885) (lf 15838576710) (lf 1006706695)) (node (lf 2751782921) (lf 1117010368419266646) (lf 2751782921) (lf 2751782921)) (node (lf 6375989263) (lf 1080973873811882036) (lf 6375989263) (lf 6375989263)) (node (lf 140203907735783) (lf 1112518865231642718) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 113811198713999) (lf 3309935) (lf 990879885126402080) (lf 113811198713999)) (node (lf 516153) (lf 900818891184865332) (lf 516153) (lf 516153)) (node (lf 15101141145) (lf 1117024664016584800) (lf 15101141145) (lf 15101141145)) (node (lf 16443416757) (lf 8707745983091911983112) (lf 16443416757) (lf 16443416757))) (node (node (lf 120409073885339) (lf 1008913529116033048) (lf 999920069864292422) (lf 120409073885339)) (node (lf 68723839311917) (lf 6862963500321660567580) (lf 68723839311917) (lf 68723839311917)) (node (lf 105785658228184424664121374) (lf 1153057303689166860) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 70927023824991) (lf 1071933684510490636) (lf 70927023824991) (lf 70927023824991))) (node (node (lf 53328528793629) (lf 954870335063883822) (lf 53328528793629) (lf 53328528793629)) (node (lf 11953868501719538221060) (lf 8265006128515753967656) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 135255904018598) (lf 135802839924784) (lf 135255904018598) (lf 135255904018598)) (node (lf 3547567) (lf 8117450176030667472910) (lf 3547567) (lf 3547567)))) (node (node (node (lf 40134926082057) (lf 3293511) (lf 720660607472500762) (lf 40134926082057)) (node (lf 33538393350157) (lf 131956831207435) (lf 33538393350157) (lf 33538393350157)) (node (lf 14295916691) (lf 1135039059975962682) (lf 14295916691) (lf 14295916691)) (node (lf 140753663541484) (lf 9445363544462503018504) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1812127763) (lf 3187075) (lf 990899676335603760) (lf 1812127763)) (node (lf 1368215) (lf 1135012668878323776) (lf 1368215) (lf 1368215)) (node (lf 8255135771) (lf 806221308240166920) (lf 8255135771) (lf 8255135771)) (node (lf 17249018041) (lf 8781650052977196253192) (lf 17249018041) (lf 17249018041))) (node (node (lf 33537319477261) (lf 1008913529384468508) (lf 1153043558988234832) (lf 33537319477261)) (node (lf 4228341807) (lf 8265006121918684200988) (lf 4228341807) (lf 4228341807)) (node (lf 53332690051105) (lf 12013748250) (lf 53332690051105) (lf 53332690051105)) (node (lf 9445881521099734106302) (lf 1071933684510670860) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 88521357598865) (lf 131954483036212) (lf 88521357598865) (lf 88521357598865)) (node (lf 98531217821735768159698950) (lf 1080990365681238056) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7449976939) (lf 16576462908) (lf 7449976939) (lf 7449976939)) (node (lf 3293455) (lf 8781713106670514438158) (lf 3293455) (lf 3293455)))) (node (node (node (lf 110512261243017) (lf 3490133) (lf 999883785980395546) (lf 110512261243017)) (node (lf 91277957943850287122137102) (lf 774704907478728732) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14832804037) (lf 9372062987713613070400) (lf 14832804037) (lf 14832804037)) (node (lf 2007219) (lf 9127378952) (lf 2007219) (lf 2007219))) (node (node (lf 10671546503) (lf 136352529055755) (lf 1071978764487606320) (lf 10671546503)) (node (lf 12416622761) (lf 1035951069262037088) (lf 12416622761) (lf 12416622761)) (node (lf 68725987057693) (lf 999897532694511624) (lf 68725987057693) (lf 68725987057693)) (node (lf 17114816699) (lf 9395634188) (lf 17114816699) (lf 17114816699))) (node (node (lf 1302559) (lf 131951999082526) (lf 1302559) (lf 1302559)) (node (lf 1581121) (lf 1135039057962696732) (lf 1581121) (lf 1581121)) (node (lf 17248821469) (lf 974928) (lf 17248821469) (lf 17248821469)) (node (lf 14167680481138641207360) (lf 84671925010446) (lf 14167680481138641207360) (lf 14167680481138641207360))) (node (node (lf 8264866511433774596240) (lf 954870336271843392) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 876623) (lf 9150449846254446313516) (lf 876623) (lf 876623)) (node (lf 68726792478765) (lf 1112519962998456388) (lf 68726792478765) (lf 68726792478765)) (node (lf 3211553) (lf 120957017227296) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 106662426886276) (lf 3408183) (lf 15972810812) (lf 106662426886276)) (node (lf 6912548903) (lf 963886881576763476) (lf 6912548903) (lf 6912548903)) (node (lf 14832738445) (lf 9372080991117006307372) (lf 14832738445) (lf 14832738445)) (node (lf 8855504637150434525356) (lf 129750358917200) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 918820095555379332) (lf 3539297) (lf 882793492593016864) (lf 918820095555379332)) (node (lf 434227) (lf 1134999474738790440) (lf 434227) (lf 434227)) (node (lf 16711950551) (lf 1144046260170244168) (lf 16711950551) (lf 16711950551)) (node (lf 7852564565) (lf 74771488702472) (lf 7852564565) (lf 7852564565))) (node (node (lf 828750302635278472) (lf 138551552508028) (lf 1071964470836330564) (lf 828750302635278472)) (node (lf 35738222026781) (lf 1080973871932833816) (lf 35738222026781) (lf 35738222026781)) (node (lf 9298167940976811278492) (lf 76973800554508) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 139105067180253) (lf 720652910220017676) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 122606218076303) (lf 878307491996762156) (lf 122606218076303) (lf 122606218076303)) (node (lf 140750441922720) (lf 9371846796239801221150) (lf 140750441922720) (lf 140750441922720)) (node (lf 15906676933) (lf 1071955127940530202) (lf 15906676933) (lf 15906676933)) (node (lf 141303419248833) (lf 8781370833098833657870) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 1543626759) (lf 3440961) (lf 14898937936) (lf 1543626759)) (node (lf 10920724719606218145800) (lf 1035951072684589152) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 16040714383) (lf 1080989266974900276) (lf 16040714383) (lf 16040714383)) (node (lf 132507191861423) (lf 5239505895649074839560) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 927837191354318991) (lf 3391859) (lf 1153009474127659040) (lf 927837191354318991)) (node (lf 93696104730989123072213014) (lf 900822189719748666) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1008923978503880856) (lf 9372063005305799114848) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 974951) (lf 999873890375745544) (lf 974951) (lf 974951))) (node (node (lf 837756402579759250) (lf 1116999920173121560) (lf 1062971565098647622) (lf 837756402579759250)) (node (lf 68723570810909) (lf 8264916049926136627228) (lf 68723570810909) (lf 68723570810909)) (node (lf 123710025097375) (lf 806229005224329230) (lf 123710025097375) (lf 123710025097375)) (node (lf 115457138711704186634747966) (lf 1071933684510588940) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 35736342732825) (lf 131954482987054) (lf 35736342732825) (lf 35736342732825)) (node (lf 125908377215173) (lf 9371810772940340330536) (lf 125908377215173) (lf 125908377215173)) (node (lf 6913040425) (lf 16576462896) (lf 6913040425) (lf 6913040425)) (node (lf 3227913) (lf 999877188910628878) (lf 3227913) (lf 3227913)))) (node (node (node (lf 9740205152083657170948) (lf 3244363) (lf 990876586591256602) (lf 9740205152083657170948)) (node (lf 1351139265865973805) (lf 1144040762276560998) (lf 1351139265865973805) (lf 1351139265865973805)) (node (lf 8043744303020015894674) (lf 9298059838636526469184) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 17181843694) (lf 639585917903945736) (lf 17181843694) (lf 17181843694))) (node (node (lf 945853788618670227) (lf 3391869) (lf 5369282608) (lf 945853788618670227)) (node (lf 1515577) (lf 1026930675867746376) (lf 1515577) (lf 1515577)) (node (lf 14832853147) (lf 9127223304) (lf 14832853147) (lf 14832853147)) (node (lf 8389615723) (lf 639588116121894924) (lf 8389615723) (lf 8389615723))) (node (node (lf 10478164998020239958042) (lf 1116999920441557020) (lf 8781650099156684619868) (lf 10478164998020239958042)) (node (lf 8523341871) (lf 8486403079600620503068) (lf 8523341871) (lf 8523341871)) (node (lf 70925010313297) (lf 417840) (lf 70925010313297) (lf 70925010313297)) (node (lf 2105473) (lf 1062926485121794060) (lf 2105473) (lf 2105473))) (node (node (lf 123705863954577) (lf 878307492936286266) (lf 123705863954577) (lf 123705863954577)) (node (lf 40136939708425) (lf 1144046258022760488) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040960235) (lf 107756837699635) (lf 16040960235) (lf 16040960235)) (node (lf 3424537) (lf 107762474844186) (lf 3424537) (lf 3424537)))) (node (node (node (lf 7379454317793297612932) (lf 3424599) (lf 990876586591518746) (lf 7379454317793297612932)) (node (lf 12819226767) (lf 1008892088102420508) (lf 12819226767) (lf 12819226767)) (node (lf 1098999269653364932) (lf 1080981571735568456) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2023603) (lf 129751499767816) (lf 2023603) (lf 2023603))) (node (node (lf 1253401) (lf 107213659177000) (lf 1062957271447273532) (lf 1253401)) (node (lf 12953526425) (lf 1144037460319125600) (lf 12953526425) (lf 12953526425)) (node (lf 12839492374438441861148) (lf 12013633548) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 70926889607277) (lf 9395896332) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 18144022421519) (lf 1144021518340046878) (lf 18144022421519) (lf 18144022421519)) (node (lf 35738222010401) (lf 7822176178857304195102) (lf 35738222010401) (lf 35738222010401)) (node (lf 1153045214564941984) (lf 14764925020) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 141304359002305) (lf 107761669537806) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 8265006124671490523280) (lf 1035935129564659776) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 12175328519692063621130) (lf 9371846803936382615596) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 1639378441399517228) (lf 135804450734150) (lf 1639378441399517228) (lf 1639378441399517228)) (node (lf 3457321) (lf 140748226822176) (lf 3457321) (lf 3457321)))))) (node (node (node (node (node (lf 548869) (lf 3178801) (lf 14764703792) (lf 548869)) (node (lf 15369314437) (lf 954873085252239432) (lf 15369314437) (lf 15369314437)) (node (lf 1695939) (lf 1080987067414741036) (lf 1695939) (lf 1695939)) (node (lf 139104396091621) (lf 130853897093190) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 221195) (lf 3277149) (lf 8191345245313766752282) (lf 221195)) (node (lf 1071961176664227982) (lf 1144000076923781148) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12618104419007622332438) (lf 9371954905720602493000) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1859763) (lf 8191047997842755108872) (lf 1859763) (lf 1859763))) (node (node (lf 1261038684137005078) (lf 107215269789760) (lf 130849266253884) (lf 1261038684137005078)) (node (lf 9150449853405299277976) (lf 1135033559599251558) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 139103053766869) (lf 76973800292364) (lf 139103053766869) (lf 139103053766869)) (node (lf 70926889361469) (lf 140746884644876) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 86440483642843358226989070) (lf 954870334661230632) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 96716463925156082222497824) (lf 8486276979910565527582) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1876069) (lf 16577839214) (lf 1876069) (lf 1876069)) (node (lf 141304358904001) (lf 129751902421006) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 9463472261) (lf 3391803) (lf 122058944790596) (lf 9463472261)) (node (lf 11745419399) (lf 1117009268907638868) (lf 11745419399) (lf 11745419399)) (node (lf 6376005711) (lf 1080966177230372916) (lf 6376005711) (lf 6376005711)) (node (lf 69826438324271) (lf 140749501890640) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 9961448981879698046982) (lf 3195245) (lf 9445615759235775758368) (lf 9961448981879698046982)) (node (lf 1532083) (lf 1008900884195442732) (lf 1532083) (lf 1532083)) (node (lf 15101239497) (lf 1080987070233313366) (lf 15101239497) (lf 15101239497)) (node (lf 16712114389) (lf 74771488800776) (lf 16712114389) (lf 16712114389))) (node (node (lf 85232590957989897477251082) (lf 878297595049787416) (lf 8781650085962545086532) (lf 85232590957989897477251082)) (node (lf 33539064438813) (lf 1144046256949018648) (lf 33539064438813) (lf 33539064438813)) (node (lf 53332690001951) (lf 1112511163147206668) (lf 53332690001951) (lf 53332690001951)) (node (lf 9445872513900345131228) (lf 76969840869388) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 8191075032088930599054) (lf 1035935128222482476) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 581699) (lf 1080989265498505246) (lf 581699) (lf 581699)) (node (lf 6913024071) (lf 135800424022048) (lf 6913024071) (lf 6913024071)) (node (lf 9482770504547611443392) (lf 1062927584633159694) (lf 9482770504547611443392) (lf 9482770504547611443392)))) (node (node (node (lf 9597689991) (lf 3227973) (lf 129757136912476) (lf 9597689991)) (node (lf 15772115119) (lf 1135030264486920288) (lf 15772115119) (lf 15772115119)) (node (lf 184723389923400) (lf 1080973874214535226) (lf 184723389923400) (lf 184723389923400)) (node (lf 9372026984762366017742) (lf 7231754255613330292744) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 88520417976457) (lf 3375481) (lf 9445732852826087604256) (lf 88520417976457)) (node (lf 2023609) (lf 1135009370343440442) (lf 2023609) (lf 2023609)) (node (lf 1794139) (lf 1117024664419237990) (lf 1794139) (lf 1794139)) (node (lf 2023639) (lf 999873890375827464) (lf 2023639) (lf 2023639))) (node (node (lf 1286173) (lf 878296495806578716) (lf 1153052355081388102) (lf 1286173)) (node (lf 95509714830349899919622172) (lf 1080959578549895196) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 9371954918371161194654) (lf 135799216062478) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 141304358985919) (lf 8707745985290935238668) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 10625756950164884652056) (lf 878307492533633076) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 8412670170696942895236) (lf 9371846801737359360040) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8120999977) (lf 122052099334192) (lf 8120999977) (lf 8120999977)) (node (lf 3260685) (lf 999877188910710798) (lf 3260685) (lf 3260685)))) (node (node (node (lf 110511187370119) (lf 3244369) (lf 990876586591354906) (lf 110511187370119)) (node (lf 1433647) (lf 139654084452478) (lf 1433647) (lf 1433647)) (node (lf 1531274456545771588) (lf 9371954901322555981888) (lf 1531274456545771588) (lf 1531274456545771588)) (node (lf 958515) (lf 8707502788712033533960) (lf 958515) (lf 958515))) (node (node (lf 5838725143) (lf 3383707) (lf 120952453726256) (lf 5838725143)) (node (lf 4362543145) (lf 1144024266179592264) (lf 4362543145) (lf 4362543145)) (node (lf 16846119067) (lf 135798813229064) (lf 16846119067) (lf 16846119067)) (node (lf 114248139091603012690067514) (lf 8117206980551277395980) (lf 114248139091603012690067514) (lf 114248139091603012690067514))) (node (node (lf 121506840682637) (lf 878307491057238046) (lf 121506840682637) (lf 121506840682637)) (node (lf 17114341567) (lf 1080981568782778396) (lf 17114341567) (lf 17114341567)) (node (lf 12987084341976450596896) (lf 13154803780) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 70927023808577) (lf 8781641047976964751372) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 106113677893777) (lf 1026927929907249210) (lf 106113677893777) (lf 106113677893777)) (node (lf 44535120437257) (lf 1080962878158569516) (lf 44535120437257) (lf 44535120437257)) (node (lf 16846282987) (lf 990899676335603763) (lf 16846282987) (lf 16846282987)) (node (lf 3277083) (lf 129752707727386) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326257) (lf 17180917808) (lf 77978150488493595035746308)) (node (lf 98967590600836) (lf 1035937878545055816) (lf 98967590600836) (lf 98967590600836)) (node (lf 1925315) (lf 1080989266438029356) (lf 1925315) (lf 1925315)) (node (lf 139104396091565) (lf 120958292295760) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1206988891270258698) (lf 3211615) (lf 87965628235808) (lf 1206988891270258698)) (node (lf 35737416605737) (lf 1035914785378320414) (lf 35737416605737) (lf 35737416605737)) (node (lf 122609976631447) (lf 9298185943824139583560) (lf 122609976631447) (lf 122609976631447)) (node (lf 8389599349) (lf 720650711867850760) (lf 8389599349) (lf 8389599349))) (node (node (lf 88520954929289) (lf 123158389719136) (lf 999906875724578884) (lf 88520954929289)) (node (lf 94905178124558541550665754) (lf 139654084034686) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123709890928797) (lf 882803942651101196) (lf 123709890928797) (lf 123709890928797)) (node (lf 114852675792889672658419772) (lf 7231817308207136849932) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 88521357615247) (lf 1035935127954047016) (lf 88521357615247) (lf 88521357615247)) (node (lf 96718788228421268019740704) (lf 1080962877219045406) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 7852564549) (lf 135800021368858) (lf 7852564549) (lf 7852564549)) (node (lf 141304224751809) (lf 8707556835206096961550) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 13221601413) (lf 3522875) (lf 655430) (lf 13221601413)) (node (lf 1384489) (lf 1026938375871692886) (lf 1384489) (lf 1384489)) (node (lf 7449731143) (lf 1080969475765305396) (lf 7449731143) (lf 7449731143)) (node (lf 13503584176538449985582) (lf 1112511168515915868) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 96216999387271) (lf 3342701) (lf 1062937480237989920) (lf 96216999387271)) (node (lf 11363716799950966136882) (lf 131953073455150) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 14295834777) (lf 1080989269927690336) (lf 14295834777) (lf 14295834777)) (node (lf 16980549813) (lf 882780299124572168) (lf 16980549813) (lf 16980549813))) (node (node (lf 102815008792731) (lf 900827138058944536) (lf 129749620490310) (lf 102815008792731)) (node (lf 35738221977629) (lf 1080956280014962716) (lf 35738221977629) (lf 35738221977629)) (node (lf 69825364451359) (lf 1071955127001006092) (lf 69825364451359) (lf 69825364451359)) (node (lf 1139548161054703836) (lf 990868890009862156) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 8191210140077751713934) (lf 878300895061114926) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1613893) (lf 1135039058096914462) (lf 1613893) (lf 1613893)) (node (lf 135255904018658) (lf 990879885126164512) (lf 135255904018658) (lf 135255904018658)) (node (lf 3318163) (lf 1071934784022216718) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11208351879) (lf 3162439) (lf 130856782774366) (lf 11208351879)) (node (lf 15704998060) (lf 1117018065000661092) (lf 15704998060) (lf 15704998060)) (node (lf 6107603027) (lf 1080987068354265146) (lf 6107603027) (lf 6107603027)) (node (lf 9372026984762097385646) (lf 8190984947447971807240) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 87970662170760) (lf 3473785) (lf 130849266171952) (lf 87970662170760)) (node (lf 1564839) (lf 1035933477075992640) (lf 1564839) (lf 1564839)) (node (lf 8255168603) (lf 1144050660901109880) (lf 8255168603) (lf 8255168603)) (node (lf 13872528070710259515448) (lf 8191345235418162102280) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 33537051025421) (lf 900827138327379996) (lf 1153042459476590672) (lf 33537051025421)) (node (lf 4362592303) (lf 7084387479601361141788) (lf 4362592303) (lf 4362592303)) (node (lf 1843297) (lf 999897533097164814) (lf 1843297) (lf 1843297)) (node (lf 140204578824415) (lf 990868890010042380) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 88521357631633) (lf 1008913530995081268) (lf 88521357631633) (lf 88521357631633)) (node (lf 98530627489893313900199942) (lf 8486529186987256873000) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1621361843396739112) (lf 4698112051) (lf 1621361843396739112) (lf 1621361843396739112)) (node (lf 3211535) (lf 8191345238716696985614) (lf 3211535) (lf 3211535)))) (node (node (node (lf 92919001391241) (lf 3375445) (lf 8707745992987516633114) (lf 92919001391241)) (node (lf 61026184060943) (lf 131951597060120) (lf 61026184060943) (lf 61026184060943)) (node (lf 14832804051) (lf 1135039060378615872) (lf 14832804051) (lf 14832804051)) (node (lf 2056437) (lf 9127198728) (lf 2056437) (lf 2056437))) (node (node (lf 14429659287) (lf 3539327) (lf 999920069864292400) (lf 14429659287)) (node (lf 8120639529) (lf 1035945571703898198) (lf 8120639529) (lf 8120639529)) (node (lf 51133398294557) (lf 98415418146824) (lf 51133398294557) (lf 51133398294557)) (node (lf 16980598971) (lf 9445372553860781031436) (lf 16980598971) (lf 16980598971))) (node (node (lf 990879889489084556) (lf 1008913529518686238) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 12819226783) (lf 1080990364875931676) (lf 12819226783) (lf 12819226783)) (node (lf 17248821471) (lf 2023494) (lf 17248821471) (lf 17248821471)) (node (lf 70926889394241) (lf 9445732841830971326476) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 123705863905425) (lf 1135014320964337722) (lf 123705863905425) (lf 123705863905425)) (node (lf 13490487432) (lf 8265006130714777223212) (lf 13490487432) (lf 13490487432)) (node (lf 1941613) (lf 1112511166905303108) (lf 1941613) (lf 1941613)) (node (lf 3490079) (lf 107762877497376) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1204359) (lf 3506485) (lf 14764703804) (lf 1204359)) (node (lf 125356406571140) (lf 1144024264971190283) (lf 125356406571140) (lf 125356406571140)) (node (lf 15906480325) (lf 1144046258291195948) (lf 15906480325) (lf 15906480325)) (node (lf 130307497500845) (lf 135804584968272) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 112710479126669) (lf 3440993) (lf 87965628334112) (lf 112710479126669)) (node (lf 1369129474381430828) (lf 837761899331797032) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 16711868629) (lf 9371981927318366765128) (lf 16711868629) (lf 16711868629)) (node (lf 8389566565) (lf 8781370829800298774536) (lf 8389566565) (lf 8389566565))) (node (node (lf 10805780617) (lf 16107307075) (lf 990899676335702084) (lf 10805780617)) (node (lf 1126004372998078618) (lf 1080949682676662296) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9298167940976811344076) (lf 135799081844748) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 114852675792886373586534460) (lf 8191048000041778364428) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 105014166282383) (lf 1144021519011135528) (lf 105014166282383) (lf 105014166282383)) (node (lf 106115624272032) (lf 1080969474288910366) (lf 106115624272032) (lf 106115624272032)) (node (lf 15369789637) (lf 990890334647713818) (lf 15369789637) (lf 15369789637)) (node (lf 141303956250849) (lf 720654011073822734) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 1543577607) (lf 3350935) (lf 15972810822) (lf 1543577607)) (node (lf 31339370061833) (lf 1135024766928781398) (lf 31339370061833) (lf 31339370061833)) (node (lf 7449731087) (lf 9371846808334429126708) (lf 7449731087) (lf 7449731087)) (node (lf 132507192058031) (lf 1071986465699643500) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 783713206245908614) (lf 3342703) (lf 999887084515360800) (lf 783713206245908614)) (node (lf 466967) (lf 131953476108340) (lf 466967) (lf 466967)) (node (lf 16711950489) (lf 1135039062526099552) (lf 16711950489) (lf 16711950489)) (node (lf 9298276040562678857908) (lf 9445615746041636225032) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 102815008776339) (lf 1026927927625547800) (lf 1062970465587003462) (lf 102815008776339)) (node (lf 68723839311901) (lf 7084324429206577840156) (lf 68723839311901) (lf 68723839311901)) (node (lf 140202833862875) (lf 9529876494) (lf 140202833862875) (lf 140202833862875)) (node (lf 70927023726687) (lf 882782497342455820) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 35736342749209) (lf 1008913530592428078) (lf 35736342749209) (lf 35736342749209)) (node (lf 11953940559313576148996) (lf 1080969474959999016) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1108016365720846502) (lf 4698038320) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3383707) (lf 8707745986390446866446) (lf 3383707) (lf 3383707)))) (node (node (node (lf 9740205143286557491204) (lf 3342663) (lf 720660608143589402) (lf 9740205143286557491204)) (node (lf 59927477755949) (lf 131956831969382) (lf 59927477755949) (lf 59927477755949)) (node (lf 14698602707) (lf 8412616123096857378880) (lf 14698602707) (lf 14698602707)) (node (lf 140753663541484) (lf 78074452492296) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 10403111059) (lf 3195259) (lf 999906875724562480) (lf 10403111059)) (node (lf 2023591) (lf 1144019868133081152) (lf 2023591) (lf 2023591)) (node (lf 14967087323) (lf 630578722608611336) (lf 14967087323) (lf 14967087323)) (node (lf 1153058410315284664) (lf 8781713103371979554824) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 51129505521677) (lf 1026927927893983260) (lf 1071986461069115472) (lf 51129505521677)) (node (lf 4228341791) (lf 1080969474154692636) (lf 4228341791) (lf 4228341791)) (node (lf 70925010329681) (lf 16577151002) (lf 70925010329681) (lf 70925010329681)) (node (lf 9445881521099733975230) (lf 1152998479011299340) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 106113677910169) (lf 1116999922052169780) (lf 106113677910169) (lf 106113677910169)) (node (lf 1646665) (lf 9150620980841263448104) (lf 1646665) (lf 1646665)) (node (lf 7315742819) (lf 120952453562419) (lf 7315742819) (lf 7315742819)) (node (lf 3326223) (lf 87971265249306) (lf 3326223) (lf 3326223)))) (node (node (node (lf 6198790635083801870468) (lf 3539285) (lf 1062934181703106586) (lf 6198790635083801870468)) (node (lf 11142328850567594819598) (lf 864776900026302492) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16443482325) (lf 9372081002112122585152) (lf 16443482325) (lf 16443482325)) (node (lf 2056439) (lf 9127460872) (lf 2056439) (lf 2056439))) (node (node (lf 14429708439) (lf 107212585435160) (lf 107756837699644) (lf 14429708439)) (node (lf 12416622745) (lf 131956428898400) (lf 12416622745) (lf 12416622745)) (node (lf 68725718556701) (lf 806222408020246540) (lf 68725718556701) (lf 68725718556701)) (node (lf 16846119099) (lf 9395732492) (lf 16846119099) (lf 16846119099))) (node (node (lf 18144022454295) (lf 131954482855966) (lf 18144022454295) (lf 18144022454295)) (node (lf 35738356260913) (lf 1144046257217454108) (lf 35738356260913) (lf 35738356260913)) (node (lf 15101304993) (lf 2023504) (lf 15101304993) (lf 15101304993)) (node (lf 141304359002361) (lf 87970459942926) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 8265006124671624773784) (lf 963877535526600768) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 647179) (lf 9298023798844391161900) (lf 647179) (lf 647179)) (node (lf 68726792429613) (lf 12013142086) (lf 68726792429613) (lf 68726792429613)) (node (lf 3277089) (lf 122056528871456) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 1089541) (lf 3424567) (lf 17180917820) (lf 1089541)) (node (lf 6912598055) (lf 1008922877850550356) (lf 6912598055) (lf 6912598055)) (node (lf 15906480269) (lf 9150422825756193669166) (lf 15906480269) (lf 15906480269)) (node (lf 9298240007368015970476) (lf 135805524607056) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 918828891648401540) (lf 3539301) (lf 882793493264105504) (lf 918828891648401540)) (node (lf 483379) (lf 810742500590780460) (lf 483379) (lf 483379)) (node (lf 15101255833) (lf 9372062992111659581512) (lf 15101255833) (lf 15101255833)) (node (lf 7852564533) (lf 74772159791112) (lf 7852564533) (lf 7852564533))) (node (node (lf 1269787) (lf 139651064135806) (lf 1153029265336959044) (lf 1269787)) (node (lf 68723839311931) (lf 9371846792941266337816) (lf 68723839311931) (lf 68723839311931)) (node (lf 9298154428528259072156) (lf 135799081926668) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 141304224719085) (lf 7231844329804901122060) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 122608365592731) (lf 900827139401121836) (lf 122608365592731) (lf 122608365592731)) (node (lf 1153027620231119008) (lf 8486457123895660675102) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16443547845) (lf 1153006175592538138) (lf 16443547845) (lf 16443547845)) (node (lf 9482770506747171700960) (lf 9445453619753585475598) (lf 9482770506747171700960) (lf 9482770506747171700960)))) (node (node (node (lf 2617368583) (lf 3522881) (lf 15838576720) (lf 2617368583)) (node (lf 11342766217) (lf 131956428505099) (lf 11342766217) (lf 11342766217)) (node (lf 130856783569038) (lf 1135039059573309492) (lf 130856783569038) (lf 130856783569038)) (node (lf 140203773485231) (lf 76974940848136) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 927837191354310790) (lf 3424627) (lf 8191345248612301635616) (lf 927837191354310790)) (node (lf 1515699) (lf 1008908580776837178) (lf 1515699) (lf 1515699)) (node (lf 1117015867253227672) (lf 9372081019704308629600) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 974935) (lf 1062924286098456584) (lf 974935) (lf 974935))) (node (node (lf 981871590655615122) (lf 1135014318682636312) (lf 1071978764487606342) (lf 981871590655615122)) (node (lf 68723570745373) (lf 1080958479038251036) (lf 68723570745373) (lf 68723570745373)) (node (lf 140202833862815) (lf 806232303759261710) (lf 140202833862815) (lf 140202833862815)) (node (lf 115457138711704186634616894) (lf 882782497476739084) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 53328528777241) (lf 1116999921649516590) (lf 53328528777241) (lf 53328528777241)) (node (lf 125908377247941) (lf 8412616109902717845544) (lf 125908377247941) (lf 125908377247941)) (node (lf 8121016393) (lf 5369126960) (lf 8121016393) (lf 8121016393)) (node (lf 3326217) (lf 1062927584633339918) (lf 3326217) (lf 3326217)))) (node (node (node (lf 84122371432583) (lf 3260747) (lf 1062934181702926362) (lf 84122371432583)) (node (lf 1417357) (lf 136355549569144) (lf 1417357) (lf 1417357)) (node (lf 1744981) (lf 9371846814931498893376) (lf 1744981) (lf 1744981)) (node (lf 17181843692) (lf 7231763262812585050120) (lf 17181843692) (lf 17181843692))) (node (node (lf 1237015) (lf 3416479) (lf 120952453644336) (lf 1237015)) (node (lf 4362543157) (lf 1035937875122503752) (lf 4362543157) (lf 4362543157)) (node (lf 14967070931) (lf 12013600776) (lf 14967070931) (lf 14967070931)) (node (lf 8389615707) (lf 639588116927201292) (lf 8389615707) (lf 8389615707))) (node (node (lf 10478164998020239958028) (lf 1135014318951071772) (lf 9445732885811436437596) (lf 10478164998020239958028)) (node (lf 8523341855) (lf 1080973872201269276) (lf 8523341855) (lf 8523341855)) (node (lf 53332555735073) (lf 1466416) (lf 53332555735073) (lf 53332555735073)) (node (lf 70927023841401) (lf 1071933684510752780) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 123708011454623) (lf 900827140340645946) (lf 123708011454623) (lf 123708011454623)) (node (lf 5436416071) (lf 9298275998224501112872) (lf 5436416071) (lf 5436416071)) (node (lf 15906726115) (lf 107764152582212) (lf 15906726115) (lf 15906726115)) (node (lf 3490073) (lf 10335338522) (lf 3490073) (lf 3490073)))) (node (node (node (lf 7379454317793767399558) (lf 3490135) (lf 999883785980477466) (lf 7379454317793767399558)) (node (lf 16040583343) (lf 1026906486611935260) (lf 16040583343) (lf 16040583343)) (node (lf 1761367) (lf 9371909869724328706120) (lf 1761367) (lf 1761367)) (node (lf 2056419) (lf 130851011411976) (lf 2056419) (lf 2056419))) (node (node (lf 18143619768329) (lf 107213927612460) (lf 1071964470836232252) (lf 18143619768329)) (node (lf 16711688377) (lf 131956697333860) (lf 16711688377) (lf 16711688377)) (node (lf 12839492372788973043740) (lf 16577036300) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 68727732019293) (lf 120955675049996) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 52229017165847) (lf 878296496611885096) (lf 52229017165847) (lf 52229017165847)) (node (lf 35738221944865) (lf 8486258965512056012830) (lf 35738221944865) (lf 35738221944865)) (node (lf 6913040483) (lf 16577691740) (lf 6913040483) (lf 6913040483)) (node (lf 141304358969585) (lf 9530032142) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 12148121769) (lf 131954483134528) (lf 12148121769) (lf 12148121769)) (node (lf 1695949) (lf 1080980470344876076) (lf 1695949) (lf 1695949)) (node (lf 13429788191944845590572) (lf 122057803939910) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3375405) (lf 491568) (lf 3375405) (lf 3375405)))))))
set_option maxRecDepth 524288 in
private def p41828 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xfcc200812501a60072960c2cb0d0e16c2451c8a3076d4ade0cc92a4a53b4adc212929d0aba40e294ed2c1256e4a74212842707ea0ffc9639111221e44548868563083a427479f8199259a02e405f80c504ce43447568259004202343e48891115a20342fe876f052d4b360238ead21a2008412c808d0f92224445685fd0e0a43da962c02100b14b0695b842508563ec47e184150aba3eea95bd29d084a10ac1fb83f5256e4b1420c841525824b347df8fbb25663b8a966c415258210642129031084a10a41fb83f50a9e100c1ff855f259606642a487491eaa4acc8a152cba15e4acc79052c1884a10a4215854f08060ffc88191071f56157c3a492c1212d4b260cc819d20a94b1e20a842520614b1621290208fcf22cc3f352c39e7e4444202825b011e1f0446a88198fc6049c184828104a10396093812901ca20640c552c18332152295fc7490a914af6015807ca4c3229445688d511221f8c3e49260a577096495cd2a701194ade21292b5884e40ca959c70b04b6056c958c5fd22fa023a957c5fd25222222956c393072a0b6a955c40125530aa400e52a7a2fa17f28dbc021047646da952c281017d4a8e3d4863b0f454a8614080baa53b4a7420d8417084a4434212855d22294a7620b8425084e4a74887529f9122203294ec41b082e1094215854f08060ffc94e87490a923ec488681990abe427294ec4250852444a94dc18f027d4a660cc8544a4b3009492c5297883e028a8d2c41b23494a560c9819705b54a4e2af844aa5232244456528f8832028a2a5c031078d151e2a584090a8d4a3620584110a894a2e31c8633082547e6361836d23f11d5e3618756a51300ac1f683c6a50f0c0c1215285854a0bdc15947cd80ae1f3446a87b8a50715b428e486190c20ff2940c84510c949fe012808d088a49f63e5883710d9489e46287bc91cb489c472527b8f9e49e646c88a6a4ef47f41575275898612f43bf92738d4e1b5a938c3670f0e0e7a187c29f02420c3a937c29f061d49b616282c10349239e47388e48daf1b0418186d6a4d713440c28124a4d30b441cf526783d60e72932c1e70739498e92a808ca4c3022c0028124a4bf1f3c422c8d9108949768e683b6a4b746043e052598116495e1da92558f9620dc426525390a623143e85251911a2354431483f907e2104471524f919a2052412c8e7104949360a88fdca4970bd41215249844a16ca923c83b070d204e7f78ef902923f723d8c7b110260aba922c0e7089a121a921c6c30a721d5c1688490a40f481c15752418d821b5a91fc11700f147be36091eea47b045c0fb523b88de1a2a393c6ab0c0e1c9a91cc6c1060647ba91bc3710c95485e3559216a46b0bec8e1c367073121e6913887890330af48e187ec8f6b1ed440c42af853a0aba919c6c30dd21d4a918c8df10e148be7908f1f07b23c8a916c8cf021148ae15282f30d5e0aca914c6c523fd489e47388c6a44b183c396522389e604847f15221907a232e46688caa43f1aac395521d8216233e3d988d091731ba439447fd8ffa22e4467521b854a0bcc15952198c16085290bc6070e5106ae8fd88c8834f069c16881aaa42b23643fa52138d56181c2d0867f0e4d48467ed8151202d483e357872aa41b1ed441f51f1a3e2042a3eec8cd0fb9482e36086a523fe0b0c36b52098d821aa417c86d6a40f4804083520591be1f6a45dc7d9020d1ede3db88bb0cd5480e8f187d8a40347ec3ed51ff8b0616ca8fec83b23f7237c40951f98dea1d5a40dc7b710360af28fbc0551ce60f6c73a51f5820e463615e918d0fb147ce11486370b6947c63ee88cd107947be35186d6a3db1ba434551eb90720e1a3efc0fb05b51ece3d987dea3d30a9c36186f50d15479e1aa91e58dc20c3614f830ca3c7239c43c51e18dd21d528efc5e304951cc626e813e8e5b1cc4337872ca3bb1ab439743a1869e0e3c15e918d10710e761d082c107392ee65de8bb50eca2ee28edcc6d199a1d8c66751d982ce00bc04e51d78d6216828eac3010485474e8d7858d1147212c2e687af8f5e228a8e8c265083e00b404f51cfa35a46bc8e6c8a92397231442351c985f6090c8e3c2cf0731122635f8488a2d700bc8b551c59006470e466881ea38300bc20c809e900b22e440251bf855203c48b951bd86020aa40749172a37708942da51b98452160c2d851b7811a46d614a91b38f862364404519787c6465a8d8c23b052946be1d2858d00460eda3d6c08d0f8a1eb442383b6a35b16342fd51ab811e13f48d4c7c7234f22cc44351a58bc6104a8d1c5dd08254686131861ca33f137c345519d84de02aa8cdc4e30825466638585fe811b020c046519780760162055c0850155465617e839ea3271214335887b2323237c45e484f91aa213a8c7c2bd10224636473881aa317132429a5189808202aa3bdc3730dd21dea8c3c7c1230b23543e65183821e0b6a8c0c8d50fc545fe3f288d90f9d45f645688910f9145ee15b82bb071545e627886990e21226644d8898a2ef0d3414f831b061945d622684848ef71b0c29f877b0ead45ce362822505b545c61b686f5062d45be21e80bea2db081c00e516b88320f128b4c35103760e3a2dbc2290b6d459e24880ef09890ab616f829d065a0ab2655c6bd0d7e32aa60fc34d069e307a8b2c2df06320e228b1c20100392c6e16f82e91635) (q (ReplayFast.packedGroup 6 0x94211bc237205d4c6e016931aa65b138c0a2532b84be0922993cefb02aa3fc2992c8b310654c8e12b82551ea5498641b87ca846f08dc93052ef81fa015a930c42b1efd3c8623a851896ab0fdc977423796aa109c11b819920653a0e14092f0846f08dc8094e6187ee0fcc0a49260846f08dc95a430b84be028a11bc23706151fde45987f6861710ac214930116aa05d40ce8ced1e420dfc7308e8302960c2a741c42307ea41dc74185fd008e030445380bb11b2099c98bc809052d0c2e21183f5061617f475f804701824a82185c37f085210ac1fb83f3114a229c45588d511b222cc3f187f5101220cc0938125038a0a5c14d834b0616035410d82e104ee0424987c7dd100539865aa8175085610a49808e6102aa052c7884e6187ee0fd47308f11256241da730c3f51cc24b9e1fb83f325c322948d8c8d50fc6049c82ac28125e53c865aa817519da108c1fb83f325ce3a3c9648047050202ec0608f21029e49827c5c8d9110908de5aa842b08524c041fa82371cc317f481a48158bd2193211bc19d02ea229c45588d911661fd440488331fe20dfc14b829b043608dc40a814b1fbd20560e28347069603fc14f83550cc31984466880304ed198640f8815057a19841584ced885240da5aac42b08524c04213842307ea0fcc5aa8ced1f823efc7de8fc31f564c243a485fd1f76229c45488ab11b2231445988091142211c44390551f2a15cc2a48547081a100c20884e31f16054c27e84ff0882117c2468d471a8a108c1fb83f525663b8c8d88e61004e031c08b81fb06ea4ab414d804b045e01da8d8d1b104ce19442d191af04763ec42e6802f2357161c1e4505587e64c8a676d013085610a49808b55084e108c1fb83f520aa4bec8d58ebf1d7a3b046758ced1d864c3c2b987491d7615242a392b309c2392406180b9017a013c0268285255a4b828d5d055085610a4980842708464c5c8d5913d227e4b5c7a880c326430a0405e53178852109c215930116aa4c9439693210186197c58651ab8852109c215930116aa415499284230ae646ac06180bd050240da970c6c703f6129408c87a305b619d439751ab8852108c970931711b21d243dd85490a8e1034201841109c61b1c9938f53226e00848d58441050202fc019932984760162993c42307ea0fcc2fe92d7115222ac7a78f11118a22cc0a98847110e13fc27e845f08820a0405f86510022013c8ff91af07923cfa992c42325b24c5c9909309227a4b5c7a85321a28a4b5c7ab5317a2864b5c7aa52d981864ba400880b8a0ab10ac214930116aa109c21183f507e64c5c044930520aa4b6475f930f0bfa4c8475d5055a0aa0fd42158429260240d42fe837f114e23644049074a647157c98153218abe056445591a709f94c7e05f8019263b17a4209531b84be083a82ac42b08524c045aa8427084642cc85792e7215a42c43a488a9115623144598847110e4154985c56f0a9141562118427215a10a48588749261642ac6d383f3081a100c20884e320aa054c27e84ff0882117c14080bf0ca2004402791ff235e0f2484e531989ae152298bc423261a0dfc97088d910120a5c1339315817a4c4e05f9311808e0342970c3f5114e17f4970530f9d7a3b04761930989ae1d24984530d884e10a421183f707ea42cc85690b125961d24855930b89ae4c262b58548a6034c047df82571f554c06129930125fe441a980c25304ae450c97fc28125fb17a412552d99f2a3c849828e8e96ab0fd481a85fd0eba109c214842b08464bf45aa8fc11f7a3eac1c092ff1cc24b647ca80c726123eec3969300a61315b498452d98856109c7de88ab1166221c45388d911e2108c1f985630ee61ccc96c93031f754b6626b92d8a5ff10ac2138fbd08523f0445588b3110e229c46c88f110ca1d7421183f300a64bfc2b893091f761cb42ae84f908961dd457d8c6508be0f5c36481ed09894c2620e816709ae152428c851d0e9e4c1e3568728a5ff1d747ca839d019e158c56a8acd0ad21cb25aad2fd07ea40d42fe88ab1166221c45388d910121d7421192ff260a3a9c1c0829704ce02f4061839d16a94c1602380c101712d56404842307e60e0414b8267017a02fc060801700323a3c2b18b551d764c0e0ac84fc96ab3a3c2b184271d7a1d74211856916a94bfe97e83f5206a17f445388d910121d74213842325fe030c05c80bd0022099c97482970e5a0e048829103260315c42ae8afaa5ff0fd481a85fd114e236443292ff212e158c1f5844aa5ff0fd481a85fd114e236440492f7870241d611d829a96ab10745f7809516aa1cc497b90ad029641d297ec42b1efe0fd481a85fd114e2364404842325fa4be473a92fb808e031405c52f9a5f6011c97c80bea5fb40d477d92d780424b5a97dc0d1017a4be6133829707020e1484b52f789ae4b9297ac34725e70c24978c5e904a14b867a9842307ee1f0c970808f008e055405c80c5215d4bbe0aa808ea5db138c09f51ab87ee0fcc0ad91aaa5d72fdc04a8ad4a5d31074061816701394b9e1fa90af212e095c2fe52e58a923184971d28b0cb54b863e188a707ea17f475f8f5325bf008404652dd85364b6e94f886aa5b315a42a452d787ea4ae296ac6c70d861532969c44107ee0fc42a7851d0a364a7422f9258a5a3100c1ff92cf8d8e1b0c2a152cd83460dc405f52c787ee) (ReplayFast.packedGroup 6 0x4c7c8e790af226e3afc1bf91fe902b0a0440a51ff84760fac14d92db2525473e385913b1d7610a489c87491bfa108c1fa8281017e0064027856f002215242a384110ca247fc1f591cf221a0f1424a83c8a63f108c969842908064c7c8a1930b22894c7e201842908461c2c89c913b26171d249854ced884e10ac22082370df6108c20e8ced02ce4a0c9b28fbd256b4ba40619330a507135c9414ced99da4ad2986c5750a394b9e43687fb906e1fea676c441083a10a421582370df6108c26b8ced1f7e3f043828fc30ad64b1e98487490a3a145c2a1816501ee06941b292c699db10a422082370df633b40d192e7083a108c81b8ebd20714b2e2f284129d7b135c2b587490a2e150c3638451092e11dc3d18397057e0b0c2f28413075a16cc14086508bcb179c2f2868a99db110426b8ced083a108c140931e888308dc211932308824c34965842b0852109c75e932726664d540cc92fb26a6008404687c311b21eec2118281017e00cc994c3eb26514d561fb83f526a94cd60cc92bea5a71c143839136a59744bc385912a9d7b08dc220930d2646108c1fb83f3085610a499992cb06fe05545aa87c90f821f0c44888d511b220343f187f5052e099c99392d31d7a4c540ba819d25f2157c83992f3024d4c9e7df870b1f754c367a9870b1e9d4b4e2208421075e4a7496587c325a623640ba87f525f14b2e1fb83f5259642aa97cc37f03914b4e2208421075e4a743e5883710da112c3e188d90fea1f24448880d2646108c97c930d06fe072c14b829b04ce015405f804726a5110611b844125a64ad481752d3a05e10ac7bf842925a64b9e3829034a5a7108c0cc9037261240e2964c02507ea4d9c04652c7892e1e8a83cc405042a0aac9618340903308c402c4441a646108c40c84411d7a44bc7a690a9225a2d541bf84350f923ee4448880d052e0a6c13390790176011c952c23b1d7141e68548f4d16aa1f2444883f520f13af699184230856109c8568fbd1ea244f41bf8b550f92224440682970536099c95280bb008e3af2952c3f5084e42b47a88b550f92224483cc8ad0bf6161c0aa80d126de29e61d4802b07da0f12220c819264608dc37d842307ea135c220912f1e9a42a43828b5506fe44cc3e4856b11221474456880d052e099c53c92c71f7210dc89885e908260ea48d6910a94f3108c06680d1008e4d82220c8192646108c2158429264e11047df90af1ea6450c1bf8b550f8623643fa907901a229e4990856302ea072283cd0af26463d4c2158fbf046e1bec0239078888310ac993842909ae206499182370df6108c1fb83f10e0a4b2453c8f951dc63f047e1837f16aa15ac98487c30a2e05d446c845f0fea072423a844124b23ec253cd3270852135c99182370df6108c7f892a506fe2d543e487c31122236440687f5052e099c53c80bca59308dc382842910324c8c37d8423019a03440238ff120f24a9626b8f571eaa15ac98492050a3941e61bf932709ae108c5aa87c90f86224446c880d0fea0a5c13380bf14f305d40ce81c902d24b4a40cd32307ea105440c842b14f1206620a932307ea20649528a79a25e3d34854910b26ce2d5240cd079205e4c9c202932308460fdc1f9842914f23efc7a99143011e4c843e08175033a235440c9076a5870c241284a79846e1c1420a840326461bec9648a8114f24b0c7ca4a7988460dfc53b839d0f3a1e1c28d8a7d0a86110424a8a78a593105499183f707ea4b2477193691f614b2611b870508521054991842325860dfc964920526414b2621183f71eaa023c3e48891101a0a5c13392c7a40a02f2961c429261a42c4964817525ce4d7a83cc415264641e4952912f1e9a42a40aa936ea54b4c8c21390ad1ea244f40aa936aa0f3105499183f707ea4c9c83c936d225d41e60669327258e03440238403264608dc37d842307ee41e48578f5306fe023c96987c90f86224446c880d0fea0a5c0e4826702ea02fa83cc429019a4c9c0688047082a4c8c83c92a502ea067499a932307ea4b0a963c4152646051c963936f225e109c89e536f87ee0fd49b5936d9e9a4da4885536b87ee0fd42138f51221e4da604793678f92224445691aca6cb4d8c898843322594d8e2148427227d4b1e0a380cd01a2011c991842307ee4b1c8578f5306fe023c3e48891101a0a5c1339361817e48160ce816890e3481443852c7828e0334068840526464b1c83c8147008e105499183f5254a05d40ce933525874b0c8d69068a5870fd41fb83f3235a4b0a9afc3f5235a4272952c42325494b1e06680d1008e108c1fb83f308523d34854808f06fe1f243e0889111aa20343f1829704ce02fc0ba819d20e209441848126a0f303340688047084642c47aa837f16aa1f243e0889111aa20343f1829704ce02fc0148175033a4b1c83c535d89c2179c209535b89c6050295fc573257d4d663a88548a6af19c433f872ea6ab44f49599134a6a70fdc1fa8e491d7e4acc75d53518dde09429a7c7490c994d364a181db12994d2e351872e861700b41855349875a1a2a9a3c5e9268b097c125533b82c24cec04e483191b220c29a1c2fd072d4d062a984fca67f0bec1cc533da55a07ea99dc403027d3af611d8ebca673099c99bc375052d4cd61fb88ad25ce224478887c9011d4cce1fb83f522863d549599138a6630044950532f8822))) (q (ReplayFast.packedGroup 6 0x58c842466188a21a2a220c4252029071611d9196836b025454840d5846e109406a901481ff22f433540d5846e10b4212903d046e109406a84311f9206d422081c5033a42042179157172e42e41bf914b02b24154212842f22ae10c47e48423050247fc07f41c5884a10c47e4842f22ae2e5c85c837f229605640e284e30cc20e7439691590e0e1ef69758b588cc31094217915708464c2a0e2c42508623f24217915720aa42e41bf8159084a420421184311f924c1407fcec904760fdc1f9829b1012202c46c88c50fca1ef40948005232d035622081b5046e10c42128b551f0222b4212819d01aa052c0ac907c81ab22b40ce817504ae10941fa91cf17e617f445288a71156235446c88b30fc61fd4404883306fe0d2c1a3842f0862109421182970536071413391ff01fe33c406a8e8481ff0b841aa821b053a03fc3304bf386fe095c1fb83f30e1641f482a81270fc623544038bf29c1b099c117829297e7108c14b829b04ce08ec8ff8ec4915b0dfc12b842f0862109421183f507e62fcc4568fc51f961c2c2fe88a71156236445988091066221c1a384fd0612153c2b08fcd0e921524208931f04a12fce0ac903a915b0dfc12b842f084a0fd45f988ad084a1c2c81d4bf386fe095c1fa914d0e1617f445388ab11b222cc4048833052e0d1c1338309265522b62fe88ab116620cc4564b55a58e08da456d055068d11060da8237085a10941fb83f50882215e8a48f5b25664542220c1b5046e10c421283f707ea11047728fc525663f22220c237084a10c40da844106fe10bc21191c5046e10940da8431088210bc1fa825716aa05d40ce8bf30e1617f445688910f92215a5f9ce111c1a3d649af907c96ab08dc212842f036a2d54211828126291fbe44d87ee96ab0fdc1fa914d25663d7a220c3f707ea42e485a92b31e4506d611b842d084a40f42b48237088206d421284311f0106d673081b516a92e5e12992fe96ab109481f41b589ae2d5420e839d084a108c1fa8257258e0dfc75e85fd114e22ac46c88b3101220cc0da819d172e10945f951cf885e10948204bf386fe2fcc9aa865a97e72fcc56841b5a63e152405e80bf00324b9497181b497e74b245f94ebd884a1c148214b55886210941fa91cf1d7a3b947e48f971f9a096438292a716a9473e216842507ea3d6c8aa915104b21c1495392049d7b10bc21884250846135c7f9837f1d7a471670c8e1d1eba09545aa87c91122203414b8267262a05d40ce935f21013af61bf842f086210941fa82571d7a05d40ce91cf0e0a17f445288a7115622b446a88d9116622443f1880910661f245aa829b052e3474789814b01ab086c217843107ee0fcc1a3834b053e0b841aa812501aa47128e7cf611c5238949af90849d7b095c1bf842f084a108c1fa93150a92099c75e87050bfa229c46c93169d7b456c713863b239d110611b842f086210b421284230882386470d91511c3a3f248ab90b9261205d40d1819d21024d7c7ae841d1d7a1c6c18b8e82a6bf052c1bf83f707e609545aa87c90f821f0c44888d511b220343f187f5052e0a6c0928127038a086c1aa80d505da471615e91c504ed110611b8431084a11047c0842d084a4d7c81e536199da1a2a9afc3f504ae17f445588b31066229c46c8809085e109421192c720824c240ce9355972e0dfc969c29704ce4bd25cbc14b1fc106d65cb8bf3036a4b2604a8b56a58f10947f95205885a10947ad8b55216d215e5aa8efc888308dc2178431085a109421186fb0882107442b8fc71f96135c963485788821bec11b88571cc31094216903c90af1074217842508463af482044418df6095c11b8431085a109442b8e611f8e3b947cb84d702aa145c23a84411f65398611b88570df6095c217842d084a40f421184d70a3a3af47af842321760dfc5aa87c91122203414b8267240a4c5242bc2570862109420a88571dca3e5c9698fb290af105412b842d084a215c7ad911925a642da42bc41504ae10bc212842307ee0fd41f983f110ae3c8c7af8f41261205d40ce8f1302960f6c2c691ad114a22a446a88c50fc6211c0928005076d215e20a8403085e109421190410e924c242a18175033a11fc12b842507ee0fd41f983f12592427c835837f02aa2d5473087c90f961f042fd8891106e235440688570fc60a6c09285bd0b92002c1e952c984ae4b229a9c0250b1a1eb299cc4fb26673e2c4324237846e404a998c8a711b22192993c7a52672193298fc267052d3af698481a31d79473e14085e904a24c54326819d22e1017620a91ce80b70174000805aa60303f40fd52d382aa110292ed1ad0b1a49728e7c3a9239e145a965c47b08e6179292bc02507ee0fc428e8517028e117c92b8090a39f11ec23992ca912f232c44b487d919a21f2676c3ad0bd6104a3fcc5ed0bd61a2a220c3f7011e1f2444888ad07ea46b211bd02f088208dc211842b0852109c6769327239e1fe496986fb0186066405e80b9009e013498f870b1c0a380c8a1930122894c7e0cc8dfb1bfa44e489d9301a55a0a142b987490f4607ec18282daa39f44d4385913c8ff308dc2158ced264e10a498084410846473c0ba931f215e44dc8a1837f0abe056414092f923fe1fe475f90759122203483a531f8e1640c28ffc047018202ea8e7c237085633b499392d308524c042208423260a) (q (ReplayFast.packedGroup 6 0x207a446c8d51161217e46a888c8dcf235c373466b918619aa42ec8c10cd5216e45f866a87fb217c1fe485990ba0ff2410c85b07f9207e42c83fc857b208415e481d903e0af23d5c81d0579003e3d5800ea42b0e941f4858d004648528c4c431010a4622975c02b07894a261d49288a4931b1492451e18d8647822a5c3a90a9547ce36291f2a46b1e1c91a51b98d8a46e28ddc6c5237546be1f491ae8ea71b0c3a94b1b85d62c6a3adc6c30eb51d56361875488bb0eac22e43c387520f0a3acc6c30eb1037615480dc85670a9415945b38d8a16ca2dbc6c50b6d16be36285ae855b1a7c15645b18d8a16c22dac6c50b6916161d6858487830ea41e043c987520f221e3c3a9078d0f161d483c489231b1c24852c187524baa841c43d210519f633e92c0a6431e2c91c531f84c2477a655c6b9195545ae1d4916aa62f117c28c52f58d66486a975c031082a11ec2cf83c8a5cb15dc790507589b641d2971c02900393c8620a8f20a5c30ffc2048518916b224445a52d3882a4b261d4847507914a6621d84d70ada4a62963c02b082a0ea423a83ed07854ad6377824ea563012495851cf8106473a902c0c724094ac602582daa54f0fb472252578872135c2b68544a42b0edc8e6d1cd0bf5481620e816723b3009c04e51b187b200948d88446a39f00848e747bf906e1efa8e7d1b10101471620a91d88e63058c39851b190ca1f0c04551ab87be111a040c3e1088d01fe03f8011010146463558728a2e30ea420a847500620f0a880c70b09f9426601d92c4a10f0af433591911039420e0278283017541e6355872ea0eb13643455067a6ca10b4217915290470af44208822a0b31e949a587a68fcb23643f2505784be4bfa82ad05502a6056482b5055a16a052c83e50538bd609427e5c2db009e09e405f4885a42a2212708c4e3033a3842786cfcb1e3a3c340a68f3a9f973f2c0a4815720cd3f2e84c815120a53c263dd87c391b21f0a75ec7c311b21eec0e24e618756104a714c3a900620f12712d0f90e0644020e2c021038938761288e1b854e45c2459c9f9140a1d945004887910e22cc4244e198c764bc2708c13f19e3005c05c4bf397e63d8c0a98f1697e7053c0ad908697bf1bcc3ab4b558e1617f245ec02104760234456d1b3053522a65ef8bcb0eca2f82453d1b3052d228613e82da90af1d2c142864c8f970d943e581ac862f0a9c1b58316906720cc0aa814b02b23c52423c28122dd20ce419815b02a63c22419cf25029e4162407c70b15a9179e33f85e70b661942406cad7159a1d94569480b8ac213f23f1c2a7062d1f2e162839688830dfc14b42378bda1a2a06ac237088208dc218842501aa3e021fbc25f2381039612f824e81ab035411b842f085a109421180e507ee1f2c0cc818f22a641fc95a815322911f2e2118237084a035407280c325b210bc1fb80b90022005c99d9321229a054c84143f781aa039411b842f085a109421183f707ea0fcc3e581750332063c8a9915120fe4ad45cb91490e164b842fe47cb81aa03940618237085e109421180bd0502108c06180b9017a099c026804f25b20fd41f991571c42388c8a682570e1617f445388ab11b222cc404888709fa153c13e82db266e04640fd40e581aa08dc2168425239e03940ba8199031e41fc5cb8f5b029e0fdc1f9808f23621f021bdc5e90499039611b80d5239e10b4212842325f603941f8837b1ced0fc677e815b20750dee81e903f08464c248218b970e0a4b5c77e4377906e203a17ec1f903ea08c617e839881cb108c06a92fb046e10948e78b97085a0fdc1fa80e51c963b1c764823125663b12118c42325f60fdc1fa93091d9a1c1495840e5846e03540728231084a473c5cb83f706ee3d7404787c91122203441a829704ce22b497a4377846e03540728231239e2e5c1fa8377172e22b2118c425239e2e5c21683f704623d6c04790750f9108c621291cf172e108c1fb83f10ada135c98492d50462386c7ae8021011e1f243e58891106e203441a884d052e0a6c133822f017e004497a86fb00ba446c1ee83b724ae161c83c4231972e0fd411883778bfa229c45588d91166202441992d2846300ec2128b9708460fdc1f886fb0e0a3d847138021011e01743e487c3223e224446c83dd101a20d43dd92570f5a016414b8587045e099c05f801120f1039621180d525f608dc21291cf172e0fdc1fa880b01ca392c76292b31d91039611b80d5239e10945cb842325f6202c21683f707ea215c11b80d5239e10945cb842325f6202c1bb837b07020dd40d88431085a0fdc1f988ad108e386470e8f5d22b2008499a808f09c61f043e1908111aa236482a87e30f7603941189196908f035411b842508460fd41f985fd114e22a445588d9118a22cc3dd88a1108e221c96b8f5909fe117c7b085730e924cd4206840309c222f439786ab04760f8c8d791971e82007c1e448bd8f461b2411d83e3235e465c2e88f41003e46aa456c42507ee22f438588ad1eb922f621283f71eb222b6010808f0f8623643dd81c490170e0421684250846202c76393091d99202e2168425207a00ec1bb837b070206c4218842d084a108c1fb83f307e215b426b930925aa45647b08e291c4a389c96b8021011e1bec18f87cb0f821f0c02e883711aa236488f884d0fc61eec1ee83b500b2117c118851b01ca) (ReplayFast.packedGroup 6 0x202a61c55d0885524e2ba9492a9831bec28b54bf903e22942fe54bd881652ee946854306e61d52a5cc4d7291152de0b194b589ba1462a59c4110a3152c62b5938ca95f11bc23b93fea95b0084a55c157011552a6a4b8444a94f046408882daa71b10e49c643fd87fa469c27c54a5801e1f12a51c43b033202e2a50c1751081527e2f085df08f611cc345549d8fae21b2a4dc81f10c552662af844490b34cdc2ea8858a92f1efc43654958e92151aa3dd47b07a1524e3918516a9234fe430e548f89ca1172a46c85310cd522e93e808aa91310ec2a25487a662237aa42d291290721ac22354818042237ca3fd27d011951f62668820a75706649d5547b8b7a465aa3cd185100d49761d2925ca8ef4614a335475802e01f2a39c4e3035951c637787e2a79f107c9e7546f8f7e0162a36c1a10171514e2709452a8d7208c46954698be22082a33c041086202a242cc85310b15196982836f23fd518e13780aca8c3103c072545fa8be0ed28cec4372339517e44393a2a8bb09bc8c487d110a64cda1b6c6f506da1d52a2dc43b033a4c123dcc7b928b3213c99b5457a74650b4a2ac7d71115514e2f68412a8a318b445a87d4a89f1064185544d8ad2145aa25c41b0c3951262ea85faa88f046c08982daa88b135c8d25443a8060242a20c9850b8e284a141c283050a0b6aa1fc5e304c24fc2a1ec4d7287715a428c48a184f222829d1c555274550e63dd87c3261150de12985faa86b15d428b5433809a013c16d44d58062100c27384e526b20f22269c4d309aa11a442ec87510b950c6226848508d248c443d47f7a6b24baa3f3c4cd02f21f9c09247d38fee1f4aa17c029019a01e2a16c435030602a2a15c48b08b950a61ed9420a84f010421881790292509605491870115466e2ee919aa84700d402b5421804a1634a0fd403011550762f4919aa837092c127822106d20a1aa0ac41f2829506601380c70139505e20f8265005a028aa0ac2630145504ea009188a82310d40c280aca81f066421d92faa81b031421e9083252a4beaa05c0c52813011c950c43d2541501e2d48c10a80b10bc2d483cca80749541db54018f9e1f0c04653ff8bc2177c34553f188364fc29fec20f0426166c15953fb87a2099c2d1864aa7f317842ef93a4a7ef41d434585e108254fd62e28b30911f208444753f38752105c20953f18c3a18849f7c7230cb94fb62738315028538a620b8e28a7ab10d49ea53eba73202aa714c59d1c514fa68c293e7a73246229f2c3d124a646229f1c26104254f8626d84dd0fc54f7e129808ca7b3106c2cd859527b14f76272868aa7b70a0498f4e618e4a1c7483a8e610d154f6683a851d0a321c7491d53d7838a3c2496f53d5830a02a29e9c2610c394b4e018859d25a54f4620f8027018e4f3e131809ea75309849d453cd8f8602429e5c71f0d154f2620d93c78e4618629e2c7cf0f86023a9e1c3c927830bd435a82b2a77f15ec3d453bd8f8202429ddc0310b3a0f229dcc0bb039e02fa9dbc36d0dea1d6a99bc42f266d4ed63bb872aa7670ffc205861ca76302e402682daa75f1bec27f536f886e4dba9d6c11700ed3af675e808aa75710ec2a453a9806216742f19395042e084c9d3c2f505654e9623884790d1504a62668128a747132427d5183822a460a9d0d26101154e7e4278842a73b213c1e8539b862a05c29ccc267263d4e5e1b487e2a72b105c2cc86210d5a0f229c9c6ad0e554e46310851507914e3e22a80dca71b1d242a1538b8dee0c5a9c4c2db270f03c407a801ca70b461405447e78fce1f4c05453838d6211f29c0c7030c014dfe42291aea6fb0dd40fb519b8872466a9bdc0ab26f31f5494f8294a6ef0fb41e153758e0617f2980c37526014dce07e81fb06ea0a6a04dc02d01354dc695880768137097c04d536f806a46729b6c5710a894dae328854726d3168c9b3c47f07a94d9641788eea6c717f49afc3fb09f9225607f88950acd4d662cb859f0d154d5627188d6a6a722d4316534b903a23aa99bc5a907a14cd645a8854a613008404552bf806a02a2935c25925bd496601a80aaa48b20fc38851d3811a000405551cf84de46228d5c185118a45d600580a8a2cf1754137862ea2cb15b426b84390a91228e1d288a28bcf19dc2f35067810649623d6c0250f593846363916691e710948e748df884a46aa040c425010123761d2935291b30fa48e94857887a215a46bc439257d235621c9358919b1afc92248c5810e49aa1dac3a507690ee61d283b887770e941dd43b3874a0eca1dbc3a5076d121635f848491871afc8ba46cf8d721b3a243c6bf090d1cfe35d873e8e831aec3a0473b8d761cea39ec6bb0e790f561d383d48257021c0954123810e048a094c0870251049e0438126879b0e9c1e643d3874e0f4a1e8c3a707a104960438124815b021405642b1853a0ac2053c085014d02a604280a8879f0e9c1e748c1869a4592045c0830115023e041808e8123020c04848bf90e6419a40ac43d1029226e21d8e1090e710949b1484188724c22417c841105d1fc642087f08fc321043f0485b919a216a40ec8cd103920de46688728faf20dc3eb46e791b21b9a410c8d9104121fe44d887e90eb226c43a47e991361fa207fc8df01fd22c646f88dc904f237c4134891912223ca41ac8911069003e462800e90a72314429481f91aa)))) (q (q (ReplayFast.packedGroup 6 0x93c25f878f012607f2ab4c7b50cd5559e29288c2aabb239c449409381265572ab2c36f25e1554e03584dd09ae554c0d7956386de0dac978555380d6554c0fe840d01ea03c400e955f2ab95586146821b0741557e201830aaabb00a4065555b90ca237aaacc3e52aaf0f6c817555587be4082aa9c47700d6137426b840d072654ec0d780f501e2007401881db00520fbc261879915c255461dc95511d5e0f6c75c555187d20f8c88543b987ca0f7c1f58eac80d701ac28d84770771553e21584469cbf4a042234bd197a2397aaa6c02900e60852aa5c4110806194c30c43b980d6100c1dc95498ca60984a6e55478d360cf415787172a8b1ed447155438b822dbaaa0c82511b5358621284469aaf10ac7d14b8f9aae40bc1f28fb1221e41a45c790f69aaf0f7c1ed901520d644645c78fb298a7104420489758d8a1b0c32343b983ee0e4c1ca8411081225d45c983b90f0e194413381f709ba136ca7a837503ea100c6298d571ac254fe18580ca9ac3100ca0c8d60a90741347c394110faa4a7c14b900a9ac3136426d84d70822520c6b0907525621614127858726b200a4101807d07ae51a414b8c8b1012201c80a87c3230a53847a691891dc935866b082971012201c3e191852a7e53846b2553f99f2504469354e1829e023aa41c41104a6093a6abc4d909b6137420884031aae41d42c2824f0616094c2c380cb25624d64014820300fa0f5ca348c8b20d64414789507787d600d4a6f4c5383ea136426b8403081a0c2c6294cf59c2a0fac67a4c53859a032c01492a90922018c26143b983ee25d45c9806b09ba136ca7a839503ea104420184090f3e192c361827b18a6093c12980e50772161483a8d83054a41dc0188215078a43ee0398242a0ef130c1eb8baf9ace0a941d2858d0f5a2ebc68643b983ee2e4c20884090c96099c3cf86c304a6146c26d84d90b0e41dc9ac851b08be07dc1ba84c307ae51a487d80010772322c81143b98772212c94f8296a8d33bd48009105874a1eb287dc3d703ee0dd487d900b220a537c80251059dba23747d050fb9916035414b8807230a02ac7c0507789861a1c1de91d6a0bf103416680512551322e14b80d5253e520a629cb930f3e1b0c26e84db29ea136426b8411081a124416680f901e641d412785850416007261ec3e729c12e4e20884090f061e64323497583ee0dd41ca84dd09b653d4035841125e2093c129897504f616ca4bad2f11c0618dc133851b09ba135c2c18475095a0acc4ba8c3d1726314c3ea929f052e438c1ef90ea98a754fc1ef91891f9130f682f8f8f20ee2e9e14b947923112e3e0c28b8e9727311c5af8121173525d626e8ba712ea30f45c98f7c987b40547d9858d175f3314629832518792e9e7ef8fdd2a823f824bac4d712ea2e3c0c29027207a2e4e1f28c8a971f2ebc5c78325172525d604284d7098e405421590fb282206143e78baf174e25d4a3450fba20a43ecaa0c3df19171634645553da82245fe8bf88c49c07190c31b879e80d707dc26e84db29ea0dd40fa841108121c8c283878f0efa1e4c323864d04ce01ac25f4d6da31235b2661cd512312380a5e8cbd117b217246614bd18b9617145e84fd3a56201f272fcbc31916171c64c48d98522201c94f918510d6462446f8ee480d7168c26c84dd09ae1044206847f092203e4079824f003a3844129801f012601ac1eb80311cbe3f4c7958e491ea608ec46c8f3e9fa73f4c403953d231210c43e88853079954f614b8edc9fa746144279189079a10b47744e5faa7a46144278e5f11ba54fc1e69189085a3f4aa9fd13d20ee50447df4e5fa042213c8c283d3231200ec72f553d8f820232a9dc6c709ba135c07b81af27160b241b7905320e9532e26d84dd0502532c0fb94f51d0554e62ea8429103d54de01a9385a70a1f02a9ac44b0bf60f5c2c383c6aa6709642fe553182ea1512a97d1a909f554b62648427104154ae3e287c3239621941da844508be153c28d452180820f4228dc51b08061482a94c14904b2023aa93c41102720942a92c0f501d601e2a91c6ef178152ae01294aaaa4301e403d8221288d547e02083ceaa3b138c0c88544aa37098ca8cc5e3049d221e44384feaa2f49f4224551587b25262a89c7c90faa023400080a8aa2300ec1e7550fa5020ed2a86c1512a1700940455509887a47fa311d209041d186e30d84050c4516de31b85b6913b1f8444e448581c60b8c08387d90fb6478c8fd84850cca0abaa83c0e10372042aa82c6eb0dda104aa81c1d5016206b2a80c35d0e7953fe0088216a9fb0a140cb80bca9f70f6422254f98752105420954f7883a059c28c54f586c21f8aa79c6db0e7953c634c82e929df0cc415754ed8ef20dc431d91e0919f1a4c08388cf0d9d53ae37787e306d24c7aa74c763192b0d4c1c54c8d8c6a1d62644c35107152f160708106978304bc18b4bbf99122f145e085b9177d322664685c70b823222646cc950b7a3232299c4270886494429954e786a253963b682eb0d9e538e910838aa9c346bc90a91cb07ea219c22354df8856111ca4e80aaa9bb177430f54db8dd21d5a9a0c4c92681536626b94d78872104aa6ac3f50bf5534e214844690b30e9c42c54d1a93a4622a67c5510885533601d94c5266d532e9c592f0a9931ebc42a54c78aee058c28b8e1b08121942a62c84f10c6) (q (ReplayFast.packedGroup 6 0x23a332c4d708db106ca49446788da1994233557385c6041a15bc0e711850436278869908d9041608682b7020955c636d873aaadf0b9436754a9804252a2ab6c419078552d60b294b4aad701bc180955f2acb0b54121555f80de0c0408e554d833a0512aa5c425270d552620e830aaa7f0bb48fa553d829e46aaa63c02f079152a601a842b2952015aa41ce11097500e601c881aa8d3113423453df8f864f7a843c57f210d29fe5418a7f0b8e29caa10c3e70889507e0088214835706ac1585411882a0f229e6c42b1c294ee618d8ab2a5c710c4a8f505f8f86219470ac3e5088d353e215844497db00b45f5c25f013d2f8e34986ce975f14fc59ac3730eb12cce35c82f101c2207254ac40d0052012c00e48c5a6b20c9a33ccab715a20c64561432780620f220fcc33306720c9c611410f821e07345998319166d0736087831d06462f92087cb3517c60cbc5f540ed81da2fdc5f4831917d903b60768beb064a2f92076c31f06622f8a035d0f704ae4342034c6790e42353c46281cd00d2104420480ed0efa1e4c62986470c9a41d42d6858300d647541f78bd081db01a433c8a95175e142c2838d4f039a136426e84d7081207e408780cb050202fc0768d6c9c07149ca184a9589ba135c9c5956525e20a0454a410f821e017c06e92e29adb12441f784ba975f19e4285955e952b03ac0d74679880655240e684dd09b6380c978827b00d22ebc6b68d4f118a045c08884af23aa4ab433c91d725e2554454a4d4f88ea35b4201850b0616353a074c0ed01d200726a7c8c50a16353c26c84db09ba135c201803107924d6416c82d318a654ec3c98281019606bc0fc4d6d839a01a426d84dd0a36380c0f18bae9a9f045c03448c580d2045c46282a725e20a04165803120bd231633a82a70822093c3438509118933a61db8cc3a502111256cc3e70046015a556c025011923161658069118a045c8ea48d9885602aa462c411054e093c12992f10502099c152806901fa137426b80e511b2085400f88c5151a33bc1f48de2918b337c55690151a9238546c98d1b029e2312556caad19ee353c0468427270d2ab621587cd806a1f340554a95977e18dc5e84a8d87ca0fac67441cd8d821b44034830509ba10442048111097212942588cc320ea0acc67190531c3619343c58069022e137426d90530fc60b3c20891d5080606c43ae851b03c207340f194c70b060f0454a9551151a2a645658ab515b20b9c10d828d053a1afc07383a0952b2aac54a85c91559338e13d827f05b5330e368868708220a9c1278069022e12e425891710a12135c08884dd05924bc414081af04ce100c661851b0f1e54fc0fc4cc384a6137426b81470a16059c67e954b011e1f048c28cc319c635b4a108d428a1309842d0406b84f609fc8c1406980d2137426d806b0a16142496086750cda1b4425f84c51c064bc413d92a3255a03e407983ef25c7103497151aba302461421a91aaa70f1f0c43284469c07386ca7a87a29b3316341f283b699eb194ca6e48cf85e2233a5d7d2a325e101a6208806b0a1255341fc80691727098412748c5a82254f43e7800527990fe636386c1097d01a6aa692f100d6059c208824f00d2080c105858704a609fc1338409081a137426d93b90a1614240a384d909ae23140f380cb25462e4c9ac86d5081a3f4c95883d7003a51a40698baf07f2035404787c10f8646144329189088e40ba3d6c025283d0fe604183f91f923efc7db80d523610fe604780d50f921f0c94888650bf6111c1fc87ad1f652ebe26e84d71db233d4a9e8f13175e3c4267acf5b1ea22ebe02094de97270b34954849100c612f2462c4090822137426d806b2772553412792f100d2082c9c381fb040609fc13d850909b2135c4629359258e417a462c3950b421a1c2c18b9326e223125c7c0f3003923161f786439c22130a034d54d25e201ac208824f04a6142c462827f0812137426d93b900d2380c10a801f00622ebc2c286430c6e1e940f381d107de137426b8b8f15c12ebe13381670a16051c26e84d720ea0b340d78baf25460dd467e80910f924a7c14b8d5e975f032c0fd879909ae137467e80910f8246145d78ce399ea366421a941124b2338a6cccd4907ca350a5d7c4dd09ae032c0fd8375175e520c6cc4e0384f610447019075057e090a701c27b0b0a4a1c7014069aa9a4bc4035850b118a01a446cc0290429231690d82b305f24a8a034c241045e102420684030822137426d806b02ce4ee4014954d049e094c28483c925e209fc13d82670a16051c26b80690d0e161416d92b10c8618dc00e87a501a603cc1ba84bd07ae231476c956b2a7a3bd446c8f10aad73d6c6458f30918b135c462902728424132462c4dd2ad62314a9e8f7c918b009404887c10f8a46048e588c5076e16347c3556b9fba50847f355538f5e173a034c4d909ae103483a82cd2552124403484bcaa9b102420884dd09b601ac0b393b90a12136426b82a71782386c3f194f505a20b4c160827f03f641d415986510196160c248954d09794ee614093b90022011c02792f11c361f8c32882c1245216cc12194cb842a19c4159406ba99601aaa9dc41108121b143618650a70f137426b840d2aca4e1c0d740f581e20072049c035014d01ae26b84dd00d6104420695530a361c849c5953b2aca06bc07a80f1003a) (ReplayFast.packedGroup 6 0x95497f8dd8869333746ae841b004a35646b18255011a1f2441a965104aa0a7c14e86fb0e460d241a1814f0702367a6c8c24f272e092a6c5d4eb0c41356666e8d591bae058c26e818f027e006c20d85e3234a188421e93ee9ab335740128d6304aa02343e488352c5a35626b5c5592b3533766b58dd7004a35746bc925b19ba362c12a8dc5011a1c1c3e18d9f10ca194c6c88d9a99bb0e94041818f1ac609540ad8dc5294a1bec0199647017e4bec13391b719b935ae6d78d6b1b7e40546d494ab264a58b26b5cd6b1b5d594e940844aaca3178c3104d6b9ab252ac3e188652a2a35aaaebc8652b39375e30d86fb289635e46ae8d631b8b0a7c14e802504aa056caeb4daf804a375c6e28daf04aa58b4992808cac9f545c045564d8876066405e564b802a083ab24c43b017d591e1ff840b0c414ec694a93b0ac8b1b1c07b82daac870bccaed4123829e048ab20c5a90e6e332a9f3c02511be0f649f3563fac2a218aafdc3b72502533a6c8d2511b21189e1fa8626aac30b9cab047e7829a1f9a8f8c6972bf5474e21591d2907f06dc8f841f98eda20fa0e6c1f9039954562129514978b0b8c5e254e78d1e539aa66c3eb2999530e21494c2a567020c95947f3829a1fcaae6c5732b99538612d94e080d315e4034550386de540ab01c3652c0557c617295f0ab4700a4ad1533b81864ceaaf6c3532bd914862188520abc30d64af055978d2a565aa7ec43d29f950ae26f942aa6ab06449aa51cda39a0eda966c43b25992e4e2f18b92aadb00bcab654c78832531ab1ec6af250958ee205861e962b0f6c1db4ad796262b5c3b68b14ac73111c9f3d281076d360612985870c410a8e26e81630a390a862bb8518801f35ac01283a5010a0a8c1508041001e1f449f38d81004a35c4b1bc42b2b1958d61f283b72502534ab19c5e30c3d49461f294d28c4f13242a886272b3a494429a562d84aa58b2b18c6b30b41496e0a8950d24b658be151829f0251529615182a1004a5294a855237a46e191aa98c55d08914c5ea9893172a15419e1d29066a51f00bc947562d853e0a740aa837f068158ae21283e12afd513626b944ca8bb0104a2e53678b464d9c2a25629ab7249f4ae0523f808e031491f56278bc64fc2b12d31f04ce5342b11c5a91605588609f84090171193e32785348a07140c20954cf884e533aa25c5e32895587e01a942cac3b104c9a4c3ab2691586e12c88dca8df0fa411d946f235d58661328620ac2f00840e28f092af958561d384c9085a207ab09c53f0ead58461f18858ac1f13740b192e4a96b156422553bb882e4eea9c5c41d296904e609c938aac1b00bc23a956cac1710aca4c546fa8de2132b04c3df266d581e1f19336ac0b179c3f1560383ae46529b2c4390b5d193e1ac86e5061a4d9439e46498c9e102c3245601891a151231fc63f0c8a104a786c6e10e2120ce4198f0cabff149c15b55fd8d6a4a12afdc3350bee1c3aafcc2f117c557de07b81aea3e3038417491f1191157d64128810abe71a6c157483f85d61a3c18f86e1071620fc38755f18d2a0abaab7c6952add57be1b88758abdb1d8caf5c6db0e7d54dea9b9308abd3053405355e78d9e1c4445888c88c5f10dc31754e58d1e5392af2d59f0c39578e3ee8104abc31b9439f5439804200d4a1c8058abbf358493e808eabbb161c3d6403d807a00fc40e55db86ca0e6aaecc2f905654fee21893faabaf02441a49325a64a1f1aaeac6b52435574e487801ca3870bfc3c191c2a677063c0b0933b013a005c1ff80b8aa430dbca9055d18e6611fc2a155cf853646cc04755cd8e9a066c2a455cb8d4a1b5aae4c8df2a3e218aae3c0ad28f20a5aae2c08f2ab71f0caad55c387021c1c3b955c182ae023aa84c2812a115346a6888deab7f0a541738296a1fb43f412a8f46ab7b0594051509984aa056c0474039885600d411d9098806f00dc01c55bb84ce4d1a9bcd36f04de4de2adcc55f089156de2078650824b0e04092519780760f848cb8080ab6b05d4ac455b384a6092aad8c5e90ca118be31780aaaa7f010499b5333a66613f202bd259043600d4054802100ae03841ad953eab5f103c00e549ba936110aad6c03d02fa02a2ad5c6a92509316e3b48c5aab530044109462f8faa22d431755a78b0616baa4bc3eb258b10ac01a8447232f525c02c509987d6111ca4b92c48feb0f84040949721311fce2668179024d1ee601d83e30f72465a092c707068d029e0bc81c90fea1fcc3f29185015a029c1f9800b0249063606b818d027d56960ac92f8a61710e498555a3847e083aad0d1a9011d567e2cd85950d1556762a8959b884e112294ec447253a112a893c429084e449aaccc02b078d565e17282b090470a7c1ab88228e830d7c3a0547b804621944318867108a213c913947b076d56562148448ab2747440f49416aa3f10c4a8f55918b36165483a558f91d61cfaac6c3e51cbe36629fdc041230a213c9fd80aaab170dfc14d5589899a05340925377804e10649bb558782b215542649100ab0b4cc42fd5583a3fe5194a905531804a0ed2a8fc84f230a0104a8f80a908fe54c2ac0c41b0822180c28f557f80760f42a97d52f208155f612c808ca62f051c98b557b80423af60ab8ebcaaf302e40fd804d009e4ab2abbd18f29e14e8627e93a1111555d612a901caa5f109481b5493aa5e))) (q (ReplayFast.packedGroup 6 0x175492e417f870242f2080c6fb0a3500de73b8849202a40fc42587bb207a0dfc81f8257004635c46ba903b0aaa561c0ac870b1112222ca2f88350ff6118c1a583472b4a072c1ab817f02020ac440880371032206a3ddd37f0f75212e81f903d083a212c016901504ae05ec82b825f0616027cb3d8659171121264248ff290975a0c7f048499cee40fcb6a96d3235e40ec7f084e31092469c421884f10964a44817901501aa5b642a79362adb310ec01d83cf08fe3f840ce8544adab39dc81f96d5074a40ec8d78843099a021c81796d90baa10bc40f56d9a0ae4102b6bc5d5085e2082b6ac11f2cf9464e231846123255b4eb42967cada3095cb66c70b297d5b26ad88efcad5b0d9c3ac55b1857259bcad890571b3e5b24b5696ccad9f40246eb8fd8ad9b5aa473756cb90ca4a4ab64d6ad20155b1e213958cad6f161cb5b56bd880a4d12269cd7d1af2134c7f1558b84ae562ab56d0572a5e5b1cb5696bcad8f5af482b9051299a40d292dd25b20695af6b5e8e6cad4f021cb5356c5870a1cdc3b9485d889a2174a3456bd9cfa415cb5e952fa9a654bc22356c390ca49e47388e7f1cf25b0612b870b2d7f17542fe56bd90d64a7c43292791ce25aee12b958b088208bc13396b30bf65ae62c396b4ad6f08bcb5ac02d04be084ab59c5d326894d8e12b870b02b24d8aad8d5b10572390c7818f2b00465aae212958cad53008cac655b1acde5aa478195b12d565ac601196af88525632b56d37f10c95aae7aa8425007651eab54c2b91c7d56c614082b901a210f4b3780bb0066035471f8efb28f751ec04042b9857256c433d82d9004e0304023825f0136027c1ff8401260a007409680dcad17196456855b199fe0ae29a9c43d0d861b1414095b0857303d415c40d381a65a2a8e6c5a90b1a17541db91cd1146212c144935285730ae477e56a7899a54e215cc0f505714aae948860081eb03d4b5480470182009c08d811304fa5a9a07ac0470182009c03b8241047e5aa413e92ab04be027c1ff840101ea4c12b54d1ff08164d12b53c27925570b6c12f92aa81af035c00e56a5854a0852b51c425084e4382b4dc02701825a6ab50c5a10e5e16343858a50a5574aac04f569f885210948a1569d888e4b6c14a569b883a2faab4cc5c716155a5e58585c11605211e0238846a73b090411f82da85730ae4781434387021c141a144ed81d60b6a220c25708810ae615c8f2b084a59bc9ce8267050213b479a539d8b1a011cb4b8f35087a45bc97f85e911be4e74978825310ca168c7939279108a192c32886010766197c3bc87430e16117c3c28bc10a363cbab4bc5a9273b109446f958d10c600049ce569580e212fa98ac5a919250ae615c8ef289db17542d4862d116a13b2961c0bb080e102c21d801d04a202dc09bc0f1026d13b64358d62857359bc15c8efb084a237cac688630002213c99b82811e090ae62c680472cde0ae498a916f0846102c223958d10ca218c0009279109e13b499b8f048dbf05ecb4844ed9eaa56cca2442b98b1a59bc27685590abe1b7c21288df2b1a2194431800124f22114427933707660f3c1e885a70572094c97f8f048573113435f858d235a18042ec8699286251a415c885c8dbf05d47a8819d1e221b7c696c2571e711b7e36f886501aa111a36fd2790fca21148d68d9907f6174c00292c3025513b62c6966f074a112c432886324f22114427885f1b320ecc00080031df6109499b83cf07a21afc22685a30b4e5a548d685f91042094c34c86df09da51a443787b725fe34b2b4ac3fb0ba609447828175087a19443998e1b0a6a067478056938a821e8ab48c14b25f15a3e1b883630f4559beb37968d87ca0f6c6fc4b5584ae2d52678c43b033a33c40a2566b87ca59aab45d2f302555a062669680acdf59bc1f28d72ad13153424f8548a97f1754a5f5687acf21802b42c41d2d0705941855681829a13eaadec41d2b790a1614281a322dd59fe1c2855b039159f626b841d0ad210ec016825f0616027cb3d94b90a9258042458e1b01ba03942078249015e0072b3dc25f01624d1412485ed1781025e271819d08760a0405f80bd002e006409f8097263959e6b3b829aa55f561c38592aeacef49e44044dd7810e375ab37d66f07fe0f94b35966d2ceb0304b39c02717d559c61b28396826f0dac09b81a8acdf0f5c1f2966b2b0659b61ed83e91d7159ae1ed8f4cab07011c06080272b0559a61c2829aab0b56146b5488582b21554ac3888525f1599e0aa8ff2accb011c01492a8acc710241ff851f094e1472b30c20d0039597e0098212a35346a4048546d809a51b2b2ec3ef1211596e20184110c3d560620d861b2b021882b2cc155202d595e7fa815b1fd959560a78e6aa4ab024492a83b4aca310a4213915cac7710a42128ec0a8ff51fc223562d88521094858559b8a7e150425f50c78aa2157486353f788364fdaa52c41b0c32104428b53ef87fe58ea9eec42f2a21496e2128dd9807651ea6ebc4d1103d37162148425227136fe26684c920fd36be268817b024d36a615482a70285367e214952e9b3715642b1915e9ac70f642234d5d87b2358269bc5e30c31003e130800e869305d43998534801f003c1a48d3699bb090403b43499ae20d242c38cdd1ab93566359928489cf139c9ee4cdd87ca00941db884d23964984433808d29a6) (q (ReplayFast.packedGroup 6 0x51b2b8bd1cb07755c5621484271ed9142e2858620a42348440a7815b1fc5560601287c3108a022c1db83b5028e5602a1ec41b287929d60b58a74add315d439187a4aa2b5ba4a8a565982ae5962b89c8b50c55366e2af8d9aae2315848a4570f9fe205247ef570d82ae40eab85c40907fe4b84983851cadcf5b9c73657099932324c2e08bc2acab5954738570787060d1ab82d473028545d60bc91752b115c0e1db83b52b03161c22f9580a9f71094a7d5701803a089c16d56f18836186cb2d96f10a395bfe80d815b208d5bf695a8d90969b0cc45a651f585da00d492c80a9043647d28d4c02502b646a4b7c56fb8fc2041ab7cc70726815bde0bd8f8c9a8f35146a3868aadeb104428f51f581c20d6c8fa43459726178c184861f041e1bec1558344ade71c1c28056f1828e5772b29d653076d5bbe0c19466833f067c46a56ed86ce1932b33d66720295bae21d819d01715ba693e94aaadcf055473852e9854a4ba2b72c56f27195b8e473873eadc31ccc40687670ed22be23e6c4370f9959b61f2966cadbf0fa41ed8ec2adbb0a9c12856db82b6053c83e56d98aae110a923d1fb248d5b5621a881eada7482410a52aba5561f2207ac0f50f915b3e8d384fead9b2d5c3b68b72ad9317542fc504b82b6412ab63c3fb09f15b0e3828b0cad5f12340ca85469e134b7c7849422ad571b0436187a6ad4310aca3f569f8df61ea2b1bc0252c6d5a0e2738144aa1f543c22353178f86211498b523b88ee48ea405c1570e06202ab3dc0250a2e147422f814724a9414e35d86bd0c5508de1289053046d59be214947eac7708849435061808e031408a940c962b00942c68b14806f418401b9004ac4346bc73b56058baa46b23dcc23b0f7156c69008104aabb0964aabc58d07b64412a4ac3ad00394cee2b79494806f00dc99d552f87b644c2a2fc25928bd00de01b825920c2517eaab88dca813176c267881ea7bf08a42da533d89ba051299dd03f20c30f94830530188a21242977c73f2aba15928dad1b52af92b662148ad88bdb17b412552e985e60b6a830c03720c2402c9748025242a5abc87252e9972e237292dc0252b19485601296aaa0c300dcb0d90612069433e01293e71ac2161c43293df0425418601b80251ac221943e1808d20bf095480d505d8ac6112a826c2a725e13b5682f808c9d57552c0464e8782c607da6ebc029247d064e755933a806f375c016803681eb4a44a24403781ea00dc6eb819326763f8207acdd7005a3b5404380371bae3a1c0c983a5202a03d4266870b04be517c82640f5a02a4ba48a690e71c26175412b80f5242a3b12826d005207a410412b8433297d3b5682b8dd69d0f064c81f4e058876066405f4dd79dfa064e1f2819295b317543164193806e064c702802d15b23a1ca04802301860e9499d92e91daa148c2138dd7209a1754a6796cf10c54136264855120c2433c385815309fa469c43494ce9baf0e94878905d0baa375c42183b70b0e097cb5a809f042e0bd420282b30cde364276acad91daa402256cc02d1d0e502401196c72a5e41344328ad924f24064b60904ea09b5ac48264ad990ce489c435929f018606642b894a32c9a517c019826704a62b649808296a09b4ba48ae8ed584be517a743d00b005a3a1a755c0110026030c0c781612c413a1e743842724b6111a743d4090046413406181990ae2528cb26945f2d3e00cc1338253088e322c433837503f6489c9774e358af64cf2702c0370326381473780371c6a064a718d0df0b5243c2702ce3120ae381471a963b1d0d381673e8e0501e938c62128e311c6a5024743c02d074a4cec974825f28be3a1c73c96c3299d3a1e7558ed51d0e3b3c12b95b0a8bf030c04f83ff267606642b8945eab63021c26696cca8bf027c20184050a92093c37a8d90a813030c21e94fd21060a0405e818f25e2386cb02537f8d8e1b0c2a34e358186009c99d8e348f77095c3dd4e35804e03d412f8677013e10146c84e319c6a030c1d78e3107de415c71dc65915c138c69bf8659008e030c08b802700ee4dfc8dd920501ea1b0c71c8e310b5215446588ccb0af61cdc71d4ed78b52295a769c0c3281138d606183af28be196471a8ed307de3b5ca5185a9009e16d46494e35a81e38d407a545f81864dfc7699409850259329bfc0c32811064e1f281931de917362d485cca56f15742254c3d8e16054c27e419383263c0cb548429084a3d545cb8c3ca4bb10ec95b51cd8efa47826ccc18f0e61064e0c98e3e909357f415986af0a350456014811519b9064e0c98f0301aa212267ed3310c01212601b811719fa33fc4244cfd875e19d434186872cca3434b508d209093011c062802900ee090411f822f252a503497d80b7080e21242a7844310d61ebc2c685cd1df621662d48f0490970d8c1cc484983ea07ec0b8836301ae0b6a149c6c10985064e01b8f0301aa011c0628117005201dc1208819052600040018cff19fa3bec0c9940d02c63c1477884d110b10a4e77b8257008e03144248293054e34548e68e831a5d212668b91cd254234c2149c047018a045c0148077048208fc1178577252a02dc0fd826706ea0a4c40488451b312066a078f00857318c429883cc832700a406280470aee045c0fa8077032e064c9ce4037acde0ae4ad880372d911eee3858600806f401401b8ff28697) (ReplayFast.packedGroup 6 0xa040ce9310af0f0f9480a5785804a0f64755578387da38a2bc0c0c107ed5dfeadd94d0aefb00dcbbdc0c123a145d6432917510c55b2e3e196caaef31074bbbc16706155dd61339344827310f409c5773adfa1882bb8d44924f749ec8e7576f870a407aa99c5d52a655db62058618aed7165c9d24139a54217a41408019082602f409c92f0a8c710dca3151b98c6e46e26ecc3dd1bb15da601583ed00f15d9e215958d0002537abb2c7030e16407a99ad53f266a5d8e2d485d5085e18b2bb0c63b06e21d52bafc36306de07eabadd1db2eb25d6abaec36f050d5d663b39758aeb71d7c63757598eda3342babc36f2c895d563b08c62ae971d7c3b28c64ae6f0bec4255717804a5c5c0485419883e5062a11c03500b247d4a1151c581864712986c723261913ee2a884c909f6469c434959ca8330584a0c5649892212fab15c587298d50ee26b84752875583621c86510c961d2432f55b984de0a5aa62c037019551ee0b9935aa2eb1f948c29174a8e70f5cb0653cd833a1522965d2cb1c0d4e3e2af95b910ca3e2c93c936295ab1cb41ce8ad490170964ae087c90f8e4a448d3937507f6202a9afd17d2b814d3e0108090a623011cb2452d782f2519a2ffc08f0f921f1c94891a726be17fa5a7c2af02ba1fa440b4b4b8f3249025a4c1b71911073617182b0821f043c0e68b4f16920c6c5a54b4f865a0c845a74f279e4e3b7c1378f3ca3a71d7c56a504dadc22bf2096c5df0b0903c6078812d271d38de01d84251c670f9ca3d4e0787521054a6c4dffa33a52742254df381760dbc05c46e58dca0c3229dc53b0a6e104a6f6c59d0062084a6d9c02904260bd49ce92b101ad369620d872319e9368622c80f301b936762fe8de29b2f5314b154d8d88be152a66fc4e3054e0aa466f4d8588724d3a6c1c3e729a652749b74d5b82c65cda6a8c08d0f8621949e64d458bba106ca6c4d3fa8c2349616582c9057e0b346c24cdf83220512546c267209917f6a308d8328c217f401b8a8d2e7a377caad85fd151a357ca3080372e7a59942068da11a4a09640479529028e36a46c64a8d9abe349412c8a8d10ca1f0c96f8cde951b357c692825928c217f401b8d3f08963584223929d0a9e109c5468da519d637fc94992d71bf61bec26b84750a2d34fe46f83eb19d534f62e994f8951b51842fe8037151a35846ef4d2f8cb22aa2692c5fd1bda518401b8d0f2e7a37b46928d2f19aa533468a4d258bfa34061538e828bfb37b46af82a71a02099c2fe8cf704de4bc469745fda8c2357c2fe8d3f1aa2096469288650f86023ca94814728e634f2692c5fd1a7e35140408d2519b517f6680826728c2357c153826f1ab6096497896dd1b66174c20284110bfa0234a9480011b2e36722fec42b01061f243e1929110ca17f4adc84490df638cc2a7851d0a2e051c23a8df32362381a6adc2a725e238da681c86510c61f0c8c291d29a03356c6af974904a6340469c842b1a06474c05687c90f864a7c43282971a1b06ec2244d038f9e1f548c287c3253e218c047829703821122680cd5f2e92094c6f68d0319ee10ac68095c706fe3432680ccf702f234028b7c43d262245baa95c5b30ca14c4698880bcaa3300943d6808d028e54aaa30c2a71725229e453808ea6570a9ca8c4df1884a46c26f6d51b28c24cac6af97551b4237c46ef84252e96350c6f680410152372c3ea929f08820a9c133826f25e237caba5cda1004e0b2415f804701824aa41cb8dcb06fe241ab9cc37f13395186016946125525ce412f974aae73357c16482bf072e4cac8e897571b4237c46e5837f04ae5ce2babd1d12eab00dcba9c25f2e9151861539460aea30dfc4a6574f813e5d3620280e4ae970a9cba5574985960b241538249049e17a414357418476465a559cab315760c9456a532b85925d0416582a72e9217a4ba68047050e4caaba6c25f2e820a9c8e0974b849202bc0675749854e0392a3cd4790881546e153951aae8f033c1fb574586620c7c6134e2d805e09947165743a30a218c46f4d4b87f613fa692c4251ac256e46928d4aae830ea401792a8a67b00841f5947ea30f461ca854d97885651cc0a3808f0f821f0c8c28865015250b40ba933d2b72365a99ec2a705524cf2a3bc8632b2934961ec92c71a8534060ba82a7055233dc6808183028a138c692547385920b3415382a9027a51cc6d4532da8ee1f02716c2a50b3a085a6f6c2a7055205d40bc81831b1a4cb46f64d97854e0aa46cb932d1c595cfe13392f099e3138c678573d808e5c8ab9dc69b1e195ce612f8aa2ae6f13746d45735812a05cab99c009001a54e2b98c58708be0f1a280c1590a015cbe36484beae5b1acc345572bad4e218aa2cd261011d0d2e1a59605000251644525729a376569c10957278dde1caab89d71310a95c9622f956ca73f4e7cb03484985ee2122a5dc40b0ad2122ca5d5717ae2e1f12a44c4e3033a5222b83c0db2855530620a92c1006250442c385970bf241d4a6054af8aea1c8c20d94a5295e1862b03c03b2c0d511621d9444ac2300ec2179610ad931c14b83534b8e065b22280c70b0a010df61be934aa47f00ac1f6923eae470ea401592a8ae4300ac1f69720a66f3584a469336ae43511c03c45cd87be1732b8fc6810e515c769989448ae37099c8ff4d859b0a360c16d571987ca0f6c897546d8876))))) (q (q (q (ReplayFast.packedGroup 6 0x3f3e104806703e20e743ce879b03fe12d45e84f09828e20cc784825080cf550c94e836525861ff402b82f705661aa408e80290ce657f4033807100be12ec708814726b62f4c00e8407081a1522033c2f7023a00a40a3884900ce4d6c992809d17ad019e17b811d0052051c15986a90ce657f47e7809d0802100c0a08bd32422019ca414fcf828e4cbc7e75543828e4a741b292c300ae07b4aa1932fa65e0502aa1c14710922f5c54ac02d2e9d0bf60a382fd1529501e80a81531fc14c961ff84030a912fce5f99018a53b0bdc94e52c385ee0d8c94ed2e90cda0aca908c2f7003a00a408e51bd83ae0d940d450fd86c6089c9744bd385ee2f4a879c76b16e9330617b8cc09f9f051c4248bd69e4f1004206851897af48445eb8ef69e131014b7a42b78a620ada6e4c6c10d861e7a6b6cd6d1c4a406a6b6c7070e0a448a697c6a905652f561d485a096a32d8c5a8832916712d865b097090b7e172c5ea4cc796e6550c5974b5d96ba16fc2e58b2c96bb2ca42e08b5c97b30ea45b8c6070b411ff6361836725d108f6177823d0ffa1b3a5b0d709198e170c5ec413d827a0692598cb611662170c5b84cc183c6047259ecb3d14bd2f5e9088ef102a63bfa5e7cb290b8e2d825dfcbcf177d2f4e159867301b92f3e5e785bb0b9217145eb4bcf979e16fc2e18bd2979f2f3c2e58cc097072dc42de8b30827b5c1409e4b3d8b8e264259dc4f709ea287a210c04f25850d060108f0885fb13dc27a8ae880af0bdc1b08057072d04ee12d870b0bfd015e0f181d703da07c417b8361061257f41ba82ab05662124915866d0cde1acc97494f50136015c12981ff04c2091417e813b080604fc00b822d0b4610841d7854b07ae2cec1a09015253a218c4278f7b0a42404a1a0c3d70682056c7c1903b2a9e218c427852120610d061a09325011d2cee1eb82fd16762cf25a0ca9514fa13c453d4b3d8b46405476f842b088e218c42785211e7110860f181f11092108259dceff1e061c2c54aca8515da13cc57d44d5ad322bfa17ec04f016d04eeafe82f7056619bc3368673054a23141b08057048a07fca7a92e90d5219c408b836103e207b40eb81e305fa04ec2d793551ad904ee1168017027e138c6b6405783da078c1b082f7056619bc04d866d25d253d435986a90ce607c442481d72bfa0a9417e84d5002e006cb2f91bd027636cc110824b263e10142f488c51a5e102c0f681d7016e07c40d8805716764a342a484a30f0e2b84b3694070f9b43f412b82591e6d015e2918491097632ac1eb80571ffe406c12c8f391dbe3cf4793933489ab075c0f182f705661acc1b0866d25d219bca7a81ed01361aa4339922b03e221240d895fd01fa0a9409f840308222a5427184d50c42092cbae8267044208a4450827b0426007c24884bb07ae1f346558b3b00ae3ffc80d82591ded015e02b8f0304ae3bd202bc25504b65bfc86c8fa71d46372402b4b3ba0322cec12a825b21e52cee79882571ed51f365c190190f9a2cec0ad8f0096772cf45a084f116751f368ae8ecf0f9a3f3abaec2f3054a1b0c9db8ce325f9088e111801cae4b0884058975c9003209c400543987ae5c9202bc023086a50e404587c5244e1f048c28056af7b0f7c46f948d25c549d693a8542af7717a4b06560988e208dc9d252e589ae059c97252c9805e10749645539aa725e62aa0c04107be5504b045401804a5004a1656cbad9652aabdcd3990c615ede2f182611726187430f859b0b2a5bf437793490d16139420954038046500c96f57b5804e030404f57b38306518abd8c07523a95d3e12f974eaf5f1bc43a957ad8836135c39186650a3a117c0a39066af57088414357a9a6b2231434597a78d6a085a8d1c43d23455e96391851a81eb03d40475407a19a434486c8f2921b6096ca0354b3880a52cabd1c5e304995e8637b8d90aeb713340439610987730ec18c8c64ad9f5b3c455575981d614fc0d4546f806a008ca37560b885645d4b054c2b884a30aaa7dd467293a53eab0ec71d0c061c94b0e5757832a066c9ce571d8bd2381a97dc18f25f554e6000958ca8ef54e4a3b4359904a0d62aa0d48d2a9d49de0b0830aa3635c74aca45e58bca381a619c42b1857020c8d84c2388ee51325f4c5e31b212f9603f807b0096511a19ccbe917ca0cfc19c8c3097cb2fa45fb833d17c92fa61998337065e2fa2606d54124dd1c5e11097568e271c4c3318716980b0a9417a82da87231ddc919438d87220ad41c64c018efe5d825c6c2df24ee32525c5cc33185614c45c64b8586760ca46114237862a08da5c1cb8318022e142988c0c970730145c18525171530162938529180930a618d8335065a30a28edd75b23b65d64638579fa96a5274a16579d805e098ca0a979ba382059c0675799a85a52746b555538832476606091d890ab554c42a579782ae405abadc7332eb55d2e3b3974aae770c94b9d4b4985d22d221a5c3db069553de0e89670a18f157c86341f9869a07e28b3c43722cd2d2e2b694f68dcb0bfc5a541cd8d4207321acc3590dc9540e07595029b5717f46d54c8b8bde322a9b5c43926d55e563788412af27099c97e57918e86191abc7c4e3033a4c2aa7bc4d729ed5e362939018a7cb01043a484390c9a191c13385a327c95e2e21a8085230a207c006942caa6b524c3e487c308be4a444329534af13) (q (ReplayFast.packedGroup 6 0x498e133826323bd49161f2961aa433161c9e4403d84de22944579291007a22341bb886b22ce0a5c3b49594a35f548405c4cc3998646ba908c0852da9480e016809ca4030a741a8918f1b8145ee27881b90ec220ba288c4f5067a1c42281c5110a05457e178868f2bcd21e634982b710f21b3a5e2c2eb0d2606dc5e29201055d37ee3b88dfaa1e70bfc920505986ce2f7a02fc05f01a13c360e084f5248a53a26fdc2eb0382538c5f14dd186de4e22276c36f09d9370634d94ee9b7311342354d59839a4804ab942238056088c95e46698cc619a42344d4381c6042a5c7c1e92e6923b6298835f056e57ac43f88ec82070ba43ed883b22f6040a0f0c6a92bb103a60f0955f040203a207cc0f9171d350607480569a7303840dc95729a5f038c0844cef81c61134243920302111c4634c82af102e1ed443a88e308d219a43884cebaf5e48cc30f4cdb87d6534a626c4292a61312ea0b841d0b3a4eeca4f85152c31303622f962a97a718943ae87372466327466585bf0b86333c36b8bdc977352341e648618baa10dc4304bb388be4a225d0c2a70552138caa64b838e9241625a0c4ad094e1ea2546ca8d04a64cac5468253168219625bec02125712dee21d856d03324c62454cbb911521d8c3b6876f19792de601087b896e709bc21b937a96bb0f9c962403d88521754452888d20a622bc1bb918504de459c8ce80ad052e56fc1a997330a5e00f4371958e96872e4c01b4a8d951a518432c4a8d951a2d0c052975296b7247c5a8c76712352d0e6808d38951b340469c8d0116b62d445ae8b73151a37dc1528041086246249bd87cf0faa08bc5a187c324f24a7c69282970052085404790150b0e0cdc3004b7396a234045ae8b73085634fc153925b11be4bc41338ddf258e5c8c6fd80331ba223640ad93c496e70a9cb9f8d0296bb346c67b8a8d29a234525a8cd01054e2d4468d8cd519ee5cfc83b4b519a7e2d6c5a88a8d236e33ba5a8cd0116b60afc165824316a2336c54694d119d52d461f5926b004200e43e4947f16a24a44a6a4b5b9a020a9c6e08d411b725cfca684b518b0e16346a180312d492d0e152822f005248641074b419a025d22594c5bf149d2b1e010947e95732ae418c8ac696034cc422441018f920eec948845f0202180257ec54106e603dc3ab868109212bee1ad80e110352a1657c8afb0ebe2bf20ebc1d715092bb6025807a8777009493183ba95d30eac1d484010a3a11f2564cb6921e62dca562c6f926912afe5b98b2f0b962d7a54ec363073d0d561aa830c952f0d9c3c1839e95271bcc8cf4a7b805229ea545c3e72ca52a2601b80cc95070d941b18a8694ff00dc86c422794fe089c1244a7fab5e093a53ec6c5177d29ee11f82128ffb009c94b405f819a017c05f42fdae1a3fca126c2fd1681075e53e876b1505019e200840f0c41019622a847c80af015c032806704422d72033d22b05ee34bc17b8065059e0e5c0f68057049a1ff456382f700ca0b3c1cb81ed00ae2b1403382f700ca0b3c1cb81ed00ae075c54b482f8db614a41af92ee83af0bdc03282cf072e07b40f88057157e015c17b8065059e0e641cb81b103da075c27b8a8b0eba29ec46888990aca14a417b8065059e0e641cb81ed00ae2b243c38ac28ffb093417b8065059e0e5c03383990eba075c0f6882f09ee1a6419586e10ffa238446d88cb104a0c3c53f82f700ca0b3c1cb81d703da2a4a187c357061d29fe53d8be3056a49bc0908a88905f0bdc03282cf072e07b454e82f700ca0b3c1cb81ed05661acc58085c71621093617b8065059e0e5c0f695fd15da0bdc03282cf072e07c4afe81ed15d2019c17b8065059e0e643ae839703ae015cafe84f5049a2e84626835702420cac370926f105e238c159868d0ff9093603384f505ee019416783990eba0e5c0eb80572bfa1a3c12682ef0b8e29fc3fe88e111961b3a53fd5fd05ee2de462548978a520d7caf547fd86563c32126cb7d17660d5c090832b0dc23034786411d912e1592033c2f71a5e356417b8065059e0e5c0f181ed14fd019617b8d2f00ce09345e9811d0ffa01945ad406d96522d445a18b3905123ffa032d1d500da019403a820516d62db42e2895d00392db64ab801c96d7253c00e4b5b849a04743fe80671ab24fd45ad8a7f00e22dea596cb2b17062db2595cb6b165616e45964b6b8b82171c5b54cc1880e56da5bdc1ed01a12de635982b2950f011c05b48498d261a645bc47fd83c605a208ec7fd083a04740f1928519821acc014932e823b1ff408e81f1109129ee1778be28ffb58f4033929d06ca1ff4908839d03c607b4afe8a7b073a078c0f681f105ee0acc01686a9013a4c9453e8a8509e22a1c3b5876116f52a1e543915e96bb07fc1244b3196ba2cc29fad5430b924fd2aa1cb6d0b962caa908c24d054a4a7416992ad02da047602b974d05ee047415986b30d5219c40169211013a01c47e7424da53a0d9402b95fd049a10142088141028a078cb1e928500260e74359943502e64cbe90896b4a58715542a89090a42307fcaaf809e9f9f16cc5df4f0989ba145a543ca7d14e214a45434bcfa142156488b48e591ca57825adcbcf16b50936961805704a1019e94e83652586015c0a3932f00ce07c41ce8795028e4b0c02b95fd17a63c24126840f080a3f3c05180112421093602b92c3049a) (ReplayFast.packedGroup 6 0x1bb49bc4c7f859e1d2c2d84c7b845616ca5b9c25916e609bc00091b498bf00ac1f68be4989349e47c5855d0e065b1c9ba44ed8c1e1e2c3964301860213b261bc6e90d461ddc3944c278a4a239c8f195eb0576559a610c2fb24e12ff63c98bc785e6212a5ced1fd2fa12d961b181ed26852beeb2b8ef294331bbc3974a17863a0cbc61348e38d4a1682447c9c10eda26fa438c68f29ca1b3c15d921c85ef0904014807f05ee083a41cc8392f2e5d0c79d4839acae3c7206bc04901ad1c561d58a032b3e58aa372c4e308764f32369c36506c602f2334c0e106a2206a2c0c44d1a5e21c423544878d1e1dac367433d85c61a6c19e9206890b1e3c879410d821a1b9464e423581c655ca086c6a9186e1a9c63d86a3194219bc36886d3090a2c7c11a8c5f021a0c9419e8c4916ca0d845e0839b173a06c464f8d58846b1aa461b8485163e0b8c3538c7b0da20a743528c910d46328411a833129e2204440b87b523c621d4243849d190e13c43b78710890b1a9c63d8485173a1a8c65084b7190e13c42528c7f0d1a327c70144858da21214b018c5e890b1a9c63d84850d4632843548c370d1a0b7ca774485894a31fc22686a3194212dc64384f10d1a205c3da887511c6119436886a519221aa461b86a31942580c62f833110721634389410d97fa30843548c37053a1a946488ca10d322c7c17182af1022205c3da91e30f6621d44718485090e127464384f1021a19a42c68714890f2c7c34c845f142e286463f84bd0d7e113407188c3090e51a42a78581085a13244478534890b1aa461b82e3053a19c4be08d39192e321c24e8c7f0d7e2bec10c85b2846b482461b82e3053a327c1a881b720f231ec35384a9092e1b5c6438c7f178e1afc293848519420cc43b78b49107e20f411a881c890b1214197831916ca312428a9726a0f348246ac8c36993f03840738b1f094a31fa5fed209186e1b041b182ff21e619d433886a70d4a31ec5fe8bc704420e7c16d94a70362037c6ac8b1e97fb32442de8c9d0b6e325a41cc305096e47bc643876f1941199e0e98663816203322c1c61520f103a62c18bfd01d230dc64f81ff2faa2f1a2c1c583193e03a461b8c5f190e1dc4331963d0f46407a331c3352c7a32822c1cc9f01d230dc2c188d3241a317c643877105d6198c5e3866710722ff414797d722d22e7241cc663178e327c07497d5186d199e3318bc7190e317c58f81c3193e03a461b858311a648343b882eb07160e341a7834d051e5f346104663990e317c58f81c3193e03a461b858311a64834152877105d60bd40ff8bfd0cc60e2c5a4834f173a308438b84c28cc70cd49988ca08b07317c643877105d62f8c63d97dd163e070c36786911922160c1028bc68b070bac367869119221a3c65086670cc61ad415286b90b82327464b86c52372160c610834f051a5584104838f01c62ff441c8c7f104a11448bb97d90d155f7662f82eb190e1dc45f195fd18f503a664f8c8718be1dc4ab78c9f18be321c074869505d65f72befc09501995f763d888c881d31dc41758a1b065a0cbc198831917fa2d946508c49048a1bbca918c21173a55bc46488d323f648348b4828d15ce2f1c64e860f01d22c7c0e68c7b23bb14548ee57d7866a5f5c65057db81c63562becc6ef18915f5e18d83331892548c5b257d58412171c64857d383c64d0aac1c2fb072d06960b5958303495f461a78388af9f0bcc1cb57cd989209145fe57cb8d4a1b92be4c3ed25794e1e9c3808eaf8f5f043ec9506af8b1a9c87957c38d7e0af443f8488ab1f0484ac75433a86602fa976c12125d95f0635e821f15f546560f69194af7f232cab752ed81c2563a70cc3670f0e49941ce81db25da386432e57ad97ae2cb2bb5c7870cbd4bb637a91f91c361d5497684e300364a2c308865eaebb0bcc1cc5753a4da59c2ba7c64704521932ba6c4170b3a1872623cc5919360c7c623574382b23bda9b0d45326c15cee20b83c2a92b52542d95175885645d422456f38ac25bca8dec0eb237951469b7826f086e5142ae7c2030495306e1bf81552b9d2fd65fa8c1aa4e712f493984c285271b1c1495723a7b600da9c0c55d16024e02276c22109d95c4e26d95050a3d467665a8cb70eda318265fd5172af900368c285d5103e00348ce4cbd8e6e10cc633c5a92e26581a60ec86504a6560260cccbd197e1db46334b4f89e62d3a5fbc76b09e25cea5facc1917ee1d7c5fa4c198ece1d8c60c4c1b983a2fe43b68c1aa65f097c99796b4ae1b0d841b192f0ae130bcc17d8214ae0b103cb7ac36106c60942b6ac25328fd5a962c39638ad3358d4b2fc001266d58ae9078216abcf1c6438f9348abc30fec2fc51df84c60a048ef533984c6107c2f18621005a4ce4b5a55d9884a0f84a4c5307aa0a4c1aadbc2cf0582090aad7c0ef0921563e1ab926f03121fbe3f7882caa9f0d940d6554d869e53922c0c6970dba1604335554384b2512445288af230a49848ce80012af94cde1ef93369cbf10ac1f38e5eaa435bf430f54e3ae86519aa6ac5e3083e104aa4fc6e1061d525e11d9496a7eb0c5407253c9806e033a9d3c26f29a14e2683a9434a6f3115cacf534184aa3fb299cc21705ea4cc635782b2a65f4e9c10b52ef8ad65eb294ecf8b26814a5e8b5976b2ad9362e2f18417172616746c5528584764de2221d3390885))) (q (ReplayFast.packedGroup 6 0x537a46cc2a107521c5485390b3084a358c431918511b23e7c6c4977b1d313626150871521660ea471b90a691b3010493188d88e2b31f46b8865f002a50547348e5f05420e7480f837f120e025475b8907012a1bec15085fd081e00540b68d89049e0c5438a4e699cbe0a841ce901f06fe241c2078e69012a0594b7e8eb7933a10946b18863109e0f6420784011406188419d8587138e58e49048205000228044c185c107a139a600a94149cbf0a846b8839d203e0dfc48385fd081a10042038e0b1cbe5874a0b8a03081e100404a899d0c420cec4e39345241208148f98a01130617044fe4e5f9c160a841ce901f06fe241c6b885fd081e44ec2af8159129a0254072934504ce397c18a907b0cba57a48ef8fc29cbf103c20080150756567c38a86fb2c3135c66b882a11cbe3e7c63c8a110752246406083ee9cbf0a841d490a72166109463c840f080e358c431918527f6473c8654e338abe45d26b8c2a1203e0e741bf89fe98f30a841d490b307b2429a150cc7918fa0a847198d711cbe030c0638fcd1f8638dc7344e5f98f231f41508e331ae23d847ab8eef018a38dc72a4e33adbe031c7b083d91ead35c663c83a91ae2031c1f78e330cbe2842719cc7904ca505c4cf816103ce407c4f9831b066a277ca758a149ae3403c150840f080e3d847ab945d11be53447b9886304ce4fec98f865e986b008c72f83b70b7a365a619c041085638ca150d0431ae230d463e840d080230cc75b814708be407c150904a9d6f0f6421880252a1d35c661a9133085631f401283e518fe51fa61acc7d1ae23f34b918c349ae331f463c8c7f155a1f0c4328d71018a5c8cb6f94d32f0a451a6b8c8df1f8534d6010974099d308bc07e807699330ea464f4c79875231e464c8c9faaa2597264cd04300322464546865f0cba474408a8d351eae5034b128eee98fb0ea48164c799232197c63f826111fd30d632e83ad0b5e44cc76b915a97371aac2d04afb804a09549c2808c957f25344ee832b14052a2e21d935c913b038c178922d0d9d2136162926888f7135c1d4847b08e64d82421c6732e3d20e644e81048fa710b4020818301521f4c97c47bfab96188a302c02307ce57ea29ed39d1fa50aa615480db2b3d140e16182b32b4513961dc81731501108e0ad90108453109cb6c420d9df24934812420789ca181c01682070a0608a41068423109a00a400a80130b2a167430986ab0e561a0ca8286ef0a7a5a0caa88bd702e22d7a211c5730f1a05cc55f83b995f620e41c8c15502b23bfa106c7bf0452153c2818391041a00a400f859d0c0e161c1dc842307d62b844218a8b0c09210e30382290b0e167400f802d00520ee421183eb15c215ec06846058afa06c40ee81f303de40b461a8c9d1736316458e86050ece3262302c4a9093a31e463e80e71ab1108e73983e5193d0ee6114854f0a0600a400f859d0b0e0ee47678eb1084e0f9467443b98a06167481282290a9e007c2c38a8a84531efc014859d0bde34fc21183b90c0a08a400f8587108639cc64fc3b72396219ca678e7a908717bc3df8d3f08461814114859d0c0e210c1f590270aa23202426c6c5193d210e1f585ef1a7e181400f8587076e472c43394cf010240ca302c3910c0a181c75b907888471efc00f859d0b0e108c1f5884320560edc8e5886711be40da421d4cd2c6a4082211c7bf0052007c2ce85871cfe58d473942298f7e140c014801f0b3a181c11485870772569c21191392c6a4432211cc930b524122114c7bf0a060e44014801f0b2a167430286070b0e108c2d98229263d108e3238423077258e481247bf8a060e44014801f0b3a181430385870f7e213442186470c92108c21e82672aa23f1488b8ec5076e497c92c48438f7e140c014801f0b3a161c2d18e0f222e3b1475b83e9076e4524421884f225610b4abf484d8f7e140c014801f0b3a161c88b8ec5229a44acaa88f3a8f7f16748118029005a007c2c38e771dfa0fa41db8843109a461442792610f7e52b46b890412c0e40ba6b8c0291cee0e4400f86050c0e35c46bad74f2452191a6b8cd751ae2108c21e94231f0141e621c86469e774e7c1db4eb78d8a00542ca86050c264d9420995051d67137cacf4bd389c2567a281c50309ca00a4016859d0c0e2f4a64bc5c318212f4eaa8850781962b82281c4e5002a1814309861517a6104c281932b0a0e16543558c9720ea380e36084ba97a7181c272871d040e165430a843d2b4e4cac5e9923b193f1b045b04bd3887a569c2ce860709ca00a4aa8843b08121c743918207005a004c30986ab16c21b04acf845d093a14646408147193e2f4c7ab93151ee52f4e5e98f51262a3db25e9cbd30aae3d7a64fc0290d5657747018c9f1d6e4454479911e9c07446475988f3221d327e5e98557223931fe80f8255201d1d6e3b28cb087230e44272c0290b3a0fba1c8c6152656184c27286e90d86081c2ca86050d56181c1c8959e89cb1ba42ca86050c26185435584e50ea21d249958c9e89cb181430982070b2a1aac30384e516c21ddc8f782c123c1139636180150cfa4d94549841287231ba4272839124661d6c63f8b6089cb00b400a8e030e461ddc5b08641082613940b88f1d97ae2afa701c6e9193e0b3c16085b323de2d8269ccbdf19430b3c2d99236993f536c00a86c30eaa2a4ca6b4c978d8e) (q (ReplayFast.packedGroup 6 0x5a261b196ecacbb103c125562b81c23562b0ec95f12ba1dac4aa48138a7e47e2106c20d0aee204a660c3ad19814cfe82589128aff0eb48e385b305c2197c52b840f2c3a5cdc2bf933eac3b164444f8a4d0d4a43cab01c995142a172452855dd935229342fb8a64967b2cf452655a385c2197a64fd3ad193d559eab395a314921d7c52355a38eca1dac536556794d229ac3b08a44a5db25bc4aa89e525da24d2ab0c3ad0b6d53bea778a6d0ed2291aa77c76f0ec62922a75c76f0ee229a29fdd3fb14d21dc452354d786324042a56d1e9049d529e535876314d1508e1b991e0a19b0a849fd876d0ec62ebc535508da11a43341c29094a11b0e041c1908ca81b07a448d54018ed627e29fdc76d0ede29125e3c93d0eda24b2365c6ef241d18de207884b073215fe1b0825085c30b842bf8bc70c6e183c30386cb17f9493e507924913092ff61d6801514b2492410946cb8afe18dc303860f151a0b842078401075a005420386cb0b8e2ff436186e91cc258aa660c6350b5d2ff6303860f05423bbc3b38ed7243a2ff4660865c97fb00545fe8216a43b0eb42d991c78586471a777c3ad14ba49244cb4ed7875a3bbc4fe46cb8c0e0a841d68a4b0b5e16cc31a82c3059e294c1cc876713f518de5e3857f05c20a841d683a91dae08bc36585af0b6618d431b86cd26ca0fbc90e85c714a21d7c529521d859e0b0c1508015003229a453587630ec22804522839f03e64eb2366c5c90b96293a31bc40f075a0b842bf8bc71dae1b2c2d786370c16092a365c2a10752296452d86cd0d96172c3b58a0f147a12d41f784a7093624e40298a230b0228c276bcbc70afe0b841508ed714b245d452d898f0ebe1dac17d8a5d147a49c40f989129daf0eb476b85aea3df0eb4525924913193b5e1d692490c6a264c4ca875f132d2f1e1d6801524122f1c924920b04292f1e2bf8015178e183c303923904252f1e90482e113a60a841d48a5b0d362f1c52e8761147a12dc25484b3093a24e45118a0f14620b8c81083e30b012f1e1708a5b0afe103c2008bc713fa5f2c3108e1912252f1e90489d30d360a841d482df0ede0cc451e84b712720abc40b90010f660e1411a849d146115fe17083ad14ae49242d982c3059e47bc59e857f073227fa170c2e11dae17bc69f8bc69daf103c20389751dad2f1e200924e913f487452f45918b7a26422bfca5f06ea17bc15083ab0d921d9c83d8a4d14ce1b0c3748d3f2b3d0b861508015151a2f1c170857f00ce085c91c86af113e4e7c2c885b90ece294c9e6c6c30dd24d222c8cbc705c215fc03392390b214e7e50085b913f5227e17085a3246a19722bfc2e1178e168c150860f0afe16e4528876d0cba48d44fd457f85c22f1c2bf859196524dd448d457fa79a0b840ff860f178e0a841d4857f14a227443b78331147643dc80a84b307be28322bfc2e10dae1a349e681ff0c1e2f1c2f782a1002a006400d85bb0afe164444f87b5273e4dd4259891d0ede574a9cfd39f1392370616f8dc0a79b168c170865d246a07fc5e38a0113f616ec2bf93cca46b5cdc91a8cc0a79b17bc20784070dae1a343538591113e1ed49e691c32e6e19429e6c9c713e627d40e684b912594e7e52885bb1429497e2dc891a953b308417d8a9d0ca12ca692f8b291419497e2dd925ea70b281c2dd8a2085c32f1c1d493850c1e4e7c2de85c10b8629445278a0d241212b44e88a2105c21a6c1f784a10972014c5178581126d4e7e4c685bb0b7226144c984ad130e26542068401075212cc28b898b09e240929c2cbc7002a084a5e3cbc70cb9498e2e085c314252f1e5e3931ea36b13c44aa4bc7a70a182cb2592630c0e0a8431d8bc722ee170453491b514d54e1632e95cb0c0e168c150840f080e4de43289385123e24743af891aa70b0a841d4937526ca55442df824114d229ac3b18761140229140f98a9ca6f318ec98f5375875201cc1f75365942628543af8a1a9beb0ea46f085a91be9223e44789b0a6bb0ea486d85a921a14cae99589aaa2ef45dc4ca532b94d20cd4500504ba09623f298ac3a91e7e16a47a452f9875243dc2d490fea4d30fbc25a8076a4c700543115261897201da92fc5b91425493e20397b69daf0eb42d783a91bc23b5c6fa524d802a1efa916ca5f14ae48762e08990a3df103c20091ef24821a9430c5207857e19d49205175a2ea296a8fec9ab134e17044bf51b98b82283a8dac763140145de4c1876d132545d652c876d13f9451e52d85c31329432e4f98a130eda2852853ca6714be1d9c4ff507b94ca297c3b689fe9be337c4521502d923a07a45234df194ca1dac52f4c7d94ce1d8c532465b83065092150c2a11be242cc32d8c7d1ead37c632d8f07075237c48164c7d98fe31f26f8d07b203e05540418df1208541ee1508ffc98fb403c63e82a1203e0e74b9c4c7d8cb63c1c63e903904a65e148215079a49e0aba825c5c112353e7e00a8019080e02c48d74f73881a101cb4448d991b225bc0e189669e770104a004eefa492260a767c3e522293ade1ef93868cb7196c8214e99938e0c944ee465b8cb6403a734c5bd141d397e0bc94e29ae335c418d831f135935c64ce8329140531e663c899d0642271a63cc31b0632266246cc1b9036e27e238ac26729bd196e15083a91ae21c5485990a718f2236432d80371eee36260208d63ab76) (ReplayFast.packedGroup 6 0xa843b7876d06ea06cc2068401074608d483d93fb211a23d4a53815f0a3e289c27b8699198235e48188d7d22ea0f6c2d390cb2076126c21284d3146a526c36e885c82bf051c15093fb211a529c3b6837503661c9c0af89d70afe15dc25584a72e1e24f486581bd07b23fca0afc2a127f60dd4227833705be57cc40b87e905421db49fd872709d6051c84694a7037a057c2bb856909260cf4b878ff7090628d2393c69f0926275c2558a35127a06f4071833c8dfb12dc03e42e1949a0ec45124235a41206cc17084b32ab208d2170c14711720b8419b8b3b202d08d619b82a10ede282c4e484b705be57cc24e892f102e28240de87b304691a7e1d483ab0d6a11f22bfc14705424fec84694a706ea06cc2068401075a0ea400a83ab0a3e1ad48f489ed0aee15a425584a7127a432c0de8fd7245e048404e8979034e0304b36444f89562f1a170c4a92dbd06ce15083a905c2113c0a381b30e4e1ca445c90290afe418c536457f85421ca42bf83a9089e1a7c3b186fc8aff113c0a381b30e5222e42bf82e105420ea484a8a029b3b53bc5028a030ec227e2394c69f0e4e06cc2bf82e1054200543948d6d2642238c10a4d6dae7227fa394cd6d03661a8c227814705c210341d4801b0e521bbc0a190111fba052c7f74d6d8aee367261bd0111fba053c77c47278afe30dc3938a030366113c0a382e105420ea445c8d6c986f06cc351877ba40e4f32393c727089e051c0d988b905c20ea43bd902891731034200851d0952147a3bdc44f066e0ea47124727889e1a7c1d486fd8e4e276234fd209036514ce532876f148506ce0d9844f0a661a7c0d9877b29ae22e415286af279906ce3bd801b089e051c2068533028615fc17082a1075a0ea45008c3720f6280c55f902919821bf4381876b22ea27e40d9896706e614fc3ab866f0b424e7a61bc57f14021dec61b93cd0d5627ec2e385b91dad1dee2bf877b2b4627fa3bdc2a105c21dec3b3865f14cd1dee22785330d3f27b418e83a9202114ce22782e105420ea48368533211a1a7c45c89d70e4f0cbc8084533854215fc83682e1140227fc502875f14061bbc34f89c70ef61c9c29948b3af9a22ca836c57f05420eb41d591e920da5c9c9fd8a012802280ab93c44f028e0b8420684010d5a1464396506d889e051ca538e1a836727740a3840d08020ea4090830f20da20b428f87e902ba06ccb91c4ab1259529e206801b0286204c09f508da94e1db43b38a6ca05b1b0c3748a8d26911dee150857f089e30dc0a3840107521dec502876513f240442bb8fef02aa0c2c77c4c37951a27fa3bdc6e90d86051c20684010752006c9a486ad0a321dec808813f0646386c4ee48b985420eb41d483ab0ee21d9c45c86ad08fa1434be68a430d861ba4546923a9173367422781470542103420083a90a3240441c1832f063a3fbc4ed89c50ada47e2380c977024227aa34fc6af0dde1ca2227c2e107520a8434f857f089e0eb42d086ab2059113e45c869f089e5c8c61b857f05420eb400a8215249242343b697370ee20eb492485132fa21c02846c69f089e5c8c61b82a1081e10041d497270a261454be68a450dd25f5cbb0908d296e3872b93c69f29af15fc17082a1205b197c83d48b98d3e113cb918c370afe0b8415088b920f6535c8bb902d0eda529c66091752c6216f45275631875a0ea4b18502d85421a7c1708c372e46113c45c902ca9af0b841d482a10d3e30dcb91844f117240a410281ff2e4e1db452785f713551a7e17080150d3e5b4c471c3ad0752238a34fc44f0542103c1d683ab045e5f74bcb8c7d0d3e07fc35494ac8d3f0a84bee844f045e5e5cae5972309d630dca6b876f0d3d5f7622797230542103420083a926421b5c35385170aee423234fc9d51486293434f8dc10a1e127440b8a25146621d4226846491730a8428986af11725f32becca432faf1dc452f57d58b8e262abe8c5b914795f36be68a490ece2912be6c7710ed229aabcbd23913215ce6533876914851c0651d8771149d1ace1b8863b2f5514ce4fd83ad002a08549248532889f0ea4150857f089e280c17090290e0a4042227c44f2e4630dc2bf851313f227fc2bf89fb002a1acc50092392da51ace2bf82a10eca281466085338b7227f2227d72305c20eb41d48b9b0afe0b8415083ad0752113c471907a889f15fc17082a114060ea481487010e0a13ac2068401075a16848eb86b30d4a27d428b89c71402153c3af95f1140a205c66088750ad227f42329019202a16fc227844d0a655c8e1d482a105c235b4b91502da05a0ea4846573794a216e48ba5727854229a43b38a6d0afe41ec207824b081e5d8437a824ea9d7006420380b9017618ec5d7502da9d640b2b91cd9d29af568c5324d9d85c21cb25eac3ad17a930de61b82e11b3a30dc17082a10752425681490638e0640926cec72d12bd30de2bf894d054210341d48019080e006cb918c3712ba1dc43b3895512c2256c28686c329da1dec3748a8d12a202fc09f89432692386c357894b12920c648318fa9178a05e449088f903de425261bc57f129a5c8c17082a11b3a25543b48c3712c136762bf894d2e461a8c36083a90aee36749a481e10dde2524a6b894aae470a8420684010a3a257c28f876d09522572b8fca5f14ce1d7c53256ed8eca297ab6fc40d0d4e2ba2b6cc40f080e)))) (q (q (ReplayFast.packedGroup 6 0x15453482a10e660eb40ec924914b6559c0338a29094e16fc9b241d980ce28a402a82a10e66559c0d980150032129c9b284ab00fa59b2033c9d900be280c15080550e66559c1ce81b103be07c44bd962b127d01560f082a100ce07642548a250366275424e84b3096e28cc508893b05c20b8cae5920b1322295c02a83cb19dd076653287611485019e39982a1081a100420381d900ce12e425984ad127e128452392091452145c51b854313b2149407182e31186411444085612df5019e1c381d900ce28520ecc38705421d840ec8a3b03c212dc1c389d1096612a4510893705c628340d9849d145e08d48f783cb07d233ba11ac3a9002a0064117807d23ed076636d82a10ec21aec0d9869703b212e425984ad126a12849048a1f145a08d44e741d985421d840ec827106aa134cbe28a1e89a712a41d685c9130e49242dd8a2286ab282c2548a0684e31b6c15087610d7606cc1d88a0b03660ec434b84b72412127449789c9141208d6226829d0b1255a40e641d98e66017c0d982a11b3a12a44ff89f502bf0e1c25989fb076227ca02fc1b305420dd402f87330ec636748468c7d096612a41c38a1514520ec4528405f80be057c53482a106ea076486582350b9645da10ed07b043a086c8ba9561111d08d653482a121960eb492481e58b7e45d20ecc05f02be29a4150837520f629b466091750b8245dc9ba891c82bf017c0af838714c9057e02f81b3054229440af81d90a65057e02f8a510366057c52381d9896628541d884a91451057e02f8a6d1982296c35e920913b20a7416f8067142a057c36b84a1097219bc51b893f1802038c0e189c12ae60d3c10f918c82bf29442de899480cf29440d983d7076228a435386d72c05017e150876f02be017c03381d929de14ccbb0866f0dae0d520ecc06702be017c0d984a903b208d42599561089e12741b8863b2ec22ebc3ac866f0db21bd429184b70dae09c40f283510afe261c5118931143a134c4f0457f876226345258937145e279c269c2e7043a038c1e5829f2f8509c64c28a07141a24bc50489df141e0b9c10e869901c61afc226829f069a421a11ac1d903660b8413841d985420eb41d595cb0d4a482c25b838718fa28944c8893b14ae12748f4869905ce1af410e8a3313d6038c14f834d063e206c40882af24122752033c15f00be0a840d9806703b212a411a84d318fa12cc1c3844e89a706cc2078407175e12cc269920b070e192a269c4d31422261450686351cd1134e170863509a60ec44c685c31495134e9c28a22846b06ccae584b3089e08d433786d6889f286c52983b114550766150876f03660eb4a7789b715fa0d3c51686bf03b2572c90486d7249228ec4e786a7147a0a7416f8a1f043e0ec450584b9126a038cabb41d9854214cc1aa94ee80cf057c02f82a10ede019ca778533136e25bc0ec835586aa28ec1c3c27524990d564c58cc10b7a28f20ecc34f05421dbc0d983ad2b96482436b92491476273c3538a3d053a0b7c50f86bd043e0ec450584b9089e24d2033c15f00be06cc1d6835509660764129924d00ce12a41c39209249212dc26985f72e3226cc4b48a0f139224bc35e821f05be038490044d3944226e44b88a4b13a224dc1a786bd043e0a7416f844fa9e203848c7438782be0d540ec825300be493425981b3002a006425b9209095201f41c3966d143626146608e68870f28844b8893713a206dcb15435580be0a841d683ab18fa26f44bb84a9093a0d3c5128a330d7e0d5452695cb0d4a264425b91e905ce086c146893b13d606dc14f831f0cd247aa1aac1b3076209c62598a1083b3057c02f81b3002a006400d84b303b2251c4a7827516da0ec4254895083b3057c02f84b30032101c05f81b303b212a41aa82712b960e1c48583b112210e1e066809500ce197a1aac99f2fbe242213ac60b11c509c6259801500321bf41d4955083cb25c41d8896a83b3057c02f84b3002a00640f281e900f206ccb36890883a70ba41d686692f82086c489924911f9062e1d6924e80bf0a843b683750032101c4ae907b27f642340e9805f13da1bd4bb080bf02fa26aca0697df123505f620795b280bf074c15083750eda103c18486e1063e07645e3805f05ce0b7c8bb89d703fe093a02fc2a1089e4fec14f8375211a09d44bc835100be57bc29c8a3501ce0c34414881d03160e147ff405f889e4fec0f2829f12f20d441ba83ad080e223c48d805f13560a2c1aa88291056209c402883b070e05f410c821f0b6245d20bec81d02fa09c2227d3fb03ca25e41a8908d06ea41ec20386250c6a18ec8ba888f043e246c02f89ab05160d54400827280bf025402f41d9863e1b8414f837505421db49fd908d04ea074c4bc835120f60ba40db80e103b220741d1c18b0c6a18ec8ba821f111d062e10c82a1075a16c48ba821f111e0dc4af78523050e02940c587ef061909d6150907b075a1af435f9175146a18d42d88539059e1d620ecc2a10eda074c4bc831f06a220a48f241d3854242349fd837520f61db41b981d3219a204c29f8afd191a189431d89ed146a45d4655888f183e0a7c370831f043e0e8c150837520f64fec846853f06e632348ba821f03b203ac08f81ad24de0294a75882b2abe20148bb828d04e90e8e49e82e901c6207441491e683b30dcc0ec9758846b0dccb09415f828e) (q (ReplayFast.packedGroup 6 0x1ccc0ae840d0802005400c8407003621d43d195d3104e12b42508517121624342a184f10a4a42fa43ac0790d6623dc1d483ef00a605743ae87970936246c486882b8d1e227203cc231075a49245468078891346bc05d430186d22e4a03cc733081e0ea400a8019080e244c4848c9900f2122441583010ca2240431481f11077444c1ef911c9057244c39983a9075623ec7b995af121a0f2c298910f07ca44b2244c6c1091120760ae83ad24921e64415881c905b2ca48f78a0f0b8a2962415c15d0f3a1e6417d82310db61d741d69249151a0ea400a801900360fbc35980531226246cae988f705e2121c46388d111ce1ecc299881311f624041b28717121a350c0d88396902718a4a80423182ba204c0ae83ad249208c448f877f0f0a209c40e86b387521aca413c0150032006c41346b380ea0fba118c231123e05743bf86b31236241c480954d066a0cc447f81ff120520764898909091316fc48d42318462247c2038019017202ec54686c31f3e3262118c81d080e006405d80b902ba122448f877f0f0a18ec40884bf0cb208c45c94827920e574c0e188f69047208c4fb8a3503f2278a411cd43125a24ac0fc893c8463103c20083ad075647a41228230903b0574409c787123d0c36370834d063e0c32408c05f075603dc248856f2d25017e02f815d140501560ae805514d9201664c80150032498403d48018a4e28e23f7c331063e27123f4c34d063e0e223d8c9810662260a14fc4d9053d1ca620894bc846b0d9c11a47278ec2309a37ec1572e851b7617182ae8d5338b4625457f8d862a4a210c41f2c3109e613c84208a7f0cd45c24539804a0eda299c761112d07460e896428a3f09846c544d385fe2a5a244c2212f611216351848487470d9c8e6415d8df605721cdc2a51b650d16130834486af0f6486742bd88624f9214fc68129750876219940883e30f94a9741e5874e5b5a0efc3ad2491057e48e815d82be05741ce41d9922224241d8890a821b05740af82ff00aa04340f28a66821b057c0ae805505421034200840703b2077c524810d095a128428b8a2b0a8613c47fa855b2089077e17f927083b3057c17f83d703be07c41c38a8d0d82057c0ae80550366103c206844f13b61a9c0ec8ac483e3057c0ae81e586ce0e6a0efc15f02ba015487982ab07ae0e1c0d980150d4e113c610821482bf015402f8a0503ca27fc1c38cc113f627f42dd805f03ca0a840af89f913fe07c414f840d080227cc25689f50a2e13c40ef85632075057e0f2805f13fe12a44fa815f0365079602f8a010542057402a8a05053e271c34d907b05ca1dac4fc821d23f2277419282bd03ca432a195c1851fad0af624d857d13ee13ac25389f5055e51a443a8816843b017c1508a010ed627e414f89c705ca1a6c14e8055140a148c29c853f13ee259c07382bd13ba0c9410e90cb06ae230c195435780be280417287b110f50cae25389f4843b017c500829d05ca0af44ee80e70d720a841958881104608742df8ed68657039c0d983db09110af6073805f14021ae4150907b00aa28141d683ab0dea47a41b697610c6a223c8ba835b043e0af443f85b9118627ec35889f4853f482402f82a100aa281483d8a01198245d49cf82050b8245da0f2ccc103c90576033920900be019c0ae89ff03e206c40ef41f1870e27ec0d984b113ea0ec425c89f283bf271c4ff838713f606cc49681df13ea0ec44f984a12fb627da0efc38713f61a9c25686d713e617244c1415d80ce1034200815d095207ac28f81eb0036005420081f3013a10340ef813f0a9e2f5c1aa415d80ce015420683ab080e057416882c906ce0d941b08235149227c44be85490d5212444ed8a39064a5e320aec06705fe0e62090c40d0802145c0b840678542019c3b5805500be07c450289f9024215c48fc41218542019c3b5805f03e227e409081dd120d048602f81f10542019c3b589f9036204840f489068243017c4b389dd0dc20a843b589f9129a2afc1878121105220b43f4815d09ee27d4b918357053e015402f8a05054241ec07083a3166507c615080670ed606c402a840d002a006400d8355028e07c4ab38df12ba60d9c70c81db232a268c4b7813f126a0cfc70d89e5053e1b841ab949f25da20a42918b332d5a323431d8a3d043e26da0f8c2a10ed60d540a381b1081a006c0ef81f303e204fc47d891f11ee0cac70d8904865703841b38919053e1b841958357061e563c414852316665ab4646863b1226087c480435586aa07ac0f988f886ab005400c801b12aa079cae9433d86c25d72033c05500be280453583672eba019a118c6b10c41019e02f8a0100aa29ac1b38067046224f2033c05514d6019c07080e312f22bf451a406780be28044eb81b11236079c19e895c80ab017c150873300aa559c033875f14020e740f9891a85c30bec1074271861e41e441441d985e60d841cd406785420154399956700be103420080150036280c0ec806703e6077c0f5809d027e147c5eb895e80cf0a8402a87332ace017c501926705420154399805f1406019c179956704e207642068401080e147c2be849b2bb61532138c1d91452017c50180670542015439981b326ca0ec497a8a5083b31ccc15080552e3e2a3402f8a0300ce1ad411a956705e607641cf4235881e10341698361158907660f9891c80cf) (ReplayFast.packedGroup 6 0x117c25181b30e5e02741d884b711ee07621d8c72f013a239424e88f911ee117c54b84a303660a84488844f07621d9c50948f98946027403c83ab0dd2490a47bca9709460a845a8891900f21aac4f848e58e5e117c48c84a3013a268c260472f813a12cc25a807911ca1cbc35589108e5f2a5c48c84a3054201e41d683a90e5e1d9c5b88a4e8e5f24645468079279a1cbc52948e5875a0ea400a801907de01dc924925f122521e6500939f13f6171c76b472f923201e4390c3ad17b1128e04e80790f22246208ec2a50d5e1a2a04ec11d120e005400c801b2ba6027403c8a370ee225aa04ec09d00f2239428a890b075a0eac15087210e36128c48182df0e5e0c6448282a72a4647a434588fb123e1b1c360890d10f2246a397c079013a1c6c390872e91cb027403c840d080223e428c86ad13ca0a8438d84a312060cbc397ca4b146513b6196899a894701e404e871b0e420eb41d582a50d160b1c99841d38dd21a8c9da411f944e288c2dc8a20813b01e400a8401023e027c04e811d081a0eac00c84070036241cae989190c1e13b4912891b0eba1de435c872f1206239414e956f0dde548c12288c723ba23ec2a4890123c6242caff81d3121a23dc2518e108e5f047c48c80790802005404e809f244a1de448f811d120e13b448d875d0c1e006c00c95d30d5e58f448e872f11ee242c36c89c12bf1209e50c824e823f246448782a1104e047c03c83ad0f161de454b8a9324922bf447f4b33939a272eab786cf0d26272a47fc11d00f210341d5840711ca548c0fd8549139a56bc48d891f11f6242c562890c91cb005400c801b2ba6246c48f890511fe240c472956e95fb081448d89110b72244a562c2eb10f12a4e41380150752006464f49c186a6231c47388ff0e7d243e08e8a93120e27044874abfafb227fa549c0790d46279651b890e904f05cc08fc11d00f2047c0fe8a930eba209c34686a30d5e0ee44ae81ab1291209e549811d023e209c0fe8dab00f2103420393cd121e23e448f89e511fe4b3c6d849e5875a0eac4f2868a9527243c150811d023e07f44138079152e1dc455f896b0ed236ac03c93cd12c22a4c5154abf854201e43568a36952f04744834a9389e63fd2525ca8d123128de08e890700f21da448c89f1a05a247a4e0c7711235047e08e8079081a005400c801b1382047c6d493ed120e23e4ae981c113e2240c16f832f14661a343568b4f121528ce00d80150032574c03c840d075a0eac20393cd0d16247c96788ff203127c600d80150032574c03c840d075a0eac20395fd0d5e242c9e6868b09e6247c96788ff1c5d273e01b8f4093832f5c47c480593ee14945024637900a265a1d1cbd712a1047603c922b00f20e8c48586ad002a006400d89eb0a1a574c08e89f1058218da08ec01b002a006403c83a312161ab44e789eb0a1a574c275890303621d743be891f11fe04744e049f180f20e8c48586ad05420e6415f82ff279a246c3b2891e93d70ea41d5847c939f01e41d1890b0d5a273c47c8401002a02741d683ab073a27944f3868b02bf0afc0af49e7858e0b4c1cb49e5881a006c377871b028620ca4f0d6ed1485274635193cc939f01e41d1890b139b1ab448e49c180f20a84ab7878f123524761d483ab0a2a11f247ec3ad075648b459e86c50c6a1aac8f64635875a191c2d743a391fa01e448e83a30c6a24624b5c6a3123518d603c86e90d8608bc1d683ab151a18d434589130d46412a48ec91f123201e41d683a9123a1aac5b8491d88be24744b5890f036623f411783a9002a006493481d8934706cc1c384b303b125ae15080790eca121448d491d80f21e4c48c48ff92d623fa47ec8fd123201e43c9865c91fb23f403c83ad123a49243c99234923b23f432396d905f601e43be83988c53299c3148a56900b268c29489628a230b5c16595e68463275c6ac893c82bf0b241cb407980f223f448c80791932005400c807700f612d425c815f04621e8c660933e846301e400a8019193201dc03d84a30226046c08b84b9096a24740af875d12321e1c02b82311382201420684070a860bbc36788c7119222c44e78511139a1c9c4ed49cf945a2924476967112dd14462888bf7139e278c4a983612fa5273e8f195ff0e4e25f44f88961025e46f24e0c079002a006464c807700f612bc48549b9949e1704525498b931616f451d498d930626544c9881d05d616e4367898d119258c48fd89810f620aba4d1c5230a4a21d44c4499d9382558452d49998a4614a4292897b10ea28da4a7d0dd0b5243b21eec3dd129d25de4c985b9131925ae291852510ea24324a7c3d91d3d242601294428d2b1a540d54805900a246a3d8c7b1132923fe29488fa8c8f103c00a8019080e006cba794950c8d201603c880491eb0eb41d582a52e5922e64ce833113311fbe3f78e98912f1b0436187a09127297c519889d1275223e52f8a570b722932440c3ad0b6501e648c8079123921fe162956483570b940d5956e8e2305743ae8a45144e275c27882df06621c4243ac3ab01ee124240ec3ad07521a3434786970b42293a178c2f10d9d1ace17882e9140108c634d868f13ad01e60ae875d002a006400d82310e66207403c86b3036215ec3d184ad0942574c485890d0a4a21d243dc15d0eba27e44fa887589e21c9c44985648d6701e4359881d0462))) (q (ReplayFast.packedGroup 6 0x7cc3ca839c89db31e44ee84ed138924064e38981051a26ba47fc01504290c761978949063a2712197c32f0632252a04ec09d140123ee1d584bf03ee03dcacd849091f3285c4ff40eb881e03ac3bc94ed04961dee307865e81d720f403c93750ef623dc0758b3c91ef005400c801b05962a3447ad49524591dee35187770ef50d461a8834f12c90b8e49689c7136227f44fc8967053a0b8cbe348e9927e0cc449448e5881a101c3a28542918301e4af38a88917300549fe469b8d363704aa2870e855722e450182ab138d22e645c89d9065a26b245cc3351171226682a9014871b01e42bd87a303da079c1c6483daab2015a412c40f2569200616982c92bcd1fa616482348e7f58c4b25473d930e27d414689b48e5f103400d824502851c5e1d88a5e8deb1aac39046cd84de0094a0946b593c2299a348c5490921159655f87a7054114660f3839689470eb43668b29105a47bc92485c51325121e2438a49100225f2243c48712de14944b644878a5214c4516411d875a0eac08e43b1875a172c2df83b113210aae155833b11710ec69248a56871b13140e0c40d03810ab614592470559076636188f50dea08244cd41c18d622ba20c5c095151103ae35593cc80af0764505805713e62844075818b14261dc417582a1069a1de450a81c1071a20f44658486871b005400c801b0fd20e348b489df066e25a437a8bc116d5070650a89f314260bac3b880150032006c0e081bb16d625a424388d3241a1fa44ef838f8dea2f021c4c0b104950d364f98a0b0316284c3b882a105d6005400c801b0f460d340e081bb03862dac4b4892f2c7a548c4e48b3313be4884460434d94360d4c5058a130ee20bac546838f107a232c5f18a071ffe1cbc1c4418b93e60c3450d876906a6128c150878b142a0ec419a833111de267c4e4920d03fe062c4c282e7071d0c36546830c81d72844546805703b20d64075830d8efe274402f40eb83b2015c508835913e6282c509877105d60a843bc8a1506360d3424388c711a62094906851901d625a464483312bfa2722075c1d91416015c4f98a1106b2284c3b882a10ef2285418d82eb090e231c41280eb00f20754186451980f206c40dd896901d60c36aaf8985051e0a344cf89b3048a0c344ef434d942628544f982eb14161dc450384f117c6234444c834d037625a440884ba869b282c1d585650a46520a18dc4c513e6282c509877105421de450a83ad07560c6c198831f1392277c35a91e88637282c50989f30ee20a843bc8a150d1e24bc17888d3241a070c1758079075a0eaca73954d071625a44d9834d2546277cb9291e90d620c6a1acca8d13e6282c1d683a914361da41a982a10e2e284c3d182eb0a320d6449784c503861ab41c5883d0526232caf382f10d22168450643599416286c206840706b2281c24c85431412149480c435985d60d4c3b480150032006c5f18dfb118e234c5b5920d192a06ec4b4952306b2277a28cca0b14361c5c50982eb0ed22a3420683ab080e0e243978a0717c6231c8f185192c7a272418c89df2a4615244b48e11056e282228cc40d0802005400c801b16d614641978333063a27244cf89df0d5e183c50c472f802a006400d89cd2bfa2dac19789c887130eb400a83ab0032006c26286ad05261a2c37789df063a0e2238bc76905421e2c50a84a3066a0cc418f899f1392277c0ff8985051a09144d944a38ed20a843c58a15076223bc90688e911621b6c8bc8a070e2e53a40e184a28e2f0ba4251c4b1125d0ec6af685330a4614944b488751411062e0e195ab125d015e0ec807900ae062c1b3877d232a284454693cd0d5a1a8c262418b80ae07645058a1b14221e4c1508765090a284a02bca1502ba015c3c38a1080af28540ae81d900ae26141d8818b141d0ec61d88a1502ba128c50d8a0b1412149450a86db02ba1d74509879f05de558424389b3118e0d74b7143b1942a286c36d815d0eba282c1d88a0f0946284c3cf82ef2ac2121c4d988c706ba239c39f85330a4621d44b444a38f3218d21d8ca1502ba062e93187991421015e50a8a1b0db605743ae81d9141608bc17d8a11151a1e640c58a130d1e0ec402b88c711ce204c29989b30e2e25a202bd56f05e2272449780ef00ad0ec6509815d0eba282429283b111d6232cab78b29040a27221d8c6db02ba1d7403c8813076255c44d989690c4a5c920ecc1d914210ec61af85312bd50e2648e8b6a83b31cbc4c281d914260bbc1d8875d0f3a1e443c289f3142a286c1a9868f0d9e234c9069441141a128c1c443b18e5e0764509815d142a0ec418dca13130a171c50641d9930a1e5c0ec89f302ba28543608a8d075a0eac351868b0dde277c32f860f133e0a3c18d8ffe83b3076403c472f8e5e284c3cb932102ba2852397c22f03161b24249815d142a0ec45944493845e062c03c875d0f3a1e443c289f3142a286c175868f0db60d4c36788c71192234c47391fb241a57b439e88130c4a26ccb9289690a62282424f8493125e281c5a494f1066a27240ff899e89470ec450a815d0f3a27cc14689b32ac246e21c4c389066a0cc44cf82091391113e2f791d6876301e454687910d560a849e68a1b0ece27cc0ecc1f3073902764ae832f13ad01e648c84a3013a0ec40ec890b12322a3403c86ad279a2a5c2518b5b05410ec625489a283b3) (q (ReplayFast.packedGroup 6 0xf5c207840d002a101c01b8bd5042602542508543151209440e78267090e052a0d7c2a70dde24120c5c83d061e20f40e8813d0d5e03ac03c840f081a101c0d78549039e548c0c5824e835f20f40e886f50f160cbc07580150756006400d81af059a124416a9495060e18dc1c4c9b90b8e16f452c430794765f5452242cd907a01e4038813d03a2273425f41af907a1abc3c5883d00f201c437a813d03a200541d580190036273425f849105aa525401b80eb081e101c0d782670ca219620d7c83d065e04f41eb80150426052e0a3807904a602540a58f5b11ba45420a5c14b004a30acb508fbc82973dacbb38ee88287050c09e807903ce20f403982fb27920e744008396828704f403c81e7073a279c0a188010712579a0a1c079027a079c4f38a89012a592c412811c827b07440758307059a159420796f5060e256c0e880eb060e0b342b281af072e0b1403c86a113ce20f49e48073006e1a4409e86ef26921aac59e413d881a0eac203801b028604f42a48491090e40647fb814b1fc91a460e880eb060e0b342b281af02bd0b3634883070d4206bc0e8883d00f2103400d878f0d3e0a9c16682c91b5236ac2fe8d93279200dc0388d49027a1c844ad8179037e248a34fc40106161b0434881af11811a4618381af03a203ac35a43078d420c1c3c5865e860f06bc0e880eb060e0a841ce88b2860f1a840d781d101d620f403c840d00361c041878071006e0c1c08e86ef0e36050c20683ab080e1a7c99884bf058a49b43484307907a01e4038832f0f260c1c00a890f04291c864aa8935037a27e2380c83d0cda1c8416382b3065e23fa350c83d0d421abe197860f002a181c10946a1835e074407586a10d5e1ad6150839d1ad91abe36081af081a1c8c3c795e71abe36a46d585fd11325d4480a46a1835e074407585650d6a0a84400838913ce579a1c4c2bf072d06be1d4883d00f206bc138c0c707dd06be0e8883d035e3c9c25681af122220f4138883d01d6074403c80731e4e1ab400a8389058e243c99882148713103c20083ad080e39849a4871b0542197c35a427180f201cc47b41af83a203ac41e807904e20a840d781ed097222ca0d7c83d07520fbc0e8883d01d609c41c481af03ee103400d813f054201e403984850d6a1c8490e97ac835f0a8403c840d0752101c00d81db1ada22cc5469241120a12841f782c505821bbc2a180c5028606ba1c4c1d101d609c41508079081a101c35188b303b615240e880eb05421a8c45986ad075612fc24882c505a20e62138c83d002a0cbc13886ab0d5e0852138c40d003620f40e88271071228640a18721065e1e2c5eb895d128a171c4ab43898f162a3403c83a90e3e579c1f786c700e227ac25f427183a203ac3508079081a006c6d48143027e1bbc0ed89050ac90746138883d096607441c481ff0f22082459e438984e24cc41508271107a12cc0e880eb05e6242a0e8c83d01d609c40e8838900360054915840101461abc20690a705420acc163811d0dde1c6c36ec1430d432f5c4ad4389802a1abc3908213065f4dd403c41d183a21e343c882710d5e144c2078827054a103c200861d040a23f20e8c2710a2601e40f4883d01d6103400a8407054215f439684b3093615340e890a70c0e4dd4109431d8b8e294a158ca01051e264a138c3a9107a0fbc41e807900e6014c13884b501d612cc253849b11ee0ac43ca926685630ac44e389db065e275a158c2b1119223448fd87b306390cbe3b382a10f2223f218ec513065e1acc084831d01c62872197d59712790c7635080790d661b7469789f7171e0cb44d042b187121a8418e86b3065e1f6c8fd82b0863b250449e831d12590e2651389132add0cbe1978a01125a27dc1728d2e865f2c6c1918d2f12820c7449e4323947228d418ec7672add09c641e84b512061c0413886ef094e25444a4894d12421a8419782df0dba205c3d9830f00a634bc24d8952861f0ea41f742718e020e24187827105421c6c7ec8fff02a6401a138c30f107a129c38086ef0db20e24481854f01d601e480284b3122609c447c81dd20063fac7ec94fb029a3de4803871d006d0c3e41e84a70e021bbc48180eb0ef620f425387010dde1b6448180eb00f21e4425982a1122609c447c81dd061e0c741c28fec861f21e4303865e84e309c450089c713ba24b43498323061e57d436e4271863a2c6c138876713b62f144a0427193ae27b4350827091f325e44b3876712f91dee53389d513fe23e449d8a250d4206f45c684b3214d1c061c480790ef6241c54689191ae635542fe81dd0e012466546895a920f20f41d483ef107a01e4039890301d6241448382a1214e485c47f49139456289c3b389f4920f03ac3c88647120a01e448382d72692579c35589130af64f22489c791107a01e40398b3c920f241c488c3a907de20f2483c3ad0b621e44482883d120e01e2487c6ab075a0ea400a85a10c2a4ff23bdc38901d6103c1d68407054e24143bd82a10f224e5c32687e305a60b3c9a485b10d56223a3bdc0eb054e241448190a70eba0e243bd93972cb9242e3bd90a68713006c03c840d027e07746d481430dde0e24482890b121b1004185490b907a01e40688a8900e618543078b3c920f01cc916438988020054051840d003601e409f81dd081e0e2406649058d821a8c9a4490380f2) (ReplayFast.packedGroup 6 0x17c3c284a7093615d40ae857b01be1d740e08a01149e29ac51a82311a5e1b6c1a98079075a1f643ed88e7116253cc8f88625135616bc04a8a590cce204c4df423192ba06f427b8ff4838320f4197849b01be07044c485c7145d070641e83a907de1a64075805500be014c3ae889c82bb037c0ae81c100aa1acc075805f0eba038411881b702161f844698307144e29a453588ed14690c1e075805500be1d74afc82a1145108c6075805500be1d744fa89f7140623b450241c192e225e42e3896282bb03ac02a805f0eba24c449e892d128224cc562892281bf03ac02a805f00f20ea41d5815d107a0c1c0e08a8d01be0fbc2b7807107f21e8c3a487452b3e19620e0c307107a03ac02a805f02ba1034200943500f20eb41d483ab0f521e842bd84b509364dd41f7805304620d442d091e904ca5cd40e0435181d6015402f875d0d1a224a118c40f0802187c39f40df860e20f4075805500be01e419784d301be025439f86532b4e0d9441e807901d6015402f832f09a6037c04a873f0ca6166c1d483ef018209c418383d700f20254075805500be103c1d683ab0462161c2a788bf202a40647ff8e152ca6218c000918506a23ebca16909a86a34cdc6ff8faa81bf20f41eb80790b0e134c0a387ad07520fbc03880eb00aa017c183815d081a1004a1a840f01be166c30584f306a215ec3c286f9062a05ba1b2d1fd00aa03ac99583650b82260c19a899486a303ac02a805f081e0eb41d58231a95a1e8a06fc4d3107a01e41d483ef00e2014c075805500be0c1c0ae875d07561964b188a89036207a40e787a3097e4a8c660849105c60d4406f8b1b0716272c1188a26871703ac02a805f0eba234446987b3241a042c474838a89e703ac02a805f151a161c1d586532b3e0fe468f8d311a2e153cb2f965289a720f403c83a907de01c402980eb00aa017c18383d702ba1034200943509a615ec24d890d077203ac02a805f0eba2544424895312ba227449044d3803603ac02a805f081a1004a1a85870f46043447d8067027e243441987ad081a006c09f883302863c92183c0eb00aa0c1c02f86d1107a2f5403c937504ea1b5445c436580aa03ac52d833513f90c1e03c883d096603ac02a805f0da22f540ae840d080250d420783ad0756006c3d2861f23d209940e0812102e607660e781448383006c20686dc82bb0ea41d691d70bde1ac4075805500be1d7403c8015075620f4257937507de129c256849500a61e8c3d488f70d8633048f4860b2692083c36c847d09d605740e081d913ba24ac4f6833522bd0706075805500be1d746b8871311c2232c3ee81c10542291450081c312790a86075805500be1d7434782f10d9e0bac49641c190461acc49e81f912590576075830680ab0eb41d4801500aa057441e832f0382475c30595d5041d070641e832f00aa0054aea821482bb20f4269814b054220f403c81c103ce03ac1b2815d09a61e7c1b39583072e0b0c914922c8383015415080eb038220f40a584d3895a01521b2c05501d60d945348387895a20f21b2c0eb00aa20f4197899506ca0e1c1d1c5c714a10e1e1d483ab27050d9602a80eb2baa20f41b2832f132a0eb41d484770b8e29442d0860b2c950d960758a6485430154253883c814747a41284067897e566c43a405580aa019cbb580a300aa0d9c00a80190036470c1cb82c305f623d20e8c2210c9504360868a2912be13cc523410d967646d44a840a380f2079c206801b03b604fc075840103e6145c02a80a3107a09c45eb961d05421e1c4ad40a380f2079c206801b03b604fc70d81f30f0604341aa406780aa470c20080eb00aa103403c80a300ce38640f3801b03b604fc0f681f30a2e06c41ba883d1be209c45eb934d124203840e8427180f20ea41384355881a006c09f84010a2e28a41aa895e80cf01e40f3840d0036076c09f840103e6145c207861f0c421e1c70d97cb0542019cb0e8a2906ab27bc523922312f5028e41e832f00aa134c07580a30f0e33040ae8307932a29a42e08a5a814701542698367075a48b42d982c3072d0156075807900aa028c3cd879d107a4dd416ec6352459028e41e80790752028c166c07107dd028e075840d0802145c1d480a303160fba0e8c95d1242233c4a840a387520fbc075840d0802145c0e883550fd201e402a879f065e2a341eb840f080e486c4f3839726920b1416182dd0df20d9405182cd01820e1c39785e70cb2182c1834387881a0eac2039753070d0c1e00a80eb0eba006400d85ef292a0c1c08f8389165a13cc4c0954713290b3600a801900360ee4166895d292a2caa051c0eb00f2103c200801501462a24166862086cb10341d5840702da04bc1c3435581d61034200851703a20d54179840d0756101c1cb82d106ca0e1e2a4964886ab03ac02a840d0802145c0e8879f065e0f5c35b931b059b161c075807915120ee40b9860b12be25244a387ad06763bda0e8c0eb00aa0c3c0c586d101d60bfc3f483968373187c471821683170dd403c840d0036031c0f381db027e2f5c1d18355269a24844b0917b12bd052e1d6888f24922cf20a1c9430e4206e4490413d875a0ea45cd40eb802a03ac0e88143027a0a844598d6d26420e1cb69413d828607440c596ab027a17bc69f95e6827b07440758143031615940d7883d00f20c3c03986a3027a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1540d980670f2e1e64186878b0d8203ac546840f081a10041d480150032101caa883df00fa1b4408b8113096212949a494350a861be4886910f021a121c097836b03490866368934883830964800416f82aa096c047415d932626fc1468a00823f175401e85fa80cf284438b815d00ce284402a81b300f2103c20683a9002a006400d86c10da21b5425b849d0f021e349a495510c6a191c37c807d03820864110972506d21f7a051c1570cb5019e03380550366050c0ae811f02de1b449a480a30e8e08d43d240a3875a019c0a1815d00aa06cc0b786d12692037c2d78a110382103c1d5823101460862118c067028610040ae811f00aa06cc0b786d507522844aa8840d286a01e411887a516ca062c1cb423180ce050c200815d023e01540d9816f0da24d2406f83a914225544206943500f2103c1d680150756006400d878323d21d141509447097a01f443a81452f56039412780c502e207fc1188354854310040ae8067028601540d9816f0da24d243a283ad075647a43c1811f01be16bc1d48a112aa21034a1a8079002a006400d822100fa451c08b9503028a0784118c05507521fbc0b6810d21f105be38b8a1082bb284402a83a91bbe0f7c6f141438d8e380a08fca11023e4d2448286ab0945047e1d5805503660eb4af384071422019c03c840f081a0ea400a8019003619bc37786e90e36047c52f878f2aa21684323863502ba12f403e81c104320884b928549028a124416882872dfa097c062883302de050c7f742198c5226f20e0c055075220ea0aec3a92aa201e40378102823f0ec45084067942201541d4815d1bbe019c1d6801500320ec410c81c12aa2427452f81170d4e01f49a49249023e295c8eb85bb1499086602a83a902ba377c03383ad002a006425484ab0946554403e86b123ae047c9a441c180aa0ea40ae83b11bbe019c0d9910b14be1a9c24b934911ca443c2ac8a4282bb0f7c075411f80aa06cc20784010e32187c101861881bf015406f81b281d70ea402a902281bf1d0c323406780aa0ea46f08a1107be379202ac07900aa2444039883c80bf1544a7d4057a91a0f4202ac0df00ce556402b805509662cf202ac0eb00aa017c033889701be0eb43d487a50da2040c2d985af05961d0c9a44103949a164452b406780ce0e1c0ae805500ce0c343608a8d01be03ac02f875d0da24d2436c81c10206047c5158a21130e28a44fa89510d2e0b9c183411f80aa047c0e08103046203ac02f80670f2e043454686c1107a1b449a486d9081a0c3420384a10a86100428b875d05421a6410c89f71472254c1748307866e3c32150ca6d13324112118c1bf0386253210cc10303822a3403386c101d6015402f883d07521b449a486d907de014c250811f0f2e0c343ae8219140a201443d421985d2350c3ec87db0e4e22c44b0833722f1040e075805500be019c3cb81c1021a0ea441e83ef00a6128408f80fd0eba27e450f8721148e28b44aa8699089a0cdc234923102050706075840f081a0154033830d151a1b0402f883d07521b449a486f90f2e101c250854307de100428b875d038208641898a49148e28b4476896e843303ac02a805f075a019c1868797023e10342008517075220f41f784070942150c2078a8d0d821b449a486f903820a8418385b3043216dc243823102ba1d74515898713ea287439e89b50d760b9c0718dc707410c4e075805500be0eb4033830d0f2e047c20684010a2e0ea441e83ef080e12842a1840f151a1b0436893490df2070415083070b5e18942db848704621b64029815d0eba0c4c39d8a0514da265c4e184f1051a43ba189d5e311d50c1e4b98a5b14ba288c8bd8a3c854303ac41e83a900ce128402a805f0f2e0c3420684010a2e0fbc2038543081e2a3436086d126921be40e084870036006408f80fd01f608c436a815d01be168c183827105421884122822d05b60c4c0b842a1875203ac41e83ef0036006403384a1023e03f402a805f0f2e10342008517061a101c2a1840f151a1b0436893490df2070407d85a30daa0a8432c43078b4603ac02a805f00ce1e5c206830d080e20f425085430daa1b04546840f215a16a486282a199c619420e0c079039e0702118c0eb081e103402a8067061a2a34360805f107a0ea436893490df21e5c20384a10a860fbc2008517023e01e40d888d9038304bc0d380c102dd0576197883c823f03ac02a805f00ce1e5c18680df0eba20f425c84a1095a24fc49a8941126e24cc498869909e21c9c36d88db0b1a1c32033c0df00f20ea441e832f07de01c4118805501be21e441e832f02ba0154075805f0f46330406f80670386262c51e406780ce20f406f81c1092a047a0e0c0550d6620f41d483ef00a601e403881c101d6017c3d1835105420c1c4688a2d0f66350a1a8c0df06c90c1e075805500be1d74150887111a20c7c19b87b31a86541c4f18953071e25b20e0c0df01d60702033c83d00f20ea41f7807100aa03ac02f87a308be019c02980df0eba0c1c46c835111a257e41b2c38913250d463d98104860f20f403c83a907de01c406f823082bb20f403c83a907de01c419780df02ba08c649e89370b8e24920aec83d01d60cbc06f815d038326541d18a6882bb20f4253832f01be05745108a270b8e261a0aec0550d6601e441e832f07520fbc029807101d6) (q (ReplayFast.packedGroup 6 0x6cc3c88a56825f03ac02a81b30a222202085c0eb00aa06cc08587930a2204bc0ef9229167904be02a81b302161e4c04e8a56821703ac02a81b3081e100408587870c3e18640978203245904be0858401081e03ac02a81b30f0e187c3c486c3081a0eb41d480150032006c2d794950e860b2c9a482bf0a2e043403c81e7055d042e033807907520b3408580eb013a019c02a81b30eba0eb41d483ef00a6129c24a879f0ca616bc52c8a5b127220ac518410b81d6027403380550366103c20083ad0216186419786530b5e0e244c7410b8296015403381b300f201cc085879d05b9042e075809d00aa06cc206840107521e7c28b86530316409481195a71fde157c51e40eb80ce01540d98079081a10041d683a9025e06941f78cc100e203ac08586f523ae50d40ae879d03160abc086c10d204905760978067034a042c0758209065e01540d981bd2ac21d740ae86951201042e033832f002a085409781a50d8a042cab0840f26a20472085c09d025e019c19781bd021605f4150899c82fb05740978067065e01540d281b3075a16bc0de8625198255843ae881d02fa23ac46586cf05d621e20bec05503661d740be89c313620d4ca79417d80aa06cc3ae82710db654020aec12f00ce0cbc0d281bd2ac20572085c06700f20ea409781a507de01c4029801500360064a4a82cf00aa06cc1d685af0c4a3304ab0832f0eba1e74085899314d224f45228a6b137e0bb436d950111d61f74a83897903b65f3c10a410b80ce0cbc0858a510b8e2652085c06700f20ea41f7807100aa06cc197875d0d1e042c36782f105de2492085c12f00aa06cc3ce81a52ac2005400d801900ce525404e807907520fbc1d685af00e2014c16182d50c4a3304085831d1ddd042e46887b3118e239c02a81b30eba0eac36d94f32ae2540415a82bb06be148c4db8927021625942488525037e53dc5a240eb825e0694ab08067013a0cbc0be80eb17fa25fc2e389a4837b01541d49000834b01541d4806700f202741eb81a5037a434486984251b2e111c74d8863109e14841e88fa1000203047558f28837b027452c823114b61a3c09781a500ce0cbc4c782ef0d7201541d483d703661d742068401037a0dd43ce8787147a297415889590a3a13d488691171bce1094223886b10c64a7c427829707a21b3c10d835d008651aa158c05503661e1c52e879d147a296c3478079034a269c033832f131e0bbc3ae83ad075200540f386cf118e239c299897329ee0abc8eb9708837b0274118812f034a019c197898f13fa0a344dd81bd0c7619620dec09d13fa296c52c806700aa06cc52e87a306a612d449c82b1037a0cdca7242b180ce12d449c8079134e0f5c02a83a912b202540f4866712e606dc84f909d2bbe3c7a118c12f013a019c197898f0dea0e220d2c067065e005412980eb042504be09781a50e7e2cf20d2c32f00cd04be097805503661d7452f869513a9052e1878066825f08240a5409d825e01541d4809d205104be118812f0b46019c0d2832f0c1647f20d2c2310562069215fc40f08021ab43588618813b04bc2d18067075a0ea42f78231057e0cbc37a80eb2c62475c17282e70f620b8c2e0809c85c7168c09782bf0462019c37a8055036617bc07583a9075a475cb18807907de01c4172832f05ce1ec42068401286a014c32c809502e62e3c0e792a30b820b8c534833113ad0b9e2d1812f057e08c403386f500aa06cc2f780eb07520eb48eb963100f20fbc03882e50b421a34029832f0eba26342e08a691402275c513893d05ce370441f91fb12f21c442c088c910221e1419142e580aa06cc206840100ce0ea403c943507de01c42f78659081e101c1ba879d0f0e19440c582672e6a043486a910d222e0a5c96d88de857f08c409789a90563080c44f42af80f2103420085172e690a864ca828d140509c64cb828d140904be09782318b46019c1c4832f12ed04be12980550366103c2008231045e04bc15082af0c3e33d49ae82b105121e744df968f0802094c02a81b300ce33d49ae964b05e60e5c97c827104aa4c52157c231045e1bd444f42a18b8208c211ac05503660ea46e58dcd2bcd08c6129806700aa06cc3ae8079075204bc0d28a8d065e1bd432983ef132a264c6fa80710d1e249417888c9116217bc129805503661d7403c83ab2c96567c36c870f066a0cfc4c189452e0a0bcc28c41a580aa06cc2078401075a0ea41d58407113e187c3558205034a25d432395e70efa47a42768dca834b01540d9851100ce01e46fa95e7057e43ea097c25301d7019c03c93750e7d019e0338055036603ac118812f0f321e5c0d2412f80ce0eb40979249045e20b437a812f00ce03ac50980550366124c0758a13025e08bc1d69249105a0ea4101820513920b944cf8a1506761a3c1188a1b0db601e402a81b30eba0e3436788c9116255ac387844f098908c60758067075a04bc9248079045e01540d9875d0f0e1dfc3c2877913e620b4509831b142a0bac101806f23aa1a3c4cf820504420cd44e489b3055e0a2c5ce413d84c21882075c3a900aa5554075412f81d604bc09e83df07520154810413d80ce01540d9875d130a284c93185c7141e2834ab08cc12b4e26cc50d86250ca60d7409e9631142a2724a7997bf11d504be033805503661e641868797025e06961ac834c825f) (ReplayFast.packedGroup 6 0xfe600a92a887bb0054a8243b1802a53621d6c01528a50eae00a91a48753005494543a3802a45b21d0c01508250e3e00a9162803b005400e438d82a23f5a1c5c585251211e4b0440df81be53021c4c25b1ffd0e1e86390c286d70dac129978486d756044328d5c84eb09d47f74365811e4fa43e0427586aa00941ec82751fd50d5613c8ef285db00546a242e7910e0eca13cc2e704f24b1c1aa427985ce1074176967304f10bc68bf93d484f309e41188e5905e23a3a1acd72b29a50d5613c82311cb23a3c1aa9541054a3a5a1aace5905e33a34aa082f11d2d0bb61768fea86a709bca6f42ed85ce09e406792c705d90d4603996b4863b1c142ab8b010c010bb67f88fef05da0bc418e434da39e0cbea4e8d5c85db0bb418e43238a060a1a176c2ed06463574a2e90a485db0f647f742e79fd60d34173831d2efe3fc2173c35105ce368c858909705da42aa173c35104f20b9c19783df2c5a111c432886324f246148c491cf04ce4324b598b54865f0104197435184f23e547cc8f911f3a3e6ca4396c085db0bb4857434d863a58947f8433ba7d2218a197d33721350c8e4319185239e3fea18ec2791eed0c6e8d58862857b177415e43138e0e15749998d4e861f1c2c186c58d19fa3852178c3d91b110af632982bc80bf061402f42ef8cee3642176d6c104ae00f2173cf99274e4302172cc4d0e0e157499942e3af42093a13cc27905ca1064171813885cb09e4a84827904623a348ef803685c708c40608e6c859b13242a884fc84f30b341fb827885bb10ec8ff427984f217bc01b8fee84f30b3416e802f279e09e485790c90cb216d4b1142dd85ba5dec01b90a285bb0b3411891d11d290b3611880c11d123a5c74782cd1d2a00dc74682dd1d2651cc11880c11d1e0b747498e8b04ae534c43292792892161c96442dd91be1754432927916aa3a2a166c231018233942fe82cb802a00b498f8b93267202d405794d5003a1bdc22d959e857f178ca9042bb8076135c420856b271a05d423f80a924a6544215ac43909ae15a4a8f42b18a4e5442157c4192922531a150d16b094e531a138c7491ae908c61188fea846b135ca5842319fe209c47798ff1299a3fc4118823500a60a947fd423585420f8411a82751e3e00dc8cb8c351db50a8601d9337055e0ac401d83e105410ac621283e103bd0abe1f090a5004600dc8cb8c351f390aae10e885c854f0e0414d42a5a0ae5d1a150d057268e1c547c941df8046077c8cb42319fd608c415080211de50a86ba08ff084eb4d047554271a682520211ac02100463c7a118c23100a6474413292ff019d08c67f8803b266e3fea115c15b2201086e95b838125b90866962918523e9077e11796b92c7107662e997748387178c12841bf818a2a1a0dec225245106e6391841b2de2094cb3d9519082248620d9c185086a0544a1241afa6822ab20d2c6b10cc1062e22f959882fb0f9495b415d8ec61d9c588414b87ba43741f38e9c825f1754a284121808210c43f38005284d047698980cc821b0054115801c821700541b89700820700545ef97950ead03ae17486691175037e20a843b08f5015e212805711bd027635284792b3101e65e8922916c1019e0a48055a78a4b5a00dc04b04590066198869a802b005402a81b300ce027400c832f0f1612b406f827501d6083a00cc01b0d1a01e42f78bd50031037e00d80df14a21a7451440df80361a6434b8a2080f3006c346809d0d82019c02a81b31a7e4d2403c8a4d17aa1c642568a650d32289203cc01b013a019c34e84ad1449006e04e80550366006c03c878f0f1627fa03cc01b013a019c02a81b300f2103c2068401002a040c06f879b095a145c0f0810b03ce5cd40dc40df8036280c081809d0d82019c02a81b3081a10041d683a9075612b425986d10942145c4fa89f90f4a27dc22684f123d21afc232910d1bd2379c4ee886f26921b843db80df0b4e16bc4fe4103813a019c02a81b3081a10041d4840709661e643bf89f9140612b4250851713ea20142a184f12241006e00d809d035e019c03c840f020601cc0864103813a01540d987770f1618d41ba8103013a1a8c0d786c100aa06cc5ea8719046a185408e84ec8037006c075c1e10139006e0758375013a019c00c86a5095a12cc00d401980ce01e49ba801902050436b1d825080370eb41d5805503661e948f4840f0802006c30f82ab17aa577480d401b8216006c20684010a2e01e404a973503b20482085c40d0802145c02a83a9021903ae033832f2c96019c04e832f002a09d410a4019813a1b0402a81b3075a005400c801b0c6a52542d782cb0e86086204ec06702ba04bc0858055036605f43d0849b07520274200840f01d618640a586c52b4e1d0c9a4868d096a0fbc029875d112505f604e80eb00aa06cc1d686530b5d057604e812f021601540d987a919821e8a04ec12f02160274033805503661d7403c83a914b2296c4fe868f05d6057451e83ef0d9e014c03888d112721ecc0e195071a8625cc4088a3082bb027452c810b13fa0bac02a81b30eba04bc52d868f00ce126c51886cf119248c46dc84a71445052ea3080ea825f042c075809d046a04bc4fe814b054a0a9c4e9831913d1052e04e812f029628f4075805503661c7c20683a9080e579c9e686c7259e297451885251bdd052e04e812f00aa))) (q (ReplayFast.packedGroup 6 0x40a4029805f0d51071e0e382ef00764b1c73541c785de10943a3906f1c2a00dc4319185038d1d1e02f91d10d520304b128f748d5347442fe87468d1b4b2420e92cb06aa1794245868c8a1f00bc20e94172776167413286a90a1e14549c886c10d86279c30d85dd0f461972285c5dd0a1611ea177c7ef00be17f401d841d04be1fdc17797b51cf91fde7c38e5717260afc2f1931f05c60e846c883690c7a19bc19147ef80be397c06b47e99cfe495c73d405faef200ea00fc03b1aba4a04a0a801f04c6178cb7e97028077021c7f1803b11be218c8c280d725ae017a18dc25f083218d202fc03b0fd2017c043831b1f051fa601d805f010e1f7e1528e79299a412201dc05f076e00ea359c355170500ee043805f200e39e401d825f2382030c7c194df06a6099c9a390488c6f030c8e8463588720d6620385e905c5017e043805f20490c4e6c8866f0cfe168499741c79f1e51748c495bb211504a62af80d6810f017c094808720023f6420c81c72cea3de20e3c635076e035a043c12900be1fa40438fdd2f023dd2043c3a70626237c4328f8b074e10941db80d70abe133404385d30fde106493c87df06b21e2431b8f7b0d66071c82747dfacea3e1a1dbc0c707ed0c4e7be80c123a240a41ac8312825304a473794cd201a0edc82b8f78876f04a47ec87df11bd04a63f481291eea39aca6690571fd104a63f4805f076e237c43283a7084a021c2e984190fca097c18580e52382051c18487830252395c00297408fdf505c9dd859d028e117c9d78420876f39cc7be94cd076d1fa646f8863230a51748c482670fbe4d1c7f447df90c646148c4826710ca10941d387de8d5f030c1fb43b7a0ae40aa18dc16d2aa50c4e81595091ef905de18d94ce80bf05dc02f80d7084a3f8c71b8e151cf2218cbbe918525ae3e0a0bbc42500be035ca4c8dd906261fa41db81770fcd0ede02f80d706261094a4c8865108a157c1d387ef266e00041db85870fee5df47ba86af1f0d1fde02f80d7084a526443288450fde4cdc00083b70b0e37642af83a71cd61abc39047ef80be035c18987ef2efa3e1c0b694168fdf017c06b8425293237641898e5720ae39fa3f4ce6f2efa3de2189c4252932218c8c2960b23121f9c133931f1fcd017e189805f0bde00dc7c186bb808217bc01b86bb1ac64122189c05f06261f9e2f780371fb23dd41a6804129be56ec7f4431380be17bc212803706263de43ed8f7a862701041d384251aba537c18988648fbf5acc04347db8e16095c18647b3ab524eb202fce3700be411c9e88e7880bf38dc02f8fe7006e3e1c21283a71c2a2194a68831383b2021a02fd41723a2051c06180c71cde39ac2668e571ce2017c1a683131cf639fc15e8e808f630fbc54c42f180820bc23cdc5d307611e6623f92568f2b098c2f197728f17098c15f45cdac0e53242e647898abe1b7a3c1c25f268a0b8c05a83a08ef73ad482b94cd22511de669f91d10e8f033c177c26523a20b2c2f182ee8e7f513c39ec04121aa537ca2e873b84ce4d1c892472f80824cdcbbf91288e4f010499b977f22c1071e8ec97b5028e094c0e34721884a035c38f94991bb239f238fce37006e3a84732834d1b123b42138c43904e11ab638d8e370bde34fc67986ac8e37033c8e847179cb600dc74d471587b20f847584713ac7e533a388c70b2d8e2d52387c4e107411c36063809a8e035af418546f98d723dc47a38f33069a3baa37bcf8925ae3fa22f8c0a509fb033c5f543d18abe109422441c790da1fec435929f087a071a0bbc4252932218c4278865108a1f947c5855f074e0534b1784cd010e5a0431b84fd0bae17642f883b7000200141e883cf2b121af40bb91928deb138cb7246e1806e448a36fc6b5181a140236ec0cf1c751b46212938f20391b3e19d94988d77401c1a68f828d7300dc7a346b78d262324918846a8d6b1c2caf085808d674764a2d816c8d63436c9c790fe8d5f3e2ca0b8147010e13342e984fd0df61082356c2cb23a11a9e21e84068d1f105434746a1aba218aa34fc5630ab23dba34dc5dd278d1a462ac844925ce1b7a347c4d7080d1a3620e84d70ad251349c691908cd31c8c6e494ae8a23144480783831ffd199e26b843b0741198654195828cb71c94611464f8b0e2eca323d73f231118fe2009018838f009c060804723fe4c141338175052a33a40e34637874e10942af844910ca132443687fb10c6217c3f2938f029a5a9c0bd8daf2cfe193a31ac55f2c1650e496b94552d01122602384888c533f5401b91288b6f1d74382839d0e5a31ba27bc439075a13da2c8c533027d160638593028ad71af435f83cc8acb10e462992ce8a77473c13794788a67004ca3a451982b25bca288c37f2edd13de21c8975233e0e82043c08728f913d61f6874926164c9427084df0fed13cea929563273a2f921aac4390759035e06b8ff084f3009476a42758b465eea118c17504ce4daa06bcfeb06aa09d413c82311cda4b1c9a0842507be0ee49c34015802a035a278c015151513b600a971289a700549b044b9802a4c1a111c015044512de00a8dd089470054b804493802a350207cc01501f1121e00a94d488f700548d14469802a466a232c0152889116e00a853a873700541cd444f802a5982209c0152cc9103e00a93f6881b005431f4407802a4c72200c0152839) (q (ReplayFast.packedGroup 6 0x5dc43e787d50c5e340c3e1927903ca4a7c224808f2d7e1b8c14b95bf0ec21a5c18344b98e16352c9594487a58e394a222c27d032e06fa1e8d27916aa39121a6c42507c200840ef43458536045c0b1937c865f1f0421c8041230a213c055946704ce05d4325936924ad0be60ad96f8846301048c2884f015608c4a3342498aba112443293811892062e2c3818a83bf0964a3f401f87be007a01dc165282d007e01d9685003d021e814834d20a100ee1e883df03be34fc01d8087084a0cbc17c824901ae102c132841f2f6a3ed47d28d4d1f5a38541bf886510620d12205c6e11fa10be61e883df007600b4052840b282e0be498f8b9302660c4400e804b050d0be61e883df0076102c09ac02d282e47441329347172609ec0998135003a121c03180610c7a01e498d82f927f9102e1ef81df010e1c9a1e8c3df03be34fc01d8087065e0f448e8941702c21ab438d8deb05950f4619783df03be021c38f9122865f0f7c0ef80872752411a124c1610326505c7e841df8bde077c01b80871f06077c04386ba83bf021c8128249010e00ec19781df0bda3e920efc32f007609240ef88df10d64a7c4329279010e035c2f696bb1f590cbe0ef80870fbd09260ef88df10c6213c8c280870bde035c01d873d2dde0104a7194df2f7a54fc290817504ce11fc2d1824921e23ffc87784e32c1a10e42a687490c66403c28885b68493092446f8863109e148402094df04ce035c2fe803b11be218c427918510d64a7c43292790bde4d1420585d304ae562c2de85fa84930294ba341df8076021c0c98f830076058439f808787be0f4469f81df084a021c124977d065e035ca4c886510c620c48c2884f088a3e1c7bc8d3b1ef60dfc1a2d417028e107c016931f172600541a24445884a191a124c08707a2077c124844501ae1094a4c8863230a12e42f68f7c868b0da40998135273a00742438345009618f414344b9884a01049f5872e888b064ca0c872f1f6d0f460ef8249084a0f4406b83df11be021c4328f8b24f21114bbe850f097210147bd977529a1111621284450bda3ea49c78fa08bdb00b4060804701362a542e6c1330039111646f8863109e0f7c21294d12a7e099c9a386b087a317bc0ef824906271c340b080c7005a097c04f840506250cbe0ef80c7010e058404d41df849210941978d3f03be035c2af83df088a0f442f885cd006e37648e88ce10595173669f877b23a235a416543d183be0f7c1978249014a033c8e887210e5d0cbe12481df065e035c1e8886524f23e2c21285cd0a1f157c9c786b50b1a4002197c3ef07be17bc052804129be56ec36e41df84920f7c043819302c2077c020832f29bd077e2128e5703be3df2197c2670e010926197850f076e0f7c06b808704924ea469f841904be5ed46a983ed26ee11e4238916b0bd71fe49fa935884934ea41ef84250abe1114431884f25c611fc8c280410156099ca9f8d3f083200b412f830b268e092c2f682491c7210442f581332f5211c422e4647808202aca9f8267263e4d1c828463f81b60512287c32f07be021c177850e8be3033c8e88f868a1f0a949d48e7d299a4142197c32f07be021c1db80d70832237c4328f8b24f21e2425c440b805a005412f91c108320c2c1ef84252dde010405480ab2f7a54fc80c863f02ea099c23f84e30cb2376c12585ed0492102c2f5928d2f5204cc188854d0ce600749ce836d0a06018c3c0807889733ffc46f8863109e46141ef825f2f6a3decb77953f0c7e1b42197c32f11be21947c580d724f21e2473894cd054a4072197c41907be49dc043431b89921544999959c85df0584a2742bb81d60a6a02fc3150c8d007e02f8fd9003e0aec02f803b083a0bbc7bc9057299a4032177c02d00a606c42f8401f8fde007c2f7805f007639bc7bc8037258e400215dc03b01ae481400f85ef00be10941778041266e538cbde8175030a11fc3f4900d05764022177c03b003e17bc02f8f79238a00dc80042bb82ce10745a58439057612e494142dd88fe08d200fc05f20160b7401d801f0362143a16ec01f00be0b7486c831b038d0b7616e801f23a20304177431b865e4b5a177c05f00763de4020979f266e0bba16ec05f05ba007c0d8877885df4034176900885bb436471b8ea2803f017c01d80d7003e48148e2979d2015007e00f80d6838f29fc7d3401f80be400401d816700be007c805405f884a071c223886b253e017c06b803b083a0bbc7ed958b047639ac16e96751ee90b76177805f01ae0b74020945d2f3e3fa418d8fe485df0b7421281c7088e218c8c2886b253e219493c805f01ae00ec20e92d705de1a34b3a8f7a8d1b035c96b841d084a562c3488257045e59d47c296b50636161ca2486f685df4b042fe80d7084a5d1c1778e71299a415c80e42efa592161c2f7958b0d22095c11d8e7b289233843468e7e85bb10940e3844710c64614435929f00be035c16e82ef25ae17343a3c23b2b150bbe3d181c685bb10940e3844710c64614435929f10ca49e42f7805f01ae00ec17787a3084a4b5c3a3841d0d22095c22082670f363df416e90268f3717bc01b9605235a3e143cd8f888f471f9c7ee47479ef65df480846a9a7922faa2e6c5ef202200dc7bd42ef9cd639cc96b80371cad071e02f803b038e014c177823b2592161c2e6850f054a4142177c1c71c6e) (ReplayFast.packedGroup 6 0x50442cb858707c24b0400f842511be2194435886310ce49e43d7884f244e544423f805b0476342483a8d3d2981016e02d85d101fa5cba10dc0eb003e4b4c7814107882e11a428f40eb8436041c071801f014a014c06580eb1c6e3ca2075c3e10082037c06b801f04e602046cb94df10ca21ac43385ab04ce20c494f922729c603acbde4273803e589471b8f468437007c07180a5020e014c065821b04d3007c77a421b87c2010406f80d7003e109410d94df0102365c133826910ca21ac431886710624a7c8c2884f244e519ca8880eb81ce05d435e85e925e2092c18482530476016c14d821f01d615ec14e8d0b068634ca10fd37300b5086e1f080df003e17a49d48d291a5608ec46f97bd29a221ac431886704ce09a494f9185244e092ca33805b04a6039c15d4107803e3bfc00f846b07be0ba4071804101be18940838d051a0e3ca446f94e32f7a534402b85a70b1a2194073835b04ce087c42282730766200c231846125e221f442d830911860adc2ec86ff099e1b9a083c46b05d2038c00f83df084a111c431884f0a42168c8c2946702ea0104a6f82670bde037c06b85e904965834129830f022e1204223886524f21eec385886b253e3e2c18685bd1e8a086c14d82cd1e960dd40834481803e3bda187ce47061e3912235c2e90bde038c02080df0c4a007c1d7859f1e5e0f7c46f94e32f7a534402b886506b6099c10f85a31f1649e413988030bd2092c41b960d1ffe094c798870b0aa21324240860109f2162c235459f85d217bc071804101be035c00f862b1a46348472683df11be538cbde94d100ae045c1f6886308fe099c2d191850bd258347b181851e2a0e2e1c5805f0b3e165cae7868b274a14cca47462b85d2038c1ef804101be035c00f842529be111c133886510c6213c971852108fe168c01885ef0bd2583471f811707da18ac1e184bd07fe15ec32f864a8c5749e47c5845f1dee3c042a887108b6f0fb4b6e84bd052611c49ac838a85d30ba407143b59e665e0c72142e9803e0f7c212844710c646148c48267263e3c0a13bc5b71e8d038e1da801f1db2007c0718ef4820f15ec0a381f681c70f84212808110c6213ca888867244e21ac94f8d9701be08ec2d5805b01c618945cb829505360d3c1748277261e041a1dac3b50bde037c06b801f08e63b6401b8d0f1a2241847234473803e11cc76c45af8c9e1eea241c1bd18f65f22239c0d7003e48fc71f43b5803e0ed478143d19c6e3be21dac01f1db24f6c06f4191825a4e9207bc4cd1879037e00f8f0501ee035c06f8659076a007c21283df0b520f44014848311be1754295933710ca21ac43180330002010493c88b5109e33e467b8ee90c5650142b6873308fe151c00e8191032a11ccac68ee088e715b4a60847301b9120e799945d1dd50f461ef801f0196588c57086c50cfa16bc1f786850cfe105423a88c481bf19641da94cd01be00a402380c52c464f7c2d785b5021a06fc34282d5031e037206fc037003e335466c8e511c8e237c2ea852b10ca393c93c856d01bd0ed6aa0801f076a00dc2418f47299a14ac35883d0876b007c77583b51dce237c43292792d823b7a241d23f299a0f4600f8e4d1c8639441ef94d30baa0f4443240f7803e03dc24196251dd9120e07b84828a4b1bbc5c94483876a0f7c00f945d1db10ed600f95411db904ae2f0870e81ef03dc00f94cd1e0903de2f78d3f01ae007c09584eb01ee0ed4a0780c50d763db469396230b5219743ae85790e462bd458384831612031402381150052045c4178077151e08fc94a43b587be007c2128e5325a6393c2d48e472532494423f8bb881ef04ac1ef80d7076a031435d80f70b521ad207bc523083613ac2f780d716062b7c32e875d0af21c8c57a8b0709062c24292882f15de2a3c07b849509221364a1a4483a76e1e1c3bf8ac1159e07e458243b589d60f7c00f83a719ae334c72992d31c8e494499b886510c600040048845109e0874b1a83b5280a1a742c4885c8257035c00f812b10320f7c2f78d3f003e109466c8e531c9e16a421d819929a64cdc4358863006622d44278e05280a099c23f86310c5a1ccc2e985470a9a15cc20184df09c2098432e95e482570f7c2f78d3f01ae007c0958029008e031408a86bb09063d9c69185a92c46197408b923f0af601dc7a18af5047e494494a8863151e213c29394048907035c35d80c5008e00a41ef85510da2197457b8b0315c2129c08b84b309362bac03b8a6f16162bc42dc848315fe35641028ab68da3154435d80c5003e15ec42c8af48d77031402381150052569c2d791bb299504ae1ef801f084a394c72685a90aa21324a67805710ca21ac431800b0fca22d44279405263e2e4c13393df061218c439b85311caa04ac2bd8e41031e2e8a086c10d292909b613687390c611ad600f8f048d633b84a078f448d5b007c77c4697882e29e2348c5e9087a211c14081752c1a19447b5873323151a3631285a90cb2324c8dd8bc2890f121c7a4452b91be218c427886b116a0f7c21285a90baa4cdca02862b0a565cca339c5752f49191ea3393d502ea3a1c78742b1a30a213c15894668c6758543e095c08bff055c3858501031617fa2f8d3670c9517b61988ab48b6f00dc775450faa5a575a088c11902223f2a183c7190f4107962ea82590106109402091cf04de)))) (q (q (ReplayFast.packedGroup 6 0x161cb4c410981a61ad2070c0090ad2038400f83df0012135c069842511be21ac43188b5109e04247708eed2cbe5632084c5ef084a10ec08480371e9104262d485d50d425012070c01f07be148c069800909d6016c0d885fd084a03847708eed24a24cdc4318043109e501400096392a1e163ca1840e18ad2135c35c843b0836196c96783a127fe0a7c237866481a7034c02083df00b6007c070979f1e01038606983df0012135c21c85692b91034e0c2800901c2105400f80d300b606c409b80d1027103860708037003e034c1ef805b036209dc7a28f29296a21ac94f8f370e8e04dc72340d38872002426b840707be0384004805b0362007c212841511be09dc431884f01a604240668ee12b1a16340008aff079e0b7432f4109803e038401b8ef881a7237c435929f10ca1f9493c801f01c2002420a827700b63b642c380371e523cdc12b874725fe0a042fd8e4704164c441fd80472f1205d400e80d31e1d0386b1280e081c705ec43687fb1dea5a4477b40e1803e038a004c0090082007c07093371e0903860048041003e038402d83df0212015c2d194df04ce5e7cbdd8f628213016c1ef8009084a5264431884f0a42168c8c2918904ce010400f80e12f3e0424bdd8f308213002402d83df084a5264431884f230a4624133852110ca49e47c580410abe007c070979f04ea3dac9b1901881c30024020805b07be007c070979f1ec60af47b4833b20b90386004805b07be10943674009803e3b64004801f1dfd0026004801f299a3c1402d81b10012038400f83df00a6157c21295d910c6213cabf810910ca3e2c7808f032b0e3bda084c0d1021215f4329822c82132b6c1f793bb0b3a12b457985b915f1038600f8ef5003e014c02d81b101a2420c07083df084a5764431884f2a2211fc43287e50abe08ecba080050212197cbc7933b02ea5624778410995c22bdc54d84b304860bec17a8b0b15a22adc1c2869481c310f421283df00b65764431884f2afe168c0d885fd003e17741e88cff27e64eec2ce84e10321002602d81b107be007c212800901c2393471e9499087621943f281091ca64cdc019800b01a25bac05c95b51c81042671e93db1c8a39449c78e4281c3007c76c801f1dfe007c77a8009021a016c1ef8425293221b43fd886b253e157c21d8047090256940ac837f02ea02fc1338299046608e4023843b02ea02fc133805b07be1094a4c886d0ff6157c0e580e110c6213c2b5886b116a007c08487d91e0a33ec2d4881b06be18c2086c05b084a0f7ca4c886524f23e2c2af801f021a4d8c77b410d821a038c13b41098392072c0708108821b5e0c78140098012007c780400980b60f7ca5a800900b606c400f8865021a08f47268ee7026f011c0148847026e007211ec01f0992016c2ac8f8b0b023bda086c01f001204347b293db1dcd08b657b8ae101d60fba086c86310be007c004805b0ab206c421280e31dd6394402386910052211c0868137826e3a0a071d3db1db1002602d855907be112c02d8559003e21947c580090a563d9c26485811e79002643588b500b606c400f842501c615f40048f671eca3da42d487372f71087e2c784630765038e00f80e31dfd06361cd821681c7007c3ae83df00b606c42128009031a1be4130931f17263c1413393df0b524cdc0718033008a087c014801d026e2a3c5c38ba9173201cc3c8879d0f2e129c5bf8bad172a2eac5cf8699051e08f210fc0d107de2b7a0c6c01f01d639447b883ed01d619641ef85a9266e00cc3468c93045e569c95e84ab251103ae71484a72775002600f805b0ab20f7c075818d001238a499b83ed1ca503ae00f805b0ab20f7c0d884250df24c7c13393df1e0a16a40718af50cc62e8a071c863109e21ac45a85a9057100261d38865001254b42e98033003e21b43fd805b0ab20f7c2128031076a00740c68e2901d60fb4ad28e5310c6213c43588b50b52038ca02418d8cb239441f68c8081d74a9c71440e382f614c43188267263e094432c8f1902661bf45b440df958607a4627405b84d2038c0c68c3301ae03ac2bb80df01c60ba40c68d5d10c64614a33817507b2213c971847f24ae21ac3d78865108a49e402094df04ce029402d801f084a087c08b85e904961634a1b85d90bae15dc35f847f09d616341d9845f097e1b242e88289061a1a6467d885c843f032c72783ef0a4e2b6a0c6c0e30082029407580df01ae007c2bb818d00a60f8404080cb29be21ac431886704ce4a7c8c292270bd2092ca33825302ea08ec10f418d87be035c02d801f01d6038c17480df1c8e045c2bb8d0f1a22010421294df088e099c43588630bd24bc4125929f230a213c1298f3728ce4b8c290817508fe168c92b8f450c8e4f541ba970d1e1e0a6c9f08163031a1cc411785bd002e08b418e92ad1e95086e20d86530d35061600f8ed880b7086c00f8273014a0adc02980cb01d6037c06b805b2c1e3c2ca7197bd030a05d423f92571e61016e06f80d70102218c8c2946702ea0f8442792e308fe495c00f8f0107c20204431884f25c64614a338175010a10941d382b10a5a526c23f808110ce489c43587af253e0f8406b823b0aee11d410f85f300b50ade075827301be035c00f92c72c1e3904a71818502ea5ef43cc8e4e84e711cc10d801f1db203ac06f80d7087a34042bb803108ea) (q (ReplayFast.packedGroup 6 0xf8402284250fea51fc11782531bda5d04805401b87be006a02dce7102b639e200dd54b0012109402d805f008a006c00496e72caa39c40ad960f1cf1021e12d82591ffd017e0e08389011d016e00d8e7d0012006c022805b1ce2056c9698e7880b7023c73782551ce1011602d9001008a34d4004405b9c6e011602f8009008a006c212925b010e3a8a022d62500120f6400d8425008a00940ef80e6808b011402d83d900120dac391842504f219740c3405b8036016c9ed8e5a80b7002400d842504f209549ed8e5c808b006c0048425008a016c86a90f91d621c5412a8ac680b70114004805b0036056c7528d351ffd016e02d80450036002474d81c71d49011671b81890089077e0ef87168313002400d81891d423aa412a97848313056c73840e7806e399a02fc01b1ce5016e479800880af05bc3e188650f8e469c12d855f29320f5c2ff401f882a100200dc01f00ae006c00492c701fe401a00fc8df07be082c08b801b07da4b1c0048057043e016c12c8d0304ce218c427918503ca007c971852108fe168c02f8d7b1afe41242f4838b17ad017e431884f0036015c105821f0a42168c8c2946725c6039c23f811707da4b1c004805b04b2340c1358267084a07940d885ef00a6020c00f815102b609240c487130ba62f5c80f857b0b6e017c80e418983121fb43f887dd11de04143a08b1d163e197c3bf87850985087e00492c707da375c7c1815b1ef5082e02b801b003e4b1c1dc405780ae082c46f800910ca218c3e19185011e46241298267049655042f4900c8417015caad80090116023c00082531ef24bfc99b900c8213104411840e384b2023c3e391a70f924a442d784b880af016c212800907be070200dc20b2002007c00480e30416016c08481e5043e01040a385ef0052359c6b4902b07be538ca6880570bd205d413385a304a2583461b9011002a0c4418a815b273a40942bb801b247a0b6c95697090cbe5c2c8fc8d748213082c800820b0212038c1058009043f035c0aa90108213016c004842507be077c0008d67266e0422105c05b242a00220e0c259270d038e1ef805b0012109492d81c1270d016e0e592c700860f7c02d86250cb200a400484250b524cdc10f800128fe094cb948c9300e6038c81441cb87be010c02d86250cb200a400484250416072c06b93372a8200047c3947f018a094cb949622843f18940048425266e588c00096d52e5103fe0ad8ffe80875e0c021805b0012109407f900107be4cdc000947f04aa404207fc62500120f64012836b0e461974bc280ff2c69061e9f380ff84a6161ca25404598560022021d783045a016c0048083084a0e9c1ef933729a65504019800110ca218c422884f280a15acb2c80d700863e0c8128d79018a528ca878539208a1a742c482aa80870024b2c815b202200240ad8151084a0f7ca698863109e15aca02886b0f5e22d494f8865108a4cdc000947f00860114aa085a901060e9c007950f0a72087c27784610b1220842ed919301fe1edc3f587ff04ba09b40c387ab0c4e08e414c82eb0b9d08b602d820b80120f7c99b94d30002522a0e5c157208d016e02d92c70396016cbc196ff0011072e02d97832016016cbc18009084a406c12a8eb6838f0954ae24185a0c219dc0c241918c42094c9c34185a0c210f423d940f0cf64bec274410d873a2b42071c02906ae002202dc05b2052016c69f900107be5894004842501c6035c084d02b1ad241847be40e381c23ea49ed90fe81c309540aa938680b7016cb12900b010f00242128081a0be09e202dc05b01a634fc00480811ffe30ac0aa80d7201a502c7bc408187b200241b587230df6003c01284eb084a237c13c93e72a1e21ac431825304aa31fc2c385890b1e2244427808101ae589c6b290611ef50206212856b0a22158c3ba87730b72015c1e6804310ba1cd4a18405b810240a4b12805a8103016cb12900b010e0024212827929a2099c12992fc80b7016c06b80810c5240ac7c48009084a0384878827904aa4422070c009084a09e461593e704a605442c3931f04fa00a410b8d8707363fa2040c08101a6502c7db40d3806e3e1a040c08128163df2040c3df281600246b0978527ce21942c387c31f06094ca86931f04fe00a410b8d3b07363dd202dc009003e109402d81c7081654543e6962880b7016c81580092a2a412202dc3df00b64f6c7be405b8012358443287c32cb2542a004c1092a820204071801f01a617bc00480e1082a016c0d892c708ea0344086408181a6007c79a80e30bde00240708415075e13ac02d81b1258e11d48b8848701a20c9c32c83d701022bac2c3823b10d6119c54d929f0f5e21dc102958b0ba21ed4af88ab681c703840718009082a034c02d81b1003e4b1c23a80d12776043619386590b52569c58140e38012034c00f92d31ee10386071801f01c23ba40698eed0a56007c06980e31dda3b84775810d287e0022071c0e1003e038c0c28f45003e034c2958f48830b17bc01b40e38d5a038400f86b901c60f64069800900b606c400f83ef01a22b8432e857515b6156471b8e4e81c7042408683d90012034c02d801f0052011c0c287231aba219442283d90012016c00f8f01266e156407180011726098477885cd2e0506160d8869f0cba14441ce8ad118c23164634807309662edc2e38c6c821b) (ReplayFast.packedGroup 6 0x13e690486d7042108e65fa837b115213a411c828f2e961dac63b44f1ab6e21fc121917304421942274c4e909df154c2ae90e889d343bc2ab90e689ab32e465b876318c1133e907834885d70bac821430781b60aa43a183068977098410744b78052083a243c029072e4d0c66e44818026083a0e8d5b705f60742239c6132f6d11ae1f4940283572c2c0d58ab688cf119c56843f187e24052233cb0b0ece2c3a22bd37902b90c865868b0b0eda2b4215ec3210579114e00a81708897310c617832518dd0c661a191be81bf037c63083191871103e86a815b1e51102e19e8b9287c300a49f143d9a23e2ab47b043d184c2186a1e7cb57165e0a345a343cda7b6032a1dacb63169a2d4a0aecad702ba474c569432986520cd462043b1981630243b68bee87370dcc081438b861e054c5fa833f066631721c4c02524a90e1e571875f15cd0dee60c974b19761d8c631436b8486088498f4307860e4f2c3d0432d87023182190c32d06424ee2196cab1065a2aea18fc31f1876314218fc31f06620c94620431f984a0c7c616436589aa2a6a1afd6452bee1504ba7435ba1064ec21abd745187e0c6462a434d95662ae418f833115610d2613082168313062480a41d190fe0744121434386e60dbc326415382a6407a0e8d17303a1054e1a181531ed10d0e0ad814f21110626b6d81891eb109a67ac82691eb50cee273813e86571d242b987a6863b07a464042f1997232d43b38c6082a7054c78d40ed85e203b429f8c3106423112187cb6316720cd45a942f186ea30a407642eb9b360e1a174c023292d0b7622b84530975086610c8bb4859b0dcca6d42bd953e2a8418c8aa284332f2c3b18bcc814710ac01a8021014615441f394212952086443142bb850210f4326834922dd0ae60ad9012856f0fac73a42b5884e09e2158c5630ab24502155cdfd1c66363a153c02508560f9413e8d812c710a7e12a82788533056cb27428987ca49fa13ec0251aa109ce914864884bb59ac7a040aba562036400e40a1883e098c0558161014102ae20f878a800b0bc48d580052779029e00485dd0156505c20f8265005a051c05395bd02ce0ec46d290152a3609746ca905b20fe3f5c84282490ab61f4c7c6425d8156546ca0b80a702ce00b41328da5073a00240bf85dd083e0ec4ade825d202a1b1c16c82c705a619b433b86c31b5a385c0d482b30fc605ec5c58b8106422e4212ec0ab045a029a124c47b2b22142a116c02d04ca56f420f85dd268a0afc6c8863d0d0219bc33f840e84370984b7e861a8313054c78940ab815606220d7d2051df9039e0c1832a8157086c0738273014e06bc2bb92c70492106c00485dd015613746ad8163296e0e8422f901504aa08b42ee8261263e18f430e422d8b0e4f641dd8de4815701042188273014e4b1c014821b04920024136841b04c24c7cba482bf04ce18f4055937b080e1f3c11784d909b61f0c1098aad1bca567a10dc273281606be13980a7035e00249639022835f0094124800927b606bc9a0827d1f2d06be0d7808927b6033405382490012405412a815506fe2ab479d87c9253e0f6c3d6858704360e741168fcd2cd2156c2e38acd09662b4a0d7d3db0012029c124825d035e42dc7cb87c107b60ad212ed3db014e092400480250836405412a8aad0f82461412e84691f8e09f69cc941284bb002405382ed04ba3f1a139c00904e6401213bd5510f6109d68d982a684e7002473b800927ae09b612a901484d735dc6b9868a8337066c46a42698aa63d820d9c021036509760208009285a4b5c83f40a7814e09260049004814f0024053903a843f105c2ee859d27762e4c130861d0c421bbc3299392814f029c10f85dd04ca00c49ca859d265d087e124821e814f002481d821f014e09260c48009202a09540ad8364814f029c13291d1282e107c10f80a50492092e0678161057d0926132841f29ba17749a380e504fe04d4a38423da68e099c5d340a7801240ec13291d1282e107c10f80a50bba029c0678161268e18f417183a0814f194c8e8821f0012029c06383db213e447c1c28561268e099c09a95e920d508ce9eb8e7680bf105c21e859d0bba18841ee93bb00624e9402f8212843f002410f422d873a05fc565421fa7b63e02053c0a7268e194c20f85dd04ce18f410f83dd0841087e00491890faa1f4494f88530a420994013841f0ffa027c31080c724ca1cac0bf86a3053217042de8c6a814f087c3298027083e002430592130ffa027c0a380c7014e15f4119826723121f543e8929f10a6148480a926502fe08b414c822f0b8208e4904931a84732fd41478c732eaa31d2119c60b0bba092a116d14f217a45542aa87d2814f107c013860b013e031c3fe81470ca62a342ee8009087211a41aa83a109be567c6ca8e131b5a38aca9d8561070a099c053421f8ca618ec10f91f904c60dea10fc21f083e1d44234863b04c6107c2ee862128e20dea10fc5dd0c1618ec125420b8de61b0cacf859b09be114c22b87570afa0b04920969509750796025807883bf47e45c9418d8056167428f826117260c440c641c7808a2f7a0bfd0150a2205fc84841c1848212da0c4c0091df9061e23d84f11d65039e0048f8080bf21fcadb85850b5a301410b4045859e48a491b401b883e5ed2004c009003601141a6838929010116004801b0042))) (q (ReplayFast.packedGroup 6 0x19420f91d104ca1084bda80c70b0e16740c2839d01fd06161759133222a45047e182dd2166594c000979881ff019405191d1018e0bac2ee842104ca107ca6e85ab06720dec10583a880cb098403240bb9e5603fc86f406da1ba3cac86896a30511019603680a300ca077c05d414f80521eca05dc0290176102c1a440bb814e00a481c850b02b901960ef80a3005201b453d93e32c8e177428580650ce216cc328827f0cde19b4014939d002a3642032c5dd0c4201840378073082e00a400e820d00ca1302036c0a70bba16542ce859b00da02ec12986170c16080c15a814f087a11ec69c8d74829f161c0a7859f07022b4454d90f3238e48a4b4b40bb80da028c014833d087a011c84180bb1be602e40c286c3288e070403b418581460cf4036859d014e09240c283390afa0bac54281e4867b077c053806d0b3a028c2ee824906722e4c0fe833d048205741b08398867b05745c9802906770cf4107433980521efa0f6c3810895079616e81e480db077c13093db00d901c686e8f2b21be4344b65908e80db07b42ce806d014601c403980630052033419c81f3096e113c106833b097d0ce62ee80a70b3a09240fe814f03da161c03683d717ea162412a8efa83fb44cc7ab9115054e3f0a0f6c261241201b40518073096d053e86e8f2b21a20a9c7d1406d8146029c0fe814f27b601b20f2d13322763d5c88a96cb2165053e2ce82530c16080c15a91db238e01e2036c0cd029e028c0fe859d0b0e00a4053806d040a01bc1e6858903ca0ce42c781e9076901b605385870b3a03340a78581014607f42cd8595005212dc1c381e703b607cc0f6833d0a6601f4b41804921fa01b40f2818917e6155c2d74387814e161c2ce80cd029e160405181fd0b3616542c481e50716163c27381dd03d207bc2c841e59eae31fc27c414f814607f4014814f022e182c10181e500f9053e053859d014607f42cd8595070e053a1e6c1f324e6131498080f924e50e1e030806f00520e8c10684c1067711549c14239af0e43da106c4590921053e1ad8029096e08340f381db03da0cf4299807d2d0631ec0a7420d86b60b74014823903ba07a40f7853300fa0cec63d820c829f2cc40c483e51e7e41a40a790f6841b2cc4aac820c86b75a346f042dd9d9e44ca124c5dd07fe18246ba41fd80524824ae584ba81471774051839b25a60fbc12481fd0ad50ad68998f57222a0ad48a042498836029c8e8941704ca059c93280cf08f6092428286c10d86163c70541fd8b36165405192d307de106c1cd80a70bde4f6c06581f90d8641d41d48ae083f3032c1c3920921e60062098c1fb03fa04c40b840a38146087c1f740a383be0f340fc80a30bba0b74210839b014e0e1c2dc85dd2c8e0d6c17d82f304210d6e36984f1073e29f41ad4387870e17368998f571d86403c01c8fc28b4f0d9c361843d0c3618ec05f943305f656a21e6c1f90bba0b7421080d103da076c065843d03e6028c8e491c7177e2f447e791f30d0a130c05f8011092107e605185dd05ba10841cd80a70bde0f342d391f903f217341298ae515c62b2c3b684f88b9b420c21e861b0c7602eca7f924b2b51169e1e680a30bba0b74210839b014e169c2dcc253070e13e22d3c0a707360b7471485a7079a028c2ee96470b720f342e645b985ea2b8c2e3827685eb0bd427845b7a02a3ce480c82b521ed13e6899913b1eae45042dc901e8147028c1f7829d895a4eea051d2090bba0b74210839b014e38a41e685cf23f213e412991c3014610f48419287283e02ec133834d0b6d028e55a834d053a374c7d590151e72440c80c90f701463a9a2e7c3cd1c520b741cd85cf21e619c48e491c70b662b7413b85bd15bd173e1e692090b9b0e6c2f7801995ca2ad45738acb0db61d8c00c44f9a41213e4108866f2b6e1d5a2dcc15b084e4e1a2dbcf391ffe46dc75343cd8bba0b7421083cc8b4f323c62b85ad0ec632421cdc3d71c52554216ec0a70b0e16741f795510b4e16b41cd841f23a2505c2d582dd03ce033c175847b20b216ba16ec39b0b56107c13294dd014e161c2ce85ad0b4e55441f7858f0d860ea437982dd2b3d16aeac9857c8b1f03a42d7974b18b50e6e05385870b3a16b42d3955107de16ac30483cd07360e1c82c83a8870f0e1c572439b879a16ac30485a70b3a55441f785ef0b6e18e431d91f903f20e6c05e41f983f206c42c745b7879a029c2c3859d0b5a169c0ae45af990e32143af8c8287170e2c0f482388b5b44cc89d8ec3222a18148a045819a2e37846fc8dfd0b0238022d5c59d0b4e55441f785dd0a0e10f40228d750eae040c34086170b56074403c90830b3a0fbc06881f3232a4e0c32145ab8bba4fbc6ba91f9014e16741f795510b0e311c2c445a7a412572c98d859b21e648242ce955107de161c05393db01962b9456585ed0b11167e80a8f392206406487b80252f0e57ea0f1c1eb03c6130a2c7c57d05d62b6a248c0f90921162e90490f301d9162680a8f392206406487b8581804a57ea2b5c41b027914ae42695b705f645cc54e41f981962af45658ae503f22b8a285d20906910bae175850b0a565c4485b456181ce5bdc7cb428f98c2301c1478bc88a83137c5e9453f8046009471f4539819614b640696e1209a1dc4589452b8ab6154c85a451f95ca2b6c3b78aca8a17158c8638557217d) (q (ReplayFast.packedGroup 6 0x166c31180e901460f5c0a7813d05a608b4303859d0b0e05760ef815c827b029c2f78d3f0032166c30a8607040e188c074861300ea053c05183d70b3a161ca6d813d02bb03342339115203e403c0648f56829f1cac2be82eb0dd20bc40a74153819a2bda0a7c28f201d04f6ade82be81d317bc69f8019019e081c30a85dd0aee5bf49fe8163058e4f62067c59b0a4a1caa051c5ef1a7e006430a82070c0e188c032859b0145032612a91048147140c03c40658bde34fc00c86070c2601d430a85dd00ca56dc43f81bd29b61924110824300a20b1c5c983a30dde0aa46c840658b3a0fbc1cd85ef1a7e0064303861300ea01940678ae080cb17bc0538d3f0032185410386070c46184c03280758bba10f423d81c71ae901962ce86070b0e077c1f7839b0a0e4744a0b959302ce03a42d6831d0ed23162031c57d05d6320200cc5dd00ca10e403185dd019204f40648075003201940518047281e061c14282c7073d028e064807501460192064c0c900ea006403283d10c220e7420184390ae24b440cd814f2eae054a0a7c57114f608440a792e903b658020a9d6012739032603a801900ca166c124861721e61b0c3a8874f2b3e02ac25b80ab00520bcc24992b1073e4dc422781f308aa116425f4075a7b601d403284690736006421c80a70bba032421080cb073a15c40ae819107de4b4c0a9817117ae075a0c8ce2915ca2b6c571876b03f905768e390f323860bfc338884b2a5503261cd80650b2a16742cd83ef03f2075428340758032019421c85dd00ea057417d80c90c12184429584f10332169a0aec07508060064032815d0c12184410895a905e60a141cf81990ae2169c9d5415d80ea105c1f7801900ca10e42ee968902ba0e6417f8bd082bb177421c8975082e0fbc20f8403073635d43a7959f09160ce406cc19926d901d600c807505f60daa064c5dd03a101d620b83ef003201d40fc86110816084203ac3d100ca10e42ee8975082e0fbc20d841f073600642cd8d7521e61d3cacf80c9091615c40f1951d1e39006603284390bba0064031c6530e9235d41e84019a7b61774031813d003207bc0ae807500e6029c2ee8063084203640148065082e106c0c881e50a16115a0c8c57125a25d5c0fd415d8bba018c09e80d9083638a400c81ef047e090405385dd00c610840328191019a0794139815d0d861d44a2392b1285d09ce00c80630052142a0c8c4030872045c2b892d1033649d4246939c82a744cc7e18f5702a610ac0c841ef80c60f8400c40d987a2018e9ed801900ca07bc00c8065087217744ba8d75008a1d3cacf80ab00ca16542cd85dd054e019421c85dd12ea35d43a7959f0a8216542cd81d50b3a036400c80a729ba106c031827303ca03341904273a41212b4240942a80c7122c21c85dd1aea029c2b88117096e151481c92092b360c8422a8063089d03669ed801900ca03640f7c6090147028c234859b0b2a10e405385dd23a20bb41d08355018e137c2a08d471bf20aac6d340a38b3616742ca80650872029c2ee83a106aa137c051854081b3166c2ca801900ca10e42ee89751aea01143a7959f03aa02ac06c41d58bba107c27b40d981b2019421c85dd008a25d400c80cd04c20bda07dc1e1041d036603284390bba25d46ba874f2b3e011400c81d5048208fc9ce97572562460c24780d901f5075600c8065087217744ba854103aa185c1d041d5887217744ba8d750e9e567c2a08045096e0bdc90481d5058601e20eac02925623f4c22781ef03aa11642a2421f81ae42a200cd3db00320fbc038d2d3043d00661cd85dd051209cc0fc842101962b7400c826115490066032839b05da2b945658e290872029c2ee85ef05be0064156863b03622aac145807085bf482417a8ae30c761db4555828b201d0ab65728acb066a2ad400c82df0c762aac1a782ac83f3019421c85dd0c1207e48e894170742033c0f481cf26fe15020fcc6090b3616541cd8065014e17bc0fc42738736177413984210a0d09ce144839b040609ca144ce290736019421c80a70bba0a24210833d019609dc5658ae506c618440fe83a10a3e1d8c29b8ae686c72b7410892090b8e2b8a19ec39b0a0d07e60fc857f07510a2603282890c1211a430586348513166c2ca80650bba0a24153c61709ed0a261cd8273a9ba107c2834177859e0d9c1b18272823b2f5c0bb406584c2019432985dd0c3633d49f78975008a0a9c08e82490e86567c055859b243612da08ec0650ca6186c67a85dd27de25d402282490e86567c15380ab083e166cb2d8da5067a04745a0837b0a0648a4144437b81560784250848108b90cf603286530c3633d42ee93ef12ea011412487432b3e0a9c05584b703c24efa055c029048202ac9ce411d854e00a403286530bba4fbc4ba861b19ea09243a1959f008a107cb2d82f7019a011c03e833d0f5212ac24f811b02390cf6066959f060a12c4252811d88ba044c15482830352047217bc02900f60bdc958417782ee1eb481041779ea23d347a78ee302ee3c4219cc0d115c10a9e03286530bba5d341f7839b19ea107c9ed850685130ee40b98cc68417511c36a8fd281930fbc0648ae080cb098403241c1a1ba155c8704185822e130a032c0650836537407fc41b0bba2e4c98f827f0c7a4f841d040a39a8e345c6f082a71bf1019605180a70bba) (ReplayFast.packedGroup 6 0x487c998821083a72a6c568828d155d07462f182610c3d071e5618b0d064a2ada0d2c3ef16c101960d2826100c9070618097aa80cb019400c861b0b362e4c98f83690645069620f82652c65066e3ac8753058219bc9204191853a38a20bbc3ff2ed905765688331156d053e19d8b9280cb186c2ce955100c9036624580d8807300e4818413d95ee2c2c3b28b0e826b178c10d413184c20afa096c41b057d04762ba8668821f10bc6334107aa360b2a03ac68100e9036621d80d88027004c10640ff88220b8a07dc41b261903a6b2c965681bf106c32d409d87da0272064c59502590036042800c814f095460d40a387d2330a03cc3e52ecd01d633b823680e70064b06407180324fc2037c02d265d01b6025822280c70214430405fa26a41cc8d58fba80733bec0a88fde803301c402f80390bde34fc00c80630efa194c2ee843d10ae25d46ba806d00524184b84839680db00e42f78d3f0032018c3be85dd0ca610f46ba848507de028a02fc0390ca617bc69f801900be17740a7807500e60f8202fc0390bde029c69f801900c61c64329817700be01b42c385ef1a7e0bec07483971bc25a349e880c880db17bc69f801900c6081c30a922b041d017e309861500f2017a031c5ef1a7e006401c865300c601bc036807380521774130931f2dfa4ecc13f801512ea4e72036d3db0bde34fc00c80390ca601bc039806d07361774031814f0e321c8c0658065277638a407593a5095e1e9c2c2864127e604c42724073ab6e21fc3bb8303250e45cc110864880df4f6c03183e100de177401c865300c6053c0ae406f80c60f8401c85dd0ca6018c0a793db073601d414e850680c717bc0538d3f003200e439186530df6177430a861304e2018c8e89417028e01cc0de806f01be03fc03c93d100c203ec1d140ffa82e474432985dd087a030c32580fb015e0e8a07dc5950ca60c1c0b64079a82e092c8e8406f80e6018ca0b81470bba00e432982710bde029c69f80190e461bec360806f2032405418d910280e7018c2ee80390ca617bc69f80190c26081c30a859d0e4601cc21e97b51aea0fbc0e9807880e717bc69f801900721c8c3298063282e01cc9e8813502d9037e6fc8e01063637f2039d41723a2184c30a824a80c74f6c03181bd040a177401c865304e217bc0538d3f003218542ce85870e321c8c09e859f00de017c074874b0f4e19241b482bd021e07a4066405f8b3a0e6c065805e80df1c64acf81bd040a17743298271040e18543c687770c92088494380e906d20af4037806100e60e8c10684550979018e9ed85dd0072194c13885ef014e34fc00c859d0b0e1c8c09e806301be03ec2398645263d03ee2ce83d70bde029c69f801900721c6439185dd0ca609c42c3813d2b3e16546ba87a70812126c253845d060e047206fc2070c2a1b549fe40638bde34fc00c80390ca6081c30a80790bde34fc00c82070c2a03ea01cc03900c64744932941680c7018c2ce80310bde34fc00c803924560d22031c06301fe018c20d80df0bba4f4a06fc5ef1a7e006401c8615040e181c0bb839905e60b8203cc079019f0b0c9fe4063a7b6018a051c1d117a1018e2f78d3f003200e40318029038e17bc69f80cf0031018e242839b07de032c571805f15ba171c8e4827680bf0fbc3038ae0807300e402f841f087217bc69f801902560bb40168063099d017e02f81070071017e01c82ed0bde34fc00c806303aa00e403185ef014e34fc00c85dd27b6017a036c2c705ae090a02fc3ef0736032c56585cd00ea183c306819100be48e4571405f8ee21d9c56d845b15cd00e601c80630bba053c07f85ef1a7e006401c8063005a071a01cc06d25a601b471483d72776105c2f780a71a7e0064051923900be094c30793930dd21bb423d803909f201cc233405f80da028c03185ef014e34fc00c80df2f0610f42f78d3f00321774adb805f29b60b1c27840df8d2e00e691c95b7200603aca6d853922663b0c7e180391ead01b69ed81a50bde029c69f80190146075c129860f056a16dc03a80df0a9e01b41c08ad10aee033206fc253056a07fc91c80df019a14b48fc867881bf48e412982b5040207fc06f81c107022b440308073071e08340c240df856a48e4178819b23f2037a0ebc063034a106c2ee80ff0c3906969ed85ef014e34fc00c80a300c606940eac029038f2e4c3658348834b48e4117839b07de56dc06594db15c62b2c5738767226644547618fc300462d720cdc2f115ee0b3403781f6830f19c433f872a8147018c0c380632d6a4f6c03185ef1a7e0064051860f07c206461cd83ef01960d8c54c40a3a7b61774031814f0146018c0c3c03127c505760658364829f107c8d040a387c201d61cd806587de141a031c5ef1a7e00642ee85950b36181c30984f70bde029c69f80190c26181c103859d0b0e01d403280a32472053c0c3815d23a2505c030807300de0e8c031820d0a26130a0c3c2052472181c10386150b3a0f5c16e8239030e4744a0b806100de0e8c10684c30a2615f20c3c0cd057a47e4233414f814606f42f780a71a7e006491c80650c0e16742ca858727a2033c38e814f019203a45c991f906d21922064cde11b7a37540648d16829f0f5c1ad8577022e13140d28184827b3784b46858081d302acacf40a38bde029c69f80190c0e184c03a82070c2a))))) (q (q (q (ReplayFast.packedGroup 6 0x512445288af28b208767a685a914aa585210dce4b0c663ae2106c2eb15ed07f612b901483df15840b5883314e107963dd84b90b0e36320ebc25704be2aa2071c15b01c507460f7903c81c3055405380f50b9203820dfc45527065e9c23e41b784de2b620c8c5d504de10dcaa18b730b7a18b2034c069080d018e3eb8062830f009412c92ab2af905f60df8019020a064439b817d09d2154c0c381d700321d74919817b082e185434b90151d8a0e0411d81b723922f720c3c4e9030e05ec20b875d003240541c081b72d5a33442f1876b0c3207f466741bfa5a605ea0c8c10503c9061e106817a820b086c00c855702fa1cdc3ae8105037e0e740e89092820b00642ab875d020a48cc0bd8187258e1d740c8821d196a04b42c991c9195e171c5e44187803205ec2ab81050eba48cc57b85ef1a7e061c10e80c500c908763ae8191196a04b48e391c90b622f242e08cb083ab12a4259956c820b00640bd855701d61d74082839d082e1d7465b817d020a2bdc3af873303b632d40ea97c521e612842cc83c082fb1d740be421b81d605ea082c75d020a13520ebc17b25a605ec106875d03ad083620b963283fb1664879417b82f640f40bd81ef801240ca0f6c02307ce58e20dbc75d18e24edcbd781ec82f705ec00781b703de07940fe875d0a220e7439b841b003231c4bd7875324661864337867f0a1107f60f2873708361d7400c8ceb073a144463841ef836e156c007875d0afa06fa0dbc17b001e1d7400c90bb0e6e0e740bf820d18e105ee007875d003206dc0bd841f03fa0e141008737073a07ba100c009003240da0fec00f01ad07e6bd787530de60e820f7cc7104c633aa0e8c32d213505ee0db8557001e05ec20d80d703de35ac435889103a235ac43287c3001200647aa8009155a095488341ef801e06dc0bd801901ae106c81585571ad621ac44881d1ad8a1bec0e8417b801e1d7400c857d01ae35ac0bd88650e6e1f0c8158f05295641220dbc00f0eba00640db841b01ae07f439b8fff073a144463893b72f5e48cc6758619041207ba0fbc0091e5507be1c1844a82f7155c3ae817a836f003c3ae80190afa06da0dfc39d0a2231820bdccb903de1d649db96ad0ea648cc1c1837906e6313c36c919d02f62e920dbc5570eba06fc806417b82f606dc9378009164220a425284b110fa329c4668ca283bf002480141bf8e6e05f665c96ad246604160cd919c801f003c81e800f03ee04140c98f010032003c80c900904aa002489f842904f2443a082c21d001e40f40fb81050326003c780801903ee003c082817d203206fc0049134837f00942ae870702b6077c1f993a082fb064c7a291212032435c84c927d037d0416007903d001e07dc00c810502fa07e47b1417d820a413c0fc901917e63c5c26682e4820b40640448bf302fa0954004808f0f8621940df8105189a44d20dfd1272a6244820bed01921ae43d48778429004a077a082c17d22b9003e110821b083608040df800f0e6e07dc3ae81931dfa405400c825504c20412110c21b043b106c09841eda46607b41048618843706fc00790150436080439b81f70eba08740c98f5904d2570c4788f8b07e25be210ec737043a07e47ac421da02a154cae188f11f16501cb7c421b840206fc00787370eba006480a821b0eb24edcb56875324660b0433782b303d9086e80a825504c2305a106d3b7172506fe802800f8eba006400780eda76e5ebcaf78250801f06fc00782010e6e07dc10680ed0e6e155c65c8009161e3a9c0f9838118e1083602983e707de32720dfc00f0eba0064106841b037e4edcbd796ad246633ac30c8009041207b487b420d801e155c10084330e6e0024886953110d62244ae190f6837f003c10085570e6e32e40048b0f03e631c41c090f6834b00248684197818a088a076c0c5161d003e00781f70c6e3bd2007c0ed001d04166758c1681db00640fb82010e6e1d7411087370866155c10d8ce704c2106c5c9944b0262074437782a91b31003e106801903ee080439b84330aae086c3ae8fff001e094c8d48ea1018a088c0628029008e045c03b91bb1c62332a007c00f040207dc3ae8019020a1d649db96ad0ea648ccaf782cf032e19bc33f861b01da16c40df858b040a0692082c3a50106155c39b81b1197208b40148dd7022e0f5c25984a709362c9cb948229199e329465681051956332c4318693089a1f842d2821d0cd508b675082f9234e21a40a594c2841b00640fb82010e6e10cc2ab821b0eba083474d8221818a098411042238eb257bc0cb8a868443106c6758b0e84370084224964f10ca21ac3e18891011a3ffc19f83330ee5083600c81f7040210cc2ab821b0bde34fc1068e9a84370224010964f081e3ffa106cdb5018a011c08a80290eba4eb48dd90d1047e590494a95ef037d08060f281fd03ee00648158557084e080431b8f04840f0f5c6eb4201889221943e19575155907f600c90ed0032002487241f9818602820fbc75d0bde34fc03241ef99725ab463041e5803241020f1d3b72bde5e8a0efc55d0531075e9dd974d0dd64e4a067cb9304c24c7c1b497ab019e0a1a0eaccb9174a14c4653412d85e204b43b88769199d04b61788c710eca31b2032c01900ca2e4c130931f0dde0da4bd5828705aa0b5c16181d5289604b410382a9094507565c986ef04c2) (q (ReplayFast.packedGroup 6 0x1622078c0f11df903e658a912a81e3517c001902280bf03c4006404984b22ab43e492910b1a086a001c0030092016e004903480a3426480d400380064b1c001805b0092074420c83ed076e4ddcbc0847908e245ac2fe80d708be35ac00488630616051c27d8dfd0bd6017a001c05b0092074400192c90b0e01ec06b8d6b001221ac94f80511d4e095c22081d92b0901466b5886b253e0024003c7472025000e0e8804900b6014406b85591ad60024432886310ce49e491382a504be03e41508587043a095c881910709921754b99800326523a9a001c003000e143a10ec0092362180489c870b220d03e60048559148228fc6038257220603e488341efa2d6531c22f83d708850146213800900a2094c12b91c1251e3a9c881814703d20fac2a884c90636290451f85f5293503c68b3852f28c5016e024805b00c3002477d405b8092002412c806100b6074421380d72c5203c20f2c009258e3d3a030c1d10092016c0c28117247e4b1c1f680091eae345c68a8f4f1dc615ec2a884c92b3a0214520947710ca3d547c5927900c212f422f87111e710736213844910ca1f0c00490312132404a0c2d2c7001240c4071901281e34b1c818405b8092074402d80f100123d5c00480d1084e035c2ac8af70aea3d3c0a1d38f1e7103c6024805b001203440e8842701e2035c76182b1004232fa078c2590012109c06b85592c5232fc57b80210aea3aea02dc04900b603c4099c0091ead03c6024805b03a23a0421380f081f31754287405b83a2012402d960f22e20f5c2138009088e21943e18efb04b24b7cb2a808e80b715ec07c83d7084e002422388650f863bec12c92df00b6023a07cc427001203e40048551056e320207ccebb1e9e03c612c933c8093012481f40838daa14f203dc4192eed012603d808303fa01240e88051883200c412f830b015647046038161039e030c5c485270a52300c60b801301f2386c1138051003902ae20c825f061607a48e040839dfa012473b9617205d01b60ad81e48097056c025406187da17a40158013092203e400e868508e231ec1e184c507fe1b54671864a80975684115404980f60edc0fe83ed00964bac20283ff258e01ec08b806d01060a4c2388479005602ac343867f0b0a12440c2901507e24d5c0f08215045e1b5c8dd82250482012400e831900c220243e1808f1df9018620283ff05364c9c1ba83570e9648f409987e2809310141ff81170092018495883431c6902ae1f6804b00f6045c0e892c7247e01b4041829308e211e4015901507e20354248818503c2085436b80ab01e2346a055c3ed01564bac20283ff258e4e940a18f591dca3d34264870b010a0e9ca5f97911ebd050e96380f188be023c3e391a7097240ea055cc7b24924af2025c1fd00f6045c2cb92c707da48fc0368083052611c423c804b2e924e943fc83f1049e4e6c59f404b80f6045c2cb848300da0efc2c383ed247e020c14984710056080c03e804b009202ac24884c2815711c423c8d73274a410c3fc80ab087e1b543a18ce30c9102ae1d092c707e2405423c83ed00564e9407884e707ba1c2c0b88b7480db4a241f6802b078610141ff807b022e48fc9638597090602ac04184bd002601b40fe8117098a12f40a18053036207840f78bff17ce56c40e641efa02a161c10184910d021a242c180f10e16326c66485c317b503c67ac914f1f8a082caa18ca1229902ae08b8b1d01062c940a184bd0b862c6410184910d1202ac650941a810715ec821407b9fe601ec1fb80f100f6106404192c908ea161c9608597202a095c1bf8e7704765a1c37d8d73208635dc9c4408381e201ec0e881ef043a117c1de84a7207613242aa8caf148228fc041902f180e10b42f985f707f9087681d82a5205e531cad384c91cee41042d48a552c2107be078807b03a20a94ab6845f22d6161cad3903b0aaa07bc947814727462224948821b8f7640520f7c20316c212a404141ab95065f4a078c1d100f64ddc01783ed22d603c48e08229160606ac258820300fd06ae57085bf161503c67f9937703fa0fb48b5859701e2097c5d88bfb0b96325c60984b1090504fe0c1888481e303041f6916b08e200bc03081bd04060e8c9478bfb182212440788c0317120f2c0c18fb8812b56f42b081a71711020e04a901502b22da203dc1d100f603440418415027e392c11d8a9b08ea06ac0fe8aa8827f074403d808308ea01ec12c80d115520744041841503562a6c09f92a48357080c193413f80f6096411940838106117c77e82590356585c81d813f1d2106ae10f813f2255020e06883af0106392c7918f4d1eb20f8c2aa8aeb15c22bdc24d84b509662bc45378b0b089a1adcafc408384b203440d5808327ae3a447628e6302ae15543e99014835709645548eb9043e44ac11d802102ae15542648a9b27422bdc10181ff0e12152c25981aa81070964041842d27ae3a44762821b0aaa570426485d30baa1f04765885f057501ee0e892c700f6117c81d8efd04b23fcc09fc4c902ae1554a49407ba58e0fb401581d125120f0c1ff8403080a088c066821d008a25d409f83f900f608fcb90413f819a005c02481ad03de05cc09f4229a45206f4576421da58e0872111d289258e074409b821d8b0e569c81d9041043a088612c8efc843b17541109449114a0bf410e42218baa) (ReplayFast.packedGroup 6 0x2048758f2d21da439c86e92c721a6021c1a54081831204cc009940f01023d747728f4d1eb23d7c13792c704ba4cd2040c1890266405412a8013281e06440408fc9225e452c36692c722350206009940f202a09540c88571022e148c0d880811f8a3ee4963834b1f65020612a818d028e023c04087c8831b014c0c68195239e40ba0cac26f04aa1f3c3ea9279253e54cc19b82968323455c898914d258e555c88e418d96d204c458b4189a00a40540998013281e063480a815b04aa41040c4808e831b3d747728f4d1ebe49ecb6041898f8246143e492912d823f248e7912e826b41048178f810d9a408a099c133002617a409a81330026503c8079159229e44cc7b08fcd04b24b1c218832f07b104d62f48439281e1d249aa8d852e9e09fc09a8841046a122c0ae86750d061a1c1354135a6aa1d242b8914b1eb2439c707912b1f8a062409a8259264a05d40a94177886208c20aec1950ae2159421c835f255a1b5419541358ae215943a486b3072a5abc16d4133802615c4a07903f1dfa4014821902f1f0209643a4935508623f840a885e9011e08c43e041319072159a009c0030026031c05040b9801244e205bc0091ea9010e6b7818c8027000cbc18043002604cc0048c7f0569010e0018013043a02dc05c8efb0bde010a05cc57b003222fc1f281b8816f02dc05c9002816f02dc77d80b98bde072a05bc019117e17bc01281cb00ca02dc2a8829f203102de15c964e80cb0a7c8814013800602dc88f8f61004a389c7159155223e44cc00c915b07b616a40148065018a011c0cb8115275a08bc8dd823f1146332c94a8587175202e49d98531071e004c65440b78af602dc20d8723054604c205bc0b720462f5c77e9005202a095481783db026a242205bd0230af6045c00c819102ba063c02392fb03f602dc103900507e2405477e840904aa0e24484845f0b0e05dc9d9878f048a12fc009814482bb0fc40ae419187e203140aec15d2cd63cb47af8f4d28ba3b920aed005205e542c3e091851f02473c82041358b0e04d20a9d32d011d02b61198f78807f10d42aa84c92b0e00fc44185d52f1500fe0c184c92b0e0564441888b230a217cbc587fb285a56b405685350bb2072401f950106ba0df2001c0030203077c80240f187be0f9486840e782022ab2051c087099215440254081916a0642001c00301020874001808120450256a9e87c129c1020601b815d1f0e039c040809502ba074473e83e7006a5e7c0784081812a057407381d10146109cbbc808105d23942073c15d006e3e1c0e880a3012a05740d38009228a00dc0a98575083a039c1854153806e054a0d3c427240a059600480811ea5039e0b280e7034e2e942ac8ff882bb028c0ae841d036a00b4bbc86a883fb09bc03c41b5836a02540ebc03703a700247bf41b583a60744051803702ba06d480f41d383a2028c04a815d240a15d4213858d07ca3854ac6886510c600044229185076602a422f938b01cd06d612b825f004e4814ade81a701ce2e220a9c57502a6156406b41ad80123b8a0aec095248a018204ac095207d023604687c12a7a406a04ac0371f02075c04a93c90146057420e8bec82bb07f40e881d7012a00dc0d68183279210d41169513252216345488aa915fe180480a87cb041205720d6d46f1d2102560e880a303ae025401b8f80812b06b401b81fd005255240b281a70ac206d404a41ad951200a401b8221044a051c11c80150b1a2aa41208aff2a9e06b41b7820303a509065488efd030650a410f4239834e1584548422595122a04b338efc83af075c0518225006e08e4bbc8ee484735de4116d46f1c9508960128259011a1f148e5962083af028c902945f1df903c61748e94814703c4051805a81e340fc051c00303a203c40eb80a3044a08e48508bcf045a109c6b58863230a09047da9057224a21ac94f91b10b0e5ad4117958b21f10906bd98183224a56ec056423984be09047da80c30471090612f82411d6200d41f5907706a61cea120c0c704732aa4116c25721f1089605181d7000607441128009084e035c115d38f21ed08960e881d7014603c411281d10aa2000c0048ead2aa20fbc5708c81018607a47d8870104ce41da112c0c7122e0892051c1d703a203c401b80a3045608b211bd5bb227108b67c184272b1a01e4000826704de5e649a390c08457028c01b81d703a203c41158427045a5aa4732422d9cf2008c0f683e72d6e4b12115c009018e097c55482572205089648a850f04be026c55481470bea0c6a051c1d7044a03c40e884270aa200dc11580a31cad08ae1d2959d10c61324115409f805a097c54a809b0bd2027c0b083ff1b22386c3378d7500dd08960eb81d101e200dc0018225084e56743ed84c910c608b47bd8233884e54e2116c3a51f2208ae03c81d924210896063855115ee15ecbb2822484531cb458641d78006075c811421b898a086c26141d7806e3e040eb946f1ced075e00181d72045089e895901504ae16341a5914d04be2a5404d85e9013e303c0b083ff1c3635d2031c3a500c65eca0ebc1d7207508962c68aff161a4d5c5cd41d783a200dc0eb8f81202a04fc7f941d781e2031c0eb90148437114424840f181e2000c10d821c8447002479f421d8012408210dc0f103a2000c92280091e9e5674432927900123d3cb35858d0f76))) (q (ReplayFast.packedGroup 6 0x16291800b258e022400783f1202a095404787c7234e1f048c287c925220fb408b857b052600ac546803d00da3f140029189043641f413386d5002a020e97883110a7900f6291800b258e022400783f1202a09541f681170af60a4c0158a8d1f9200148c4908104ce4bc4188821b002a020a005c03d0016077a046c029273a01da032c4251aad00f6802800b80160874811800b801600f49028061007a06bc005c0650016503c01b8019117e009401e85e304c201c410396a480cb00f400580370836003c22285e304c22e4c03880490c0e15e480a93e104aa081cb3d400b8052003c005806480df095412c901a8017002c00c80f0801700f4014800f0092002c032c0cf0cb1002e00c826d00163ee4aae8fc8801700642bc8029151a2ab43e487c1253e4614005826704fe09ec8c48297052a37e48978375045e586c2c683d7030e082c37d92a280172ab43e091810bd200642bc825101aa4054184806526aa21043a4817504622bec838800b0245019655687c1109e46143e4929f004a0194897971922a2519c2909105011a05d42de83452101019655687c523961f0458a858d225a039ca9e816320e100f601e80c7004e4f3c007803d0cb2031c037403d807a087407c80370032503c01e80f72ca23bfc004806481ef03dcb35800f009203e4a078037003200f4b8a8047018a045c2bd8029022a4eb48dd823f1e0a1d74a0780c5151a33fc77d8f01252a16a42a884c9299e2a1c0fd81f5174621ac43182670f26051c45a884f0c6232cc22188ed280903de07c803d281e00dc00c887301ed03e607c821d00790426004903081f300f4030803d03a610ac07bc00902b903c6922805a810b0954b374081a646406c12c8f38807b00f40638027279e0202037ca95268e026c13f816100de1f8a040c313007901be337867f0b4201ba01ec00f007a01fe3ae80498cbe006432e403da046045c0078a8d00920314023803d1ec2347c2bd8029022a4eb411f92951c6a114c0fa403d8092011c062803d00524eb4117823f003200948208dd707ae031402381150032003c32e857b022e2a348178d770b524a54451957903f6161c3c982612c8d012677e8135007b003c32c940b001e00f432f9355009241ac88d910b222e3d047d9815104b20422024c03d001e197c9aa80491eba02047a68f591a3a346412e8f13010a10c42c684cd074a148c0d8901507e21c2c3dd82e7114a22ac2318461103e469c2eb85d9112a03da024c00f0cbe40541f882552a161f243e29291239601247e48109225d01262c68b150f7644aa01ecefd007a446c88591171f66446480a84c90862010412c815b0096023c0a987c90f82149c948884f07aa1eec2dd92e2807b405412a8aad0f8a472c01e80f9229500f601e903e80270954453400f80925e0c0248013001e503c02480190052004c3ae931f172609842b881c106da083c0a792090259012603f804900b501fe81f804980924b1c009807f0e0a1c0c80b407f802601241f6875d0e5a326c015807f013a482436b821517b6482c2e18cc880ff004c024875d0e5a33341f6875d0e5a326c2df85c50b96332466281bd17b5012603f8049002603c490280c70eba002489b901b0e5a1c1c586407f81e2481400980c7009200243ae872d00fe2c34382910281e303c480580f1200203c477a80492c6e00dc0048fa281e303c4024813100124442098c0f11e0603c401b80491f0e417c13e40f18092087402480f104ae021c0048f3881e300dc02480f1035a004c004842b1e721c1418640f1a48a012204fc38118dd01268028049240a027c8a580130eba405438392050e5a031c586409f8092031c00992050eba405439696c28103273c7724049a07e3bf400990150e0a04cc811403d9dfa01248114013807a0edc009407faeca2c32009c01302ca0202009c013281e02040e9808103be0204009803d022e15cc0638027281e027c03f80bb04de0d4c55780332ebe5eac9d640bb801240da03fc0810012045c01e80c70026503c1eb813100fe09bc557975f2f55027e063809e807b02040b2803d0bde34fc009818d010200240c2803d0032004c79590e521a203c492892ef10ca1f0c05d950a830b004c01e85ef1a7e06140c6c3ed082e00ac1e285932e7615cc08b8293274a1d1438c879f0f4a1b5424b83932562151c0ed9768830b02040048efb010200f400c80092042367c0aec27901430954809403d807a077c040403d8102016c04080a1002606140048d2d0012503c0f28f571dc605747aa8d13007a5b0479c415d9a2a4d543a4843907da15c4a0785e904e23614ba792eb04fe100c0ae9324830b02040c280a082bb05749c641898012404a050c0810026062400491110012503c05041898102002477d808100124084922808082cb002481c413183e2444a050cfbf08560592040d0050102031c050904301020edc0409205018e009c00981312296089c88b41318ae6045c90285230362014c811818926ae2e6c81f858d195e04c459141898ae637240638117202a009c0c687a50f521d3436a8188831b031c0138393072a062681f8d7304ae1c2c9b8858d182a080c6624081a00a020477e4135a02a095400c8134810302040099783202a095400c940f026904ce2c6818682131d242b9843102a6023c0ba87c10212235a040c1330312) (q (ReplayFast.packedGroup 6 0x4c4006803f000e001400c812921c6010c3e1886501aa1122021c00d0032010c004803f21c60144098403f800e010c00280d7007e0204098403f80860024003800501ae00fc0068fa300ae2e5c0734057801203fc0034043800e00340219509001200fc7bf404383ee001c963803d0012003400c80d5021100fe01f800d0032016a01fc007000a029401f8089019a03dc004842b0bfa003402b80ff008637f4881806f014e153c2b18559045e44ec89a8c5f0e9210e4ab1806da64a01b202bc0070102015c7ff406f8012440ca8b816e807f03dc004842b000e00142fe800d017201bc01f938f1c66375483285e901ca0fb418a9296807f01bc20c80f70012001c00285fd001a36ec7ff8db71b7a0fb401f929706aa4382037c0f7001210ac006800701fe01bc02191352206060c1bf82572b76571a098c009008640c208bc5e91c0e40c207fd2c721bd02e6215800d0032001c08481e480df1064037800c813b027436b4043a58e001a006c007258e010c05c80ff00120032070c43b2e365d8a006c007001a5e04003800501ae010c86f91371b8a3d3c12c80e12205010e02180ba8103096407340438012001c02180070852001406b8117021258a4040808721c5045e0069781000d0426003800501ae3cac79c938f1ea50036084800d01ff001c0048042801b003407bc0d701d70014003400d801200348728fc1228610ac9c79106801b002481a80090abe56544328f8b24f203ac36f8fab0abe565443292791f161b7c2ea842910d622d48298863230a002400380f701fe161c9a585f90dfe1c247ff8dcf036e00348b394630b4a132c0c0885b11d657aa07fc25f23820d448b540eb885203acb14825903bd03ae214800902863caa073d5c10f8621942af844907e60fd4003802b2b82055ca9a40d38e6e0572003c007022d01b62a4854709be034a02fc86b10c622d401cd18500bd001e0ef80390bde001c1f5806c81a7138408a400780123bec0038131000e077c11d83eb0072077c2f780d50012415c9a38fab04ce095cb4e400781a6077c004800701d63ec4073911281d7001c099800703be002401c80bb19b621944319279230a03aa003c0d30012408405d86af03be002401c821f19b621ac94f800681d74dbc7dd96c11f5503260088e0481431064037c43904be101c20080fe8073002401c8e7480db0354037403980b600e496980d3043900e610080390032034c0048d3f005a09940759729019206441cd9417028e034c0ef84290012534c050859d00da40ca050c863230a4dbc00480a11f6103ae01c8265005a006406980091a7e5ca406480eb032337f4886859d27764e9415793f90cba1c6421040eb8736034c0ef800929a6218c8c2936f01d64ea47d840eb81a6099401680192e520324a0b81470852107c0048d3f0c6e10ec094812b014216749dd81ef0542131c96793a481433784083408b8186528a01cc019007222fc04581df00123bec71483d70012028456340398032002481b808b1c520f5c9dd81df001203ac24a8efb085200242238ac710ca218c12a87c3230a4c249b7803929123eaa073c0e726dd022e06981df00123cfc00c911300420e6c045415189c60e82045d4d32cde219412a87c30116108c87c406f804201bca3f40d382a2034c0cb819100123b0475f963700f256ec72441978046077ca4b8190832b1074203419182a2075a069c19102a200dc0698e568323077c0fe81511cfa034e0ef81511b065ac406941518012054473a4185804a534c60e966e810b00940424151830a064438d800900320544704810682a310a40a881ec832308040ef8185032200246c18f7e8323002400c8193206e10a40f68587083e1e520c2c18500c106365c9931f07560da49f041358bc604d20c3c7372b8506160ef8009003240dc004802307ce0284b37416584aa46da0b0c3e5290a46b20aec6590005019601b806500125634871415b8e46106c78481690ce505462c39338829f178c1d0410b8d86042a083c10723a104d6130807082671064185825f2f3504c6add90768247046471a4115806223149ac8495078900fe0ac8115007d045e0048e74822b1c0c18d4105a03e041480c404b84b6012a07cd3471ff503de264978a81e3006481440e7a30a218c66d40e3809215f410640c7873a1cb43de4077808e19840d5807681475b0413788af06ee110204ac19d28f60914988408384aa095c7ae4015972600a418a801505524e749f1400b8012437a002c005247e002a036c551099207ba01ec0091e9d00160028100801f056c12a808f0f921f1c94891a702b61eecb9884b8800b003c002800b076e0182007c00b076e3bf4002c00b2f0600140078a8d00160124004857b258e045c06a806f0cb2020c01e806d220615440e64083811200241f681170af60a4c963935509ea2f5c0ba9757011e5f243e08033230a02a47bf406d80120fb414992c7005600f403691371f76025410d90730daa0054671808280db00240519034807b00249639019227a038c89a400580165e0c00592c70112003c024865907e2035480a825507da045c2bd8293151a023c3e487c10f8e4a448c291a7000a00f427a81752eae3e0405480332f9100f68a4806d22a1001600592c70112003c024865907e2405412a808f0f8e469c3e4929107da0014897806d2255) (ReplayFast.packedGroup 6 0x104007826b047a17a4703805b24d61f243e08835230a060ca33401f803e010202ac041003e06e2007c07701fe003c11e92c704d600640208055024202e4042880b04b202a4ae0856f0e92090202ac1af037202b40dd825900a9003e11e92c7008209ac04480a5019a0064007806503b2018410381590dea15bc246819f273a317a007c215047a0fb4135813b01ca00640e6802b001e083a09dc019039608541358041047a0fb409d820e842b010411e826b011202940668214830705d40c14215a58e06b410a84e307da00ac04484f301d205cc9858049150109ae135811b054a08f2139d3a52e0e2312135c23d07da046c0828201047a010420c8355252d067e271819e824f099c97981268377051c0a480ad082a50ea09dc15709d6022412d870b2b82054c3e487c702ea20d48d3947b06120d1c0dd813a835754dc0384183841e00640d7825b09c60224a3d930b0305007e00f823c830706ac1848272809754dc02d404181fe07440c184350082012c08f82212a6d012e07f804104d6074400c81cb0aaa1324025820e84d708f49638128808309dc02080ff0032072c0e8826b0251010608f82770082046a0a6c14d0175010611e937701fe00640e5845f041e04a402081d084ef08f420a92c7014a046c01784fc84e70554b64427182ae0e320acc21f00d6202c02f413f87de1312020c159027e515c0208064847b006409a81cb047a51bc080426d8e06017a135d61f0f9e3e2cac3820e847b047c11e813484d30e743968b58847b08f403b81cb2aba0402132c17307720e745ab41d3808210c48c2884f28ce46240ba82670be100360e481cd041e0dfc0d7800d03a50976107872d073a092c3de423d8396046c002807701fe0404107825706fe08f4080424b8e0a1c2c0d54249800a010a122c005032909062f481770f8106ce01a81b2808b35d402294da83170084a13413b8276062c2804039911a00e211fc005032108e612b9284846f5b0438596ce82a3178c1d68151046904563638114807310dc01c423584c22fa20bec52302f901d6341807481b3137c06c4217a4661d4c37985168427084c9e08216846716a442a4231a62e21420a7c257088259dcb02408389c6053a003c0070a8900060008082845b00041f8417f800205fa115c0011b7d089e000826a844b00044a7422380022262110c0012ccd087600091568437000470f42158002384a107c001202908360008d1a841700047af420980023d72103c0011bed080e00090ba840300046b941fd800238820fbc0011e4507c60008f6083df000471141ed8002385a0f2c0011b59077e0008ec883b3000489741d7800245420e9c00122b1073600090b88397000481f41c9800243aa0e0c00121a506f600090ec8373000487341b78002370a0dac0011eb106be000914a835b000470741ab8002453a0d3c001229106960008f5a832f000485b419580023b1a0c8c0011d5d0626000911a830b000488541818002445a0b7c00122310586000911e8287000484f41358002408a099c0011bc504c600090408253000481d411f800239da08dc0011df904260009042820b00046bb40ff80023fca07cc001223903de000915281d700048a640e7800243a2072c0012121035e00090bc818f000485a40bb80023f8205cc001210102de0008d92815b000483e40a980024212053c0011d0902360009070810b000482d4081800244c203cc001225901de000902e80e3000475c406f80023d32035c0012255019600090dc80c300046fc405f800244ca02dc0011d89015e0008ecc80a30004748404380023a7a01fc0011e8100f60008f2c8017000468f400980023e02003d4230a85000601e80430852001c002800900160f9413c808526825b2c80b80430012002c92888650f86542c0a38429004a0f94a87845f2c6a161c13c8253010a00040c28071287a19cc3018104801300fc1f28043004a001c00280d72d960024b1a90df0b0e0142021c001000e010cbbd806080a304d40004043800e00a40008019019d00f61008000804f07841a6400d8e0e031a000c05b001a0004922800a801b0004005802500c90006000800b006e0034013803d046602b47bd83e5296a21ac94f842704ae11040ec8160807b0004005800d004e00dc00380051eee109c00380051c2a01e41338feb00be03e2013c0371f0a10ac03c82672032402412b96b302c10036005803700023c0400380051de608cc76c400b801a0872000c001004e00dc00581df07ca001c00280d70abe4a4c4328f8b24f24d8c0c4400b807a002c0048fbb03fa08dc03c4027800e00a400285fd0002003406b803f0012443479f8de10252009c023843b28ca03048ff946d0912023408d84b515ee0a0c32c402780120034013822a807f00340d24027801a10942158fb08003135c0138439032a010c01f8037004e00247718f390856002470a830d2b1a218c3828001230a3d5ca5080a8808700fc013803700a2094c02140519dba095c76f4043af2601e2013c0eb008602ec0ef8027006e00240fe8f7e804f002420e8007004e003406b806b21ee43441bf80511f6203048ec80772d150146006800921ee0dfc6ee826f00a2047c2dd8c8a80a310a413781b7116e22d41bb87d710d60a5c68694628087003405b80091e563cfc01b81fd1dc500fe111800d8012)))) (q (q (ReplayFast.packedGroup 6 0x236052800880c700240608391014e1f2494f837f036205cc04a80290006117c0048047166e5754046806304220f5c1de83890269029eae08128812b0dfc004800303620254052c135013b098401b4095887603040148413008e0fb42388095003a037416282d105b2068408994331c1a3f4a031c43b008e023403e8b6500c64d0a046c43b045e0bec148808d072d024e1ed8388811b099c0314085837e0072031c1a3017d0096b0b81848007018c08d8101041e000c0048005044200dc12a802501221f2494f80ff04aa0dfc9cc829680eb4c7c13380128007000c09a40638012542400180092efa070406091d1031200140a180f90baa083c12b804103025b0495788a502de061444680e080835a6c004400380120104001802b000a011c09b8281108e5e24978801d062e1a0406e405b83ee15540d2404180564b1c1f683c308060ffc94493bb00120014bc0817300c6011c015801d07da5cf42c386590252010406d820f09ca01d49ac831500b602c40a0407583de086c03a81e4808304a4004800504e2011c00e85870cb205cc6d08b5f16ce569c5b782250796020402081d880c70024023802b003a0fb4bc0865902525cf400281f7001600f4104820b091217541dc817316be018c6d08b6700de569c1e58b6e80c7082400580db041e4d6400092af062a016c0d280b126b5000e004973d008e4eec031865907da044cbe48085097a130404e875d0ade000a031c06300120684423408581de03cc16c82d1058a00ac1e383a31fa5018e0048005026d008e011805fa75204d2028c0210f720612011c101006e047c0288023020a041a011c0770032008c02f87b90415017e0118ebc80a300640f2821f0406041c5bc81f6801f04640b881f48013003c0044043829a04a2016c2590119003e05280a7041e00b4007804300a24b9411f4051808600b404281010152017c96380770a76014202fc1010152050c29d8184808704040428239015100b620e9777010a00b410f805f041d00b6042820f0152040412b834a801f00b4007804301ed017e080826f029e02a2021c10104de010c01680a9048a06540cb92c702de053c80c4043820200b40549019047200b400780f6806b024c1d0402d8202148c054800f0bde00b409885d501a600d2016c02d023e001407f803986fe083a016c05f0252010c08d80a9001e04c40168135258e047c03b85a9025e0402016d77901fe02a400781310202018c01c84d104a602ec01695bc807302a4adc8039100d029602f81288147175408740938e52150c038c4e10de20e8202fc0a7014a01c41078101012622948c2805f010a028c07f4093810a5b04054407180e2024c0e54071841e040400280852d8222948c2936f239e01c2054c1cb014b029c049c00f014a024a053c043023502863968655161900d601a826f0c5d024e01680ce8087010c08f808502024dbc3e89227038a01da047c255041d0236047917d2a65021e5bc81d880eb096c9af80748087001404383af047a04c408080770442010a043c135258e0014042810101d201dc8e787cf0f86023c12c978303950216007813080eb175412d919880cf037c9ff405f801e087413791892069016e3378074808b175465e4043a30e473a020c25901e9007eb60837f2cf1003e00c81cb003e0104007805b000a083c12d80450f8e469c3e08043011205c45eb85710032029402f81290e16133427f845f0bd2032c126872d0e9205dc03b405f803e02ea02dc0430082007c00780050176074408f81b30251010e11e971d047a4b1c020801f041e096c02280430f81011696f811e808702eca9e81d08083010408d80a10479010608d823d001e010420c801f003204a4021875d00064d1c12f863d06b1010e107870b00921cb4001825f0156305465b825709dd010620c802f0aee11d40b3941125c252cc28d80690092011200fc0190396003c00f85710872138c9aa80410096010c3e487c1253e01242f481d3041e021c0328055a5ee017a00fc01903960294020800f047a583c00c8055003e016c2bd806707ea4acc1074067814a022400280430f8e469c3e091850f9220d494880cb047a496495f826702ea083c043822d25e21c2c959860106120fec2c3834709fe0dd422f81fb01fa0d041eb854a80b7022400280cb0092000c381822880ab003c025c005023d010e9358100808308f400782ef0235007e11e800f2c1e04a2007c01f043e09ac00c801f039a03940078054803f00640e58043003e003c135810104b20104ae087c1230a4604038808d02f21fcc04983092e7d010613581010086007c0078041047a02340dd807102f254a40d587c107e646148c081270125010e00f800f04d600640208439047a10c402180b902f20524090868f0095010e00f800f04d6010c12c80672c2e029a021c0850316010a00fc01f043e007c00c81d9003e0104271800f04d6006402d815700ca202c02f930b02ea01c406a953680b7007c02081170479007e007826b0032007c0e680e500ab585c028401f801e09ac00c801f00aa0724abd81de80ab09ac00f815709d601042718089014a033400c805504b2054c0ba930b041e05fc1ce872d101d0156135801f02ae13ac218804109c6003c04480a5019a0064021953702ea4c2c807870302fe2b5200fc01900aa007c0d7405580aa) (q (ReplayFast.packedGroup 6 0x5c8f0403da33a00f43b7876b18d900f66378771199900cea6384ad22d500c63838703203500b62328008804b00240078173113500863538008803f067431f4017828a005c96640118e6e2fe2007c0090402003c01981990876007c1b685710042030c045946d2c9a007400b8011021601c4378824f023202640fa40218066003c012940f023e0084016801f06da2e4a016c0370312058407c81c1007e096438185d516f900860128033281e047c00f8733001e10ec016803109c21bc49f9803d009a0084040806500ea07642ea92ba809b013c0e48b79043900f6105806f01460822018c033003e03642b8800f06da08040cc875506e2094420281152519009600f86c3001e00cc21d80250062135ca7c86f10eaa4b34008841509ae10eca7c8201001e036423a944d00ce46441e44031803e00940168033281e047c07581b900d62de40da402d801e00cc21d80c3083201c400e4025804a00b40c081b5003600da016c19908764b64016803e804b00940dc82490066503c26b856d253211fc0de8065038200dc0a58030804b503c012811e805b119401b4025801e00cc00f836d005a0092018c41b04624f72016c021001e00cc232803702c203e40c485d504b24ae4382820e804b2d0c0c0401f801e01240808033026206642b89325003e0154045401f803e2dec2b893ab09c206642a380d9264a080408a800f004a15c49d58199264a0804208937f0a824f4a012c037030200fc0b081890e0600b200fcb7b0ae2066499286e5028e2f5c0619202801f00c401e800f006e04ca007c03d003e003c24c8031033215cc9bf940f087655e406194c5004900f601e801f001e00c4228846508f900f602681990ae64dfc21d801f001e126433a9579018600c422f940f01be55441168051007a419c0e04051803e003c24c81990ae64dfc21d86752af2030c02680df045a503c0189551023e117c0198051041600fc037853f0f710146833805101f101360cc857326fe10ec00f800f093219d4abc80c30062503c01b8025832200940c44031803e11d400f800f006612547148479281e047c22881990ae64dfc21d804d00da1d143a6811526b21a2c202858527be16d41619432803f003c0cc857326fe00cca07843b003e4eec06c86590062047c026806d0e661d1446293590832152c250805904120724043821c80b3013c040806f00ca17540108259117a4ae41ba969e809f028c0de96170415013666f81fd016e06b4103975b1a4900c600f81990ae60364018843b26324b04a0887450b2e089a00fc095003e06642b9937f28c2013498f88a1015e016a00fc201033215cc9bf801f0876100cae6800f091a503c702811111421b5409f401f826a00dc21d801f010608d2007c1990ae64dfc21d85450806138426f800f0402231409a8151006d003e0808033033215cca5c800f281e3814045843b0a8a1384263951d04ce117c1078bd7009e082c0da8237046a0822027c20f04aa46dc08f400f8ae6066421d85450806151c3a6805509c24a34a5c951d26fe503c70e804d009e02bc6c88253023e003c05282da80ab00440618bea80673b4c04e819908764d4c68080330ae60212019c05d0502593492e92ff045a083ca07811f0032094c0cc85e90066005c21d872d014e138c94d81e903ce151423f804900e6168c04f8021012201643e487c1253e213c02a83e300c90156107803301aa0f5402a409f841200f40f8824b013d016601080910f821f14427922707a6016411d8064814f34040cc8e8326a6027421d8e1b0ae201b2052cd5f041a4f5c103409d8032025601b813480bb503c0cc843b05da4b6401b805d01e20644012c03f004a0702046c0492d9a2dd202ecd01033215c49bf80d909ae459420a805d081a032202ec43b09ae11d42f2805d0d565042042c74900d901d613681d880c73ff40aa8f0680af015c000800501ad005600a876f0ed22f82020c281254202f402695632a4e06a200ec7550346007201dc041004600ec004843d02b9016e16282c30245010601180410036018c02d92c301cd018e03c8555043d016e01180410032016c03180f7032e2de400040638082155407f40418082017e00d811a808301dc0808019026200145bc811e8077154c0e880238876002200dc01b0bc6002420f878323a1006e13180090326006c011803b025100a62cc8593044d007e21d812a803b0dc405e4015977a1d845dd400384ae007a000c20f023e0024001800100c6010400e83d71c5204d4b35801502aa0dfc03a401d8052007402f4029802a010412a811a803b006400a837f0082000c22f8009008e06c400e820b031a2e4c98f826106d202d49ef806f090e16a45f8401d82aa0e2200ac009010a010401e8155036e00a4209804703624b1c09a818d1726178c98f8261003a0da405a8065090e00541ed81692dfa598c18740858012000c031c03708ea04d2000c009008e06c400092a100c65e0c32c978109c9018e0148009008e000c09a809d010900060148009008e000c060806304a6084c042859d0002072412d803c80c70024060811b020206c400480c102e60e44014800308be0dfc05387c7234e018c0468b372baa025409a80372e2e161c1a44095836200241bf8391166e0e743ae9783026e0572046c08d2f06000c22f8009036204dc094851902b9) (ReplayFast.packedGroup 6 0x72c009800902021c0c08d8259101603fc00285d5009a04c2009c00923820142004c00901360034004807f15010036003822c8013001c094800d028e040410783810012099c009811a8013001c006801d02e605c402e820f003200240a3802704a60404035803b03860c24092883510621f24478934f034a061c105401d800e003400e808102e205cc02e807500d5007601880070eba0282006c007028e094c080875d00360264054820f0e5a195c1c0800d001e024401f80170062298c5308c6f03d632dc2a980c303ae5b4407b4017800e04a2006c00700361d74006400b800e012c2be4009800e003c0b94007800e002420a80508013005c185800700c600243ae801d0cae15dc0058053073a05fc5684017802e001c00e857700c600243ae86570016144c0108053161e2c343b1926715a1008600e8513002e001c03180090eba195c02881d524ce476a00bc01700c600243ae80ec803b005c03180090eba001c00e821708ea014200ec01d22e2008200ec00700a20f5c003806300121d7432b801d0202005c005803700c201140eb8079014616a43ad804080c3018c0984045801204041078381000e018c3ae86570e6e31c49328b0e806f00dc790820109b201a201bc007002e018c004800b043601840f6804503dd00d603d84d50ede1da4668401d80121d7400386c5006a1a0434284d91086007201ac6c5000e00d401b8201026a01a623a92e109da231201ac10100c600243ae80070cae083c1c0803500f601a41ce407b89aa31c43b08c6e80d3058c107800700c600243ae865724ca471c2d886710cfe486ca7a81c6806b002400380630eba195c01b8515026a00d48e385b4806b00243ae812d24160c9a00ec0070a2e11d491d80370265005e03180090eba001c00e8051002e029200ec00700a2001c03180090eba195c2b484d7001e008c005841500a645c401a801d094204f2031c007006e04d420a80090eba17a4059804900c5002608480070012003c0ae8021082a01a4004c07b0012002c00381cd03ee031410f407b8012008403d80fe8043001c02840098012002c04781b1000e04d40298475021215d49c580a5013e0572004c08f036204d423a84150126001c010800902b900860598569004252ca049c3f70269023e003803680cf096445e4063810a015e8fc80828017001c01b8135082a00ac23a80d90785001e00580070aea0122016d34f017209d2014c0b914e5001e00384dd09b608d2013c04b0023000407f4007805a006420d8011004e00a407d851d2466001a014c01b023611d409a804b0002087c05a845f028e024a013c1010036046c047801b0236004423a845f004e03ec0a3813507d20e22008c00b08da0122003c1010036046c10782550016183c00c804b0002015c003817f073a004410140278092002a00ac23b0029002e01481b1004e279c031801b0016106c2ba815b08be11d42378477026a057c08e93ff0b0e187c12983bb0235009e031800b005206c4107801b0002014c01680192dd215d49db80270f51018e01481b10202083c1bf801b0002014c086402980ce161c03181010036083c04e800f017e069412a846b02de15dc014409d813a018e031857701fd019e005841b1a6d018e00d811b00c600a6005841b08ea145ca5284db09b200a2031c101041e09540be801b0016018c2c3810900ce056c09a846b0095019e080820f04aa117c1dd813480c7106c30c94a50bc2177c2378477044d002e39181090202018c0be800b000e083c1c087250e4602dc879923901722eda003c0190e46106c00080bf1b56079400381968017006c00c87230836083400581a5000f02cc26b80070916019a05bc20f02020e0400d801900c61c8c38e80b7025a2b443a9800f00a502de031817d00321c8c1ce800f01ee032403c409d805a065a031c7230a26027480f85770036015c1ce817f00c6014c53b409d805a14349dd817a804302740b4400980120082056c0ad016d0346029800103ed014e02980d081b7014c121407d80fa047a06cc3ed023d035e089811e805700ac08f406f80de047a02ac055023d011e023811e801b05fc00640ab815609ca06ac02309a5034e0b28100806b008c01a40cf89d60ee2003c023000d033604085e6819722f4080401d803a07e2004c409001101a60408068816b02d408040c996f20402062d6170201030e06a81008183008c2a6401f89c6007a038c02300e102fe0078244817b008c1d640bb80464b5205cc23b020101f6023807c816f0bec1cf401d80e2007204ec06500460274123806a802f10542b484750162005c78440a7823e011c05340b5a68207da006c25d001900160028b7d023d014601b8134808308ec0284015802a0862004c0410011007600e8008803f007c00440b38cce0022058c6e5001102be7e58008815b1b4c00440ab97420022054c139001100de01b8008812f025c00440a7a5420022052d67d0011027e82b8008813b33c40044095a59a0022048c1930011022ea7e8008810f420c0044085902a0022041ce830011020621e800880eb0a040044047808e0022037c0c5001101b6061800880d702f40044065833a002202ec18f0011016e058800880b302cc004405581820022028c2332c0d013e5cb8008809b4bfc004403f8456069c26880ac802f0024271819d06da))) (q (ReplayFast.packedGroup 5 0x69400e95c3253a23c2004c00500160034037800905f61d748e380da801b1d741ce800b800e002c080820f070200341168171007500360038101041e0e04002875d00da006c111816d04d200c438281ae8017001c0068013001208bc002875d0202083c2be800b070201b40f4822d16b21c1c0da8255004100360078065001a138c05d8023000a0054029801b017a0092006c00d0009004e0028013003e00360068014803f007c058807100ca4dfc27180230026001400a80530036009667680ab00a1007e003801300121d7401291f9003e006c10782eb00a20c7c0178419040a4f0a012c75d0069004e3ae800f002647e401a4013800e0014036822d041e0404009801704aa005c002806f02020e04004822f004322b49a74017800e0014036800f034a154c0da40138202083c1c0800918ca0c7c19481ff03c20ec2004c009000e0014009806d0459002600280130eba0124004801703d207cc046401780260024002803d03ce2b22009c005002602e401280050eba014c00b8049176d005e003801b02021d741c280c7039a1c0c0248bda802b0014009c055003d0036029801b08320142004c0050eba002400681db0041003600380050012016c080875d001a01b40e7805d17ae01241e7400d800e0034002800900b204043ae8051002e007c2be80550832004c00a40178012019400b400d8032010400480050eba003c0ee8b35006900263ae800d001247e4041875d0012066c006401f800a014c0144009800a003c01f800d00461b043ae8051005600cc20c86a5241600dc1b68009002e007c16484e301a900de03a85e900e500ae007805100461b040028053008e00ac06c809507f201f406b8305015d00360068045006e005e003800f020203fc0218385002e00c6003875d02da00c41344045801e0106002803f8036014c008403789c602c424e80c0805300140378010801b1d74006804901090036002875d005200dc00681e9006b012401a400d800e0014036800d0202083c1c0803b96b21c1c0944037800e009c002875d00a615f400d8657006900a601b82ff000a1d741ce839924ca07cc1b08b93005100de00380050eba08b4036839c80531d7432b8b6916ea1d845bb40258eba0e72010c2ff2bb5004e02b81f88013040c0388754800b004c0028019001e00243ae81e30042012458740218032074439b8130803b069439b820a8027001c00b8005003604043ae8013016a00041c280cf01c6001c011802502d629dc05680288027001400d80090eba001c009802517ae29d2009c0070afa0bac5534005800e00140d78101002606d412c80090eba2aa40268656800b) (q (ReplayFast.packedGroup 3 0x14007801100260024080806703950016013800d00120012006c05f000b00140ae8051001a005420c80a8802b046c0028013002a057402780ca801b005c002801302ba003400a804f0196046a00bc005002a057404f8052802b000400a806f01fd005600280a702b9004e00580390201002e07f800b00be0014007815d023600360368091010e020c04580751c3603343f1400b81fe002c00c804b0396031403b400b81fe0014025800f02ba002698f826701a6083a002c00700120224002875d0202083c116804907020954132802d00dd002600380090eba1cb437d800502020064107801b036a08b4068800f002e) (ReplayFast.packedGroup 1 0xe003400580010012046c002800f003602e40e581290202083c0b68003012e04c2006c0090236006ca2780508013)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41828 : (runProg 6 (evenMask 217) (s41828,get4 s41828 0) p41828).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3962 := (m.poolC true [59] [4, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 42, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 50] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6033 := (m.poolC false [5, 9] [24] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 29] [24] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 63] [24] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 12] [58] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [24] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 29] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6211 := (m.poolC false [9, 45] [58] 0 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [58] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  intro h8 h10 h38 h52 h56 h74 h82 h85 h88 h94 h99 h104 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u81 := (R u85 (R u82 (R u65 Z862 65) 82) 85)
  have u18 := (R u82 Z883 82)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s41828 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3538,(R (R (R Z7228 u10 10) u74 74) u88 88),(R u1 Z3 1)⟩,⟨(R u82 Z921 82),Z4544,(R u82 Z921 82),(R u82 Z921 82)⟩,⟨(R u101 Z1890 101),Z5481,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R (R Z2779 u38 38) u56 56),(R Z6584 u99 99),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨Z193,Z3724,(R Z7374 u104 104),Z193⟩,⟨(R u85 Z1190 85),(R (R Z4764 u8 8) u56 56),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨Z2181,(R Z5770 u56 56),Z2181,Z2181⟩,⟨(R u121 Z2940 121),(R (R Z6763 u10 10) u74 74),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z582,(R Z3996 u8 8),(R Z7696 u94 94),Z582⟩,⟨(R u91 Z1428 91),(R Z4892 u8 8),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R Z2355 u38 38),Z6038,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3169,(R (R Z6912 u10 10) u74 74),Z3169,Z3169⟩⟩,⟨⟨Z732,Z4264,Z732,Z732⟩,⟨Z1621,Z5211,Z1621,Z1621⟩,⟨(R u57 Z2493 57),(R (R Z6221 u10 10) u74 74),(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3296,(R (R (R Z7045 u10 10) u74 74) u104 104),Z3296,Z3296⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3578,(R (R (R Z7248 u10 10) u74 74) u99 99),(R u1 Z36 1)⟩,⟨(R u91 Z967 91),Z4600,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z1957 u104 104),Z5550,(R Z1957 u104 104),(R Z1957 u104 104)⟩,⟨Z2804,(R Z6622 u104 104),Z2804,Z2804⟩⟩,⟨⟨(R Z297 u69 69),Z3794,Z7447,(R Z297 u69 69)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z4801 u8 8),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2257 108),Z5788,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u57 Z2956 57),(R Z6823 u88 88),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z621,Z4052,Z7754,Z621⟩,⟨Z1505,(R Z5038 u56 56),Z1505,Z1505⟩,⟨Z2381,Z6078,Z2381,Z2381⟩,⟨Z3196,(R Z6937 u99 99),Z3196,Z3196⟩⟩,⟨⟨Z768,Z4340,Z768,Z768⟩,⟨(R (R Z1658 u88 88) u94 94),Z5282,(R (R Z1658 u88 88) u94 94),(R (R Z1658 u88 88) u94 94)⟩,⟨(R Z2588 u116 116),Z6310,(R Z2588 u116 116),(R Z2588 u116 116)⟩,⟨Z3312,(R Z7108 u88 88),Z3312,Z3312⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3620,(R (R (R Z7270 u10 10) u74 74) u104 104),(R u1 Z101 1)⟩,⟨(R u82 Z1029 82),(R Z4659 u56 56),(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨Z2016,Z5656,Z2016,Z2016⟩,⟨Z2849,Z6715,Z2849,Z2849⟩⟩,⟨⟨Z380,Z3840,Z7477,Z380⟩,⟨(R u91 Z1379 91),(R Z4844 u8 8),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2273 108),Z5854,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z6854 u99 99),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R Z668 u69 69),Z4120,(R Z7790 u99 99),(R Z668 u69 69)⟩,⟨Z1521,Z5100,Z1521,Z1521⟩,⟨Z2427,(R Z6122 u88 88),Z2427,Z2427⟩,⟨Z3236,(R Z6993 u104 104),Z3236,Z3236⟩⟩,⟨⟨Z793,Z4416,Z793,Z793⟩,⟨Z1759,Z5377,Z1759,Z1759⟩,⟨(R u52 Z2656 52),(R (R Z6462 u88 88) u104 104),(R u52 Z2656 52),(R u52 Z2656 52)⟩,⟨Z3372,(R Z7143 u99 99),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z173,Z3670,(R Z7341 u88 88),Z173⟩,⟨(R u85 (R u82 Z1128 82) 85),(R Z4713 u56 56),(R u85 (R u82 Z1128 82) 85),(R u85 (R u82 Z1128 82) 85)⟩,⟨Z2122,(R Z5734 u56 56),Z2122,Z2122⟩,⟨(R u57 Z2914 57),(R Z6739 u99 99),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u27 Z518 27),Z3876,(R (R Z7655 u88 88) u99 99),(R u27 Z518 27)⟩,⟨(R u27 Z1396 27),(R (R Z4864 u8 8) u56 56),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u101 Z2316 101),(R (R Z5964 u10 10) u74 74),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 Z3112 57),Z6891,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z699,Z4188,Z7840,Z699⟩,⟨(R u91 Z1580 91),Z5154,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2451,(R (R (R Z6188 u10 10) u74 74) u88 88),Z2451,Z2451⟩,⟨Z3267,(R Z7015 u104 104),Z3267,Z3267⟩⟩,⟨⟨Z814,Z4480,Z814,Z814⟩,⟨Z1825,Z5417,Z1825,Z1825⟩,⟨(R u101 Z2734 101),(R Z6536 u99 99),(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3439,(R (R (R Z7180 u10 10) u74 74) u104 104),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3546,(R (R (R Z7233 u10 10) u74 74) u88 88),(R u1 Z8 1)⟩,⟨(R u82 Z927 82),Z4560,(R u82 Z927 82),(R u82 Z927 82)⟩,⟨(R u101 Z1895 101),Z5491,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2791,(R Z6596 u99 99),Z2791,Z2791⟩⟩,⟨⟨Z247,Z3747,Z7387,Z247⟩,⟨Z1202,(R Z4768 u8 8),Z1202,Z1202⟩,⟨(R Z2195 u44 44),Z5774,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u121 Z2944 121),(R Z6781 u88 88),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R (R Z589 u10 10) u44 44),(R Z4012 u8 8),(R Z7721 u94 94),(R (R Z589 u10 10) u44 44)⟩,⟨Z1447,(R Z4897 u8 8),Z1447,Z1447⟩,⟨Z2362,(R Z6056 u88 88),Z2362,Z2362⟩,⟨Z3175,Z6917,Z3175,Z3175⟩⟩,⟨⟨Z747,Z4284,Z747,Z747⟩,⟨Z1628,(R Z5218 u56 56),Z1628,Z1628⟩,⟨(R u52 Z2544 52),(R (R Z6232 u10 10) u74 74),(R u52 Z2544 52),(R u52 Z2544 52)⟩,⟨Z3300,(R (R Z7051 u10 10) u74 74),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3593,(R (R Z7254 u10 10) u74 74),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u91 Z980 91),Z4616,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1961 37),Z5596,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2824,(R Z6627 u104 104),Z2824,Z2824⟩⟩,⟨⟨(R Z322 u8 8),Z3813,(R (R Z7453 u99 99) u104 104),(R Z322 u8 8)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z4809 u8 8) u56 56),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2261 108),(R Z5828 u56 56),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u121 Z2976 121),(R Z6833 u94 94),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z643,Z4072,Z7766,Z643⟩,⟨Z1509,Z5078,Z1509,Z1509⟩,⟨Z2392,Z6089,Z2392,Z2392⟩,⟨(R Z3206 u94 94),(R Z6972 u88 88),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨Z773,(R Z4356 u56 56),Z773,Z773⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z5303 u56 56),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u52 Z2600 52),(R Z6317 u104 104),(R u52 Z2600 52),(R u52 Z2600 52)⟩,⟨Z3316,(R Z7118 u94 94),Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3637,(R (R Z7281 u10 10) u74 74),(R u65 Z116 65)⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z4672,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z5671,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨Z2854,(R Z6722 u99 99),Z2854,Z2854⟩⟩,⟨⟨(R Z401 u104 104),Z3859,Z7486,(R Z401 u104 104)⟩,⟨(R u91 Z1383 91),(R Z4848 u8 8),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u37 Z2278 37),(R Z5864 u56 56),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3052,(R Z6860 u104 104),Z3052,Z3052⟩⟩,⟨⟨Z673,Z4140,(R Z7803 u104 104),Z673⟩,⟨Z1525,Z5115,Z1525,Z1525⟩,⟨Z2432,(R Z6138 u104 104),Z2432,Z2432⟩,⟨Z3245,Z6999,Z3245,Z3245⟩⟩,⟨⟨(R Z801 u8 8),Z4432,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1763,(R Z5399 u56 56),Z1763,Z1763⟩,⟨(R u52 Z2663 52),(R Z6481 u88 88),(R u52 Z2663 52),(R u52 Z2663 52)⟩,⟨Z3378,(R Z7149 u104 104),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z177,Z3692,(R Z7353 u99 99),Z177⟩,⟨Z1154,Z4724,Z1154,Z1154⟩,⟨(R (R Z2140 u10 10) u44 44),(R Z5739 u56 56),(R (R Z2140 u10 10) u44 44),(R (R Z2140 u10 10) u44 44)⟩,⟨(R u57 Z2924 57),Z6747,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R u91 Z541 91),Z3882,(R (R Z7662 u88 88) u104 104),(R u91 Z541 91)⟩,⟨(R u27 Z1400 27),(R Z4869 u8 8),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2325,Z5990,Z2325,Z2325⟩,⟨(R u121 Z3132 121),Z6896,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R (R Z718 u74 74) u94 94),Z4216,(R (R Z718 u74 74) u94 94),(R (R Z718 u74 74) u94 94)⟩,⟨(R u91 Z1590 91),(R Z5174 u56 56),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u108 Z2462 108),(R (R Z6196 u10 10) u74 74),(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨Z3274,Z7026,Z3274,Z3274⟩⟩,⟨⟨Z818,Z4496,Z818,Z818⟩,⟨(R u52 Z1834 52),Z5441,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u101 (R u85 Z2742 85) 101),Z6546,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨Z3456,(R (R Z7186 u10 10) u74 74),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3563,(R (R (R Z7238 u10 10) u74 74) u94 94),(R u65 Z19 65)⟩,⟨(R u82 (R Z931 u81 81) 82),(R Z4576 u56 56),(R u82 (R Z931 u81 81) 82),(R u82 (R Z931 u81 81) 82)⟩,⟨(R u101 Z1901 101),(R Z5499 u56 56),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2795,(R Z6607 u104 104),Z2795,Z2795⟩⟩,⟨⟨(R Z272 u38 38),Z3756,(R (R Z7426 u88 88) u104 104),(R Z272 u38 38)⟩,⟨(R Z1222 u8 8),(R (R Z4780 u8 8) u56 56),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R Z2222 u99 99),Z5778,(R Z2222 u99 99),(R Z2222 u99 99)⟩,⟨(R u57 Z2948 57),(R Z6785 u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u108 Z598 108),(R Z4028 u8 8),(R Z7738 u99 99),(R u108 Z598 108)⟩,⟨(R u85 Z1487 85),(R Z4901 u8 8),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2369,Z6064,Z2369,Z2369⟩,⟨Z3181,(R Z6923 u99 99),Z3181,Z3181⟩⟩,⟨⟨Z754,(R Z4300 u56 56),Z754,Z754⟩,⟨Z1632,Z5247,Z1632,Z1632⟩,⟨(R Z2566 u18 18),(R Z6261 u104 104),(R Z2566 u18 18),(R Z2566 u18 18)⟩,⟨Z3304,(R Z7071 u94 94),Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3599,(R (R (R Z7259 u10 10) u74 74) u99 99),(R u82 (R u65 Z71 65) 82)⟩,⟨Z995,Z4632,Z995,Z995⟩,⟨(R u37 Z1971 37),Z5606,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R Z2831 u56 56),Z6664,(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨Z334,Z3818,(R Z7459 u99 99),Z334⟩,⟨(R (R Z1331 u10 10) u18 18),(R Z4826 u8 8),(R (R Z1331 u10 10) u18 18),(R (R Z1331 u10 10) u18 18)⟩,⟨(R u108 Z2265 108),(R Z5843 u56 56),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u121 Z2980 121),Z6842,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z648,Z4088,(R (R Z7774 u99 99) u104 104),Z648⟩,⟨Z1513,Z5085,Z1513,Z1513⟩,⟨Z2401,Z6096,Z2401,Z2401⟩,⟨(R Z3210 u94 94),(R Z6977 u88 88),(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩,⟨⟨Z777,Z4380,Z777,Z777⟩,⟨Z1726,(R Z5323 u56 56),Z1726,Z1726⟩,⟨(R Z2642 u116 116),Z6332,(R Z2642 u116 116),(R Z2642 u116 116)⟩,⟨Z3331,(R Z7128 u99 99),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3644,(R (R Z7290 u10 10) u74 74),(R Z139 u99 99)⟩,⟨(R u85 (R (R Z1094 u69 69) u81 81) 85),Z4688,(R u85 (R (R Z1094 u69 69) u81 81) 85),(R u85 (R (R Z1094 u69 69) u81 81) 85)⟩,⟨(R u121 Z2093 121),Z5691,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2858,Z6728,Z2858,Z2858⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z3863,(R (R Z7643 u88 88) u99 99),(R (R Z405 u88 88) u104 104)⟩,⟨(R u91 Z1388 91),(R (R Z4855 u8 8) u56 56),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u37 Z2291 37),(R Z5871 u56 56),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u108 Z3090 108),Z6872,(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨Z680,Z4156,(R Z7809 u104 104),Z680⟩,⟨(R u27 Z1559 27),Z5128,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2437,Z6158,Z2437,Z2437⟩,⟨Z3257,(R Z7004 u99 99),Z3257,Z3257⟩⟩,⟨⟨Z806,Z4448,Z806,Z806⟩,⟨Z1788,(R Z5404 u56 56),Z1788,Z1788⟩,⟨(R (R u52 Z2673 52) u56 56),(R (R Z6498 u94 94) u99 99),(R (R u52 Z2673 52) u56 56),(R (R u52 Z2673 52) u56 56)⟩,⟨Z3385,Z7160,Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z185,Z3708,(R (R Z7362 u99 99) u104 104),Z185⟩,⟨(R Z1169 u21 21),(R Z4751 u8 8),(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u108 Z2145 108),(R Z5749 u56 56),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u121 Z2932 121),(R (R (R Z6753 u10 10) u74 74) u94 94),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u91 Z550 91),Z3888,(R Z7676 u88 88),(R u91 Z550 91)⟩,⟨(R u27 Z1404 27),(R (R Z4879 u8 8) u56 56),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2341,(R Z5999 u104 104),Z2341,Z2341⟩,⟨(R u121 Z3142 121),(R (R Z6901 u10 10) u74 74),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R (R Z722 u74 74) u94 94),Z4232,(R (R Z722 u74 74) u94 94),(R (R Z722 u74 74) u94 94)⟩,⟨(R u91 Z1597 91),Z5184,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u108 Z2468 108),(R (R (R Z6201 u10 10) u74 74) u104 104),(R u108 Z2468 108),(R u108 Z2468 108)⟩,⟨Z3283,Z7034,Z3283,Z3283⟩⟩,⟨⟨Z822,Z4512,Z822,Z822⟩,⟨(R u37 Z1878 37),Z5459,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2758,Z6558,Z2758,Z2758⟩,⟨Z3467,(R (R (R Z7193 u10 10) u74 74) u99 99),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3570,(R (R (R Z7243 u10 10) u74 74) u94 94),(R u65 Z27 65)⟩,⟨Z936,Z4587,Z936,Z936⟩,⟨(R u101 Z1938 101),Z5506,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2800,(R Z6617 u104 104),Z2800,Z2800⟩⟩,⟨⟨Z293,Z3762,(R Z7438 u94 94),Z293⟩,⟨(R (R Z1226 u8 8) u56 56),(R Z4789 u8 8),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u108 Z2253 108),(R Z5783 u56 56),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u57 Z2952 57),Z6792,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u108 Z610 108),(R (R Z4036 u8 8) u56 56),(R Z7743 u104 104),(R u108 Z610 108)⟩,⟨Z1501,(R Z4948 u56 56),Z1501,Z1501⟩,⟨Z2377,(R Z6069 u104 104),Z2377,Z2377⟩,⟨Z3186,Z6929,Z3186,Z3186⟩⟩,⟨⟨Z759,Z4320,Z759,Z759⟩,⟨(R (R Z1654 u88 88) u94 94),Z5272,(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨Z2584,Z6282,Z2584,Z2584⟩,⟨Z3308,Z7076,Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3614,(R (R (R Z7264 u10 10) u74 74) u99 99),(R u1 Z91 1)⟩,⟨(R u52 Z1007 52),Z4648,(R u52 Z1007 52),(R u52 Z1007 52)⟩,⟨(R u101 Z1998 101),(R Z5634 u56 56),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2840,Z6704,Z2840,Z2840⟩⟩,⟨⟨(R Z348 u69 69),Z3830,(R Z7465 u104 104),(R Z348 u69 69)⟩,⟨(R u27 Z1369 27),(R Z4836 u8 8),(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u108 Z2269 108),(R Z5849 u56 56),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z6848 u99 99) u104 104),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z660,Z4104,(R Z7785 u99 99),Z660⟩,⟨Z1517,Z5092,Z1517,Z1517⟩,⟨Z2414,(R (R Z6102 u10 10) u74 74),Z2414,Z2414⟩,⟨Z3231,(R (R Z6983 u94 94) u99 99),Z3231,Z3231⟩⟩,⟨⟨Z784,Z4400,Z784,Z784⟩,⟨Z1736,Z5370,Z1736,Z1736⟩,⟨(R u52 Z2649 52),(R (R Z6458 u88 88) u99 99),(R u52 Z2649 52),(R u52 Z2649 52)⟩,⟨Z3351,(R (R Z7137 u99 99) u104 104),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3661,Z7301,(R Z164 u8 8)⟩,⟨Z1111,Z4700,Z1111,Z1111⟩,⟨(R u121 Z2106 121),(R Z5713 u56 56),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R (R (R Z2908 u88 88) u104 104) u116 116),Z6733,(R (R (R Z2908 u88 88) u104 104) u116 116),(R (R (R Z2908 u88 88) u104 104) u116 116)⟩⟩,⟨⟨(R u65 Z447 65),Z3868,(R Z7649 u88 88),(R u65 Z447 65)⟩,⟨(R u91 Z1392 91),(R Z4860 u8 8),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u101 Z2307 101),Z5956,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3105,(R (R Z6884 u10 10) u74 74),Z3105,Z3105⟩⟩,⟨⟨Z687,Z4172,(R Z7816 u104 104),Z687⟩,⟨(R u27 Z1566 27),Z5146,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2444,(R (R Z6173 u10 10) u74 74),Z2444,Z2444⟩,⟨Z3262,(R Z7010 u104 104),Z3262,Z3262⟩⟩,⟨⟨Z810,Z4464,Z810,Z810⟩,⟨Z1819,(R Z5412 u56 56),Z1819,Z1819⟩,⟨(R u37 Z2708 37),(R Z6525 u94 94),(R u37 Z2708 37),(R u37 Z2708 37)⟩,⟨Z3432,(R (R (R Z7176 u10 10) u74 74) u88 88),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z189,Z3716,(R Z7368 u99 99),Z189⟩,⟨(R u85 Z1186 85),(R Z4758 u8 8),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u108 Z2157 108),(R Z5757 u56 56),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 Z2936 121),(R (R Z6758 u10 10) u74 74),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u91 Z558 91),(R Z3980 u8 8),(R Z7691 u94 94),(R u91 Z558 91)⟩,⟨(R u91 Z1424 91),(R Z4886 u8 8),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2350 u38 38),Z6032,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3155,(R (R Z6907 u10 10) u74 74),Z3155,Z3155⟩⟩,⟨⟨Z726,Z4244,Z726,Z726⟩,⟨Z1616,Z5190,Z1616,Z1616⟩,⟨Z2477,(R (R Z6209 u10 10) u74 74),Z2477,Z2477⟩,⟨Z3292,(R (R (R Z7041 u10 10) u74 74) u88 88),Z3292,Z3292⟩⟩,⟨⟨Z827,Z4528,Z827,Z827⟩,⟨(R u37 Z1883 37),Z5463,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R (R Z2774 u38 38) u56 56),(R (R Z6572 u99 99) u104 104),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,⟨Z3473,(R (R Z7199 u10 10) u74 74),Z3473,Z3473⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3539,(R (R (R (R Z7229 u10 10) u74 74) u88 88) u99 99),(R u1 Z4 1)⟩,⟨(R u82 Z922 82),Z4548,(R u82 Z922 82),(R u82 Z922 82)⟩,⟨(R u101 Z1891 101),(R Z5484 u56 56),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2781,(R Z6590 u99 99),Z2781,Z2781⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3742,(R Z7375 u104 104),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1193,(R Z4765 u8 8),Z1193,Z1193⟩,⟨Z2188,Z5771,Z2188,Z2188⟩,⟨(R u121 Z2941 121),(R Z6770 u99 99),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z586 u10 10),(R Z4000 u8 8),(R (R Z7699 u94 94) u99 99),(R Z586 u10 10)⟩,⟨(R u91 Z1429 91),(R (R Z4894 u8 8) u56 56),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2358,Z6042,Z2358,Z2358⟩,⟨Z3172,(R (R Z6914 u10 10) u74 74),Z3172,Z3172⟩⟩,⟨⟨Z733,Z4272,Z733,Z733⟩,⟨Z1622,Z5214,Z1622,Z1622⟩,⟨(R u121 Z2516 121),(R (R Z6222 u10 10) u74 74),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3297,(R (R Z7047 u10 10) u74 74),Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3579,(R (R (R Z7249 u10 10) u74 74) u104 104),(R u1 Z39 1)⟩,⟨(R u91 Z970 91),Z4604,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1958,Z5587,Z1958,Z1958⟩,⟨Z2805,(R Z6624 u104 104),Z2805,Z2805⟩⟩,⟨⟨(R Z298 u69 69),Z3799,Z7450,(R Z298 u69 69)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z4802 u8 8),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2258 108),(R Z5798 u56 56),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u121 Z2973 121),(R Z6826 u88 88),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z639,Z4056,Z7756,Z639⟩,⟨Z1506,(R Z5043 u56 56),Z1506,Z1506⟩,⟨Z2382,Z6080,Z2382,Z2382⟩,⟨Z3198,(R Z6938 u104 104),Z3198,Z3198⟩⟩,⟨⟨Z770,Z4344,Z770,Z770⟩,⟨Z1659,Z5293,Z1659,Z1659⟩,⟨Z2594,(R Z6313 u99 99),Z2594,Z2594⟩,⟨Z3313,(R (R Z7109 u88 88) u99 99),Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3632,(R (R (R Z7271 u10 10) u74 74) u104 104),(R u1 Z103 1)⟩,⟨(R (R Z1040 u88 88) u116 116),(R Z4660 u56 56),(R (R Z1040 u88 88) u116 116),(R (R Z1040 u88 88) u116 116)⟩,⟨(R (R Z2032 u38 38) u56 56),(R Z5659 u56 56),(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,⟨Z2850,(R Z6719 u88 88),Z2850,Z2850⟩⟩,⟨⟨Z381,Z3841,Z7478,Z381⟩,⟨(R u91 Z1380 91),(R (R Z4845 u8 8) u56 56),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2274 108),(R Z5857 u56 56),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z6855 u99 99),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R Z669 u69 69),Z4124,(R Z7794 u99 99),(R Z669 u69 69)⟩,⟨Z1522,Z5105,Z1522,Z1522⟩,⟨Z2429,Z6130,Z2429,Z2429⟩,⟨Z3239,Z6995,Z3239,Z3239⟩⟩,⟨⟨Z796,Z4420,Z796,Z796⟩,⟨Z1760,(R Z5378 u56 56),Z1760,Z1760⟩,⟨(R u52 Z2657 52),(R (R Z6464 u88 88) u104 104),(R u52 Z2657 52),(R u52 Z2657 52)⟩,⟨Z3373,(R Z7144 u99 99),Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z174,Z3689,(R Z7343 u94 94),Z174⟩,⟨(R u85 Z1131 85),(R Z4715 u56 56),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨Z2134,Z5735,Z2134,Z2134⟩,⟨(R u57 Z2915 57),(R Z6740 u104 104),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u27 Z522 27),Z3879,(R (R Z7657 u88 88) u99 99),(R u27 Z522 27)⟩,⟨(R u27 Z1397 27),(R Z4865 u8 8),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u101 Z2317 101),Z5966,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 Z3117 57),(R Z6892 u99 99),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z701,Z4192,Z701,Z701⟩,⟨(R u91 Z1584 91),Z5155,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2455,(R (R (R Z6189 u10 10) u74 74) u94 94),Z2455,Z2455⟩,⟨Z3268,Z7022,Z3268,Z3268⟩⟩,⟨⟨Z815,Z4484,Z815,Z815⟩,⟨(R u52 Z1828 52),Z5431,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u101 (R u85 Z2736 85) 101),(R Z6538 u104 104),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨Z3441,(R (R Z7182 u10 10) u74 74),Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3547,(R (R (R Z7235 u10 10) u74 74) u88 88),(R u1 Z9 1)⟩,⟨(R u82 Z928 82),Z4564,(R u82 Z928 82),(R u82 Z928 82)⟩,⟨(R u101 Z1896 101),Z5492,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2792,(R Z6600 u99 99),Z2792,Z2792⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3749,Z7395,(R (R Z269 u8 8) u38 38)⟩,⟨Z1203,(R Z4772 u8 8),Z1203,Z1203⟩,⟨(R u108 Z2197 108),(R Z5775 u56 56),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 Z2945 121),(R Z6782 u94 94),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4016 u8 8),(R (R Z7733 u99 99) u104 104),(R Z590 u44 44)⟩,⟨Z1450,(R (R Z4898 u8 8) u56 56),Z1450,Z1450⟩,⟨Z2365,(R Z6057 u94 94),Z2365,Z2365⟩,⟨Z3178,(R Z6920 u88 88),Z3178,Z3178⟩⟩,⟨⟨Z749,Z4288,Z749,Z749⟩,⟨Z1629,Z5221,Z1629,Z1629⟩,⟨(R u52 Z2552 52),(R Z6249 u94 94),(R u52 Z2552 52),(R u52 Z2552 52)⟩,⟨Z3301,(R Z7059 u99 99),Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3594,(R (R Z7255 u10 10) u74 74),(R u65 Z65 65)⟩,⟨(R u91 Z982 91),Z4620,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 Z1962 37),Z5600,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R Z2827 u56 56),(R Z6628 u104 104),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R Z323 u8 8),Z3814,(R Z7455 u99 99),(R Z323 u8 8)⟩,⟨Z1307,(R Z4816 u8 8),Z1307,Z1307⟩,⟨(R u108 Z2262 108),Z5829,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u121 Z2977 121),(R Z6834 u94 94),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z644,Z4076,(R (R Z7770 u99 99) u104 104),Z644⟩,⟨Z1510,Z5082,Z1510,Z1510⟩,⟨Z2394,Z6091,Z2394,Z2394⟩,⟨(R Z3207 u94 94),(R (R Z6973 u88 88) u99 99),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨Z774,Z4360,Z774,Z774⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5304,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u52 Z2604 52),(R Z6318 u104 104),(R u52 Z2604 52),(R u52 Z2604 52)⟩,⟨Z3321,(R (R Z7119 u94 94) u99 99),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3639,(R (R Z7282 u10 10) u74 74),(R u65 Z117 65)⟩,⟨(R u85 (R (R Z1091 u69 69) u81 81) 85),Z4676,(R u85 (R (R Z1091 u69 69) u81 81) 85),(R u85 (R (R Z1091 u69 69) u81 81) 85)⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),Z5674,(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,⟨Z2855,(R Z6723 u104 104),Z2855,Z2855⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z3860,Z7488,(R (R Z402 u88 88) u104 104)⟩,⟨(R u91 Z1384 91),(R Z4849 u8 8),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u37 Z2281 37),(R Z5865 u56 56),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u52 Z3063 52),(R Z6861 u104 104),(R u52 Z3063 52),(R u52 Z3063 52)⟩⟩,⟨⟨Z674,Z4144,(R Z7805 u104 104),Z674⟩,⟨Z1526,Z5116,Z1526,Z1526⟩,⟨Z2433,Z6146,Z2433,Z2433⟩,⟨Z3246,Z7000,Z3246,Z3246⟩⟩,⟨⟨(R Z803 u8 8),Z4436,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1773,Z5401,Z1773,Z1773⟩,⟨(R u52 Z2667 52),(R Z6494 u94 94),(R u52 Z2667 52),(R u52 Z2667 52)⟩,⟨Z3380,(R Z7150 u104 104),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z180,Z3694,(R Z7354 u104 104),Z180⟩,⟨Z1156,Z4728,Z1156,Z1156⟩,⟨(R (R Z2141 u10 10) u44 44),Z5740,(R (R Z2141 u10 10) u44 44),(R (R Z2141 u10 10) u44 44)⟩,⟨(R u57 Z2929 57),(R (R Z6748 u10 10) u74 74),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u91 Z544 91),Z3883,(R (R Z7664 u88 88) u104 104),(R u91 Z544 91)⟩,⟨(R u27 Z1401 27),(R (R Z4872 u8 8) u56 56),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2329,(R Z5994 u99 99),Z2329,Z2329⟩,⟨(R u121 Z3136 121),Z6898,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R Z719 u74 74),Z4220,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u91 Z1591 91),Z5178,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2464,(R (R (R Z6197 u10 10) u74 74) u99 99),Z2464,Z2464⟩,⟨Z3276,Z7028,Z3276,Z3276⟩⟩,⟨⟨Z819,(R Z4500 u56 56),Z819,Z819⟩,⟨(R u52 Z1837 52),Z5443,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u101 (R u85 Z2745 85) 101),Z6548,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩,⟨Z3462,(R (R (R Z7190 u10 10) u74 74) u88 88),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3564,(R (R (R (R Z7239 u10 10) u74 74) u94 94) u99 99),(R u65 Z21 65)⟩,⟨(R u82 (R Z932 u81 81) 82),Z4580,(R u82 (R Z932 u81 81) 82),(R u82 (R Z932 u81 81) 82)⟩,⟨(R u101 (R Z1904 u69 69) 101),(R Z5503 u56 56),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨Z2796,(R Z6608 u104 104),Z2796,Z2796⟩⟩,⟨⟨Z285,Z3758,(R Z7432 u88 88),Z285⟩,⟨(R Z1223 u56 56),(R Z4781 u8 8),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u108 Z2250 108),(R Z5779 u56 56),(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u57 Z2949 57),Z6787,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u108 Z600 108),(R Z4032 u8 8),(R Z7739 u99 99),(R u108 Z600 108)⟩,⟨Z1489,(R Z4902 u8 8),Z1489,Z1489⟩,⟨Z2371,(R Z6065 u99 99),Z2371,Z2371⟩,⟨Z3182,(R Z6924 u104 104),Z3182,Z3182⟩⟩,⟨⟨Z755,Z4304,Z755,Z755⟩,⟨Z1642,(R Z5254 u56 56),Z1642,Z1642⟩,⟨Z2573,(R Z6262 u104 104),Z2573,Z2573⟩,⟨Z3305,Z7072,Z3305,Z3305⟩⟩⟩,⟨⟨⟨Z88,Z3602,(R (R (R Z7260 u10 10) u74 74) u99 99),Z88⟩,⟨(R u52 Z996 52),(R Z4636 u56 56),(R u52 Z996 52),(R u52 Z996 52)⟩,⟨(R u37 Z1972 37),Z5607,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2834,Z6666,Z2834,Z2834⟩⟩,⟨⟨Z335,Z3823,(R Z7460 u99 99),Z335⟩,⟨(R (R Z1356 u74 74) u94 94),(R Z4827 u8 8),(R (R Z1356 u74 74) u94 94),(R (R Z1356 u74 74) u94 94)⟩,⟨(R u108 Z2266 108),Z5845,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u121 Z2981 121),Z6843,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z650,Z4092,(R (R Z7775 u99 99) u104 104),Z650⟩,⟨Z1514,Z5089,Z1514,Z1514⟩,⟨Z2403,Z6097,Z2403,Z2403⟩,⟨Z3211,(R Z6979 u88 88),Z3211,Z3211⟩⟩,⟨⟨Z778,Z4384,Z778,Z778⟩,⟨(R Z1733 u38 38),Z5354,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R (R Z2644 u99 99) u116 116),Z6342,(R (R Z2644 u99 99) u116 116),(R (R Z2644 u99 99) u116 116)⟩,⟨Z3337,(R Z7129 u104 104),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z141,Z3645,(R Z7296 u94 94),Z141⟩,⟨Z1095,Z4692,Z1095,Z1095⟩,⟨(R u121 Z2096 121),(R Z5694 u56 56),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2887,Z6729,Z2887,Z2887⟩⟩,⟨⟨Z406,Z3864,(R (R Z7644 u88 88) u104 104),Z406⟩,⟨(R u91 Z1389 91),(R Z4856 u8 8),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u37 Z2294 37),Z5953,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u108 Z3094 108),Z6875,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨Z681,Z4160,(R Z7810 u104 104),Z681⟩,⟨(R u27 Z1560 27),Z5138,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2438,Z6160,Z2438,Z2438⟩,⟨Z3258,(R Z7006 u99 99),Z3258,Z3258⟩⟩,⟨⟨Z807,Z4452,Z807,Z807⟩,⟨Z1789,Z5405,Z1789,Z1789⟩,⟨Z2700,(R (R Z6499 u94 94) u99 99),Z2700,Z2700⟩,⟨Z3386,Z7164,Z3386,Z3386⟩⟩⟩,⟨⟨⟨Z186,Z3710,(R Z7364 u99 99),Z186⟩,⟨(R Z1170 u21 21),(R Z4752 u8 8),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨Z2148,Z5750,Z2148,Z2148⟩,⟨(R u121 Z2933 121),(R (R Z6754 u10 10) u74 74),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u91 Z554 91),Z3891,(R Z7679 u88 88),(R u91 Z554 91)⟩,⟨(R u91 Z1421 91),(R Z4883 u8 8),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2342,Z6008,Z2342,Z2342⟩,⟨(R u121 Z3143 121),(R (R Z6902 u10 10) u74 74),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R (R Z723 u74 74) u94 94),Z4236,(R (R Z723 u74 74) u94 94),(R (R Z723 u74 74) u94 94)⟩,⟨(R u91 Z1598 91),(R Z5187 u56 56),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2471,(R (R (R Z6202 u10 10) u74 74) u104 104),Z2471,Z2471⟩,⟨(R Z3288 u56 56),Z7036,(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩,⟨⟨Z823,Z4516,Z823,Z823⟩,⟨(R u37 Z1879 37),(R Z5460 u56 56),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2760,Z6562,Z2760,Z2760⟩,⟨Z3469,(R (R (R Z7194 u10 10) u74 74) u104 104),Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3572,(R (R (R Z7245 u10 10) u74 74) u94 94),(R u65 Z32 65)⟩,⟨(R u27 Z941 27),Z4588,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1939 101),Z5507,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2801,(R Z6618 u104 104),Z2801,Z2801⟩⟩,⟨⟨(R Z294 u69 69),Z3763,(R Z7442 u94 94),(R Z294 u69 69)⟩,⟨(R (R Z1227 u8 8) u56 56),(R (R Z4795 u8 8) u56 56),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u108 Z2254 108),(R Z5784 u56 56),(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u57 Z2953 57),(R Z6819 u88 88),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u108 Z611 108),(R Z4040 u8 8),(R Z7745 u104 104),(R u108 Z611 108)⟩,⟨Z1502,Z4988,Z1502,Z1502⟩,⟨Z2378,(R Z6070 u104 104),Z2378,Z2378⟩,⟨Z3187,Z6931,Z3187,Z3187⟩⟩,⟨⟨Z760,Z4324,Z760,Z760⟩,⟨(R Z1655 u94 94),(R Z5273 u56 56),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u82 Z2585 82),Z6285,(R u82 Z2585 82),(R u82 Z2585 82)⟩,⟨Z3309,Z7079,Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3615,(R (R (R Z7266 u10 10) u74 74) u104 104),(R u1 Z92 1)⟩,⟨(R u52 Z1008 52),Z4652,(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R u101 Z1999 101),Z5636,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2841,Z6708,Z2841,Z2841⟩⟩,⟨⟨(R Z349 u69 69),Z3833,(R Z7466 u104 104),(R Z349 u69 69)⟩,⟨(R u27 Z1372 27),(R Z4838 u8 8),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u108 Z2270 108),Z5850,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z6850 u99 99),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z663,(R Z4108 u56 56),(R Z7786 u99 99),Z663⟩,⟨Z1518,Z5093,Z1518,Z1518⟩,⟨Z2416,(R (R Z6104 u10 10) u74 74),Z2416,Z2416⟩,⟨Z3232,(R Z6986 u94 94),Z3232,Z3232⟩⟩,⟨⟨Z787,Z4404,Z787,Z787⟩,⟨(R Z1737 u38 38),Z5371,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u52 Z2650 52),(R (R Z6459 u88 88) u99 99),(R u52 Z2650 52),(R u52 Z2650 52)⟩,⟨Z3352,(R Z7139 u99 99),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3663,(R (R Z7335 u88 88) u104 104),(R Z166 u8 8)⟩,⟨Z1115,Z4704,Z1115,Z1115⟩,⟨(R u121 Z2109 121),Z5714,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R (R Z2909 u88 88) u104 104),(R Z6736 u88 88),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z450 65),Z3873,(R Z7650 u88 88),(R u65 Z450 65)⟩,⟨(R u91 Z1393 91),(R Z4861 u8 8),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u101 Z2310 101),Z5958,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 Z3106 57),Z6886,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z691,(R Z4176 u56 56),(R Z7817 u104 104),Z691⟩,⟨(R u27 Z1570 27),Z5151,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2445,(R (R Z6174 u10 10) u74 74),Z2445,Z2445⟩,⟨Z3263,(R Z7011 u104 104),Z3263,Z3263⟩⟩,⟨⟨Z811,Z4468,Z811,Z811⟩,⟨(R u52 Z1821 52),(R Z5413 u56 56),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u37 Z2714 37),(R Z6528 u94 94),(R u37 Z2714 37),(R u37 Z2714 37)⟩,⟨Z3433,(R (R (R Z7177 u10 10) u74 74) u94 94),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z190,Z3718,(R Z7369 u99 99),Z190⟩,⟨(R u85 Z1187 85),(R Z4759 u8 8),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨Z2160,Z5760,Z2160,Z2160⟩,⟨(R u121 Z2937 121),(R (R Z6759 u10 10) u74 74),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z560,(R Z3984 u8 8),(R Z7692 u94 94),Z560⟩,⟨(R u91 Z1425 91),(R Z4887 u8 8),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R Z2351 u38 38),(R (R Z6033 u10 10) u74 74),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3158,(R (R (R Z6908 u10 10) u74 74) u99 99),Z3158,Z3158⟩⟩,⟨⟨Z728,Z4248,Z728,Z728⟩,⟨Z1617,Z5191,Z1617,Z1617⟩,⟨(R u108 Z2480 108),(R (R Z6210 u10 10) u74 74),(R u108 Z2480 108),(R u108 Z2480 108)⟩,⟨Z3293,(R (R (R Z7042 u10 10) u74 74) u94 94),Z3293,Z3293⟩⟩,⟨⟨Z828,Z4532,Z828,Z828⟩,⟨(R u37 Z1885 37),(R Z5469 u56 56),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R (R Z2776 u38 38) u56 56),(R Z6578 u99 99),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩,⟨Z3475,(R (R Z7200 u10 10) u74 74),Z3475,Z3475⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3540,(R (R (R (R Z7230 u10 10) u74 74) u88 88) u104 104),(R u1 Z5 1)⟩,⟨(R u82 Z924 82),Z4552,(R u82 Z924 82),(R u82 Z924 82)⟩,⟨(R u101 Z1892 101),Z5487,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2784,(R Z6592 u99 99),Z2784,Z2784⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3743,(R Z7376 u104 104),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1194,(R Z4766 u8 8),Z1194,Z1194⟩,⟨(R Z2193 u44 44),Z5772,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2942 121),(R Z6771 u104 104),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R Z587 u10 10) u44 44),(R Z4004 u8 8),(R (R Z7700 u94 94) u99 99),(R (R Z587 u10 10) u44 44)⟩,⟨(R u91 Z1430 91),(R Z4895 u8 8),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2359,(R Z6053 u88 88),Z2359,Z2359⟩,⟨Z3173,(R (R Z6915 u10 10) u74 74),Z3173,Z3173⟩⟩,⟨⟨Z739,Z4276,Z739,Z739⟩,⟨Z1626,Z5215,Z1626,Z1626⟩,⟨(R Z2537 u81 81),(R (R Z6224 u10 10) u74 74),(R Z2537 u81 81),(R Z2537 u81 81)⟩,⟨Z3298,(R (R Z7048 u10 10) u74 74),Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3589,(R (R Z7251 u10 10) u74 74),(R u1 Z42 1)⟩,⟨(R u91 Z971 91),(R Z4608 u56 56),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1959 37),Z5591,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2806,(R Z6625 u104 104),Z2806,Z2806⟩⟩,⟨⟨Z300,Z3810,Z7451,Z300⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z4803 u8 8),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2259 108),(R Z5813 u56 56),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u121 Z2974 121),(R Z6829 u94 94),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z640,Z4060,Z7757,Z640⟩,⟨Z1507,(R Z5047 u56 56),Z1507,Z1507⟩,⟨Z2388,Z6082,Z2388,Z2388⟩,⟨Z3201,Z6940,Z3201,Z3201⟩⟩,⟨⟨Z771,Z4348,Z771,Z771⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5294 u56 56),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u52 Z2595 52),(R Z6314 u99 99),(R u52 Z2595 52),(R u52 Z2595 52)⟩,⟨Z3314,(R Z7112 u88 88),Z3314,Z3314⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3633,(R (R Z7278 u10 10) u74 74),(R u1 Z104 1)⟩,⟨(R u85 Z1070 85),Z4664,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R (R Z2033 u8 8) u38 38),Z5661,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨Z2852,(R Z6720 u94 94),Z2852,Z2852⟩⟩,⟨⟨Z384,Z3854,Z7481,Z384⟩,⟨(R u91 Z1381 91),(R Z4846 u8 8),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2275 108),(R Z5858 u56 56),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z6857 u104 104),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R Z670 u69 69),Z4128,(R Z7795 u99 99),(R Z670 u69 69)⟩,⟨Z1523,Z5107,Z1523,Z1523⟩,⟨Z2430,(R Z6134 u99 99),Z2430,Z2430⟩,⟨Z3240,Z6996,Z3240,Z3240⟩⟩,⟨⟨(R Z798 u8 8),Z4424,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1761,Z5379,Z1761,Z1761⟩,⟨(R u52 Z2661 52),(R Z6469 u88 88),(R u52 Z2661 52),(R u52 Z2661 52)⟩,⟨Z3375,(R Z7146 u104 104),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z175,Z3690,(R (R Z7344 u94 94) u99 99),Z175⟩,⟨(R u82 Z1140 82),(R Z4716 u56 56),(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨(R Z2138 u44 44),Z5736,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u57 Z2917 57),Z6742,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u27 Z524 27),Z3880,(R (R Z7658 u88 88) u99 99),(R u27 Z524 27)⟩,⟨(R u27 Z1398 27),(R Z4866 u8 8),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u101 Z2320 101),Z5972,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 Z3118 57),(R Z6893 u104 104),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z706,Z4200,Z706,Z706⟩,⟨(R u91 Z1585 91),Z5156,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2458 u44 44),(R (R (R Z6192 u10 10) u74 74) u94 94),(R Z2458 u44 44),(R Z2458 u44 44)⟩,⟨Z3270,Z7024,Z3270,Z3270⟩⟩,⟨⟨Z816,Z4488,Z816,Z816⟩,⟨(R u52 Z1830 52),Z5432,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u101 Z2738 101),(R Z6540 u104 104),(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3443,(R (R Z7183 u10 10) u74 74),Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3550,(R (R (R Z7236 u10 10) u74 74) u88 88),(R u1 Z11 1)⟩,⟨(R u82 Z929 82),Z4568,(R u82 Z929 82),(R u82 Z929 82)⟩,⟨(R u101 Z1898 101),Z5493,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2793,(R Z6605 u104 104),Z2793,Z2793⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3750,(R Z7424 u88 88),(R (R Z270 u8 8) u38 38)⟩,⟨Z1206,(R Z4774 u8 8),Z1206,Z1206⟩,⟨(R u108 Z2203 108),Z5776,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨Z2946,Z6783,Z2946,Z2946⟩⟩,⟨⟨(R (R Z591 u10 10) u44 44),(R Z4020 u8 8),(R Z7735 u99 99),(R (R Z591 u10 10) u44 44)⟩,⟨(R Z1469 u21 21),(R (R Z4899 u8 8) u56 56),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2367,(R Z6058 u94 94),Z2367,Z2367⟩,⟨Z3179,(R Z6921 u94 94),Z3179,Z3179⟩⟩,⟨⟨Z751,Z4292,Z751,Z751⟩,⟨Z1630,Z5236,Z1630,Z1630⟩,⟨(R u52 Z2553 52),Z6254,(R u52 Z2553 52),(R u52 Z2553 52)⟩,⟨Z3302,(R Z7060 u104 104),Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3595,(R (R Z7256 u10 10) u74 74),(R u82 (R u65 Z67 65) 82)⟩,⟨(R Z985 u81 81),Z4624,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u37 Z1969 37),Z5601,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R Z2829 u56 56),Z6654,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R Z324 u8 8),Z3816,(R Z7456 u99 99),(R Z324 u8 8)⟩,⟨(R Z1329 u18 18),(R Z4820 u8 8),(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨(R u108 Z2263 108),(R Z5834 u56 56),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u121 Z2978 121),(R Z6839 u99 99),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z645,Z4080,(R (R Z7771 u99 99) u104 104),Z645⟩,⟨Z1511,Z5083,Z1511,Z1511⟩,⟨Z2395,Z6093,Z2395,Z2395⟩,⟨(R Z3208 u94 94),(R (R Z6974 u88 88) u104 104),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨Z775,Z4364,Z775,Z775⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5305,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2633,(R Z6320 u104 104),Z2633,Z2633⟩,⟨Z3322,(R Z7122 u94 94),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3641,(R (R Z7284 u10 10) u74 74),(R u65 Z125 65)⟩,⟨(R u85 (R Z1092 u69 69) 85),(R Z4680 u56 56),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u57 Z2067 57),Z5677,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2856,Z6725,Z2856,Z2856⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z3861,(R (R Z7633 u88 88) u94 94),(R (R Z403 u88 88) u104 104)⟩,⟨(R u91 Z1385 91),(R Z4852 u8 8),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u37 Z2285 37),(R Z5869 u56 56),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u52 Z3070 52),(R Z6862 u104 104),(R u52 Z3070 52),(R u52 Z3070 52)⟩⟩,⟨⟨Z675,Z4148,(R Z7806 u104 104),Z675⟩,⟨(R u27 Z1554 27),Z5117,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2434,Z6148,Z2434,Z2434⟩,⟨Z3247,(R (R Z7001 u99 99) u104 104),Z3247,Z3247⟩⟩,⟨⟨Z804,Z4440,Z804,Z804⟩,⟨Z1786,Z5402,Z1786,Z1786⟩,⟨(R (R u52 Z2670 52) u56 56),(R Z6496 u94 94),(R (R u52 Z2670 52) u56 56),(R (R u52 Z2670 52) u56 56)⟩,⟨Z3382,(R Z7151 u104 104),Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z181,Z3696,Z7356,Z181⟩,⟨Z1157,Z4732,Z1157,Z1157⟩,⟨(R (R Z2143 u10 10) u44 44),(R Z5747 u56 56),(R (R Z2143 u10 10) u44 44),(R (R Z2143 u10 10) u44 44)⟩,⟨(R u121 Z2930 121),(R (R Z6749 u10 10) u74 74),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u91 Z546 91),Z3885,(R (R Z7665 u88 88) u104 104),(R u91 Z546 91)⟩,⟨(R u27 Z1402 27),(R Z4874 u8 8),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2335,(R Z5996 u99 99),Z2335,Z2335⟩,⟨(R u121 Z3137 121),Z6899,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R (R Z720 u74 74) u94 94),Z4224,(R (R Z720 u74 74) u94 94),(R (R Z720 u74 74) u94 94)⟩,⟨(R u91 Z1592 91),Z5180,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2465,(R (R (R Z6198 u10 10) u74 74) u99 99),Z2465,Z2465⟩,⟨Z3277,Z7029,Z3277,Z3277⟩⟩,⟨⟨Z820,Z4504,Z820,Z820⟩,⟨(R u108 Z1859 108),Z5452,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u101 (R u85 Z2746 85) 101),Z6550,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨Z3463,(R (R (R Z7191 u10 10) u74 74) u94 94),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3566,(R (R (R (R Z7240 u10 10) u74 74) u94 94) u104 104),(R u65 Z23 65)⟩,⟨(R u82 (R Z933 u81 81) 82),Z4584,(R u82 (R Z933 u81 81) 82),(R u82 (R Z933 u81 81) 82)⟩,⟨(R u101 Z1936 101),(R Z5504 u56 56),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2797,(R Z6610 u104 104),Z2797,Z2797⟩⟩,⟨⟨Z287,Z3759,(R Z7434 u94 94),Z287⟩,⟨(R (R Z1224 u8 8) u56 56),(R Z4785 u8 8),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u108 Z2251 108),Z5780,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u57 Z2950 57),Z6790,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z608,(R (R Z4033 u8 8) u56 56),(R Z7740 u99 99),Z608⟩,⟨(R u85 Z1493 85),(R Z4903 u8 8),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2374,(R Z6066 u99 99),Z2374,Z2374⟩,⟨Z3183,Z6926,Z3183,Z3183⟩⟩,⟨⟨Z757,Z4308,Z757,Z757⟩,⟨Z1651,Z5263,Z1651,Z1651⟩,⟨(R u82 Z2574 82),(R Z6264 u104 104),(R u82 Z2574 82),(R u82 Z2574 82)⟩,⟨Z3306,(R Z7073 u99 99),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3603,(R (R (R Z7262 u10 10) u74 74) u99 99),(R u1 Z89 1)⟩,⟨(R u52 Z999 52),Z4640,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R u37 Z1973 37),(R Z5613 u56 56),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2837,Z6680,Z2837,Z2837⟩⟩,⟨⟨Z336,Z3824,(R Z7462 u104 104),Z336⟩,⟨(R u27 Z1363 27),(R Z4828 u8 8),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u108 Z2267 108),(R Z5847 u56 56),(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u121 Z2982 121),Z6845,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z654,Z4096,(R Z7782 u99 99),Z654⟩,⟨Z1515,Z5090,Z1515,Z1515⟩,⟨Z2406,Z6100,Z2406,Z2406⟩,⟨Z3214,(R Z6980 u88 88),Z3214,Z3214⟩⟩,⟨⟨Z781,Z4388,Z781,Z781⟩,⟨(R Z1734 u38 38),Z5366,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R (R Z2645 u99 99) u116 116),(R Z6456 u88 88),(R (R Z2645 u99 99) u116 116),(R (R Z2645 u99 99) u116 116)⟩,⟨Z3339,Z7131,Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z161,Z3649,(R Z7298 u99 99),Z161⟩,⟨Z1109,(R Z4693 u56 56),Z1109,Z1109⟩,⟨(R u121 Z2100 121),(R Z5703 u56 56),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R (R Z2906 u104 104) u116 116),Z6730,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R u1 Z417 1),Z3866,(R Z7646 u88 88),(R u1 Z417 1)⟩,⟨(R u91 Z1390 91),(R Z4857 u8 8),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u37 Z2296 37),Z5954,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u108 Z3097 108),Z6876,(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨Z685,Z4164,(R Z7811 u104 104),Z685⟩,⟨(R u27 Z1564 27),Z5141,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2439,(R (R Z6170 u10 10) u74 74),Z2439,Z2439⟩,⟨Z3259,(R Z7007 u99 99),Z3259,Z3259⟩⟩,⟨⟨Z808,(R Z4456 u56 56),Z808,Z808⟩,⟨Z1791,(R Z5408 u56 56),Z1791,Z1791⟩,⟨(R u37 Z2703 37),(R (R Z6500 u94 94) u99 99),(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3388,Z7170,Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z187,Z3713,(R Z7365 u99 99),Z187⟩,⟨Z1173,(R Z4753 u8 8),Z1173,Z1173⟩,⟨(R u108 Z2154 108),Z5751,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u121 Z2934 121),(R (R (R Z6755 u10 10) u74 74) u99 99),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u91 Z555 91),Z3962,(R Z7680 u88 88),(R u91 Z555 91)⟩,⟨(R u91 Z1422 91),(R Z4884 u8 8),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2345,Z6010,Z2345,Z2345⟩,⟨(R u121 Z3144 121),(R (R (R Z6905 u10 10) u74 74) u88 88),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z724,(R Z4239 u56 56),Z724,Z724⟩,⟨Z1606,(R Z5188 u56 56),Z1606,Z1606⟩,⟨(R u108 Z2473 108),(R (R (R Z6203 u10 10) u74 74) u104 104),(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨(R Z3290 u56 56),(R (R Z7037 u10 10) u74 74),(R Z3290 u56 56),(R Z3290 u56 56)⟩⟩,⟨⟨Z825,Z4520,Z825,Z825⟩,⟨(R u37 Z1880 37),Z5461,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2762,Z6564,Z2762,Z2762⟩,⟨Z3470,(R (R Z7196 u10 10) u74 74),Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3574,(R (R (R Z7246 u10 10) u74 74) u94 94),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨(R u27 Z945 27),Z4592,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1940 101),Z5508,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2802,(R Z6619 u104 104),Z2802,Z2802⟩⟩,⟨⟨(R Z295 u69 69),Z3764,(R Z7444 u99 99),(R Z295 u69 69)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z4797 u8 8),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2255 108),(R Z5785 u56 56),(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u57 Z2954 57),(R (R Z6820 u88 88) u99 99),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z612 u74 74),(R Z4044 u8 8),(R Z7746 u104 104),(R Z612 u74 74)⟩,⟨Z1503,(R Z5017 u56 56),Z1503,Z1503⟩,⟨Z2379,(R Z6071 u104 104),Z2379,Z2379⟩,⟨Z3192,(R Z6935 u94 94),Z3192,Z3192⟩⟩,⟨⟨Z765,Z4328,Z765,Z765⟩,⟨(R (R Z1656 u88 88) u94 94),Z5276,(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨(R u82 Z2586 82),Z6286,(R u82 Z2586 82),(R u82 Z2586 82)⟩,⟨Z3310,Z7080,Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3616,(R (R (R Z7267 u10 10) u74 74) u104 104),(R u1 Z99 1)⟩,⟨(R Z1010 u18 18),Z4656,(R Z1010 u18 18),(R Z1010 u18 18)⟩,⟨(R u101 Z2000 101),(R Z5639 u56 56),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2842,Z6713,Z2842,Z2842⟩⟩,⟨⟨(R Z350 u69 69),Z3835,(R Z7467 u104 104),(R Z350 u69 69)⟩,⟨(R u27 Z1377 27),(R Z4839 u8 8),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2271 108),Z5851,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z6851 u99 99),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R Z665 u69 69),Z4112,(R Z7788 u99 99),(R Z665 u69 69)⟩,⟨Z1519,Z5095,Z1519,Z1519⟩,⟨Z2417,Z6106,Z2417,Z2417⟩,⟨Z3233,(R Z6990 u94 94),Z3233,Z3233⟩⟩,⟨⟨Z789,(R Z4408 u56 56),Z789,Z789⟩,⟨Z1752,Z5372,Z1752,Z1752⟩,⟨(R u52 Z2651 52),(R (R Z6460 u88 88) u99 99),(R u52 Z2651 52),(R u52 Z2651 52)⟩,⟨Z3353,(R Z7140 u99 99),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3665,(R Z7337 u88 88),(R Z167 u8 8)⟩,⟨(R (R Z1117 u18 18) u21 21),Z4708,(R (R Z1117 u18 18) u21 21),(R (R Z1117 u18 18) u21 21)⟩,⟨Z2112,Z5715,Z2112,Z2112⟩,⟨(R (R (R Z2910 u88 88) u104 104) u116 116),(R Z6737 u94 94),(R (R (R Z2910 u88 88) u104 104) u116 116),(R (R (R Z2910 u88 88) u104 104) u116 116)⟩⟩,⟨⟨(R Z455 u74 74),Z3874,(R (R (R Z7652 u88 88) u99 99) u104 104),(R Z455 u74 74)⟩,⟨Z1394,(R Z4862 u8 8),Z1394,Z1394⟩,⟨(R u101 Z2311 101),(R (R Z5961 u10 10) u74 74),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 Z3110 57),(R Z6889 u88 88),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R Z694 u10 10),Z4180,Z7835,(R Z694 u10 10)⟩,⟨(R u27 Z1571 27),Z5152,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2449,(R (R (R Z6185 u10 10) u74 74) u88 88),Z2449,Z2449⟩,⟨Z3264,(R Z7013 u104 104),Z3264,Z3264⟩⟩,⟨⟨Z812,Z4472,Z812,Z812⟩,⟨Z1822,(R Z5414 u56 56),Z1822,Z1822⟩,⟨(R u101 Z2729 101),(R Z6533 u99 99),(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3434,(R (R Z7178 u10 10) u74 74),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z191,Z3719,(R Z7371 u104 104),Z191⟩,⟨(R u85 Z1188 85),(R Z4761 u8 8),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R Z2168 u74 74),(R Z5764 u56 56),(R Z2168 u74 74),(R Z2168 u74 74)⟩,⟨(R u121 Z2938 121),(R (R Z6761 u10 10) u74 74),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z565,(R Z3988 u8 8),(R Z7694 u94 94),Z565⟩,⟨(R u91 Z1426 91),(R Z4888 u8 8),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2353 u38 38),(R (R Z6034 u10 10) u74 74),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3160,(R (R (R Z6909 u10 10) u74 74) u104 104),Z3160,Z3160⟩⟩,⟨⟨Z729,Z4252,Z729,Z729⟩,⟨Z1618,Z5199,Z1618,Z1618⟩,⟨(R Z2485 u104 104),(R (R Z6211 u10 10) u74 74),(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨Z3294,(R (R Z7043 u10 10) u74 74),Z3294,Z3294⟩⟩,⟨⟨Z829,Z4536,Z829,Z829⟩,⟨(R (R u37 Z1888 37) u38 38),Z5472,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R (R Z2777 u38 38) u56 56),(R Z6580 u99 99),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩,⟨Z3512,(R (R Z7201 u10 10) u74 74),Z3512,Z3512⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3545,(R (R (R Z7232 u10 10) u74 74) u88 88),(R u1 Z7 1)⟩,⟨(R u82 Z925 82),Z4556,(R u82 Z925 82),(R u82 Z925 82)⟩,⟨(R u101 Z1894 101),(R Z5490 u56 56),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2790,(R Z6594 u99 99),Z2790,Z2790⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3746,Z7383,(R u37 (R u1 Z212 1) 37)⟩,⟨(R Z1199 u88 88),(R Z4767 u8 8),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z2194 u44 44),Z5773,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 Z2943 121),Z6774,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R Z588 u10 10) u44 44),(R Z4008 u8 8),(R (R Z7703 u94 94) u99 99),(R (R Z588 u10 10) u44 44)⟩,⟨Z1446,(R Z4896 u8 8),Z1446,Z1446⟩,⟨Z2361,(R Z6055 u88 88),Z2361,Z2361⟩,⟨Z3174,(R (R Z6916 u10 10) u74 74),Z3174,Z3174⟩⟩,⟨⟨Z745,Z4280,Z745,Z745⟩,⟨Z1627,Z5217,Z1627,Z1627⟩,⟨Z2541,(R (R Z6228 u10 10) u74 74),Z2541,Z2541⟩,⟨Z3299,(R (R Z7050 u10 10) u74 74),Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3591,(R (R Z7252 u10 10) u74 74),(R u65 Z62 65)⟩,⟨(R u91 Z979 91),Z4612,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1960 37),(R Z5594 u56 56),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2821,(R Z6626 u104 104),Z2821,Z2821⟩⟩,⟨⟨(R Z321 u8 8),Z3811,Z7452,(R Z321 u8 8)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z4806 u8 8),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2260 108),(R Z5819 u56 56),(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u121 Z2975 121),(R (R Z6830 u94 94) u99 99),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z642,Z4068,Z7761,Z642⟩,⟨Z1508,(R Z5053 u56 56),Z1508,Z1508⟩,⟨Z2389,Z6084,Z2389,Z2389⟩,⟨Z3205,(R (R Z6971 u88 88) u94 94),Z3205,Z3205⟩⟩,⟨⟨Z772,Z4352,Z772,Z772⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5299 u56 56),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u52 Z2597 52),(R Z6316 u99 99),(R u52 Z2597 52),(R u52 Z2597 52)⟩,⟨Z3315,(R Z7115 u88 88),Z3315,Z3315⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3635,(R (R Z7280 u10 10) u74 74),(R u65 Z115 65)⟩,⟨(R u85 Z1083 85),Z4668,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),(R Z5668 u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,⟨Z2853,Z6721,Z2853,Z2853⟩⟩,⟨⟨Z390,Z3858,Z7482,Z390⟩,⟨(R u91 Z1382 91),(R Z4847 u8 8),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2276,(R Z5863 u56 56),Z2276,Z2276⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z6858 u104 104),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z671,Z4132,(R Z7796 u99 99),Z671⟩,⟨Z1524,(R Z5111 u56 56),Z1524,Z1524⟩,⟨Z2431,(R Z6136 u99 99),Z2431,Z2431⟩,⟨Z3241,Z6998,Z3241,Z3241⟩⟩,⟨⟨(R Z799 u8 8),Z4428,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1762,Z5381,Z1762,Z1762⟩,⟨(R u52 Z2662 52),(R Z6473 u88 88),(R u52 Z2662 52),(R u52 Z2662 52)⟩,⟨Z3376,(R Z7147 u104 104),Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z176,Z3691,(R Z7347 u94 94),Z176⟩,⟨Z1148,(R Z4720 u56 56),Z1148,Z1148⟩,⟨(R (R Z2139 u10 10) u44 44),Z5737,(R (R Z2139 u10 10) u44 44),(R (R Z2139 u10 10) u44 44)⟩,⟨(R u57 Z2918 57),Z6745,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u27 Z531 27),Z3881,(R (R Z7661 u88 88) u104 104),(R u27 Z531 27)⟩,⟨(R u27 Z1399 27),(R Z4867 u8 8),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u101 Z2322 101),(R Z5984 u88 88),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3129,Z6895,Z3129,Z3129⟩⟩,⟨⟨Z712,Z4212,Z712,Z712⟩,⟨(R u91 Z1586 91),(R Z5168 u56 56),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2460 u44 44),(R (R Z6194 u10 10) u74 74),(R Z2460 u44 44),(R Z2460 u44 44)⟩,⟨Z3271,Z7025,Z3271,Z3271⟩⟩,⟨⟨Z817,Z4492,Z817,Z817⟩,⟨Z1831,(R Z5439 u56 56),Z1831,Z1831⟩,⟨(R u101 Z2740 101),Z6545,(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3446,(R (R Z7185 u10 10) u74 74),Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3551,(R (R (R Z7237 u10 10) u74 74) u88 88),(R u1 Z18 1)⟩,⟨(R u82 (R Z930 u81 81) 82),Z4572,(R u82 (R Z930 u81 81) 82),(R u82 (R Z930 u81 81) 82)⟩,⟨(R u101 Z1899 101),(R Z5495 u56 56),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2794,(R Z6606 u104 104),Z2794,Z2794⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3752,(R (R Z7425 u88 88) u99 99),(R (R Z271 u8 8) u38 38)⟩,⟨Z1212,(R Z4779 u8 8),Z1212,Z1212⟩,⟨Z2209,Z5777,Z2209,Z2209⟩,⟨(R u57 Z2947 57),(R Z6784 u99 99),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z596,(R Z4024 u8 8),(R Z7736 u99 99),Z596⟩,⟨Z1470,(R (R Z4900 u8 8) u56 56),Z1470,Z1470⟩,⟨Z2368,Z6062,Z2368,Z2368⟩,⟨Z3180,Z6922,Z3180,Z3180⟩⟩,⟨⟨Z752,Z4296,Z752,Z752⟩,⟨Z1631,(R Z5243 u56 56),Z1631,Z1631⟩,⟨(R u52 Z2555 52),(R Z6260 u99 99),(R u52 Z2555 52),(R u52 Z2555 52)⟩,⟨Z3303,Z7065,Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3596,(R (R (R (R Z7257 u10 10) u74 74) u99 99) u104 104),(R u65 Z68 65)⟩,⟨Z989,Z4628,Z989,Z989⟩,⟨(R u37 Z1970 37),(R Z5604 u56 56),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R Z2830 u56 56),Z6656,(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨Z332,Z3817,(R Z7458 u99 99),Z332⟩,⟨(R Z1330 u10 10),(R (R Z4822 u8 8) u56 56),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u108 Z2264 108),(R Z5839 u56 56),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u121 Z2979 121),(R Z6840 u104 104),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z647,Z4084,(R (R Z7773 u99 99) u104 104),Z647⟩,⟨Z1512,(R Z5084 u56 56),Z1512,Z1512⟩,⟨Z2398,Z6094,Z2398,Z2398⟩,⟨(R Z3209 u94 94),(R Z6976 u88 88),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨Z776,Z4372,Z776,Z776⟩,⟨Z1712,(R Z5308 u56 56),Z1712,Z1712⟩,⟨(R (R Z2641 u99 99) u116 116),Z6325,(R (R Z2641 u99 99) u116 116),(R (R Z2641 u99 99) u116 116)⟩,⟨Z3326,(R Z7126 u94 94),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3642,(R (R Z7285 u10 10) u74 74),(R u65 Z126 65)⟩,⟨(R u85 (R (R Z1093 u69 69) u81 81) 85),Z4684,(R u85 (R (R Z1093 u69 69) u81 81) 85),(R u85 (R (R Z1093 u69 69) u81 81) 85)⟩,⟨(R u57 Z2070 57),(R Z5689 u56 56),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨Z2857,Z6726,Z2857,Z2857⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z3862,(R (R Z7641 u88 88) u94 94),(R (R Z404 u88 88) u104 104)⟩,⟨(R u91 Z1387 91),(R Z4854 u8 8),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u37 Z2290 37),(R Z5870 u56 56),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R Z3075 u44 44),Z6869,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨Z679,Z4152,(R Z7807 u104 104),Z679⟩,⟨(R u27 Z1558 27),Z5127,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2435,Z6150,Z2435,Z2435⟩,⟨Z3251,(R Z7003 u99 99),Z3251,Z3251⟩⟩,⟨⟨Z805,Z4444,Z805,Z805⟩,⟨Z1787,Z5403,Z1787,Z1787⟩,⟨(R (R u52 Z2672 52) u56 56),(R (R Z6497 u94 94) u99 99),(R (R u52 Z2672 52) u56 56),(R (R u52 Z2672 52) u56 56)⟩,⟨Z3384,Z7158,Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z184,Z3707,Z7359,Z184⟩,⟨Z1158,(R (R Z4747 u8 8) u56 56),Z1158,Z1158⟩,⟨(R u108 Z2144 108),(R Z5748 u56 56),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u121 Z2931 121),(R (R (R Z6752 u10 10) u74 74) u88 88),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u91 Z548 91),Z3886,(R Z7673 u88 88),(R u91 Z548 91)⟩,⟨(R u27 Z1403 27),(R Z4878 u8 8),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2336,(R Z5998 u104 104),Z2336,Z2336⟩,⟨(R u121 Z3138 121),Z6900,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R Z721 u94 94),Z4228,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u91 Z1596 91),(R Z5183 u56 56),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u108 Z2467 108),(R (R (R Z6200 u10 10) u74 74) u99 99),(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3280,Z7030,Z3280,Z3280⟩⟩,⟨⟨Z821,Z4508,Z821,Z821⟩,⟨(R (R (R Z1867 u99 99) u104 104) u116 116),Z5457,(R (R (R Z1867 u99 99) u104 104) u116 116),(R (R (R Z1867 u99 99) u104 104) u116 116)⟩,⟨Z2753,Z6552,Z2753,Z2753⟩,⟨Z3465,(R (R Z7192 u10 10) u74 74),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3569,(R (R (R Z7242 u10 10) u74 74) u94 94),(R u65 Z25 65)⟩,⟨(R u82 (R Z934 u81 81) 82),Z4585,(R u82 (R Z934 u81 81) 82),(R u82 (R Z934 u81 81) 82)⟩,⟨(R u101 Z1937 101),(R Z5505 u56 56),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2798,(R Z6612 u104 104),Z2798,Z2798⟩⟩,⟨⟨Z288,Z3760,(R (R Z7435 u94 94) u99 99),Z288⟩,⟨(R (R Z1225 u8 8) u56 56),(R Z4787 u8 8),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u108 Z2252 108),Z5782,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u57 Z2951 57),Z6791,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u108 Z609 108),(R (R Z4035 u8 8) u56 56),(R Z7742 u104 104),(R u108 Z609 108)⟩,⟨(R Z1496 u94 94),(R Z4917 u56 56),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2376,(R Z6068 u99 99),Z2376,Z2376⟩,⟨Z3184,Z6927,Z3184,Z3184⟩⟩,⟨⟨Z758,Z4312,Z758,Z758⟩,⟨(R (R Z1653 u88 88) u94 94),(R Z5264 u56 56),(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨(R u82 Z2577 82),Z6270,(R u82 Z2577 82),(R u82 Z2577 82)⟩,⟨Z3307,(R Z7074 u104 104),Z3307,Z3307⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3613,(R (R (R Z7263 u10 10) u74 74) u99 99),(R u1 Z90 1)⟩,⟨Z1006,Z4644,Z1006,Z1006⟩,⟨(R u37 Z1974 37),Z5616,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2839,Z6702,Z2839,Z2839⟩⟩,⟨⟨(R Z347 u69 69),Z3825,(R Z7463 u104 104),(R Z347 u69 69)⟩,⟨(R u27 Z1365 27),(R (R Z4834 u8 8) u56 56),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2268 108),(R Z5848 u56 56),(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨Z2998,Z6847,Z2998,Z2998⟩⟩,⟨⟨Z656,Z4100,(R Z7784 u99 99),Z656⟩,⟨Z1516,Z5091,Z1516,Z1516⟩,⟨Z2411,(R (R Z6101 u10 10) u74 74),Z2411,Z2411⟩,⟨Z3219,(R Z6982 u94 94),Z3219,Z3219⟩⟩,⟨⟨Z783,Z4396,Z783,Z783⟩,⟨(R Z1735 u38 38),(R Z5369 u56 56),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2646 u99 99),(R (R Z6457 u88 88) u99 99),(R Z2646 u99 99),(R Z2646 u99 99)⟩,⟨Z3341,Z7134,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3651,(R Z7299 u104 104),(R Z163 u8 8)⟩,⟨Z1110,(R Z4696 u56 56),Z1110,Z1110⟩,⟨(R u121 Z2102 121),Z5711,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R (R Z2907 u88 88) u116 116),(R (R Z6731 u10 10) u74 74),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨(R u65 Z443 65),Z3867,(R Z7647 u88 88),(R u65 Z443 65)⟩,⟨(R u91 Z1391 91),(R Z4858 u8 8),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u101 Z2304 101),Z5955,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R Z3100 u116 116),Z6881,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z686,Z4168,(R Z7815 u104 104),Z686⟩,⟨(R u27 Z1565 27),(R Z5144 u56 56),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2443,(R (R Z6172 u10 10) u74 74),Z2443,Z2443⟩,⟨Z3260,(R Z7008 u99 99),Z3260,Z3260⟩⟩,⟨⟨Z809,Z4460,Z809,Z809⟩,⟨Z1818,Z5409,Z1818,Z1818⟩,⟨(R u37 Z2706 37),(R Z6509 u94 94),(R u37 Z2706 37),(R u37 Z2706 37)⟩,⟨Z3390,(R (R Z7173 u10 10) u74 74),Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z188,Z3715,(R Z7367 u99 99),Z188⟩,⟨(R Z1174 u21 21),(R Z4757 u8 8),(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u108 Z2155 108),Z5752,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u121 Z2935 121),(R (R (R Z6756 u10 10) u74 74) u104 104),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u91 Z557 91),(R Z3976 u8 8),(R (R Z7688 u94 94) u99 99),(R u91 Z557 91)⟩,⟨(R u91 Z1423 91),(R (R Z4885 u8 8) u56 56),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2348,Z6030,Z2348,Z2348⟩,⟨(R u121 Z3150 121),(R (R (R Z6906 u10 10) u74 74) u94 94),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z725,(R Z4240 u56 56),Z725,Z725⟩,⟨Z1608,(R Z5189 u56 56),Z1608,Z1608⟩,⟨(R u108 Z2474 108),(R (R (R Z6204 u10 10) u74 74) u104 104),(R u108 Z2474 108),(R u108 Z2474 108)⟩,⟨Z3291,(R (R Z7038 u10 10) u74 74),Z3291,Z3291⟩⟩,⟨⟨Z826,Z4524,Z826,Z826⟩,⟨(R u37 Z1881 37),Z5462,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2771,(R (R Z6570 u99 99) u104 104),Z2771,Z2771⟩,⟨Z3472,(R (R Z7197 u10 10) u74 74),Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3575,(R (R (R Z7247 u10 10) u74 74) u94 94),Z35⟩,⟨(R u27 Z954 27),Z4596,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1941 101),Z5529,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2803,(R Z6620 u104 104),Z2803,Z2803⟩⟩,⟨⟨(R Z296 u69 69),Z3783,(R Z7445 u104 104),(R Z296 u69 69)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z4800 u8 8),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2256 108),Z5787,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u57 Z2955 57),(R (R Z6821 u88 88) u104 104),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z618,(R Z4048 u8 8),(R Z7747 u104 104),Z618⟩,⟨Z1504,Z5020,Z1504,Z1504⟩,⟨Z2380,(R Z6072 u104 104),Z2380,Z2380⟩,⟨Z3195,Z6936,Z3195,Z3195⟩⟩,⟨⟨Z766,Z4332,Z766,Z766⟩,⟨(R Z1657 u88 88),Z5280,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u82 Z2587 82),Z6289,(R u82 Z2587 82),(R u82 Z2587 82)⟩,⟨Z3311,Z7081,Z3311,Z3311⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3619,(R (R (R Z7269 u10 10) u74 74) u104 104),(R u1 Z100 1)⟩,⟨(R u82 Z1018 82),(R Z4657 u56 56),(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨(R (R Z2009 u99 99) u104 104),(R Z5648 u56 56),(R (R Z2009 u99 99) u104 104),(R (R Z2009 u99 99) u104 104)⟩,⟨Z2847,(R (R Z6714 u10 10) u74 74),Z2847,Z2847⟩⟩,⟨⟨(R Z352 u69 69),Z3837,Z7474,(R Z352 u69 69)⟩,⟨(R u91 Z1378 91),(R Z4842 u8 8),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2272 108),Z5852,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z6853 u99 99),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R Z666 u69 69),Z4116,(R Z7789 u99 99),(R Z666 u69 69)⟩,⟨Z1520,(R Z5098 u56 56),Z1520,Z1520⟩,⟨Z2418,Z6110,Z2418,Z2418⟩,⟨Z3234,(R Z6992 u99 99),Z3234,Z3234⟩⟩,⟨⟨Z790,Z4412,Z790,Z790⟩,⟨Z1755,Z5376,Z1755,Z1755⟩,⟨(R u52 Z2655 52),(R (R Z6461 u88 88) u104 104),(R u52 Z2655 52),(R u52 Z2655 52)⟩,⟨Z3359,(R Z7142 u99 99),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z172,Z3666,(R Z7340 u88 88),Z172⟩,⟨(R u85 (R u82 Z1127 82) 85),(R Z4712 u56 56),(R u85 (R u82 Z1127 82) 85),(R u85 (R u82 Z1127 82) 85)⟩,⟨Z2117,Z5716,Z2117,Z2117⟩,⟨(R (R (R Z2911 u88 88) u104 104) u116 116),Z6738,(R (R (R Z2911 u88 88) u104 104) u116 116),(R (R (R Z2911 u88 88) u104 104) u116 116)⟩⟩,⟨⟨Z512,Z3875,(R (R Z7654 u88 88) u99 99),Z512⟩,⟨(R u27 Z1395 27),(R Z4863 u8 8),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u101 Z2313 101),(R (R Z5962 u10 10) u74 74),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 Z3111 57),(R Z6890 u94 94),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R Z697 u10 10),Z4184,Z7836,(R Z697 u10 10)⟩,⟨(R u27 Z1572 27),(R Z5153 u56 56),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2450,(R (R (R Z6186 u10 10) u74 74) u88 88),Z2450,Z2450⟩,⟨Z3265,(R Z7014 u104 104),Z3265,Z3265⟩⟩,⟨⟨Z813,Z4476,Z813,Z813⟩,⟨(R u52 Z1824 52),Z5415,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u101 Z2732 101),(R Z6534 u99 99),(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3437,(R (R (R Z7179 u10 10) u74 74) u99 99),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z192,Z3722,(R Z7372 u104 104),Z192⟩,⟨(R u85 Z1189 85),(R Z4762 u8 8),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨Z2170,Z5767,Z2170,Z2170⟩,⟨(R u121 Z2939 121),(R (R Z6762 u10 10) u74 74),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z570,(R Z3992 u8 8),(R Z7695 u94 94),Z570⟩,⟨(R u91 Z1427 91),(R (R Z4890 u8 8) u56 56),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2354 u38 38),(R (R Z6036 u10 10) u74 74),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3166,(R (R Z6911 u10 10) u74 74),Z3166,Z3166⟩⟩,⟨⟨Z731,Z4256,Z731,Z731⟩,⟨Z1620,Z5203,Z1620,Z1620⟩,⟨(R u57 Z2490 57),(R (R Z6212 u10 10) u74 74),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3295,(R (R (R Z7044 u10 10) u74 74) u99 99),Z3295,Z3295⟩⟩,⟨⟨(R u82 Z920 82),(R Z4540 u56 56),(R u82 Z920 82),(R u82 Z920 82)⟩,⟨(R u101 Z1889 101),(R Z5477 u56 56),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R Z2778 u38 38),(R Z6582 u99 99),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3527,(R (R (R (R Z7227 u10 10) u74 74) u88 88) u94 94),Z3527,Z3527⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41828 ok41828)

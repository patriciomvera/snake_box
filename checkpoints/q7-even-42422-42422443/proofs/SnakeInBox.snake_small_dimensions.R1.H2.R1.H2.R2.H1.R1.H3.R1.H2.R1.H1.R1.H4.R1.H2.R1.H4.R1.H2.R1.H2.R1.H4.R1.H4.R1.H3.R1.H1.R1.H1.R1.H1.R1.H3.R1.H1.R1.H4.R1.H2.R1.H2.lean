import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1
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
private def s30948 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162479) (lf 9445804930211334963268) (lf 57349)) (node (lf 130303739076749) (lf 9298167911833444024360) (lf 130303739076749) (lf 130303739076749)) (node (lf 6107619411) (lf 15839158380) (lf 6107619411) (lf 6107619411)) (node (lf 8389566565) (lf 9445804899425009385484) (lf 8389566565) (lf 8389566565))) (node (node (lf 122891) (lf 6862900447727854010392) (lf 122891) (lf 122891)) (node (lf 1564851) (lf 1144024268192858158) (lf 1564851) (lf 1564851)) (node (lf 1826911) (lf 999913478498795600) (lf 1826911) (lf 1826911)) (node (lf 141304224653501) (lf 9445723835731228196878) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 837756402579759250) (lf 131952939335708) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 106115557138605) (lf 1035953272043389028) (lf 106115557138605) (lf 106115557138605)) (node (lf 134706081112293) (lf 1062924286098227208) (lf 134706081112293) (lf 134706081112293)) (node (lf 3227907) (lf 140751448047696) (lf 3227907) (lf 3227907))) (node (node (lf 1351717) (lf 9150395795362336374814) (lf 1351717) (lf 1351717)) (node (lf 12027664488512300269574) (lf 806222408020246540) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 200118431989860) (lf 7674539165976971395084) (lf 200118431989860) (lf 200118431989860)) (node (lf 3359035) (lf 8781713118765142343716) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1204359) (lf 3473785) (lf 8781695123058330501190) (lf 1204359)) (node (lf 91277957943849737030778894) (lf 837768498280611892) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1761367) (lf 990890335318802468) (lf 1761367) (lf 1761367)) (node (lf 991351) (lf 8117261024846317568014) (lf 991351) (lf 991351))) (node (node (lf 9961593105864873598986) (lf 6862999526919656341528) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 8120705081) (lf 1080987067951611956) (lf 8120705081) (lf 8120705081)) (node (lf 139652943757470) (lf 1062977067421630568) (lf 139652943757470) (lf 139652943757470)) (node (lf 115457101795695841518534718) (lf 140747824168986) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 14832345243) (lf 9150395794262824747036) (lf 14832345243) (lf 14832345243)) (node (lf 4362592303) (lf 1080987070233313366) (lf 4362592303) (lf 4362592303)) (node (lf 108203214782563297027211302) (lf 8707754990291166740488) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3293453) (lf 1062934181702877210) (lf 3293453) (lf 3293453))) (node (node (lf 99517413499013) (lf 810742502201393192) (lf 99517413499013) (lf 99517413499013)) (node (lf 128106595131529) (lf 936847138179645452) (lf 128106595131529) (lf 128106595131529)) (node (lf 13503584176538450182190) (lf 882782497342308364) (lf 13503584176538450182190) (lf 13503584176538450182190)) (node (lf 3227973) (lf 990906273405468714) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13221798021) (lf 3342721) (lf 9445795929609149972560) (lf 13221798021)) (node (lf 434227) (lf 136352865026168) (lf 434227) (lf 434227)) (node (lf 8120967255) (lf 1112510066856788028) (lf 8120967255) (lf 8120967255)) (node (lf 9445854497302812360888) (lf 990869989521440782) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 945853788618670227) (lf 8265096191712208519192) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 33539064422427) (lf 9150620990736868098106) (lf 33539064422427) (lf 33539064422427)) (node (lf 15101321425) (lf 8559919828922833928200) (lf 15101321425) (lf 15101321425)) (node (lf 70927023808577) (lf 14898937898) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 14966579355) (lf 131954818383900) (lf 14966579355) (lf 14966579355)) (node (lf 17114325167) (lf 1135043461646352504) (lf 17114325167) (lf 17114325167)) (node (lf 66527500754985) (lf 9445732839631948070920) (lf 66527500754985) (lf 66527500754985)) (node (lf 3440927) (lf 9445732849527552720922) (lf 3440927) (lf 3440927))) (node (node (lf 15503532199) (lf 8486285992607378423848) (lf 15503532199) (lf 15503532199)) (node (lf 1810641) (lf 806234502782550030) (lf 1810641) (lf 1810641)) (node (lf 141303419363561) (lf 8191237151226128269324) (lf 141303419363561) (lf 141303419363561)) (node (lf 3260753) (lf 8560172059089269456956) (lf 3260753) (lf 3260753)))) (node (node (node (lf 13355835527) (lf 5829873772398985314328) (lf 13355835527) (lf 13355835527)) (node (lf 134702859460773) (lf 139654084264062) (lf 134702859460773) (lf 134702859460773)) (node (lf 53332555816989) (lf 1153029268759904324) (lf 53332555816989) (lf 53332555816989)) (node (lf 70926889607277) (lf 8117459183229922230286) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 1677910025) (lf 6641584557038233780252) (lf 1677910025) (lf 1677910025)) (node (lf 35738222026781) (lf 1135039060378615872) (lf 35738222026781) (lf 35738222026781)) (node (lf 64328745951333) (lf 120955406614536) (lf 64328745951333) (lf 64328745951333)) (node (lf 141304358904001) (lf 127556503011396) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 1286297) (lf 1080990364875931676) (lf 1286297) (lf 1286297)) (node (lf 1153027620231151800) (lf 882780298319126536) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 132506789159081) (lf 84671790792716) (lf 132506789159081) (lf 132506789159081)) (node (lf 3178801) (lf 7674737337554715590692) (lf 3178801) (lf 3178801))) (node (node (lf 128104447402121) (lf 9371783751342576058408) (lf 128104447402121) (lf 128104447402121)) (node (lf 7449862223) (lf 12013830180) (lf 7449862223) (lf 7449862223)) (node (lf 2007267) (lf 8781587004781436207116) (lf 2007267) (lf 2007267)) (node (lf 3424613) (lf 8707800059272789360708) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 548869) (lf 3342703) (lf 8707800060372300988486) (lf 548869)) (node (lf 1062952877763625100) (lf 9371972902526925963304) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 117661972979858) (lf 17181335680) (lf 117661972979858) (lf 117661972979858)) (node (lf 7852433461) (lf 107761669537806) (lf 7852433461) (lf 7852433461))) (node (node (lf 1206980094170578948) (lf 774711505085333528) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1564823) (lf 900822192135553076) (lf 1564823) (lf 1564823)) (node (lf 69825364451359) (lf 1062963873282097232) (lf 69825364451359) (lf 69825364451359)) (node (lf 9445872513900345131196) (lf 8707908115977032499214) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 102265185853586) (lf 6641611578635998052380) (lf 102265185853586) (lf 102265185853586)) (node (lf 139101174472877) (lf 131956832010342) (lf 139101174472877) (lf 139101174472877)) (node (lf 128108474179749) (lf 7305793433487435923464) (lf 128108474179749) (lf 128108474179749)) (node (lf 3514795) (lf 140752253354076) (lf 3514795) (lf 3514795))) (node (node (lf 95119098552483) (lf 9150422816960100646942) (lf 95119098552483) (lf 95119098552483)) (node (lf 127008023044231) (lf 9396215820) (lf 127008023044231) (lf 127008023044231)) (node (lf 16175177957) (lf 8781343810401557757964) (lf 16175177957) (lf 16175177957)) (node (lf 3522875) (lf 990899676335603754) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1089541) (lf 3375485) (lf 8191345275000580702288) (lf 1089541)) (node (lf 130854635823270) (lf 864793394579767354) (lf 130854635823270) (lf 130854635823270)) (node (lf 122609976631495) (lf 1153019921904435236) (lf 122609976631495) (lf 122609976631495)) (node (lf 2089207) (lf 7231862345302922264590) (lf 2089207) (lf 2089207))) (node (node (lf 1171597) (lf 7822257240352062128152) (lf 1171597) (lf 1171597)) (node (lf 12953526453) (lf 1135039059573309492) (lf 12953526453) (lf 12953526453)) (node (lf 70925010329693) (lf 1112519965682810988) (lf 70925010329693) (lf 70925010329693)) (node (lf 141304358756543) (lf 114360215797796) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 990895282651873420) (lf 8264979100320919928860) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4228341791) (lf 9150621011627589025888) (lf 4228341791) (lf 4228341791)) (node (lf 131407277777063) (lf 8191291192222633558024) (lf 131407277777063) (lf 131407277777063)) (node (lf 3244303) (lf 8191237158922709663770) (lf 3244303) (lf 3244303))) (node (node (lf 8412526040113757855906) (lf 954857690277511208) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1044945627757707400) (lf 999876091076919308) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 140203907735783) (lf 999876089398771724) (lf 140203907735783) (lf 140203907735783)) (node (lf 3162439) (lf 1071971067906097194) (lf 3162439) (lf 3162439)))) (node (node (node (lf 2617319431) (lf 837761894164414504) (lf 9445732885811436437596) (lf 2617319431)) (node (lf 1482931) (lf 1008922876307046484) (lf 1482931) (lf 1482931)) (node (lf 6510256153) (lf 891820490371940420) (lf 6510256153) (lf 6510256153)) (node (lf 2056315) (lf 7231970431693979353102) (lf 2056315) (lf 2056315))) (node (node (lf 5838675991) (lf 1080987066072563736) (lf 5838675991) (lf 5838675991)) (node (lf 94905178124558541550665754) (lf 131954818678848) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1153045214564942032) (lf 78074452492296) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 70926889394241) (lf 108864268189756) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 14966579343) (lf 9150539909450900865052) (lf 14966579343) (lf 14966579343)) (node (lf 4362592317) (lf 98417297514532) (lf 4362592317) (lf 4362592317)) (node (lf 1621361843598295080) (lf 5682236762817187397644) (lf 1621361843598295080) (lf 1621361843598295080)) (node (lf 3309861) (lf 990882084149346340) (lf 3309861) (lf 3309861))) (node (node (lf 1384489) (lf 6862999535715749363752) (lf 1384489) (lf 1384489)) (node (lf 1613965) (lf 882803942785318926) (lf 1613965) (lf 1613965)) (node (lf 132507057856721) (lf 9445615748240659480588) (lf 132507057856721) (lf 132507057856721)) (node (lf 3227993) (lf 8781541995173441486908) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1122313) (lf 6641530511643681980440) (lf 1122313) (lf 1122313)) (node (lf 1098979476296319140) (lf 6862999539014284247086) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 68725987057749) (lf 990900775847247923) (lf 68725987057749) (lf 68725987057749)) (node (lf 70926889492541) (lf 8781541969884674048014) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 12416393353) (lf 8412471988117571960860) (lf 12416393353) (lf 12416393353)) (node (lf 68723570860061) (lf 1008922878186094676) (lf 68723570860061) (lf 68723570860061)) (node (lf 57731139018789) (lf 130851011411976) (lf 57731139018789) (lf 57731139018789)) (node (lf 141304224686305) (lf 114362497499206) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 1581209) (lf 1144046257217454108) (lf 1581209) (lf 1581209)) (node (lf 811075) (lf 936823494652878856) (lf 811075) (lf 811075)) (node (lf 9150666052578913616040) (lf 107761535320076) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3326257) (lf 8781541981979301953572) (lf 3326257) (lf 3326257))) (node (node (lf 128105521160329) (lf 9298023796645367906344) (lf 128105521160329) (lf 128105521160329)) (node (lf 184724396580942) (lf 13154803780) (lf 184724396580942) (lf 184724396580942)) (node (lf 2023603) (lf 8707854071681992327180) (lf 2023603) (lf 2023603)) (node (lf 3424615) (lf 8560280149878373056580) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 548871) (lf 3424627) (lf 8560280150977884684358) (lf 548871)) (node (lf 3154468879) (lf 9298275998224501112872) (lf 3154468879) (lf 3154468879)) (node (lf 7852499029) (lf 90167939776548) (lf 7852499029) (lf 7852499029)) (node (lf 16712114357) (lf 122055320911886) (lf 16712114357) (lf 16712114357))) (node (node (lf 11610988677) (lf 109962706747416) (lf 11610988677) (lf 11610988677)) (node (lf 9076653869361316282518) (lf 9150422829054728552500) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 105785658228184424664121374) (lf 1153035865829670992) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 9445872510601273245884) (lf 10335109146) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 51131384569883) (lf 9150368772665060474908) (lf 51131384569883) (lf 51131384569883)) (node (lf 139100905906333) (lf 139654084493438) (lf 139100905906333) (lf 139100905906333)) (node (lf 9003074085041039229124) (lf 8560172030501967134728) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3211529) (lf 140752387571806) (lf 3211529) (lf 3211529))) (node (node (lf 125905692565667) (lf 8265105202209998159902) (lf 125905692565667) (lf 125905692565667)) (node (lf 126458200121478) (lf 135799081615372) (lf 126458200121478) (lf 126458200121478)) (node (lf 16175177901) (lf 7305649320498383061004) (lf 16175177901) (lf 16175177901)) (node (lf 3375425) (lf 1071964470836232234) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2483134469) (lf 3539325) (lf 9445723872015111913552) (lf 2483134469)) (node (lf 4362461225) (lf 109964049088576) (lf 4362461225) (lf 4362461225)) (node (lf 1108007568553951430) (lf 120958292295722) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8121131113) (lf 8191093037137563779086) (lf 8121131113) (lf 8121131113))) (node (node (lf 1155209) (lf 9150422813661565763608) (lf 1155209) (lf 1155209)) (node (lf 12953526441) (lf 1008916280176803898) (lf 12953526441) (lf 12953526441)) (node (lf 6510321745) (lf 76974940848136) (lf 6510321745) (lf 6510321745)) (node (lf 9445881521099733975230) (lf 129753378816036) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 52231030431759) (lf 8265006121918684200988) (lf 52231030431759) (lf 52231030431759)) (node (lf 8523341855) (lf 9298276029010826690656) (lf 8523341855) (lf 8523341855)) (node (lf 131407143297191) (lf 9445669789237164769288) (lf 131407143297191) (lf 131407143297191)) (node (lf 3490073) (lf 8117504225823265783834) (lf 3490073) (lf 3490073))) (node (node (lf 8412526040113757855876) (lf 1116987276863143976) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 745551) (lf 1044912087350706188) (lf 745551) (lf 745551)) (node (lf 139654084813030) (lf 1152998479011069964) (lf 139654084813030) (lf 139654084813030)) (node (lf 3162443) (lf 1062970465587003434) (lf 3162443) (lf 3162443)))) (node (node (node (lf 4764852231) (lf 1116985074618228776) (lf 9445795936206219739228) (lf 4764852231)) (node (lf 1482805) (lf 1117010366875762774) (lf 1482805) (lf 1482805)) (node (lf 1549304248956256280) (lf 936856486645727300) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 8523833435) (lf 7674728318260832927758) (lf 8523833435) (lf 8523833435))) (node (node (lf 14429659287) (lf 1117024659184746520) (lf 14429659287) (lf 14429659287)) (node (lf 138001528610971) (lf 8486511185782886891584) (lf 138001528610971) (lf 138001528610971)) (node (lf 126459139874978) (lf 8190993954647226564616) (lf 126459139874978) (lf 126459139874978)) (node (lf 14167680481138641207360) (lf 127555966140476) (lf 14167680481138641207360) (lf 14167680481138641207360))) (node (node (lf 8191210140077751713934) (lf 1080987066340999196) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8657575993) (lf 806222407751811080) (lf 8657575993) (lf 8657575993)) (node (lf 136904835915977) (lf 7305550241306580729868) (lf 136904835915977) (lf 136904835915977)) (node (lf 3522857) (lf 1153011673150603300) (lf 3522857) (lf 3522857))) (node (node (lf 2751766537) (lf 9297969753449839362088) (lf 2751766537) (lf 2751766537)) (node (lf 1062970472298741900) (lf 990890333842407438) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 1153054011731837136) (lf 8560181039900245147660) (lf 1153054011731837136) (lf 1153054011731837136)) (node (lf 3277149) (lf 8191246189211708604484) (lf 3277149) (lf 3277149)))) (node (node (node (lf 1188972293469052932) (lf 8264843990133075312664) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 417831) (lf 8486340039101441851438) (lf 417831) (lf 417831)) (node (lf 12839492374438441861204) (lf 1044943977214443590) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 114852675792889672658419772) (lf 8560226076996030562318) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 50029859676187) (lf 9297915703657241051164) (lf 50029859676187) (lf 50029859676187)) (node (lf 68723570810909) (lf 1008923977697722454) (lf 68723570810909) (lf 68723570810909)) (node (lf 64328208785445) (lf 7674584199774221926408) (lf 64328208785445) (lf 64328208785445)) (node (lf 141303419248833) (lf 129755660517446) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 1008911880251736216) (lf 6862945487022662680606) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 1459221259480481796) (lf 990890333439754248) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7449960547) (lf 122055186694156) (lf 7449960547) (lf 7449960547)) (node (lf 3473717) (lf 8560226089090658467876) (lf 3473717) (lf 3473717))) (node (node (lf 1044936279962468488) (lf 1035937876733116456) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 184724396580942) (lf 13960110160) (lf 184724396580942) (lf 184724396580942)) (node (lf 1859795) (lf 8707863078881247084556) (lf 1859795) (lf 1859795)) (node (lf 3211625) (lf 8707863109667572662340) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375481) (lf 8560289158177139441734) (lf 77978150488493595035746308)) (node (lf 4228243471) (lf 1008901985586118702) (lf 4228243471) (lf 4228243471)) (node (lf 134155184283858) (lf 891802894159364132) (lf 134155184283858) (lf 134155184283858)) (node (lf 16443547861) (lf 140747018862606) (lf 16443547861) (lf 16443547861))) (node (node (lf 1171471) (lf 131952939302936) (lf 1171471) (lf 1171471)) (node (lf 3825639449) (lf 1135017069340753972) (lf 3825639449) (lf 3825639449)) (node (lf 139653010940118) (lf 999920071542030428) (lf 139653010940118) (lf 139653010940118)) (node (lf 115457138711704186634747966) (lf 114359544709146) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 10478164998020038606860) (lf 8264952078723155656732) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 9298023808194401632412) (lf 9150548947436481200212) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 108203214782563847118798918) (lf 7674737322161552801800) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3178765) (lf 140753327095916) (lf 3178765) (lf 3178765))) (node (node (lf 125905692598437) (lf 9298167906335885885470) (lf 125905692598437) (lf 125905692598437)) (node (lf 128107132035271) (lf 891789696731340812) (lf 128107132035271) (lf 128107132035271)) (node (lf 16980484269) (lf 8707601870102859120652) (lf 16980484269) (lf 16980484269)) (node (lf 3522881) (lf 999907975236206634) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11074084997) (lf 3441023) (lf 8707908152260916215888) (lf 11074084997)) (node (lf 20401618990) (lf 1135012670757371968) (lf 20401618990) (lf 20401618990)) (node (lf 9076798001593970114710) (lf 140749501890602) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141303956283625) (lf 9445471634152094990350) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 114358739894408) (lf 131954818351128) (lf 114358739894408) (lf 114358739894408)) (node (lf 16711622809) (lf 8486457139288823463994) (lf 16711622809) (lf 16711622809)) (node (lf 12987084341976450695248) (lf 7305541231908302716936) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 70927023841401) (lf 13153894442) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 10551960982613777367054) (lf 9371810766343270563868) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 12819325103) (lf 1117024664285020260) (lf 12819325103) (lf 12819325103)) (node (lf 9076870067985174806694) (lf 8781641045777941495816) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3375389) (lf 9445669799132769419290) (lf 3375389) (lf 3375389))) (node (node (lf 6912598055) (lf 7084333443002902364200) (lf 6912598055) (lf 6912598055)) (node (lf 876611) (lf 1071955127001006092) (lf 876611) (lf 876611)) (node (lf 139654017630382) (lf 8560136003903971360780) (lf 139654017630382) (lf 139654017630382)) (node (lf 3342667) (lf 1062971565098647594) (lf 3342667) (lf 3342667)))) (node (node (node (lf 11208302727) (lf 131953072824366) (lf 8781713156148537688168) (lf 11208302727)) (node (lf 11363716797751741530148) (lf 1117015864433901664) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 6376087635) (lf 999906877402497092) (lf 6376087635) (lf 6376087635)) (node (lf 16980598971) (lf 8707745986390446866446) (lf 16980598971) (lf 16980598971))) (node (node (lf 14429708439) (lf 8264852999531353325596) (lf 14429708439) (lf 14429708439)) (node (lf 1126003273486450842) (lf 9371954901322555981888) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 57731139264549) (lf 9127149576) (lf 57731139264549) (lf 57731139264549)) (node (lf 141304359002305) (lf 108864805060676) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 1302681) (lf 8486529180390187106332) (lf 1302681) (lf 1302681)) (node (lf 12953559225) (lf 74770213584904) (lf 12953559225) (lf 12953559225)) (node (lf 132506789388457) (lf 8559928838321111941132) (lf 132506789388457) (lf 132506789388457)) (node (lf 3309867) (lf 8191237164420267802660) (lf 3309867) (lf 3309867))) (node (node (lf 7046766601) (lf 8412553059507934543912) (lf 7046766601) (lf 7046766601)) (node (lf 5436465167) (lf 1153019920428040206) (lf 5436465167) (lf 5436465167)) (node (lf 1007667) (lf 8117504218126684389388) (lf 1007667) (lf 1007667)) (node (lf 3375457) (lf 9445624786226239815748) (lf 3375457) (lf 3375457)))) (node (node (node (lf 13490266249) (lf 9297861658262689251352) (lf 13490266249) (lf 13490266249)) (node (lf 1564857) (lf 1026930677881012270) (lf 1564857) (lf 1564857)) (node (lf 15101305045) (lf 990906273405468723) (lf 15101305045) (lf 15101305045)) (node (lf 141304224768189) (lf 8191345238716696985614) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 85232590957989897477251082) (lf 109962706780188) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 103916399665325) (lf 131956429357152) (lf 103916399665325) (lf 103916399665325)) (node (lf 128108474425541) (lf 891787497708011528) (lf 128108474425541) (lf 128108474425541)) (node (lf 9482770506746634698944) (lf 122059750096976) (lf 9482770506746634698944) (lf 9482770506746634698944))) (node (node (lf 6644129827) (lf 131952939352094) (lf 6644129827) (lf 6644129827)) (node (lf 125908377215173) (lf 1062947927477813256) (lf 125908377215173) (lf 125908377215173)) (node (lf 8255266859) (lf 140746884644876) (lf 8255266859) (lf 8255266859)) (node (lf 3408183) (lf 8191345250811324891172) (lf 3408183) (lf 3408183))) (node (node (lf 10994736881380318601226) (lf 8412724196293774934056) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 132506252353737) (lf 14765416540) (lf 132506252353737) (lf 132506252353737)) (node (lf 2007157) (lf 8781695091172493295628) (lf 2007157) (lf 2007157)) (node (lf 3244397) (lf 8781695121958818873412) (lf 3244397) (lf 3244397)))))) (node (node (node (node (node (lf 90117) (lf 3211631) (lf 8117504250012521594950) (lf 90117)) (node (lf 129754989961380) (lf 9371954888128416448552) (lf 129754989961380) (lf 129754989961380)) (node (lf 102157552558725185994768402) (lf 15972810803) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8389566517) (lf 90169483231246) (lf 8389566517) (lf 8389566517))) (node (node (lf 221195) (lf 8264852997332330070040) (lf 221195) (lf 221195)) (node (lf 1466535) (lf 8265096203806836424750) (lf 1466535) (lf 1466535)) (node (lf 69825498701915) (lf 1112511167710609488) (lf 69825498701915) (lf 69825498701915)) (node (lf 141304224522429) (lf 8560289127390813863950) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 86871888846994) (lf 1116987276057837596) (lf 86871888846994) (lf 86871888846994)) (node (lf 106115557138589) (lf 131956697792612) (lf 106115557138589) (lf 106115557138589)) (node (lf 130307766132901) (lf 1071931485487185928) (lf 130307766132901) (lf 130307766132901)) (node (lf 3252619) (lf 127558113624156) (lf 3252619) (lf 3252619))) (node (node (lf 55528894308389) (lf 7822257243650597011486) (lf 55528894308389) (lf 55528894308389)) (node (lf 12027736546106338197510) (lf 639588120886624268) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 200119438647402) (lf 8191048000041778364428) (lf 200119438647402) (lf 200119438647402)) (node (lf 3391803) (lf 9445804912619148918820) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1335431) (lf 3539321) (lf 9445777909713082318918) (lf 1335431)) (node (lf 131403384938639) (lf 864790096044884020) (lf 131403384938639) (lf 131403384938639)) (node (lf 6376054867) (lf 1062947929356861476) (lf 6376054867) (lf 6376054867)) (node (lf 1040503) (lf 8707556835206096961550) (lf 1040503) (lf 1040503))) (node (node (lf 11745222791) (lf 1080962876816392216) (lf 11745222791) (lf 11745222791)) (node (lf 3825541145) (lf 9298167918430513791028) (lf 3825541145) (lf 3825541145)) (node (lf 1843297) (lf 1071984266676387944) (lf 1843297) (lf 1843297)) (node (lf 141304358985967) (lf 11006197796) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 12684861581) (lf 9297969746852769595420) (lf 12684861581) (lf 12684861581)) (node (lf 4362592287) (lf 9150593984532266614870) (lf 4362592287) (lf 4362592287)) (node (lf 131407277777123) (lf 8781541966586139164680) (lf 131407277777123) (lf 131407277777123)) (node (lf 3326221) (lf 7305757414586021543962) (lf 3326221) (lf 3326221))) (node (node (lf 125906229502117) (lf 837764099965665320) (lf 125906229502117) (lf 125906229502117)) (node (lf 1044949476249747652) (lf 936825696293617676) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 13503516619794991923246) (lf 891789696731267084) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3260741) (lf 999913472794427434) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1105927) (lf 1035913683047833628) (lf 8560289170271767347292) (lf 1105927)) (node (lf 483379) (lf 138551888281724) (lf 483379) (lf 483379)) (node (lf 6510272537) (lf 1044938479656304700) (lf 6510272537) (lf 6510272537)) (node (lf 1153058410315284664) (lf 999877188910399502) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1237015) (lf 9150539907251877609496) (lf 1237015) (lf 1237015)) (node (lf 34638576050203) (lf 9298276008120105762874) (lf 34638576050203) (lf 34638576050203)) (node (lf 17248821471) (lf 8707493781512778776584) (lf 17248821471) (lf 17248821471)) (node (lf 70927023611969) (lf 15838576682) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 10671546511) (lf 1135017067730141212) (lf 10671546511) (lf 10671546511)) (node (lf 17114325151) (lf 1144050660901109880) (lf 17114325151) (lf 17114325151)) (node (lf 66527500738601) (lf 9445777875628221857800) (lf 66527500738601) (lf 66527500738601)) (node (lf 3490079) (lf 9445777885523826507802) (lf 3490079) (lf 3490079))) (node (node (lf 15503515811) (lf 9150368779262130241576) (lf 15503515811) (lf 15503515811)) (node (lf 1941713) (lf 98415820488718) (lf 1941713) (lf 1941713)) (node (lf 132507192074449) (lf 8560172032700990390284) (lf 132507192074449) (lf 132507192074449)) (node (lf 3293521) (lf 8781532987974186729532) (lf 3293521) (lf 3293521)))) (node (node (node (lf 13355901063) (lf 6198808653873847435288) (lf 13355901063) (lf 13355901063)) (node (lf 846777897163571364) (lf 1135043457082949752) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 68725718605909) (lf 1153057307447263300) (lf 68725718605909) (lf 68725718605909)) (node (lf 68727732019293) (lf 8191246159524894654478) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 3825410057) (lf 6862945485923151052828) (lf 3825410057) (lf 3825410057)) (node (lf 68723839311931) (lf 1144046259633373248) (lf 68723839311931) (lf 68723839311931)) (node (lf 59930430971973) (lf 122054918258696) (lf 59930430971973) (lf 59930430971973)) (node (lf 141304224751857) (lf 129755526299716) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 15100780697) (lf 9150620974244193681436) (lf 15100780697) (lf 15100780697)) (node (lf 565315) (lf 882803942382665736) (lf 565315) (lf 565315)) (node (lf 9150666052579048063176) (lf 90169349013516) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3211569) (lf 8117459195324550135844) (lf 3211569) (lf 3211569))) (node (node (lf 101716168319113) (lf 8265006128515753967656) (lf 101716168319113) (lf 101716168319113)) (node (lf 6375989263) (lf 417834) (lf 6375989263) (lf 6375989263)) (node (lf 2007251) (lf 9445669791436188024844) (lf 2007251) (lf 2007251)) (node (lf 3457381) (lf 8781587035567761784900) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 90119) (lf 3482023) (lf 8781587036667273412678) (lf 90119)) (node (lf 1433647) (lf 1080990365681238056) (lf 1433647) (lf 1433647)) (node (lf 1744981) (lf 846775146571595802) (lf 1744981) (lf 1744981)) (node (lf 16980582645) (lf 108861181181966) (lf 16980582645) (lf 16980582645))) (node (node (lf 147335430619140) (lf 6862945483724127797272) (lf 147335430619140) (lf 147335430619140)) (node (lf 2023615) (lf 7822257255745224917044) (lf 2023615) (lf 2023615)) (node (lf 69825364418591) (lf 1112518864292118608) (lf 69825364418591) (lf 69825364418591)) (node (lf 9445872513900345000124) (lf 8781713106670514438158) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1286173) (lf 900815593455075356) (lf 1286173) (lf 1286173)) (node (lf 103915996946589) (lf 1117019164847833190) (lf 103915996946589) (lf 103915996946589)) (node (lf 134706081079461) (lf 7674728314962298044424) (lf 134706081079461) (lf 134706081079461)) (node (lf 3547567) (lf 127558247841886) (lf 3547567) (lf 3547567))) (node (node (lf 99517145063587) (lf 131954818400286) (lf 99517145063587) (lf 99517145063587)) (node (lf 126458200129735) (lf 806229005090111500) (lf 126458200129735) (lf 126458200129735)) (node (lf 132507057823917) (lf 9445426597056309575692) (lf 132507057823917) (lf 132507057823917)) (node (lf 3277117) (lf 999906875724562474) (lf 3277117) (lf 3277117)))) (node (node (node (lf 872488965) (lf 3391869) (lf 8560280156475442823248) (lf 872488965)) (node (lf 130853629116558) (lf 109963646435386) (lf 130853629116558) (lf 130853629116558)) (node (lf 122609976631447) (lf 107764152565802) (lf 122609976631447) (lf 122609976631447)) (node (lf 2023655) (lf 7305649321597894688782) (lf 2023655) (lf 2023655))) (node (node (lf 14026924173) (lf 8264979098121896673304) (lf 14026924173) (lf 14026924173)) (node (lf 12416622761) (lf 9298276004821570879540) (lf 12416622761) (lf 12416622761)) (node (lf 6510338129) (lf 1153051258992459884) (lf 6510338129) (lf 6510338129)) (node (lf 140204578824415) (lf 120957285662756) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 1302559) (lf 9297996768450533867548) (lf 1302559) (lf 1302559)) (node (lf 8523341883) (lf 1117024664016584800) (lf 8523341883) (lf 8523341883)) (node (lf 128108608413863) (lf 8560226073697495678984) (lf 128108608413863) (lf 128108608413863)) (node (lf 3293455) (lf 8560172040397571784730) (lf 3293455) (lf 3293455))) (node (node (lf 8412490009117514285188) (lf 1008900885806055464) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1044949476249747592) (lf 1112511163147206668) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 132507192058031) (lf 1044912086343565324) (lf 132507192058031) (lf 132507192058031)) (node (lf 3211591) (lf 1153035862406725674) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4764803079) (lf 864783491727163403) (lf 8707908158857985982556) (lf 4764803079)) (node (lf 1532083) (lf 1117009267364134996) (lf 1532083) (lf 1532083)) (node (lf 8120868889) (lf 891820486345408580) (lf 8120868889) (lf 8120868889)) (node (lf 8523849851) (lf 7305757407988951777294) (lf 8523849851) (lf 8523849851))) (node (node (lf 2080563219) (lf 9150593950447406153752) (lf 2080563219) (lf 2080563219)) (node (lf 105016045559963) (lf 1117002671636545600) (lf 105016045559963) (lf 105016045559963)) (node (lf 6913040483) (lf 7305550239107557474312) (lf 6913040483) (lf 6913040483)) (node (lf 70926620958785) (lf 114361826410556) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 14966841503) (lf 1080981568782778396) (lf 14966841503) (lf 14966841503)) (node (lf 8657575999) (lf 630578718045208584) (lf 8657575999) (lf 8657575999)) (node (lf 132506789404901) (lf 6051171644292049518604) (lf 132506789404901) (lf 132506789404901)) (node (lf 3326245) (lf 999889283538305060) (lf 3326245) (lf 3326245))) (node (node (lf 2751782921) (lf 7084360464600666636328) (lf 2751782921) (lf 2751782921)) (node (lf 1941725) (lf 882783600276701198) (lf 1941725) (lf 1941725)) (node (lf 141303419347153) (lf 7674737324360576057356) (lf 141303419347153) (lf 141303419347153)) (node (lf 3342681) (lf 8560280145480326545468) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1188963496369373188) (lf 6862891440528599253016) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1098981675319574692) (lf 7822257252446690033710) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 53332555767837) (lf 990900777659367494) (lf 53332555767837) (lf 53332555767837)) (node (lf 70926889361469) (lf 9445624756539425865742) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 101165338640520) (lf 8486258964412544385052) (lf 101165338640520) (lf 101165338640520)) (node (lf 35738221977629) (lf 131955624050772) (lf 35738221977629) (lf 35738221977629)) (node (lf 64328745918533) (lf 8117261021547782684680) (lf 64328745918533) (lf 64328745918533)) (node (lf 141304224686273) (lf 120959567364166) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 1843353) (lf 9298275991627431346204) (lf 1843353) (lf 1843353)) (node (lf 1613893) (lf 936847137911209992) (lf 1613893) (lf 1613893)) (node (lf 7449976939) (lf 108861046964236) (lf 7449976939) (lf 7449976939)) (node (lf 3375413) (lf 9445624768634053771300) (lf 3375413) (lf 3375413))) (node (node (lf 828755251310133384) (lf 9371810772940340330536) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 184724396580942) (lf 13289021510) (lf 184724396580942) (lf 184724396580942)) (node (lf 2056419) (lf 8781641047976964751372) (lf 2056419) (lf 2056419)) (node (lf 3457383) (lf 8781641078763290329156) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 286739) (lf 3473779) (lf 8707854103567829532742) (lf 286739)) (node (lf 7449468971) (lf 9372062974519473537064) (lf 7449468971) (lf 7449468971)) (node (lf 7852433477) (lf 846775147242684452) (lf 7852433477) (lf 7852433477)) (node (lf 16980549861) (lf 127552879132686) (lf 16980549861) (lf 16980549861))) (node (node (lf 11611119757) (lf 954857689203769368) (lf 11611119757) (lf 11611119757)) (node (lf 1515577) (lf 9297996781644673400884) (lf 1515577) (lf 1515577)) (node (lf 105785658228184424395685918) (lf 1153035862407045200) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 2089087) (lf 103364428267546) (lf 2089087) (lf 2089087))) (node (node (lf 51131384569869) (lf 6862999529118679597084) (lf 51131384569869) (lf 51131384569869)) (node (lf 7084401006900703232156) (lf 1144050658216755320) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 9003074085041039229092) (lf 8707745983091911983112) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3227913) (lf 129757942218856) (lf 3227913) (lf 3227913))) (node (node (lf 125906229436579) (lf 8412724190796216795166) (lf 125906229436579) (lf 125906229436579)) (node (lf 114912455614661) (lf 846775145632071692) (lf 114912455614661) (lf 114912455614661)) (node (lf 16980484325) (lf 7674584201973245181964) (lf 16980484325) (lf 16980484325)) (node (lf 3408193) (lf 1153029265336860714) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4630618117) (lf 3359103) (lf 8560289163674697580624) (lf 4630618117)) (node (lf 167130062766120) (lf 1008911881190768704) (lf 167130062766120) (lf 167130062766120)) (node (lf 1108007568553951382) (lf 127555362160682) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8658034793) (lf 8560027918612425900046) (lf 8658034793) (lf 8658034793))) (node (node (lf 14026907785) (lf 9297996766251510611992) (lf 14026907785) (lf 14026907785)) (node (lf 16711688377) (lf 131954818629690) (lf 16711688377) (lf 16711688377)) (node (lf 8657838173) (lf 6051162634893771505672) (lf 8657838173) (lf 8657838173)) (node (lf 9445881518900173848766) (lf 130852890460196) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 10551816850382935736334) (lf 1080969474154692636) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12953575611) (lf 9372063005305799114848) (lf 12953575611) (lf 12953575611)) (node (lf 9076870068535266394278) (lf 8191345235418162102280) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3162395) (lf 8191291202118238208026) (lf 3162395) (lf 3162395))) (node (node (lf 2751782947) (lf 1144008874627416104) (lf 2751782947) (lf 2751782947)) (node (lf 876623) (lf 1062926485121556492) (lf 876623) (lf 876623)) (node (lf 131957436235950) (lf 7231970430594467725324) (lf 131957436235950) (lf 131957436235950)) (node (lf 3195211) (lf 1071977664975962154) (lf 3195211) (lf 3195211)))) (node (node (node (lf 4765048839) (lf 1134999473395925003) (lf 9445804943405474496604) (lf 4765048839)) (node (lf 11363464596172608782372) (lf 1026943871886327904) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 6376104027) (lf 936856482619195460) (lf 6376104027) (lf 6376104027)) (node (lf 8523833403) (lf 8117450176030667472910) (lf 8523833403) (lf 8523833403))) (node (node (lf 10671546515) (lf 1135039057694261272) (lf 10671546515) (lf 10671546515)) (node (lf 855787295844221082) (lf 1080987068756918336) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1876069) (lf 8707502788712033533960) (lf 1876069) (lf 1876069)) (node (lf 141304359002361) (lf 129754989428796) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 1302685) (lf 9150593952646429409308) (lf 1302685) (lf 1302685)) (node (lf 11806492703664705601592) (lf 9127223304) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 136904835915945) (lf 7674485122781442850828) (lf 136904835915945) (lf 136904835915945)) (node (lf 3162411) (lf 7305793448880598712356) (lf 3162411) (lf 3162411))) (node (node (lf 7046766629) (lf 9371756729744811786280) (lf 7046766629) (lf 7046766629)) (node (lf 5436465223) (lf 1044933529370951694) (lf 5436465223) (lf 5436465223)) (node (lf 1153054011731804368) (lf 8707754992490189996044) (lf 1153054011731804368) (lf 1153054011731804368)) (node (lf 3342685) (lf 8560181070686570725444) (lf 3342685) (lf 3342685)))) (node (node (node (lf 11342520455) (lf 8486204919017992585240) (lf 11342520455) (lf 11342520455)) (node (lf 516119) (lf 9150422825756193669166) (lf 516119) (lf 516119)) (node (lf 12839366271999406669852) (lf 1112516664597741638) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 114852675792889672658288700) (lf 8707800029585975410702) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 50031738724379) (lf 810742501396086812) (lf 50031738724379) (lf 50031738724379)) (node (lf 11658900736126696718364) (lf 131955758268502) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 107598678076773038304280612) (lf 8191093033839028895752) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 9482770506747171700960) (lf 130855172161606) (lf 9482770506747171700960) (lf 9482770506747171700960))) (node (node (lf 1335331) (lf 8264898036627138740254) (lf 1335331) (lf 1335331)) (node (lf 11953940565910645915652) (lf 990866692798906376) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 8255299691) (lf 127552744914956) (lf 8255299691) (lf 8255299691)) (node (lf 3506485) (lf 8707800041680603316260) (lf 3506485) (lf 3506485))) (node (node (lf 1044936279962452104) (lf 131954818482216) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 22549364817) (lf 13959618640) (lf 22549364817) (lf 22549364817)) (node (lf 1859763) (lf 8781650055176219508748) (lf 1859763) (lf 1859763)) (node (lf 3309929) (lf 8781650085962545086532) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 1106053) (lf 3408249) (lf 8707863110767084290118) (lf 1106053)) (node (lf 7449468943) (lf 1035923583350390830) (lf 7449468943) (lf 7449468943)) (node (lf 134154714497220) (lf 936838887815667748) (lf 134154714497220) (lf 134154714497220)) (node (lf 16443547829) (lf 7231817309306648477710) (lf 16443547829) (lf 16443547829))) (node (node (lf 9961448981879698046982) (lf 1116987275789402136) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 8120639541) (lf 1144024268595511348) (lf 8120639541) (lf 8120639541)) (node (lf 123160269340830) (lf 1071977669606621276) (lf 123160269340830) (lf 123160269340830)) (node (lf 115457138711704186634616894) (lf 120956614574106) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1279072875734867980) (lf 8412526031313100505116) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 9298010295745849426076) (lf 1080987070099095636) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 108203214782563847118798886) (lf 8117459179931387346952) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3195149) (lf 140753461313646) (lf 3195149) (lf 3195149))) (node (node (lf 99517145063557) (lf 1117024659587399710) (lf 99517145063557) (lf 99517145063557)) (node (lf 114912455614601) (lf 891811141905858572) (lf 114912455614601) (lf 114912455614601)) (node (lf 1135039063399366828) (lf 8781388846397831544844) (lf 1135039063399366828) (lf 1135039063399366828)) (node (lf 3547567) (lf 1044943972181000234) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221568645) (lf 3539327) (lf 8781695128555888640080) (lf 13221568645)) (node (lf 167130062766120) (lf 1144019870012129344) (lf 167130062766120) (lf 167130062766120)) (node (lf 6510272597) (lf 882808893070671932) (lf 6510272597) (lf 6510272597)) (node (lf 136905641238713) (lf 882783596853936142) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10403111059) (lf 1117002668952191000) (lf 10403111059) (lf 10403111059)) (node (lf 9150449853405299277976) (lf 8486511182484352008250) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 123710025212113) (lf 7674476113383164837896) (lf 123710025212113) (lf 123710025212113)) (node (lf 70927023841377) (lf 13288128554) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 10671579287) (lf 954873082634993692) (lf 10671579287) (lf 10671579287)) (node (lf 12819325087) (lf 1135039062794535012) (lf 12819325087) (lf 12819325087)) (node (lf 1908841) (lf 9445723832432693313544) (lf 1908841) (lf 1908841)) (node (lf 3391773) (lf 8191345245313766752282) (lf 3391773) (lf 3391773))) (node (node (lf 11342766243) (lf 900815594260381736) (lf 11342766243) (lf 11342766243)) (node (lf 876635) (lf 1153019920293822476) (lf 876635) (lf 876635)) (node (lf 132507192107241) (lf 7305793435686459179020) (lf 132507192107241) (lf 132507192107241)) (node (lf 3178833) (lf 1153049056546455594) (lf 3178833) (lf 3178833)))) (node (node (node (lf 13355786375) (lf 16107765771) (lf 13355786375) (lf 13355786375)) (node (lf 103916265447589) (lf 1135030262943416416) (lf 103916265447589) (lf 103916265447589)) (node (lf 8255168603) (lf 1112511166905303108) (lf 8255168603) (lf 8255168603)) (node (lf 17114816699) (lf 8781532962685419290638) (lf 17114816699) (lf 17114816699))) (node (node (lf 14429642887) (lf 8412426952121298173980) (lf 14429642887) (lf 14429642887)) (node (lf 1126004372998078618) (lf 1080989267780206656) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 59930162520133) (lf 107761266884616) (lf 59930162520133) (lf 59930162520133)) (node (lf 141304358969585) (lf 114362363281476) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 1581215) (lf 1080989265364287516) (lf 1581215) (lf 1581215)) (node (lf 141300197728441) (lf 98415417835528) (lf 141300197728441) (lf 141300197728441)) (node (lf 136904835899561) (lf 8707502790911056789516) (lf 136904835899561) (lf 136904835899561)) (node (lf 3326251) (lf 8707745998485074772004) (lf 3326251) (lf 3326251))) (node (node (lf 89464347826474012186542088) (lf 8486340035802906968104) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 6375989319) (lf 10335182874) (lf 6375989319) (lf 6375989319)) (node (lf 111830139851395718072385586) (lf 8191291194421656813580) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 3514795) (lf 8117504248913009967172) (lf 3514795) (lf 3514795)))) (node (node (node (lf 110512261243017) (lf 6198817661073102192664) (lf 110512261243017) (lf 110512261243017)) (node (lf 1515687) (lf 1035937877135769646) (lf 1515687) (lf 1515687)) (node (lf 139103322218709) (lf 990906279244038224) (lf 139103322218709) (lf 139103322218709)) (node (lf 139105067180221) (lf 8560280120191559106574) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 85232590957988797898440714) (lf 954857689472204828) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 103916399665309) (lf 1117015866312949856) (lf 103916399665309) (lf 103916399665309)) (node (lf 128108474425509) (lf 936823494652805128) (lf 128108474425509) (lf 128108474425509)) (node (lf 9482770504547611443392) (lf 127557308317776) (lf 9482770504547611443392) (lf 9482770504547611443392))) (node (node (lf 11208532131) (lf 8264925058224903012382) (lf 11208532131) (lf 11208532131)) (node (lf 15369674949) (lf 1071955126732570632) (lf 15369674949) (lf 15369674949)) (node (lf 1941613) (lf 693631311247785996) (lf 1941613) (lf 1941613)) (node (lf 3424567) (lf 8707854084876131860516) (lf 3424567) (lf 3424567))) (node (node (lf 10994736881380117200906) (lf 8486511172588747358248) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 16174948553) (lf 14764925020) (lf 16174948553) (lf 16174948553)) (node (lf 8389599349) (lf 9445777877827245113356) (lf 8389599349) (lf 8389599349)) (node (lf 3260781) (lf 9445777908613570691140) (lf 3260781) (lf 3260781)))))) (node (node (node (node (node (lf 155653) (lf 3285391) (lf 8191291226307494019142) (lf 155653)) (node (lf 129753983254668) (lf 1080989266169593896) (lf 129753983254668) (lf 129753983254668)) (node (lf 14430150867) (lf 15973376110) (lf 14430150867) (lf 14430150867)) (node (lf 7852564565) (lf 9529802766) (lf 7852564565) (lf 7852564565))) (node (node (lf 352267) (lf 8486213926217247342616) (lf 352267) (lf 352267)) (node (lf 1466519) (lf 1080980470479093806) (lf 1466519) (lf 1466519)) (node (lf 53332690001951) (lf 1044949474772582480) (lf 53332690001951) (lf 53332690001951)) (node (lf 139104664527037) (lf 8707863079980758712334) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 102265185861787) (lf 1135001674567352348) (lf 102265185861787) (lf 102265185861787)) (node (lf 139101174472885) (lf 1117018065336205412) (lf 139101174472885) (lf 139101174472885)) (node (lf 134705812644037) (lf 7305757404690416893960) (lf 134705812644037) (lf 134705812644037)) (node (lf 3318163) (lf 129757136912476) (lf 3318163) (lf 3318163))) (node (node (lf 10773132748219717271556) (lf 8264979101420431556638) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 98531217821735768159698950) (lf 9395658764) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 200119438647396) (lf 8559982881516640485388) (lf 200119438647396) (lf 200119438647396)) (node (lf 3440955) (lf 891820483057057834) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1335443) (lf 3187075) (lf 8781713137456840015942) (lf 1335443)) (node (lf 131404458745999) (lf 1008905284121002036) (lf 131404458745999) (lf 131404458745999)) (node (lf 5839151175) (lf 1071955128611618852) (lf 5839151175) (lf 5839151175)) (node (lf 974951) (lf 738668407033200654) (lf 974951) (lf 974951))) (node (node (lf 11745353871) (lf 9297969744653746339864) (lf 11745353871) (lf 11745353871)) (node (lf 8120639529) (lf 9298185932829023305780) (lf 8120639529) (lf 8120639529)) (node (lf 6510338141) (lf 1153049059969204328) (lf 6510338141) (lf 6510338141)) (node (lf 141304358887647) (lf 107763145932836) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 14832345229) (lf 7084387479601361141788) (lf 14832345229) (lf 14832345229)) (node (lf 8523358271) (lf 1080989269256601686) (lf 8523358271) (lf 8523358271)) (node (lf 128108608643271) (lf 9445624753240890982408) (lf 128108608643271) (lf 128108608643271)) (node (lf 3162383) (lf 8560136011600552755226) (lf 3162383) (lf 3162383))) (node (node (lf 125906229436549) (lf 864785697729937448) (lf 125906229436549) (lf 125906229436549)) (node (lf 936859236700815496) (lf 999876089398845452) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 13503584176538449985582) (lf 936825693676060684) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3293509) (lf 1044949469739221034) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1006706695) (lf 1134992876326379548) (lf 8707863122861712195676) (lf 1006706695)) (node (lf 417827) (lf 139651399909502) (lf 417827) (lf 417827)) (node (lf 8120885273) (lf 1071960077420576828) (lf 8120885273) (lf 8120885273)) (node (lf 1121531563521933496) (lf 1062927584633110542) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 2080579607) (lf 8265105198911463276568) (lf 2080579607) (lf 2080579607)) (node (lf 67623924883483) (lf 963880284305670208) (lf 67623924883483) (lf 67623924883483)) (node (lf 15101305041) (lf 8781280757807751200776) (lf 15101305041) (lf 15101305041)) (node (lf 70926889590881) (lf 15972810794) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 14966579351) (lf 1144024266984898588) (lf 14966579351) (lf 14966579351)) (node (lf 9371810785588751483038) (lf 1144052859924365436) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1621353597059760168) (lf 9445795890026731372552) (lf 1621353597059760168) (lf 1621353597059760168)) (node (lf 3195173) (lf 882795691481841700) (lf 3195173) (lf 3195173))) (node (node (lf 15503581351) (lf 9297942731852075089960) (lf 15503581351) (lf 15503581351)) (node (lf 1810629) (lf 846775145766289422) (lf 1810629) (lf 1810629)) (node (lf 141303419363537) (lf 8707745985290935238668) (lf 141303419363537) (lf 141303419363537)) (node (lf 3342673) (lf 8117459208518689669180) (lf 3342673) (lf 3342673)))) (node (node (node (lf 13356032135) (lf 774704908015468568) (lf 13356032135) (lf 13356032135)) (node (lf 9002857885867424759972) (lf 1144050656337707128) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 51133398294557) (lf 936857586157355078) (lf 51133398294557) (lf 51133398294557)) (node (lf 68727732019261) (lf 8560181040999756775438) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1261038683667218440) (lf 7084306414808068325404) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 33539064504349) (lf 9298276011418640646208) (lf 33539064504349) (lf 33539064504349)) (node (lf 59930430971941) (lf 127552476479496) (lf 59930430971941) (lf 59930430971941)) (node (lf 141304224751841) (lf 130855037943876) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 1581213) (lf 1117024659453181980) (lf 1581213) (lf 1581213)) (node (lf 581699) (lf 882780301741817864) (lf 581699) (lf 581699)) (node (lf 9150666052579048063144) (lf 9395585036) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3260721) (lf 8191246171619522560036) (lf 3260721) (lf 3260721))) (node (node (lf 128105521160357) (lf 1080969474959999016) (lf 128105521160357) (lf 128105521160357)) (node (lf 7449731087) (lf 1466410) (lf 7449731087) (lf 7449731087)) (node (lf 2007219) (lf 8191345237617185357836) (lf 2007219) (lf 2007219)) (node (lf 3359079) (lf 9445669822222513602628) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 155655) (lf 3359091) (lf 9445669823322025230406) (lf 155655)) (node (lf 3154468903) (lf 1117024660258488360) (lf 3154468903) (lf 3154468903)) (node (lf 5704933445) (lf 90163376373796) (lf 5704933445) (lf 5704933445)) (node (lf 16712114405) (lf 114358739402766) (lf 16712114405) (lf 16712114405))) (node (node (lf 147336437276682) (lf 8264898033328603856920) (lf 147336437276682) (lf 147336437276682)) (node (lf 1368215) (lf 8264979113515059462196) (lf 1368215) (lf 1368215)) (node (lf 105785658228184424664186958) (lf 1071971072536854608) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 9445872513899808129212) (lf 9445795893325266255886) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 33537051025421) (lf 8264925057125391384604) (lf 33537051025421) (lf 33537051025421)) (node (lf 139100905971885) (lf 136355549610104) (lf 139100905971885) (lf 139100905971885)) (node (lf 130307497435301) (lf 8117450172732132589576) (lf 130307497435301) (lf 130307497435301)) (node (lf 3383707) (lf 129757271130206) (lf 3383707) (lf 3383707))) (node (node (lf 125905424130211) (lf 1144024267119116318) (lf 125905424130211) (lf 125905424130211)) (node (lf 117661167575174) (lf 806234502648332300) (lf 117661167575174) (lf 117661167575174)) (node (lf 16980517101) (lf 738667307521572876) (lf 16980517101) (lf 16980517101)) (node (lf 3309885) (lf 1044942872669356074) (lf 3309885) (lf 3309885)))) (node (node (node (lf 2483101701) (lf 3416479) (lf 8707854109065387671632) (lf 2483101701)) (node (lf 130854635823246) (lf 131953878990906) (lf 130854635823246) (lf 130854635823246)) (node (lf 118211661586583) (lf 108863664209962) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023639) (lf 7674584203072756809742) (lf 2023639) (lf 2023639))) (node (node (lf 1171593) (lf 8412553050711841521688) (lf 1171593) (lf 1171593)) (node (lf 12416622745) (lf 8265006138411358617658) (lf 12416622745) (lf 12416622745)) (node (lf 8657838175) (lf 1153052358504087662) (lf 8657838175) (lf 8657838175)) (node (lf 140203773386943) (lf 122056797306916) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 52228882915343) (lf 900825489059872796) (lf 52228882915343) (lf 52228882915343)) (node (lf 4228243487) (lf 1135039062526099552) (lf 4228243487) (lf 4228243487)) (node (lf 131407143526599) (lf 8707800026287440527368) (lf 131407143526599) (lf 131407143526599)) (node (lf 3326223) (lf 7674737332057157451802) (lf 3326223) (lf 3326223))) (node (node (lf 8412526037914533249156) (lf 1026915284315570216) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1044949476249731208) (lf 1044912086343639052) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 140203907735727) (lf 1062926485121482764) (lf 140203907735727) (lf 140203907735727)) (node (lf 3227975) (lf 999920069864292394) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1543626759) (lf 864783491928686632) (lf 8781695135152958406748) (lf 1543626759)) (node (lf 1466531) (lf 1135023665873649748) (lf 1466531) (lf 1466531)) (node (lf 8120967193) (lf 1112497972765573188) (lf 8120967193) (lf 8120967193)) (node (lf 8389615707) (lf 8117414147233648443406) (lf 8389615707) (lf 8389615707))) (node (node (lf 5838725143) (lf 9298167903037351002136) (lf 5838725143) (lf 5838725143)) (node (lf 138001528627387) (lf 1144024269400817728) (lf 138001528627387) (lf 138001528627387)) (node (lf 15504023779) (lf 7674485120582419595272) (lf 15504023779) (lf 15504023779)) (node (lf 14167680482238421467232) (lf 120958896275516) (lf 14167680482238421467232) (lf 14167680482238421467232))) (node (node (lf 122606218076303) (lf 8412724189696705167388) (lf 122606218076303) (lf 122606218076303)) (node (lf 4362575929) (lf 806221308240166920) (lf 4362575929) (lf 4362575929)) (node (lf 136905372803303) (lf 639588115719241740) (lf 136905372803303) (lf 136905372803303)) (node (lf 3375401) (lf 1062939679261016100) (lf 3375401) (lf 3375401))) (node (node (lf 7046766631) (lf 8264952085320225423400) (lf 7046766631) (lf 7046766631)) (node (lf 1810573) (lf 891811142040076302) (lf 1810573) (lf 1810573)) (node (lf 141303419314385) (lf 8117459182130410602508) (lf 141303419314385) (lf 141303419314385)) (node (lf 3178845) (lf 7674737355146901635140) (lf 3178845) (lf 3178845)))) (node (node (node (lf 1188972292462395396) (lf 7084252369413516525592) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 516153) (lf 8264979110216524578862) (lf 516153) (lf 516153)) (node (lf 68725987057693) (lf 1112510067527876678) (lf 68725987057693) (lf 68725987057693)) (node (lf 68727329366109) (lf 8117504219226196017166) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1269787) (lf 1080956280014962716) (lf 1269787) (lf 1269787)) (node (lf 68723839311925) (lf 1135023667752697940) (lf 68723839311925) (lf 68723839311925)) (node (lf 64328745918501) (lf 8191047997842755108872) (lf 64328745918501) (lf 64328745918501)) (node (lf 141303956250849) (lf 122059079008326) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 15101075609) (lf 9372062967922403770396) (lf 15101075609) (lf 15101075609)) (node (lf 1459221260487139394) (lf 936823497270362120) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 8255283307) (lf 114358605185036) (lf 8255283307) (lf 8255283307)) (node (lf 3391797) (lf 8117504231320823922724) (lf 3391797) (lf 3391797))) (node (node (lf 1044936279962468516) (lf 1008916278968844328) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 22549241934) (lf 16577511494) (lf 22549241934) (lf 22549241934)) (node (lf 2056403) (lf 9445723834631716569100) (lf 2056403) (lf 2056403)) (node (lf 3506535) (lf 9445723865418042146884) (lf 3506535) (lf 3506535))))) (node (node (node (node (lf 548883) (lf 3539315) (lf 8781641079862801956934) (lf 548883)) (node (lf 3154436111) (lf 9372080988917983051816) (lf 3154436111) (lf 3154436111)) (node (lf 1098999269653364932) (lf 882803944261713956) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16980549845) (lf 129751902421006) (lf 16980549845) (lf 16980549845))) (node (node (lf 1417357) (lf 963864888458526744) (lf 1417357) (lf 1417357)) (node (lf 4362543157) (lf 8265006135112823734324) (lf 4362543157) (lf 4362543157)) (node (lf 140202833862871) (lf 999920069864292403) (lf 140202833862871) (lf 140202833862871)) (node (lf 70927023726687) (lf 107762474844186) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 1279055281468424204) (lf 7084360458003596869660) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 9298023808194401697964) (lf 1144052857240010876) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1892455) (lf 8781532959386884407304) (lf 1892455) (lf 1892455)) (node (lf 3293449) (lf 140753058660456) (lf 3293449) (lf 3293449))) (node (node (lf 99517413531813) (lf 8486511167091189219358) (lf 99517413531813) (lf 99517413531813)) (node (lf 128106595147973) (lf 882782497342382092) (lf 128106595147973) (lf 128106595147973)) (node (lf 139104127590573) (lf 8117306059743079727116) (lf 139104127590573) (lf 139104127590573)) (node (lf 3440961) (lf 936857579513495594) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4630814725) (lf 3383707) (lf 8707863116264642429008) (lf 4630814725)) (node (lf 167130062766120) (lf 131954281644096) (lf 167130062766120) (lf 167130062766120)) (node (lf 1108003719927611542) (lf 129754385449002) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8121032761) (lf 8707601871202370748430) (lf 8121032761) (lf 8121032761))) (node (node (lf 1712269) (lf 963880281621315608) (lf 1712269) (lf 1712269)) (node (lf 12416524441) (lf 1135017069743407162) (lf 12416524441) (lf 12416524441)) (node (lf 70925010313297) (lf 630578717441228808) (lf 70925010313297) (lf 70925010313297)) (node (lf 9408965512754617893054) (lf 140748495257636) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10551960982613777399830) (lf 9150449837458353291292) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953575599) (lf 9372081019704308629600) (lf 12953575599) (lf 12953575599)) (node (lf 9076843046387410583718) (lf 8560280116893024223240) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3277083) (lf 8560226083593100328986) (lf 3277083) (lf 3277083))) (node (node (lf 3154452519) (lf 6641611585233067819048) (lf 3154452519) (lf 3154452519)) (node (lf 647179) (lf 1062947927746248716) (lf 647179) (lf 647179)) (node (lf 139654084812974) (lf 7305757406889440149516) (lf 139654084812974) (lf 139654084812974)) (node (lf 3260747) (lf 1153042459476590634) (lf 3260747) (lf 3260747)))) (node (node (node (lf 9597689991) (lf 1134999473396146216) (lf 8707908159957497610334) (lf 9597689991)) (node (lf 93091568025198314593337380) (lf 1035951071141085280) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6241869907) (lf 999906875724562483) (lf 6241869907) (lf 6241869907)) (node (lf 8255135803) (lf 8191237152325639897102) (lf 8255135803) (lf 8255135803))) (node (node (lf 14429642899) (lf 774706007795548188) (lf 14429642899) (lf 14429642899)) (node (lf 1126004373065261234) (lf 9150593972437638709312) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 59930430972003) (lf 84671522357256) (lf 59930430972003) (lf 59930430972003)) (node (lf 141304359002353) (lf 130854501072956) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 12953313437) (lf 9298167905236374257692) (lf 12953313437) (lf 12953313437)) (node (lf 12953575613) (lf 12013600776) (lf 12953575613) (lf 12953575613)) (node (lf 128108608430249) (lf 8117206980551277395980) (lf 128108608430249) (lf 128108608430249)) (node (lf 3195179) (lf 7674728330355460833316) (lf 3195179) (lf 3195179))) (node (node (lf 57727112224777) (lf 7084387486198430908456) (lf 57727112224777) (lf 57727112224777)) (node (lf 6376005711) (lf 1062947927880466446) (lf 6376005711) (lf 6376005711)) (node (lf 1153054011597586640) (lf 8781541968785162420236) (lf 1153054011597586640) (lf 1153054011597586640)) (node (lf 3162463) (lf 8707755023276515573828) (lf 3162463) (lf 3162463)))) (node (node (node (lf 11342651529) (lf 1080949682676662296) (lf 11342651529) (lf 11342651529)) (node (lf 93696104730989123072213014) (lf 900825490267832366) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 12839492374438441861148) (lf 1062958375723958342) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 114852565098911132447113276) (lf 8781587005880947834894) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 85231410240267290920763402) (lf 837764099160358940) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106115557187765) (lf 1117010368754810966) (lf 106115557187765) (lf 106115557187765)) (node (lf 107598678058756990325784612) (lf 8707601867903835865096) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 9482770506747171700928) (lf 140750776959046) (lf 9482770506747171700928) (lf 9482770506747171700928))) (node (node (lf 2885984291) (lf 1080956280149180446) (lf 2885984291) (lf 2885984291)) (node (lf 14295834821) (lf 1044933528968298504) (lf 14295834821) (lf 14295834821)) (node (lf 7449960491) (lf 129751768203276) (lf 7449960491) (lf 7449960491)) (node (lf 3522869) (lf 8781587017975575740452) (lf 3522869) (lf 3522869))) (node (node (lf 10994520702000933650442) (lf 1117002670025932840) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1843409) (lf 16577593424) (lf 1843409) (lf 1843409)) (node (lf 1728691) (lf 9445732841830971326476) (lf 1728691) (lf 1728691)) (node (lf 3178861) (lf 9445732872617296904260) (lf 3178861) (lf 3178861))))) (node (node (node (node (lf 1204357) (lf 3424633) (lf 9445732873716808532038) (lf 1204357)) (node (lf 25841409253391) (lf 1116988376643207214) (lf 25841409253391) (lf 25841409253391)) (node (lf 1098999269653364932) (lf 936847139790258212) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16443416757) (lf 7305604285601620901902) (lf 16443416757) (lf 16443416757))) (node (node (lf 9961593097067773902854) (lf 6862972505321892069400) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 4362543145) (lf 8265096207105371308084) (lf 4362543145) (lf 4362543145)) (node (lf 139653010940062) (lf 1112518865231642718) (lf 139653010940062) (lf 139653010940062)) (node (lf 115457138711704186097745982) (lf 122056126218266) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 10537361549) (lf 8486313007608072929308) (lf 10537361549) (lf 10537361549)) (node (lf 9298023808193998979228) (lf 9150593983432754987092) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 108203214755541699262988326) (lf 8191246156226359771144) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3244301) (lf 891797393312661530) (lf 3244301) (lf 3244301))) (node (node (lf 125906229469349) (lf 1135039058096914462) (lf 125906229469349) (lf 125906229469349)) (node (lf 128106595147913) (lf 1112497969007476748) (lf 128106595147913) (lf 128106595147913)) (node (lf 1957999) (lf 9445471633052583362572) (lf 1957999) (lf 1957999)) (node (lf 3178821) (lf 1062958370958917674) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11074117765) (lf 3277185) (lf 9445777915210640457808) (lf 11074117765)) (node (lf 20401618984) (lf 123158725492832) (lf 20401618984) (lf 20401618984)) (node (lf 8120885333) (lf 891816085010481203) (lf 8120885333) (lf 8120885333)) (node (lf 141303956185273) (lf 891790796242894862) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14161207443) (lf 1144024266716463128) (lf 14161207443) (lf 14161207443)) (node (lf 1531963) (lf 9298167921729048674362) (lf 1531963) (lf 1531963)) (node (lf 141302345490653) (lf 8117197971152999383048) (lf 141302345490653) (lf 141302345490653)) (node (lf 70927023841345) (lf 13959299114) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 10671579279) (lf 1008916278163537948) (lf 10671579279) (lf 10671579279)) (node (lf 17114325179) (lf 1117024664419237990) (lf 17114325179) (lf 17114325179)) (node (lf 66527500755045) (lf 8707863076682223829000) (lf 66527500755045) (lf 66527500755045)) (node (lf 3490077) (lf 8560280126788628873242) (lf 3490077) (lf 3490077))) (node (node (lf 11745435815) (lf 8264925063722461151272) (lf 11745435815) (lf 11745435815)) (node (lf 12175328519692063621130) (lf 9529876494) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 141303419363565) (lf 7674728317161321299980) (lf 141303419363565) (lf 141303419363565)) (node (lf 3211601) (lf 1071986461069115434) (lf 3211601) (lf 3211601)))) (node (node (node (lf 10134610055) (lf 16107765827) (lf 10134610055) (lf 10134610055)) (node (lf 134702859493557) (lf 136355549380728) (lf 134702859493557) (lf 134702859493557)) (node (lf 6376087579) (lf 1071964475467087940) (lf 6376087579) (lf 6376087579)) (node (lf 139654890217658) (lf 9445615749340171108366) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 7895918115861830975622) (lf 9150296715071022415900) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1548349) (lf 9298185939426093072448) (lf 1548349) (lf 1548349)) (node (lf 59930162520101) (lf 108860778528776) (lf 59930162520101) (lf 59930162520101)) (node (lf 141304358969569) (lf 120959433146436) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 1843359) (lf 9150611967044938924060) (lf 1843359) (lf 1843359)) (node (lf 17248559293) (lf 74774776987656) (lf 17248559293) (lf 17248559293)) (node (lf 136905372803273) (lf 8781289767206029213708) (lf 136905372803273) (lf 136905372803273)) (node (lf 3457327) (lf 8781532974780047196196) (lf 3457327) (lf 3457327))) (node (node (lf 92919941079177) (lf 9150422822457658785832) (lf 92919941079177) (lf 92919941079177)) (node (lf 7449731143) (lf 12013748250) (lf 7449731143) (lf 7449731143)) (node (lf 2023669) (lf 8560226075896518934540) (lf 2023669) (lf 2023669)) (node (lf 3375461) (lf 8191291225207982391364) (lf 3375461) (lf 3375461)))) (node (node (node (lf 7379454317793297612932) (lf 6420178589958019465240) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1515671) (lf 131954818531374) (lf 1515671) (lf 1515671)) (node (lf 139103053717661) (lf 990906275217506384) (lf 139103053717661) (lf 139103053717661)) (node (lf 141304224719085) (lf 8707854072781503954958) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 85232590957989897410068490) (lf 1008900885000749084) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 139100906021045) (lf 1135030264822464608) (lf 139100906021045) (lf 139100906021045)) (node (lf 130307497681061) (lf 990866690986557448) (lf 130307497681061) (lf 130307497681061)) (node (lf 9482761497348356702400) (lf 129756331606096) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 15235063971) (lf 6862999530218191224862) (lf 15235063971) (lf 15235063971)) (node (lf 1026937276696404100) (lf 1153019920025387016) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 68726792478821) (lf 7231817308207136849932) (lf 68726792478821) (lf 68726792478821)) (node (lf 3473719) (lf 8707863092075386617892) (lf 3473719) (lf 3473719))) (node (node (lf 103915460010125) (lf 1080987067146305576) (lf 103915460010125) (lf 103915460010125)) (node (lf 16175079633) (lf 14899634270) (lf 16175079633) (lf 16175079633)) (node (lf 8121131109) (lf 8781713105571002810380) (lf 8121131109) (lf 8121131109)) (node (lf 3309933) (lf 8781713136357328388164) (lf 3309933) (lf 3309933)))))) (node (node (node (node (node (lf 286725) (lf 3309935) (lf 8560226107782356140102) (lf 286725)) (node (lf 129754989961356) (lf 9150611973642008690728) (lf 129754989961356) (lf 129754989961356)) (node (lf 14430134419) (lf 15972884590) (lf 14430134419) (lf 14430134419)) (node (lf 7852564533) (lf 103363622961166) (lf 7852564533) (lf 7852564533))) (node (node (lf 1155085) (lf 9150296712871999160344) (lf 1155085) (lf 1155085)) (node (lf 1564839) (lf 1080987067548958766) (lf 1564839) (lf 1564839)) (node (lf 69825498701855) (lf 1112516665268830288) (lf 69825498701855) (lf 69825498701855)) (node (lf 9445872513900345131228) (lf 8781650056275731136526) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 102265051635858) (lf 1144008873822109724) (lf 102265051635858) (lf 102265051635858)) (node (lf 106115557073053) (lf 1144039663100477540) (lf 106115557073053) (lf 106115557073053)) (node (lf 134705812644005) (lf 8117414143935113560072) (lf 134705812644005) (lf 134705812644005)) (node (lf 3416479) (lf 130856648556636) (lf 3416479) (lf 3416479))) (node (node (lf 10773348921001831055364) (lf 8486340030305348829214) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 127008023060679) (lf 12013633548) (lf 127008023060679) (lf 127008023060679)) (node (lf 139104396091621) (lf 8707556834106585333772) (lf 139104396091621) (lf 139104396091621)) (node (lf 3506491) (lf 936856480001851434) (lf 3506491) (lf 3506491)))) (node (node (node (lf 89070240841860) (lf 3219847) (lf 9445795924111591833670) (lf 89070240841860)) (node (lf 104465350049934) (lf 1135006073687605300) (lf 104465350049934) (lf 104465350049934)) (node (lf 6376054855) (lf 1071946879254511652) (lf 6376054855) (lf 6376054855)) (node (lf 2040055) (lf 6936714440123032567822) (lf 2040055) (lf 2040055))) (node (node (lf 95668115988614) (lf 900822190256504856) (lf 95668115988614) (lf 95668115988614)) (node (lf 8120639513) (lf 1117024661063794740) (lf 8120639513) (lf 8120639513)) (node (lf 53332690051153) (lf 1071986465699643500) (lf 53332690051153) (lf 53332690051153)) (node (lf 141304358887615) (lf 108862657576996) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 14832607389) (lf 900822190524940316) (lf 14832607389) (lf 14832607389)) (node (lf 4228341807) (lf 1135039061855010902) (lf 4228341807) (lf 4228341807)) (node (lf 131407277777095) (lf 8117504215927661133832) (lf 131407277777095) (lf 131407277777095)) (node (lf 3211535) (lf 7674728324857902694426) (lf 3211535) (lf 3211535))) (node (node (lf 6641602578041397330052) (lf 109962706878504) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8560226109437932765320) (lf 999897532962947084) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 13503584176538181550126) (lf 990868890009813004) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3342661) (lf 1062963868517138474) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1543577607) (lf 837761893560287243) (lf 8781650099156684619868) (lf 1543577607)) (node (lf 417811) (lf 963886880033259604) (lf 417811) (lf 417811)) (node (lf 8120967253) (lf 891820483057057843) (lf 8120967253) (lf 8120967253)) (node (lf 1153058410315186360) (lf 1152999578522697742) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1677910023) (lf 9150548914451132366872) (lf 1677910023) (lf 1677910023)) (node (lf 94905178124558541550665770) (lf 1008916280579457088) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 17248821469) (lf 9445363544462503018504) (lf 17248821469) (lf 17248821469)) (node (lf 70926889590849) (lf 17180917802) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 12819095695) (lf 1080980469271134236) (lf 12819095695) (lf 12819095695)) (node (lf 1581121) (lf 98415686901772) (lf 1581121) (lf 1581121)) (node (lf 1621361843598311464) (lf 78074720927756) (lf 1621361843598311464) (lf 1621361843598311464)) (node (lf 3227941) (lf 936838887815594020) (lf 3227941) (lf 3227941))) (node (node (lf 8486285992611741450374) (lf 9371729708147047514152) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1941701) (lf 882783596854009870) (lf 1941701) (lf 1941701)) (node (lf 141303419347177) (lf 8781532961585907662860) (lf 141303419347177) (lf 141303419347177)) (node (lf 3162451) (lf 8560181066288524214332) (lf 3162451) (lf 3162451)))) (node (node (node (lf 7305658333200028598407) (lf 6420169582758764707864) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1098981675520925874) (lf 1144052855360962684) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 68725718605853) (lf 1112503470458011718) (lf 68725718605853) (lf 68725718605853)) (node (lf 70926889492573) (lf 8707754993589701623822) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 10268893321) (lf 8264898035527627112476) (lf 10268893321) (lf 10268893321)) (node (lf 68723570860085) (lf 9372081002112122585152) (lf 68723570860085) (lf 68723570860085)) (node (lf 64328477483077) (lf 129751499767816) (lf 64328477483077) (lf 64328477483077)) (node (lf 141304224751809) (lf 140750642741316) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 1843357) (lf 1135039057962696732) (lf 1843357) (lf 1843357)) (node (lf 680003) (lf 891811141637423112) (lf 680003) (lf 680003)) (node (lf 8855486620552901755048) (lf 103363488743436) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3309873) (lf 8707755005684329529380) (lf 3309873) (lf 3309873))) (node (node (lf 128104447385737) (lf 9150449844055423057960) (lf 128104447385737) (lf 128104447385737)) (node (lf 1712209) (lf 12617932860) (lf 1712209) (lf 1712209)) (node (lf 2056439) (lf 8560280119092047478796) (lf 2056439) (lf 2056439)) (node (lf 3408231) (lf 8191345268403510935620) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 286727) (lf 3391859) (lf 8191345269503022563398) (lf 286727)) (node (lf 4228243499) (lf 1135039058768003112) (lf 4228243499) (lf 4228243499)) (node (lf 6241820741) (lf 98417296883748) (lf 6241820741) (lf 6241820741)) (node (lf 16712114389) (lf 120955809267726) (lf 16712114389) (lf 16712114389))) (node (node (lf 1206980094170578948) (lf 1080956279746527256) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 2023591) (lf 8486340042399976734772) (lf 2023591) (lf 2023591)) (node (lf 105784551419033653416149022) (lf 1153035862406725683) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 9335178535360133824700) (lf 9445804900524521013262) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 51129237069837) (lf 1080959578549895196) (lf 51129237069837) (lf 51129237069837)) (node (lf 139100905971869) (lf 138554572865660) (lf 139100905971869) (lf 139100905971869)) (node (lf 134705543946405) (lf 8191237149027105013768) (lf 134705543946405) (lf 134705543946405)) (node (lf 3178761) (lf 130856782774366) (lf 3178761) (lf 3178761))) (node (node (lf 99517413499043) (lf 8265096195010743402526) (lf 99517413499043) (lf 99517413499043)) (node (lf 126457260597382) (lf 98415686270988) (lf 126457260597382) (lf 126457260597382)) (node (lf 139104396091565) (lf 7231862344203410636812) (lf 139104396091565) (lf 139104396091565)) (node (lf 3350935) (lf 1062957271447273514) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630585349) (lf 3441021) (lf 8781641085360360095824) (lf 4630585349)) (node (lf 1071961176664227982) (lf 1135009372222488634) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 122609976533143) (lf 114361222430762) (lf 122609976533143) (lf 122609976533143)) (node (lf 2039929) (lf 8117306060842591354894) (lf 2039929) (lf 2039929))) (node (node (lf 1712271) (lf 8486340027006813945880) (lf 1712271) (lf 1712271)) (node (lf 16711622837) (lf 1080969476167958586) (lf 16711622837) (lf 16711622837)) (node (lf 70925010329681) (lf 5239505895649074839560) (lf 70925010329681) (lf 70925010329681)) (node (lf 9445881521099734106302) (lf 127554355527716) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 52228882882575) (lf 7896071240443822080028) (lf 52228882882575) (lf 52228882882575)) (node (lf 8523341871) (lf 1144046261780856928) (lf 8523341871) (lf 8523341871)) (node (lf 127008828350631) (lf 8781587002582412951560) (lf 127008828350631) (lf 127008828350631)) (node (lf 3408153) (lf 8707755000186771390490) (lf 3408153) (lf 3408153))) (node (node (lf 8412526040113556504708) (lf 131952939434024) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 647235) (lf 1044933529236733964) (lf 647235) (lf 647235)) (node (lf 140203773452463) (lf 1071933684510441484) (lf 140203773452463) (lf 140203773452463)) (node (lf 3342663) (lf 1044956066809085994) (lf 3342663) (lf 3342663)))) (node (node (node (lf 2617368583) (lf 1116985074618007563) (lf 9445777921807710224476) (lf 2617368583)) (node (lf 1466515) (lf 131955758039126) (lf 1466515) (lf 1466515)) (node (lf 1549304248285167640) (lf 936856480001851443) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 8389615675) (lf 7305793436785970806798) (lf 8389615675) (lf 8389615675))) (node (node (lf 10268893331) (lf 9298194924635115274264) (lf 10268893331) (lf 10268893331)) (node (lf 138001394393243) (lf 8412724209487914467392) (lf 138001394393243) (lf 138001394393243)) (node (lf 15504007331) (lf 8117206978352254140424) (lf 15504007331) (lf 15504007331)) (node (lf 14167680482238421270592) (lf 122058407919676) (lf 14167680482238421270592) (lf 14167680482238421270592))) (node (node (lf 122608365592719) (lf 8486511165991677591580) (lf 122608365592719) (lf 122608365592719)) (node (lf 8657575997) (lf 630578722608611336) (lf 8657575997) (lf 8657575997)) (node (lf 132506789404841) (lf 7231763265011608305676) (lf 132506789404841) (lf 132506789404841)) (node (lf 3457321) (lf 1071946878649974820) (lf 3457321) (lf 3457321))) (node (node (lf 3825541157) (lf 9150395800859894513704) (lf 3825541157) (lf 3825541157)) (node (lf 1941645) (lf 936847138313863182) (lf 1941645) (lf 1941645)) (node (lf 1085498367919587536) (lf 8191246158425383026700) (lf 1085498367919587536) (lf 1085498367919587536)) (node (lf 3195229) (lf 8117459212916736180292) (lf 3195229) (lf 3195229)))) (node (node (node (lf 1188972293469052934) (lf 7895909108658213191704) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 466967) (lf 8412553062806469427246) (lf 466967) (lf 466967)) (node (lf 68725718556701) (lf 1112511167039520838) (lf 68725718556701) (lf 68725718556701)) (node (lf 68726792364093) (lf 8191291195521168441358) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 32437673631771) (lf 9150341751067296202780) (lf 32437673631771) (lf 32437673631771)) (node (lf 68723839311901) (lf 1144030867007455316) (lf 68723839311901) (lf 68723839311901)) (node (lf 59930162274341) (lf 9445426594857286320136) (lf 59930162274341) (lf 59930162274341)) (node (lf 141303956250817) (lf 127556637229126) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 1843393) (lf 9372080982320913285148) (lf 1843393) (lf 1843393)) (node (lf 1459212463387459588) (lf 990866690986631176) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 7315742763) (lf 120955675049996) (lf 7315742763) (lf 7315742763)) (node (lf 3424565) (lf 8191291207615796346916) (lf 3424565) (lf 3424565))) (node (node (lf 1044928033423917192) (lf 1026930677478359080) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 184724396580942) (lf 13959299123) (lf 184724396580942) (lf 184724396580942)) (node (lf 2056371) (lf 8560289126291302236172) (lf 2056371) (lf 2056371)) (node (lf 3539303) (lf 8560289157077627813956) (lf 3539303) (lf 3539303))))) (node (node (node (node (lf 548899) (lf 3252619) (lf 9445723866517553774662) (lf 548899)) (node (lf 7449468967) (lf 109962841129006) (lf 7449468967) (lf 7449468967)) (node (lf 120960574963908) (lf 891802890870874148) (lf 120960574963908) (lf 120960574963908)) (node (lf 16980549813) (lf 130851414065166) (lf 16980549813) (lf 16980549813))) (node (node (lf 11611119757) (lf 1008900884732313624) (lf 11611119757) (lf 11611119757)) (node (lf 3825639465) (lf 131954818580532) (lf 3825639465) (lf 3825639465)) (node (lf 140202699579551) (lf 999920075568562268) (lf 140202699579551) (lf 140202699579551)) (node (lf 69827243663455) (lf 108861986488346) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 1279072875734867994) (lf 900818891990007836) (lf 1279072875734867994) (lf 1279072875734867994)) (node (lf 9298023808194401697948) (lf 8265105231896812109908) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 61029942616135) (lf 9445615746041636225032) (lf 61029942616135) (lf 61029942616135)) (node (lf 3326217) (lf 130857722298476) (lf 3326217) (lf 3326217))) (node (node (lf 95119098552453) (lf 1080987066475216926) (lf 95119098552453) (lf 95119098552453)) (node (lf 110514274869385) (lf 882803942651101196) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906676909) (lf 8191093036038052151308) (lf 15906676909) (lf 15906676909)) (node (lf 3506497) (lf 990900775847247914) (lf 3506497) (lf 3506497)))) (node (node (node (lf 9463472261) (lf 3408255) (lf 9445732879214366670928) (lf 9463472261)) (node (lf 20401471528) (lf 1116998272247857216) (lf 20401471528) (lf 20401471528)) (node (lf 1108007568553853078) (lf 130853897093162) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 113643749955258445950943288) (lf 8781388847497343172622) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1712265) (lf 1008916277895102488) (lf 1712265) (lf 1712265)) (node (lf 16711622825) (lf 1144024268998164538) (lf 16711622825) (lf 16711622825)) (node (lf 8657838161) (lf 7231754255613330292744) (lf 8657838161) (lf 8657838161)) (node (lf 2105473) (lf 12616957994) (lf 2105473) (lf 2105473))) (node (node (lf 10551960982613777399822) (lf 9298023790048298139676) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 17114341567) (lf 1080990369707769956) (lf 17114341567) (lf 17114341567)) (node (lf 9076870068535266164902) (lf 8707854069482969071624) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3293467) (lf 8707800036183045177370) (lf 3293467) (lf 3293467))) (node (node (lf 6912548903) (lf 6862972514117985091624) (lf 6912548903) (lf 6912548903)) (node (lf 745539) (lf 1062926485860220940) (lf 745539) (lf 745539)) (node (lf 1144046262788341934) (lf 8117414146134136815628) (lf 1144046262788341934) (lf 1144046262788341934)) (node (lf 3293515) (lf 1044957166320730154) (lf 3293515) (lf 3293515)))) (node (node (node (lf 10134560903) (lf 138550008840259) (lf 8781713150650979549278) (lf 10134560903)) (node (lf 11363716799950966136882) (lf 131956429127776) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 6241869851) (lf 999906881429028932) (lf 6241869851) (lf 6241869851)) (node (lf 17114833147) (lf 8560172033800502018062) (lf 17114833147) (lf 17114833147))) (node (node (lf 10671546503) (lf 6641539521041959993372) (lf 10671546503) (lf 10671546503)) (node (lf 9224227824150620029082) (lf 9298167925027583557696) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 57731139264581) (lf 90169080578056) (lf 57731139264581) (lf 57731139264581)) (node (lf 141304359002337) (lf 140750105870396) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 15100797085) (lf 9371954881531346681884) (lf 15100797085) (lf 15100797085)) (node (lf 17248559295) (lf 806234502379896840) (lf 17248559295) (lf 17248559295)) (node (lf 136905372803301) (lf 8190993956846249820172) (lf 136905372803301) (lf 136905372803301)) (node (lf 3244331) (lf 8117450188125295378468) (lf 3244331) (lf 3244331))) (node (node (lf 3825541129) (lf 8264979106917989695528) (lf 3825541129) (lf 3825541129)) (node (lf 7449747535) (lf 1071955127135223822) (lf 7449747535) (lf 7449747535)) (node (lf 1007715) (lf 9445624755439914237964) (lf 1007715) (lf 1007715)) (node (lf 3318163) (lf 8781541999571487998020) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13490135177) (lf 9150287705672744402968) (lf 13490135177) (lf 13490135177)) (node (lf 1515699) (lf 1008916279371497518) (lf 1515699) (lf 1515699)) (node (lf 12839492372788973043740) (lf 1153030368271532102) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 141304224768237) (lf 9445669792535699652622) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 85232590831888008332066826) (lf 864785696924631068) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115557187757) (lf 1144031966519083094) (lf 106115557187757) (lf 106115557187757)) (node (lf 130307766132963) (lf 882780298319052808) (lf 130307766132963) (lf 130307766132963)) (node (lf 9482770506747171569856) (lf 120960238452816) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 2886000675) (lf 9297915704756752678942) (lf 2886000675) (lf 2886000675)) (node (lf 13490495621) (lf 1112516660436992008) (lf 13490495621) (lf 13490495621)) (node (lf 7181459499) (lf 130851279847436) (lf 7181459499) (lf 7181459499)) (node (lf 3359031) (lf 9445669804630327558180) (lf 3359031) (lf 3359031))) (node (node (lf 10994736874783047434250) (lf 1144024267790204968) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1974481) (lf 14764703795) (lf 1974481) (lf 1974481)) (node (lf 9224480056518695862450) (lf 8707908114877520871436) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 3195245) (lf 8707908145663846449220) (lf 3195245) (lf 3195245))))) (node (node (node (node (lf 1335429) (lf 3449251) (lf 8707908146763358076998) (lf 1335429)) (node (lf 61026049810447) (lf 1144009974407479342) (lf 61026049810447) (lf 61026049810447)) (node (lf 134155184283844) (lf 936838890433151012) (lf 134155184283844) (lf 134155184283844)) (node (lf 9298276040562678857908) (lf 7674539167076483022862) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 9961593105863866925062) (lf 9297942723055982067736) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 4362543129) (lf 1080980470881746996) (lf 4362543129) (lf 4362543129)) (node (lf 1144037465621446814) (lf 1071978769118249054) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 115457138711701987074490430) (lf 129752707727386) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 12684861595) (lf 1080962877084827676) (lf 12684861595) (lf 12684861595)) (node (lf 4362592315) (lf 9298167936022699835476) (lf 4362592315) (lf 4362592315)) (node (lf 108203214782563847118569510) (lf 8560181037701221892104) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3260685) (lf 936833390257455130) (lf 3260685) (lf 3260685))) (node (node (lf 125905424130181) (lf 783720904437121064) (lf 125905424130181) (lf 125905424130181)) (node (lf 114912455598217) (lf 936825693676134412) (lf 114912455598217) (lf 114912455598217)) (node (lf 13503584176538450182222) (lf 846753699786473484) (lf 13503584176538450182222) (lf 13503584176538450182222)) (node (lf 3195205) (lf 1153030364848504874) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13221601413) (lf 3309953) (lf 8781713142954398154832) (lf 13221601413)) (node (lf 1466419) (lf 16107765932) (lf 1466419) (lf 1466419)) (node (lf 5839167513) (lf 990895284127760444) (lf 5839167513) (lf 5839167513)) (node (lf 1153058410315284712) (lf 936826793187688462) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 14161240211) (lf 7896161310237346398232) (lf 14161240211) (lf 14161240211)) (node (lf 34638710399003) (lf 9298185936127558189114) (lf 34638710399003) (lf 34638710399003)) (node (lf 15101321437) (lf 8190984947447971807240) (lf 15101321437) (lf 15101321437)) (node (lf 70927023808609) (lf 14764703786) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 12819095707) (lf 1035937875927810076) (lf 12819095707) (lf 12819095707)) (node (lf 12819226783) (lf 1135039062928752742) (lf 12819226783) (lf 12819226783)) (node (lf 57731273498665) (lf 8781650052977196253192) (lf 57731273498665) (lf 57731273498665)) (node (lf 3359007) (lf 9445723842328297963546) (lf 3359007) (lf 3359007))) (node (node (lf 11342766215) (lf 8412499016312405999656) (lf 11342766215) (lf 11342766215)) (node (lf 1712325) (lf 12013649934) (lf 1712325) (lf 1712325)) (node (lf 132507192107217) (lf 8117450174931155845132) (lf 132507192107217) (lf 132507192107217)) (node (lf 3244369) (lf 7305793462074738245692) (lf 3244369) (lf 3244369)))) (node (node (node (lf 11208351879) (lf 131956428505155) (lf 11208351879) (lf 11208351879)) (node (lf 134702591025317) (lf 138554572636284) (lf 134702591025317) (lf 134702591025317)) (node (lf 1810525) (lf 1071964471440556100) (lf 1810525) (lf 1810525)) (node (lf 2072701) (lf 7674737325460087685134) (lf 2072701) (lf 2072701))) (node (node (lf 1253401) (lf 774711505353768988) (lf 1253401) (lf 1253401)) (node (lf 35738222026805) (lf 1117024661869101120) (lf 35738222026805) (lf 35738222026805)) (node (lf 55531981545509) (lf 114358336749576) (lf 55531981545509) (lf 55531981545509)) (node (lf 141304358969537) (lf 122058944790596) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 15101075615) (lf 9298185919634883772444) (lf 15101075615) (lf 15101075615)) (node (lf 17248559289) (lf 846775145363636232) (lf 17248559289) (lf 17248559289)) (node (lf 136905372803241) (lf 9445372553860781031436) (lf 136905372803241) (lf 136905372803241)) (node (lf 3522863) (lf 9445615761434799013924) (lf 3522863) (lf 3522863))) (node (node (lf 128104447402149) (lf 9297996775047603634216) (lf 128104447402149) (lf 128104447402149)) (node (lf 5302181903) (lf 10335739930) (lf 5302181903) (lf 5302181903)) (node (lf 2056437) (lf 8707800028486463782924) (lf 2056437) (lf 2056437)) (node (lf 3391845) (lf 8560226106682844512324) (lf 3391845) (lf 3391845)))) (node (node (node (lf 106507) (lf 6641539518842936737816) (lf 106507) (lf 106507)) (node (lf 2023609) (lf 1117002670428586030) (lf 2023609) (lf 2023609)) (node (lf 1135030266232471708) (lf 1112510068198965328) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 141304224719037) (lf 8781641049076476379150) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 102814874558611) (lf 1026915283510263836) (lf 102814874558611) (lf 102814874558611)) (node (lf 139100906021037) (lf 1144037464077221984) (lf 139100906021037) (lf 139100906021037)) (node (lf 125909316706469) (lf 999873890375516168) (lf 125909316706469) (lf 125909316706469)) (node (lf 3162371) (lf 130855843250256) (lf 3162371) (lf 3162371))) (node (node (lf 1017911383462019235) (lf 8264952079822667284510) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 1630279) (lf 639588116323221516) (lf 1630279) (lf 1630279)) (node (lf 1639378441399517284) (lf 7305604284502109274124) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3522871) (lf 8781650068370359042084) (lf 3522871) (lf 3522871))) (node (node (lf 130304812884133) (lf 9150593959243499175976) (lf 130304812884133) (lf 130304812884133)) (node (lf 6107603027) (lf 15570722920) (lf 6107603027) (lf 6107603027)) (node (lf 8121131061) (lf 9445795892225754628108) (lf 8121131061) (lf 8121131061)) (node (lf 3342701) (lf 9445795923012080205892) (lf 3342701) (lf 3342701)))))))
set_option maxRecDepth 524288 in
private def p30948 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2b48ab916322ba018488f914f005607641e983d507ae0ecc2589045192a326404591550e421c6c3eb88270ffa1d9c3f987110b0208f4036807109aa0c84063804901c6113413a85470efe4364290516587aa0f642588e78a2c70f4c1ea84b1201d45761ea83d70962411a8abc4b11a6545560159154a29f12c4821511f8a4e0e541c74c5b8d6e452c1e983d507b20ed41d98ff11caa3f44030914f079a370462d80a704163e2c0568d0f0056455c04587210fae1ff43b387590b06160411c823703f207dc30081d103ae0c7c171817909ea0d4c88f87de98b70f548a783d71fe645742e08c5aa2c3072411e4c5b87aa452c7f883cd1b820f4c7e883d91caa018462d83b309460f9c0a180ad02a6343c1d6802b01160e3439084330fae10143fe915f88fe197c2c1515d87aa0f4c7e883d91caa01848ae8c5b07ae3fcc1f385b30a4e050c0568159075a22e41c6844908661014575515d87aa0f640528e54a2b31bf42d686f6a2970f4c1ea83d707b20f1c1e783cb22b2452c8ae8e551fe63f9c7e88dc100c216f41c785271fde02b46879157014e04f40a98f29021e25028aed15907960f1c1ec84a322a216f4352849d0b6a02948adc4b11ca545661e583c70962453625b8feca2970f2c1e383d5229645328abc02b041645560ec90a4a2a71f5c3b3514b87960f1c1e983d90946452c8a885bd0d4a12742d883870292393a8a8c3d709623faa8a7c3d5229b12c47f3514b878e0f5c1ec84a30936126435281491cb545260a4849aa09345248a584ab096241228a5d1492062129481b5149895a12dc2599028a28f050c0a38290a28b06dc82e51438fae1ff28a0c04106f944fe06a8432a1bf18a419e90de8d6318a4358513d856e07c289dc249055a099a169c24b05a51c9639288250e1d054613e827902a144e6045871b104e1c4403547b98f720ef289bc79f0f7944d60199133811644c61f587818e461e3c3e242d386760b4a321c6270c851ce63c088350e72045a897c8170e25191e31382b30aba191a896c6270c8d43ce8798832a2571c9c894c8270fed449e2af911c8593090c07782c8a24b090c16451238f22448641a8832a23f20b43c9511d8c4e0adc320511b88ba04b407b51198112001407b479f904e1e7a88bd0b306e144563078690a22741ac38c510d86c600cc8868088a223101421a510f86c6022c886c36f22171c8c3c787a68e531eb440b8728a2131f5441287ba8f331e643cd88308edf207c3b75107906a1e02882c33f044d440e0878e94a203070429a50fba1c6095a3b6c33521f51c1e383876d04ad13de27b85f6a1ff3b3412b50dd8c4e0adc86e50fd8c4e437287dc1bd044d43e61a085b2a1ef0ac4768c33706c1231e13a88c70e811dd60898ed08e171c2c3ba42578482095a87ac249060a0aa430b8266a1e720d440c474f90161d3a878c795103b207c40e426b849209aa877c3fb0ba9439612590e4a1db09241548266a1d7162c0d64ecda1c2206a749ce93021e3b32874c6170d15439e3858798a1cb0ccc16947eb90161faa406c6270c220abc320470d8e1a20342ed50e3a1c21cba266c4cd0a694386416876ca1bf196c35847778e1a1ddc13a47e5906a1f9229bc1c50b5614da86ec60b0c81436e2f78290a1b31c2c3f7473181ba0a42384c7090e61418e1259062a1af092c314865b0bed0996124826484d3092413450d58c9e0b1e12182c6a0c7196c83150d38ade160a116c6570d5d08ae1158287045903ae15a90ce819f033c07550d19136111c44950cf81a203aa0e3c17b038d1a46202841a84c70924131468d8d22177c34648e591ca272c17289d4a19b092c32c82d8a1970a8414d89caa19318b406884050865431e313860d1185431612582d2a17b189c85e507984ea41e43c848c58c4e2312861c5df0bda106285fd0bf1d0212c473b50c1881e383a85fc4b7096639b285ec2b70c1e191285dcadf16821af45a150b98c32144285bc2b503e115163d285450e0b1c143f950b5a132426c859c7f90f43205c3d050b1856207c4857c28706c1232e1598646918f207c3bd47f18c4e0adc323441f8fee209c3f84417882e178c20f475d90161d720f9c24f01a641920f7c1ef04f607ca461c2b70c89230646088c3118e10ec46550ad8572191a462c2b90c89230645f88c5087a230245fc441088e22fa855c60d0c7d42a606c8497068610cc2f686b0a14f00c4852c08b214708dc850c71b104e1d8a84fc08503ed42764128752a1370d8c271802f06e11c0e045871d0e061e841b8509989c6160284bc71f212b20143e8509386c613bc01a8370a1231c143ac508f8f4a1d263eb87488eab209c3aa508d80a2422e10d809ea113027c834d0690ea91d1e0188747011701fc0455087806a42160e89083809601b2840c575042607da04fc081013d41fe01a81d309d2061a83ec82d101d1ea641287a8a0f715bc2c05079906a1dda83bc753104a1c6283ac051013d41ce042809f076607da838c71920df2094392506d81ce0a42835c8250e6541a64138726a0cf1ff43eb87208e8f061c38e8273902e1d1a137c26f04e60d4a832c62b03820a42831c33d05b5067e0c6819f004d01ee15a80d1086a03ac02d807b071d418631485af038a14e259ecb3d0a7e28322aac1c10aaa0e1c29a505f81a210ca82ec4cb0a35416e0c48197004d) (ReplayFast.packedGroup 6 0x8a216ac24b05a934967748d2519960f648bc80a92335461615c8290a22319bc7754e1b8c5a4442692cccb22f246548cf83d907ae0f548cd9185234234948d183b50766386a8d1c14922d54686334866b2025467e804866f2005466e733866f1cc146566e9866f1b9945e6665919522f23ba28cacee907b2382c1eb91950cd23bc28cac1491de642fc77a5193a2c60a4431e86fca323006c0119183840e06aa776c2071469332e7648eed016a332a776ceed1dd1456e0ec806ca2a31ab424e4e1ba036459c8074d25876a0ecc6eb902722ce405a665ceed22b63ba405b8e1b104e1d8c6928239199608448c88da31ffa33e2692ceed22b63ba405b8ccb23260f8c8c184c107ca45441a782e11a4a17148be814b0282081c8628a2ca3273bb48ad8ee9016e386c41387632326466c8ca519d8d4a16d28cdceed22b63ba466583e522a20d3c69285c52333081c48051939dda3ba405b81531dda456c7748ccb07c6460c26083e522a2386c4138763232608e41a7917d1a49332e7338d511ffa332a8cbc65905a9465611c9193876a0ecc8c885830ffa1f5c390808d1aa208446d151919cce08447ce518f93be0b7c4e8518d895211d28c5c2b106c1452e1da83b32295462684e87f4a2b702a477680ad015e456a8c3c20b068e08e28add0091b963ff468c4d25a2b634928c2c3b5076640946ea91672029460e80d8dcf1ffa34728a8d1511a4546063c787229ddb3bb4800c3d91c153bb680083d502923bb28bcc3d51dd945d63b182388ea71d4c41287608f9f209c3e751198036008c7e1500187b20f5c1ea9001223239a47318e6b22d71a94261849ca2333b241eb900107aa0ed41d980ad22d6348488c8d1b22ce02a465c516b87aa45d48b5901b1ffa02a46e75175a00202a48ad516b898602a48b5516d8c5a10d28b5c3d722fa45428add0271ffa375a8a8d0251ffa37528a5c2c103f1446668e8d231a4a42fe35284bd0939414e25a83f2a0030ecc77885830fee209c7ffc7bd1c993ff6015875e9f870bcc1288207034d393625b83f29c431c8c3c787c507e5386e38d87f70766160c6908dd318c700ac0454c5b87e608f4463d1530f851d7e1d991688eb318b431484a08e6b18b431484988a8b0a0c2f9853283ef15141b840df8b22163418e408981121c6438d8825104e1ccc38880f7001a01b2063c1f7078a037c1ec83e7217e031c0fb84b10e6a037c1eb80610292029c056820b096e0f141e490531bda34ec88f9155209d031e0fb914b018d07de25b84b10e6a037c8a583d507ae0f641da83b309460f9c7f68e5d20023fd47ff83cd1b9201846318c610292127424d80a70d561ab42178429015a082c11185af0b5a0a4468b8f93071e00ac1d6808b0e421f5c3fe87670eb2160411b81f709a607240b9856509a218ee31d85f68e6b12c406f83d30e6a12dc7ec473581be0f4c1e284b7202d1a76015806c81bf316c06f869d09620f141e983d707b2128c80a91751cc11a7606f8c5b07a60f5c1ec84a31c9e45d47eb42bf900a1cd206fcc5b0946037c24c86a50d3a126a06fc8c718b6454406f914b07ae0f6425182bf0d3a127435484b1078a45b403080a7015a082c69c915522d6413234ec3d707b212c40a4916c857f0f141ec84a30d4a127434e84b10ebe043415f475f82920504710469d8962052472642bf87620ed425186a5093a04ac88c83c507aa0f5c1ec83b309621d7c2c1808d0cca1c8438c87d7104a1d9c39980f9057e0b0435283c50d6e1d7c2c182e30d391d7e0a48e7c8d3b08e411e820b036a16e411083870ebe1e6c41d869d159a05544a248c798b6454406f808722960f5c1ec83b50762128c1f383d108be231c8b68e490d4a127409581411c3604340468719104a1ccc07c82c11c75231e8a8914b18b6037c1eb83b50766128c030915b093a029c352820b1ffa3f0c0568d150056022c39087d70ffa1d9c3ac858304720b8c0fc8f90819703e407d80cb118e04e28adc14918b5454662d83d707b2128c8a883c5079a353c8ba8dc6a2a3316c1ec84a322f20f248a8917522b545e61eb83d9094645e425891751bd545f6352849ca2f312c46aa40df98b6452c1eb83d909460f9c04384b101be45b4352849d093218b406c842922f20f445e8835d029645f41c4852d0a620e1c14886790dee0adc15c80b922ff00ec03e46798cf219fc2fb517d889e39ec2dc820b22aa333c8bdc05b072e0e3a8bcc6a509320f14341835d024e1bdc88a847ea2ef089c2dc40df8946316c06f91758d4a45ce0a4849ca2e3074c853516f917a11345894c5f830208123e5d12306a5113e2e085270b61037e03084a307ae316c25880df078a052405380ad041634e48aa904d072a0e3c295849d0d5208a206fc08705ba316c35b914b07ae0ecc25183e71ffa0f4462f868306ba0524093849b014e05c423f8421015a082c06f840b1a2a00ac8aa808b0e421c8c3eb878f0ffa1d9c3e585830b0208dc22785fd03a2075c31b88211036202c41687e3105613d42eb8672a2db396c1e28e7ea2d70e541c781c5045144663fa87fd104a1f5c3998721223145a68ab808a98b7452c0638c5aa2cf19bc08991658b06419c046516386ae0d7c148515d849e09340135157a0ce160a8a7c7d70ffa160a86cd147014d031e1ea83c9078a031c3f9c4b11bc9031e1ea83c522ca)) (q (ReplayFast.packedGroup 6 0x23a3cdc24b232d1e263cd87888ea31e6c3a847b5903e1ed23bcc81f0ef11e3e40f87e08eb71e3c3ad474b8f1e1d2a396c78f0e591ec641387b08e8b209c3a2473d8fb61cf23f1c80b0fc52016416880e900320b441547df905a1f7a3c1c82d0f051cee416873a8e7f20d439f47d78fae20fa3c6c7d70f191f56402883c8033205c00c47c9902e1f223d6c8170f59100e41284028ef720943bd46ff904a1bfa3e3c82510011ede41287d48bb720542ed47b59022176a3d9c8130bb5100e3e38402877b1ed41de47b18f660ef23bec7b707791dee3d883bc84eb1df413a47798ef609d2380c77904e9006638080188dff1bfc00c507587be020483a46478dde191a856c62b220142ae203913e845b18a411645378c5614da266c62b099942a637090f6a10f0a94865507d8c5242a282fc62721593f9631390aa9197189c46548c38c4e230a16dc24b05b50b6612582d88d6b18a435a46af8c521aba322c6270c89190631386408c7f189c31f46b38c521aca060c24f0181099e12482668a6b18ac29a45398c5614e2299c62b0a6505fe126817e8aab18b42aa45e98c5a417a218c62d086110e63168438886718b421944378c5a10da2a2c5e90a893f0e2ad90c6900f1e7c38845058fae201a27cc4f90a0a17da776c6950b493a3625f91488e0700cc277870280b3015c02c82909d0315ac2d24c41a166160261fc43f00d51c5e3c787168e471c8c3c787c507d925a633784749067012c34e41b184ea176c83e877883530794148401f8362007c0d447fd80661c0a0f4c1e905211dfe13a879b0efd1fee482816514711fde01e81ac8e2700e40f381b0876b1c4c1ef83b51f86381a3ecc1d900dd1f46388871b904e1c6a3d1cc3f18820a42399c19903dd10d601591ac876b1c4c1ef83db1f86384407c80b50e260f7c1ee8fc3076a385c07c83b3016e0f0421a868d0f461ccc2c187f7104e1d8c64585c30fa20d3c11e87d9022632bc0ec8d588fb335547fe8cce8fa3357c0898e808f47356c0898e7c886b1c4c1ef80f91f860f7470b83c1098210d40ad916a89731f4440287a2876b03e405a871307be0f7407c8fc31c2e02dc1da8d5b19a612e4746834f19263a242e18e8d0fb20f043468e7d0cd6259a3ecc1651dd912e62e28fe502a646621dac0f90e260f7c1ee8fc31c2e0f4c1ed83df07ba12e46a383b50766023439087d70ffa160c3348e18897313041d983b10d6e1a942e28fe502b6054c0ac89330df225a44a888750692197c311869f0b0620cc3fd8835100a1f643e884b9206f112423b4fe5898245f279dcf3b1bca04446c14f3b821a044c79d4fc3815e03e279cc66f0b05324e01581d90116428411e408980560222647d0a10471322e1038a5e9907134c0d64c818d4e08942da42d784960cec16b44358b8a1a9421a86270df510d62e286a522fa1be437d860b0d1e17b421a84988fd317ac29a85b88ed3092c16b47338cd219bc74040f98e2646ac38983df07a6383405480f8875f207c3f440f98e260f6c1e983af0256052409e8f331bb604341da83b1011a1c64412873301f20b047d143af8e2646841ed83d3015a0ebc3c5876919bd1e2e6b681131ded1da677c8efd217e3c043348ffd1ad91d9e3c78768875f02b438983d323420f6c1da83b3075e32ec6948d2d0ece459c6934767815a0ed41d990bf1a6219a48b243af991e1c4c1e983db075e1d9c8148ddb206a19bc7fe47678e26323c1d783d323420ed43c58c89191640b46ef808d0e421f5c3b3878d047208f410581c903a2029c7b9801b0046017c02e8fc30cd641048b18c928f171c4c64783af07a646841d9878b07a619a433791a320610ebe1e991a107b60ed41d78ddb1902320c81a8ffd011a197c3348721206e1f5c2638767047208f410581d9014e40cc02f805d0b82458c37c86a723250ebe1e991a1076a0ebc85f8f391bbe00ac04687210e461f5c3c787670f4e08e411e820b039207440538f730036008c1e28fe106e2134c8c14f3987a60ecc79c878b9ffa160c3fb87fb104e20143b1878b047208f410581c903a2029c88c8d929e73012c1e983b5075e19a46f1802b011a0f14390871b1fca1f5c41387670e221c0c0368239210e134c0e4820b1eee46440534c8f815a1c4c1e991a1076a0ecc6478f391976349c8b38d2c9e731c4c8d083d3015a323c1ed83b50766469438991a107a602b4647834f068e324c79c91a320813ce638983d31ffa468c6f14c9387a60ed432f8f390cde377c820802b09861a9404686f90e3617044138c9320713ce61e983b51bb240c401584c30d4a023437c871b0b82209c8158c938e2246b2647c34f07b60f4c6478d29217e34c2647c3db07a63be40258349069a0d3c1ef83db07a60ed41d883af097e42fc8208de31926323c7fe802b011a197c17187230e321c6c1e2878f104a209c7f287a70e661c441b7806d0816072c23f80cb02423ce28d6c1d9210546ae1e98eca901f203c2ed51a9804606aa8d3c023034d46968148ddb22ce40d23a1c7db0e8524be222892ea3430f741e98efea33f134c2c0519b8066138c38147138e263b228c3c7f7104e1ef2888c6f9230e16d2692c033199738840454713999634948888ef080e3205c389806f80e200040375195808601b2886c40f2219445e84c84e3222d34961e08d24886b036421a5179837a) (ReplayFast.packedGroup 6 0x246449482e712a948fe2ff923e92c315044b052d9a20e20a2887c033221d4b5e31586290b614b560168b23808a01b258ec10d01192c66031838e962f011494d48c189c6139460a480f9182203c58b8443087e2c7258bcb1908922c8a407c44b101e111458b52d380b201f2968c9f31606150c58652cf8ad60f5c3bd44938256108424952cda4fe0fba965c12b09354b26087845701ed4b1e84b8472a58b1ef41f652c388a60f543d85245810a4912960c05107054afe25883eaa397084411c87630ec21d5483791cb24814af684881f8a2af455c04752bb8242040a95cc141093512e61b784b908e54ade2b781faa56b012c1c052b38962103c1f592b1a26e0dba957c10f0066023a956c5ab038a14ca955c32f0d31008e00d8023035d4aa610981f8a17b0e7402d88349f873f0c85e837ca54f1bec37c860b118549a601884e524d11ff61b187fca54b194c89252a38c961a62585c6bd160b0c941a946b38b521aca580c32306a527d6187913a93e32c044fa89f10a7a27ba580cb050a8615045804b05961614fc58252a187aa0fa4884848ca53f426c85a87a1253b0ecc3df83eca5370f641f69281013d4a6632b86b0a31b114c8c652978062022a94ac3b30b014a4e1eb83eca52313943a3528fa4e6207a35ac3430d694a3625a83e8a5171dec3fa85828ee305dc0dc909e8e9f1d3c3b840d7897a035a944c29503614a1e3aa871b00fe15bc3d8808d011603cc00381faa50b0ef484a8470a50743d400f51c9a3921eea940c72d0f8949fe3bd87baa4fb15bc272858124ea1d2e3a587fea4f71eec1f45083805a420c40f92798e2e1f1293bc79b021149d60ba8186a4e71eb43df52718ade49be2c09187103d49b68948580a4d7450c3e183eca4d31604933d067011549960159263903e49863c0808aa4bf115c3d8525da0de1d8292dc21120de42748459259801e490288bc363222d495e8379246a4ab008403e5183805e460a3a4c3710f4a1e9c3a48717030e494e007806ca49b15ac9269230a11f423c0c352518e2e01b2927c56f0b0249368a1877ca4971dfc4114373806a13bc1b952498ade1dea923c05107be0272922c56f0f61490e10d80a0a48315bc84f5213820e484c081508b87ca422a91fc29b0c6d48f61468228a11342248cc523b880a106291cc663100948de89481e8887710ec1c052358a1206b2919c42715e505fe0e184cf02fd48c627781e98ad616020f0c1e103d148be2b79098a45b0f843bd522b86720b52914c223044a0a42913c40722d9489611889aaa447064c0135221a24a1e242ed521f80ba487602f8290a28b0f748a2521b804606b290cd0690141485e2168408a42b01941485071813a41c4047521386761e6a841c1d52105484601984e3241f442c047520d842205d4839520b8a4e159a8fcc61123f14816902907485af196416b52098a2a0e42903c03309d2022c885d10b06e14816393871b0115480e1c1820b0a2a16ca900c427070146662ba8175233147fe03f857518c647f68c087b8a3f716ec88651e787c6479a8fcc2af0c8547de01281aaa3eb0abc13351f387061ca483a51f18af207e28f7c1d10fa3318c3e8869ca3db04f405351eb86721e6a21ac4350fa2318a8f4c71b18c5479e096809ca3cb19f42fb48258e421c64848906f104941de83b87e0a3c74784393871b01191f8e38c808e8f67054c0534501867a196c35a44f78a0213da279c4f30fc61eca8f0c21120e9477e369868aa3bb1fac13a51db841608da8ecc405086546ae1f291aaa3af187489d51d588ae03ea836c0e920d9474e21780dca377114c8dd51d1a302023a8e7c4e906e147363d4870ea397003c04d444f8d4a113a06bc6a50931034e06980d7004d4726837809ca38f102c1b751c5a25247028e1c619083947063338584a37f05d484f51bd8a4e0e2a8ddc4a508e546e602d8026a36f199c2c151b5a1920e328d9c21123661c9c04f51b38eaa02042b782110f62005c84f51b18422422484051afa13e46b63ad87b8a357011484551a5821e023227dc17d09f5468640287e6a337447c1ca801b06f9466610f909ea32f01848c9c20b014d460e207836ea2fb05ec013483b8f1220ea27fc4ff0a1e17da8b2d0e70bb5452635286f8a28b145c1c1513f8056023a88dc03306dd4466213882aa21b149c2d944fb89f6148e29184d0a203011404f50f78f3219ca865c061014d431e0458001013d42062b7905d842207e245fc65b067a0b5241fc21b20e9204e0968813001a027241ec56b0436169241ac527071d20b6030911e905701441c04827808a1c64837809e904b027c007909e8197020c06541f786c607da3f4c5e70fd101ee202807a903f0f4c1f6481780fe443240ac36323351c0e1b187029027020c88d48118c4a4512407c44d117d07d604281f483f702140fd480b8c4a417228ec6250a39147e312851e8a33189428c45218c4a148228dc6250a350dbe1b1836e83f302140fc47e1810a42021b9c36306e50db61b1836c86e30d8c1b846378c4218da34dc6230d351a7e311869e8d43188c35046998c461a621c2c365070903f604180fc81eb020c07a40fb810603ea1c1c36507051f6e29e8b0c81ef020c07b40a181020282129c24104a50956120825484b3090412c409b8102026a04ec08101390e061b28380811b01fc046408f80fe))) (q (q (ReplayFast.packedGroup 6 0x27d2855c62d21554f0e2fb8261035d4f069df83ec96a715d45a953bfa26e0dc25a9c243048a07ea00cc01916a602dc5f793bd80664ede93092dc80330d8c0198081048e091402280190eae4edc5f152af88a6123a8ead1090921444e08792af2226091c12191d4a1f343e42d853bb87b24aca9dcc50922814ede1218245042207d29dac04b25f14ece1e983828203047c165813f020142360a0811f02051ca602883df0e5242329d8c21b214d4ebe15c864283ef145c0fb53ad8f7a4ea29d5d33505214ea61ec92bea74f00cc95953a58f7641bc3de87550422496692c932aa7474c2c3c88352a74330fc1c051bb881e46ea928c40b221d426e0ec925121354e7e01792b2a73b0024008806ca73700b40e89336a733012c90047c180961c643d4920088e711cc1ea90950f814e5e0ea802d2671423e8478370a72b0744022802d241b01b4387906f0e221d549065073842241ca928d2510f4d4e4e2028430a703114c91651eb85fe47aa23cc47906ea105a41dc32b0ca60b1c41d86989d9b4e04766923ea2fb01948be520187b6480220ec37b0a220f2c20e46718c9619c458553918c9e19ca9c7c5fd0a864e361528636890f0cac24350fba1f603929c5c16506354e2662f8254a70f180c12b5385854217ec171864f06a619c63cc8670a707157c3f853818bfe0952132c61704c94dfe305863ea6fb1dbc12b537b8c9e44929bcc6bd0d37192c34d537786720b6a9bac3390b6911ee861847aa6e709ec32240fba13a41ac0fc81f50776004c07d53718ce6200440d521987ca48648cc533f87ca4cfa996c457265a444c046536f8ca61a6a243c653090e1a6a41ac39910690abe30882ae8ef301340278778855f0abc32243bd87be0ef29b6c61d21d93b4615986df1da14dae30788c4a6d3071411753678d52052c24e47298e5245120f6c1c103d94d964638238853b08dc14e8238a6c7044c046536182ea1f82419c3d9008a0764419535f83be14ac0e3535d81164d6e38d87bd25254d660e8823ca6af074411b530b808e4c2a044c07f01114d560308026a6a712ec24e5351a356086c92e534fa65641bc973534d84224cac92ed25d046d4d2e1088236a6934cac7c752a98aea4aa29a3c2b503d54d1693c83f2a66f012c99b881e8e0f181c38353438aea05d42d1933d213d4c9e03087c3264e14141dd859ea67f4cfc04f53418d862b2a8d4c01b23514cfe39585050b494cf63ad880887370e6c99dc05b071d4ce61ec804507da4cde93c806c90670fb493c869c8e6f207c93c88328773086c1dbd0a3011900561db801507724cdc1608737212207ea99bc2c1022203ea99ac0bb0276040a999c2ab04c54cc60308834a65f07740bd81a6a65b043c07b5097a12e0232995c211013d4ca628584fd0bed4c9e3e187bb0a0a1edc248848d025610840538391041614542d3532582ba029a96fc4a725bd4c4698883eca6470f5c1ea8ff2a64300ec1be531f84860ca43bf531d836e4c6a34fc3310d3d4c6e265851ca6330c24346531780c214b41c7531587ae0fba415c3df10554b6e2b790b4a41f15ac2b984f2a40720e434d477da5b6483a1dec05120de1ea4901809e857f020c2b782c1077a1df415f909101f6004c95b53138ade0fbc8c38580a59700bc1b7482b8f5241bc028882b013a1084965530f8ee2202a1c1c04b07053c6e0e8806c83af3c6c0eb83c11dfd4b1e281859a9e373c1c78d8d7703ae3bfc96391d1881e443a3e9d1d10fa54b1e1df8ee49e37075c05a8efe9e1f185420c4ed5821e205a70bc1d100dd075e0eb8d7707b202a470b4c078f420db2601c6810b35075e0eb8ce907b202b470b4665a58e02320ebc02b01161c6c3de871d0f4244bc390915307a63bcc1ec8e1700c20f9c1ea8f0f1806301c9898371221e102c2078413081a3c1c0a484bf014e0fcc726820b08923c6c037806b25da4c3c11c81d70396011c76a8f170692136c3af87010cca2012989c02b01161c6c3de9311818e0fca987d10f081e0f2c7834f0f9df20f5c787521580c64852986c14d02110fc625b83f0a61701243bb474f94b2112c52442598e9e09623e0c7c107d54c26030838ca60f006c90d5139808a00ac89c5305870649cc1f65303804a06b2980c56103dd4bfe1ef882a9c67086c11b407180e21c7223dc47b0c2a1a1a517ca2f1c5238cc2718e34945f28bc27484ef1d1128be72c84e51cad288e219880e9443288451188f305be23da511ca2105c20b945114a27849228bc97f8a2705d223ca514c5270b66089c03084330721288647a8a2105d628a297fca2f05ce0b944824a2f849609245178a2105e223d2975c24b04924baa97ec12706314bee97d8a39144e0b7c51752fba5f628a41738a22a5f70b8c1768a20a49f021492752f9805e01aa97bc03301154bd61ec809ea5e72f040228b56a5e34a6c5a852ef805e00b460a52ed824e1a0c23f52eb824e0d743418316a5d3074c502529f97aa2f3c5a8929f17914b9e3dd83ec902741ac83783e31025483e271837095eb00cc9074af180a24a6a45dc0d5004d09a630e8268916b011404d432fa242188c19792ab0bb21dda221c8b5088622dc22088ba888711142218afa916b2bc445a844d15e94b960488209007202e2971c3d901412ad617882e515694b8625592df87aa0fc296ec3d907d94b6e89b83ec9253) (ReplayFast.packedGroup 6 0x1ef42cf848307dd19561eb940c8a3b15d43f093f925521dc43bd81790a3a19548d0546b87a64f92a34c3b5241e3d8aa33c2e30471483e093847e8ae315c490754658a9e173a3ccc0a90f31518e1f09192a8c312fc8a8545f8a4e13ec25f842f0852127435585ad28af17dc283863a8f331e646b654259d523af40e89424a86f052405354158b5a16bc2b2540d8ad6168a3ccc0a90f314f8e210812b255d49fe8b684a0a4f70f5c93d524f810611742ba927f25c148069709273240149263168629093d4596271924ea2bf19bc2c24e81842615d40ba91ae9b1313a49f14c41810a49225d4c149217d1e66a2f802f0f322f8c6b7479997520f5c6bb945f17520f5c1e983d51aea3624030845f253a0ecc034836b289a3a043d287a12286454c84887bf07e639342519165215651746c1915f041636a462090d3053a07e411c914b09d60c7c9c8879906a5457e05387b3028610cc202915ea2cb0dac030944d27da05240a78429085e432c85f849d0416088c2d685af1b3a2eec3558db1071e31041d684d328c13a06a2f8ba907aa0f5c1e98d75253a3624030802f06e2134ca314d8980d20dac6ea946728192ea65d4945f005e4acc6b74ba99aea517c5d49415286e01841f687bd0f3e0d8c01787bb22521d543e191530a0a4b2c1b8860509b612046c4820b1aee15ac74091930b46188c28a9165072242aca2e8d7a9b1312041f687bb06c647b4a2b8d88a86f35aca1b945ea82b0fb4a0a93b528cd505624083ed0f7601a41b58363286e35aca2690ab28ba50542b78d64a86f4ed41f64ba99aea517c01783ed0f7a1e7c1b884db259618143e1850522a61d5489487bb06c64ed4a339465286e2ea40a484bf2196127410586931d0235daa1bcdcf1baa052425f856b286e029aa33c0611ad55196a2f8d7507da4ed401787bd0f3e0dc4269929d00d20daca0694639ae20dac034944d27da052425f814f085210bc86590bf093a088c35585ad0b5e0e3c1d69463040a367425b8a56a8c713ec5c3863b852206a431d5461852206a427d863b8c761592a06c3a51b9e052425f80a7217e12746eb85ad096e2be26c4c7bd23da12043dd83631b12020c22e924528192ea65d48df322ca36a2a2fc0ad19610db620784b106c64b843de879f06da0dbc00192c2a8bb04f495d50d9838e4362a2dc7bf25c151668eb82670c2e11faa2bc56b282951568c3858497570cd41b04ba797562e9c8a3537da6fa1e12a19c7e10ea650caa29d1831ded51462b583dd0ef5494e2b583dd0f61424e017909309de07443d3908f0e2e494aa27c421256951361c683910a4e0eb2a25c53107212f8e20784b117c5512640f93b58f7a1e7c96587bf225e1eec3d483d3276945965a99164a76b4ad421f93b4a88f1e7c8c15445805e0f4c959544382fa1342889c085222550dea1b849ca85b020ca16544189620fcaa1fc7a5212246faa1ec527072150ee33794398ad6160aa1bc693041616921b6c3bb0f3e1f3c1b6857d08e150d6355865ca867084c11c4821804a06ba3f5c7eb104145962b5808504264aa43bd858304720a742d2864f05c60ffc8b28b0a902320143f38810a84b05d4a1254318d2616e2a01c453280550be18581aca85b115c967523d851248f2a15c7a52853450c2c24c418ade41ec62094278fea001c84e9240a84b13bc84754238176009aa10c249049a06b2131c19505560c2c131541f87da231e4638236a793092412685e50be614440d65137a26e4f22a0ec3a300f9506e0f181dd05215066106820f0e01505e3bb874d03b550566b891931ac1504e3d49144a4d749ac91754118ade46fa8c4c4e30ade46240038c40a53b424c01a84ef0f424a7462042bf88ae044415f5189a45e462492053f98aea4fe2a07c025034d50366d48daf1af61174967414f829e502e11290caa813450c83d540784261692945c56b25155016112814f014d14a62b78528a807493c6d2524d86c64932a00d2cf0f7506a60ef81a8a7ff02ec0844529a7fe4fea0e3c529038d4ffe8c491bea7fb44a43b151938106464a9fdc4ef0b014fe610985a2a7ef04ac86553f580720812911c1a5244547de00e91f6a7e7092412681aea7e3115c0878474a7df18a4316814909414fb6315862d00c20e429f5c13d02094fa61eb83d31a45350625384b51a814f9e2078bf8a7cb00cc930d26107d94f8e0ba908ea7c318ac1c853df87ba4ad2916c3d5232711743bd511388a615d49164f3388ae114c7994bf7849e092c0834bdb87ae075a5dec5b50d26124200cc019177a0f2c5ed4be386de44dc1f94bdb97c62fdc8898bda97c704f45f1824704860914019836300fe022c390871921221bfc0fa804323254f763de92dea7b7185c13347c58eb61f129ecc3ad071d4f5e12d801ea7ab047c16d53d38c5a036414853d18f8e1eea776c3e11dd94efe01993bf103d4f3e1b893cda26e4b7a847c035211d19c635e8670a18f0f648635219843e4862996c10f26594e163639384a7970f5c946516780fe459a03dc62d00f53b3614d8ecca6cf130c9b34015802e005288cc3df22314f2601a91cea3a7018c8e9440386ce100a997c039265d4de61929378a5830f7c960536f86564dba98ec53f26394bb626392eca54b0cac95253c7828245aa408c53f102131066208370a78b053c1a080a684d30ab413449f58c2e)) (q (ReplayFast.packedGroup 6 0x84c10d8bc2a99307fc18a54c797ae084461b54c5808a4caa25cc3b109711c4e0ff85030e25530e1088528a9830bac4e454bf83a22f82a5ec0cb17d152ee8349410a66f076499b54b996f6074461254b784222bc2a5ac3bb08ed00fe01f915c806f00dc8dc5257a4ae1c62a59c24d049248d28dcc24d049e46e2a58c0552935249649b82e7124952be3019390a95b092c12494ad295e2af416f8aa2a95f092c12482e305da2a32a56c24b04922a5455682e715ad419e83381e8a957002c00892cea953134c205837ca94f0b047c354a588324502283c5070d21528e8a187c3257d51660189262a82700ac9ae5401a802426400094130fe94f7696193dc8fbb0ab4a2c470d8e1a1f7427a47ad8f5a4e62a50d1131b41527e16d8318a93b001c9204c8399064902a4dc03b22b9516e3198b2a8f5b1eb4a2d54998bda1a22a4bc0d1086d52566b480311d49524e8c381e897232e445c7829083ef13a40fb5491881e35baa47c3d707aa37ca654cca719520a42749ce93021a044c74d4c8382e6320aa46caeb1172112c58650db8212040c08f82d4926324c44aa86bd12ad179e2f390daa9170bb44825489961a2c242a089f2a90f103c78242fd803e47dc17e5485881e3c0aa41c4571e69520605f841aa8ff103c77b547d804a040aa3dc113102d51e676981131e0951de1768916897712ec4154d419a8234cc2578d3aa31b12bc89a47d38066044c3e9866b231951d61eb8e86981300cc604421f8aea087aa34c39d07195186215849aa8bf0cdc2da421f8066087aa29c2db06295136124824d034d50ae02f81c681eb0b0495b801301e91b7e29385b70dbe1592a14c13d02115096089810d1e6150062b59116a7bf195428287c325254e8625783e8a3fb15ac8fe52f987c61dea958c66728714ab6a1487208c37186c89d52678bda1a1a92cd42b06e12dde5bb8b750521482e90a842f0721471e49986c712c91dd63ba8f02a1b313bc2718eaea0a318a42db4f7188a611c274ed40125250bf617e81069c2f044c7844d45877611c264bc399241530fe2078eea9813022c1ec80510e3244d488787a908752fd61c3880e945f00cc9334825945e1ff23f1c7031c591f2e8e392ec843f0f9410f8799904a022a275c08b0e421c64848906f24b1136e95883ec876b1e6c45f86f8858b0f54253913481f70b0408680fb0fc50b0e31186250b3d053e02593a08197053c77e80ad029e032ca128cde8197053c05680cb0f3200cc1b583b509d60184a2690ab19be318c88787fd0e421c74209840f081a136c8a19091225e2fbc5f98ef728ba3a643e5820b1d7a15bc92081f9001e05dc16282c300d6176c07180e10efd1f2e20587b3264a11fc75e851d8cbe434a275ccdf18c61c6477487a927323be21dac149029e02b406587990066022c40a871d0f42337ca298efb17e22fd425f94611d1a10841da90cb0446517a1dac03301161c743d094530e321ea4887840b1dd24ad41da875f0cbe483a065c7990ffa1e64056814f09c613ac77f807f06c6032c66f8c63221e1f2c3908719081a0dfc28290911df22fbc5f983e10a3a3af2065c56b0066026424081490f96432c105808b221e1c8438c840b081e337c8a191530a0a41ac5f78bf31dee160c11b829d047212fc32f81cb093a11fc90786930216048476585a51d320b8c1a483b101951f2e019808b221e1c6438e8cdf1dd21ea489787ca80e3074403892968f974f7c0258c3e8d3f3dc485e8f60829f4ab43cc869f029e00cc1b587cb01164a745f1910f28e249849318d250e42102c3af84a3096e424432f946900c242f4a268eb523463de48558e9c8f971e6434f814f00662f8c045910f28e249849318d250e421c741d984b70892424489787cb1efa406c85e8e171a791f2e05681491a8a51d486592f900de082c00781d1213e3d320a7c7990d3e1f2c019836b20a2022c3fe9261221e498c390871d0e36134c1ea875f0816424489787bd0cbe0fcc2518469096e1124056814f181201849f68527289a42ac74e8c97209234cc2e092f900de003c0e485651f5a18f4920820b21b13a76907847f28ba1ecc74e8ecf0416452c7604c09876a483c807414f829251dc030814f219651348b582231e1245ac9248c0928bd51de1da920f202e1704352835d0df151d68098ba9204d351669b8ba91a894146056905100664984a39c3d51e1941460198be306d60524a3990cb00c24fb40a78223289a414498bc4b71a4941468b58cab28be414234fc69f255b1f2c3cc4f0b837a44f23e5c03317b6498234fc79900661f2c40a926107aa3c2c3cc87cb102a00cc5f1926124c6443c2058d25096e4ab403083d50b3a0dac0568149075a1a7a956c3b520224bb481147cb8f321f2c1b592ad00c202b41d6838f0a2a00cc0459261221e349439083d5088e1c1482a8d3d03b2151a956c03328d6022c80d871b0f7a4b823e5c79906d602b41d6814909021674a3980610d3f4c5c865838f041616bc956898b16220cc401980870116349451f8721096e081c8a9869f05ba0a743e58238a8e700cc5f1946b2026022c85f871b1ffe409aa38c3d5095644d284cc56b213151be0908104a8db0d7408f8170a2af199c8ab540d861205c28d0c08b20ce48ba4adc50527f115ce2b9845b0ef51dc62a1895a890715ac03f808b0e421c6438d8505259e) (ReplayFast.packedGroup 6 0x170c64494cf18ca30746179555296252ec5e754cfaab202b4aab871b0f7a4b74a67555999120a0c1408277050a2e6c5c88b8d2ab252ec5c05559819652c45cb54bb842252ec8f05557a52e2f82aaacc89183a314461780cb0a5208445e74497892e0d0c06c86b10bda10e2aa9c32d018a1ddaaa5c6b9165d54fe1bc84169e132544576d54b12c9293619b86b088d3251c4a8846912cd06ae01c81aa92772bb449d446baa7e29342358a5a949b11bc2368a4888d711ac52641ab83ba06aa59ccf09021e35e24acc03317c523ae082928e85930ca416448e991d22ce44ae48e992b223a429e88ea92b315042a18958854b0a940da81da92db1b1435d896caaa314ec29a89f0a1e743cc9b7494d92a625342a188e68fb71f6c5814aed95da11ac2378afc95db2ba42368aec9a0f33ac65e810d1a0d3cee79d8eceaa9f3b5c76784af1d9525be35f896eaa9b254c4aa86b912ad512e032944aaa971b144b35543875e146a6c2cd851b7204446f341ab82f606aa749ce932a86359aaa4c10d02263cf2aa3c6270c521bcaaa2c5030ad124ee49d894308d224f24b0c96512c223b21d4c3a9077e0eaa3edc7db1611550e7498d61022235ba70bce171af12cf62a18a589673258c29f88ee940b281459e8b38aa830ccc16a553f91fa241423488fa837706fc0dd52ab8ca6441c890922704264aaaa9ec031226554ee01a93baa06f115c81b93f0a92712cc33393f0a4e7524c949514580a249cc8a25539a1f24a62885c02f2216318aa9bc3d9274a0fba53aca7514ef29dc3618a8084cb065413241bb8376009a25cc40f09724aca889c36322252cde0e981d11a692b5e55182df15ad282e1598644940b2cdc502853d14152cde2a18541166d54d685580270712036c21b5275850e09e40f5509b805e426a267c66f099d1d2e93a874b20f554ce0a2814b283549ee967927aa4e749cc96e553184161952a97c225014d09961558264aa5b09241558290aa0b0ca486a50ff8bfe43fc91f50f1a1e248fa85dc321063e26da5a2d50521762d14571552b80c250da842c02d210954a601d839700b601f2a83c1d103b23abaa82c6932a0d53c63609504a95f0b9ca57542b853e2c020efc1df2855325e2e18c96838f077c0e35385863e4e1241ec3e5107913f627e84d0a9db0acca7854b3808252ca913c32b29d9035606a922699132e2c64451af810a46ba993c3e1264d549e3b08236aa4b08ac53e517f807614240f3837d003e475c8bf51f380a21a942da85b1041614548f954fd87b253f2a91c56b07c2168aa28c36528a1548638d87bd28814eb638d93aca0e700040039072a36b0e5c02d81e70a1245fc8da9320a26f44dc1f64f1b805a3c6a268c17d0a5a134296ac1d125a9547e10d929aaa3b00ac930551b83d25466895883eaa2f43e41135447a356511c3935515843645c28b0c34722c1490e1f29242aa272c648ec5511961a543e22288b8aa1b18cc5864e97821e3a5a85cc69309190f7628b856b07ba168a20ad0b90c3217c420a542fa85e06aaa85c5ad06821aba881d1031db95426a488d68aa0f42eca838b458d822d12a83c6b915c12d163638b44aa0b1ae435f8ad6aa070a142fa8432aa030ac45d554ff9b7601446a7525da4ba027aa7ec4ab07d649cc88c54fb8b7216cc35285d489d7084427554f9819602e2a7bd06f211553d68a98238829b053424e514989864522a79c3d7257d133e04988f08387070c2678534a9e31bbc2ab86408a67153431f912d0bc209ec29948118c4a132c4085481a9024aeaa77d08b25020fca90dc039243601f2a76c653058d538628680410355535e01c81ab0556506c02c9422a51f101c06a80c0a35b183c32140f1a51e4eca04ec3d9250e1c9c2b7807f0116023400380010012027407780f1235a4ada943c71b011600249435449806249a41d99260a72f01841c74d8983a236225c5cb8b29c22fa2931d2930f7a49843aa924f800e1f82906c24b049e535a6c4c0452419302632185649803074c6c44b8b981230045c5828304ee14ec0f8924f24c653b4054944903a636245ad9397178551265ab8bc127cf076499c5263849a092401e8201034d493e5c38b55249e20cc9318bbf21960524a388bfca49f082c8aa8b5497174f9c6048b8b16aa51245f54b8b971602a45aa924f17ae53c461b524fa5261eec83791ab177d2e2e5c5924f17722d345c094eba5264a048d5524fa9da4d749db8bd6974f4ce45df4b8ba9da0a0c14080610452432ca1b8b8b01161c6c3de83ed25260f5464f4b8b827a0d8c141828104ee0a145dc948f17222e9c9278b8aa7cf302460093e729d653bc5c38283050202a411391fb18662f4ca78c3d9269f01149a754ef85060a0413b828516ee2d342dd910d0152089aa76c02f16a953ae5f58c0928922d529f3c03301161c743d08b5525960f2c9f354e783a2429a9aac24d049e4d52604cc01181200a40568bbf07b2539aa74c12117ed539e95983cb17f1302660480ad177d539604c8211298e42f46164c09816246e460452638066498c5f54c0998122faaa71c211181d30266048b86a9c30f1c60054df842230d2332c4b10cc9537629a85b2a9b700c49db54d987ce02e2a6bc141021153561d9941ea9a71d4c11b54d184222e42a67c81f179953363de87bb0e3641bc86354cba53600049db54c7a98e)))) (q (q (q (ReplayFast.packedGroup 6 0x2e2c35b82950f460c7c1a987950f221e4c3b7881d220e4484400923f01e6197c36a86e30b06213c4288a130fea4a94916936e81e72e2c35b80910496092418b8c4507ae2124a578bf710a621544788c0b01e64a2a424d38710a621544788a1125161bb42308a00908f180c12a818104051e8e1a3853b01220a0c1408277050a092c12489a311c625dc4ef8317109231143d183d7108d21261a3824b0a7625dc4ef8295171615ec35b84c713ae212436d89e109564de48918b049093092c12483170d6e27747668181079a0822423c24b108e21242368467259925de14a86b70daa1b8c4f089dd21e22c12460c24b0492230417094c09183092c12488e105be238a2e2c05107be086c92e44878dde1b8c4f442e58d6e092c12486e10dd61bc450a89df13a2284450082e5247e23c440c81552242121c4bb44c5849609248c784018496092417182ed139102ae04885ef05060a0413b86af0ba215ec5c58c8d192208a461782130156267c60e81ff06c2230476540ab81220a0c140821326c208a44cf89c7213a163c3b089c50d7a08d2048cb6714121314200828304ee02446448bd1194217140f88c1503b231d44d68c23191202ac61a802d1b122f524d6ccab05060a0413b824d049200f40d39355186a07f41138bd504220d8476988c1869e26e2048ca09098a1004141827703e249b40488b75190a02a45e9804507b223045a38a0724b923063fb8c3309a641ec895932a812349b45048401098a09dc14181f1012200f43fb93c909a600fc02188c116d62d6c054907b16a21fd45c7955a918307640548bbf18ee2f92048c3c904ee0a0c0f88b470bca17cc28989ef074e23044d6809122ba4d54021929f252a2dac5c792f0a52b4bbc84d933918a127be1e488c113dd49b605a84c4982b0a0c1bf82770bca19040f885f3050614d42f2828501560fec03389f1007e1442504c0b10989281e1088c32898b281c2628bbe8b7f4a1c96244c58802281c26285bf182a2f941089295190a49b4632805107be478492e872714121c6c3aa8c8926635274045526d8802281c26285bf182a2f94936929584222e2c1ec856f09d6001c000909f20d24bd2936cc85042245c460e803923713056141828104ee0a145d08b8117160f64aab83ec8b7f13145038283050209dc14285bf17422d345c094d1162d16fe2628a07080216fc5c58bd1190a55648aa45bf898a281c20085bf190a55648aa8b6a8b7f10045038c1516ea2f4c01583d90b7d30562008a0704ee0a0c0f88c1516a22fa49364c1598c600ac419872124c2315c8a19294898b02dc2624bff81164a5c0198c148b7f13ac61944c58b8a16fc5038401098a2ed46508bd117aa537c8aa44c584ee0a0c0f88bff098a2d345a8926d96b630e683d87f50ffe41bc84e9181186341cc0454b8f84222d6a262c4c51702318c390914320f62f0a262c2770bca19042628baf18c61c848a1907b186513160ec8c7718722e3c6318c930e42450c2c291c10d8e1b2461884c513fd43ae92e8237076649b43b14c77842241ec9fe823697ff315c5ff8be989a60a0c1408277050a2ddc27284e316ae2fa45b14c5789a62f4c27284e317822fa45e44bff97fe134c27284e318ae2fa45cb9155042230aa62bcb8d29c645525f4c04128412e461ea9260940f281c5b3c5bf169315ec56ecb8b17e12afe3b18755237d28262bd8b8b049a09240e481d3183a00e487581a6940f100450380af0196175435b8a0929622fa2504c5f30bca0a0c1408277050a2ffc50484d30a22144c020935522ba010c55f8ba1172249c45cd4abf957e2d6c5b3927116d52afe0ec87d094132ffc13b828303e2032c5049421005201046288b97299e2d8c930915507aa082ca958c56941309dc14181f1047e092c1248b47040a268c4d689a109ca2d5c5c68b49181e4554649820f0fa20a5416f93a2940f02bc644483b940e27e450486bf10752a962f785e5050209dc125824905ba19a41b0868915ba2a9416f8abe97a32e2c5b585bf16f12d1ea838283050209dc1428b7703a62d5a3fbc03d284110062dd85c30b824efc2008c89168e02a49988bd107b21fdcaaa4bd197b22f0c2b78c77096a2f423fbc02f253a093412483d926720fb40e487bd274a1e7c1b88c0f09a61fda998c5bb0b864efc2e0840126622d1aaadd06f25e955561f693a516b54cc6054933129cb0f245e453318b76170c64483d907da4e941e48c2aa4df0f649d283ec98ef0fcc3de9129236e2f44a9b83cd18612f461e68bd098c30f5425783ef2212123a5a3c5c317e1100620080b88f030f64275440199121674065840126620e545b18b9718a23184726864d8f02318a200cbf10a760a0c1408277047e0a1463b8b9b168e2e445a6836507a6012c078881f0ade1ef43dd926f22521d5492287a9261e132c869864d07021f9c3008401100931de5aa8c630e361ef440f8e4d18ed533e5b18b9718a2499462453bf8b76170c64494cf016202b401c81e72842134ca5990bd2aaa5564a728bcd17024efc5e454e5a9ca08445c793bf185555665e78211185d5556aaa8ba118ca2f3c6178c5100660f7c2755555aaaa30b45cd8bcd189215bc01983d90f315556141828104ee0a141e9955528d60fb45c09557a74a2e42aaacbc9185641d4895907aa99f02c4a675187a30e0fbaa67d0bd0b76) (ReplayFast.packedGroup 6 0x1abc14a8cac8803011414085ef0d5e0a0c13b82850ec61d84894906f235622d404f8ca9195a04ac1d983e3236e0ee664f935319350a96049809116a20a941a394c7016a08e45c091e90ec50a965ec809101260a042f786af050608bca63829587fa29d211fc0b7012508d62fd82a50d721d44411938c823b024461c8ca7043e3b8a014c0930122047413b8283005207c41cd81c9050208bc2f282350b96447411f8295298e0bc653d8a1714fe162c29e8a78847f0fec04942358122024c0e4802904ee0a0c0f8811d07360a541df82f1047e08d484c94010ffe2f343b38e3285e30efc141828104ee0a146548c5d09c61ff40598bb8852b328c5e985c518e100a604881c9012617bc2f28283050209dc14285590abe17342e486af052a079c0148ca9195a2dec17883610d1231141a7866907fa2b9ca788ae485e30bc41dc8bb885e300f40fe93f280530244049811d0ab2157c2b085cd0b920a541248029071e008c02181e7050217bc35781c904ee0b945a883fd08020d84178440183fa2e041dcd4c72146318a178cbd917aa17bc2f28689178a0d3c33494ad15ce1afc57242e584360f9492e40298392024c2e480910ab2157c2e6829503ce08d42b58283050208bc14280670bde1abca6381c9046e1d8c38d91290b0602d4014819722b909365dd8c6316f900a61268249035e287450f80290d72022c5dd4295850609dc05b81ea847f2f242e28c48846b2f542e28c74823b153c2a2409397e2024c0e48091050609dc5c5857b0ba2173ca3285590ac208d40f5811d272e0a5411f8b54852b15eca5e423f87922fac39b8b86823b17942fa811d052a08fc62e8bc907ae086c161c04524b904765bd8b5104360474a934295805e2e9a11fc3c5294908d65c581e7180a1adc2bd8295297a02c45c5823f046a2e045cb8b8d014248c211acb8b047e2ffc39087192286454c282943904da08d214ac03b00e64572050c3d70ad61fd43e382c30ffe1d9c837821b107a422c0508239053a0c94a5584890ef21944901426d87ae15ac161906f043620f484580a104720a743258325295612243bc9202846b2f049188bc8824b00e4a10411d9716496c5ad40f3a63a02ae26580978fce1f7c27a409397e202445c5857b0ba2025c97594e9012604946028be717ba2e1c9ad8b1c812702445c5857b0ba2024c04b92eb171615ec6028be70ad602ac2c185810cbe134c513820701621fdca5f8b54815753a45ee87f50ffe41bc8c08b1d170e02c45aa91ab01522efa04bcb8b180a2f6c5fc856b012e03cc5c3807f22ce2f9c055865f287245a43fa87ff228600248c087c3259e0234230931481e72e2c125824901e62f9c1ae80ab0626197c0fe943917ca2f843fa909d26c103ce5c5856b17f215ec2f785e505ba19bc79c868f0fea450c3e180f302222f7490692df17f903ce5c58845285a2fdc5ee409797162fe42bd85ef0bca03cc5c3811d02462f743478be70106115c337928b012e215a079c10b011a1c6c3de94f28157092c124835d062d024e05580910bde17945f88b8b0af6173c29d80f301260b7411a818104da0824092868f052a19bc5fc4295898a121c17289e884db092c12489a313420b7c17389a5090e0b9211ac2dd02162e2c2bd85ef0bca08d461294b318ba032c1368bb9024a00f43478c9b099e5132136d4c7076d08d616e810b171615ec141828107ae15ac178826d046a2e34a598b97052a032c92e822f0086267c972915c846b0b742bd85ef0bca049434784c5046a1d8c8948f390b023084195c4d30fed09b62bd826c85e32e2c04687212286454c2c1840104790a565c080cb172d09b610d82131786303c06594b31855024e0498c0504262f92049c10b171615ec141828104da0a546228c13296630ec065822f178a267c1dc809317250a5613686b705060a041ae8229049609244dc899f217626d414a831106a627143ca86030ede0952136cb8b0af60a0c140818117ce048c1148205133d03ce29d8b8b012209b407982c78ade15ac61b426d8496092446088e50dde0b9413682e705d22382136c24b0492272417888e281e714ec35b824b049203cc13689d51392238c37086ef0dd61bc44f089dd13be275c32585ff247e11b49b8426d81e614ec5c586b701220b1c3c486d50dda1ba4136832b21fe279c3708a128dab1adc32f86eb0daa1b8c2c1884d109627ac4f387f5254a48fc91690f28dd303cc04882c70f1214ec5c5857b0d6e092c12486ed0dd20a6c91f8ecd1032206c8708753134a27a418b88468ea71adc048835d0dc231143a98a15108e26ca3a9d22725564d843a982348dd31adc04889e710a21ba4508835d0dc220a43278c451426448495591250d3608d4a3187608ddb1adc37786db0dda27ac4f187830f4620a23c4c53b0d6e1e143c4881d106248fc3c186e993ce1bac37447838d6e1bbc376848713c612c4a5746e98d6e279c4778a110de252bc23689fe858f1adc12489cb11c20d7437086ef0dd61bc462289d3139e27444e688490ca60cac2fd846d058e4b6433940f38d6e02441258249068e03cc4e4831f0dd2274418b864f188a21241638783106e1e4c1a99087139e1b6c37689d3139a12ac9bc484985060a041248213045226d2374c31f0d6e1ba436a86e3139a274c4e782a106a61e443d1d12109564dba079c3470a76)) (q (ReplayFast.packedGroup 6 0x17fc362846d088e19cc454882f103a48fc29e841b114e0de445643fb8f720bdc37083fb10521ffc55d483baaa61daa414c44d0ffe22ba1fdc6490c5e1ee4184830705ee0b7419b86e106021f7c1fd87f7104f113443547f7889a222c45088b30a8217fc362846d26e218da1fdc6210f720c2417b82dd066e1b841808a8d13ae22ac55e8241036e4e1c558876b07f6554c53685ad0fed2066062931e8fff16a43fec3f70fef16442e847e7889a2ac23efc989130a113444047b9812a1644103430185520c041b041c58b6207142da47a395922c3c1718ab28f13070c01346ef8cce12d437747838b7616c23bdc34f28651de601a856f222d13ae10884eb0ade001c000909f20d24caa3b0c2111e891d4e108821b1f2117be17388f28b9b17bc2e64751896a461c8e04749a156203a39bc721252d1cce27192588e5f05240b847259c424a5a378c3d922651bbe3af91328ddb42443e183f28dd712aca9e46e996562cb43638ad28dc712ac89946d58b521bda369c71b1ffd1a261ea84af2265192e1ae91488c2341bc2b5877b0022422a0fbc1d303ed17d610890a6871718b4315838a8be72ccc59a86c715b117be2f78a390d7228da2f7c6c10d7a298a2e6ca6714761b1c53245cb805e4f022e4cabf046d171601787488abf0a1c13c81f08ab30ca489281350e861e1a2a2c45307c24a1229cc2db062d147600091c888e7129c22984728a27124410586930b69144602d839d00f9133e0e89350898b193c16441eb856206f40f54487808213fc9e1447588520e42230c04521351006108918887fb28fc39989f287f30194298838e87bb084c9a143b9a9a64d821cfc04516461c94845439b8ade3ce21c9d24f01150cae33d85f685e3020497c42c78da64a62141c2b30c810a0623690f7161509de30793ae84df0c3c8744259853e1cbc3c9826f01c9093630891f481b7036c45d41838c0e060c12c81da837f06fc82d424b87b20f5c6ae423f88a6129423a422f8ad60f943dc41258a2a195208ec24b049e4c32059c16515c1024e125824f2851024603093d880cf00ac8b4403d897e45ca01bc82718c500a601480af012500a61418281012208bc04985e504ee0a1401b823f0a76531c014803d049a32a201ec0290122024c01b823f007a0e6c03394c70a760a0c140822f0bca09dc059872918ea2e6c2e58641185a0bc410f839f189102ce04980b3007900a60488093005200dc11f803d0736019ca6382c7016615ec29d85f30bca0cac84c83bf0a223124092851702390cae3fa87ff0f8e53dc8c083dd0002022c5cd42c785060a0411782c7024a134c0598bb9187230da163c57b0a7617cc2f28513184a074c27289be80cf024c01b803d073608fc0148283050202441178bcd298e02445eb85171382286c0e98bc1024a134c2c58bd507ba48dc401403d806e08fc29d802905060a04048822f012617bc2f28277007a019c5ea8b510b960764357864117b2531c4e382f113860fe435f89bc80cf00f401b823f0a760a0c1408091045e024c2f28277050a0b1c0ec804505ca32a42e58641298e019a163c03d006e08fc29d82830502024411780930bca09dc5bd8b79043609362e5864100cf0fec178403d847e14ec0148091007a019c1268b7b17d22d34152c56b0b021fd43ff906f2302422c000808a849b076402282e51772531c8aa406797ae2d4462b8b81007f419c631403d847e14ec048857b00520a0c140822f012617cc2f28285049a1fdc01e84d30a22531ca26803f03fa010c0338393054a2d440ec89ba854b0a945bd8b5b16be0f9492d91b10fea1d84a338584854b0764875424d8a7602445a3824d054a139461292f305c90a96048857b0a7617942f98513168e531c4df424d97ae2d442b590b529c900de5df809301220a0c2f985390a8a17242a585150052093401b8125077e047465394df18460f949a18c34823b02441528bb9184a3174277811d186d0a9610d83e50ad6168c401871b22522ffc5c69231172d093604980910a8a17242a58515005209345bd8b7904360f942b585a30656200c5a691290fee0f245ab923116c5093614085ef0122024c2a285cd0d5e1724014828304ee0a141528ca9195a09345dc8c630e3241bc3909143298e0b1c88088b5236e0f8c09583b8849b15142e68cad05021724142828304ee32a42f786af0a96153412587f7079252e461292ef18ba13bc55289d90e960ff441d423f8052024c0488283050209dc142823f049a17342e58ca317a62ddc650821b07ca46ac022925d0e4e1cac5a3871b2252454c11c8c63175e1fdc01e84d3186651342c291b103fa0b8c621424d81260fec12642a5808a086c172840104720744152432b877e2d8c10f8b5a854b46ac393872b0e3644a42828c63054a02d45c642a5854a15ac41e832b1776467c3fb432b8d7a50e2152ccab176a0d3c01e8ed303fa5132126c2810bde0244357823f050608bc0498277050a09346518bd316ee329410d91ab0e56454c11c83fd14ed093612682a4852b08e435e883c849b024c2e48281012200a4141822f298e09345bd8b7d16f22d6c125824924b61fd43b092b104722dc41a3834f16be049c28e8316849b172414085ef01221abc2008239046e0d1c0e8829523561c9c38d912907fa29d46558c2903d20cac126429584720d1c14085ef0122) (ReplayFast.packedGroup 6 0x111c577844108fa18540e34265888e4e3c5778b07034609a2121c30d04c909060ca9332843b113445e41c78832101457b41bf84622adc8f58a8083731c8c04641b58e724dea09ac73d0f0d045e90a83908187232c22140959e0635bc67084351dd5006e2b087b902b602541ac801b082a0cdc31480290659006e37080b7003616442ea401b81621ee405b801b022e06d40ad816f02d20cdc370830105ba0c241ac80c306b20c2419b86e10b2218a401480590ba20fec09a8291038e081209ac1350d564124120920e826b18a435894610bed030e29d80690c52178c2fc85df0d621abc240859d0b5216ec85e849b27ea45b40618135037206fc226887f048622920dfcaab048626020dcc029270615749694135826a0a6487d413585ee0c1c19381bf03720a6c14b832901de087409a85d72a861d02194c887270621ea183c87d0486227a17bc8cf110a090e327821d81de15620dfc327048618940dc87770651006e08b83370dc20c043dc8307061206d40ad835902de090c0b48629005208742d485ad012a06fc2f185f90bbe1ac424d82f7065a0dec43c886710e60fdc1938625037202e42c894fb0a76006c85e887722da0a6c36280c3104d0dee01486290b5a0cb404a837b07a210561fb80b887a316b42d480b70b2253ea1bdc2990b5a16a42ce853b003611344b1891111ba18940dc88190fde112440589490c322572196d21f014d006e2e185bb012a16b430785570aba11fc1e8837d2642006ca1b80b885ef16b42d4859d11ae21a4484891d03720fdc312859129f614ec17b8819089a1fbc490880b0aae246a17bc2a7054624849c188e0837f0cdc37083010f720c1c0da815b043a02542d685a90b3a045c0b481bf0b220fdc2ea853b05ee235c4348909123a0cb415382a31242449c470432d8c4a06e440c87ef1016246c22694ed12410bde37085d50b5205a43dc830705ee21cc22689630aba24fa17bc7b9060e0c2419686e10baa29342f685ad0b3a056c0da816905ba317c29d824305ee219c430832703720dec14d829710ee449c431437b8c4a09543b587e50eee147c06180cd06fe10e443742f78a760a6412a876b0fca113417b81b90a82202c46e94ed11b50bde488855d121506fe0ad821d012a16b42d4816f0c5200a4355849b037e10142fb8591040a00a427d944329f613fc1e08414837f056c0b7821d09361aac2d685a9066e1b8418087b905ee0c1c184810506b218a4014847f251e16441bd85c3012a0f441fd85f708560a44102804102f606fc91a43fb89f608121bdc3f729f50cb630386030bfe257ca76896a843b1b843fe4117866e1b8418087b905ba0c1c18481b502b605bc0b4811710e223644aa89190ac2087448643298ed64e22120c5ed0bbe430c1e2841a843b0a6419480c5048609043b590e1220e1cfc2a09505129e16a435985330902254c09c8621043a1c02120c299270d045e0b781b50f720c2416e83370dc20c04120832d022e0dec54e8b1f0532180c9be84c4822f06d419680ef0dc21ee416e82f7060e0c240ad810502de05a446684c50f0e1cf42c88ea1022e199c74f437b836a0cb407786e10f720bdc183830902b604140b7837b1d423a6c1fb80950b220f4474f83750cce2bf21bdc0ef078202541e28e991ac2349474a432d84820cdc37083010f720b7418481b502b605bc1218169110625fc4cc898f05324e1c3b587e50ac225ec193832d078202542c883c5040a17442ea859d0b5214ec4ca862503721ddc40580c91326141c4c8432d882e430c357859d0b520f1c1fb837b132a17544c981b90a76202a120c3370dc20c043dc82dd05ee0c1c18481b502b604141ac816f02d21a4c1a3840b08fe0904441897f13320a64304864f08de4e1c3b590e10e16441c4188675065a15844bd432d97f6090c314802904160c9c86a91cb2832383c061921d014d090612180ef048223342378e9a84833a6c7508bdf08de2a8c36782990c12210412b87670ed608f43f58238836b056c3dc830905ee0b7419b86e1060206d419683fb15222624561824105324e1c3b5856114e615043ff8ac08ac31b842d687fc8a8318943fb43fb865a0cdc37087b905ee0c040b783fb0a8217e42ef860f0c1a542c357859d0ac217645468449151517660b787b905ee0b742ec86430c8e1dac3f2880b037229b42248a6a8c8f0a6412b46438dc214ec46545d9853209043128a6f04ae06e441d45618c1e261422489828a831b84159864287f70acc37083370c86177c30786af0b522aec2248ab8865b1ee417b8169036a22c432388a6836b0cdc37081690f720c2418382f705ba0c041fd950b0d5e16742d4816f036a228443588b3113a22bc455829b0d8a06e44538561111619242a08672836b0b7415381b50ac21f9a0dac6210fbe27244be8913152629a45478a8d018a17ec0da832d0a82192436285d9104f492c31b47df8bfe090431082570ed61f7c4ed8971136e1fde0dc95528fbf17fc12b876b048218843ef898714e21fae0da95528fbf17fc12b876b0482188431787df036e554c2268a6c8ce7175c91f87eb0a350fee3dc82f7066e1b8418083fb05360a9c45043fb82de0fea324c44d0fee22ba1fdc7b905ee0c1c18483370dc20c041fd86491562158603c8561260207fc877464985ba20a441386490bbe17b422688a11166))) (q (q (ReplayFast.packedGroup 6 0xf4c89980311d6910961d083c70b82229c1dec205147d098e45382631b7e36541e3851f1bd1098e45382631156229c9d487bb20de478421283bd1b89109645383c71b59104625a83ef0f7a1d44132813589a604d2131c8a724de36ac1e983ed0f761ea4960862525fe1f0c3eb87bd2252014494d821911c616742589119084a239433382650ea246dc208843d0ada098c36688390d4123961e983ed0f761ea488c906f248e04ac45388e51b8245ac6e448e587a60fb43dd87a909624bfc960851500a24a6c105926f114e0e846d885c10b6e2be436e816b2a21238e1f388a711c3026405c48dd87a606e246dc8a719612366453939b1b1d235e395821129e922d6028926f2a3e3b12458d4fd1d81229e1e688b5114e22c245ac0a9114e383c9378ebf114f02c41e788a707923b8ca228ce6914f0f2405488a7116a49bca228cd8919f084476248cd81963322460d4b71d8521ae1e9886a917b02b470a48bb815a381245ac3cf1dc622ce9378eb89027204c96f481b9036383a458c3cf1e0922be9378f88915b1ab40a584a0812f025c40f48aba7521eec83788aa8e170f1c103870a915747846d54463a3c2369a04bc36507a61ef4922856f225241ec869866d08c61eec3d487bd0f3e1d549d992cb012d22a69378fae914f3824a228cc8914322846fe48a584223682450c3c71b8d227e9228eb8913b0f2c75847c587a61f12431c3d310c5222e9a28f1a910f04ac5de488587e61ef43aa93611b59220e7ac80cb1c6122067c780cb1c8921fe71a80cb1eb511563de8755225205d42b7907b21a6504492292b7010613742768663041e1154910487d8426490243dc5790f6121e600e925490ef1a4c24e48738eaa4d846d040838106497a438ce21011921be258953c90d701449a644678eaa44a48699287248a490495b8467041e06d2434c1ff258d219e0e185b890c700d49e04861896254da1dec5bb0779215e3de87bb0eaa41bc3f0800f2115204e40987ba90ab138ca2a83ec8e7b16f439e439ba9460e6a15fd2452589005600a82be83ef00d40fb47c5a6c21f141f64523aa721e0a27cc4f90a45214e315905090a30b8c95b40978996025c987484f8cd2434a37fc34f04791106089896887730a7c9d1417d82fa06ba123c21303a20ee2122c245048e1bfa116c3410b5e08b209ac40b264104665658ac708822b12077c0ef023204d4164484d8aa64472425c3d32609212696884cd29111b5636a86fc908f2954529853f13552116105936507d921061ae86fc9077059c18b482fa94236fa414d3d10ca9209e1e9882b25cd0a0617782808a3b0fb428e84da904706f42d9481ba4de3afa40cc07903e1202e02882a119f5200622b91b28fff3b2c89a8d668ffb086c01992048fef01d49a347eb86e642cc9fd47e78cae182c8ef47e58bfa14f431b47238436084c71f429784fa0a340f84183852e060a142c2850e451f7e02d838c8dcf1adc37347b580660dc23c3c2b9219d077e11181de8ecf01949af43fb8c160fea3a9c24929ad1cf61ef91f28e73021474046df8b821b7a391c27d24151c2e1d0917e8dcf0f9c82446e180624d722b9c3e10ae51b161b29252883b186420e46b386660aa417a83608d5f175c75c468f9dc63ae476d95371c1119d62b7914e8ce70cd4a2f464f82d201f2324c335044d190e8818d688c433b2ca538f2686530ca43a982131c75184e7c482111ca518365c58c508c0f056c053460384f642ba2ffd38b215117ee01985d9842248122ebc3df09d51586898808c8ab318ac145828f0c5245da2a0c3bd0f750e7e9378db0834307641cf418f831e068401340e5818a0392299c05b28d114bea9b8da68a3f52ec6d342df924a0b7c176892a84e305ac138433d91e6522c47b427184e2052c24e849b067a4a3c0b0810484e30f1c39a824f004203a401d80b720da147c0b0815902d2126c06a928f080e0e3c1fc852b020a14bc2e7865b21ae1abc138837d26d6185437e427184e2184c37e451f82b21272283c5e32931131608f847d82820412237c02f279d11b641f92812525111e12780bf265104ee09d93fe886b042c9098e928837071426685b0882b18ac313948887f71b9c14143d1a8fe3b6a1d7c40f15d50dee2588af886531d4c72d430982520c1e749894085ef0a1c29a90f885430f8c22991b285330b9410d8001214909c630684f90c8909a61ca91bc84cb44a43e784b50cce35148db42558ede207431b84e504a9098e26583af0f6a09c440540a1814250e2121c6590d1d08768688449089a292a0f6c0572845071e224910e837f15bc2e4407b959a01ec54d821d148a071c16e81bf162a0bbc1718945156e44ec13185df13ee08c49158a80837f27d4121894513ee0b840df41c7948a01ec54d821d16262bfc0e3830d23ae07b20e3ca45162601ec54d81c7103620045668aff0d962c5437b85fb1dae0be41858ab7128a11b49c8421da2de2bfa0e3caff043a2b3457f86cb038e27dc1328a44838f11040e38af680f72c4c57f807b03db111c57741c780ea03aa03dcb13159a2bfc22688bd0d960a642208af7247e071c2ff82a100f643843c9826880f714ec12a818103a627dc15a81ed00f509a6566844d117a071c36582a104d10a665898acd15fe113445e81c70d960a8441190e704d32c040ac898c838f0bac1768945162a) (ReplayFast.packedGroup 6 0x3ae21c9c71b0eaa0e4a31ac63508da0f1c46046bb8a12079c8c8870a8c6b11b41e388bc8aff237400d446d88b611b4a5b8eb888db116c231c0ad1c11116ea35801a87e349bc6d74383a4de36a21a6c2bf1ac9073e8f08da8823316f42d840f18cda13842bf4097810a116c43d409583fe1b6a041d26f1b41006e2368083012a006c40f87bb0f520d349cc8382812b0f1400dc8a70036025c04a8862812f006c453811907a653f404a8de91bca1cf46f6846307e1025600d93a90f7641bc00d88a7009747846b2401b914e006c08c83d30106012c90080951aaa36fc6f293b507e2468c6f64095914e51146b44083914e212c658401b8106025445380f11ade14ec08c859d0036060445380971ac903c645383c71ae90256453837f010601a404a801b078e073c08c859d0302229c3e288a707ce0f1c40f87c322a603c428a811903b21eb46b891db29f5020e041846d914e52dc6b240839106229c08c863507a60d941f687bd225211b40568d4d010a15bc9ee91b701061aec6ab446d87da1ef42368cae9107229c1e38327864e356a439c4a71ee121ae0568d4c90c749bc6d344638f7641bc23147c5812e36aa236ccb5225202142b7846d0d9b46dc8d18cc68c6b35540568cbc869b229c1a6446d997a4b0c65f434da76a353a167c11f059e0412193c0ad1985046608c832708da0d321c1c8a707a61eec9da87a90706370228dc01d26050c9e4538d77064e18d445383d3103e1f0c3dd85050f524ad4210851b029235942ba82130b4a1a4c25046358f5a0c9a2e4c575280d0c9e05688da8037006c19386cc8037006c84185c88c6318d431881b08b9317243e28327114e212e0568d468f8b0c9c46d4731846e082c44380a68e2b02b46a745c9864e006c45381d310d635921c0c5c91b410c9e00d832700564cda193c32728b20f4c9f283c71d490c9e00d8327228a014429d83e7296e2bc4425820b0a2a53f438a94fb07011c56a2c8eb2864f0c9ca2c83d306ca207c3de871b0e2a022c0dc80070226119c67a80ad1c690c9e19394b70e290e06a2c8f4a864f0c9ca2c8eab0af62272193c71528b20f4c40f926103721ef400391290eaa0e047bd90d3256e4a1c92082e9064e06d21c0d45907a6006c4539261103e1eec3d48001070210849008731040a14ec1f3837f0f8a035c2ea8a3f078a0e8a3e2c3c511051cc64538205003614ec1f385cf28b2006c29d83d307ce0dfc40f9261147e1ef40038001075601e43aa87e1109626bc7c0853f24e11c56a2c8ea28db716f460146c5868654ba35dcd5f278e352228dc8a71ae110968368730869b229c6a3401b8d76006c3664245884a366210cd2b31bc9073e4538d748037073c00d86bb0e29073e00d881f0f761ea483787c322a60f4c01a84db0816218c26f86db253a1aec45383650d8a02040289075248e4b0497f8245042a0864312851b019a1fbc3bf81cf047a0d441a683cb1da64bb46ff46c580361aec1f388a7253a0f2c3624715806a0f4c26d88a729211b6e35d87c5114e3592362c0cb1ab51aeea35801a88ab02b472c40538cee1bd200dc01b28b2006c0298eb325261ef438d875507263a8a140c56b00fe0f4c028883f0436546c393872b267e533438d91290d8a454c1f7808d2872194411c829d0d76180414042638cde52d48b3401b80a6229c366801b04c6371c36d8455114e012c471920108423a346e046db914e0dfc6a794ff2a3d098e1e2801a8233229c6bb401b8d9a014c00d88a71b8e4e6c65b80ad114e353c41f88730e4d006e3668053114e006c6f588a727364a4c65e87bb20de20fc0568d548037229c1e984b107d61ef43dd87bf0eaa41bc89790850036228441f936102320f1c6ad401b87a612c41f587bf225e42143dd906f114e006c6fc8cc1107e02b46ac401b87a612c41f587bf225e42143dd906f0f7a1d54453801b107e4d846a68119815a32d200dc4b1114e0f4c66283a10822006c0568d5c8037229c7008cc507a60fac3dd87a920de0144a7e809f248e4bfc6f9812b0842130c24f8af9147a1b6c00d8443023201d411889ec80a7014c1319459015a499466b426380a6098c38a47518062498238ad4591c05014e13188a700a6353c46c8455815a32da029c8a700a6356475787151bce11546f78e8d015a10844718cc088ab229c21388e308a91c5645383d309620fac3df912f210a11560568cc080a70f140294383a89e3a32029c053015a229c36684550b7632c41e981d1210a1c5438791530f520e0c28a91db0b65115645383d306ca1d449cd8cbd169e2d2c22a8cb480a7229c02988e5878a3552471c3d3210a473495a4053914e2dfc5c18d4b07a612c41f587bf225e421465783c70742356c2088d5f0b822be451f84c302d605740b782091aae22e44c58ac905ba4804062829f16020c8c02990789157108485c4827805644ca3a8c8a72736330a22ac3ed07361152131c263104e53f4a2c87511d59209e13188a7078a52dc6d04751897e209a366c8a71ac510969378d8c84c71094131805101320f4c3668f57252e1c648378613013d1b361e386cd29b63dea366d45907a615062758f48884b098c21286a11d5d109613188e3084a1b343508f5b275216ec2a046cd87a613aca2c8f44884b0f1c2128eb10d434eb494b451f806212d4378442587a60e8420884250962)) (q (ReplayFast.packedGroup 6 0x3614aa48f25021e3f2a446c88d1d9524861488911875a0fe2411c297104607c2455c3571756517a3f7ced70fde22aa1a1c33f0d5a1fb219fc343067e16d246bd2d723160d7c8b18823a0ca208a3f7c8d70fde37b246bc113021a3cfa460c6fd1dae12bc37448ab85be248448a8923270a244a450cfdb1fba19ac2548a5a911b509446b8dd8910f37644508dda8bdf24142f788f4900f1a9426186fa8fef0eb44a046c1965e2cac3608ad28fdf04446c5477191da1dc44b247ed8b620e1c2504751875a0e32398ce1711f11c5e38b8af51dcd1c5e6fa8dc91bda11bc66345218e2e14846f28af51fcd1c965128a5b05da28ca38bc4af094e3fb457a8dec8a4312d47884519a426166a27bd3d3242a0e32278c02f17c513a645f937505a900d61e7803489bf052c356849e80cb01942e244918922278a26cc5ab012112e61a78c5a851b17141468433289503161a19298806b031401a8ea888db51ec7654233857a1312062c0350afe3ba401a846d097232ec06288c11aa506c68c188071e35031606283c7006a12e46de8b9f174611b465d852723f6082c03083cb072236946ec842103a2460c20781750f4a1e743d3908f22a6424438b84f109be46fc0fa83bb0af2074478d823300de00340238049053e0c7c20181b089730f1c01a83cb110e3bda248ca010d7a280a062c3c701890866105932483ab01848f640c5818a00d476d41c78e3a44bc59140c5806a11b40628ddd09d232ea062d2071df600d61e5846d006a335c01a8eab006a358c038c02b0962332a01ac46d122200d40628071038e1d4469941c7838e00c48b893b7041654ac66741c7838e34cc1e394711a19071e69a85270f060f1c68686a5262e34ea09cc3d523aa0faa038c0710ea200d2038c03500e201148f74071806a0314236857f0b3a071c03880b9006a04e4488407183aa325464c929722e21c9403891ef0e42324c007804700921c1414f83210e8e1dfc26c87ef089a14842a341c788da244401a80c5038e12e427b952b0416318c39091530e4a128c10c8491105a453227bd043105a3f9a25cc3c71ca5071e01a81c70e49124659b90a6843300c42de86a5023205342938f3d166e3ebc07d82331f960d1c34086f8838f071c03841eba3a2343a09cc9712a5503162588725006b35bc0628453094e0f5401a891112ee018496f87bb0f6e35cc29384910f05031625883c712be07444888977006a15ec5c5895f08da00b49f68061013215fc2ce873123f616ec293820b044608943c18391043205248d182850d561254214922909ee07ac4b989fb0aca27e415982b90996278c4468519064603143f68743027107ae3fb81eb056e05c408584b91b921ba42cc8a56843300b46d48dc10432460c1d9943e8e632f8c6e14035878e00d2248c8ab07210e06210848c806b257c01a92df0f761edc3e19153005a252422984a707aa11b429d891112ee07bc0ea80610e6216f46e491db00c2432c992812b02b6163424889e30d7a280201ac9771222257c0ea8035078e3704a95820b29aa0e024bbc46d0171144e1ec906f0f6e144c971495f88da32c2488c9110afe3baa488c91112bd25c6105917092d30f6495f927925a9258e0878f1e92bf15fc6b5446d815a11b24aecddd0c66378a01ac03517c5253e006907092934f348e7493f84225332236c0b108d924761ec8e028ec340ac81e87d3206517d60e985f488db1d8448e893f217a11b475490bd240e3bea236c46d1b2517d62fa8f86927f0f1c3b08eda8ea30f543a84761879624741e3893f0ec242f44a7894923a2253e72989111c511d8649f93bd0ec12516a2582908ec324fc1e383d9128a1a849d487612999252671792071cf525163a88f56927f0f1c48e90bd1ad2351c6b1803512364eec6f3491d87962472495d3b71c5524967278fd31ea645c41088f84923b15fc1e3891d1f9a15fc6e591d1200524762bf83c7123a2494019857f23a24edc73049259c9e3d4c3508fce923b35446dd8dcd2a76364248dc3d9226d246626685b69223548494b490b87aa0f64731490983fe02542de868108360c7418a86a327a9212e4258cc081a7034c14848f180b202f401348ef86ba1322471c5bd0d02192a46ec1ff27ad236e93b859a847f08fc69348d980623aa246bc1111b0123069ca8da49177043474c457f879615fa45ace710c6639da458c10f206d229e0a591508aff006c77b857f003647441e38eda8aff0f3c2bf48a18952378a44ec8bf0b69221e8e88eda910723e40b28a3090f70c44a06484baa0e074c65946d78cae1b5c345481f8dae4a62025c7af0e5a012a3e2c8d726551716a8b85b289d313a40ea85c48e7b541c39e8d2a88db11b46ee47ad835a070c502473daa0e074c678470b9ae635a46b28c011ac515fe00d8d6c88db30046d24281850e133487c401b8036499423682810afd18d60878cd485030a0400d83d306ca207c3de846719b111b61408ce7078e116c00d83d32a3a0a0466d41b585d206d2140c46d0e7a0f142bf863500360f4c38584eb1d7e0f4c00d8635050213ac1d0810f08223b144588e91278e3b1a385c70b0afd1cf640f8635003615fc38587bb299a1ea410592c10a2a006c1e984eb0af60f9c45a94fb11611c2e40f801b0c6a0f4c1b287bd1176119e38d808b000e1d5489490d3256e0ba423346db89d6) (ReplayFast.packedGroup 6 0x21b4497893484830b4c16f85bd113a0b4c12682df0b7a024c24c824100f24cec2d485cd0e61213649c89370d7224d2398c7311dad1266169824d05be16f4049805b006a00e403e8499109a05c448685f302824122426c03502ba040c2c891f689333b5c78a8e1711d216a41c3884d129a1264824484d8992057425042d385be16f4049805b006a23d474982d302de056c4268079215243941c6928f20b612742f7954f1279213601a876105bd127e8248387093d0b4e47a8e93012600d416f85bd0052016c4c788eb03c601e40ee933b071a16ac2d4928f05a605c44c8941b068a0b642ef884d1262416c2e649319dae416c19e42d382ba0b4c27b891302963b5caa7893092473b2c76b84b707e61ef438d808d1acd23d6049803505be00a402d898f11d6078c03c81dd122a23d248fc4b5095e379448bce79277a3f9a173c2e7156a2a241748a98922b04fc27b48f580721644a3e81ae91d700d43b0c591003d0b7e049805b006a00e41e3859b22ba0b7c0568761025205940a98167114623ac126819500fa23d4374904909360e1c5028985096640aa47ac4171e2a2fd450248eb825202ec02d898f0a3601e4a0d838d11af454485548a3a2fa042445f84e90b6a0b44113476185be00d42cd809300b600e41e38761049a25f40ca807d11463a4c3b88f151e122bb40b78987069e24ca451c24d017e1ffc44ec15b0d6604123ffd3350ffe05c408284c9117e1fb23ffc41702ba05045114761812602b401a859b0072016c8ae84d90ffe00d4049803900b6457405684d91d260f1c03e851b22fa105c2e283870e9321d44a3843f1295136602d898f00724cd4083851b28360cfc4bf8104820f040c083917d220a22721f5c33f28150b7e01a80930072016c8ae898f07d604a40b2815302ce1bf437c824d0d4e22fc35190db02760b7a1f5c0350b36024c01c805b22ba0fac1ab816f02b60d7c8b584d9049a25f49b6874889b3056c056805b09b21d843ffd05b00f24a3c1c6476180b600e403e851b22fa109226cd3350206235c28d43eb806a166c049805b015a45241f5824d12fa065437a86fd0d4e22fc0ae810521563a4ca258227126623b4118890e87d7024c8a480350072016c8ae83c709b23a4c31f89131d963b3c25583ea8c7f22fc9ba90c487d73b2c76783d507d61ef438d808d0ffe36ca26cd14900b6263c99a84d90df21a9c45f941b0a36041a26cd33502ba041408190ab09d2146ca2582d103c6179a16fd41b0a35024e1e380b9012616f403082df0c7e254c26c463f8552056c5d590ca89b3093405c809304be15ec0b8813d1d260b4c2c88307920a23d4481938511ed0b7e05c809300c2254c05c809304be16f416f815b09b2432a16fc171029204f474982d31226553c2c888fc84bf018499280fb8b564e5c1e383ac812700d405c93ed00c213f42cd83c701260924126818f032a03ec16f8307025205943d980bb01fe02fc105922904be17dc32e94350b5e281478a86e92a9e264c3b04307849a05347848e93027a4fac359817085bf093437e86f302ca056c45f88eb0ea103ee030816702de057499280fb029a2d1445f85af020a4a3c1c8414d9dae385c3b88f1481f7018499289770de9024e2cd83c70172018401a84fd060e03ec094816502a6059c3d9809305be072482d8f0b01fe02fc0a6897716890536105812902164fb404885af029a19742fb8f010c3e102c11b90a113290b7e030952f02520f1c01a851b0212436c45f85df0b6218fc16f47efaa9e2cb2338d54f15a619c45974449953e228c2248aa085bf2d143a8838725a23c5207dc307078e00d405c87ef05be056c85890cb0a36082c5d5810305663a4c3b88f0901f50b7e05c8171029204f474982d305be553c4a842df85be247a3f7c307078e166c01a80b900c215ec0b7815d264a54bc48a905b1e16245c862928f0fde0e442d78b44922f0f1c9f588bf168a3b5c70b83ad128651dc49649158a36040c48a4307806a02e40308c81060e04a40b2815302ce1ecc37e83b51e16146c08443078172468c64083c70b3600d40308307122e416c14b8197049e25ec46b913d0df9245e01a80b9078e32048d183071246056c28d81031d2643141d689a105cf250c49382e7122d26861d68ecb1d9e12ac49e4923817205c409e89159d261fda183c0b902ba0eb498490ab02060c1a489c2df1226248c1718914933f02e40ac940a933326ac59e8a52931b296c52c86c71465255e4eb89e313fe4e145004955817201844a9c4d90f65243602d898c846b239c4aa895312ae253411a890c931b16a483e839092df4124176496d8be626324b5d54d12da25bc4b54995811a37d42398dec932712bc25a8d411bca45548214991a3a613222f9c5f329e22cc435e8ad4931f18b49f0498d8e4a3b5a4c4d3ed0ab1226644c8a5d088a293a4c3cecb1f8234946dc405380a6479437a4985896e12c482749838f463b2c7678ed7095e2be2212c05b25ae17141c3842485db0bb456b8abc85db260c17682e71559260e54682e3152926067658ecf07aa11cc0dc8db692ff0b44274497d831e166a45bcafb15d2112c45b497b84f605ec41181ac81f703ec76b49778b5e024207dcf431f76350c7fd8dfb005e03ea4b9c1c5044e16d24b8c8c11d951d866ee87611fbd23064608ece92bf1bf435191e49293))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3c42047c71b011e35e2060c3c7006a014c0ff92d70b360304124825b0326069408382f5060619cc90a80270ea24a3c0ad8104820f00d402981ff0b3603040d2819304b6092426992d7078e0f3c083815f02db1a8c3539329242a009c05e84071289057e029803503fe0f3c1e3859b09a6030412d810721be203418c810b0992134c19e90490dd1041e96b81c50b6a041c15786f4820f09244068b45020e042c59c83191e020ce414893350c863a6c677846f1e81054619e813b96723a82060c03500a607fc2cd84d3078e0f3c5a480c103e6157c411831d062a0adc085810721be059c37e41078dea041a060c03500a607fc11a8b49078e03041aa835906ba04ec86f938a82774b5c0e282910276057c0b6899082770eb48248af88183014c01a81ff063a047c18a80c120c6059c37c40c180a600d41e783c70181041e5a2833c818307fc18e816703fe0c74085859b09a641247f286e90679014e1e7805281274bec76b954f1319014e049858900a600d4049850b141600d4049813b0a16014c876867302d202b40ad80c11d2605bc0b281070b2e164c0a685ef1e123b5a083c035012604ec029867302d2142c87680ad02b60d7c08381dd10322d2424c410780b600e403e91b90b2e4cbc11a8424818300e48dc8597093201e40a840538276024c0838589006a067402d80390c3601f4a9f850b04ce09f4126898f00a604a40b392230b2602fc22380ff286a288a029c035033a016c01c861b00fa142c133827904fa068c1268249131e15ec911805305a23a4c06085ed0d161da418342d1806a143405f87fe80a700d413c827d09fa15ec0298e93018217b43b48593060d014e05f84470d46014a083c0930b1204ec02d898f006a024c285810702c2231403a807702d605641fc838d05a2165c5a482350b2641b408191510c7e1122168c8070df6540c353906c820f04ec056805b006a00e404981070252054c0b391b90b2e054403c819f071a235c24c4151846a228a083c0350a1a105c02d898f0b2e2d2408381e300f2067c99d838d0932101c0a8928f26520b440824107806a4cbc02d803900fa08d42e28387020e3a4c3a4449980b6263c01c807d071a063406d941a889325bc4b841a794423b2a09dc0930b12069c0b2813a883b10b406e433d8e2e3c020a6c8bf12e504ee24f81a702164b5c01a80930a1a134c05c816700c21ecc11181290b2604ec1269223029a03fc223943512e20cf478086e911422bd4443433d8a421ba438b413b812602e40d3859307d6059c0a9849f02761c9497d88bf076a1274824413b812602e401a84fd25ae2d2428581a70252164c1f580610f6605840b38153093e042c2bd8ecb027622fc27483b5093a17b424c8981083a190422487ef05261824338413b821204ec2238235245250d415b88c0846b0074a0741f38abe0ac441141a7806a024c24f80b9034e3a4c28687f6834f142c09e93eb0b264cd408188bf03e6007401281a7049a43b45a286f5046a24020d3c1a7056e0ac45a286f5046a0cf476b449f8b2e024a24cced72a9e1fbcaa58b2a849f1e2c76542418b1e4a0a11ace171dad07ce274865b05a207142f3415582060414359851a82a30cfc0f9414d8dfa1bcc0aa88bf02124ffc127916281f70fe427b40938126053407d805b00ee0e340b5933b0b5200d403a815901d21d8413385e3093a17a207dc0b902b203ec865414d8126054403a8035029a058424f8e9300ee25020a8c14d0126058405c899f0469053696b8151012600d40a6803900b601dc8dc83f9071a05ac0b4815920da45442f485ed09d2260a0a6c3c702a2024c0b080b902d605648658223216e417c1d6814d25a212647844151812600d40b481510cfa44ec120807505bd09060a88035017205648658223216e0b7a0a8c5bd25ae00d4120803900b646e403b83f9071a03440b58150848302e40b5815900c2432c37c86fd0b5e1e1c1c841518df21bf435391848127024c2c681510252054c049803509b200e405682410b32078c9ed81af004a228a120c035025209049ed859904f247dc46d44d9a5ae05440a98129012600d405c81d507d6088c3cd84d9052e54b42cc88db003a208226cc0350b3247dc084424185be00d20a8c0930b1a0544049824100f202b426c451991560d8226cc0350072078c9ed89411d2646e426c44998eea35ca0a8c0930b1a024c0a8937f02a2024c120849927b643a413d82790cae14642da4499806a09041e3805b007201f4049849f1d261dc40a88f15082e06b40bd80ad0b8a0e1c40784a302de261c1a7849882a300d40498241093e19f4398824d27b643d413d8279015a201c0a8822702e21b5c2da4731806a0b7c0494519815a089a24fc59923ee146216fc599003d090604980b907d608d63cd93eb1d260f1c3fb4093806a024c02d898f05be16f411a812902ca054c0b3824103c601e499d85ab0b52164424e849f225a0b4a24fc03903161d4c01380ff06890b4e824896c848300d4120824d0ec1090609485bd006a16448fb8109117e127482485f313323c5211ac2df0b7a024c02d8035007201a40c082d3049a0904749886d00fa1cc40b7815b05520d845d583370b72127c11a486d80b600e40c58079071a4a3c01347319d2616f42c8873110da0d3c47b486d9e2a23fc481854311bd1cc674989228933) (ReplayFast.packedGroup 6 0x4fac8e181511276058c256900e81d3014c140841b0d6217b486f857f006a143408b83a709a605143d180e88297059c22141458632470c0b081670862203a08bc589079e165c01a850b05062034029850d09a615fc20d90df022e0c54074413b81b610e208bc80d05064bea074cecb1b6a3f147678fbf011f00cc9e74053806a15ec029808f15ba149c3c186570b7643e496b850309fa03a414286a5035215948fc860b260e11d42fb40e98b76149c87c878325ae140c8fd84fd2532207c16386d9282a257c0f281a9085a045a047c0530b7600d41e783c70af621a41e5808f171618345d0846d18f5023e02985bb006a140c293878321f24b5c1e790bd09fa023c14286a50d5606a42b291f9260e0e44214863b03be02e2047c0530b7600d428192c70a4e1e0c87c92d7079e42f427e808f0d4602e4069c52700c2077c1c890ab20b6159431e8639052210b42fb408f8a4e43e435885ed0bbe0a3429390f900c2077c1c88a29215609f482d8c0880a70f2c01a808f0072014c0ff80d327e6025402d898f078e13f409d841705ea03a40cd81450d5a052c0d285f7085212820d2c67b059a50d20a2c03903fe4fcc0d5805b131e41b41488145085e474c1c6807923ed06768368819082e22da09dc03500a6034c04a84c90275066e13086850c3d04ee01a805301a60254824808f006a014c0ff813b00f228f209dc035011e00e402d898f00a607fc06993f3035602541e3801f101a1324824841702760d54836816d8e9e225a09dc03501a6014c0ff91f711ba023c01c93f30356016c4c7813b023e099a09dc03501a6014c04a9049099207fc09d858d14ad04ee01a808f078e034c0298039082e025482484c903fe007c406826123ee016c4c793f309fa15ec2cd816d2092132440680b10b9a04ec52988fd05f6255c32e85f70812058402d807d070e3c5429f8543165105b62d4898d108e3c520abc05b131e0fe4836807c81a700d4047805b0072014c2c4859322ba055c069850b03fe13f44718fe501d205bc0b6819d02ce0c720b6c05b131e00e40b3816b02ba0c7418c807d0fda488c86b8343092a02f44a240e983c6096c1ac80e90575034e0478157006a014c01c805b22ba263c47188a703763f9435593290852512c24d906d01a60514a0d829106b20aea0abc05302ae23bc01a850b02da014c322858902ae0f1c1ae904902d2058a0b6c33902ad058e20b8b2b1636112c4644157806a023c01c805b22ba164c2c4850b131e0f1c0ab864502c6132437a816d0d461a9c20b802502f64ca490b829082c700d4285815700a619142c485930dfa41240ff8a5682af164c01a805303fe096c18e8167006a014c2c981ff04b60c7418a82790b12055c37c865b27a9055e01a808f00a6096c0f1858920923f9415d807715f1023e01a805302ae058c168808e82c7058c047c03509fa014c0ff8157079e2d2404781a5033607c412f80b883e34b5c2cd86850655066e0ff8429289607c40cd4163806a014c12d816301be059c0d2416382ae00d402981ff04b6008c13f8b49078e023c27e859b0d0a19ec2fb84290ea1055e01a850d034a023c2c4859316924b5c0ab86730672058c183433986b2014a0abc58925ae00d45a485930a1a0694047815702c60c0c183d2150ea10c0e19f86ad0941058e96b80350a1a125421483030b6a4ca419c943482af014c2c9803503fe096c18e83150b12142c28681a5011e13f4471811f02c6055c7f283ad0576105c18384a1071a435c0108408860f125494785b10712067a168c2b111b906961e7808f034a0b4405c4303885e248217ac80d0fe2007a168d1730b5a54aa0d2c03500a60b445a4808f0e6a0f1c0ff84fd0b361a1433d85f70852512c24d84df028a0a4412d80230ea1034e12d8193034a034a168c03500a62d24047873503761ab435593290852512c24d814505220d640298035011e2d240dd86ad0e6a1aac99484292896126c0a2829104b64ae42c981ff28a506ee2c481c5093a16d48b99104818306ec4a8408f806a014c0ff808f0cf6164c2c6868101820c14526801f038a0ac40f840c180a6023c340858d079e030494c83eb017106ee4b286cb1265030604780530d021324060419ba3ee46a420484790719057e406911d003d0306029808f0b1a00d41e78b490d02164c0ff80c121fa06f400f830f05fa4124360813b12a103060478593006a014c0ff825b0046163446e868109fa16c41e3904915f215543a8408f878e00d402981ff018200a42de858902be096c0478989033616a419b8a4d05a2045c2f682970865066e060803500a6057c04782f51312096c130858900520f3c0ff84fd037a19748fb91a90bee00a40b480b902b6432c20e9228811f03042de815f00a600d412d858900520f1c0ff808f0c5216a486f831905a2066c2af81f1022e06ec08f928e85a346a49ec408f818216f4264808e84cf04049d5408f806a014c0ff80c10b7a057c406802904b606f42e6858923ee0f1c1e789550172092409d808f11f9092609e810282bf03042c483c7006a014c0ff801f02be0ac448881f0837b157c14b81f120ca06f42dc415f80a600d40ff831d0182162401183c7079e254c05c4107806a07fc18e8315003e0a5c15a811f0abe0b6c2f68a22811f3c046a081070f7a1c6c047913f005e3722083c3ed07aa)) (q (ReplayFast.packedGroup 6 0x4ee2bf8053006a023c10081ff00be16f409d83c704c24b5c1e5814b007205341268189032a506c0f681291d26244a126c287049a0a0a143c6fd25a2128c8038dd11fa6242c89a4283a4360584173427f850e0cdc19a8918831b16f4029857f031a1054639418d86be0d5c0c68034829700d404781ff0402017c2de80530afe052c2af8195078e07cc4118261056e1bd437e88bf00a60f1c1d3816705cd052e01a8053011e07fc100805f0afe052c09d83c7074e098405c85bd0ce64b5c1e5835f02ca056c0b7832d24524cd486282e726da093449d92d12021052e2bf805300be16f401a808f040204ec1e383a70796052c15792d11ba240448e88fd2829700d498380530b7a0f1c1d381ff040215fc0a586f50dfa22fc12f414b806a15fc029820103fe16f41e38261074e0f2c0a581f1917e1e8a0a5c053078e0e9c01a81ff02c6042209dc597011f017c2de8053006a166c0a5813b011e142c05690ed0325023e09d803500be16f42cd92d700a60a040af86a32652052c0aa83cf09a60f1c1e5857f015a023c0c9824d0dfa0e8c01c884902d609ec9694193a65e07c209dc03500be16f42cd92d700a60a040af86a32652052c0aa83c702760d6c1d1818d807205a4969408fa00e37448089019011e3f4a0aac03903c60634478941a827700d40a5803900be16f496b859b00a6057c3518281079e134c1e383cb0afe02b4484819304b6016401384470276042ca4f413b8276373c6e58dcd1aa2204c6bf414b80a6017c2de83c7074e28fa09dcaf51db1036e0aa946f0666462a049c80d07461fc482f921a80bf0f2c02f80b100be02b4049827f00be0f1c2bf8053006a07fc01c80e901460b1c06d813b02de0594141814b066e1ee4180918b0f59052e0a5896a8507203414185df2a82052c494413b8afe014c01a81ff01d2028c06d82c7069e04ec86f82d105a6059c17485a90296244c0ca88e885d32b8449982e9155d0b4e37485a9069e2b44567853d15a90b4640684c905d904ee2bf8053006a07fc07482c70146036c1a7813b0be6059c42682a905a2368c6e58d5107e608449b242d18226030c80142a99b76044c7e7414b9db2093c48593e51ad504ee1a7862f0276072437f876522a61f543e186d10cd60fcc801413b901a00e40d681c309921244568853f159d036e7df8ecb1b6a030e48593e48127017c056827f078e166c01a805f0072014c2bf80930c52437c2d49443027605bc0b48337029601e42ff941b0316036c061414b807246a4a0e413b9dea00e4154807305a220340c580270276052c16384c91319052e03a807902960c62168d2fb29923efc7658db5277a392a154cef50356007c40682a901460e8caa842c7923e553c6e590051f9a1f4c80142a9803e203477a831902ce263448f8ee8812715fc01a805300be09fc77a81ab00720aa40b782c700f20b344068092859b06bc3b68866858f47dc8d487890c9216e2154c27f0552132482485f285530bd401a427f8b2e09fa146c3a3051907c626681f0851b00e4969807d0552469a13fc03500a614341d1814483e316242e241bd80a60e8a0ddd00d1bae3f649de8e6a8277101c09d415f8b12106a02fc3cb00bd054e8038dd1203251c47e94151a60e097a074d00d1bae3f64a38901c80bf014c1d5805e80f7401c25a901080bf017c01a83c702be03a41e780530afe02e40ad807b066e041c0ff87b9231607c496880a2820f0cdc314859b0b5a029c19682b1235101ee02f8035079e05bc0af80530afe01ec0ff81f1012741240a8407b80be00d407483cf02b602e40af859b00f642c400f91a9055254bc1b0407b82b602e401a80530afe0b440de91a90376029a02fc035078e057c07483cf00a615fc03d809303fe07c402f8195014627c42d492d08147374480890191fa61f4c7e3405f806a0f3c05c8053020e017c05193070abe1ac42c885eb29b9041e01a81ff21be014c2bf825f0b221e8c4b8409380f6437c314803501d20f3c05c815f00a6166c2d485ad020e024c0a9855f05560cb40ae849702b2110a0a9d1a913e247b43d9894911f1024e01193250125041ea64825b0632054c3d9832d0abe46a203dc3cf02be014c2bf810703e2132403d4267855606f2083c107006a03a41e780b902be014c2bf81ff04b6166c0de91a91dea01ec99281bb8a6e27c47774107806a03a41e783c702be014c2bf81070376058c0f8807b02ce0b9c130cecb1b6a3b3ca388fbe83e3403480b8dd7203a07c476b425f8172059c99282e7041606920ddc10702be13241694107806a03a40af80530afe07fc18e801f0216059c0de810700f6102c806901708e640720afc0530756232c07481bb006a057c029859104be177c2f082f70d61097e01a815f079e164440690df2992014c2bf864104f609e435885eb0a6a16cc10587a30349057e406815f003e177c2af86b083e3044c1ea81b8837700d407482f5101a07fc02981630b2204220d2cfc71b6a45546824109806a0f3c05c81c50b6a44f4052851b02120c220b1c5910b3616c40e281ff0a6a17ac27440e9879e03a203dc07b02a253c49a0415195fe2bf435c8afa81d3014c01a80e90a1a162c1d381458992412451e4117973a31346338c6d011e31ba074c57f00a600d408b82810836437c35885ed0b2e03a428683a70172134c0b2816f02d2) (ReplayFast.packedGroup 6 0x3f12061c28b044e214a03ece971ad501ee2dd852280e701f4089807a80ab0f1c2bf80530af6016402a80730b7a0e8c051c599147d023e7e880c31b9d01ee0888d7e80e70f3c1e383cb011e02b4029857b0afe016402a859300e60fec1d3807b0b1a07cc968408f80e615ec2bf805300b2015401a808f017200e42c980a303ba03142c780df060a0b3431480dc81bf163ca8090a90fd243a416640dd80721a1433d830506aa05f40a640a38b2616340a8408f8af615fc029805900aa00d403980b90072023c05181dd018a163c03c816f1dea03741638a3c81bb15fc01a80530af6016402a80730172028c1fd835517da05bc0ee82b120920672062c2b101ba07fca80918b066e03142db40dd82960c1428c40a3811e00d42bf80530af6016402a8073017203a4120803907f6041c0ff8603014628143d685350bd643a2047c57f006a014c2bd805900aa01cc05c84d30b0e09fc08b80dd0562023c33d836081bb15ec2bf805300b201542c3807304fe134c08b8595006a037405c4073879e0f1c1e58103015a15ec2bf805300b201542c681030af615fc029805900aa00d40a981dd00e607fc2e280c5a15a17842f5868a80e7014c1d180df006a014c081815303ba00e40a580c5006a062c96b857f00a600e42bd805900e654cc01380d5115a126c3a981671282057e6b5864302ab30fc8874153806a15ec2bf805300b2015406f810302a3166408341038af615fc029805900aa0e9c05c807b0b1a00d42bd857f00a6016402a80df018a040c96b92d10fb60a5c2af81c1215a54b42f885e10bd61a2c0ff8023286e16bc0b1407ba00e347c8118dd100f6042632683f28207203486e82de818b0f3c1e383cb0af615fc029805900aa166406280ad0af615fc029805900aa03a408190dd09920422062c0c50af615fc02980590b1a0152062c10301be15ec2bf805300b2015401a80b9007207740a580c50c2e1a2c2f586570a6a16c2062c1030afe014c2bd805900aa19ec13784c90172437477a90490d82031403a8170829706bc0e185c4820715ec2bf805300b201542c6810282130e9c51e8a410d9628c2081c3cf078e037c2bf80530206042405683a725a2054a084c10301be014c01a857f0172041c0ff80e904c204241a78adb15be150c4f24109a00e40647e98dd112164632083c03923ee46a40d587890b89040e2bd857f00a601649bf805481bf15ec2bf805300b2164c02a408f82aa4ca202fc4b5095e403a02ccb8b18c9015602f805500b216f43528673234625ca03ecdb51e46043c7e2405980fa02b41e380530746037c03e803500a6017c02a8039011e164446583cb078e041c0ad816f0eb2127445385a90d5642a402c9443020617da083c0392352193a047c6730b360c040ff918b011d037e1e3803500fa015402f805302be165c31486ad0d564ca40aa80dd82d20a3203ec03500aa017c03e813b01ba16440a4810702de45ca06ec03500fa0f2c02983ab00aa232c2bf81f325a2166c0ff815080fb04ec01a805f00a6057c3558629265201542c481f30d5a0f2c1d588cb0afe01f413d83591092054203ec149065a05bca30922880ab017c029803500aa16f435286f90dea106c0e285b1097a0abc04a8535078e17842f583a3118a230c274921b0211015606f80ad01be01f403c8035078e15fc02980dd079e01542c882f50295053602c85f68297290c5188a410d8e06ea081c417033501f61e3807c81270f640dc407d837a00d402980df01ba01541e3809300be00e42ac857f0b2206ac8fb91a902f61e2403e85b90d5a41b202ac03501ba0f3c06f803900be014c2bf92d70b360f2c0ff810300aa50140a58189283607b403c863f032d052e02980dd01be0f1c1d180350b3607fc1e583c700a615fc0a541038afe014c01a80dd079e0f1c2cd805f01be4b5c1e581ff02061ab445f83a30072052c0c4941b03da065a0a5c09325a20542081c053038a16c44b9853505120c0c2f8916c81bb014c01a850d0746037405680de81bb162401a805f25ae014c20d86ab26520a0406f810300b3078c0ee941b2a660164836842b017a0372081c57f00a6037c01a805f0b2e4b5c20d86ab26520a040c9880d020609ec4248eee820700e402c92d3244605ac0ac84070935037e02983ab0276052c0a6818d0b22017c0a482970abe4fbc06f8267055616b419640df829200d41e780530afe008ca1b85ad22e612840b18167080e17b408180df05b2097a0c6c05f029a04ec0a585910319065e0948ec91d26249c4a182e31259063601a80530afe007c8d4880d286e05ee29b85ad13e21734811414d806a052c1e7805f02760f2c029857f0b3607fc0a8814d0392157c14b81951046065c4bd82b70fb614d42f885eb05aa058c2d7943700861e8c68287d11b69058e0a4927e829b15fc02980350796166c0ff815125a220340a64151a0463f1c808866b161d05362bf8053006a0f3c2cd814903fe4c1c053820b034a07c401a81ff079e014c2bf917302c605420a5c5890b2e28fa09dc3cf0171017e0a580ad078e014c1d1805e811f4c1c28d81ad0f1205ec2e2405f8276017c2de8035011e19cc0ff814d0afe014c10083c704c24b5c1e5814b007206340c48195283607b409482e68277052c056805300be16f41e3824d074604ea126c2790d4e0bdc37a85e10c89))) (q (q (ReplayFast.packedGroup 6 0xe5c51f825f2156009c82d81912a524b449b5932084bf006c1c68e62849b06ec01d824d00b60e5c12ad17b071a05fca9a424d8036373ca248f64837737bc05681ba8483032c01793e71d0908be7f780cb1d0649bc7db4227833254a2112c0cb00664edc74242019fde37bc0658033276e3a0a0f9c383036d06ee74183d909d63eda06ec1d32521023e0dd80dd1df2023c7f880cb1d0a0f341ec93e51be1023e06e83cd011d0776105910c811f3be40dd81f30172023c85e839d1ae20774019935d276e3a1a0eece5503ba3fca047c01b011d07ce77c81bb019637040568d0f037b318c38d87bd262106ee1e280dd9e1a06f40dd80dd1df202c40f98e7924de3eb20f9c1eb28821ef43cf918303e339549378f8a83d733449378cfe83cb4eec0efc0012a3d06f60dd80cb1dbd06ee1e480dc824b0e54293951304d1037677c80dd037637c48228d3d005604947f880cb27763a12092cdf10036406c05c8395105a4c2482b83d7193a07b409241bb9df203740de81df037637946e084f1197d06ee48b81eb00564edc0dd41df837a3be406e80cb1b823f9c0388d0e837b06f477c80dd01720e54416930927da42ac0f681df1bca37cc3f9944110ba2be43dd942d02ce09246c141df83ca077a0f6d5030a124504202843304fa0a240a1923d065907961eb81e509621b847bc41e5aa7a44cc0158cf283bf411c0388d3e837b3be406e801b1b9e403c0388d1c81bb3be406e8df1208a006c80d90bd20ae0f5c0ce93a71fe1067600d901b217a415c1eb91b5024b21bc7be40dd9df20674056812501ba06f20eec2990392077a06ec3d9024a42f41ce80dd0072079c288816b03ba077c3f98af883bf086c15284d30ace145432a880310121c6c39690c683bb37cc7f993a7208d06f673c8d570377474472a4125815a46d485e839d037603761ec81251b2e3de47bf84b101b904960de821b03ba1fcc94b82a505321c8426981c90a0a04942b341dd87b202f41f78ba501431f0c05087ba837b37cc3509046837739e46ab8e871c620f5c43741b79b82032c6ab419d9df2006c6e780ad029b05340ce8e62835f1eec837908b00022f8a0d5c21b0ca9028605091530a0a09b20d2c7210a0a454c38c8c551caa09b47f9419d89d63e620cdc56b04360f941528299211620f441f9243053a168c0db931d009a0cc48ee41978bae3e8a0c9c1c9285d063684891530ade05f4108946720b9062e3968102831300cc956808a82fb15bc8698211284e45a20bdc4e503a600c43a58fa282db05bc5a2416384260e4c8ba415fa99a0fca0a9c0610d2a0f5425787bb02a64c9c3db820b0a2a432c249839082ab3ccc22e8f3082a7018425783e10d2a1f0c3dd93270a0a1edc28a8eed07220eec1c04119a25a2d12051c57501464d82082cc8f25ed03a625b80bc81bb0fbc062c7bb20de1ef438d821b218d02f601886f0814b00d477f40a3a67a169204ac21d02d901ee43a89650896251a039c6c100e61b2c3618b4280e71b0457186bf15bd017e08f810480bb00ac0198d0a80b3402c7f18de11cea17ec7d44055961a2c4435c8b0e80a7412452b40358afe014c1e783cb078e03a476c402380a615ec2bf805902aa017433b80550b76037496b803509f619f42fb83cf0a060254011834707960f1c0ef80ad22c602f41d28599086a220a02ec0550b7600d4281815500a615ec2bf805901ba0254011867325ae0f1c0ef80ad06be458c8a3805d02ca05bc0539335218a017c76885af074a158a02fc0dd00ba015401a850300a615ec2bf8059079e025427d85bb25ae0f2c1e386f30cba0e94062863905ce17dc05e897c8047037405680530af615fc02c815f004601542dd80dd25ae00d4281809519020f2c1e383cf00be16643f381df09f601cc0f281a9228e017405383a520c2158a039c7e723ee46a4a0a87b3086a240202fc15f0b32015401a80530afe0f3c2818023012a16ec0af867709d20f2c1e3805f0df60e940628a311456059c17088f880bf01542dd80230232154451f402381ba02b40af80dd00aa00d4029857f07960f1c1e7850300f6028c0a9805f0cae4a6487486c50b32008a02fc15f0b3203740af80550b7616d4112879b079e014c2bf83cb00be1b040b380a51202041479d80731a0e22346e6814580562e42051c03500a60f2c1e381ff074a051203ec07d1dd501ee0af805500f616ec2a880a282bf037405680550b76055401a8053078e058c37e83a52a8a07940af416380aa16ec06e8155190200d4963886909f6014c2bd857f00b24b5c1e583c703be0f3c281863d0c720e94062829100ba057c37c83b50d4617dc05e818f20b60b9c2b385af0f65057e06e80530af615fc02c80550b764b5c0aa8c81006a077c148886907960f3c0b39335218a065a0aac0dd015a01542dd805307960f1c0aa405f80be400c254900482ab0e940a84153a01a375c7ec9017058a40720a8d04909922be2088c29b0221039614f80e4829b0f4c485414b8c12191a09dc3d50905045e0408610822317f412a410780aa53ea081c081045d030e14780c281bb0f1c1e580dc81bf242c80283e31cbd03762bf8053079e037406f857f00a60f3c074c1551ad5037e7e68e4f1b763efc154809281bb015401a85030276079c2dd857f00a60f3c0ff88690e260c3c17e815f120103166da8fbf23a2) (ReplayFast.packedGroup 6 0x20b49cb828f198a1454a9842a9803635ac145839509564b843e18af922a6141405c815d105a4e5c86585150416548c9ab8d9a851f4c249f190ca851707bc14580b913e60eac03083d507da1f0c8a984ab13fa476c992414587aa0514255953d19ad09b61478057011e006c13682a91ad50a5e8a0885d10b62c0c20593dd0afa21ca147c057011e0a3c1d5804100360aa465c8dd103b212ac4f98af902d60a5c7e188b9086e2c34155c44515e50aa600d83d52a3a3372147c3c5051d0a6e26382998956081c52b428f80ae023c1ea828f09460fbc14c82a9197a379c0ec8da70f86454c9d2823705363552154c4a305320f5425183ef0f7a114c6b282a58eaa491400b924101720a6e0ae919685330f541f787bd0e360234045800908ce318c66c428f80ae023c1478d6f07aa129c229885f06990a3e1ea83ed0f7a1c6c0dc926118c600242338cfd07aa498400483ed0f7a1c6c63181b900fe1f0c8a984a708a64f749b1810f1d3a15b466a80b9027a02644cb90cb041608e414e832306a61e44890873f0d3204cc06692a0851b12ac57c428baa0e212a13dc4050fbd097e1088fa6847f20fc81f405780ae3bf20aad1e31f4d015e1e48056828f114c2b782a100220bc209fd02b1ce2097c7d241159dee383412f8ebc80af0f1409f8057011e04540a38ecb02aa32ec693866f0226023438f9095047d05566b6808f00ae04fc77d81d9022a051c7659155041609ec05c90cb03aa04ac0aa888d01123cc213dcc630e3e425422984a5088109be1dc806c828f051c05c424d9aa60114126414799be3bec0a38d6c8407018499290cb02b223220a3c0611926318c8aa83470e42082c8a19325219607543d981471e023af4869865f0dfa1be40f982af0a020c5a0f9c6fd0df20abc3518538838339b41f18240822b015c09f81151df601041d58cdf03b227cc14b8fc3086e2bcc58689f307fa1f6c0e090b72a1d045602b813f0e7a07bc04781f3135e0454054826f040602a413d89f305163d1c716821107c60b0a145c26706f24bb473b93951f5509ee6788cfb199a08440df426f9a5639c41f18045269a3e9208ac13f00ae07bc39e81f3135e023c137828b0406021c39e81ef05ba048c054835d11da2794146828f094a09ec0b5815d111e25d414f8b010f261cec08a812d1c5a38fc016927c851f3db47d093951cd90a366788cfb199a139463b426f9a5640ac054826f008a39c2145cd311eee00b4272874b1f5509be054826e83e7015c09f873d03de07ca141c113050504fe058813e802b400c79680151f290a1e0568e0c8507425c220427d898e1a0c420413f811e02b413e405f827e0b2c02f42819aa6372c13fc051049b37641268d52848309046ec427d840235b213dc1ef0e7a27f2137ce7105423e92133c4e525d1069e18981a680af0f2402b425f808a0a8202bc05704be099c136c0b903db0e541c58509228204940f6930884cf35b412f8057011e099c1e280b918c61c643db87210a0a450c1ca9309272e20b421085151dfe01841f0856b2872548c2cf865f04161a4c86581d50c0e4c9409581550df24124247426784be015c0478267078a349a133ccf1252e1c643db87210a0a12941338261999a0f8c1304267872a4c249cb882d08421454697952307c2082c9fb92ae84bf015c0478cdf1ada097c774426189d633ea120c2411cd9097e3e08c62849b0a846d240578162015a120c4eb1f4108be6a98d932976369202bc3a1011e015c1e28509236a02b40f38567264215a428a9393045e372c6a98de31bb20d941ed842700a2020422984a5164a0e1459087ab0dca1ec42be8b26845f02b4100ce0d07c613ac75e405780ae35b20f5d0c90a65064602d83a10aa60e3a02bc0570a66015c85e803b0742064486488d906fa134c0458721228607a477f419180ae42f4056803b0742023c28881c910ba0f140f5845303220f8c27582991f51064603f8e2d1cea064494b41eb9eda39b49d8902e80af023c10080571742372c6f184270c7a07ac313803b0742525c9c9843706fa0a242ad92d280af023c056805703d6109c72f80df81be13ac7ca40578742540c02b42019ada0e8404782012a0648cc6324201874208040b5816900ea23642b4808b09a61c848a185850cbe1bf47804225a006446473642018742015c102889880af00ec3169497272610dc855837d04fa0a2402b84d325a6009c0e481730e8e3aa20f8cde31cee0f8c2758faa83d70814527419187c247f2047c08f1df2064411281eb20aa3fc41208d3c83d708940c8808f1df2080411780a903e207ac96d84611c8508060c880b91df2023c00d8225049a06441008099019601840db8ff51a1e00ac631810903b2324c8aa87d124c21d7c39084a3068e082c006865f0e0a432c0ea87b30dfa04ac0a18f2904c24cb423f8fe6844b3c3477c822501523b049378e10844b064405c8d711df2064400d8225078a0dac0de825e84c30184317854723b2482212fcd3319fe12c41f987bd0e361d540469331021e082c0ea8cec844b0dac6e781bd1a3907ce10289ae832302c40c88ef903e637c41128ff083e7064477c808f040207cc40a80ad1caa0f642758f8a849b40646e788151fa106460588ef9011e06446f881bb815a3a147dc893f25b9064612681bb015a06449378ec0832300ec00d8e6300b6)) (q (ReplayFast.packedGroup 6 0x53e4065808f016207c40c5805d011e08640ee81e7007202c40658225073a144451f820703d64bb2112ce0d07c613ac019808b0e321ea488c8f948433062c05880cb011e086485e82251aa6364c6f0808107c6493491887f520de1f1c154422580ba02c4065818b043242f4019808b044a08241ce8a3e844b1c743d087210a0a131c976868306ba102c37c83730d263dd441e8e2c843302c4065808f043208bc6e5421981961f8c019808b0e321ea4100d1191dd1062e0c580cb1ce2138c0588d530066022c390914320f638fa0c5c08f031607760588d6c83170f8c2758115902a3e9202ec05700ba3b8c02e81151e09051e000908a822b023c08a83d5019601740a3818b07aa4b7c3de87bb0f3e41bc8c193bb00024cac680418ba73e334a0a3c0b1011e045402e83d5274e35d208ac05d1df9025e903903880bb015c08a805d1db9000e0ec800280bb023c04b811500ae017405484a70d1d000e2b594ab000601b2091c2bd04a2048c18b4115822a032c04b808f07aa017405881470316333c01781c1a182136a0c5c01b07aa062c01785cb008a53ac99c84d324de4a6c7d981c904623e5c2558fb50416149c2b286df0b6e1b74569418b827e33f20a3c147005e062c3be8e7a8317118445441479a6a49ac67e413f895654da08ac201012f015c76d8ef70196025c047813f022a333209fc08f08a60d8c04b83e3027e062c0e08cfb008a051c7d491830f3a41bc0ee809e83830f8c229856f042246bc00782a08317032c04b808f022a202c68c414786c6062c8d5413f811e0f8c22980cb012e04fc1b18d2b22ca33ea09fc461027d025e058805d80ba025c02b81470381083600d8dba8383006c76c414780ba023c04b80cb28e20d8c00d8dcd1aa2129c04082c71b45017604b808f00ba032c140805d0196025c04792f70e321ea411291d100bb017404b8057011e36f47e683db015a044472840978382051c0658097011e08346aa84ab0a5d08360a3809704030db404741c1828e025ca38808e828f070404b808f00ae08046df92df0f7602b46a781471b41080604b808f00ae3b741ea84a708a64b7c89987bd0012227a0e0c097011e0704065947106da218c6aa41c1812e023c02b81c11b7e4b7c3de8453094e0f546d09245054a217a0e0c08f012e015c1ea81c11a1a00ac37141c187aa129c22992df22661ef4004802b248a33da04bc05d00ae023c0e090bd012e032c6b692f70e421c64282906f1dfe38341f082a9022d070602b808f1db6032c1b182011bba354c6ec84e307c6500a04bcdbd015a083202ec057011e025c02e824d1975017610c805d01161c743d081c12306098210ccdbd041b39441f1811189d63e1a04bc05701963b6a02bc0970222015c098c01b1de1025e1e483c5012d04bea9e8eb0819336644428dfc812f032404b90bd236a015c088808f025e37a46cc8dfd094e2212097d1b5217a0f5409786eb1ef504be1ea84a725be54f43de8f8107263d3204bc0c9072e00ec02b8111011e0f54056820d176e2ecc6fb8de91ab6129c229808125be1ef43dd906f15f221740b5815d27ba54a445c898b1b5a3f0c098812f012e15dc9958b0d001a013c2258631088a100a106c0ad07aa083473e84ab07de1ef43dd871b0eaa41bc6188fb0841b129c1ea80cc8407086c53e41338f7641bc3de87550e363a2c6188fbc819b0fbc3dd906f0f7a1d5438d88bd18623b0a064c0c900ae0444165808f07aa0fbc3de87c30f761c6c8a987b7019a0b4c05c8ed3072a0f549b1828f1986082c0f693571b31033602b808f02220b2c06480b907aa03346f481ed2a7a3dea066c3952612108416e83d507de1efc89787bb0f6e1f0c8a98453051e4abc246820b0c460cc40668bb3198607b46cc802d03a201bc137823a819b54f441381ed19e9032602b8111019a044402b80c90596023c1ea83ef0f7a1f0c38d915305a601847699363198637dc0ec8207046e086452b40c980ae044406480cd9aea339c70a88331e25032602b808f07aa0b2c1f787bd0e360b740888d752a7a3ac40208ec305a6114c1ea83ef0f761edc3e1850522a61ef43aa871b00c2026416883910a2a4fe4064820b04720a74101848d027203341918b010f221cfc099820d011a35d2106c10f1ae9080e19282cd160903261ea83ef0f86141403083910a2a4fe41018607264a432c5698b21150e04ac190829f06a603241068139065e1e42168c45300c2108485592af091a009c095817321961f8410582d085a737a46318d3685a30cc411c829d16020b363c891210d32194c8f842cb80ae12ac04742c7803615bca9b93dd1cc1000e001800927b90b160ec939c85633994a9b8f9a855320f4244924282230f240884227803635aa0a2d53d1d4d04460478057028a0444113801b095602b46a895371b450446088839707790666a9b8db082230e5c2558af9147e46d410382dd072e00ec0b5815d02de54a445c898b15923f0c0ca819928562c3454b8b0302221e52113c227052f12ac1ea83ef0f7a1c6c04691330012119c145c01b1d75089e1138255872e016c01d8254844f12ac1e283d507de1ef489980090e36023423387cf072e3afc14b8a3f15f205ac113426d89d63e5a0a2c057011e09b40a2828b055212ac97087c30f76141415882c3878a32f2158c7b7003632e405c839507aa) (ReplayFast.packedGroup 6 0x4052169ce1d1afe3cbc78e82a987b213aa00ac0b1002a35b20f9c1f31dfd005600a80ad1c1a00d415442719fc6051c7c34141898642340a0946d00ee09c2168c65f0c950a1e2618397050e0fe4453906c802b00546b64287a17a1a9402d84c3072e54a41c683f9254e10bc8b140159e02005414382a99dfe051c75e419183223f0a067cfe3019e3f320aacecb02260aa404640f58226023438f90950e321ea48b38263077610ec14140159dfa005401186a50986055485e80f506ba201c8a492a70cbe1a0c33f902b118a0b44a948fda81eb008c00a8155217a4f1c0568ecb01ea39b470f8e71021a48441e28e5081eb3b2c01193c701ea1c8445d808c81eb005401181551d9603d484882d3078a0b660c68fa085a7008c9e382d281eb42f401193c701ea043440a8f3481eb4bdc38c906b0e42424485e8023278e48448158f35217e04ac07a8fa482ab02b40aa835d22921a0c14c4155815a0b647068ecb02aa023216ccecb278e22ea0aac71920d61c8484893c700ea400c79690bf025603d47ca401580464f1c35284c3015a005485e815506ba201c8a492a70cbe19fc462952905b23cdc76a8fe085b30b6473882d11ca10b668e8817d1f0d055601193c71d96055479b82070c7e3e9c1608a2c82ab3b2c0118015217a016c35284c30e6a02b43378155179e39c41688e51072e0e341fc842f22c6201c8a492a70c162314a9442d180661cca0aacecb0cde117c01193c7111a005485e808d0e421c7c8489095040e055416888b105a60e5c448816111f10b4e7c3862121010b460be8f1e82ab103c908948308ed00569e380ad002a39cc8048f37021e055200ac01505a20b3477442d186ba452432f93c7015a387c0878e3f011a19d439042cda78e175c4b18074802b117c9e380ad1d9622341668e5f1e5a02343909091002a3e54108914a859b117c9e3888d015a383403ac075025645aa165c21b0e4e1cac894915328720bbc11c42a9855240fc8058e750bae3ea2163c2a901190ae6a8c943a85531c648378721228650ec739883f20110a6681690031cda0f7c12040238162008a128c01b1de5008e02b83c7004507ce77d8ee90e523832011c1f300ae008c12882991b8e3704056829b8956353c1f994ef0f7600441e5882e853302b402b83cb03e6094402b8023291e0a646f98de504fa355a14cc05703e60944011948f1aee35bc97087bb09564acc889800129de353213ec1df256509466b681f3815a015c1e581f2849b0f64a3a41f383e6015c011824d04a239547f981471f150946019825107ae498c9598fac84a3411c9dd8e86849b07cc02b8023049a12ac77283f30f7a0e4c75c424da8e207ce05681f300ad051e10d83e50aea0e4c3cc8727028d07ce1e580231dfe07cc7368e511cde103c88d879d222638fa0f9c0231dfe3b6c10f8ebc81a7086ca9240cf907e394203ad25701190176391908880af015c03a805d1dc5023e2b783d525c21ef415f8755002e07ea02ec05d079a094404783d5053601d402e805703e609f4067829907aa131c0698d7d08ba12ac42f813d857e3682069c683098e0d7437c8693024e0f5412680d31d723b9474a928710061722069c01b0d06131caa392eb01a6547468440cf824e04f49f5945d057a033c68b8f931b9215bc00d8fd918c6432c390820b2579033e26380ce84fb094404783d5053601d402b827d0533345ca8e8dc884fb017426382510532023a0f9c29b0171068e8a9850520de066a069c683098e0d7437c81270d4e1a8c16d81f325fa0c5c27d81a301a5033e13e946d0572033a152d3ed18990a6e0568251011e01d402b84ab0d1d0a36a9b8da0818700e40618281a836055a130ce4f04b313ac7c2425180ae3b6c03ac05d00ea062e1e694f880eb023c0c5807507aa02c425583e90f7a1c6c97b8d748477006c6e9901f240e3d9a03ac05d079a01d2118c01b253a38aa117c01b1b45046e00d929d1b2101d60c5808f00ba01d411894f9019608bc034812705ba0f5422f84c725da0d7413e840b0c5e51c425583e912a22b4c3df811b0f921cec12c8450846301d40c580cb00ba023c14d822fa8e2357a0ccc01b1aa101d6a7c818b00ba015c0478075045e51c42558198845f0f54976827d0c1e08ec976840b28e208c43488533045d08c600d83d51afe04b428e40758316020404783d506c6017403a823128e2362c25583e908ba04b493d87bb0a263802118c4c728e2089c117839d051908be1ea926f07da1eec8378dab0efa358400091e680eb08bc0c5808f00ba015c03a94711af101d61188121098e1f740ac80752576081c11a423187aa4f94263803907aa08c40958251044a089a128c12107aa1474205847f0cbe21546b94231898e048401c92bb02e242ac1a38227044a211409084c702e20d1c99a94e907da1f0c8a9823104720e8c10d8d7710a6512c8b1423182424aec0b8916110f108be0c5808f00ba015c117823104a2049c263868306ba1be4126c20520c60c62118c20904a2131c118422f87aa08bc1268251a53a51c46ce424da5da09f411dc40b0c1e5204095851c845f0824117897902ba08c62558a56845f04ac95d946f0462437c530848b045d08c609592bb098e295c242822fa156293a0c5c18b1df908960f3851084333bec85e8efe83e315ac3f541eb819638320c5c05d079a)))) (q (q (q (ReplayFast.packedGroup 6 0x4d2c79040c9802a026c08c86b7072e054205ec0ad096e04bc85e80c9017a04d471a412f872e04bc6cc8df703a654340c889f2825f02b409782011c6904d6a9e83d71d1502f605e8eb08233026c1e280b1002a01ec03c80ad0036374c733901307b24a343de87bb24c21d5483790731f39039600d8dd31cce3d9c28f901280f73bf403cc0b101360f1409a809b002a01e403d86670cbe1adc08c80ad00360bc402d8397096e0394059d05f0165039657c86b7099205b424a838c81670644a94407b81660b7400a86b7013604d408c8079030201a403d839701ca4dfc25b81b302d605a40ae86c12642195c2878686836754a41cb805b02ba4c84287819f071a1a1c855928f0cb213120aec61521861a1a072c4b701c901ee03c801b015a02cc16e80150d6e026c09a8119030201a425b80e505624dfc319807b00ee2c3208cc3a1035501ee25b806903020b7400d80e5015a0ac43198a5d0d6e0bfc188945b0992131403e81db081601ea072c6b7165a13240ae816f02d6267457088d306a204648fc8aa904a6438c0724119968205b424a8445164d02ce00a86b70d1a322a03cc015026a060404d86b700d202b405982dd0232197c0e18397074201dc03c829926fe06cc4688a0d14ba0a8c98c830d15be2a9c12987730e120394259899b02ba2caa0e1c015015a1adc04d81350232197c0d581b326fe2c3208cc015016602b409a809b0d6e070c3338c7b18fe39b414c824100b60e5c1f183e503564cec1c69029205e14c421780c305ea09e43568118838700ec35b8b0f072e0e8403c81b3141e2d048fc8fe5035a2cec0e18efb0a7e2cfa0d9c6b712ba22d40be86331f4906ae0f38509277215a48fc8277243502ce35b868d1d9619a41a780b28307354c6e5827f1bb504d60588135078a026a09ac1b30306005404d81351b2a199c10180ad072e352c1ec928d0f86141410a90bd1b3606ac10cc5152675085635b8eaf0c662c349bf8b0e8407006c6c841358366060c00a809b040602b409a8d5507b212dc1f787bd0f8644a48a985050e0a08546f390bd1bd6086c14a9438842b074c31984e50a9104d61cb81351ffd080e0d98183002a026c10183a1003637346e8905309ca47143de42038366060c00a81df013504d6894813504c9077e00d8dcd015a077a0d9c09b078a00540c18201015a06cc71783d90a8106ce04d8203072e02b400a8183040206ca101c0150306080400d8ea684031b4c94b41eb87b20f546ab41df803610441ec8d5083672474208418381360ef41d0801503060f1435b8f6d205618cc03c81b283b7251c4a8847b12cd060e00a809b1d5212cc0c183a11df6074c31981da8307060c6b641db89ca152420f91c08367074c1338fe51419064601d81908307199c018929722d21c8438f83bb228642542388135826a470204dc0b1013600540c181b31c9a11546e287bd0e36022c3dd906f0eaa41cc7c741b38306026c6ba80cb002a385401984b70de104be1ec84b7025d066e00d93171fa9060e04d80150306066c25b828d0e29066e0c1846301360bf40c1c1830196351c04d81830605062600d80db81b635420c1c09b02b74c5c00a41058036036e9378da2813702c477e809b03d63b6a04dcd6d01b600541018edb0cc2199c16e86b700d24bdc39087192286454c848906f1dee049c75e82110ade175c294907b245e4d2c840909f04720a742698105039206cc0ed800f02e61b1c01c81ad0e9a026c8fc910705922592082c71920de1c8428291530209048638c906f0e4214148a98bef17e6066c10c41059836307c34f819b1ee9036e6b680151d9619a4034817d01b6060c7c340db9d960054334834f03be3b6c00a8ecb0cd20d3c35b81050312086c26984e301b6141c10c8121266a45b40ad84bf2571056e97b87190f52080477c40db8242297c570820902b6036a0c1c669069e04140c492f7042a138c39091530f1a08f40c182f3021a3c7a0efc0150d6e077a101c17d1d79077e34680b3849e02ca0e0cc410fea434a062cfcd0bae3e1a059c0b312cd008e00d8e0a802b02c401183c7002a008c01a80ad018a35a41258d770382136c0ef8d4683830f2ca8440c58046005401a80ad0382031410183d724c638ea062d2dd018a3b920e0c0ad00660f2c9de820307ae0702101ce5b00660f2c5f18e7e8047005401182fb05c232240988f19072e016c8bd898f015a0a1c9b393691c2a080c78b42e1802a0bec01182e1044e0c4c05682ec862702b49b38325062623948bd80ad26d20e5c10183f085c3005417d8023015a0b8470c8023002a0bec170830f062602b41e28e0e864b016c4c7949b050d0c4e1cb84c306f50c3e00d80ad1c150b861ec84eb05c23b1a184c3d909d6006c7cf42e185c20c220f0c52b03c241b4a9442e187b213ac18782e11d890c3e02d898f17ca0a1a184c01b06090b7e63582de860b0f642758eba85f7005417d8d751dc602b49de8e1485f7005417d8304860f020c6a74305815a351c181d26f1ac90bee00a80ad05f60c0670482fd87b21b6a17dc0ad102a00cc17d93bd24c2384c85e8bda85f7006c80093e484c3393c1ec826085ef12c434742f586b20d5414842f19b9a09b673083d904d90016087932d000a253a176c39f1abd0ba692892ec8373044c8b383b303710b9e9378d9e85c3086ca6542df8336) (ReplayFast.packedGroup 6 0x174402f92ed131e14cc8368073a6ce432202fc2070fba007c11a81a70aae4aec45f90cd0ded016602e80b100b2087c3fe8f9480bb00d402e90bd00be38fc7398e71145e48ba02fc079006a005402e90bd01660ba47658efd25ee1c840c6811480bb383475e85fb1dd1013e027805d016235a202ec0ad009e017402f8073022e38ec714807b1cb5045e03c83cb002a017402780790162017c03985cf1dc608142e8819b022d01ce01a90bd1dc601cc2b782a91cae49a471440739e8a51247c6405f9db6013e02e8079016202b40278d63002a02b4058805f00e6025c0ae839d049605b410c83dc82db02c46bb415d81623592039c035217a01cc1228d4a80e701cc0ae8d590ef2356a0aec91b298637da039cdab1236353202fcda51b26354c0ba94c31bbe00d46f083e523320f743ab851504e641fc6ee839d2675013e02f8033002a01a4039816d0a76057400c85c70346069404587210e3614143de804f1c6e38e41eb81630b921b0c1f9404f8066022c38c906f0e42454c1ec8211043e4d2c9958239053a309c7c1804f009a0d2ca0b41a5a62e3d420d1c01502da05742e3807300be4a5c3909091034a4d840d193171d1d069602f801502da05742e381a3262e391a0d1d4db00bd05760b6807300be00cc02e80790162005410285d101161c848a19091033605740d181a510fe38dc713943902c60b8c95441a58066087c3c08f80834738947a78f4d18223034052419b898e0e7409392ed06ba1a0c299933b080a4bf418e854d0a4a187486b86f682db01cc0adc079025f005404bc3cb0b9d01ce02f805d217a00d4097405f815a017403c805f079601ca03dd36121221cda039c015012e173a02fc03306fe00d485e805f00e63dcc8d0869e80e7068c81c807322e1017e7d292071e8d0176058805d00f60174056805f0036046e7c28e4f07b213ac0a38ee3006a3f5a02fce511f9a3e1c7aa80310bb10176056805f00f202c402e83cb045e006c6a88d912986374a02ec05f016236946a98d931b960144a6183df1bbe00d402e8de080bf02b403c83cb00be005403c815b02d9017e00a807900be05b400d80350b82046c0cd902682db00cc0d283cb02d906967168f610bb23d1a0b6c03302da068c73985d92011068e27794090e6d05b63818fa682b7056c2e8407384be39ca02fc0b100be01cc03dc20d1b7901ce02f80ad00e6006c49240739ca201ec7ef405f81621c2c05880ad0066017c00d92f702da1c743d091cf1f36399410f8781047600d4810405f80e600d402f41178d6e0e7402d80b10052525404586f1022e4d9c4c78533267610bc2a6854f0a560a448b1906d057609ac30e821c822f1c6483787210a0a450c1ec81a3022e50e441e9243091206920d1c4ab1fe5062698b8e6a82db00cc495415d80664ef494e935d1d15056e019808b0e3a1e843e5803301f24982090cc19182e38ac7b380a51ed1025e97b87212286025c0908e731cea48c47164121a5ee14ec0908efc812f4bdc38e87a10f6a4bdc38c906f012e13bc804823f1ce504ce02d838d2676445436a412fa77a209208dc0b102364ef41184079816201e2064d26f00363e12061c81b1e0901e605680c300f236fc729812f1fd6051c7c4407980f2030c00d80150192353c6dd83d9025e371c099815b0b8e0e746e4928d0f86141499d851527f236820adc01500f2030c0648d4f025e04cc6e3821b01660a6c2588dc10986105ca84822b150504ce6e3821b07b2006c6dd8dc50b9e0e7499d84b10a2a20a41f7412f80f2030c0648d4f010700d40418dc48193030c704812f01860324772412f8186382406180351dc60bf403c40c3818635bc0618e0f025e030c0994151811604d638c906f0e4214148a98c6905be404a097c12f006601e400d80c3006a42f473090130f023e5a097c079018604bc0998e7f07ae498c72041339e0e087c75f412f818600d478288151e05030e03c80c3025e00d46a381e51aed04be06180791a8e0c0c6ba4119814a022a069c01b0312374a061c95900f102f6108821b1b5d01e605880788167175401a85d2814b1c840d1871880f301e476d407b8bea3d5203ccd6d07a2443a02fd2f70e3a1e8402f87b480e701cc7168f7500f63aba039c0731cea397c0fb8e7080e701cca8a8078812f3d8471687fd1ee9017e86c80971ee5005602f83c700be0f2c0588015014a017c0568035017a0f5c11580c30166353c6df8da106524f2c04084b50aea21643de8a870f62059c487841708ca2a12059c0b31a8d030e00a805f006a02b405280bd0186032471d8e5307261ef49e540c9828e3ae2061c15b014902ce0598d6e817b02b406180bd1cb5030e6bb93bd1dc902f66ae89591cfd029602f83cb014a017c056803504561c8c20b83d115090296052805e816706bc9e5409b84a2051c145407b8e523d8203cc0731fc6481c7ba40739fbe401c3fe903a80bf026c1e2801500f6026c08c80b100f202b41cb86b7017a06ac03980b300be54346fb40b3aa1a3a2202fc01500f2026c08c839700f6322405886b7017a06ac03980b300be0322059d50d209501ce1cb80b280bf02c425b83d907de1f0c8a987bd0f9e1c6c1cb80bd015a4d8c769805f01a604ca02fc6b7072e06ac02d838d085e263c05683f901860bd413c86ad225a01cc5a2816b0cbe54a402f93f10392)) (q (ReplayFast.packedGroup 6 0x5fc33c849d0dee009c0ac819110f101e68048f611f2a05d406e4075802a02cc35284c300b2007c1ae8013007600a48038c8700b60e5c1c6917b085214b4453867900ea055a03bc03500b2004c240825500e7397c06f900880b302c402c8d6c80bf173c1e3801280b3005400983c5078e173c05680150166017c02c8ef71c1a00d41668efc809b00d4026405f806a0f6c7068ebd00bb13ac77e4059806a40d40cb8e6e809b40d4819817b1edd00160968004803f02b400f402380260f1c85e805c803f004c01180730046017c02c804d002602c400a8029006a42f4059917b0b5216ac7038077009e081c00f81eb1aaa356c1cd886a803f383c00f81c900f10166009802300b201ce1e3805d80260e5c01d80150052173c2e8805d2a52039c8bd862b0a9607841be80730a6501660268013004602c400a8029006a42f4059917b0b5216ac02c8ed305ce0aa475b4059816201dc027820700b235d4431839700f2020c749812911f1020e0f1839700b60e34855898f07f200ec48a819f06fa09ec86184330512436a03cc39700b60e3401d952902ae05ac0b4816102b243242f4834508d6178c121405987b20e5c01d8059037651e4255856080b301641548ebe80ef45ec02d898f072e0e341fc80b10076095410484c3278e10bc24e812926ce458c0ab952d0322288416b86d4809b004c0118ecb00be013473683c7002602c46a98397007639cc02cc113011a1c8438f9143212a016203ac1910ded013600983c7009901762a7917a809b3b2c009802301623bf40268d6c809f0e5c02d838d085e4d9c02e404d80ee0e5c01d808d0e421c7c8a1909500b20b62011c013002a0f1c02685d1009e008c1e286b7078e03e4058801b00f201d47e48c3d1f8a028495f4079803640946e99013043612c40af4075803601d46ea8b991b9a0284a794075803606e40a89015026a000404682cb2115013e706804f00bf0f14009404f8162013400983c700be013c009405fa00605546e5404f809a0f1c765804f1bc2376415c8dde809f3b2c027902d207e044c163404f9d96055463e8c79205e20fc05282cb01190136026805f00260f1400d8ec9002a170400983c700ea0e841e380b1009d01d600d8ef1003606e4775404d9c1a004c1e2805f00ea00542e080b100260f1c6ec86bb009901d600983c71dd2021c07c805105323b2c07a8efc80bf017c03a80791c16006c03a40798162026c00d8dd52526215c117407583e6017e02f80d300e901de058878a80eb077402fc03500be04c400d83051c15017e00983c5006a021c14c8ecb002a02cc089808d0e321ea402f916707760a0c2528ef91c1a01d4774405f806a39cc8048075223240d202cc11322be52a4131404f8036375c0ef8dd2809b3b2c3468ddf1bc6093c104866f069e1fea01cc0e5204d007e0dc93630e421c6c8a987bd25be3a149a58fb8802702b4009804f00f202c402680590036007c08d8dba803f00e400a8029217a08941ce801f045605ac0b48767267618ac2a6805e80b302c40098dbd1ca209c40098e51016236f40268035217a0314771404d80f202c40098015009a01646a78097002602c4041405980f2005404b804d002600d41808ee2809b02c40098dbd1ca209c402680131ca201e40588dbd002a02cc26380351dc6016409392ed06ba1a0c09980771f0e13ac1f18fdd01ae1a941c386f7020e183c9b9910480b3005400980351dc602c46de80b31d963e1c0c684eb0e420f8c58e8fdd278e3c9a026c013009a39447e683df1fbe033c7f1872b0a2e256c7c3404d802639447e683df016236f401a81111dc5004e0568013009e00e403c80150052016402680bd01a642f4112839d02d605a499d862b0a9a14ac02fc05f20d9034e0588226817b005400f80b1033202c405e824b002a006c6da8dd501a6375c1a7822f0ef6003c3e240d38162006c5cc86b70b8e374c0509292817b02c40cc80350162116c0828dd2809b016400980790162005403480b3098e013409392ed06ba1a0c1e5840b0b9e034c0998077025602f4193886b1ab2138c07b922e817b0f6428e407780ee05c2026c059002602c4026824b1a8e02c405e83ed0f7a1eec3aa906f25ea003c6bb87e11ac9013605880351a8e02c41ec810d1b5a37dc5d98bb71da608441f687bd0f861eec3aa879f22a641bc839829d046e08e4995837109b607341a4800f009a135c273909f0efe15e420685da821b02c418140f7980e1fe202cc1dd002702b4019804f007201e400a802900b2004c11580f7021a0454112839d0ece05ac0b4933b0c561534836805f003f0e740f38039044a05ac0b0933b0a9602c43ee801f0796081a08ac01b26ba39a2086c01302b501ee1ea824c80bf017c1e585d080bf1a0c97686f70a661aa4864401380b2006c03c801501ee004c02f90bd0b82062202fc01505d202ca009c0f7006a016400d8033002a022c3909143002642f42e08e3d1cce392c4278e6a802701640198079006a022c390909101ee0054059926100f6017c1d983d5002622047698e8503f64f1c1608e2281ef4ef402c407b8066022c930871907620f54835805f1da63a149e390bf1c4604ac08680f680bf2054709405d80b6263c01c828080b3383402e822b009e01e402c812f0ece0f2c01c822502d205840b5815903ce016c05880150052) (ReplayFast.packedGroup 6 0x2746c78f5d18c61c6c3de92e11c9a3d648d18f5e813b018404c80a10072016c2bd83e703a202946e3943d08420334865952b03aa04ac0db801f1afa02746e440cd841606fc6d040a58072016c63194e70e42082c8a9952b26b2318c38d87bd0af60f9c1f683f307aa4c8c7fe801f0d923fd2050c03907ae0282051c3d702a64e8203ac0a518c5016e02d80a300ea006c051805b007234241e483e7006a028c02d8d2327d232e49318cf88147006c02d80cd1de1016e02d8ce707ce00d4051805b19d23324949885719b1034e0a38cf6814702a402d80a319cd033e9128a3281470f1c1f38035007232dc68a80c519ed016e066805b1c2a0f649a78ec280b702a4066805b1aea51cca8e405b81460f1406680a300c2016c88f952b0416033c6fb80712095033e8aa8d7480b7028c1e280cd2a56082c051805b019e035c1eb80d303b2507a06bcdfd22aa4162069d4131bed033e020806107ce14241ca837d272e4c242958429045209e49e2833526ce17448d68f0f168a3c6202dc3e72a56033410280cf00b6173ca8389ae819f033410283e72a56028c1ca93970a5608a451f93670ba103361e380a38072028c1e78ee2814700e40518ee2818b0f5c93140c3aa3a4554991820b2a55028e1f380350072028c6e3802b01161c6c3de83e7006a00e4a2083cb1fd5028e05183d70072498c6b440bd84160a3a051c0391d7102860508d8f24c63d12050c02d048e4d746d0409f9c5253ac7ae409d88ba318203ec527237a2c64219403980fa00e4937809d19b101f604e807c807300e404e83e71199027601c83e7031600e401783e701962f8c061404f8cd20d3c11c804f0d9d01f6673803987ce00d403e803919d1024e10987390146122490c4039879600e2011c02325bd00e601c80a900fa33841eb827d199100e6049807d0071024e049807d1961024e1eb807d24c6336203ec3cb012600bc2bd836307ae4a4c2e584db0f7a1f0c8a98505013a01f475f409d8eaa4d8430280850aea02741ff87b0813b1d54042821316a64fe411b853f0135024e04983e7006a3c1a049c02f07ce00d4049409b813615c43d885a50b46194426584f28137188c31285a6812f0f6404b4073896201ca04bc3d519a1024e5ed92b2810704ac09c407d87ae4e7a03cd52b072a4e5c2958229068200f203bc36906ce1c3203ac01b1a4101ce2558d3280bf2c3415588b880bb12ac3f9405b8abe45e202cd06f0f6e027c246804f841650c2026c5050f864c5201dd28719a900e61f3803519d1008e88483d5094e4aba00fc6b7002b170402b400580260f1400a80ad000a008c00983c70162007c117801b1b9a35444308dd2803f004c002801f002a01340568023078e02c46ef8dcb1bb2354c6d2836507be15bc01c8de30cce46dc0e087f508ae42746c0823320b900e600a8013003e02c400280231b9601340568d5307be01446d28dd9078e377c0a088011b01005602680ad000a008c00983a1078e007c05880150076006c01c93b90816016402785d102820b4c03e84570cc9013e1e380ad00b20e842e0804e80b3006c1369012809f006c705801b1de20f642088308807300ec00d8013000a0f1c00f80b1009a02b40118015007217440a0807d011a0484018804f02a23982027c6a1061d00e600280230076006c00983c7016202b41d080150b8200e400d804f1ec639840749016809f006c0278e2b1cd600c4377404f80360f6420884b12a7a3daa01dc00500463ba400983c7015a00ea026c0050046004c1e380b1015a0134027822f0036373c6a8813f1ba5013e00280ad0046013400d8e0b000a008c026801b1dd6013400d8013000a008c1e3804f00ee0672027c04d0026001401183c7052e04c2026c005002602b401183c7016201340c18dde809b004c00283c7015a008c039803b9d7a38341ef805c800b004c1e28013078e0054009801f0162001402c803b0166089c01485cf009e013201dc059000a004c00f80b1002a00a402f805b015a0e5c1e382550b9e00ec1c6842100ea35544318de880eb07ac6b884a725be1eec3db92af1a8e04b46c3926f025a35ea02fc0b100b2089c0024059802a017c00983c5000a016401a80150166004c00f802900f202b4027803b00ea06ec1ea84ab019901d603a80831f5a0aa473c4083a5c21ef438d8e9b1d7e0274707407580ea3b041548e1080eb0f5422984a725be44cc3de80090e3649148d28e9080770e5c02d838d215600ec041807480f302b4002801b002a02cc0588079278e01f4049830e80f3001401a801b1de2001400d8297029901de1548f9880b3004c00f801501660f1402c804d80b6263c0264059815a001400d8077061e0f64258805880ef3d8ca6d8e6080b3006c0a24005800a0772026d17b0a5a16a41cb805b071a0d7401d802904aa130c214849d0cf2229c07d86d5056e055a002c0ad002a017c00983c5009a00d402c801f002a02cc1ae8013007600a400284c3278e1a940278e5f2012400c7968f9502fa043c108865f011a0edc37b872103920abc8a19091190641ea002cef90026016401a8015003e013401480771c1a3af41f184eb205a001479b407780763ba402d8397071a020c85580758202055a026c077006a016400f801501660d74009803b0052013426186a500ea01e402d8397071a45ec4c7852d0852))) (q (q (ReplayFast.packedGroup 6 0x1dfc96482ef10624e42016c0390006318c38d87bd0046002c01692e11fdd00b6016805b0072000c631871b0f7a1c848a9802b0046002c1f3952b012200f42d585af1fd249841f986ef0ebe128c7fd865f222100b601c80030046002c01680c31ff100b6a098003804600fc01c80031a9e229458b4003807e008c00580391b86076402d8003005a00f46e083d507da1efc897941f041607546be845d058a04f201ec02300160f9ca9580910b5e00f2016c03f0046002c01c805b0af60f9c2e78dc7005a00546e0402d8046002c02d83e70059000e01f8023001600e46e181d907ce36fc0018dc107aa4b7c25387bb0f6e507c10583ad051d000e011803f007236fc0018dc70016370c0ec805b07ce54ac048820b0b56368411b856f0ec644a479c91b721a636cc1688dc88007026401f8023001600e46e1805b0af60f9c00181b7005b54ac048820b0a2a4f7a001c45300b60f541f687bf225e000c3dd4023807206f4011803f044d008e1f3803f01720f1401c81bd007e013c02e83f30f7a1f0c3df912922a644bc6b7802d03b201bc11b823d053e082c865812b005a0764037803f00b603846b88d65170a2e24011856f20f6434ca0c842301e2135491c404f807e35bca95820b005a0764066402d801600b4029804f005b0f140168c630e361ef41f9802b24c20f549ae800b130a016403091a320850186038802c80b35104826402d801600fc6d5800b007e379c01680591bf200e402d94410f7a44a40c08bad176202142b790d320f646dc33686631bf6468c6f7807727b90166a2087c30a0a1ef43aa91290962060401f800b011e36aa016c03f00162eb45d8806103de541c757802d288212c43de87c30f7e316c3a29153225e08dc78d806f04160c8400780470092038c3d99325030e061438088e705d61c1a029c02b276e384a027c03f0016016c6ac926f1b5500fe01c803f00b60f24459403f807202a41e48e08802b028c02b400b801600fc1e280ab0016006c6b5805b009e02ac005806d03d6014c00a83ef0f7e44bc3de91290f7600fc1ca8527223e09a409293b9008610848cd84d300f6027402c83bb0b01027678d8d4a80f7355c6cb89691bc901b600d80ab0016014c01f882d1ad5014e00594d90156002c00d8d6b0016013c01f81ed001600fc1e2805b0156013c00583e7007e0e542bd8205272e14ac28a930927da0184a8180c92196181c9928143228e10cc2f686b500a618f437d946500ba033c50c40538ba2014a005c00b079a013c05483c900720f9c02d857b002a1a3a005c00b079202a4027853b00b600e403d809d00da0114a8f926f1f2101b60c080390036016c72d92e10f7a1f0c89487550a0a01b471d409d80723954a758ff280170f24054804f00b615ec1f3800b003e028401681d1013a4ce41ea803903a200b402d8bcb178e397425592e1111612e462d941f0f7a003c19083510e8a061c0c2930b09da1dac12b409d8072074401693391ca9002e03d809f005a074404e933900720744016805b17962f1c72d84ab25c249cc62d941f11161ef43dd84dd09da0c8410b800f0016004402394ab0e8a06142b984592511027601c8e55099e3fca027c09d07ce02e4027809d007e0e549cb85152a56082c41680ab00b64f7c6bb40cd918e5102064c20b00b615ec102822924ea016c4d393df03a2366a04ec3cd079200e402d809d115e02a41e4803900b615ec1f382f6813b02a402783c9013a00e402d8e531c7615bca2087bd225246dc2278e5c813b03241e48181015214ec01c8329162e00e47298e5b013a38ea064c0a9079202840e8802d267200e40e8802d00b6394c71d856f02ea12c4a208c5b0f7a0d1c89487450eaa3ce48698185256e392432f8122814300e402d8e2924de3d1204fc039013d027601c821300b60f5c00d944124e6507c9ef87bd03960294894860121a501b683d90d30c0221f403693f8811f0f5c00d805b00724c4c10990d324824fe4336806d82ee0292027c0ab0036016c027806d01b5013e02780a9078a00fa027c04f0156006c02d806d1aa237341ec93a9274a08ba036c04f0072006c02d83c90192393a027c0a90156089a00ac05b0af60f9c3738015209100fe01c801b00b602740c0804f1b7600fc0478260807f318c3908505228600ac00d8c47189614ec7e880cd07aa3f5c2b5803f00da50e410b8601014a04ec2cf836906ce1a5c386408f8072006c0278dbb28263f5c631871b0f7a006ca208e4d1f9e2ea47ec404f8072016c02780ab060d01b601f8c630e42450ca1c86010a0a454c00d8655046e072c052404f80c2028401c80ab1b8e50f4210852700b615ec5ca809907ce035c0db801f21560f5497084ab1b921ef43e187bb0f7e44a48a987d7225e013c6d98da10ade4c4c86991b70c0219846df945d024e35f422e919318c2023c004801106ce03bc03688111085035e01c80ab0142371c030943d0a4e027402d8b9700360a94a95842f2346082c9148dc91b42393425b856f0f7a1f0c894875522a61f5c86991b703f208e4027865f1b7e0af41a38db3024e096c18b40ab807206f2052c0ab2635028601c94131ad1027601c801b00b60f9c050809d1b763d4c7eb802b019a029405c40cd8af60f9c7e8801f0d123f62052cc630e3a44bca73820b03a200ac8ca9436813b0f9c05c80a10072) (ReplayFast.packedGroup 6 0x54a238019002202dc0a38cd88033034c00ac0990022021c058401180220f0c00883cf0005004e00a80dd0026021c0188181002200642bd8032802b039400980dd043e3362009c01307860042009c09901ba021c04d401181d202d400a808701ba00e400280110026511c05e4013810e0374009803d094a114c2078363010215ac08193810a8a1d6c3ce87cd0cbe199c3379183237600fc063810b06ba07f418c82bd21020162008c005002100f6a2380968073005404380dd0026001401c807b010a024402282a1009d00e61e480148023004c00a808701ba004402282e503a200ec05c802d854200b2008c015010e037400983e5012e02f401c8059054200440494015813203240028015007a031406e4015810a0054044808f00ea024204dc0c900f1004e00983cf0135004e04d80b50026034e04d808701ba511c06940ef88ae0172009c09b016a026c04380dd002612040788091010a46ac393872b2252454c282943b01dd03c61e4809a81df086c2b5883d0b060a7411c8b0b22464de2073d43b0145034e00980088137004c04c803101ce0604069821f01d215ec00c8cd9006700cc1b1821b07ca02048d581a10e4e1cac3cf850506e2026c88d40e98132039c069821b00260f9401b821f006634045ae8b590231034e04c80e70163086c064801307ca00dc069403d8066086c1f280370079004e04c80b10025007e01a801e81cf032406e80e51ad2511c65840c5802a511c0624013819202dc00940c9877e0322066c4b30be5032606483e5000a039c066803681cf051c02c40df800a0022064c3bf000500c607380df01d202dc078803123a2087c0198f49099e0f0c064403184360f947528031006e0f0c07740f181ba03c42079447196607c41e18cc281e3363c2678cb6819334dc5b98b6f023100f601e80c9023202f2035c66f116201aa04dc40d0826026a077cb6116ca046468940e98782037a073c3bf01bf039406f800881cb02dc00240e3878600d2070c2850521037606e80e1016a001a070cd6f01bb0f3406e40df899e006a06ec3c10005000600083d081b700040d340d78002093a067c0010e7903360008722819300045b440c780023b2a062c0011975030e0008efa817b000469640b980023dca055c0012081028e0008efc814300046ec409f800240b204ec0012061025e0008d2881230004685408f8002313a044c00118a502160008fe0810700047ed407b80023f7203cc0011db501de0008bf280e7000475e407180023be2037c0011dfd01b60008f0080c300045f7405d80023a6202dc001207901660008cfa80a700047d0404f80023e1a026c0011f4901260008ee8808f0004693403f800234c201ec00116d900ee0008f6e80730004678402d80023d1a011c0011ed9006e0008ea8802b00046de400d80023832005c0010162337a004c00119bd001e0008ef6800735b4000c3e7000a000401c800319b50006001801b19ba0f140008039018e00041ea800b0006016c00680971a660fcc3de80070e361d540048634801b00041ec800b0006016c0068ccf2a56082c67e83f30f7a1c6c3aa9330801b00041ec8003199254ac10580010766002c0018007021618d423e82bd19b21bb40fc400790e2002a000c00100b6000c0058cc909d63362000c01b000633741e280070002002c001805b00e6003467e84b70b7e34ec9e38cea801b12c4003c00b00b6000c89983ef000e1ef438d91290eaa0234006845f19b216fc2b7933103f6434c10781b4801b016c00583ef0f7a1c6c3aa80030012335401d91a519f900260ea820b26623362000c0010016031401140018002000c25883c51a710006004800b00060fcc3de87bb0e3641bc045800119d2422c664400997b6002c00d805b000654f41f787bd0f8644a48a9850500120eec2c085830c02337400a820b001a33a200ad52b19c6075422e8cd4801b00e400d805b046e195429f80f28013016c00583ef0f7a44cc004807f000649ec9228d028017002c00d800319b9002e005800300b60f24657926f1969002e00180a90586002c29d800d015200542ce8003197e2d2c5a78cb500b64b7c3de87552252114c25383d50ade41ec86982bf236e03c426a8663002e0d9c92088050416083c41b90cb2546020a00ac003197e016c2bd83e70b9e0054662400d878a02a4001805b001a32d42b78cbd09620fcc3de91290d9900360058003015233140068cb48047000c66c400d80b64a4c3e185050f7a44a41eb907b04264fe429f941e8017002c1ca800319c9002e001800b105a0f24660400b8006002c1e48cc5197e523c16193970a2a016c96f84a70f861eec28287b7017a1952005d3970a2a000c02d80a919823314a958079041632f432a84b10099000e01c801b001600fc01180031b763f4c0ec951d106645543e883d51c9e082c02194371fa1000e011803900b6000c0158c630e421c7438d9091225e1ef4006802d03b2324ca8e8833021245548ad929300de0a7c3af8bcb178e0c840078047009209d43bb86c90eba1e44110885106a500b601c8003001a008c0058e5700564eda006c05b0072000c631871d225e1c648358721228600ac011802d03b2324ca8e810922aa456c037829f07620ecc1ea875f04160c8400680470092160436490cb2a560754270812b18aa3164794808901fa)) (q (ReplayFast.packedGroup 6 0xd4024831d0d0e3c3c2f0860b090e005c05981ef019e26ba00bc0190292501401390db105a035424d816b002d01268fc82ad04ba096ca9685f7083213e406788891362112c4d4404582ca0bd416a847c805b4fbc08e94370292501401390db017648a49e380af003202a401a802d02ce058408f80ff22e6126c06382070d1a16bc06a92fb272e47e41ba8094805b0a4c86d80bf004a007405d80ed090211f416a802d040a0be48f584ff035a0adc0d4806d006302cc8e38966805b0b7447b88d5064600c43a087430ede1e5c580802d0d0e185c787860b11e623ec481814b0d9621940b588fc805b23dc18e890523f21b1c48140278032052405480af006a1aac1e291a322e605bc0b3802708fa0b3c32c80c7040e035c482890711ee00b435e80aa804f1aac8b98167094602bc0a480ad00320f1400484a1015200d4a1b928f008a009c0208377040a23e4007c003001e001a022c3c5041605cc022865f008f000c015808b0e3e425402e93f1000d0116a1a82bd000600ac0458721212207d40394019815e006200dc0af0035010e054803c807f4ddc16d833b014d00f605a800c807700cc02940378796002a019c08d0e4242449208173228641ec1db84d3032500060008d468063000409b40238002382200dc0011991006601a80cb00f1002e000800a802f005c44a8a510896291a00bc017112611145254017887e10f444d400d8002003200ac001006a002a009d48d00be4e4c2408e1b01b22c3445c898b054e113457c849516220cc400985f90bc2186430a8b0300aa2c3c34d8839103a1f9431b8b090a7642b49684013a72612fc91d40118002383a005c00b0019003e087805c8017001c008800f002a0014004806f0026060401580cb05ba002c07680a30ad6318c8b487210cda198c8a1909103d201cc109924102c64aa48aa8179063e449427a878f0f09002e03f80a318c61c64005804901de5142005c05d06fe028c6318721228607a438f90950a0a454c2b5802b22d219b40098181019600cc00581492a56130c105823722aa072c05288770b41002e038800b00e5004e00b806e801f0044037801500320014009800903fe00ac03985750426022c1c987210e22424484f800f02e61a740e494e080270014004802b002601cc2ba82130016022c390871d21221e840fc9183057a131403d40138026017200cc0050012005e6318721212201cc9b0801a8027043c0094015802a001c008806f018e00140048c630e42450c07340158152000c00380c7078e044c009c81700f100460548002801700ac1f0845323fe022c00b90768003002c00a80010022075c46780368017002c05a8012802b005405b800a802b0004018401380020052005c0130003038c00c80b50146006405a801907920064000800b013200ec1e68007004601e48c1803f0f4900ee01e807880471704352916b00ea4672000c00107920062000c043003e008c0638047005a1a3482484c9082e000458f402d8cd219bc04e402380160114023802300f6012c02740238032002c0218047003e1324824804d0046424c01d4023808a01a401181b1005901360fe841700022922021c0470086002a025c2a10105010e0228043000e00f4150807a807b01a401e80c2808f0f3400c4043809e1184026400b8016006604383bf003100fe8a1806d0cce434c03940398bc6499a019d49300d900be2b78072803300bc771802f0066022404380190b8600e200cc02f0066021c00c803f0d5e3b6201fc09900c900660218033005e0224043803f0982011c00c80851dc1011e021802f0066022401f804718c61c7c84a871d225e00ac02293c72272021479588b100d6197c3258fc0808f4f1c31a808d0e42450c8a98cf70422434c11c865f068e4522021c087005e00cc04c804300fa019402c4043805e00cc04480388033344468b84b3003100fe019802f00860224023803f1fe1011e025804722321eac38d85d718c633da025cfd507c6014488c87af0e5a4d2201cc0391dc100fe01f8fd0808f0f8c12c4043806600bc043807d008e20d40218ee3217a336c0258edf05423ae2025c0991fce0f8c3098036808f02dc0238d111fee3fbc7f4804505423e32023c0b70073021466d40198cce18cc00c40339ad200be04380330096021c0238033005e0f0401c402f805e012e1e09487221d00be01784610116443c885871d09a644bc59181c9192e0f04a424033808e021c0318033009613046b5882b0f3a460c6b7404b805e35ac1ef84bb0e1e1e741b7804b029d00ce031804700fa35bc019918280fb0f0404340338f3a00cc83787a907c64e64a628da280c735d403180472126358a031cd75010e023c2e184fb073220d429391bd07f20e2c031807d085202042d886ab170e515a03ec399237a170c1e0807d080a0ebc6b7408f808e11846b940478112339c044808f010e02441e091d1008d024640a809919ca01962e18064808f011c67e408f9962022605b808781be01a447040858056318c0ec81c680cb149c032883481031ab41fb83f5067e1272023ccbd0bae346a011c083013e011c849802280eb071488240599f9e175c7c4403f8bae3e2a01ec4610802336201cd1d11dd6175c75f40338f3a1e9c837918125ee073c6e74031802233a200ccb2b26fe2cb200ac0111aed004e03780118026) (q (ReplayFast.packedGroup 5 0x140018c9301850016000800500ae002c2e0806c800f003400380038086000a003c001000a003c003800b003e01b2003c009002e003c0388005002200d4631871d225e114c01580a300c2030c03b81d922aa12943ec8321050609ba002c00d0002005400080070146010c3338003005e0012008c001001500260038001879600041e28008800300340004009801a01e2002c00500ce0022000c0cb000100360578001800200348e88013002100360068022802f0394004400d877e0032000c03d0001004e1e0800c8013006c004400f8026003c011800f002e00f48e8800080270efc0094017801e00441e08013801a003e057800f00260f140054013801e01e401b80ca801f02a400b8013004202b48d180af001200640078167049100660a491a3015e02b400b80090026008424e86ab0d5a436c007c035000e028c001800f005601b4039856f22ad005e1e580af01960f1403c401380320f140a48027003250dc10594050152005c01f801322d602bc01a91f9003a00941028207005205bc41d4029815e00d402091f9001e00a418b8073000600cc0514029815e059415988cb235a4ee42ae8469000d0096012816505660c6c1b04025a5f60c54063401d8c161a1a009c0af006a004c8d180391e1e00740b781692632025200ec0a9015e005c00791a30026009c01a86870c2e17842f285dd00723c3c346865f007e02b400494370446501400e84a3008d007605780ad02920074102831110f6127424d822d2a16034407580c128ae258402d401d81b6058404a4013815e02a400b800f029200d4a1b8223280a02b400984c30d4a456492486f3068e0d7c1ae80290b56170407082070756220a009c0af00da02bc0548017001e50dc009816f02ca3c242d6896a802702bc0548017001e0524013803f003200d4a1b820b002616b42e68205040e010400e831702ce033404f803b014100760c7928f0941004e05780a9002e003c01a8013040e04a44804013804e005c01f80130632059c4c68a350d962972009d437168a16bc0a48759015e02a400b800f004e00fc00c80350446082ca0282050082457400985090aca07240ca831702ce1ba425983b70141004e05780ad029200c40b381610616007415d80e10756004a00ed05b251e126a00bc027003202bc01a943704460524a0280a9015a04749e390db01764fbc00e8025017e48a4022802d0216035c23e8017040a0be48f584ff035a0ad415b81a90e5e02cc024806d168a12541ba805e809313fc30f9141075213442fb4017815202bca028149286e088c013811d21b602ec9f78045005a035c0859229017e00949e380ad0032) (ReplayFast.packedGroup 0 0xd001e000400a8007002e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30948 : (runProg 6 (evenMask 217) (s30948,get4 s30948 0) p30948).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z4171 := (m.poolC true [13, 50] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4265 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4269 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4305 := (m.poolC true [19, 61] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 50, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [24, 58] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [24, 58] 1 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 20] [24] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 20] [58] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6033 := (m.poolC false [5, 9] [24] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [58] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 46] [58] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6169 := (m.poolC false [9, 12] [24] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6171 := (m.poolC false [9, 12] [58] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6181 := (m.poolC false [9, 20] [24] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6211 := (m.poolC false [9, 45] [58] 0 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6227 := (m.poolC false [9, 54] [58] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6349 := (m.poolC false [17, 20] [24] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 20] [58] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [58] 0 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 54] [58] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 46] [58] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 54] [58] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6655 := (m.poolC false [45, 46] [58] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h10 h22 h24 h36 h38 h44 h56 h72 h74 h80 h85 h102 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u103 := (R u102 (R u101 Z1889 101) 102)
  have u97 := (R u102 (R u101 Z1890 101) 102)
  have u109 := (R u102 (R u101 Z1891 101) 102)
  have u117 := (R u102 (R u101 Z1892 101) 102)
  have u69 := (R u102 (R u101 Z1893 101) 102)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s30948 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3818,Z7768,(R u1 Z3 1)⟩,⟨Z1140,Z5401,Z1140,Z1140⟩,⟨(R u57 Z2076 57),(R (R Z6222 u10 10) u74 74),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u57 Z2951 57),Z7036,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z4925,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u91 Z1383 91),(R Z5550 u36 36),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2382,Z6610,Z2382,Z2382⟩,⟨Z3199,Z7162,Z3199,Z3199⟩⟩,⟨⟨(R Z665 u69 69),(R (R Z5098 u22 22) u56 56),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1537,(R Z5774 u36 36),Z1537,Z1537⟩,⟨Z2578,(R Z6815 u85 85),Z2578,Z2578⟩,⟨Z3321,(R (R Z7271 u10 10) u74 74),Z3321,Z3321⟩⟩,⟨⟨Z883,Z5244,Z883,Z883⟩,⟨(R Z1787 u36 36),Z6030,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R (R Z2776 u22 22) u38 38) u56 56),Z6924,(R (R (R Z2776 u22 22) u38 38) u56 56),(R (R (R Z2776 u22 22) u38 38) u56 56)⟩,⟨Z3589,Z7564,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3862,Z7792,(R u65 Z25 65)⟩,⟨Z1174,(R Z5431 u22 22),Z1174,Z1174⟩,⟨Z2170,Z6378,Z2170,Z2170⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7062,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R Z324 u8 8),Z4979,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u27 Z1401 27),(R Z5634 u56 56),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R (R Z2434 u103 103) u109 109),Z6690,(R (R Z2434 u103 103) u109 109),(R (R Z2434 u103 103) u109 109)⟩,⟨Z3237,(R (R Z7187 u10 10) u74 74),Z3237,Z3237⟩⟩,⟨⟨(R u80 Z701 80),Z5124,(R u80 Z701 80),(R u80 Z701 80)⟩,⟨(R u27 Z1558 27),(R Z5819 u56 56),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2620,Z6853,Z2620,Z2620⟩,⟨Z3378,(R Z7329 u85 85),Z3378,Z3378⟩⟩,⟨⟨Z926,(R Z5314 u22 22),Z926,Z926⟩,⟨Z1860,Z6070,Z1860,Z1860⟩,⟨(R Z2828 u56 56),(R Z6961 u85 85),(R Z2828 u56 56),(R Z2828 u56 56)⟩,⟨Z3635,(R Z7606 u85 85),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3892,Z7816,(R u65 Z71 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z5470 u22 22) u36 36),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u44 Z2229 44),Z6512,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨Z3100,(R Z7101 u85 85),Z3100,Z3100⟩⟩,⟨⟨(R Z455 u74 74),Z5022,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1455,Z5699,Z1455,Z1455⟩,⟨(R u80 Z2470 80),Z6727,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3271,(R (R (R Z7222 u10 10) u74 74) u85 85),Z3271,Z3271⟩⟩,⟨⟨(R u80 Z754 80),(R (R Z5153 u36 36) u56 56),(R u80 Z754 80),(R u80 Z754 80)⟩,⟨(R u91 Z1597 91),(R Z5869 u56 56),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2656,Z6877,Z2656,Z2656⟩,⟨Z3463,Z7391,Z3463,Z3463⟩⟩,⟨⟨(R u91 Z971 91),Z5335,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u102 (R u101 Z1933 101) 102),Z6114,(R u102 (R u101 Z1933 101) 102),(R u102 (R u101 Z1933 101) 102)⟩,⟨Z2890,Z6996,Z2890,Z2890⟩,⟨Z3692,Z7693,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4904,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1351,(R (R Z5505 u22 22) u56 56),Z1351,Z1351⟩,⟨Z2333,Z6566,Z2333,Z2333⟩,⟨Z3160,Z7139,Z3160,Z3160⟩⟩,⟨⟨(R u44 Z574 44),Z5075,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1503,(R Z5748 u56 56),Z1503,Z1503⟩,⟨Z2552,(R (R Z6758 u10 10) u74 74),Z2552,Z2552⟩,⟨Z3299,(R (R Z7253 u10 10) u74 74),Z3299,Z3299⟩⟩,⟨⟨(R u80 (R u72 Z814 72) 80),(R Z5183 u56 56),(R u80 (R u72 Z814 72) 80),(R u80 (R u72 Z814 72) 80)⟩,⟨(R Z1654 u88 88),Z5989,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2692,(R (R Z6901 u10 10) u74 74),Z2692,Z2692⟩,⟨Z3545,Z7531,Z3545,Z3545⟩⟩,⟨⟨Z1025,Z5362,Z1025,Z1025⟩,⟨(R u37 Z1972 37),(R (R Z6178 u10 10) u74 74),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 Z2932 121),Z7014,(R u121 Z2932 121),(R u121 Z2932 121)⟩,⟨Z3778,Z7745,Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3825,Z7773,(R u1 Z7 1)⟩,⟨(R Z1147 u88 88),Z5407,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R (R Z2112 u97 97) u109 109),(R (R Z6230 u10 10) u74 74),(R (R Z2112 u97 97) u109 109),(R (R Z2112 u97 97) u109 109)⟩,⟨(R u57 Z2956 57),(R (R Z7043 u10 10) u74 74),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),(R Z4937 u22 22),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u91 Z1388 91),(R Z5588 u36 36),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2398,Z6618,Z2398,Z2398⟩,⟨Z3206,Z7167,Z3206,Z3206⟩⟩,⟨⟨(R (R Z670 u69 69) u109 109),Z5102,(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,⟨Z1541,(R (R Z5779 u36 36) u56 56),Z1541,Z1541⟩,⟨Z2583,Z6839,Z2583,Z2583⟩,⟨Z3337,(R (R Z7282 u10 10) u74 74),Z3337,Z3337⟩⟩,⟨⟨Z910,Z5255,Z910,Z910⟩,⟨Z1811,(R (R Z6035 u10 10) u74 74),Z1811,Z1811⟩,⟨(R u102 Z2791 102),Z6930,(R u102 Z2791 102),(R u102 Z2791 102)⟩,⟨Z3596,(R Z7591 u85 85),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z35,Z3873,Z7803,Z35⟩,⟨(R (R Z1196 u85 85) u88 88),(R Z5443 u22 22),(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨Z2207,Z6398,Z2207,Z2207⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7085,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4993,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u91 Z1421 91),(R Z5648 u56 56),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2438,Z6704,Z2438,Z2438⟩,⟨Z3247,(R (R Z7207 u10 10) u74 74),Z3247,Z3247⟩⟩,⟨⟨(R Z722 u74 74),Z5131,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R u27 Z1565 27),Z5844,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2627,Z6858,Z2627,Z2627⟩,⟨Z3385,Z7357,Z3385,Z3385⟩⟩,⟨⟨Z931,(R Z5318 u22 22),Z931,Z931⟩,⟨(R Z1868 u108 108),Z6083,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2837,(R Z6966 u85 85),Z2837,Z2837⟩,⟨Z3642,(R Z7610 u85 85),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4267,Z7836,(R u1 Z91 1)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5474 u22 22),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u44 Z2236 44),Z6534,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨Z3105,Z7118,Z3105,Z3105⟩⟩,⟨⟨(R u27 Z522 27),(R Z5038 u56 56),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1470,(R (R Z5713 u36 36) u56 56),Z1470,Z1470⟩,⟨(R Z2482 u108 108),(R (R Z6731 u10 10) u74 74),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3280,(R (R Z7239 u10 10) u74 74),Z3280,Z3280⟩⟩,⟨⟨(R u80 Z759 80),Z5162,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u24 Z1608 24),Z5899,(R u24 Z1608 24),(R u24 Z1608 24)⟩,⟨(R (R Z2673 u36 36) u56 56),Z6885,(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩,⟨Z3495,(R Z7495 u85 85),Z3495,Z3495⟩⟩,⟨⟨Z989,Z5340,Z989,Z989⟩,⟨(R u102 (R u101 Z1938 101) 102),Z6130,(R u102 (R u101 Z1938 101) 102),(R u102 (R u101 Z1938 101) 102)⟩,⟨Z2897,Z7000,Z2897,Z2897⟩,⟨Z3727,Z7703,Z3727,Z3727⟩⟩⟩,⟨⟨⟨Z141,Z4908,Z141,Z141⟩,⟨(R Z1357 u74 74),Z5509,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2341,Z6577,Z2341,Z2341⟩,⟨Z3173,Z7143,Z3173,Z3173⟩⟩,⟨⟨(R u80 Z608 80),Z5082,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1510,(R Z5754 u36 36),Z1510,Z1510⟩,⟨Z2557,(R (R Z6762 u10 10) u74 74),Z2557,Z2557⟩,⟨Z3304,(R (R Z7257 u10 10) u74 74),Z3304,Z3304⟩⟩,⟨⟨(R u80 (R u72 Z820 72) 80),(R Z5189 u56 56),(R u80 (R u72 Z820 72) 80),(R u80 (R u72 Z820 72) 80)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5997,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2699,(R (R Z6907 u10 10) u74 74),Z2699,Z2699⟩,⟨Z3551,Z7537,Z3551,Z3551⟩⟩,⟨⟨Z1035,Z5371,Z1035,Z1035⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R Z6194 u10 10) u74 74),(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,⟨(R u121 Z2938 121),Z7024,(R u121 Z2938 121),(R u121 Z2938 121)⟩,⟨Z3787,Z7755,Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3837,Z7783,(R u1 Z11 1)⟩,⟨(R u24 Z1151 24),Z5415,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R u44 Z2129 44),(R Z6351 u85 85),(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨(R u121 Z2976 121),(R (R Z7048 u10 10) u74 74),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u72 Z285 72),(R (R Z4956 u22 22) u36 36),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u91 Z1393 91),Z5595,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2406,Z6626,Z2406,Z2406⟩,⟨Z3210,(R (R (R Z7175 u10 10) u74 74) u85 85),Z3210,Z3210⟩⟩,⟨⟨Z681,Z5112,Z681,Z681⟩,⟨Z1546,(R (R Z5785 u36 36) u56 56),Z1546,Z1546⟩,⟨Z2588,Z6844,Z2588,Z2588⟩,⟨Z3352,(R (R Z7286 u10 10) u74 74),Z3352,Z3352⟩⟩,⟨⟨Z916,Z5285,Z916,Z916⟩,⟨(R (R Z1817 u97 97) u103 103),(R Z6052 u85 85),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R u102 Z2795 102),Z6950,(R u102 Z2795 102),(R u102 Z2795 102)⟩,⟨Z3614,(R Z7595 u85 85),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3879,Z7807,(R u1 Z41 1)⟩,⟨(R u24 Z1206 24),(R (R Z5454 u22 22) u36 36),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R Z2217 u108 108),(R Z6426 u85 85),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u44 Z3066 44),Z7090,(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4999,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u91 Z1425 91),(R Z5665 u36 36),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u44 Z2446 44),(R (R Z6714 u10 10) u74 74),(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3260,(R (R Z7212 u10 10) u74 74),Z3260,Z3260⟩⟩,⟨⟨Z744,Z5141,Z744,Z744⟩,⟨(R u27 Z1572 27),Z5850,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2639,Z6862,Z2639,Z2639⟩,⟨Z3437,Z7371,Z3437,Z3437⟩⟩,⟨⟨Z935,(R Z5324 u22 22),Z935,Z935⟩,⟨(R u37 Z1879 37),Z6087,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R (R Z2853 u103 103) u117 117),(R Z6970 u85 85),(R (R Z2853 u103 103) u117 117),(R (R Z2853 u103 103) u117 117)⟩,⟨Z3661,(R Z7620 u85 85),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4303,Z7841,(R u1 Z101 1)⟩,⟨Z1307,(R Z5485 u22 22),Z1307,Z1307⟩,⟨(R u44 (R Z2249 u36 36) 44),Z6538,(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨(R u57 Z3117 57),Z7129,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R u91 Z548 91),(R Z5051 u56 56),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1489,Z5733,Z1489,Z1489⟩,⟨(R (R Z2537 u97 97) u117 117),Z6743,(R (R Z2537 u97 97) u117 117),(R (R Z2537 u97 97) u117 117)⟩,⟨(R Z3290 u56 56),(R (R Z7244 u10 10) u74 74),(R Z3290 u56 56),(R Z3290 u56 56)⟩⟩,⟨⟨Z776,(R Z5174 u56 56),Z776,Z776⟩,⟨(R u24 Z1624 24),Z5958,(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨Z2681,Z6892,Z2681,Z2681⟩,⟨Z3515,(R Z7500 u85 85),Z3515,Z3515⟩⟩,⟨⟨(R u24 Z1001 24),Z5350,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u102 Z1957 102),Z6146,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R Z2909 u88 88),Z7005,(R Z2909 u88 88),(R Z2909 u88 88)⟩,⟨Z3746,Z7736,Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z4914,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u27 Z1368 27),Z5527,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R Z2350 u38 38),Z6586,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3180,Z7148,Z3180,Z3180⟩⟩,⟨⟨Z622,Z5086,Z622,Z622⟩,⟨Z1519,(R Z5761 u36 36),Z1519,Z1519⟩,⟨Z2561,Z6798,Z2561,Z2561⟩,⟨Z3310,(R (R Z7262 u10 10) u74 74),Z3310,Z3310⟩⟩,⟨⟨(R u80 Z826 80),Z5196,(R u80 Z826 80),(R u80 Z826 80)⟩,⟨(R (R Z1735 u36 36) u38 38),Z6006,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u37 Z2712 37),(R (R Z6912 u10 10) u74 74),(R u37 Z2712 37),(R u37 Z2712 37)⟩,⟨Z3568,Z7542,Z3568,Z3568⟩⟩,⟨⟨(R Z1040 u88 88),(R Z5377 u36 36),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R Z6202 u10 10) u74 74),(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R (R Z2036 u8 8) u36 36) u56 56)⟩,⟨(R u121 Z2942 121),Z7028,(R u121 Z2942 121),(R u121 Z2942 121)⟩,⟨Z3794,Z7760,Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3858,Z7787,(R u1 Z18 1)⟩,⟨(R u24 Z1156 24),(R Z5424 u22 22),(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨(R (R Z2166 u74 74) u108 108),Z6367,(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,⟨(R u121 Z2980 121),(R (R Z7052 u10 10) u74 74),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z300,(R (R Z4962 u22 22) u56 56),Z300,Z300⟩,⟨(R u27 Z1397 27),(R Z5615 u36 36),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R (R Z2429 u103 103) u109 109),Z6655,(R (R Z2429 u103 103) u109 109),(R (R Z2429 u103 103) u109 109)⟩,⟨Z3233,(R (R Z7180 u10 10) u74 74),Z3233,Z3233⟩⟩,⟨⟨(R Z695 u16 16),Z5120,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1550,Z5793,Z1550,Z1550⟩,⟨Z2615,Z6848,Z2615,Z2615⟩,⟨Z3372,(R (R Z7291 u10 10) u74 74),Z3372,Z3372⟩⟩,⟨⟨Z922,Z5296,Z922,Z922⟩,⟨Z1850,Z6065,Z1850,Z1850⟩,⟨(R u102 Z2799 102),Z6956,(R u102 Z2799 102),(R u102 Z2799 102)⟩,⟨Z3619,(R Z7600 u85 85),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3883,Z7812,(R u65 Z64 65)⟩,⟨(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u56 56),(R Z5462 u22 22),(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u56 56),(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u56 56)⟩,⟨Z2222,(R Z6446 u85 85),Z2222,Z2222⟩,⟨Z3089,Z7094,Z3089,Z3089⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),(R (R Z5017 u36 36) u56 56),(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨(R u91 Z1430 91),Z5675,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2459 u16 16),Z6722,(R Z2459 u16 16),(R Z2459 u16 16)⟩,⟨Z3265,(R (R (R Z7217 u10 10) u74 74) u85 85),Z3265,Z3265⟩⟩,⟨⟨(R Z749 u16 16),Z5147,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u91 Z1590 91),(R Z5857 u56 56),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2646,Z6872,Z2646,Z2646⟩,⟨Z3451,Z7376,Z3451,Z3451⟩⟩,⟨⟨(R u27 Z954 27),Z5329,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 Z1883 37),Z6094,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R (R Z2858 u103 103) u117 117),Z6988,(R (R Z2858 u103 103) u117 117),(R (R Z2858 u103 103) u117 117)⟩,⟨Z3670,(R Z7624 u85 85),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4407 u56 56),Z7849,(R u65 Z117 65)⟩,⟨(R Z1331 u10 10),(R Z5491 u22 22),(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R u37 Z2287 37),Z6551,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u121 Z3138 121),Z7134,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u91 Z557 91),Z5066,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1498 u85 85),Z5737,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2545,(R (R (R Z6751 u10 10) u74 74) u85 85),Z2545,Z2545⟩,⟨Z3294,(R (R Z7248 u10 10) u74 74),Z3294,Z3294⟩⟩,⟨⟨(R u80 (R u72 Z808 72) 80),Z5178,(R u80 (R u72 Z808 72) 80),(R u80 (R u72 Z808 72) 80)⟩,⟨(R u80 Z1644 80),(R Z5977 u85 85),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2686,Z6897,Z2686,Z2686⟩,⟨Z3524,Z7526,Z3524,Z3524⟩⟩,⟨⟨(R u24 Z1008 24),Z5357,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u37 Z1962 37),Z6166,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u57 Z2925 57),Z7010,(R u57 Z2925 57),(R u57 Z2925 57)⟩,⟨Z3758,Z7740,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u72 Z186 72),Z4919,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u91 Z1379 91),(R Z5545 u36 36),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u102 Z2366 102),Z6605,(R u102 Z2366 102),(R u102 Z2366 102)⟩,⟨Z3188,Z7158,Z3188,Z3188⟩⟩,⟨⟨Z642,(R (R Z5092 u22 22) u36 36),Z642,Z642⟩,⟨Z1531,(R (R Z5770 u36 36) u56 56),Z1531,Z1531⟩,⟨Z2570,(R Z6809 u85 85),Z2570,Z2570⟩,⟨Z3314,(R (R Z7267 u10 10) u74 74),Z3314,Z3314⟩⟩,⟨⟨(R u1 Z849 1),(R (R Z5218 u22 22) u56 56),(R u1 Z849 1),(R u1 Z849 1)⟩,⟨Z1752,Z6018,Z1752,Z1752⟩,⟨(R u37 Z2720 37),(R (R Z6916 u10 10) u74 74),(R u37 Z2720 37),(R u37 Z2720 37)⟩,⟨Z3574,Z7552,Z3574,Z3574⟩⟩,⟨⟨(R Z1066 u22 22),Z5397,(R Z1066 u22 22),(R Z1066 u22 22)⟩,⟨Z2054,(R (R Z6210 u10 10) u74 74),Z2054,Z2054⟩,⟨Z2946,Z7032,Z2946,Z2946⟩,⟨Z3813,Z7764,Z3813,Z3813⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3820,Z7770,(R u1 Z4 1)⟩,⟨(R (R Z1143 u85 85) u88 88),Z5402,(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,⟨Z2086,(R (R Z6225 u10 10) u74 74),Z2086,Z2086⟩,⟨(R u57 Z2953 57),(R (R Z7039 u10 10) u74 74),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z4930,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u91 Z1384 91),Z5552,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2385,Z6612,Z2385,Z2385⟩,⟨Z3200,Z7163,Z3200,Z3200⟩⟩,⟨⟨(R (R Z666 u69 69) u109 109),(R Z5099 u22 22),(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,⟨Z1538,(R (R Z5775 u36 36) u56 56),Z1538,Z1538⟩,⟨Z2580,(R Z6816 u85 85),Z2580,Z2580⟩,⟨Z3322,(R (R Z7279 u10 10) u74 74),Z3322,Z3322⟩⟩,⟨⟨Z898,Z5249,Z898,Z898⟩,⟨(R Z1788 u36 36),Z6031,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R (R Z2777 u22 22) u38 38) u56 56),Z6927,(R (R (R Z2777 u22 22) u38 38) u56 56),(R (R (R Z2777 u22 22) u38 38) u56 56)⟩,⟨Z3591,Z7566,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3864,Z7793,(R u65 Z26 65)⟩,⟨Z1193,(R Z5432 u22 22),Z1193,Z1193⟩,⟨(R u44 Z2171 44),Z6390,(R u44 Z2171 44),(R u44 Z2171 44)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7065,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u72 Z332 72),(R Z4987 u56 56),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u27 Z1402 27),Z5636,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2435,Z6694,Z2435,Z2435⟩,⟨Z3239,(R (R (R Z7202 u10 10) u74 74) u85 85),Z3239,Z3239⟩⟩,⟨⟨(R u80 Z711 80),Z5125,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u27 Z1559 27),Z5820,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2621,Z6854,Z2621,Z2621⟩,⟨Z3380,Z7344,Z3380,Z3380⟩⟩,⟨⟨Z927,(R Z5315 u22 22),Z927,Z927⟩,⟨(R Z1865 u108 108),Z6071,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R Z2829 u56 56),(R Z6962 u85 85),(R Z2829 u56 56),(R Z2829 u56 56)⟩,⟨Z3637,(R Z7607 u85 85),Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z88,Z4171,Z7833,Z88⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z5471 u22 22) u36 36),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u44 Z2230 44),Z6518,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R Z3101 u108 108),(R Z7102 u85 85),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z512,Z5026,Z512,Z512⟩,⟨Z1461,Z5705,Z1461,Z1461⟩,⟨(R u80 Z2471 80),Z6728,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3274,(R (R (R Z7224 u10 10) u74 74) u85 85),Z3274,Z3274⟩⟩,⟨⟨(R u80 Z755 80),(R Z5155 u36 36),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u91 Z1598 91),(R Z5870 u56 56),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2662,Z6880,Z2662,Z2662⟩,⟨Z3465,Z7394,Z3465,Z3465⟩⟩,⟨⟨(R u91 Z977 91),Z5337,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u102 (R u101 Z1934 101) 102),(R Z6118 u85 85),(R u102 (R u101 Z1934 101) 102),(R u102 (R u101 Z1934 101) 102)⟩,⟨Z2891,Z6997,Z2891,Z2891⟩,⟨Z3694,Z7695,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4905,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1354 u74 74),(R Z5506 u22 22),(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨Z2335,Z6568,Z2335,Z2335⟩,⟨Z3166,Z7140,Z3166,Z3166⟩⟩,⟨⟨(R u44 Z585 44),Z5076,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1504,(R Z5749 u56 56),Z1504,Z1504⟩,⟨Z2553,(R (R Z6759 u10 10) u74 74),Z2553,Z2553⟩,⟨Z3301,(R (R Z7254 u10 10) u74 74),Z3301,Z3301⟩⟩,⟨⟨(R u80 Z816 80),Z5184,(R u80 Z816 80),(R u80 Z816 80)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5990,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2694,(R (R Z6903 u10 10) u74 74),Z2694,Z2694⟩,⟨Z3546,Z7533,Z3546,Z3546⟩⟩,⟨⟨Z1029,Z5366,Z1029,Z1029⟩,⟨(R u37 Z1973 37),(R (R (R Z6181 u10 10) u74 74) u85 85),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z2933 121),Z7015,(R u121 Z2933 121),(R u121 Z2933 121)⟩,⟨Z3780,Z7746,Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3830,Z7774,(R u1 Z8 1)⟩,⟨Z1148,(R Z5408 u56 56),Z1148,Z1148⟩,⟨Z2117,Z6250,Z2117,Z2117⟩,⟨(R u121 Z2973 121),(R (R Z7044 u10 10) u74 74),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R (R (R Z270 u8 8) u22 22) u38 38),Z4940,(R (R (R Z270 u8 8) u22 22) u38 38),(R (R (R Z270 u8 8) u22 22) u38 38)⟩,⟨(R u91 Z1389 91),Z5589,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2401,Z6620,Z2401,Z2401⟩,⟨Z3207,Z7170,Z3207,Z3207⟩⟩,⟨⟨Z671,(R Z5105 u36 36),Z671,Z671⟩,⟨Z1543,(R Z5780 u36 36),Z1543,Z1543⟩,⟨Z2585,Z6840,Z2585,Z2585⟩,⟨Z3339,(R (R Z7283 u10 10) u74 74),Z3339,Z3339⟩⟩,⟨⟨Z911,(R (R Z5273 u36 36) u56 56),Z911,Z911⟩,⟨(R (R Z1812 u97 97) u103 103),Z6038,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨Z2792,Z6931,Z2792,Z2792⟩,⟨Z3602,(R Z7592 u85 85),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3874,Z7804,(R u1 Z36 1)⟩,⟨(R (R Z1197 u85 85) u88 88),(R (R Z5444 u22 22) u36 36),(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨Z2209,(R Z6410 u85 85),Z2209,Z2209⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7086,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u72 Z383 72),Z4995,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u91 Z1422 91),Z5650,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u44 Z2440 44),Z6706,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3251,(R (R Z7209 u10 10) u74 74),Z3251,Z3251⟩⟩,⟨⟨Z724,Z5136,Z724,Z724⟩,⟨(R u27 Z1566 27),(R Z5847 u56 56),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2630,Z6859,Z2630,Z2630⟩,⟨Z3388,Z7358,Z3388,Z3388⟩⟩,⟨⟨Z932,(R Z5320 u22 22),Z932,Z932⟩,⟨(R Z1869 u108 108),Z6084,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2839,(R Z6967 u85 85),Z2839,Z2839⟩,⟨Z3644,(R Z7611 u85 85),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4269,Z7837,(R u1 Z92 1)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5478 u22 22),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u44 Z2239 44),Z6535,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u57 Z3106 57),Z7119,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u27 Z524 27),Z5039,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨Z1476,(R Z5714 u36 36),Z1476,Z1476⟩,⟨(R u57 Z2490 57),Z6739,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3283,(R (R Z7240 u10 10) u74 74),Z3283,Z3283⟩⟩,⟨⟨(R u80 Z760 80),(R Z5168 u56 56),(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u24 Z1615 24),Z5953,(R u24 Z1615 24),(R u24 Z1615 24)⟩,⟨Z2674,Z6887,Z2674,Z2674⟩,⟨Z3496,(R Z7496 u85 85),Z3496,Z3496⟩⟩,⟨⟨(R u24 Z995 24),Z5341,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u102 (R u101 Z1939 101) 102),Z6131,(R u102 (R u101 Z1939 101) 102),(R u102 (R u101 Z1939 101) 102)⟩,⟨Z2899,Z7001,Z2899,Z2899⟩,⟨Z3732,Z7719,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z4909,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R Z1358 u74 74),Z5523,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2342,Z6579,Z2342,Z2342⟩,⟨Z3174,Z7144,Z3174,Z3174⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z5083,(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨Z1512,(R (R Z5757 u36 36) u56 56),Z1512,Z1512⟩,⟨Z2558,Z6773,Z2558,Z2558⟩,⟨Z3305,(R (R Z7259 u10 10) u74 74),Z3305,Z3305⟩⟩,⟨⟨(R u80 (R u72 Z821 72) 80),Z5190,(R u80 (R u72 Z821 72) 80),(R u80 (R u72 Z821 72) 80)⟩,⟨Z1712,Z5998,Z1712,Z1712⟩,⟨(R u37 Z2703 37),(R (R Z6908 u10 10) u74 74),(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3563,Z7538,Z3563,Z3563⟩⟩,⟨⟨(R Z1036 u88 88),Z5372,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R Z6198 u10 10) u74 74),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R u121 Z2939 121),Z7025,(R u121 Z2939 121),(R u121 Z2939 121)⟩,⟨Z3789,Z7757,Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3839,Z7784,(R u1 Z15 1)⟩,⟨(R u24 Z1152 24),Z5416,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R u44 Z2131 44),Z6358,(R u44 Z2131 44),(R u44 Z2131 44)⟩,⟨(R u121 Z2977 121),(R (R Z7049 u10 10) u74 74),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u72 Z287 72),(R Z4957 u22 22),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1394,Z5596,Z1394,Z1394⟩,⟨Z2407,Z6627,Z2407,Z2407⟩,⟨Z3211,(R (R Z7177 u10 10) u74 74),Z3211,Z3211⟩⟩,⟨⟨Z691,Z5115,Z691,Z691⟩,⟨Z1547,(R Z5787 u36 36),Z1547,Z1547⟩,⟨Z2589,Z6845,Z2589,Z2589⟩,⟨Z3353,(R (R Z7287 u10 10) u74 74),Z3353,Z3353⟩⟩,⟨⟨Z918,Z5292,Z918,Z918⟩,⟨Z1845,Z6058,Z1845,Z1845⟩,⟨(R u102 Z2796 102),Z6951,(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3615,(R Z7596 u85 85),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3880,Z7808,(R u1 Z42 1)⟩,⟨(R u24 (R (R Z1222 u8 8) u22 22) 24),(R Z5457 u22 22),(R u24 (R (R Z1222 u8 8) u22 22) 24),(R u24 (R (R Z1222 u8 8) u22 22) 24)⟩,⟨(R Z2219 u108 108),(R Z6434 u85 85),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u44 Z3069 44),Z7091,(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨(R u72 Z392 72),Z5000,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u91 Z1427 91),(R (R Z5668 u36 36) u56 56),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u44 Z2447 44),Z6717,(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3262,(R (R Z7213 u10 10) u74 74),Z3262,Z3262⟩⟩,⟨⟨(R Z745 u16 16),(R Z5144 u56 56),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u91 Z1580 91),Z5851,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2642,Z6869,Z2642,Z2642⟩,⟨Z3441,Z7372,Z3441,Z3441⟩⟩,⟨⟨(R u27 Z938 27),(R Z5326 u22 22),(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R u37 Z1880 37),Z6089,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R (R Z2855 u103 103) u117 117),Z6982,(R (R Z2855 u103 103) u117 117),(R (R Z2855 u103 103) u117 117)⟩,⟨Z3663,(R Z7621 u85 85),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4305,Z7842,(R u1 Z104 1)⟩,⟨(R Z1328 u10 10),(R Z5488 u22 22),(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R u37 Z2278 37),Z6539,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 Z3118 57),Z7131,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u91 Z550 91),(R Z5052 u56 56),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R Z1494 u85 85),(R Z5734 u56 56),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2541,Z6745,Z2541,Z2541⟩,⟨Z3291,(R (R Z7245 u10 10) u74 74),Z3291,Z3291⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z5175,(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨(R Z1629 u16 16),(R (R Z5961 u10 10) u74 74),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨Z2682,Z6893,Z2682,Z2682⟩,⟨Z3517,Z7522,Z3517,Z3517⟩⟩,⟨⟨(R u24 Z1002 24),Z5351,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u37 Z1959 37),Z6154,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R Z2910 u88 88),Z7006,(R Z2910 u88 88),(R Z2910 u88 88)⟩,⟨Z3749,Z7737,Z3749,Z3749⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z4916,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R u27 Z1372 27),Z5529,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R Z2351 u38 38),Z6588,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3181,Z7149,Z3181,Z3181⟩⟩,⟨⟨Z628,(R Z5089 u22 22),Z628,Z628⟩,⟨(R Z1526 u22 22),(R (R Z5764 u36 36) u56 56),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨Z2563,Z6801,Z2563,Z2563⟩,⟨Z3311,(R (R Z7263 u10 10) u74 74),Z3311,Z3311⟩⟩,⟨⟨Z830,Z5201,Z830,Z830⟩,⟨(R Z1737 u38 38),Z6007,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u37 Z2714 37),(R (R Z6913 u10 10) u74 74),(R u37 Z2714 37),(R u37 Z2714 37)⟩,⟨Z3569,Z7543,Z3569,Z3569⟩⟩,⟨⟨(R Z1041 u88 88),(R (R Z5378 u36 36) u56 56),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R Z6203 u10 10) u74 74),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R u121 Z2943 121),Z7029,(R u121 Z2943 121),(R u121 Z2943 121)⟩,⟨Z3799,Z7761,Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3859,Z7788,(R u65 Z19 65)⟩,⟨(R u24 Z1158 24),(R Z5426 u22 22),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R (R Z2167 u74 74) u108 108),Z6369,(R (R Z2167 u74 74) u108 108),(R (R Z2167 u74 74) u108 108)⟩,⟨(R u121 Z2981 121),Z7058,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z321 u8 8),(R Z4963 u22 22),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u27 Z1398 27),(R Z5616 u36 36),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R (R Z2430 u103 103) u109 109),Z6666,(R (R Z2430 u103 103) u109 109),(R (R Z2430 u103 103) u109 109)⟩,⟨Z3234,(R (R Z7182 u10 10) u74 74),Z3234,Z3234⟩⟩,⟨⟨(R (R Z697 u10 10) u16 16),Z5121,(R (R Z697 u10 10) u16 16),(R (R Z697 u10 10) u16 16)⟩,⟨Z1551,(R Z5798 u56 56),Z1551,Z1551⟩,⟨Z2616,Z6850,Z2616,Z2616⟩,⟨Z3373,(R (R Z7292 u10 10) u74 74),Z3373,Z3373⟩⟩,⟨⟨Z923,(R Z5307 u56 56),Z923,Z923⟩,⟨Z1851,Z6066,Z1851,Z1851⟩,⟨(R Z2801 u117 117),Z6957,(R Z2801 u117 117),(R Z2801 u117 117)⟩,⟨Z3620,(R Z7601 u85 85),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3886,Z7813,(R u65 Z65 65)⟩,⟨(R (R u24 (R Z1226 u8 8) 24) u56 56),(R Z5463 u22 22),(R (R u24 (R Z1226 u8 8) 24) u56 56),(R (R u24 (R Z1226 u8 8) 24) u56 56)⟩,⟨(R u44 Z2224 44),Z6494,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨Z3093,(R Z7097 u85 85),Z3093,Z3093⟩⟩,⟨⟨(R u65 Z443 65),(R Z5018 u36 36),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1446,Z5688,Z1446,Z1446⟩,⟨Z2463,Z6723,Z2463,Z2463⟩,⟨Z3267,(R (R (R Z7218 u10 10) u74 74) u85 85),Z3267,Z3267⟩⟩,⟨⟨(R u80 Z751 80),(R Z5148 u36 36),(R u80 Z751 80),(R u80 Z751 80)⟩,⟨(R u91 Z1591 91),(R Z5858 u56 56),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2647,Z6873,Z2647,Z2647⟩,⟨Z3452,Z7383,Z3452,Z3452⟩⟩,⟨⟨(R u91 Z964 91),(R Z5330 u36 36),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u37 Z1885 37),Z6098,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2886,Z6992,Z2886,Z2886⟩,⟨Z3689,(R Z7629 u85 85),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4573 u36 36) u56 56),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1344,(R Z5492 u22 22),Z1344,Z1344⟩,⟨(R u37 Z2290 37),Z6552,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 Z3144 121),Z7135,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u91 Z558 91),Z5067,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R Z1499 u85 85),(R Z5739 u56 56),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2547,(R (R Z6754 u10 10) u74 74),Z2547,Z2547⟩,⟨Z3295,(R (R Z7249 u10 10) u74 74),Z3295,Z3295⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R Z5179 u56 56),(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨Z1645,(R Z5978 u85 85),Z1645,Z1645⟩,⟨Z2688,Z6898,Z2688,Z2688⟩,⟨Z3525,Z7528,Z3525,Z3525⟩⟩,⟨⟨Z1013,Z5358,Z1013,Z1013⟩,⟨(R u37 Z1969 37),(R (R Z6169 u10 10) u74 74),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u57 Z2929 57),Z7011,(R u57 Z2929 57),(R u57 Z2929 57)⟩,⟨Z3763,Z7742,Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z187,Z4921,Z187,Z187⟩,⟨(R u91 Z1380 91),(R Z5546 u36 36),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2367,Z6606,Z2367,Z2367⟩,⟨Z3193,Z7159,Z3193,Z3193⟩⟩,⟨⟨Z643,(R Z5093 u22 22),Z643,Z643⟩,⟨Z1532,(R Z5771 u36 36),Z1532,Z1532⟩,⟨Z2571,(R Z6810 u85 85),Z2571,Z2571⟩,⟨Z3315,(R (R Z7268 u10 10) u74 74),Z3315,Z3315⟩⟩,⟨⟨(R u65 Z859 65),Z5228,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u102 Z1755 102),Z6022,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2753,(R Z6919 u85 85),Z2753,Z2753⟩,⟨Z3575,Z7554,Z3575,Z3575⟩⟩,⟨⟨(R Z1067 u22 22),Z5398,(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨(R u72 Z2056 72),(R (R Z6211 u10 10) u74 74),(R u72 Z2056 72),(R u72 Z2056 72)⟩,⟨(R u57 Z2947 57),Z7033,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z3814,Z7765,Z3814,Z3814⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3823,Z7771,(R u1 Z5 1)⟩,⟨(R (R Z1144 u85 85) u88 88),(R Z5404 u56 56),(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨(R u121 Z2093 121),(R (R Z6226 u10 10) u74 74),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2954 57),(R (R (R Z7040 u10 10) u74 74) u85 85),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u37 (R u1 Z213 1) 37),Z4932,(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,⟨(R u91 Z1385 91),(R Z5555 u56 56),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2389,Z6614,Z2389,Z2389⟩,⟨Z3202,Z7164,Z3202,Z3202⟩⟩,⟨⟨(R (R Z668 u69 69) u109 109),(R Z5100 u22 22),(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,⟨Z1539,(R Z5776 u36 36),Z1539,Z1539⟩,⟨Z2581,Z6830,Z2581,Z2581⟩,⟨Z3326,(R (R Z7280 u10 10) u74 74),Z3326,Z3326⟩⟩,⟨⟨(R Z904 u22 22),Z5251,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1791,(R (R Z6033 u10 10) u74 74),Z1791,Z1791⟩,⟨(R (R (R Z2779 u22 22) u38 38) u56 56),Z6928,(R (R (R Z2779 u22 22) u38 38) u56 56),(R (R (R Z2779 u22 22) u38 38) u56 56)⟩,⟨Z3593,(R Z7588 u85 85),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3866,Z7794,(R u65 Z31 65)⟩,⟨Z1194,(R Z5436 u22 22),Z1194,Z1194⟩,⟨(R u44 Z2172 44),Z6394,(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7082 u85 85),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u72 Z334 72),Z4989,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u27 Z1403 27),Z5641,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u44 Z2436 44),Z6698,(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3245,(R (R Z7205 u10 10) u74 74),Z3245,Z3245⟩⟩,⟨⟨(R u80 Z712 80),Z5127,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u27 Z1560 27),(R Z5824 u56 56),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2623,Z6855,Z2623,Z2623⟩,⟨Z3382,Z7349,Z3382,Z3382⟩⟩,⟨⟨Z929,(R Z5316 u22 22),Z929,Z929⟩,⟨(R Z1866 u108 108),Z6081,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R Z2830 u56 56),(R Z6963 u85 85),(R Z2830 u56 56),(R Z2830 u56 56)⟩,⟨Z3639,(R Z7608 u85 85),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4183,Z7834,(R u1 Z89 1)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z5472 u22 22) u36 36),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u44 Z2233 44),Z6526,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R Z3102 u108 108),(R Z7104 u85 85),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u27 Z518 27),Z5029,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1467,(R Z5709 u36 36),Z1467,Z1467⟩,⟨(R u80 Z2476 80),Z6729,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3276,(R (R (R Z7225 u10 10) u74 74) u85 85),Z3276,Z3276⟩⟩,⟨⟨(R u80 Z757 80),(R Z5156 u36 36),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1603,(R Z5871 u56 56),Z1603,Z1603⟩,⟨(R (R Z2670 u36 36) u56 56),Z6882,(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩,⟨Z3489,(R Z7491 u85 85),Z3489,Z3489⟩⟩,⟨⟨(R u91 Z980 91),Z5338,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u102 (R u101 Z1936 101) 102),Z6126,(R u102 (R u101 Z1936 101) 102),(R u102 (R u101 Z1936 101) 102)⟩,⟨Z2893,Z6998,Z2893,Z2893⟩,⟨Z3696,Z7699,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4906 u22 22),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1355,(R Z5507 u22 22),Z1355,Z1355⟩,⟨Z2336,Z6570,Z2336,Z2336⟩,⟨Z3167,Z7141,Z3167,Z3167⟩⟩,⟨⟨(R (R Z586 u10 10) u16 16),Z5077,(R (R Z586 u10 10) u16 16),(R (R Z586 u10 10) u16 16)⟩,⟨Z1506,Z5750,Z1506,Z1506⟩,⟨Z2554,(R (R Z6760 u10 10) u74 74),Z2554,Z2554⟩,⟨Z3302,(R (R Z7255 u10 10) u74 74),Z3302,Z3302⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),(R Z5187 u56 56),(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5991,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2695,(R (R (R Z6904 u10 10) u74 74) u85 85),Z2695,Z2695⟩,⟨Z3548,Z7534,Z3548,Z3548⟩⟩,⟨⟨Z1030,(R Z5369 u56 56),Z1030,Z1030⟩,⟨(R u37 Z1974 37),(R (R (R Z6182 u10 10) u74 74) u85 85),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2934 121),Z7022,(R u121 Z2934 121),(R u121 Z2934 121)⟩,⟨Z3784,Z7747,Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3833,Z7775,(R u1 Z9 1)⟩,⟨(R u24 Z1149 24),(R Z5412 u56 56),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R u44 Z2119 44),(R Z6349 u85 85),(R u44 Z2119 44),(R u44 Z2119 44)⟩,⟨(R u121 Z2974 121),(R (R Z7045 u10 10) u74 74),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R (R (R Z271 u8 8) u22 22) u38 38),Z4945,(R (R (R Z271 u8 8) u22 22) u38 38),(R (R (R Z271 u8 8) u22 22) u38 38)⟩,⟨(R u91 Z1390 91),Z5591,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2403,Z6622,Z2403,Z2403⟩,⟨Z3208,Z7171,Z3208,Z3208⟩⟩,⟨⟨Z679,Z5108,Z679,Z679⟩,⟨Z1544,(R (R Z5783 u36 36) u56 56),Z1544,Z1544⟩,⟨Z2586,Z6842,Z2586,Z2586⟩,⟨Z3341,(R (R Z7284 u10 10) u74 74),Z3341,Z3341⟩⟩,⟨⟨Z913,(R Z5276 u36 36),Z913,Z913⟩,⟨(R (R Z1813 u97 97) u103 103),Z6046,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R u102 Z2793 102),(R Z6946 u85 85),(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3603,(R Z7593 u85 85),Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3875,Z7805,(R u1 Z38 1)⟩,⟨(R (R Z1198 u85 85) u88 88),(R (R Z5450 u22 22) u56 56),(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨Z2211,(R Z6414 u85 85),Z2211,Z2211⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7087,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4996,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u91 Z1423 91),Z5656,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u44 Z2441 44),Z6710,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3257,(R (R Z7210 u10 10) u74 74),Z3257,Z3257⟩⟩,⟨⟨Z739,(R Z5138 u36 36),Z739,Z739⟩,⟨(R u27 Z1570 27),(R Z5848 u56 56),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2632,Z6860,Z2632,Z2632⟩,⟨Z3390,Z7362,Z3390,Z3390⟩⟩,⟨⟨Z933,(R Z5321 u22 22),Z933,Z933⟩,⟨(R Z1870 u108 108),Z6085,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2841,(R Z6968 u85 85),Z2841,Z2841⟩,⟨Z3645,(R Z7618 u85 85),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4271,Z7838,(R u1 Z99 1)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5479 u22 22),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u44 Z2242 44),Z6536,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u57 Z3111 57),Z7122,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R u27 Z531 27),Z5040,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1477,(R Z5716 u36 36),Z1477,Z1477⟩,⟨(R u121 Z2516 121),Z6740,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨(R Z3285 u56 56),(R (R Z7242 u10 10) u74 74),(R Z3285 u56 56),(R Z3285 u56 56)⟩⟩,⟨⟨Z765,Z5172,Z765,Z765⟩,⟨(R u24 Z1617 24),Z5954,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨Z2678,(R Z6888 u85 85),Z2678,Z2678⟩,⟨Z3508,(R Z7498 u85 85),Z3508,Z3508⟩⟩,⟨⟨(R u24 Z996 24),Z5345,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R u102 (R u101 Z1940 101) 102),Z6134,(R u102 (R u101 Z1940 101) 102),(R u102 (R u101 Z1940 101) 102)⟩,⟨Z2902,Z7003,Z2902,Z2902⟩,⟨Z3742,Z7733,Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z4910,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u27 Z1363 27),Z5525,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2345,Z6580,Z2345,Z2345⟩,⟨Z3175,Z7146,Z3175,Z3175⟩⟩,⟨⟨Z618,(R Z5084 u56 56),Z618,Z618⟩,⟨Z1513,(R Z5759 u36 36),Z1513,Z1513⟩,⟨Z2559,Z6774,Z2559,Z2559⟩,⟨Z3307,(R (R Z7260 u10 10) u74 74),Z3307,Z3307⟩⟩,⟨⟨(R u80 Z822 80),Z5191,(R u80 Z822 80),(R u80 Z822 80)⟩,⟨(R (R Z1733 u36 36) u38 38),Z5999,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u37 Z2708 37),(R (R Z6909 u10 10) u74 74),(R u37 Z2708 37),(R u37 Z2708 37)⟩,⟨Z3564,Z7540,Z3564,Z3564⟩⟩,⟨⟨(R Z1037 u88 88),(R Z5375 u36 36),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R Z6200 u10 10) u74 74),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R u121 Z2940 121),Z7026,(R u121 Z2940 121),(R u121 Z2940 121)⟩,⟨Z3791,Z7758,Z3791,Z3791⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3841,Z7785,(R u1 Z16 1)⟩,⟨(R u24 Z1154 24),Z5417,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R Z2164 u108 108),Z6362,(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u121 Z2978 121),(R (R Z7050 u10 10) u74 74),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u102 (R u72 Z289 72) 102),(R Z4958 u22 22),(R u102 (R u72 Z289 72) 102),(R u102 (R u72 Z289 72) 102)⟩,⟨(R u27 Z1395 27),Z5601,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2414,Z6653,Z2414,Z2414⟩,⟨Z3219,(R (R Z7178 u10 10) u74 74),Z3219,Z3219⟩⟩,⟨⟨(R (R Z692 u10 10) u16 16),Z5116,(R (R Z692 u10 10) u16 16),(R (R Z692 u10 10) u16 16)⟩,⟨Z1548,(R Z5788 u36 36),Z1548,Z1548⟩,⟨Z2594,Z6846,Z2594,Z2594⟩,⟨Z3357,(R (R Z7289 u10 10) u74 74),Z3357,Z3357⟩⟩,⟨⟨Z920,Z5293,Z920,Z920⟩,⟨Z1847,Z6061,Z1847,Z1847⟩,⟨Z2797,Z6953,Z2797,Z2797⟩,⟨Z3616,(R Z7597 u85 85),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3881,Z7809,(R u1 Z45 1)⟩,⟨(R (R u24 (R Z1223 u22 22) 24) u56 56),(R (R Z5460 u22 22) u56 56),(R (R u24 (R Z1223 u22 22) 24) u56 56),(R (R u24 (R Z1223 u22 22) 24) u56 56)⟩,⟨(R Z2220 u108 108),(R Z6438 u85 85),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u44 Z3072 44),Z7092,(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),(R Z5013 u36 36),(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨(R u91 Z1428 91),(R Z5670 u36 36),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2449,(R Z6718 u85 85),Z2449,Z2449⟩,⟨Z3263,(R (R Z7214 u10 10) u74 74),Z3263,Z3263⟩⟩,⟨⟨(R Z747 u16 16),Z5145,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u91 Z1584 91),Z5852,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2644,Z6870,Z2644,Z2644⟩,⟨Z3446,Z7373,Z3446,Z3446⟩⟩,⟨⟨(R u27 Z941 27),Z5327,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1881 37),Z6090,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R (R Z2856 u103 103) u117 117),Z6983,(R (R Z2856 u103 103) u117 117),(R (R Z2856 u103 103) u117 117)⟩,⟨Z3666,(R Z7622 u85 85),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4307,Z7843,(R u65 Z115 65)⟩,⟨Z1329,(R Z5489 u22 22),Z1329,Z1329⟩,⟨(R u37 Z2281 37),Z6549,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u57 Z3124 57),Z7132,(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨(R u91 Z554 91),(R Z5058 u22 22),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R Z1495 u85 85),Z5735,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2542,(R (R Z6748 u10 10) u74 74),Z2542,Z2542⟩,⟨Z3292,(R (R Z7246 u10 10) u74 74),Z3292,Z3292⟩⟩,⟨⟨(R u80 Z806 80),Z5176,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u80 Z1635 80),(R (R Z5962 u10 10) u74 74),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2683,Z6895,Z2683,Z2683⟩,⟨Z3519,Z7523,Z3519,Z3519⟩⟩,⟨⟨Z1005,Z5352,Z1005,Z1005⟩,⟨(R u37 Z1960 37),Z6158,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R Z2911 u88 88),Z7007,(R Z2911 u88 88),(R Z2911 u88 88)⟩,⟨Z3750,Z7738,Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u72 Z184 72),(R Z4917 u56 56),(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R u27 Z1377 27),(R Z5532 u36 36),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2353 u38 38),Z6590,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3183,Z7150,Z3183,Z3183⟩⟩,⟨⟨Z639,(R Z5090 u22 22),Z639,Z639⟩,⟨Z1527,(R Z5765 u36 36),Z1527,Z1527⟩,⟨Z2565,Z6803,Z2565,Z2565⟩,⟨Z3312,(R (R Z7264 u10 10) u74 74),Z3312,Z3312⟩⟩,⟨⟨(R u1 Z836 1),(R Z5204 u56 56),(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R u102 Z1749 102),Z6014,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u37 Z2716 37),(R (R Z6914 u10 10) u74 74),(R u37 Z2716 37),(R u37 Z2716 37)⟩,⟨Z3570,Z7544,Z3570,Z3570⟩⟩,⟨⟨(R Z1063 u22 22),(R Z5379 u36 36),(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨(R u102 (R u72 Z2052 72) 102),(R (R Z6204 u10 10) u74 74),(R u102 (R u72 Z2052 72) 102),(R u102 (R u72 Z2052 72) 102)⟩,⟨(R u121 Z2944 121),Z7030,(R u121 Z2944 121),(R u121 Z2944 121)⟩,⟨Z3810,Z7762,Z3810,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3860,Z7790,(R u65 Z21 65)⟩,⟨Z1160,(R Z5428 u22 22),Z1160,Z1160⟩,⟨(R Z2168 u74 74),Z6370,(R Z2168 u74 74),(R Z2168 u74 74)⟩,⟨(R u121 Z2982 121),Z7059,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z322 u8 8),Z4967,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u27 Z1399 27),Z5618,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R (R Z2432 u103 103) u109 109),Z6680,(R (R Z2432 u103 103) u109 109),(R (R Z2432 u103 103) u109 109)⟩,⟨Z3235,(R (R Z7183 u10 10) u74 74),Z3235,Z3235⟩⟩,⟨⟨(R u80 Z699 80),Z5122,(R u80 Z699 80),(R u80 Z699 80)⟩,⟨Z1552,Z5799,Z1552,Z1552⟩,⟨Z2618,Z6851,Z2618,Z2618⟩,⟨Z3375,(R Z7323 u85 85),Z3375,Z3375⟩⟩,⟨⟨Z924,(R Z5308 u56 56),Z924,Z924⟩,⟨Z1854,Z6068,Z1854,Z1854⟩,⟨Z2806,Z6958,Z2806,Z2806⟩,⟨Z3632,(R Z7602 u85 85),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3890,Z7814,(R u65 Z67 65)⟩,⟨(R (R u24 (R (R Z1227 u8 8) u22 22) 24) u56 56),(R (R Z5466 u22 22) u36 36),(R (R u24 (R (R Z1227 u8 8) u22 22) 24) u56 56),(R (R u24 (R (R Z1227 u8 8) u22 22) 24) u56 56)⟩,⟨(R u44 Z2226 44),Z6497,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨Z3096,(R Z7098 u85 85),Z3096,Z3096⟩⟩,⟨⟨(R u65 Z447 65),(R Z5020 u36 36),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1447,Z5691,Z1447,Z1447⟩,⟨Z2464,Z6725,Z2464,Z2464⟩,⟨Z3268,(R (R (R Z7219 u10 10) u74 74) u85 85),Z3268,Z3268⟩⟩,⟨⟨(R u80 Z752 80),(R Z5150 u36 36),(R u80 Z752 80),(R u80 Z752 80)⟩,⟨(R u91 Z1592 91),(R Z5863 u56 56),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2649,Z6875,Z2649,Z2649⟩,⟨Z3456,Z7384,Z3456,Z3456⟩⟩,⟨⟨(R u91 Z967 91),Z5333,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R u37 Z1888 37) u38 38),(R (R Z6101 u10 10) u74 74),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2887,Z6993,Z2887,Z2887⟩,⟨Z3690,(R Z7630 u85 85),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4575 u36 36) u56 56),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1346,(R (R Z5503 u22 22) u56 56),Z1346,Z1346⟩,⟨(R u37 Z2291 37),Z6562,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R (R Z3155 u109 109) u117 117),Z7136,(R (R Z3155 u109 109) u117 117),(R (R Z3155 u109 109) u117 117)⟩⟩,⟨⟨Z560,Z5070,Z560,Z560⟩,⟨Z1500,Z5741,Z1500,Z1500⟩,⟨Z2548,(R (R Z6755 u10 10) u74 74),Z2548,Z2548⟩,⟨Z3296,(R (R Z7251 u10 10) u74 74),Z3296,Z3296⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z5180,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u80 Z1648 80),(R Z5979 u85 85),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨Z2690,Z6899,Z2690,Z2690⟩,⟨Z3540,Z7529,Z3540,Z3540⟩⟩,⟨⟨Z1018,Z5360,Z1018,Z1018⟩,⟨(R u37 Z1970 37),(R (R Z6170 u10 10) u74 74),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u121 Z2930 121),Z7012,(R u121 Z2930 121),(R u121 Z2930 121)⟩,⟨Z3775,Z7743,Z3775,Z3775⟩⟩⟩,⟨⟨⟨Z191,Z4923,Z191,Z191⟩,⟨(R u91 Z1381 91),(R (R Z5547 u36 36) u56 56),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2374,Z6607,Z2374,Z2374⟩,⟨Z3195,Z7160,Z3195,Z3195⟩⟩,⟨⟨Z644,(R Z5095 u22 22),Z644,Z644⟩,⟨Z1533,(R Z5772 u36 36),Z1533,Z1533⟩,⟨Z2574,(R Z6812 u85 85),Z2574,Z2574⟩,⟨Z3316,(R (R Z7269 u10 10) u74 74),Z3316,Z3316⟩⟩,⟨⟨(R u65 Z866 65),Z5235,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R Z1762 u97 97),Z6026,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨Z2758,Z6922,Z2758,Z2758⟩,⟨Z3577,Z7558,Z3577,Z3577⟩⟩,⟨⟨Z1138,(R Z5399 u56 56),Z1138,Z1138⟩,⟨(R u72 Z2057 72),(R (R Z6214 u10 10) u74 74),(R u72 Z2057 72),(R u72 Z2057 72)⟩,⟨(R u57 Z2948 57),Z7034,(R u57 Z2948 57),(R u57 Z2948 57)⟩,⟨Z3816,Z7766,Z3816,Z3816⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3824,Z7772,(R u1 Z6 1)⟩,⟨(R (R Z1145 u85 85) u88 88),Z5405,(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨(R u121 Z2106 121),(R (R Z6227 u10 10) u74 74),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2955 57),(R (R Z7042 u10 10) u74 74),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z247,Z4934,Z247,Z247⟩,⟨(R u91 Z1387 91),(R Z5568 u56 56),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2392,Z6616,Z2392,Z2392⟩,⟨Z3205,Z7165,Z3205,Z3205⟩⟩,⟨⟨(R (R Z669 u69 69) u109 109),(R Z5101 u22 22),(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,⟨Z1540,(R Z5778 u36 36),Z1540,Z1540⟩,⟨Z2582,Z6833,Z2582,Z2582⟩,⟨Z3331,(R (R Z7281 u10 10) u74 74),Z3331,Z3331⟩⟩,⟨⟨(R Z906 u22 22),Z5253,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1799,(R (R Z6034 u10 10) u74 74),Z1799,Z1799⟩,⟨Z2790,Z6929,Z2790,Z2790⟩,⟨Z3595,(R Z7589 u85 85),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3868,Z7795,(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨(R (R Z1195 u85 85) u88 88),(R Z5441 u22 22),(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R u44 Z2175 44),Z6395,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7084,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R (R Z352 u69 69) u103 103),(R Z4992 u36 36),(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨(R u27 Z1404 27),(R Z5647 u56 56),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2437,Z6702,Z2437,Z2437⟩,⟨Z3246,(R (R Z7206 u10 10) u74 74),Z3246,Z3246⟩⟩,⟨⟨(R u80 Z713 80),(R Z5128 u36 36),(R u80 Z713 80),(R u80 Z713 80)⟩,⟨(R u27 Z1564 27),(R Z5833 u56 56),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2626,Z6857,Z2626,Z2626⟩,⟨Z3384,Z7354,Z3384,Z3384⟩⟩,⟨⟨Z930,(R (R Z5317 u22 22) u36 36),Z930,Z930⟩,⟨Z1867,Z6082,Z1867,Z1867⟩,⟨(R Z2831 u56 56),(R Z6965 u85 85),(R Z2831 u56 56),(R Z2831 u56 56)⟩,⟨Z3641,(R Z7609 u85 85),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4265,Z7835,(R u1 Z90 1)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5473 u22 22),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u44 Z2235 44),Z6533,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R Z3103 u108 108),(R Z7106 u85 85),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u27 Z520 27),Z5033,(R u27 Z520 27),(R u27 Z520 27)⟩,⟨Z1469,(R Z5710 u36 36),Z1469,Z1469⟩,⟨(R u80 Z2477 80),Z6730,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3277,(R (R (R Z7226 u10 10) u74 74) u85 85),Z3277,Z3277⟩⟩,⟨⟨(R u80 Z758 80),(R Z5161 u56 56),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1606,Z5879,Z1606,Z1606⟩,⟨(R (R Z2672 u36 36) u56 56),(R (R Z6884 u10 10) u74 74),(R (R Z2672 u36 36) u56 56),(R (R Z2672 u36 36) u56 56)⟩,⟨Z3491,(R Z7493 u85 85),Z3491,Z3491⟩⟩,⟨⟨Z985,Z5339,Z985,Z985⟩,⟨(R u102 (R u101 Z1937 101) 102),Z6129,(R u102 (R u101 Z1937 101) 102),(R u102 (R u101 Z1937 101) 102)⟩,⟨Z2896,Z6999,Z2896,Z2896⟩,⟨Z3697,Z7701,Z3697,Z3697⟩⟩⟩,⟨⟨⟨Z139,Z4907,Z139,Z139⟩,⟨(R Z1356 u74 74),(R Z5508 u22 22),(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2339,Z6572,Z2339,Z2339⟩,⟨Z3172,Z7142,Z3172,Z3172⟩⟩,⟨⟨(R u80 Z596 80),Z5081,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨Z1507,Z5752,Z1507,Z1507⟩,⟨Z2555,(R (R Z6761 u10 10) u74 74),Z2555,Z2555⟩,⟨Z3303,(R (R Z7256 u10 10) u74 74),Z3303,Z3303⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),(R Z5188 u56 56),(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5994,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2696,(R (R Z6906 u10 10) u74 74),Z2696,Z2696⟩,⟨Z3550,Z7536,Z3550,Z3550⟩⟩,⟨⟨Z1031,Z5370,Z1031,Z1031⟩,⟨Z2011,(R (R Z6190 u10 10) u74 74),Z2011,Z2011⟩,⟨(R u121 Z2935 121),Z7023,(R u121 Z2935 121),(R u121 Z2935 121)⟩,⟨Z3786,Z7754,Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3835,Z7782,(R u1 Z10 1)⟩,⟨(R u24 Z1150 24),(R Z5413 u56 56),(R u24 Z1150 24),(R u24 Z1150 24)⟩,⟨(R u44 Z2128 44),(R Z6350 u85 85),(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨(R u121 Z2975 121),(R (R Z7047 u10 10) u74 74),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z4948 u56 56),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R u91 Z1391 91),Z5593,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2404,Z6625,Z2404,Z2404⟩,⟨Z3209,Z7172,Z3209,Z3209⟩⟩,⟨⟨Z680,(R Z5111 u56 56),Z680,Z680⟩,⟨Z1545,(R (R Z5784 u36 36) u56 56),Z1545,Z1545⟩,⟨Z2587,Z6843,Z2587,Z2587⟩,⟨Z3351,(R (R Z7285 u10 10) u74 74),Z3351,Z3351⟩⟩,⟨⟨Z914,Z5278,Z914,Z914⟩,⟨(R (R Z1814 u97 97) u103 103),(R Z6050 u85 85),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨Z2794,Z6949,Z2794,Z2794⟩,⟨Z3613,(R Z7594 u85 85),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3876,Z7806,(R u1 Z39 1)⟩,⟨(R Z1199 u88 88),(R Z5452 u22 22),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2214,(R Z6418 u85 85),Z2214,Z2214⟩,⟨Z3052,Z7089,Z3052,Z3052⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z4997,(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨(R u91 Z1424 91),(R Z5659 u56 56),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2443,Z6713,Z2443,Z2443⟩,⟨Z3259,(R (R Z7211 u10 10) u74 74),Z3259,Z3259⟩⟩,⟨⟨Z742,Z5140,Z742,Z742⟩,⟨(R u27 Z1571 27),(R Z5849 u56 56),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2636,Z6861,Z2636,Z2636⟩,⟨Z3433,Z7367,Z3433,Z3433⟩⟩,⟨⟨Z934,(R (R Z5323 u22 22) u56 56),Z934,Z934⟩,⟨(R u37 Z1878 37),Z6086,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2850,(R Z6969 u85 85),Z2850,Z2850⟩,⟨Z3651,(R Z7619 u85 85),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4301,Z7839,(R u1 Z100 1)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z5484 u22 22) u56 56),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u44 (R Z2247 u36 36) 44),Z6537,(R u44 (R Z2247 u36 36) 44),(R u44 (R Z2247 u36 36) 44)⟩,⟨(R u57 Z3112 57),Z7128,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u91 Z541 91),Z5049,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1483,Z5732,Z1483,Z1483⟩,⟨(R u121 Z2529 121),Z6742,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨(R Z3288 u56 56),(R (R Z7243 u10 10) u74 74),(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩,⟨⟨Z770,Z5173,Z770,Z770⟩,⟨(R u24 Z1621 24),Z5955,(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨Z2680,Z6891,Z2680,Z2680⟩,⟨Z3512,(R Z7499 u85 85),Z3512,Z3512⟩⟩,⟨⟨(R u24 Z1000 24),Z5349,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u102 (R u101 Z1941 101) 102),Z6138,(R u102 (R u101 Z1941 101) 102),(R u102 (R u101 Z1941 101) 102)⟩,⟨(R Z2908 u88 88),Z7004,(R Z2908 u88 88),(R Z2908 u88 88)⟩,⟨Z3743,Z7735,Z3743,Z3743⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z4913,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R u27 Z1365 27),Z5526,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2348,Z6584,Z2348,Z2348⟩,⟨Z3178,Z7147,Z3178,Z3178⟩⟩,⟨⟨Z621,Z5085,Z621,Z621⟩,⟨Z1516,(R Z5760 u36 36),Z1516,Z1516⟩,⟨Z2560,Z6778,Z2560,Z2560⟩,⟨Z3308,(R (R Z7261 u10 10) u74 74),Z3308,Z3308⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z5192,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R (R Z1734 u36 36) u38 38),Z6005,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u37 Z2710 37),(R (R Z6911 u10 10) u74 74),(R u37 Z2710 37),(R u37 Z2710 37)⟩,⟨Z3566,Z7541,Z3566,Z3566⟩⟩,⟨⟨(R Z1038 u88 88),(R Z5376 u36 36),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R Z6201 u10 10) u74 74),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R u121 Z2941 121),Z7027,(R u121 Z2941 121),(R u121 Z2941 121)⟩,⟨Z3792,Z7759,Z3792,Z3792⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3854,Z7786,(R u1 Z17 1)⟩,⟨(R u24 Z1155 24),(R (R Z5421 u22 22) u36 36),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R (R Z2165 u74 74) u108 108),Z6365,(R (R Z2165 u74 74) u108 108),(R (R Z2165 u74 74) u108 108)⟩,⟨(R u121 Z2979 121),(R (R Z7051 u10 10) u74 74),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u102 Z293 102),(R Z4959 u22 22),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u27 Z1396 27),(R (R Z5613 u36 36) u56 56),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2427,Z6654,Z2427,Z2427⟩,⟨Z3225,(R (R Z7179 u10 10) u74 74),Z3225,Z3225⟩⟩,⟨⟨(R (R Z694 u10 10) u16 16),(R Z5117 u36 36),(R (R Z694 u10 10) u16 16),(R (R Z694 u10 10) u16 16)⟩,⟨Z1549,Z5789,Z1549,Z1549⟩,⟨Z2600,Z6847,Z2600,Z2600⟩,⟨Z3359,(R (R Z7290 u10 10) u74 74),Z3359,Z3359⟩⟩,⟨⟨Z921,(R Z5294 u56 56),Z921,Z921⟩,⟨Z1848,Z6062,Z1848,Z1848⟩,⟨(R u102 Z2798 102),Z6954,(R u102 Z2798 102),(R u102 Z2798 102)⟩,⟨Z3618,(R Z7599 u85 85),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3882,Z7811,(R u65 Z62 65)⟩,⟨(R (R u24 (R (R Z1224 u8 8) u22 22) 24) u56 56),(R Z5461 u22 22),(R (R u24 (R (R Z1224 u8 8) u22 22) 24) u56 56),(R (R u24 (R (R Z1224 u8 8) u22 22) 24) u56 56)⟩,⟨(R Z2221 u108 108),(R Z6442 u85 85),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨Z3074,Z7093,Z3074,Z3074⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),(R Z5014 u36 36),(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨(R u91 Z1429 91),(R Z5671 u36 36),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u44 Z2452 44),Z6721,(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3264,(R (R (R Z7216 u10 10) u74 74) u85 85),Z3264,Z3264⟩⟩,⟨⟨(R Z748 u16 16),Z5146,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u91 Z1586 91),(R Z5853 u56 56),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2645,Z6871,Z2645,Z2645⟩,⟨Z3447,Z7374,Z3447,Z3447⟩⟩,⟨⟨(R u27 Z945 27),Z5328,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z1882 37),Z6091,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R Z2857 u103 103),Z6986,(R Z2857 u103 103),(R Z2857 u103 103)⟩,⟨Z3668,(R Z7623 u85 85),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4363 u22 22),Z7846,(R u65 Z116 65)⟩,⟨(R Z1330 u10 10),(R (R Z5490 u22 22) u56 56),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u37 Z2285 37),Z6550,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z3132 121),Z7133,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u91 Z555 91),Z5060,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1496,Z5736,Z1496,Z1496⟩,⟨Z2544,(R (R Z6750 u10 10) u74 74),Z2544,Z2544⟩,⟨Z3293,(R (R Z7247 u10 10) u74 74),Z3293,Z3293⟩⟩,⟨⟨(R u80 Z807 80),Z5177,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u80 Z1642 80),Z5974,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2684,Z6896,Z2684,Z2684⟩,⟨Z3521,Z7525,Z3521,Z3521⟩⟩,⟨⟨(R u24 Z1006 24),Z5356,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u37 Z1961 37),Z6162,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u57 Z2923 57),Z7008,(R u57 Z2923 57),(R u57 Z2923 57)⟩,⟨Z3756,Z7739,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u72 Z185 72),Z4918,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u91 Z1378 91),(R Z5544 u36 36),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2354 u38 38),Z6598,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3186,Z7151,Z3186,Z3186⟩⟩,⟨⟨Z640,(R Z5091 u22 22),Z640,Z640⟩,⟨Z1528,(R Z5767 u36 36),Z1528,Z1528⟩,⟨Z2568,(R Z6808 u85 85),Z2568,Z2568⟩,⟨Z3313,(R (R Z7266 u10 10) u74 74),Z3313,Z3313⟩⟩,⟨⟨(R u1 Z842 1),Z5206,(R u1 Z842 1),(R u1 Z842 1)⟩,⟨(R u102 Z1751 102),Z6016,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u37 Z2719 37),(R (R Z6915 u10 10) u74 74),(R u37 Z2719 37),(R u37 Z2719 37)⟩,⟨Z3572,Z7545,Z3572,Z3572⟩⟩,⟨⟨(R Z1065 u22 22),(R Z5381 u36 36),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨(R u102 (R u72 Z2053 72) 102),(R (R Z6209 u10 10) u74 74),(R u102 (R u72 Z2053 72) 102),(R u102 (R u72 Z2053 72) 102)⟩,⟨(R u121 Z2945 121),Z7031,(R u121 Z2945 121),(R u121 Z2945 121)⟩,⟨Z3811,Z7763,Z3811,Z3811⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3861,Z7791,(R u65 Z22 65)⟩,⟨Z1164,(R Z5430 u22 22),Z1164,Z1164⟩,⟨(R (R Z2169 u74 74) u108 108),Z6371,(R (R Z2169 u74 74) u108 108),(R (R Z2169 u74 74) u108 108)⟩,⟨Z2998,Z7060,Z2998,Z2998⟩⟩,⟨⟨(R Z323 u8 8),Z4977,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u27 Z1400 27),(R Z5621 u56 56),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R Z2433 u103 103),Z6682,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3236,(R (R Z7185 u10 10) u74 74),Z3236,Z3236⟩⟩,⟨⟨(R u80 Z700 80),(R Z5123 u56 56),(R u80 Z700 80),(R u80 Z700 80)⟩,⟨(R u27 Z1554 27),Z5800,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2619,Z6852,Z2619,Z2619⟩,⟨Z3376,(R Z7324 u85 85),Z3376,Z3376⟩⟩,⟨⟨Z925,(R Z5313 u22 22),Z925,Z925⟩,⟨Z1857,Z6069,Z1857,Z1857⟩,⟨(R Z2827 u56 56),(R Z6960 u85 85),(R Z2827 u56 56),(R Z2827 u56 56)⟩,⟨Z3633,(R Z7604 u85 85),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3891,Z7815,(R u65 Z68 65)⟩,⟨Z1254,(R (R (R Z5469 u22 22) u36 36) u56 56),Z1254,Z1254⟩,⟨(R u44 Z2227 44),Z6510,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R Z3099 u108 108),(R Z7099 u85 85),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u65 Z450 65),Z5021,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1450,Z5696,Z1450,Z1450⟩,⟨(R u80 Z2465 80),Z6726,(R u80 Z2465 80),(R u80 Z2465 80)⟩,⟨Z3270,(R (R (R Z7221 u10 10) u74 74) u85 85),Z3270,Z3270⟩⟩,⟨⟨(R u80 Z753 80),(R Z5152 u36 36),(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R u91 Z1596 91),(R Z5864 u56 56),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2651,Z6876,Z2651,Z2651⟩,⟨Z3460,Z7387,Z3460,Z3460⟩⟩,⟨⟨(R u91 Z970 91),Z5334,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u102 (R u101 Z1932 101) 102),(R (R Z6102 u10 10) u74 74),(R u102 (R u101 Z1932 101) 102),(R u102 (R u101 Z1932 101) 102)⟩,⟨Z2888,Z6995,Z2888,Z2888⟩,⟨Z3691,Z7688,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4659 u56 56),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1348,(R (R Z5504 u22 22) u56 56),Z1348,Z1348⟩,⟨Z2329,Z6563,Z2329,Z2329⟩,⟨Z3158,Z7137,Z3158,Z3158⟩⟩,⟨⟨Z565,(R Z5073 u22 22),Z565,Z565⟩,⟨Z1501,(R Z5747 u56 56),Z1501,Z1501⟩,⟨Z2551,(R (R Z6756 u10 10) u74 74),Z2551,Z2551⟩,⟨Z3297,(R (R Z7252 u10 10) u74 74),Z3297,Z3297⟩⟩,⟨⟨(R u80 Z813 80),Z5181,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u80 Z1651 80),Z5986,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2691,Z6900,Z2691,Z2691⟩,⟨Z3543,Z7530,Z3543,Z3543⟩⟩,⟨⟨Z1019,Z5361,Z1019,Z1019⟩,⟨(R u37 Z1971 37),(R (R Z6171 u10 10) u74 74),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 Z2931 121),Z7013,(R u121 Z2931 121),(R u121 Z2931 121)⟩,⟨Z3776,Z7744,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z4924,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u91 Z1382 91),(R Z5548 u36 36),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2378 u109 109),Z6608,(R Z2378 u109 109),(R Z2378 u109 109)⟩,⟨Z3197,Z7161,Z3197,Z3197⟩⟩,⟨⟨Z650,(R Z5096 u22 22),Z650,Z650⟩,⟨Z1535,(R Z5773 u36 36),Z1535,Z1535⟩,⟨Z2577,(R Z6813 u85 85),Z2577,Z2577⟩,⟨Z3317,(R (R Z7270 u10 10) u74 74),Z3317,Z3317⟩⟩,⟨⟨(R Z878 u85 85),Z5240,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1765,Z6029,Z1765,Z1765⟩,⟨(R (R Z2774 u38 38) u56 56),Z6923,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,⟨Z3579,Z7559,Z3579,Z3579⟩⟩,⟨⟨Z1139,Z5400,Z1139,Z1139⟩,⟨(R u57 Z2070 57),(R (R Z6218 u10 10) u74 74),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u57 Z2950 57),Z7035,(R u57 Z2950 57),(R u57 Z2950 57)⟩,⟨Z3817,Z7767,Z3817,Z3817⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30948 ok30948)

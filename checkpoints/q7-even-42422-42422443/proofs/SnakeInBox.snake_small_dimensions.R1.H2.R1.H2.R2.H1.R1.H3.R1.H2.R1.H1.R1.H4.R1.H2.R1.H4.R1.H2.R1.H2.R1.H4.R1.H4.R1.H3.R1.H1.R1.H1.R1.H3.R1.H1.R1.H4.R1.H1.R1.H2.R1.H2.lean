import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s33179 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522875) (lf 57349) (lf 57349)) (node (lf 11745435815) (lf 7895918118056491204636) (lf 11745435815) (lf 11745435815)) (node (lf 127008023060679) (lf 9529876494) (lf 127008023060679) (lf 127008023060679)) (node (lf 9150634525732254580904) (lf 129751902421006) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 11342651529) (lf 3285391) (lf 11342651529) (lf 11342651529)) (node (lf 16040452239) (lf 1035913683719208988) (lf 16040452239) (lf 16040452239)) (node (lf 14430134419) (lf 16577790056) (lf 14430134419) (lf 14430134419)) (node (lf 8657969257) (lf 8781713113267584204826) (lf 8657969257) (lf 8657969257))) (node (node (lf 10671546515) (lf 878307491996762156) (lf 10671546515) (lf 10671546515)) (node (lf 3825541145) (lf 7084387488397454164012) (lf 3825541145) (lf 3825541145)) (node (lf 139103053766813) (lf 8117450172732132589576) (lf 139103053766813) (lf 139103053766813)) (node (lf 16980599019) (lf 13288603718) (lf 16980599019) (lf 16980599019))) (node (node (lf 121508719730837) (lf 1135033563021803622) (lf 121508719730837) (lf 121508719730837)) (node (lf 139100905906333) (lf 9371981927318366765128) (lf 139100905906333) (lf 139100905906333)) (node (lf 107598678076773038304034852) (lf 129751768203276) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3195139))) (node (node (node (lf 1335431) (lf 3408201) (lf 1335431) (lf 1335431)) (node (lf 7046897705) (lf 756690506821730332) (lf 7046897705) (lf 7046897705)) (node (lf 110514274869385) (lf 1044916484390150164) (lf 110514274869385) (lf 110514274869385)) (node (lf 2056427) (lf 8117261028144852451348) (lf 2056427) (lf 2056427))) (node (node (lf 9961593097067773902854) (lf 3375485) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 1466419) (lf 7379562407478526738462) (lf 1466419) (lf 1466419)) (node (lf 1098999269653364932) (lf 5682227753418909384712) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1728691) (lf 14764703780) (lf 1728691) (lf 1728691))) (node (node (lf 101165338640532) (lf 954870335466537012) (lf 101165338640532) (lf 101165338640532)) (node (lf 11585104751532957909018) (lf 9371846805035894243374) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 123710025195735) (lf 8707854069482969071624) (lf 123710025195735) (lf 123710025195735)) (node (lf 114852675792889672658288700) (lf 130856782774366) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 6375858207) (lf 9150287705672744402968) (lf 6375858207) (lf 6375858207)) (node (lf 17114341567) (lf 9298276029010826690656) (lf 17114341567) (lf 17114341567)) (node (lf 108203214782563847118798886) (lf 81373390077966) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3293453))) (node (node (node (lf 4630814725) (lf 3178845) (lf 4630814725) (lf 4630814725)) (node (lf 15772016803) (lf 8264952078723155656732) (lf 15772016803) (lf 15772016803)) (node (lf 1794255) (lf 2023460) (lf 1794255) (lf 1794255)) (node (lf 138554371817700) (lf 129752305074196) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 1812111379) (lf 1135014318682636312) (lf 1812111379) (lf 1812111379)) (node (lf 134702859460757) (lf 8265006128515753967656) (lf 134702859460757) (lf 134702859460757)) (node (lf 1108007568553853078) (lf 8559928836122088685576) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16712114357) (lf 108864268189756) (lf 16712114357) (lf 16712114357))) (node (node (lf 981886983952629915) (lf 963877535526600768) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 68723570860085) (lf 8265042170506912530496) (lf 68723570860085) (lf 68723570860085)) (node (lf 9371950412022486253726) (lf 693631310845132812) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 69827243663455)) (node (node (lf 4362330137) (lf 9371702677753190219800) (lf 4362330137) (lf 4362330137)) (node (lf 106115624304824) (lf 1112466082901360648) (lf 106115624304824) (lf 106115624304824)) (node (lf 57731273498697) (lf 846754799298052110) (lf 57731273498697) (lf 57731273498697)) (lf 3244315))) (node (node (node (lf 13355786375) (lf 3391845) (lf 13355786375) (lf 13355786375)) (node (lf 59926403915789) (lf 9150485866255372320796) (lf 59926403915789) (lf 59926403915789)) (node (lf 14966972615) (lf 1112516664463523908) (lf 14966972615) (lf 14966972615)) (node (lf 140203773485231) (lf 8117450182627737239578) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 83418980840616371656237060) (lf 107212987826206) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1466519) (lf 9298167911833444024360) (lf 1466519) (lf 1466519)) (node (lf 14698569883) (lf 8117261021547782684680) (lf 14698569883) (lf 14698569883)) (node (lf 113643749955258445950943288) (lf 129755526299716) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 6241361941) (lf 1117009268907638868) (lf 6241361941) (lf 6241361941)) (node (lf 106115557187741) (lf 1116998268758130752) (lf 106115557187741) (lf 106115557187741)) (node (lf 15772475619) (lf 1071933684510392332) (lf 15772475619) (lf 15772475619)) (lf 70927023743073)) (node (node (lf 1368227) (lf 9150593950447406153752) (lf 1368227) (lf 1368227)) (node (lf 11953868501719538221060) (lf 98415686221836) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 62129453998121) (lf 7305793436785970806798) (lf 62129453998121) (lf 62129453998121)) (lf 3244337)))) (node (node (node (node (lf 155655) (lf 3350935) (lf 155655) (lf 155655)) (node (lf 15503515783) (lf 9297870667660967264284) (lf 15503515783) (lf 15503515783)) (node (lf 8486430125394151096454) (lf 990890333842407438) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449976939) (lf 8560280120191559106574) (lf 7449976939) (lf 7449976939))) (node (node (lf 106507) (lf 3359091) (lf 106507) (lf 106507)) (node (lf 4362461225) (lf 1144000075715706908) (lf 4362461225) (lf 4362461225)) (node (lf 51132995510293) (lf 15972810803) (lf 51132995510293) (lf 51132995510293)) (node (lf 2056437) (lf 12616957988) (lf 2056437) (lf 2056437))) (node (node (lf 14429642887) (lf 1135014320024813612) (lf 14429642887) (lf 14429642887)) (node (lf 12416622761) (lf 864785693971841068) (lf 12416622761) (lf 12416622761)) (node (lf 1135030266232520916) (lf 108860778528776) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 17114816731) (lf 8781650087062056714310) (lf 17114816731) (lf 17114816731))) (node (node (lf 990895282651873428) (lf 1135043458626453624) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 9298023808194401632412) (lf 9298276015816687157320) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 134706081112293) (lf 8707854071681992327180) (lf 134706081112293) (lf 134706081112293)) (lf 3547567))) (node (node (node (lf 1597603) (lf 3260747) (lf 1597603) (lf 1597603)) (node (lf 128105521160329) (lf 6862963500321660567580) (lf 128105521160329) (lf 128105521160329)) (node (lf 15638012101) (lf 891797393312735258) (lf 15638012101) (lf 15638012101)) (node (lf 68727060930661) (lf 7231970434992514236436) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 11745222791) (lf 3539325) (lf 11745222791) (lf 11745222791)) (node (lf 417811) (lf 9371846796239801221150) (lf 417811) (lf 417811)) (node (lf 9003002017000365523092) (lf 8707493781512778776584) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8121131109) (lf 15972810788) (lf 8121131109) (lf 8121131109))) (node (node (lf 32437673631771) (lf 1116999922052169780) (lf 32437673631771) (lf 32437673631771)) (node (lf 16845873339) (lf 9298276001523035996206) (lf 16845873339) (lf 16845873339)) (node (lf 123710025162911) (lf 8781650052977196253192) (lf 123710025162911) (lf 123710025162911)) (node (lf 139104664527069) (lf 15570305128) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 122606218076303) (lf 8264852997332330070040) (lf 122606218076303) (lf 122606218076303)) (node (lf 12819226783) (lf 9150621013826612281444) (lf 12819226783) (lf 12819226783)) (node (lf 131407277777095) (lf 8781316789903305113614) (lf 131407277777095) (lf 131407277777095)) (lf 3244303))) (node (node (node (lf 13221601413) (lf 3293533) (lf 13221601413) (lf 13221601413)) (node (lf 128655344124076) (lf 9297996768450533867548) (lf 128655344124076) (lf 128655344124076)) (node (lf 1925339) (lf 16576938020) (lf 1925339) (lf 1925339)) (node (lf 138554371768492) (lf 8781641052375011262484) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 14161191059) (lf 900827138327379996) (lf 14161191059) (lf 14161191059)) (node (lf 1098979476296319124) (lf 9298023796645367906344) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 8255152219) (lf 666607514057605128) (lf 8255152219) (lf 8255152219)) (node (lf 16443547861) (lf 129754989428796) (lf 16443547861) (lf 16443547861))) (node (node (lf 1946378261) (lf 107215269527616) (lf 1946378261) (lf 1946378261)) (node (lf 35738221977645) (lf 9371846814931498893376) (lf 35738221977645) (lf 35738221977645)) (node (lf 8657838175) (lf 84671790792716) (lf 8657838175) (lf 8657838175)) (lf 1148555360443678942)) (node (node (lf 6509797401) (lf 9371729699350954491928) (lf 6509797401) (lf 6509797401)) (node (lf 12953551032) (lf 846751500763291656) (lf 12953551032) (lf 12953551032)) (node (lf 62129454243881) (lf 990869989521391630) (lf 62129454243881) (lf 62129454243881)) (lf 3178785))) (node (node (node (lf 13355901063) (lf 3408231) (lf 13355901063) (lf 13355901063)) (node (lf 15906218125) (lf 954848890426392604) (lf 15906218125) (lf 15906218125)) (node (lf 14966972559) (lf 13288128563) (lf 14966972559) (lf 14966972559)) (node (lf 1076488969238724782) (lf 8781541976481743814682) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 7822122132367603810436) (lf 878304193193394216) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1368215) (lf 9150611973642008690728) (lf 1368215) (lf 1368215)) (node (lf 68725987057749) (lf 882780298319003656) (lf 68725987057749) (lf 68725987057749)) (node (lf 136905708437736) (lf 8560280149878373056580) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 33537050976269) (lf 1135024766928781398) (lf 33537050976269) (lf 33537050976269)) (node (lf 139100906021045) (lf 9372062987713613070400) (lf 139100906021045) (lf 139100906021045)) (node (lf 59930162520133) (lf 107761535320076) (lf 59930162520133) (lf 59930162520133)) (lf 70926889590881)) (node (node (lf 55528357437477) (lf 9150611964845915668504) (lf 55528357437477) (lf 55528357437477)) (node (lf 117111478853765) (lf 9396215820) (lf 117111478853765) (lf 117111478853765)) (node (lf 136904835916005) (lf 8560172033800502018062) (lf 136904835916005) (lf 136904835916005)) (lf 3391797)))) (node (node (node (node (lf 548883) (lf 3227973) (lf 548883) (lf 548883)) (node (lf 2751782921) (lf 6641584557038233780252) (lf 2751782921) (lf 2751782921)) (node (lf 57729259987013) (lf 81367283302420) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040960235) (lf 999877191192526862) (lf 16040960235) (lf 16040960235))) (node (node (lf 1206980094170578948) (lf 3252619) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 7583670313) (lf 6346436652957855711262) (lf 7583670313) (lf 7583670313)) (node (lf 12544308438262509764628) (lf 1466496) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 2023651) (lf 13153894436) (lf 2023651) (lf 2023651))) (node (node (lf 1677893641) (lf 954870335063883822) (lf 1677893641) (lf 1677893641)) (node (lf 12953526425) (lf 900814490990870572) (lf 12953526425) (lf 12953526425)) (node (lf 1135030266232471708) (lf 120955406614536) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 9372081034554964132026) (lf 1062958372301406278) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 2080595991) (lf 6198808653873847435288) (lf 2080595991) (lf 2080595991)) (node (lf 4362592315) (lf 1026937270790029396) (lf 4362592315) (lf 4362592315)) (node (lf 1099008067021611234) (lf 1044912087954685964) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 3227913))) (node (node (node (lf 1409359877) (lf 3391829) (lf 1409359877) (lf 1409359877)) (node (lf 1044936279962468488) (lf 6641611578635998052380) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1044945627757707400) (lf 999897533902471194) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 13429734148749317144620) (lf 8117450179329202356244) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 927837191354310790) (lf 3309953) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 1466515) (lf 1026907583976079390) (lf 1466515) (lf 1466515)) (node (lf 12618104422856248672278) (lf 5682236760618164142088) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8389566549) (lf 120954869743652) (lf 8389566549) (lf 8389566549))) (node (node (lf 85232590957988797898440714) (lf 954870335869190202) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 9224227824150620029082) (lf 864790092018352180) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 122610245099679) (lf 1062924287440945160) (lf 122610245099679) (lf 122610245099679)) (node (lf 1139548161054703836) (lf 8781650099156684619868) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 855771350710796430) (lf 6346436649659320827928) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1581121) (lf 1144040757645934694) (lf 1581121) (lf 1581121)) (node (lf 131407143297191) (lf 7231817309306648477710) (lf 131407143297191) (lf 131407143297191)) (lf 3178773))) (node (node (node (lf 1006706695) (lf 3277151) (lf 1006706695) (lf 1006706695)) (node (lf 4094009381) (lf 8412580074508629049372) (lf 4094009381) (lf 4094009381)) (node (lf 5302181903) (lf 990895284127760444) (lf 5302181903) (lf 5302181903)) (node (lf 69826438324271) (lf 1062930884510711828) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 29139004497941) (lf 107212853608476) (lf 29139004497941) (lf 29139004497941)) (node (lf 93696104730989123072213014) (lf 900812291967615016) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 6376087579) (lf 8191020976244990836744) (lf 6376087579) (lf 6376087579)) (node (lf 1040503) (lf 8560280145480326545468) (lf 1040503) (lf 1040503))) (node (node (lf 15944730714125) (lf 1026930679290298440) (lf 15944730714125) (lf 15944730714125)) (node (lf 68723839311917) (lf 1008911877164236864) (lf 68723839311917) (lf 68723839311917)) (node (lf 15101313244) (lf 8707556834106585333772) (lf 15101313244) (lf 15101313244)) (lf 9408965512754617893054)) (node (node (lf 1297089471254331416) (lf 864774698855563288) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 680003) (lf 16577003528) (lf 680003) (lf 680003)) (node (lf 66528037642341) (lf 1071934784022020110) (lf 66528037642341) (lf 66528037642341)) (lf 3195173))) (node (node (node (lf 40134926082057) (lf 3178861) (lf 40134926082057) (lf 40134926082057)) (node (lf 3154436111) (lf 8486511165991677591580) (lf 3154436111) (lf 3154436111)) (node (lf 1843401) (lf 1044943972181000243) (lf 1843401) (lf 1843401)) (node (lf 62129856946281) (lf 127553684439066) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 7822230220957885309060) (lf 1008913530189774888) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1515577) (lf 1134999473396514856) (lf 1515577) (lf 1515577)) (node (lf 12839366271999406669852) (lf 1062924286098178056) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 136905708339384) (lf 1044942874280263748) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 86322065875085) (lf 1135030264486920288) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115557138605) (lf 9298167929425630068808) (lf 106115557138605) (lf 106115557138605)) (node (lf 57731139018789) (lf 882782501369053196) (lf 57731139018789) (lf 57731139018789)) (lf 70926889394241)) (node (node (lf 88255274414894044227608610) (lf 1134990677303492632) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1026930679425286276) (lf 135799082319884) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 136904835915945) (lf 8191246159524894654478) (lf 136904835915945) (lf 136904835915945)) (lf 3522869)))) (node (node (node (node (lf 1204357) (lf 3162439) (lf 1204357) (lf 1204357)) (node (lf 2751766537) (lf 7895963154052764991516) (lf 2751766537) (lf 2751766537)) (node (lf 1477237857281687620) (lf 9932529684) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 16040943843) (lf 6936669407425293664276) (lf 16040943843) (lf 16040943843))) (node (node (lf 11611119757) (lf 3449251) (lf 11611119757) (lf 11611119757)) (node (lf 1369155862459154472) (lf 756691606333358110) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 134705007206597) (lf 127555362357352) (lf 134705007206597) (lf 134705007206597)) (node (lf 2056403) (lf 13288128548) (lf 2056403) (lf 2056403))) (node (node (lf 84122774184073) (lf 1144021519413788718) (lf 84122774184073) (lf 84122774184073)) (node (lf 16711622809) (lf 1135001672419770412) (lf 16711622809) (lf 16711622809)) (node (lf 69825498701855) (lf 130851011411976) (lf 69825498701855) (lf 69825498701855)) (node (lf 70926889361469) (lf 130856648556636) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 2080563215) (lf 7084252369413516525592) (lf 2080563215) (lf 2080563215)) (node (lf 8523341855) (lf 9298185957018279116896) (lf 8523341855) (lf 8523341855)) (node (lf 1099008067021611204) (lf 666610812592488462) (lf 1099008067021611204) (lf 1099008067021611204)) (lf 3178765))) (node (node (node (lf 2483134469) (lf 3408215) (lf 2483134469) (lf 2483134469)) (node (lf 15772016813) (lf 6862999529118679597084) (lf 15772016813) (lf 15772016813)) (node (lf 876611) (lf 135802839924772) (lf 876611) (lf 876611)) (node (lf 139104127639781) (lf 891794098670321684) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 1155209) (lf 878307490654584856) (lf 1155209) (lf 1155209)) (node (lf 93091568025198314593337364) (lf 7379472340983537303592) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 122609976533143) (lf 7305550239107557474312) (lf 122609976533143) (lf 122609976533143)) (node (lf 7852433461) (lf 129750962896932) (lf 7852433461) (lf 7852433461))) (node (node (lf 120409073885339) (lf 1135014320964337722) (lf 120409073885339) (lf 120409073885339)) (node (lf 35738222026781) (lf 1135006070466281524) (lf 35738222026781) (lf 35738222026781)) (node (lf 8265145767599913156766) (lf 7305577262904345001996) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 9335178535360133824700) (lf 1071977666184069212) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 999903581552427150) (lf 8412471985918548705304) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 8657575997) (lf 9372081032898448162936) (lf 8657575997) (lf 8657575997)) (node (lf 9076870067985174806694) (lf 8191048001141289992206) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3326229))) (node (node (node (lf 4764852231) (lf 3514795) (lf 4764852231) (lf 4764852231)) (node (lf 7315365933) (lf 9371810766343270563868) (lf 7315365933) (lf 7315365933)) (node (lf 1695943) (lf 13154803780) (lf 1695943) (lf 1695943)) (node (lf 110621361578709332567638062) (lf 103364428267546) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 83417800140907063963435012) (lf 878300893987373086) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1515671) (lf 954855487496159272) (lf 1515671) (lf 1515671)) (node (lf 14832853147) (lf 666607520231620616) (lf 14832853147) (lf 14832853147)) (node (lf 2089207) (lf 8707755023276515573828) (lf 2089207) (lf 2089207))) (node (node (lf 51129237069837) (lf 1135017070347386952) (lf 51129237069837) (lf 51129237069837)) (node (lf 95507501207548606221221916) (lf 1026926275673751616) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 106993846205060452603936802) (lf 891789696731217932) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (lf 70927023841345)) (node (node (lf 1335331) (lf 9371846792941266337816) (lf 1335331) (lf 1335331)) (node (lf 1728707) (lf 1112518859460280328) (lf 1728707) (lf 1728707)) (node (lf 66527500738601) (lf 103363622961166) (lf 66527500738601) (lf 66527500738601)) (lf 3326245))) (node (node (node (lf 79791760605869319544422404) (lf 3309933) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 11745419407) (lf 9371954881531346681884) (lf 11745419407) (lf 11745419407)) (node (lf 14430150867) (lf 16577691740) (lf 14430150867) (lf 14430150867)) (node (lf 7584211049) (lf 8560280126788628873242) (lf 7584211049) (lf 7584211049))) (node (node (lf 10268893331) (lf 1135014319756378152) (lf 10268893331) (lf 10268893331)) (node (lf 8120639541) (lf 9372080988917983051816) (lf 8120639541) (lf 8120639541)) (node (lf 123709890978005) (lf 8117414143935113560072) (lf 123709890978005) (lf 123709890978005)) (node (lf 8389615675) (lf 122059079008326) (lf 8389615675) (lf 8389615675))) (node (node (lf 121506572230797) (lf 1135032463510175844) (lf 121506572230797) (lf 121506572230797)) (node (lf 139101174472861) (lf 9150611991234194735176) (lf 139101174472861) (lf 139101174472861)) (node (lf 64328208785445) (lf 891789700623810572) (lf 64328208785445) (lf 64328208785445)) (lf 70926084087873)) (node (node (lf 3154452519) (lf 9372080980121890029592) (lf 3154452519) (lf 3154452519)) (node (lf 98530627489893313900199942) (lf 135799215783950) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 136904835670185) (lf 891790800135438350) (lf 136904835670185) (lf 136904835670185)) (lf 3473719))))) (node (node (node (node (node (lf 155653) (lf 3277117) (lf 155653) (lf 155653)) (node (lf 15503532199) (lf 8264852999531353325596) (lf 15503532199) (lf 15503532199)) (node (lf 127008023044231) (lf 12013649934) (lf 127008023044231) (lf 127008023044231)) (node (lf 1117020816129196200) (lf 130851414065166) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 13490266249) (lf 3309935) (lf 13490266249) (lf 13490266249)) (node (lf 131404458745999) (lf 9150620974244193681436) (lf 131404458745999) (lf 131404458745999)) (node (lf 8043744303020015894674) (lf 15839158380) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 958563) (lf 1062934183045595162) (lf 958563) (lf 958563))) (node (node (lf 14429642899) (lf 1026927928967725100) (lf 14429642899) (lf 14429642899)) (node (lf 8120639529) (lf 9297996777246626889772) (lf 8120639529) (lf 8120639529)) (node (lf 139103322218709) (lf 8560172030501967134728) (lf 139103322218709) (lf 139103322218709)) (node (lf 16980599003) (lf 8707854103567829532742) (lf 16980599003) (lf 16980599003))) (node (node (lf 121508719730829) (lf 136352529055856) (lf 121508719730829) (lf 121508719730829)) (node (lf 7084401006900703232156) (lf 1117002666804641864) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 130307766132963) (lf 130851279847436) (lf 130307766132963) (lf 130307766132963)) (lf 3227907))) (node (node (node (lf 1597575) (lf 3457353) (lf 1597575) (lf 1597575)) (node (lf 7046766601) (lf 9150341751067296202780) (lf 7046766601) (lf 7046766601)) (node (lf 15638012103) (lf 84665818185754) (lf 15638012103) (lf 15638012103)) (node (lf 1941613) (lf 693635715065659412) (lf 1941613) (lf 1941613))) (node (node (lf 9961593105863866925062) (lf 3391869) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 434227) (lf 8265006123018195828766) (lf 434227) (lf 434227)) (node (lf 990909030104334484) (lf 6936606350433440595976) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 9224480056518695862450) (lf 14898937892) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 101165338640520) (lf 1008913530995081268) (lf 101165338640520) (lf 101165338640520)) (node (lf 12819341499) (lf 1008901981559586862) (lf 12819341499) (lf 12819341499)) (node (lf 140202833862875) (lf 990866693402886152) (lf 140202833862875) (lf 140202833862875)) (node (lf 139105067180253) (lf 14899216478) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 52228882915343) (lf 9371648634557661675544) (lf 52228882915343) (lf 52228882915343)) (node (lf 12819325103) (lf 9372063005305799114848) (lf 12819325103) (lf 12819325103)) (node (lf 108203214755541699262988326) (lf 8117234003248553295886) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3326221))) (node (node (node (lf 10000343173) (lf 3195229) (lf 10000343173) (lf 10000343173)) (node (lf 15772115119) (lf 8486313007608072929308) (lf 15772115119) (lf 15772115119)) (node (lf 1925327) (lf 120952453488676) (lf 1925327) (lf 1925327)) (node (lf 130307833233580) (lf 130851816718356) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 5570207763) (lf 878300893853155356) (lf 5570207763) (lf 5570207763)) (node (lf 846777897163571348) (lf 8412580081105698816040) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 1794139) (lf 8781289765007005958152) (lf 1794139) (lf 1794139)) (node (lf 16980549861) (lf 120958896275516) (lf 16980549861) (lf 16980549861))) (node (node (lf 981886983818403986) (lf 1008913531800387648) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 33539064438813) (lf 900825486107148352) (lf 33539064438813) (lf 33539064438813)) (node (lf 1843297) (lf 6936669403027247153164) (lf 1843297) (lf 1843297)) (lf 115457138711704186634747966)) (node (node (lf 6509813785) (lf 7822194189957278826520) (lf 6509813785) (lf 6509813785)) (node (lf 106115624304824) (lf 806222407751811080) (lf 106115624304824) (lf 106115624304824)) (node (lf 57731273498665) (lf 882783596853886990) (lf 57731273498665) (lf 57731273498665)) (lf 3277083))) (node (node (node (lf 10134610055) (lf 3457381) (lf 10134610055) (lf 10134610055)) (node (lf 59927477723149) (lf 9371846795140289593372) (lf 59927477723149) (lf 59927477723149)) (node (lf 16040714439) (lf 1062957276212330564) (lf 16040714439) (lf 16040714439)) (node (lf 140203773452463) (lf 8191237158922709663770) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 99516339658901) (lf 1116999920575774750) (lf 99516339658901) (lf 99516339658901)) (node (lf 1564839) (lf 9371954888128416448552) (lf 1564839) (lf 1564839)) (node (lf 16846119067) (lf 8191047997842755108872) (lf 16846119067) (lf 16846119067)) (node (lf 13872528070710259515448) (lf 130855037943876) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 4093878285) (lf 1135023667417153620) (lf 4093878285) (lf 4093878285)) (node (lf 139101174472891) (lf 1135012667536048192) (lf 139101174472891) (lf 139101174472891)) (node (lf 15504007331) (lf 103363488743436) (lf 15504007331) (lf 15504007331)) (lf 70927023743041)) (node (node (lf 1859747) (lf 9298167903037351002136) (lf 1859747) (lf 1859747)) (node (lf 11953940559313576148996) (lf 1112497969007476748) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 66527500509225) (lf 107761669537806) (lf 66527500509225) (lf 66527500509225)) (lf 3309873)))) (node (node (node (node (lf 286727) (lf 3547567) (lf 286727) (lf 286727)) (node (lf 8486285992611741450374) (lf 9371657643955939688476) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8486466154191170060422) (lf 999897533097164814) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315742819) (lf 8781641049076476379150) (lf 7315742819) (lf 7315742819))) (node (node (lf 122891) (lf 3391859) (lf 122891) (lf 122891)) (node (lf 7583686697) (lf 9298275991627431346204) (lf 7583686697) (lf 7583686697)) (node (lf 64327135043605) (lf 15973376110) (lf 64327135043605) (lf 64327135043605)) (node (lf 2007267) (lf 990895278289027108) (lf 2007267) (lf 2007267))) (node (node (lf 7895918115861830975622) (lf 878300895061114926) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12416622745) (lf 9150449846254446313516) (lf 12416622745) (lf 12416622745)) (node (lf 1008927827197329564) (lf 8191246156226359771144) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 17114816699) (lf 8781695123058330501190) (lf 17114816699) (lf 17114816699))) (node (node (lf 990895282651873420) (lf 1144050657881211000) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 9298010295745849426076) (lf 9372062992111659581512) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 130307766132933) (lf 8781641047976964751372) (lf 130307766132933) (lf 130307766132933)) (lf 3383707))) (node (node (node (lf 873787397950718084) (lf 3293515) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 101166412513416) (lf 7084324429206577840156) (lf 101166412513416) (lf 101166412513416)) (node (lf 13490495625) (lf 10335182874) (lf 13490495625) (lf 13490495625)) (node (lf 62129722662957) (lf 103364025614356) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 11745353871) (lf 3383707) (lf 11745353871) (lf 11745353871)) (node (lf 1482931) (lf 8486511167091189219358) (lf 1482931) (lf 1482931)) (node (lf 1098999269653250196) (lf 8781280757807751200776) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 8121131093) (lf 1048612) (lf 8121131093) (lf 8121131093))) (node (node (lf 85231410240267290920763402) (lf 1135014320561684532) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 138001394393243) (lf 7084387492795500675124) (lf 138001394393243) (lf 138001394393243)) (node (lf 140202833862863) (lf 999873892657643528) (lf 140202833862863) (lf 140202833862863)) (node (lf 139104664527037) (lf 130857722298476) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 122608365592731) (lf 8486213926217247342616) (lf 122608365592731) (lf 122608365592731)) (node (lf 17114325167) (lf 1117018059967430756) (lf 17114325167) (lf 17114325167)) (node (lf 128108608413863) (lf 666610818766503950) (lf 128108608413863) (lf 128108608413863)) (lf 3260687))) (node (node (node (lf 13221666949) (lf 3342685) (lf 13221666949) (lf 13221666949)) (node (lf 128655344107682) (lf 7379562406379015110684) (lf 128655344107682) (lf 128655344107682)) (node (lf 128657491869890) (lf 891816085010481203) (lf 128657491869890) (lf 128657491869890)) (node (lf 1957999) (lf 990873290472652820) (lf 1957999) (lf 1957999))) (node (node (lf 14161240211) (lf 954870333855924252) (lf 14161240211) (lf 14161240211)) (node (lf 1098981675319574676) (lf 9371810772940340330536) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 6241869851) (lf 6936642379230459625480) (lf 6241869851) (lf 6241869851)) (node (lf 16443547829) (lf 130854501072956) (lf 16443547829) (lf 16443547829))) (node (node (lf 1946378253) (lf 1116999922857476160) (lf 1946378253) (lf 1946378253)) (node (lf 35738221977629) (lf 954868681635692608) (lf 35738221977629) (lf 35738221977629)) (node (lf 8657838173) (lf 8117261023746805940236) (lf 8657838173) (lf 8657838173)) (lf 1148555360443678910)) (node (node (lf 6510092317) (lf 7084360455804573614104) (lf 6510092317) (lf 6510092317)) (node (lf 1597507) (lf 1112492471180820488) (lf 1597507) (lf 1597507)) (node (lf 66527500755017) (lf 999877188910350350) (lf 66527500755017) (lf 66527500755017)) (lf 3211553))) (node (node (node (lf 13356032135) (lf 3457383) (lf 13356032135) (lf 13356032135)) (node (lf 130304812884109) (lf 8265105201110486532124) (lf 130304812884109) (lf 130304812884109)) (node (lf 16040714383) (lf 13289021510) (lf 16040714383) (lf 16040714383)) (node (lf 1144045712696787118) (lf 891797397205205018) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 7822230220957885309074) (lf 878307491728326696) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 2023591) (lf 1035920280788975656) (lf 2023591) (lf 2023591)) (node (lf 53332555767837) (lf 891787497707962376) (lf 53332555767837) (lf 53332555767837)) (node (lf 1121531563521933496) (lf 8707854102468317904964) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 51129237020685) (lf 1026943873429831776) (lf 51129237020685) (lf 51129237020685)) (node (lf 103916399599773) (lf 9372081002112122585152) (lf 103916399599773) (lf 103916399599773)) (node (lf 55531981545509) (lf 8117450174931155845132) (lf 55531981545509) (lf 55531981545509)) (lf 70926889590849)) (node (node (lf 55528894308389) (lf 1035911484695953432) (lf 55528894308389) (lf 55528894308389)) (node (lf 125907571875973) (lf 16577036300) (lf 125907571875973) (lf 125907571875973)) (node (lf 128108608659657) (lf 8707745986390446866446) (lf 128108608659657) (lf 128108608659657)) (lf 3424565)))) (node (node (node (node (lf 548899) (lf 3260741) (lf 548899) (lf 548899)) (node (lf 7046766631) (lf 7084306414808068325404) (lf 7046766631) (lf 7046766631)) (node (lf 40136939708425) (lf 846775146168942612) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906726115) (lf 8707908115977032499214) (lf 15906726115) (lf 15906726115))) (node (node (lf 1206988890263601156) (lf 3375481) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 7583834157) (lf 6641584558137745408030) (lf 7583834157) (lf 7583834157)) (node (lf 121510330785989) (lf 1048695) (lf 121510330785989) (lf 121510330785989)) (node (lf 2023635) (lf 990899676335603748) (lf 2023635) (lf 2023635))) (node (node (lf 3825410069) (lf 1026927929101942830) (lf 3825410069) (lf 3825410069)) (node (lf 16711688377) (lf 9371846803936382615596) (lf 16711688377) (lf 16711688377)) (node (lf 1826911) (lf 122054918258696) (lf 1826911) (lf 1826911)) (node (lf 2072701) (lf 122060555403356) (lf 2072701) (lf 2072701))) (node (node (lf 2080595983) (lf 6346382606463792283672) (lf 2080595983) (lf 2080595983)) (node (lf 4362592303) (lf 9298185950421209350228) (lf 4362592303) (lf 4362592303)) (node (lf 1062977070778040516) (lf 8781713105571002810380) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3260681))) (node (node (node (lf 2483101701) (lf 3490133) (lf 2483101701) (lf 2483101701)) (node (lf 127555698237576) (lf 7084333436405832597532) (lf 127555698237576) (lf 127555698237576)) (node (lf 745551) (lf 1044919782925033498) (lf 745551) (lf 745551)) (node (lf 13429788193594314407980) (lf 8707745989688981749780) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 9597722761) (lf 878287699444989976) (lf 9597722761) (lf 9597722761)) (node (lf 1482805) (lf 1144001175227334686) (lf 1482805) (lf 1482805)) (node (lf 12618104419007622332438) (lf 639585916293333000) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8389566517) (lf 1071978764487606308) (lf 8389566517) (lf 8389566517))) (node (node (lf 85232590957989897410068490) (lf 1008913531397734458) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1548349) (lf 9298023803242437673012) (lf 1548349) (lf 1548349)) (node (lf 140202699612319) (lf 1071931486695702536) (lf 140202699612319) (lf 140202699612319)) (node (lf 1139548161054703804) (lf 8781695135152958406748) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 999886538786652302) (lf 7084306412609045069848) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 532543) (lf 1135043453861691504) (lf 532543) (lf 532543)) (node (lf 9076870068535266394310) (lf 7305604285601620901902) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3195157))) (node (node (node (lf 1543577607) (lf 3318163) (lf 1543577607) (lf 1543577607)) (node (lf 3020201997) (lf 864776897878818844) (lf 3020201997) (lf 3020201997)) (node (lf 7449862223) (lf 999902477677985843) (lf 7449862223) (lf 7449862223)) (node (lf 69826438291503) (lf 891797393312612378) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 46731190542357) (lf 1116999920441557020) (lf 46731190542357) (lf 46731190542357)) (node (lf 1515699) (lf 9150485872852442087464) (lf 1515699) (lf 1515699)) (node (lf 14967087323) (lf 8559955857719852957704) (lf 14967087323) (lf 14967087323)) (node (lf 974951) (lf 8781641074365243818044) (lf 974951) (lf 974951))) (node (node (lf 33537051025429) (lf 1035937878545055816) (lf 33537051025429) (lf 33537051025429)) (node (lf 68723839311901) (lf 9150593972437638709312) (lf 68723839311901) (lf 68723839311901)) (node (lf 6913040483) (lf 693631317019148300) (lf 6913040483) (lf 6913040483)) (lf 70927023841401)) (node (node (lf 1297089473536049180) (lf 9298023787849274884120) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 811075) (lf 990866690986631176) (lf 811075) (lf 811075)) (node (lf 62129454227529) (lf 78073915801614) (lf 62129454227529) (lf 62129454227529)) (lf 3227941))) (node (node (node (lf 9740061028098481635332) (lf 3195245) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 4228243471) (lf 1008892085954936860) (lf 4228243471) (lf 4228243471)) (node (lf 15034073288) (lf 14764703795) (lf 15034073288) (lf 15034073288)) (node (lf 70926084202605) (lf 129752707727386) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 2080579607) (lf 1026927928699289640) (lf 2080579607) (lf 2080579607)) (node (lf 4362543157) (lf 1144006672785473576) (lf 4362543157) (lf 4362543157)) (node (lf 12839492374438441861148) (lf 74775380918280) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 8523849851) (lf 8781713136357328388164) (lf 8523849851) (lf 8523849851))) (node (node (lf 103914386186389) (lf 1144037463741677664) (lf 103914386186389) (lf 103914386186389)) (node (lf 139101174472885) (lf 9371954905720602493000) (lf 139101174472885) (lf 139101174472885)) (node (lf 64328745918533) (lf 108861046964236) (lf 64328745918533) (lf 64328745918533)) (lf 70926621089889)) (node (node (lf 88255274378863047984037892) (lf 1143997876692451352) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1026937276495052932) (lf 806225706689396750) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 128108608430249) (lf 8560181040999756775438) (lf 128108608430249) (lf 128108608430249)) (lf 3359031)))) (node (node (node (node (lf 1335429) (lf 3227975) (lf 1335429) (lf 1335429)) (node (lf 7046766629) (lf 8264898035527627112476) (lf 7046766629) (lf 7046766629)) (node (lf 1477237857281687560) (lf 12013699092) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 16846282987) (lf 7231817312605183361044) (lf 16846282987) (lf 16846282987))) (node (node (lf 94568470126724) (lf 3473785) (lf 94568470126724) (lf 94568470126724)) (node (lf 1369155863667130412) (lf 7084324430306089467934) (lf 1369155863667130412) (lf 1369155863667130412)) (node (lf 121510330671253) (lf 135805256335464) (lf 121510330671253) (lf 121510330671253)) (node (lf 2056371) (lf 999907975236206628) (lf 2056371) (lf 2056371))) (node (node (lf 101715094446217) (lf 878304193998700596) (lf 101715094446217) (lf 101715094446217)) (node (lf 1531963) (lf 1144008871808729132) (lf 1531963) (lf 1531963)) (node (lf 69825364418591) (lf 9127854088) (lf 69825364418591) (lf 69825364418591)) (node (lf 68727329366109) (lf 14764998748) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 6375596055) (lf 7822122132363240767512) (lf 6375596055) (lf 6375596055)) (node (lf 12953575611) (lf 1117015860944175200) (lf 12953575611) (lf 12953575611)) (node (lf 1892455) (lf 6936642382528994508814) (lf 1892455) (lf 1892455)) (lf 3195149))) (node (node (node (lf 4630618117) (lf 3424599) (lf 4630618117) (lf 4630618117)) (node (lf 12550774947) (lf 7084360458003596869660) (lf 12550774947) (lf 12550774947)) (node (lf 876635) (lf 417828) (lf 876635) (lf 876635)) (node (lf 130307900350637) (lf 120956211920916) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 9530605704) (lf 900827138058944536) (lf 9530605704) (lf 9530605704)) (node (lf 93091568007182266614972436) (lf 774711502401011752) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1108007568553951430) (lf 78074452492296) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16980582645) (lf 107764756545596) (lf 16980582645) (lf 16980582645))) (node (node (lf 120409073901723) (lf 1144021520219095098) (lf 120409073901723) (lf 120409073901723)) (node (lf 68723839311931) (lf 9298023806540972556346) (lf 68723839311931) (lf 68723839311931)) (node (lf 9371954918371161194654) (lf 81373255860236) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 1139544861982818492) (lf 8781713150650979549278) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 2080612377) (lf 8486258962213521129496) (lf 2080612377) (lf 2080612377)) (node (lf 532537) (lf 2023475) (lf 532537) (lf 532537)) (node (lf 1908841) (lf 8559982882616152113166) (lf 1908841) (lf 1908841)) (lf 3375385))) (node (node (node (lf 9597689991) (lf 3162467) (lf 9597689991) (lf 9597689991)) (node (lf 7315234829) (lf 8412616103305648078876) (lf 7315234829) (lf 7315234829)) (node (lf 1827023) (lf 13154312260) (lf 1827023) (lf 1827023)) (node (lf 110621361578709332299202606) (lf 8117414153830718210074) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 83418980732527781374738436) (lf 878307491057238046) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 2023609) (lf 9298113868637915480104) (lf 2023609) (lf 2023609)) (node (lf 14967070931) (lf 7231817306008113594376) (lf 14967070931) (lf 14967070931)) (node (lf 2023655) (lf 120959433146436) (lf 2023655) (lf 2023655))) (node (node (lf 51131384569883) (lf 1144024269602144328) (lf 51131384569883) (lf 51131384569883)) (node (lf 95509714830349899919622172) (lf 9150611986836148224064) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 15504023779) (lf 9395535884) (lf 15504023779) (lf 15504023779)) (lf 70927023808625)) (node (node (lf 2617548835) (lf 954846691403137048) (lf 2617548835) (lf 2617548835)) (node (lf 1859779) (lf 1112519958971924488) (lf 1859779) (lf 1859779)) (node (lf 57731139051561) (lf 8117414147233648443406) (lf 57731139051561) (lf 57731139051561)) (lf 3457321))) (node (node (node (lf 9740205152083657170950) (lf 3342701) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 16040452263) (lf 1026906484464451612) (lf 16040452263) (lf 16040452263)) (node (lf 14698586323) (lf 14898937907) (lf 14698586323) (lf 14698586323)) (node (lf 8657969263) (lf 8781641055673546145818) (lf 8657969263) (lf 8657969263))) (node (node (lf 10671562903) (lf 1144021519011135528) (lf 10671562903) (lf 10671562903)) (node (lf 4362543145) (lf 6862999537914772619308) (lf 4362543145) (lf 4362543145)) (node (lf 139103322218715) (lf 8781496930589865377800) (lf 139103322218715) (lf 139103322218715)) (node (lf 8523833403) (lf 127556637229126) (lf 8523833403) (lf 8523833403))) (node (node (lf 121508719730843) (lf 1144039662764933220) (lf 121508719730843) (lf 121508719730843)) (node (lf 103915996946589) (lf 9371972920119112007752) (lf 103915996946589) (lf 103915996946589)) (node (lf 107598678076773038304280644) (lf 120955675049996) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 116061638510497148122693696)) (node (node (lf 6912548903) (lf 6198817663272125448220) (lf 6912548903) (lf 6912548903)) (node (lf 98531217785703672605851654) (lf 1112492471583473678) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1117020816129425608) (lf 120955809267726) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3522871))))) (node (node (node (node (node (lf 286725) (lf 3309885) (lf 286725) (lf 286725)) (node (lf 15503515811) (lf 711654510547943452) (lf 15503515811) (lf 15503515811)) (node (lf 8486466157489772093634) (lf 9530433550) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1117020815994978472) (lf 9530507278) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 110512261243017) (lf 3342703) (lf 110512261243017) (lf 110512261243017)) (node (lf 1071961176664227982) (lf 1116978477548830748) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1744981) (lf 15838666860) (lf 1744981) (lf 1744981)) (node (lf 111830139851395718072385586) (lf 882808885621522468) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10671546503) (lf 107213927350316) (lf 10671546503) (lf 10671546503)) (node (lf 8120639513) (lf 8265006130714777223212) (lf 8120639513) (lf 8120639513)) (node (lf 123709890928797) (lf 8707745983091911983112) (lf 123709890928797) (lf 123709890928797)) (node (lf 16980598971) (lf 8781641079862801956934) (lf 16980598971) (lf 16980598971))) (node (node (lf 846763051944411276) (lf 138551552344176) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 9298023808194401697964) (lf 1135017065582559304) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 128108474425541) (lf 9396289548) (lf 128108474425541) (lf 128108474425541)) (lf 3252619))) (node (node (node (lf 1335443) (lf 3162443) (lf 1335443) (lf 1335443)) (node (lf 89464347826474012186542088) (lf 9297915703657241051164) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 13490512009) (lf 846775146571595802) (lf 13490512009) (lf 13490512009)) (node (lf 68727060930667) (lf 882786895388770324) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 9961593105864873598986) (lf 3416479) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 483379) (lf 864777997390446622) (lf 483379) (lf 483379)) (node (lf 1098999269653364884) (lf 76974940848136) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2007157) (lf 15570108452) (lf 2007157) (lf 2007157))) (node (node (lf 101165338624136) (lf 1026927929504596020) (lf 101165338624136) (lf 101165338624136)) (node (lf 105016045559963) (lf 9150593962542034059310) (lf 105016045559963) (lf 105016045559963)) (node (lf 123710025195679) (lf 8560289124092278980616) (lf 123710025195679) (lf 123710025195679)) (node (lf 139105067180221) (lf 129757942218856) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 87421577519247) (lf 6198817661073102192664) (lf 87421577519247) (lf 87421577519247)) (node (lf 12819325087) (lf 9372081019704308629600) (lf 12819325087) (lf 12819325087)) (node (lf 131407277777123) (lf 8559955861018387841038) (lf 131407277777123) (lf 131407277777123)) (lf 3162383))) (node (node (node (lf 13221568645) (lf 3244381) (lf 13221568645) (lf 13221568645)) (node (lf 102266259734690) (lf 9297969746852769595420) (lf 102266259734690) (lf 102266259734690)) (node (lf 1794243) (lf 122052099334180) (lf 1794243) (lf 1794243)) (node (lf 138554371817644) (lf 9933160468) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 10134659219) (lf 878304192388087836) (lf 10134659219) (lf 10134659219)) (node (lf 1098981675520925874) (lf 864783494948585512) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 6376104027) (lf 639585922467348488) (lf 6376104027) (lf 6376104027)) (node (lf 16980549845) (lf 122058407919676) (lf 16980549845) (lf 16980549845))) (node (node (lf 981886983952621714) (lf 1026927930309902400) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 68723570860077) (lf 9150485886046581620800) (lf 68723570860077) (lf 68723570860077)) (node (lf 70925010329693) (lf 7231817308207136849932) (lf 70925010329693) (lf 70925010329693)) (lf 140204578824415)) (node (node (lf 6510092319) (lf 9150368770466037219352) (lf 6510092319) (lf 6510092319)) (node (lf 12953567420) (lf 1112470480947937288) (lf 12953567420) (lf 12953567420)) (node (lf 66528037642343) (lf 891790796242845710) (lf 66528037642343) (lf 66528037642343)) (lf 3293467))) (node (node (node (lf 11208351879) (lf 3539301) (lf 11208351879) (lf 11208351879)) (node (lf 12684992653) (lf 8265096193911231774748) (lf 12684992653) (lf 12684992653)) (node (lf 13893165199) (lf 107764153057348) (lf 13893165199) (lf 13893165199)) (node (lf 1144045712696983758) (lf 8707745992987516633114) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 117110136316053) (lf 1135014319085289502) (lf 117110136316053) (lf 117110136316053)) (node (lf 1564823) (lf 8486529186987256873000) (lf 1564823) (lf 1564823)) (node (lf 9224371956933029675162) (lf 8781343808202534502408) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 13872496543863466164280) (lf 13154385988) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 6241361933) (lf 1144030866671910996) (lf 6241361933) (lf 6241361933)) (node (lf 103916399665325) (lf 1144019866925006912) (lf 103916399665325) (lf 103916399665325)) (node (lf 8634112179769926238370) (lf 8117414146134136815628) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 70927023611969)) (node (node (lf 55528894275619) (lf 8486529178191163850776) (lf 55528894275619) (lf 55528894275619)) (node (lf 11953940565910645915652) (lf 9395658764) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 108807456308923179341512744) (lf 8117450176030667472910) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3326257)))) (node (node (node (node (lf 548871) (lf 3178821) (lf 548871) (lf 548871)) (node (lf 1384489) (lf 6346436651858344083484) (lf 1384489) (lf 1384489)) (node (lf 8486466157489704943750) (lf 1112511163281424398) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8255283307) (lf 990869991937769486) (lf 8255283307) (lf 8255283307))) (node (node (lf 221195) (lf 3473779) (lf 221195) (lf 221195)) (node (lf 7583834159) (lf 9372062967922403770396) (lf 7583834159) (lf 7583834159)) (node (lf 12544308438262509879364) (lf 15972884590) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2007251) (lf 1062952873400696868) (lf 2007251) (lf 2007251))) (node (node (lf 1253401) (lf 878307492130979886) (lf 1253401) (lf 1253401)) (node (lf 16711622837) (lf 9298023798844391161900) (lf 16711622837) (lf 16711622837)) (node (lf 1135030266232520860) (lf 8560181037701221892104) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 16846250171) (lf 1044943973791891526) (lf 16846250171) (lf 16846250171))) (node (node (lf 990895282651824268) (lf 1144052856904466556) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 9298023808193998979228) (lf 9372081006510169096264) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 134705812644037) (lf 8707863078881247084556) (lf 134705812644037) (lf 134705812644037)) (lf 3178761))) (node (node (node (lf 1089541) (lf 3342667) (lf 1089541) (lf 1089541)) (node (lf 127555698237606) (lf 7379472334386467536924) (lf 127555698237606) (lf 127555698237606)) (node (lf 128106595131529) (lf 12013748250) (lf 128106595131529) (lf 128106595131529)) (node (lf 68726792429613) (lf 8117414150532183326740) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 13892837519) (lf 3539327) (lf 13892837519) (lf 13892837519)) (node (lf 1532083) (lf 1008893185466564638) (lf 1532083) (lf 1532083)) (node (lf 1761367) (lf 630578723212591112) (lf 1761367) (lf 1761367)) (node (lf 8121131061) (lf 1062970465587003428) (lf 8121131061) (lf 8121131061))) (node (node (lf 85232590831888008332066826) (lf 1144021519816441908) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12819325083) (lf 9297996781644673400884) (lf 12819325083) (lf 12819325083)) (node (lf 140202833862815) (lf 1044909888931430408) (lf 140202833862815) (lf 140202833862815)) (node (lf 139104664395965) (lf 15838740588) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 122606218043535) (lf 711652311524687896) (lf 122606218043535) (lf 122606218043535)) (node (lf 17114325151) (lf 1144039658134306916) (lf 17114325151) (lf 17114325151)) (node (lf 131407143526599) (lf 693632410356760590) (lf 131407143526599) (lf 131407143526599)) (lf 3293455))) (node (node (node (lf 882786900221427845) (lf 3162463) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 128655344124066) (lf 7822284264148849655836) (lf 128655344124066) (lf 128655344124066)) (node (lf 6375989319) (lf 12616958003) (lf 6375989319) (lf 6375989319)) (node (lf 69826572574823) (lf 999880489727410196) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 7748434236364146507923) (lf 1008913529384468508) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 466983) (lf 8412616109902717845544) (lf 466983) (lf 466983)) (node (lf 6376087635) (lf 7231790284410349322248) (lf 6376087635) (lf 6376087635)) (node (lf 16443416757) (lf 12617515068) (lf 16443416757) (lf 16443416757))) (node (node (lf 4093878299) (lf 1135014321366990912) (lf 4093878299) (lf 4093878299)) (node (lf 68723839311925) (lf 9150539929242110165056) (lf 68723839311925) (lf 68723839311925)) (node (lf 1585337444088922204) (lf 8191048000041778364428) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 1148555360443547838)) (node (node (lf 6510092313) (lf 7822284261949826400280) (lf 6510092313) (lf 6510092313)) (node (lf 565315) (lf 9127223304) (lf 565315) (lf 565315)) (node (lf 66527500754985) (lf 1044913185855143950) (lf 66527500754985) (lf 66527500754985)) (lf 3277089))) (node (node (node (lf 7305658333200028598407) (lf 3309929) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 129754989961356) (lf 9371909845535072895004) (lf 129754989961356) (lf 129754989961356)) (node (lf 1695945) (lf 13288529990) (lf 1695945) (lf 1695945)) (node (lf 1144045712428351662) (lf 120956614574106) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 7822230218758660702340) (lf 900827139132686376) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 2023575) (lf 9150620980841263448104) (lf 2023575) (lf 2023575)) (node (lf 68725987057693) (lf 9127100424) (lf 68725987057693) (lf 68725987057693)) (node (lf 136905708437688) (lf 8781641078763290329156) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 51131384569877) (lf 123158389456992) (lf 51131384569877) (lf 51131384569877)) (node (lf 139100906021037) (lf 9371900862525073948744) (lf 139100906021037) (lf 139100906021037)) (node (lf 59930430971973) (lf 8707745985290935238668) (lf 59930430971973) (lf 59930430971973)) (lf 70926889525345)) (node (node (lf 55528894341157) (lf 9150620972045170425880) (lf 55528894341157) (lf 55528894341157)) (node (lf 1026937276696404162) (lf 1062947927746248716) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 128108608659625) (lf 882783600880680974) (lf 128108608659625) (lf 128108608659625)) (lf 3473717)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293509) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57727112241161) (lf 7379454319987958022172) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729259986953) (lf 882803943187972116) (lf 57729259986953) (lf 57729259986953)) (node (lf 16846266603) (lf 1044913187466313742) (lf 16846266603) (lf 16846266603))) (node (node (lf 1206988891270258698) (lf 3408249) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 7583834153) (lf 7084306415907579953182) (lf 7583834153) (lf 7583834153)) (node (lf 121510330785941) (lf 2023552) (lf 121510330785941) (lf 121510330785941)) (node (lf 2023603) (lf 1062957271447273508) (lf 2023603) (lf 2023603))) (node (node (lf 3825410057) (lf 107214061568046) (lf 3825410057) (lf 3825410057)) (node (lf 12416524441) (lf 1008900882047959084) (lf 12416524441) (lf 12416524441)) (node (lf 69825498701911) (lf 127552476479496) (lf 69825498701911) (lf 69825498701911)) (node (lf 70926889492573) (lf 127558113624156) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 4228112411) (lf 6420169582758764707864) (lf 4228112411) (lf 4228112411)) (node (lf 4228341807) (lf 1144030862041284692) (lf 4228341807) (lf 4228341807)) (node (lf 1099005867797004484) (lf 1062926486464200716) (lf 1099005867797004484) (lf 1099005867797004484)) (lf 3293449))) (node (node (node (lf 4630585349) (lf 3539285) (lf 4630585349) (lf 4630585349)) (node (lf 11745468579) (lf 8264925057125391384604) (lf 11745468579) (lf 11745468579)) (node (lf 876623) (lf 103358119960612) (lf 876623) (lf 876623)) (node (lf 13429788191944845590572) (lf 882786899415564308) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 1171597) (lf 878294296514854936) (lf 1171597) (lf 1171597)) (node (lf 33538661720085) (lf 6641602578033813061672) (lf 33538661720085) (lf 33538661720085)) (node (lf 122609976631495) (lf 6936615357632695353352) (lf 122609976631495) (lf 122609976631495)) (node (lf 7852564565) (lf 122054381387812) (lf 7852564565) (lf 7852564565))) (node (node (lf 102815008792731) (lf 107214866874426) (lf 102815008792731) (lf 102815008792731)) (node (lf 35738222026805) (lf 9371846808334429126708) (lf 35738222026805) (lf 35738222026805)) (node (lf 140202699579551) (lf 78074720927756) (lf 140202699579551) (lf 140202699579551)) (node (lf 1139548161054572732) (lf 8781713149551467921500) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 999903581552459926) (lf 7379454317788934766616) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 532541) (lf 1144050653250650224) (lf 532541) (lf 532541)) (node (lf 9076870068535266394278) (lf 84671925010446) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3227925))) (node (node (node (lf 4764803079) (lf 3342687) (lf 4764803079) (lf 4764803079)) (node (lf 7315234853) (lf 9150449837458353291292) (lf 7315234853) (lf 7315234853)) (node (lf 6375989263) (lf 1044938474622779443) (lf 6375989263) (lf 6375989263)) (node (lf 110621361578709332567834702) (lf 10335059994) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 46732801155093) (lf 1135014318951071772) (lf 46732801155093) (lf 46732801155093)) (node (lf 1564857) (lf 9371846801737359360040) (lf 1564857) (lf 1564857)) (node (lf 14832853203) (lf 8707529810309797806088) (lf 14832853203) (lf 14832853203)) (node (lf 974935) (lf 108864805060676) (lf 974935) (lf 974935))) (node (node (lf 51129237069845) (lf 109964249923656) (lf 51129237069845) (lf 51129237069845)) (node (lf 33538661785629) (lf 9298167925027583557696) (lf 33538661785629) (lf 33538661785629)) (node (lf 7181475939) (lf 846753699786424332) (lf 7181475939) (lf 7181475939)) (lf 70927023841393)) (node (node (lf 1297089473536049176) (lf 9371810764144247308312) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 1614019) (lf 999897532694511624) (lf 1614019) (lf 1614019)) (node (lf 62129454227497) (lf 7231970431693979353102) (lf 62129454227497) (lf 62129454227497)) (lf 3260709))) (node (node (node (lf 9740205143286557491204) (lf 3244397) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 7449600047) (lf 9150593952646429409308) (lf 7449600047) (lf 7449600047)) (node (lf 5839167571) (lf 14765416540) (lf 5839167571) (lf 5839167571)) (node (lf 7584211053) (lf 130852219371546) (lf 7584211053) (lf 7584211053))) (node (node (lf 5838675991) (lf 107213658914856) (lf 5838675991) (lf 5838675991)) (node (lf 3825639465) (lf 9298275998224501112872) (lf 3825639465) (lf 3825639465)) (node (lf 12839492372788973043740) (lf 7231970428395444469768) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 8389615723) (lf 1062957272789778500) (lf 8389615723) (lf 8389615723))) (node (node (lf 121506572230805) (lf 125357412712548) (lf 121506572230805) (lf 121506572230805)) (node (lf 106115557073053) (lf 8486529204579442917448) (lf 106115557073053) (lf 106115557073053)) (node (lf 64328745918501) (lf 8117459182130410602508) (lf 64328745918501) (lf 64328745918501)) (lf 70926621089857)) (node (node (lf 88255274414894044026257412) (lf 9298275989428408090648) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1630279) (lf 1112470481350590478) (lf 1630279) (lf 1630279)) (node (lf 136904835899593) (lf 8707754993589701623822) (lf 136904835899593) (lf 136904835899593)) (lf 3408183)))) (node (node (node (node (lf 1597573) (lf 3293511) (lf 1597573) (lf 1597573)) (node (lf 57727112224777) (lf 8412471988117571960860) (lf 57727112224777) (lf 57727112224777)) (node (lf 13490512069) (lf 9933086740) (lf 13490512069) (lf 13490512069)) (node (lf 1958123) (lf 7305604288900155785236) (lf 1958123) (lf 1958123))) (node (node (lf 1171471) (lf 3187075) (lf 1171471) (lf 1171471)) (node (lf 1369155863667130408) (lf 8412490003615593103390) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 134705007206549) (lf 135805658988654) (lf 134705007206549) (lf 134705007206549)) (node (lf 1859795) (lf 1062958370958917668) (lf 1859795) (lf 1859795))) (node (node (lf 828746454143238280) (lf 878307492533633076) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 11585104751533025091634) (lf 7379562416274619760686) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 105784551419033653416149022) (lf 8191345235418162102280) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 68726792364093) (lf 127558247841886) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 4228112399) (lf 8264843990133075312664) (lf 4228112399) (lf 4228112399)) (node (lf 12953575599) (lf 1135030259722092640) (lf 12953575599) (lf 12953575599)) (node (lf 61029942616163) (lf 7231790287708884205582) (lf 61029942616163) (lf 61029942616163)) (lf 3244301))) (node (node (node (lf 2483200005) (lf 3473751) (lf 2483200005) (lf 2483200005)) (node (lf 15772115117) (lf 7379508363183486566428) (lf 15772115117) (lf 15772115117)) (node (lf 12175328519692063621130) (lf 1466404) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 139104127639725) (lf 122055723565076) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1204243) (lf 107212585173016) (lf 1204243) (lf 1204243)) (node (lf 103916265447573) (lf 7379481348182792060968) (lf 103916265447573) (lf 103916265447573)) (node (lf 1108007568553951382) (lf 8117206978352254140424) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16712114405) (lf 8117450201319434911804) (lf 16712114405) (lf 16712114405))) (node (node (lf 837756402579759250) (lf 900827140743299136) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 33539064504365) (lf 9371846811632964010042) (lf 33539064504365) (lf 33539064504365)) (node (lf 9371954918371161129118) (lf 8559955859918876213260) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 2089087) (lf 1062977063999078504) (lf 2089087) (lf 2089087))) (node (node (lf 4362330141) (lf 756688307798474776) (lf 4362330141) (lf 4362330141)) (node (lf 1056833) (lf 135805256138803) (lf 1056833) (lf 1056833)) (node (lf 62129454243941) (lf 8781343811501069385742) (lf 62129454243941) (lf 62129454243941)) (lf 3162395))) (node (node (node (lf 10134560903) (lf 3342691) (lf 10134560903) (lf 10134560903)) (node (lf 33538124849165) (lf 8486403079600620503068) (lf 33538124849165) (lf 33538124849165)) (node (lf 1958095) (lf 16577495108) (lf 1958095) (lf 1958095)) (node (lf 140203773485287) (lf 8560136011600552755226) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 83418980840616371656237074) (lf 900827138461597726) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 1564851) (lf 1008898683024703528) (lf 1564851) (lf 1564851)) (node (lf 16846151899) (lf 7305604282303086018568) (lf 16846151899) (lf 16846151899)) (node (lf 2023639) (lf 122058944790596) (lf 2023639) (lf 2023639))) (node (node (lf 1946329101) (lf 1008922877850550356) (lf 1946329101) (lf 1946329101)) (node (lf 95509714830349899516968988) (lf 9371972915721065496640) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 15772459235) (lf 990868890009763852) (lf 15772459235) (lf 15772459235)) (lf 70927023808609)) (node (node (lf 6644080675) (lf 9371900836136794882072) (lf 6644080675) (lf 6644080675)) (node (lf 1613893) (lf 98415418540040) (lf 1613893) (lf 1613893)) (node (lf 66528037642313) (lf 8560136005003482988558) (lf 66528037642313) (lf 66528037642313)) (lf 3178801))) (node (node (node (lf 9740205152083657170948) (lf 3162479) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 12819226767) (lf 9150611967044938924060) (lf 12819226767) (lf 12819226767)) (node (lf 14295916691) (lf 14899634270) (lf 14295916691) (lf 14295916691)) (node (lf 7584194665) (lf 8560289133987883630618) (lf 7584194665) (lf 7584194665))) (node (node (lf 10268893319) (lf 878297596391964716) (lf 10268893319) (lf 10268893319)) (node (lf 4362543129) (lf 7084360466799689891884) (lf 4362543129) (lf 4362543129)) (node (lf 139103053766869) (lf 7305793433487435923464) (lf 139103053766869) (lf 139103053766869)) (node (lf 8255266875) (lf 129755660517446) (lf 8255266875) (lf 8255266875))) (node (node (lf 103914386137229) (lf 126456924340326) (lf 103914386137229) (lf 103914386137229)) (node (lf 139100905971885) (lf 1035937872975020104) (lf 139100905971885) (lf 139100905971885)) (node (lf 107598678076773038304280612) (lf 122055186694156) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 116061638510494949099438144)) (node (node (lf 6912598055) (lf 6641539521041959993372) (lf 6912598055) (lf 6912598055)) (node (lf 98531217821732469624815622) (lf 891811142040076302) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1117020816129425576) (lf 122055320911886) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3359035))))) (node (node (node (node (node (lf 548869) (lf 3326269) (lf 548869) (lf 548869)) (node (lf 15503581351) (lf 9150296715071022415900) (lf 15503581351) (lf 15503581351)) (node (lf 7896134315035445444742) (lf 16577052686) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1925227) (lf 8191345238716696985614) (lf 1925227) (lf 1925227))) (node (node (lf 7379454317793297612932) (lf 3482023) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 3154485289) (lf 1134992876326748188) (lf 3154485289) (lf 3154485289)) (node (lf 46734814781461) (lf 16577822828) (lf 46734814781461) (lf 46734814781461)) (node (lf 2023669) (lf 891816085010481188) (lf 2023669) (lf 2023669))) (node (node (lf 14429708439) (lf 1116999921515298860) (lf 14429708439) (lf 14429708439)) (node (lf 12953526453) (lf 8486367059599694495788) (lf 12953526453) (lf 12953526453)) (node (lf 139103322218653) (lf 882780302345797640) (lf 139103322218653) (lf 139103322218653)) (node (lf 17114816747) (lf 990900778263347270) (lf 17114816747) (lf 17114816747))) (node (node (lf 990878240020267148) (lf 139651063988336) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 9298023808194401697948) (lf 1144024264971518024) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 130307497681093) (lf 8560280119092047478796) (lf 130307497681093) (lf 130307497681093)) (lf 3318163))) (node (node (node (lf 1597587) (lf 3195211) (lf 1597587) (lf 1597587)) (node (lf 128104447402121) (lf 6641602571436743295004) (lf 128104447402121) (lf 128104447402121)) (node (lf 128106595147913) (lf 882803943590625306) (lf 128106595147913) (lf 128106595147913)) (node (lf 68726792478821) (lf 9932406804) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 10671480967) (lf 3441021) (lf 10671480967) (lf 10671480967)) (node (lf 417827) (lf 9150449838557864919070) (lf 417827) (lf 417827)) (node (lf 1098995421161226388) (lf 8190984947447971807240) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8389599349) (lf 15838576676) (lf 8389599349) (lf 8389599349))) (node (node (lf 1269787) (lf 107214464221236) (lf 1269787) (lf 1269787)) (node (lf 12685107355) (lf 9298167915131978907694) (lf 12685107355) (lf 12685107355)) (node (lf 140202833862871) (lf 8707863076682223829000) (lf 140202833862871) (lf 140202833862871)) (node (lf 139105067049149) (lf 130857453863016) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 105014032031887) (lf 7084261376612771282968) (lf 105014032031887) (lf 105014032031887)) (node (lf 17114325179) (lf 1035953266137808996) (lf 17114325179) (lf 17114325179)) (node (lf 128108608643271) (lf 8707529813608332689422) (lf 128108608643271) (lf 128108608643271)) (lf 3211535))) (node (node (node (lf 10000375941) (lf 3277149) (lf 10000375941) (lf 10000375941)) (node (lf 128654538801314) (lf 7084387479601361141788) (lf 128654538801314) (lf 128654538801314)) (node (lf 1925315) (lf 12013535268) (lf 1925315) (lf 1925315)) (node (lf 1135037413930598572) (lf 8560280123490093989908) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 10403094675) (lf 878307490923020316) (lf 10403094675) (lf 10403094675)) (node (lf 9002857885867424759956) (lf 9150449844055423057960) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6241869907) (lf 5682263782215928414216) (lf 6241869907) (lf 6241869907)) (node (lf 16980549813) (lf 127555966140476) (lf 16980549813) (lf 16980549813))) (node (node (lf 1286173) (lf 1035935129564659776) (lf 1286173) (lf 1286173)) (node (lf 68723570860061) (lf 9298059838636526469184) (lf 68723570860061) (lf 68723570860061)) (node (lf 6510338141) (lf 7305604284502109274124) (lf 6510338141) (lf 6510338141)) (lf 140204578824383)) (node (node (lf 4362313753) (lf 9297942723055982067736) (lf 4362313753) (lf 4362313753)) (node (lf 12953567416) (lf 1112473779482869768) (lf 12953567416) (lf 12953567416)) (node (lf 62129454243913) (lf 9529753614) (lf 62129454243913) (lf 62129454243913)) (lf 3326235))) (node (node (node (lf 13355835527) (lf 3359079) (lf 13355835527) (lf 13355835527)) (node (lf 15906349229) (lf 8412670146501176623132) (lf 15906349229) (lf 15906349229)) (node (lf 16040845519) (lf 135802840416324) (lf 16040845519) (lf 16040845519)) (node (lf 1144045712696983726) (lf 108861986488346) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 6641530511650192507012) (lf 878300894658461736) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 2023615) (lf 1026913081534218280) (lf 2023615) (lf 2023615)) (node (lf 1810525) (lf 693629117995892744) (lf 1810525) (lf 1810525)) (node (lf 136905641238713) (lf 8191345268403510935620) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 6241624093) (lf 117660831318102) (lf 6241624093) (lf 6241624093)) (node (lf 103916399665309) (lf 9298276011418640646208) (lf 103916399665309) (lf 103916399665309)) (node (lf 1876069) (lf 8560136003903971360780) (lf 1876069) (lf 1876069)) (lf 70926889590897)) (node (node (lf 29140078370853) (lf 1026904285441196056) (lf 29140078370853) (lf 29140078370853)) (node (lf 125908377215173) (lf 12013633548) (lf 125908377215173) (lf 125908377215173)) (node (lf 108807751488355205353373736) (lf 8191237152325639897102) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3375413)))) (node (node (node (node (lf 286739) (lf 3195205) (lf 286739) (lf 286739)) (node (lf 2751782949) (lf 6420223628153316507676) (lf 2751782949) (lf 2751782949)) (node (lf 1646665) (lf 1062947927880466446) (lf 1646665) (lf 1646665)) (node (lf 8255299691) (lf 8560289127390813863950) (lf 8255299691) (lf 8255299691))) (node (node (lf 1155085) (lf 3506547) (lf 1155085) (lf 1155085)) (node (lf 4362444841) (lf 9372080982320913285148) (lf 4362444841) (lf 4362444841)) (node (lf 12544308438262509879316) (lf 16577839214) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2007219) (lf 891820483057057828) (lf 2007219) (lf 2007219))) (node (node (lf 1677910025) (lf 900827139535339566) (lf 1677910025) (lf 1677910025)) (node (lf 12953526441) (lf 9371810775139363586092) (lf 12953526441) (lf 12953526441)) (node (lf 1135028616763703452) (lf 891787501600555016) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 16846119099) (lf 8781713137456840015942) (lf 16846119099) (lf 16846119099))) (node (node (lf 1302559) (lf 5829873772398985314328) (lf 1302559) (lf 1302559)) (node (lf 1564735) (lf 8412724220483030745172) (lf 1564735) (lf 1564735)) (node (lf 134706081079493) (lf 8781695091172493295628) (lf 134706081079493) (lf 134706081079493)) (lf 3211529))) (node (node (node (lf 872488965) (lf 3342675) (lf 872488965) (lf 872488965)) (node (lf 127554691580040) (lf 9297933718055750565916) (lf 127554691580040) (lf 127554691580040)) (node (lf 15638012041) (lf 16577151002) (lf 15638012041) (lf 15638012041)) (node (lf 13429788193594314408036) (lf 107762072190996) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 113811198828687) (lf 3277185) (lf 113811198828687) (lf 113811198828687)) (node (lf 1466531) (lf 9371954882630858309662) (lf 1466531) (lf 1466531)) (node (lf 52232641470535) (lf 5460875831733246869512) (lf 52232641470535) (lf 52232641470535)) (node (lf 8389566565) (lf 1071977664975962148) (lf 8389566565) (lf 8389566565))) (node (node (lf 85232590957989897477251082) (lf 878307492936286266) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 16845856923) (lf 7822284277342989189172) (lf 16845856923) (lf 16845856923)) (node (lf 140202699612375) (lf 8781713103371979554824) (lf 140202699612375) (lf 140202699612375)) (node (lf 139104127525053) (lf 15972958318) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 122608365592719) (lf 9371657641756916432920) (lf 122608365592719) (lf 122608365592719)) (node (lf 9371810785588751483038) (lf 1117019159479058534) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 127008828350631) (lf 6936669404126758780942) (lf 127008828350631) (lf 127008828350631)) (lf 3326223))) (node (node (node (lf 1105927) (lf 3211615) (lf 1105927) (lf 1105927)) (node (lf 1417261) (lf 8265006121918684200988) (lf 1417261) (lf 1417261)) (node (lf 7449731143) (lf 12617441340) (lf 7449731143) (lf 7449731143)) (node (lf 62129856897071) (lf 8781713109969049321492) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1220629) (lf 1026927927893983260) (lf 1220629) (lf 1220629)) (node (lf 319511) (lf 8486403086197690269736) (lf 319511) (lf 319511)) (node (lf 8255168603) (lf 81372987424776) (lf 8255168603) (lf 8255168603)) (node (lf 991351) (lf 8191345264005464424508) (lf 991351) (lf 991351))) (node (node (lf 6241361947) (lf 1144021520621748288) (lf 6241361947) (lf 6241361947)) (node (lf 35738221912093) (lf 9371900858127027437632) (lf 35738221912093) (lf 35738221912093)) (node (lf 15101321437) (lf 8559982881516640485388) (lf 15101321437) (lf 15101321437)) (lf 1148553160883421374)) (node (node (lf 1297071879068287000) (lf 8265006119719660945432) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 581699) (lf 12013600776) (lf 581699) (lf 581699)) (node (lf 57731273269289) (lf 1062927584633061390) (lf 57731273269289) (lf 57731273269289)) (lf 3457315))) (node (node (node (lf 1122313) (lf 3342697) (lf 1122313) (lf 1122313)) (node (lf 1433647) (lf 8412724189696705167388) (lf 1433647) (lf 1433647)) (node (lf 1843407) (lf 16577511494) (lf 1843407) (lf 1843407)) (node (lf 9372022478413690945710) (lf 122056126218266) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 7822230220957683957892) (lf 954870334661230632) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9076653869361316282518) (lf 1116985074618597416) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 68725718556701) (lf 999873890375467016) (lf 68725718556701) (lf 68725718556701)) (node (lf 1121531563521933496) (lf 8781695121958818873412) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 51131384569869) (lf 1117015865977405536) (lf 51131384569869) (lf 51131384569869)) (node (lf 139100906021021) (lf 1008916275210747976) (lf 139100906021021) (lf 139100906021021)) (node (lf 59930430971941) (lf 8781532961585907662860) (lf 59930430971941) (lf 59930430971941)) (lf 70926889525313)) (node (node (lf 88253503491431971867082756) (lf 1116976278525575192) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 954873085387358340) (lf 98415686975500) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 136904835915977) (lf 108861181181966) (lf 136904835915977) (lf 136904835915977)) (lf 3506485)))) (node (node (node (node (lf 1106053) (lf 3342661) (lf 1106053) (lf 1106053)) (node (lf 3825541157) (lf 7822176177757792567324) (lf 3825541157) (lf 3825541157)) (node (lf 57729259970569) (lf 1112496870032703508) (lf 57729259970569) (lf 57729259970569)) (node (lf 1941739) (lf 1062927585975828494) (lf 1941739) (lf 1941739))) (node (node (lf 9887652997285959254020) (lf 3424633) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1369129474180087848) (lf 8412471989217083588638) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 117112149942421) (lf 999920075568562268) (lf 117112149942421) (lf 117112149942421)) (node (lf 2056419) (lf 1071964470836232228) (lf 2056419) (lf 2056419))) (node (node (lf 10330428896601853558792) (lf 1116999921649516590) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 16711622825) (lf 1026915280557473836) (lf 16711622825) (lf 16711622825)) (node (lf 53332690001951) (lf 129751499767816) (lf 53332690001951) (lf 53332690001951)) (node (lf 70926889492541) (lf 129757136912476) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 6375596059) (lf 6641530511643681980440) (lf 6375596059) (lf 6375596059)) (node (lf 8523341883) (lf 1008923971792142422) (lf 8523341883) (lf 8523341883)) (node (lf 1099008066820260036) (lf 5682263785514463297550) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3326217))) (node (node (node (lf 1409392645) (lf 3359063) (lf 1409392645) (lf 1409392645)) (node (lf 12550791341) (lf 783712104586002460) (lf 12550791341) (lf 12550791341)) (node (lf 647179) (lf 107764152565796) (lf 647179) (lf 647179)) (node (lf 13429788193594314358828) (lf 108861583835156) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 1171593) (lf 878297595049787416) (lf 1171593) (lf 1171593)) (node (lf 93091568025198314593337380) (lf 7084324435803647606824) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 118211661586583) (lf 7231763262812585050120) (lf 118211661586583) (lf 118211661586583)) (node (lf 7852564533) (lf 1071986461069115428) (lf 7852564533) (lf 7852564533))) (node (node (lf 120407194837147) (lf 1116999922454822970) (lf 120407194837147) (lf 120407194837147)) (node (lf 35738222026797) (lf 1008905280094470196) (lf 35738222026797) (lf 35738222026797)) (node (lf 9371954918371161194702) (lf 7231790286609372577804) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 1139548160517701820) (lf 1062970466929311836) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 999903581552459918) (lf 8264898033328603856920) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 8657575997) (lf 1144052852273938544) (lf 8657575997) (lf 8657575997)) (node (lf 9076843046387410583718) (lf 8117261024846317568014) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3277077))) (node (node (node (lf 1543626759) (lf 3440993) (lf 1543626759) (lf 1543626759)) (node (lf 4094009357) (lf 9298023790048298139676) (lf 4094009357) (lf 4094009357)) (node (lf 7449731087) (lf 13153894451) (lf 7449731087) (lf 7449731087)) (node (lf 110620845065368920025317422) (lf 7231970438291049119770) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 46732801187861) (lf 1144021518205829148) (lf 46732801187861) (lf 46732801187861)) (node (lf 1515687) (lf 8265096200508301541416) (lf 1515687) (lf 1515687)) (node (lf 16846135515) (lf 8781316786604770230280) (lf 16846135515) (lf 16846135515)) (node (lf 2040055) (lf 8117459212916736180292) (lf 2040055) (lf 2040055))) (node (node (lf 33537051025421) (lf 1117002671837872200) (lf 33537051025421) (lf 33537051025421)) (node (lf 68723570810925) (lf 9371954901322555981888) (lf 68723570810925) (lf 68723570810925)) (node (lf 6778806307) (lf 882782497342259212) (lf 6778806307) (lf 6778806307)) (lf 70927023841377)) (node (node (lf 1297089473536032792) (lf 900803495874592792) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 1630403) (lf 1112511162878771208) (lf 1630403) (lf 1630403)) (node (lf 66527500738633) (lf 7305757407988951777294) (lf 66527500738633) (lf 66527500738633)) (lf 3309861))) (node (node (node (lf 9740205152082650513412) (lf 3260781) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 7449468943) (lf 9298167905236374257692) (lf 7449468943) (lf 7449468943)) (node (lf 102157552558725185994768402) (lf 14764925020) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 70926084202601) (lf 10335813658) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 5838725143) (lf 1116999921246863400) (lf 5838725143) (lf 5838725143)) (node (lf 3825639449) (lf 9372062974519473537064) (lf 3825639449) (lf 3825639449)) (node (lf 12839492374438441811996) (lf 103363220307976) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 8389615707) (lf 120959567364166) (lf 8389615707) (lf 8389615707))) (node (node (lf 103914386186381) (lf 1117018065000661092) (lf 103914386186381) (lf 103914386186381)) (node (lf 139101174472877) (lf 1026930673720262728) (lf 139101174472877) (lf 139101174472877)) (node (lf 59930162274341) (lf 8707754992490189996044) (lf 59930162274341) (lf 59930162274341)) (lf 70926620958785)) (node (node (lf 88255274414894044227608580) (lf 9372062965723380514840) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 56630687899719) (lf 806229005224329230) (lf 56630687899719) (lf 56630687899719)) (node (lf 136904835899561) (lf 8781541969884674048014) (lf 136904835899561) (lf 136904835899561)) (lf 3424567)))) (node (node (node (node (lf 1204359) (lf 3375433) (lf 1204359) (lf 1204359)) (node (lf 3825541129) (lf 8486258964412544385052) (lf 3825541129) (lf 3825541129)) (node (lf 128106595147973) (lf 16577101844) (lf 128106595147973) (lf 128106595147973)) (node (lf 1925347) (lf 84672327663636) (lf 1925347) (lf 1925347))) (node (node (lf 9961448981879698046982) (lf 3219847) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1369155863667114024) (lf 8412499010814847860766) (lf 1369155863667114024) (lf 1369155863667114024)) (node (lf 134704470204565) (lf 5460866824533992112136) (lf 134704470204565) (lf 134704470204565)) (node (lf 1859763) (lf 108860241657892) (lf 1859763) (lf 1859763))) (node (node (lf 84122707067016) (lf 900827139937992756) (lf 84122707067016) (lf 84122707067016)) (node (lf 94905178124558541550665754) (lf 900815590502498350) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 105785658228184424664121374) (lf 8560280116893024223240) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 114852675792889672658419772) (lf 129757271130206) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 6375596047) (lf 702645112269930520) (lf 6375596047) (lf 6375596047)) (node (lf 12953575583) (lf 1144037459111051360) (lf 12953575583) (lf 12953575583)) (node (lf 61029942616135) (lf 7305577264003856629774) (lf 61029942616135) (lf 61029942616135)) (lf 3260685))) (node (node (node (lf 4630683653) (lf 3539287) (lf 4630683653) (lf 4630683653)) (node (lf 12550791331) (lf 7896017197248293535772) (lf 12550791331) (lf 12550791331)) (node (lf 1695939) (lf 974884) (lf 1695939) (lf 1695939)) (node (lf 139104127590573) (lf 127553281785876) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1543675923) (lf 1116999920173121560) (lf 1543675923) (lf 1543675923)) (node (lf 134702591025301) (lf 7379562412976084877352) (lf 134702591025301) (lf 134702591025301)) (node (lf 1108003719927611542) (lf 8190993954647226564616) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16712114389) (lf 882808889648119868) (lf 16712114389) (lf 16712114389))) (node (node (lf 981871590655615122) (lf 954870336271843392) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 33539064504349) (lf 1008908578629353530) (lf 33539064504349) (lf 33539064504349)) (node (lf 9371954918370892693662) (lf 666609719254876172) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 70927023726687)) (node (node (lf 6509813789) (lf 9150341748868272947224) (lf 6509813789) (lf 6509813789)) (node (lf 106115624304824) (lf 806221308240166920) (lf 106115624304824) (lf 106115624304824)) (node (lf 66527500755045) (lf 693632416530776078) (lf 66527500755045) (lf 66527500755045)) (lf 3195163))) (node (node (node (lf 11208302727) (lf 3375461) (lf 11208302727) (lf 11208302727)) (node (lf 59927477723173) (lf 900805694897848348) (lf 59927477723173) (lf 59927477723173)) (node (lf 1695887) (lf 1044942877702815812) (lf 1695887) (lf 1695887)) (node (lf 131407411994799) (lf 107762474844186) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 83418980840616371454885892) (lf 954870333990141982) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1466535) (lf 9150593959243499175976) (lf 1466535) (lf 1466535)) (node (lf 14967070875) (lf 84671522357256) (lf 14967070875) (lf 14967070875)) (node (lf 2039929) (lf 127556503011396) (lf 2039929) (lf 2039929))) (node (node (lf 4093878293) (lf 116561319690324) (lf 4093878293) (lf 4093878293)) (node (lf 106115557187757) (lf 1035933474928508992) (lf 106115557187757) (lf 106115557187757)) (node (lf 15369789603) (lf 1062926485121433612) (lf 15369789603) (lf 15369789603)) (lf 70927023808577)) (node (node (lf 10699552943005363372067) (lf 1008889886931681304) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 55531042054213) (lf 135798813884424) (lf 55531042054213) (lf 55531042054213)) (node (lf 66528037642281) (lf 8781496933888400261134) (lf 66528037642281) (lf 66528037642281)) (lf 3211569))) (node (node (node (lf 11342520453) (lf 3211631) (lf 11342520453) (lf 11342520453)) (node (lf 16040583343) (lf 9298185919634883772444) (lf 16040583343) (lf 16040583343)) (node (lf 14698602707) (lf 15570722920) (lf 14698602707) (lf 14698602707)) (node (lf 8657969261) (lf 8781650062872800903194) (lf 8657969261) (lf 8657969261))) (node (node (lf 14429659287) (lf 878300894926897196) (lf 14429659287) (lf 14429659287)) (node (lf 8120705081) (lf 9297969755648862617644) (lf 8120705081) (lf 8120705081)) (node (lf 121510733455517) (lf 107761266884616) (lf 121510733455517) (lf 121510733455517)) (node (lf 17114833147) (lf 130855172161606) (lf 17114833147) (lf 17114833147))) (node (node (lf 121506572181645) (lf 1117019164512288870) (lf 121506572181645) (lf 121506572181645)) (node (lf 139100905971869) (lf 9150620998433449492552) (lf 139100905971869) (lf 139100905971869)) (node (lf 107598382910851810972958756) (lf 127552744914956) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (lf 3162371)) (node (node (lf 11342766243) (lf 7084261378811794538524) (lf 11342766243) (lf 11342766243)) (node (lf 98531217821735768159698950) (lf 1112497969141694478) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1049465172316979368) (lf 127552879132686) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3440955))))))
set_option maxRecDepth 524288 in
private def p33179 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a8c84d83db089543463e681ce8f7b1ef406d889d0f61433e1da829aa19b188435150cb876e0d6a864c61d04911f9640487e4a18f11e435150c584463e0a445c88b0d0941a68348a56a187011c0b880c701dd430605890bf803e051284bc2810c3a425a85ec4952177429c3515077850241da85cc03b0ada1e1285bc471168541b60d4906c8f67036c3c7807d913e1eca03dc07d000201ea85ac42908e542ce14f87918f2222443f050b1881e11ca857c4990926426a856c79f0f9a075a855c0df0f6b22443da50a98f7a2274406483b913220ea853c3db0c3e112a852c6210c3e1a8a851c111086e42860e7909f8f7a22743e45079850241e284ec44b2137186c30c86a2a1330ed40e95097849a0084058509584de063c0585093822200c4848c0c101b1423e26e861b08954236013844aa1170c6c125414189be0502844c1e30499421e1ed86a2a10b15142795021856607da21bc43708664082841c019028542061ea842b207d200e44088028f4720243d1507f83a61f3644087cca0fb18741368248a0f7227c42150798c3a19aa83bc61d049a00a422550758c3a112a839c16709e51cee063873aa0e30c6c837c61d049941b6063906b89be04fa834c0991619419e0178092a0cb1b7436c8540a0c71b7436c8536a0c306bc1d580b0a0bf0b7c34f85b4a0bb00d42b8821d10db21b41f1505b81221e643cd889d113e1ef43c7812d001201da82cc02f00ed415e1938140a0ab052c81e80c120351f0e44087c2a0a715bc748505184363ed2827c3290e21413612d904ba08a024a824c71d04c605bc3198f5d0129411e15882af005541167ae8632a08708640f74fb3805e088c7d947e390a61f8a80bc03b202d4106114811b010d40fe025849b07dd40f6044803702ba024281dc1fb1e7d40e601b80971eba18c243cc85310f114fe18a81228a7714fc220853aa06f110c2248538a06b040c25e4f758db20e9c7ba474d8db21d32819c2ab01c60c2c16347a58f4a22743c6482d905a10f2255c6d7095540c63ce8077205f22443c846f18dae1bc2816c4850a1140ae3d38873913e21ca7c0c6d71f0140a618c8f80863f0a9418f502785b20b540d846ef8dae1bba812c4d1034604b2811c2e5078d4086060812ca03f4054049501d8f4e203e44f880ea03704b480ccf610f31405e80b8090895717e4255501787c240563d18809102d404e17481b0a023206c44887a88fd722643f548ab81aa0ae23fec8ab0ff9403e0ac8e1aa01b080c2db500b8b061a8a804c1b705713fa636b8fe8a0070e7c1e34ffb8d9e0be47fd4837875619a23f8c6cf0d563d643729003106d1e263c487f085730a8c15c50078db21bfc3a45005912a20c64528830a00722ac44947db910e1f6a44bc899112d4006361873485970aac1654fff8dfe1cca44dc7db110e226a70cc14b1c313ff618186cf05461ab40f38ffb8dca0adc0dbc7e9112906ce0d982e5036d3fe60e88ff78f363fd644f87ca9fe71a5c3984ff18d8e1cd27f7c3a1078d39e673c814b1b0d20f641e886b910e21aa7f6c6d70d7a3fac16b86ea91131b5c360830d0dd51e2e3c588890d091eee7ef87ba9fd7156c2db47e9914a1fa27bac70b0e99085617a82a3043a08547ba82ba8fe71e2c3f982d090cf22ac4334f7385a23dcc3dd4fe98d761baa7f3c6ff0d453f9636582c89fc70ab436c870b0d450b1615582c485930aac1644fe18df20c76152831c9fbf22ac41b4fdd8dfe1d2a7edc0db1fb3204c3dbc8810f6d3f5e23c84a68e77136409f42c385560b0a39bc73b0d121cda7eac6dd01fe11e425e4fd38dae1af43774fd18d861ce47e7c6970b21166636287388b271b6c10285630b690f263448699094904962c9868b0b31047e09282d9023d0f161e482d507893f365ab8b9f0eea2e8a7e5cb6117661d645da4fc9818e04fa436c8150bca1e1e3c3886c9f8f21d4408c89110213f1617183c09f870c4c3784fc180920fc2204c3d708113efe36b84ab862e1bc2119c23305ca1d3a251c4a30d1a12aa7dec0ff024508ce36c84bd0d321d22117c22f05ae08ca377c3170ddd3eee18c86f09f73081c2ad85b49f6f1af43744fb58072094c7d9c0931f630a647d7c79b113e1f7a7c1c4151f053eb633e8fa89f570f342b6803507c51e16049879d0f0a20441f14fa98ada18c27d3c30707853e963cf8fa39102211a7d0c3cd0aee01041f14f9f8d861a8a7cec033043a01da7cdc61708953e66308844a9f2f078c3514f9584d2190a7c9c8150faf214c3eb4f9189b61a8a7c7c6110c853e3602c8f8b84ee028a7c4c4df08953d6e01c8f5b012702240494f8788ba19a27c2c0410432104c7c1c05500ed3e0635d86ec8147022c0514f7f8082086c2b881f29efb0c5c1154f7b86220f1a7bcc8a51115206644e88189eef19d43184f7585a21f9c7b9c8ab0fe53dc62098f009edf04440e84f6d8052006c1f84f6b80b2028a7b4c3ad0dfe3d5a7b3c7991ecb22743d24f638a4215427b0c89d0f793d7e3df889f0f4d3d7643c88530f413d6e0f9879d0fa722443e94f5988ea12c27abc6d90a5a1d327aac6db04060bba7a9c3a70e160cc27a8c46b01613d3e18881229e9b1b643318f4b840e16e27a4cf49175e17545764f498b7a170c5774f47840616d27a2c09903193d0e17982a303da0d2415b4f4181fe12f279fc5530b41) (ReplayFast.packedGroup 6 0x120a8d5c611222546a61fd90111ed503c615980eb81e20064075505984a6086483390f920b1469e017821d22d6445482c51a58b0e163c1f391010a1e468e31c844aa3431384351519f90d2214c2be519d8c8243d63948723220243d43515195a32a43ca8cdc15122a9466687c8090a32f094c7c29195a1f2419a8c9c16b0912228a8c8c79d205e01d28c7c1a30141463624480daa3173d9c7b5518989120f828c3c7a70f3602528c2c47f0a5e12f28c1c7130c8146063cc8096a2ff3d9c04b517d874e1c2c3a8500b8b12402a8bdc55b0b6921862be8861104d21ae43582d0a2f31f4c3ce8096a2ef11e425e513188ae44c221ec7c3087945d62658130a2e713142785171902e45be3d18090a2db1e64048516b8ae2105c1f151698746435a8b3c13909c2138c7cb824aa2cb163c32386c507e5458e3628734a2c320643c6514fa29e45728afc04701dd457606081550259456e3878330820b0bbc080c101020a00aa8accf650141455e3e187ab01414556060812ca2a71c5433f8636a2a31b242cb514fa15244728a6c69d0b2d452e2d48404a293076483751478ade17927c4c4671f11451686b9088a287189414f514187de44fe3648590a27b00f40fb80df0ace12141f9513b80c200aa89cc7150cfe18ca845c0c10996022c89c826f01461e9c3df8015217207648455139848e09240ec831b0f061f040985137a22a0f8a89ac30b058944ce42084f0a26301447c5512f90ba21a2896c5d30baa01da895c4c5105944a6232806704de02c2893c4cb025d449624b86a2915b2004456512382d600dc04b512180960fca88fc633087613ca88ec48907c9446e2ad8590a1b7220c32b50bd9ec2132c09680110fe942e626590a3818204c284bc59f07f541e60178090a0bf012c24d83f2a0bb1344447505580a20282820c25b20cd07960f2877ea077119403380b0a073031c074502584ee3daa80dc1a310fa405e00480a09ff7182413b86589eb316a42044f3f90661232458c31b115f11ac84b48a5855a42f2436c3cd10d9228e0449016913f023482a489d882e417244cc149214522460449038911f00dc80d488d879a42e2445c6ad1ff51e161e68784910f059c86d48818086410243ec08d2049218e369903a84671b6411948598da63cfa2d1c6d30b45168636985a087c30f341f043e5879a0f921f1c3cd07c50c86152832089631b54258480b8daa3d62371c6cf0dc51b8636786e08dcb1b3c37244b38daa12ca3a1c6d10e850ffe1e783fe82670234099412b811a04aa098c08d026104be046812e87fb0f3c1fe43fb879e0fea096c08d0259029604580a4856f0a8c15b42bb85460aea04fc08b013d028604580a087f30f3c1fc40918112024204ac0890129025e0448096901311ac83c4801901620023e7c8990f9d201e40488068fb320243ec47c790121f1a3dcc8090f711ebe40487ae8ff3227c3fc4015913e00523e8c89f0fa120ce42c883283bf221c0ef4861910e218a411c88710452176452888a90b722944514853914a2182426c853116120164298804905f2204457478391221e0a40dc8911035209644e88248feb22743fa477f913a1dfa415c89d10f920a644e884c8d0b223c3424827911a1a122acc85d0ab1209642d855888ef20bc23b443d905210f23fcc82708791fde415843c8feb209421e42d18ff20b423e7c7f705a11e063fa82d083bf1f3c0ef40158f0200523c1c78300291dfe3bf80149ed711440458f6aa06b01141f850298dae40a2806c6db20193fb624090349fbb1b647ee45e98bd23fb27f5c6db1fd53eee36b8fba9f6f1b5c7db4fc38dae3f0a7dcc6db1f713eae20b8faa881b0f5c206440587ae10123a4c6d90e911d4636c87508e971b643a5448387b2120a375c6d70dd51ba636b86e88e9f1b643a740cd85620332376c6d70dd90b1e15582c68b6f1b6c2db4f4b8db63d2a2dcc6db0b7116ce36d85b29e871adc7a14f478db63d1a2dac6db0b69102e1eb840a880f0f5c203456587b615921f6c3d507d90fce1ea83f287e30f541f84f418dba3d0225dc6dd097512f636e84bc89831b7426046958d2a417a81fc3d5207d3f4e2fb8fd29f830f547e05119890a142a428c88110a1406e04481510182406c04b5117804a08ec0a15115901e1e3a889c4630895440626b91009107214c44151118b0a16343514785807609842bb8784a21f1c14125510d80ba017c177510b9f8e18c23cbc8090f2d442638e84f2a20f015482c4f7985a21a147bc87f48e731b0c39c5105877e0c1c18880e6a20711ec27241a5834a0bba880c4d50d4508a611482eea1ff09bc14b47fb85a2202c3fd47bf913e1efa87ec30f077d422630f90889feb075c421cff51085359630286030ab616e21f7c3d507dd350e72d8d43029e359272dc14b02ca396a87dc22300f543e63c7879b913e1e6a87bc3bd216d43d61ec844aa1e700bc86250f1877a3b3275fcebd0e2a3afa7a9c2ad1ea543be4a1894f0eba252a423c8471102204a876c4d30a1543ae384874ca1d31c7431950e7805e088c0498faf053d416e017905aa1cb2bd4570875d15f1438e7d7829aa1c309f417750bd8a1a142c38286c521790cc615683a50661352e0b1814d02ce352a86fc2811ea1437638c8f16a1b710cc38c90d98a9613ca86bc2ad06614356140861d048d12fe36e84bea1a7)) (q (ReplayFast.packedGroup 6 0x457a13dc27b04fe0bba9a4c21b15cd4d1e2c285a523b9406e7b08f6508aa406a9a2c21b056a07da9a1c2b51b394d062b683e2a67f160c88051f1807647c299ec10300554cee15781e3220122761e6889c8f871f0c3cf80969d1b095c1298e8ca67309446af407f80fe00aa99bc6cd05914c6e35f86ea96f34c6c5bc533584b6095412c8d54a4b31ab492c53338f1222a2540c5cd15014cc63fe88a096ff177c2e48b7e95db171c2ee85e115d94cbe01d901f07c14cb6224844126571b6c36c8664a653014403b53278892026c00d824aa64b055c04a532380d21022990c44505c201b4823531f8182054c8eb531d85364a247b551d7a3ae21f67af887ca6374c6c98e85e10ba62ba298ed31b15de176c5d5531b8bba178c2eb8ae696f34c6c5bc8b770bb22e0a5bcc5d50bbe2de298dcad115a6174456653198f32024a98bc45d08e5456602891590f314c5612d86750c654c4e0c78538a623405c096530f899604b2986c16b25d24c2e7d284f0a46b052491a523d84ee48f2984c14b04b60252983c32d065e1d2a982c70502694c0e01d92aea6031cfc28f52ff8f462212822d045012d4bf602c83f8a2bb132c8ae52fb84d24be630b824aa5ef211c27a4807900e212a97ac7c710954bce1f0884709e14bc608d82bd01cd4bbe3d087ad0126000405052ed82864bae012824aa5d300dc0b58090a5cf056491bc03b01211ec608881490182036c3d88f651ec248da972c0c725c70c9c0a152e18e9e1d2416a86890dd91c0e380870308954b7e21380611eb14b7601c856f252d4b6e37f8730a5b31ab437252d78736435a17ec6b105fa0d3445552d58d121a3429384bd05ca1d32819c37f206504d609a8330a5a7184432252d18dfe1d32842c4c5210946de04581a309a246dc05052cf89a6119c22552cd80724b2e1308092a593000404852c78ade3d6a962c5e50f0e20723a8c3ad0ea1471e24191c6a58744bc2d052c18c0e1c4c32252bf8a16144426187130fea21c43195037888640dc29b83ad0e9520c60878830a57b1844320524da49a3f2295dc4490c854ae6224850aa56f011c0bf809aa3df00c48f752b5893e4492959c4df02e23f22958c02f255f059404852ad89b2050a955d1590f194aa60ac84cb09e14a9e36b85fca38f19243218701238d4a963c1879ca547112432052a18932124c351529f8326028294ec7d910f54a6e02a9199805e466294cc4690a714a5e31892959eba024a949c4cb0ff14a4601b8092a51f4754351528d837a0a6a945c299014a4a267b287dca50f0f5c2af855b0056102c20484611fd94a163f1829ea50711540cf80a4a4c30f5c93052818b560bba93fcf6524c949f626f81b8a4f721d443d902f0fa61f940f9829f0016071c03952798c2219aa8dbc7af1059407601a84510826415480e83e2a1b718748db47f7a1b61fda93bc3e3102a205c3eb879724eb07cc939c00b00ed44de2098035226d49c67c981f2a4df1e5c03b51379f0a15dc89b526d801201ca91fc4dd247d49ae26e84db248949a643c87f6a4cf01042bb83e4a4cb016422880a0a4330f942429218a3b710b48ed52638a3a12b4203526188c6427292fc27701493e2e22b8f8aa4bb12248c4884722e5496e38a854b09ed496617c86e0a4a7204c40b87b70f2e494c06d52578e7e268a92ac50d0a161b1438086a2a4a7002403a5251818248421d3c70b074e1d2a88ac051007e47bc88a9188a49f06e4926c3a50285462601f9188a49711e42525249833e151c903524789c61384922c5870b1e1a8a921c05500621054419916123dd49068b991ff0f5e212a91fc621089548f60c98457014a48ee32b923991061eb291bc051086d48d6018805123de1e3c3c687bf1eca10da919c19320a948c62bb8228a45f0acc0f7522d8f46025a7bbc107098108a63048f76844f089c114522b8d861642914c4d31f35489e22987f4858f0c2c16347b98f72212a912c3df1289488e24a91c8a1c309e48705221835a06bc1774481890212fa8b9c54722e5487e0ba921d818e050a90dc4d30a11486605e800f01de0acc0fa52178fce0ada90ac4d1113d484e16a81b4a423065c268812ca33305748cc91eea12f018c03282ee9067113c84b41a5834e0692342c8330d09483e8e4844a906311d4258848f106220e2906c4cb032604b484f81d0a417132c0c991570259482684d8f88a3570f5c8d55207a3fe48160e892038f9a1eaa81cc175207147fe22a91fe886f064c21b80a0a403030406d51ff833e02828f9c41123e547f602c84510326052c8fdc0a11ece02428fcc729093a143a8fbc6111f1147d610e8f82a3e700ec2b691f1a39e02428f7c11100e947b61fd9011014147ae30e8f88a3d3091c125820107460a127acc4631eb1479e2d485fea3cb09a404d51e3a02a44728f0c7b70f3d477e1298092a3bb078c2b241e583ca037a8d7c6c1235d476e2c59034a3b347347b551d788aa068c05251d581ce1b3407451d38076094c2b891d18126473e80a83e2a39b1e9c8e5c79b0125472630a91c78c261a8a8e2c0e701d21b3416251c38d960b2a8e0c1e30b2946fe1fd826f237b166c3345021890a0f7c81080ea81e303c40f751bba2021a8c30a844aa373175c51151b7850209328dac3d5089546ce271832f028546c689887a500e5463e22a918ea35f0c3437651ad8192) (ReplayFast.packedGroup 6 0x2f34207816501160f349528059009e16ec80c90ab08ba0a8460c807f023604645dd8c69185631349cc8407018e05cc2d882ef064a500c0a181ab115901fe021808700fe4e642d88c2b28b2313203fc0431852312c063817325e24b9403f822ca8b3031c0b992f1045945d62b88c3aa0330564973901905520a948ba52a585520a9c01d92a5246d20de41b8664a8af156c2f68f46a15700ec15482a325d2122485551e38076478c9745455854e0a8c01c81f4a15705ac855879ca2334df488c923691470f3445154538912499aa28c2a90546122406f544f8092026aa26c2a90546512e08880d88e7705d439d5449884240d2a23c42b2069410e15382a32085511615382a3007207baa20c2a50546058ca2054438cfa18c2a20c3b506b14e6622c9398a4630954918543f89b205ec287525d82c24972a1ec61706460922808c547098a4c32452c45b0a9e22927c6c05908a240447c6543b8d161af42dc85fea8730c64376486d8b3e21b2a1bc459080d50d6230844aa86743e403d543189f6112aa17c6170c8550b602891fea857131427948a1899a1c863c588a10e4150a612d888ca10f0f648435427882e088c9378faaa84b05fc02380c709b2430c074850f28471b1c89a525182924942a10c11124030524900541f8d7e1ba2a0ed1bf0f19506e039800b03e542761ea849309f24272a0cc02f21e643e49bb5417879e131422687f4a82b159c1f654138852162c1f854118c2e091aa07c45524c5503622c8f9aa2b7011421083ee827704ec8ad5271a4e20f8a97ec41325f945860cf84550a8e13148b0540b808e026a937d26f102d502623c84baa44f13149135407882a20caa02c6090ce218c2903c253012d22b62708f408e87067c903466d872e1bec18e88ad0e85199e33684430ccd06de9fd81b724b1500e063813c9a971be43904d438d6e0ae2163cd4b1a85039636680e5058d193e0fe864f10b1500618186e0a7ff1ff47f053fd8d660ae29fdc6ad056d4fe618393f78d8e0b129fac3131f014d76356935ca7e71aec37451598df20c7a83cd15920f1027e0a7809e8cb3115c32c52cb80764b2c80a9266a7e30eac96853ef833e39ba9f6c56723e14fae2ea91f0a7d3108c7ac53e3a7c604b28dfc451237d3dce7b98116a7cf0df428753e590061e7a9f1c43301414f860a581651cd94f7e0a5815d1c3d4f768178072a7b7064c0cb8dfca7b31cbc32253d782aa35229eac3d707b24d529e9c00302594f4614f8faf01294f3e1038284a02340444195161a2c214729e6c7af10a94f2e1ba83c4a7930294944829aa78f059404a42fb85320bec14d53c584ca0d529e1c251219d4f060bc809aa77f00e48ef53bd89b24b8a9ddc72d0d454ec6269845b2761415e26c817b20ad4ee617790e1064609129dbc21904a60a7a9dac17325c9014e0298072a767019c01553b18a9e14f244cd13104ee4eba0a9c15303260ed408888989b9f11546e753afa5120a6244cc899039e480c82a53ad84ca026a7b7c1611edd4e561db9394a7570ba411542c386160b0a337c61d0cdd196632c80a2a7532be403889f8a74f15049838144a74b04340eb53a380ae066405052aba55601d29d0d1d5094203a232cc7ad110619629cfc0210b2610228fac03323e94e762279378a7371164212939980c210229cbc55b0b65458642a87af01413e0e02a84151f06458441953958e320d6a04fc19303a61f2c3e487bf1eca029404f8433001204b29c9c16721314e460338f58a71f031408c80eca71b3e9404a45a383f6154c2d1538b86ee1cda9c4c19f0f8506760ce9054a70f0c9c124508d89c60cac846531388a24c4a9c2c42308e6149c52851bf80b23d9440c91bf01454e0e265814f02594e060b38547098a44229bfc163012d4df601d83e0885b10b481a537b883a0fb2897c5530ada18348978858a4c713144148f650a8e47fc0cf804f24c54c4e40c8f6500b24bf405084ad2625469e20b8051234d4de602a83faa6ef096c0495119828e44629bac81510f218ba9b9c47926e3041c25e536f883a0fba9b6c16522df13cc8b7884aa6d7137c25a80cb09054da69858096a6cf1b142525365a03202429b1d019025d4d869858094a6bf03dc405449189d21ac4248535d85f21b8a9adc6c1061a0b129acc081062a04725adc1a902892d365a683df16b5055e0ab901aa22701241f94deb80aa104c03a4b2f804a006c076448f88ea123a4e5cdeb1396034c0688b2e9397272c4cc49cd87ae444a4cbc111056a265a4e5c9cb01ae27329abc14b246d452e0338465080d2946231914a949b292c52683df14a14d5607f84bea6a70b9416a8122a6a311bc203508da11a050a709c45125f937ae4cc8a3b01aa29326e7c1a320a9373612e809696ff06040754b0d8d561b8a581c5030d8a1cc2580cb011b8637342b68dce96032c042b885771c252c066f5856f1bd10d560c1809a80bf111402f802b008a049203fc05f088a07fc03f4343869e0d541a18b2a94572c0457e8a27066a28aa57ecb0106720cfc57e4ad396fe2b4c2e28ace8f87014495580768263030401b87c302612c065148afb06962c0257fd351161a2bfc19a8b02a6a34d44580834115f94d4619d834d15f54d3e7708efd0826345a9a6cf530cd54cde07b87f081fb039499b40f981fa03e4015534b8076024a8afc2ab0562))) (q (q (ReplayFast.packedGroup 6 0x86440b92710f2e49ca458c18f1161494e01a8111231212240b092529fb346247ec918c8e9f0e843a74807900e0d72a43c19709a2147a7decfed01de03a41858fbca90b08647535483839a0a7a28ec4ad0a3952068ee9100a8ff0ef439f877a8d0b0c6c1ad448f88ea1a14247547d8c1218ca88fc2590e3a059c88f521d82e248728cfc553233e1682431c85d10d2218a337c46b0db21b6c140866ea217182433a910aa0e3009405e9070a8f721e431b510b808215dc12a910aa8f3060c744547780064e0aa3ac04302320314074547382360af45bf547182e6050a867c259219d042e08c80c5021551be0cb946ca50306042854881884e22049408408a2530a6c0c79128a8db053484c4c3588ca30d2a35c2b506b146360a78035022203048c650e984b243a2a34cfed005545560a49154a0e341c4099545f8996517aa33c67f077a51348a9546583ae210c27b5463909221e48a95149863645223e2c11124a21f143e094258fae506e817941aa7cf430c0b884d9256e4f9ca125461a89a18daa2fc14f09e151761de854903a544ce262854702c21224899545b82f2516626c850ea8ab01042bb9231253a07ca3dec11124a2052406087bca8a321e431a451d832e134428e443d811a134421e9250a89b510414f508384ca0c9c0bb93272106026aa20c8730fbd45ce0b09172a87b1cfc5b2540d818e05c40745173891245ca1c5c08d07154e8626f93a0a7f315dc12a8630a6ff05c4a01521f877a0a7a8bcc1670a8e4e044219098a17f058c0e950ab89b2487a816c54b20330ee40e94ecf80b6019c2184e2182ba052c0b28e209c33058c0ae8e189cb706349d0818a98f73e9404b4c45835242fc7a84c438892191261ac6db0dba019c2064c23828e058c0ae8e5b1d9e41b47164c2188f21282608c097202a0f825e9cc750912306a5e4c6db08192eee0b2917295f719042248508871713443fa412f89a2065c09742a985560ab41c542a585620ab40a1407f80fe3004152824f0076024c3d08267100a0aa2514c6170c810aa615482a5049e00ec04987a10fae410c63d80b717910a9603f82a51801289e26c93b486ff00ec12991791efd0a9601d82a5285e159c192837f01221e8440282a886ff159c192816318690aa65dd8c34854b0a942b3837f0e5e0c94513803b1846052c1548091032e1e7462288110a9e134c81683e4944f159c192872f00761364a1f848507ca205c3d1903d276a30421bfc2a50ace0c9480c82a50ace0c9462190ab054a159c1928c1102e6185c9c380ab17790a9661082a520320a949fc879f1f46310c0b290ab182205cc836937f18890a9615282a304a64efc3d087d7208619245e98165144e0dbc1bf8afa944f0a941518a2706d228a25e9c0b717a54dfe262854726fe13ca9fdc4e323414066611901918854fe69818c42a2d3092c8b48246977b185c5de42a985520a9401d814b26ca04aa9d0c0c702894e6634486970b294a9e36d92a69763185c8e0824a8cef167c33b873f17614e3e3618594a71303ec09053858ace4dfe3898648896f040c25b5271808249c29a2c45927094c9601e9344a50f1a4494351b788aa46da21bc149086d482e0a7920aa2cf11248b3514f807e453a906c14f241942f604690bc95fb11549c4434386862bf2098c15102614b7613092dc9ff719d47fd504981124122990c03f28a14bf6018944ca08700cc82152f188a24bf20dbc2f9036d464e017937e8f6300c43d84aed84c64c92569caed15a545ae02192f09d1b096c746482585be4c822acc03322d511de1e6919287a70f4c41242a787a615620efc2a703bd0f461e88476a23b00fc88e507788d641da445c2a311154d1e133943c8c9f16f4327530180864e3a975c2f927f5168e2e185a2a5cb187c9a352d985f24b6285cc1552171218e2e18862a217442c1f1506188d24182952c37327f1477e02483eea3bb187c8ee40fd861603f2819c6c720653fb636e8feca2eb099c39782a080ff45d4133861727b201fa192c03b064945d66268c7b8076095c04987a1100a2eea638c4d91851315607d81b898a711841eb922880ff01fc6394c4b877a0a6a619c39d050930ae397943e9843185c5e6c72f0c8d22b633a8656864b477c12987a10fae5152150c6170c8901fe5e683cd011605949528059115a4064615808b079a0594952805918d230840638325098a130c04583cd02ca4a9402793030f323d943d08805179a010c03f8c8907ae11649cc840700561b6c9cf8205110230cc0a282a1276a0cb417784b91776314a619c457031e497a614c3d728190c9604583cd02ca4a9402c93030f3240645e6807f1912115c3fa8607185631a41eb8459084a0c9422584df18f51946328851e984342ac60c4bbd864e4bac09e45458a8a4c02192d30324c61e6203fc08b00fe2f346148325085e10946384325a03242ac27383dd079a05949529237009e1e84402832525be31a2192c45d186630845de8c710086031c9cc84070b6216b45dd8c5502e612dc063804305420a9415192f105de0c940a18a3909c6138416086a2896f03fc25b93a098530f34045805918512f361e6808b179a0144614c165254922b62128c6880ff059403f917523e101fe0b292370f421f5c03f88ad18752eee12b9440915b00ec15382a30ae209740fa407f82ca022c1e692a500a2) (ReplayFast.packedGroup 6 0x28ac1a18a4714720cdc51d4a4786920cf45234ba3ab42568c5a987631745568e3b0877916d156863ba87730eb62d5aacfc6130ac9567692294489c8f1c548254d3d87aa4b3a37dc6fb1b0e057472346fb82c2059469e431d8df60c72295c52b0a46112aacdc54b2941566635f86eca767019c2328408825b1efc0964a1181aa2842157c2af05620f5c9d955978c224b3aacac6172a0d564e35082e118d612f48a54be184aa2f82628c2af055a436a612c58b0c81304e156816502ba052c6288c1321563092ac8d289052d563e12792f8ab1b099c97cc2af055a4be2ac5c63f0b2d56261da8900ab0f05dc15249cf85be0b7415782ad048a092c30e8284837f06fc0e181bb149d06fe4e781bf1331561694490cea5f70abc15692faa2bf126c8af554b9ece48daa4dc2ad0562526aa4fc03d2a9549f6025849b293d0aa60c082a8854b0b7417082ad056204f493e82a4a4ff49fc3cc55838222306a154c72f055144ee15782b107ae44eaac0c3d7055e0ac4021913aa2bf05fc8af557f94ae0d04523557d82f655baabdc2d305c2048aabcc6b31a9555de0938186aaeb048c073557384d6026aab8c0c1241555be26c82a4aadb03a418580eeaad704ec81d54c38b1246eaa34c06708ca0f5ca345471829651c2a34d4c3273e51a2ab4c14b19bd559e3cc9302a8e33d84a48801124210cae063832b28e115862b085b4aacb1b2c351556382c235aa99fc589267d33a601c8ce89cc3052c73055038882143a417c48523bd1dee38b95030ef620bc43b5561835202c2aa2d5450f394a6626f81a92531557e38984f6a80f0154a03484f832e4944268884eaabb185c8da555b8636051282ec19720b95566209929aaaaf137c0d4813ea9c300cca705555818e51c2aa9c4cb029e4362153c1dd054d538610e8f82a45b48b443d539d8e2a5382962c59f0ce2105410e856f258a4e7294ec327031921be94e86308fb317943ec886e9b9b00e46e650bda17a2102481c8ff03d6240a34cc6990e6554fe2b7953eaaa300f40af82b501b1553e07f84c0aa9b1a34a63554b856a07d2aa4c039006e3892aa3cd73082235fa9c7c3db088e19149c78642909f1efc427851e887b114c21e486d8ae221b2aa2c81107c9359e0a68d669fcb03ec8e243859fca0e12611c1651845550e07d81b4965f165436586c9165d52ee39794baaa8314a425e553f84c218243388890a777182444847278e4e4eea70ec15d02963872064c495019203a2a9ec16502963382a9dcad317062df42e68ad0a3df01448f75539a4fa050aa9bc37b01d94e0e2448f16a23353542a78799101a446280bc193202e4e0aa1bc061084a50daa9acec304ba3a829f6c64918864fb42865533831e415aa94c6172a5154c68879168a9ab116c2a794d4a10b1aec39a4c7b807605bc63d8719210954be224850eaa1f3c7ca878efc96df07841264b4196de1dbc5a0552d8e3213daa95c45525554fb60a393ecaa530c9c322872b176143b62a790eca38f4aec8e3552783264e0aa92c36901dd548e2138406aa43137c9da551fa5761384805551d95ba2b8c3b18ac0aa370e8433551cb8076472aa4fc2b1293d3f260b98fc8aa331b6c36b8602aa2f0d8c1244ccb82ba058c66553bd82f64ef267cc16302ca33e2a8ac6ed0c09544e1ed8561089554467c086ed0d7e143aa87c45b0a9e54362118472aa173fdc04855099e4206a473a54fda9fa34b42088d0ea9fb105ca7e5507855a0abc12655058e263042a81c71728f9540668984131df153fe68884131ded53f62098f0ca9f73ca420b8d1aa9f33dc468d5015a246405488e54f79e2a104477b54f5882e3c52a79d4f329ea104468454f59a2a53ce20b84131df54a5694a8636a9e316a452893230cca20dc25e86990e9953be22a87f4a9db1c54a3e54eb9e52346c96f8f00a9d351ec3d054e780c2102aa72c6990e61538e38a8ec2a9c31824339862ea9bf1824338862ea9bb1c5c31b52ab80a24aaaa6dc5770ada3a92a6cc025003603baa6bc7851d55479e21191e6a9ab134c98954d38ce61824a68c71702d24112a3ec67328f947462b391d0a52b00ec94a54cf84c233b2a66c78519d9532e9fd8144a993531c3618604a98f1814301855b0b2d53163cd880f2231530e0338406a983059486c54bf8296065ca2e50d98e2a4362608c03b0a1214342428147182152f636886d30ca952ee26c817b0a1951660ba9458a19b093484490cca437153c90d54b98ae247c2a47d48f097903c600580f0a96f3d4c457415182a252448c05433843250cc9df54b582ca50ae2a3942aa967094c12d8ea6a963465c77e4c4589be3112a57c1810a2152b61298ea6a95705d483654a99e4a15c47534fa98c1219c47d454a78826441a1c5c44d071552961118f82a947069481d536582964d94a4c54a1877a075a0eac549077a0752a4fc2ab01d95276193826c989719fc62544cf8c1e133c3fa4a7b8bb229eaa4dc4d9028952660a59210a92f070414d54958d86165a7d8cfb126ed3a761298e9ca9271884123514f8996453aa48c45307154bd6a4692f522b9523e23c80e8a91b132c244815509e1056e38e815b09e50e361c68237070d522e1ce83c0a123053408882b5212152267e38634a44f182491352738a8e4e040b38ff4a143065c8509250889f182422787f4a4e300d47d0857704aa)) (q (ReplayFast.packedGroup 6 0x13b45c94b8f971e13bc5cc4ad795ae13bc5704bab873e06d2544ca8f0ece1d4c5444ba98ed22a1a569c76715a50b0e07182c296fb11142854b75829e36ba575d4e7080e118c2c94ae995d2359c6a74ae98296058c72e4ae595ca3afc7644ae58e321c5c7754a8f950e2a2c3ad8a8e95a72a2c3b98a7695072b94a9d8ad30b96178c5754a8195062a0450f85c514412a062ef8a809507288c54285c9150506c61cf81b094bb29742e585e3143d297650a85cd14b92b96a9d8ad3175e173c57741b1945e06c2505ca611446173c5414a018ace282c5004acf8ea62b8a536ca150bb22982517d5390279282e2ec85d111e9280647b89830baa25da2e9d6351e922eac5748ba88b87170c57585c115a1170e2e185db16f9171e2e985c70b9217845ba45c78ba62b342e38ae48ba716f42ea85d3159d146e131871d145d145628a8a0114d6146c53c4a018a32145c53645159406280428a8a0aa5af1c1496b5359862a4d6404093aa905f103c41746618892150433095caab6356c44255241897257fc440517b82c249024e6c405080e156c10486a322f6138c30d89ccacab01448b056538f5e50b2a95c19f2a5559467b391fea39b00ec8e691fea233134c88c564f89b258ca8e7c035239e419a8d4c05908a246a2b26c6e91f6e1aec32050ada5620594856564b833e497ab24c6a90ba21b82b23c7070e9155162bb9544a7df12249864fa9807648b47d44f9988d63e629edd3db27de36d20fbc617049107c60198072800b07dc00281f0ac8b1c3c8b456438436086468f4ee98aee15bc7744af595ea1d6c57c5053a0a63b7ab20c49f22253f3e3448fceac7f1a7434b84e4ac7b152c2a48f12ac771a2434b8596ac7314b40da4ae98b922ba2b19c3d72c6558de0cf81931cf958d6b1a963715ce16fc57556378bb217345d356358bbe17142e88ae4ac67116422544c18be24032201cfed0056100c08484c0ac63176cb17c1eb1d49502e0be940aac5b0b8c16a822aac5709a495b5427806a509a907c3d524d6483ab14c875045118ee935863b2369589e30884672369589602583d508b610aca2383ef0d9249ac24b920eac4719ac33282070b6d4a06269905f09360f5422d9281243646d436187030c721ccab10c4ad24c711540b29262ac3f012c92283f0ac3b052cb0e5543a6a6550ab0ed01b0f324d5a7fcc19702963fe49ab51a58882469218ec7fd0639586e2a7961988b611ca7ebc6c51fad55161309544ac2f12248084f51804a0512141c2831ea1585627184e12221584e23e847b0285502e135940aa6634ca43c7880f0ab10c7e37c871f26620c7aa71c30927ed4376155830905dd2e962f5917a96571d8c5d2435786ae538c76443578e2e43721a2c357068a2caab08c45f08e5583e356900924b158063af876315dd2cb619b835106922cb2adecba31f974e3c7e595bd16c956fe16b82e9024555e6022842100c2021aaa4c21904463a929c7c73d2b7d0d061a09578a49b0f549c7438b879e0e2a3dec0310f792ef61338bbc9ff7115c7fd4c1388ba5802240c0c724990e5e0b18c12863b0e5c18e410b8076552202ec05d0215040e0818480a117055484541e5807a0792452c4d3114944be2b9912ea043010481051a587aa469282dc08d20b54956224925496e31c1c2254b4196822dc2b06c799246d582e3c38794ac13086401793dda77e3d6c3ce800b27b94b2624b9110a4c7498c8b087992591581e24295b2ac0b1b2425251a98cd61994137859b2351580e22a808b1eca1fd400691fe9ebf3d7c928488180c22202227c3cf089d58061ea9074abff06ac19693a0abfb00cc10c8076a987160ca6155fb87c6211c27952698c1249a411455f98d3a1642afbc25503e557d6332883721d557ce7c28413283957c60249412a62b182498a55ef8cf209dc82855ed8d02487aaf5c413237d57a612782a0abcf1a7434584a49c8f098433986091c8d57967db941f2241578e2149316abc3126caefc04b26dd57762119316abb710a481f525f88ae497a868d0d10f5543ee20b90faabb31014aebd32322ed575638e8ecc9d3b096c74e5123a316448aae9c67d20a157461b0824aab9f360412a8d5aab9b37bc2088dfeab970eac3a555c98d863fcc2cb4ead84a6096c75655c78aee4052ae2c6a1097d52a6a6d94a8ab87035471743a38746092aae0d5bd1f962ee6ade8bb8ab7f57047e595bd2b7d57063ad87630eaa2d9a5dcc76f177156f63ba875f2b7956fe3ad875316c556f63b58bb6ab773c6c77284891c8956e617086a109792c2e3ad8763161556de5848b190eb22c6aaa2c03b2a8a025a8b8c03b22e20f929d7d3af014549260b09248a7cf126c9f355b589b205d4285465f8cbe081c2b055b397760594920884b000256c63d192ae8657138c1955525aa4a50faad7d113289e18fc287559d8c2a110c030915b2b3a11e420341419cb60502a1ac4df07ae50d21aac26b06a956b602391e4ab573d947c552818a9e4a02ad4c01700d645ec1f855a78c2e187c2c850e98c1219d487455a5835214f289cd1df215f42bc69e486184b64f1c3d0879f10f23e8c89c843b29811bd6a24913f22b5189e2aa86270dea2182ad1c02f012d158e10285630b6d56860c99264aa4b060406395252155492e35f924a948f0c4c35e86ec90c71b4c2a9886294571a8434784a08687) (q (ReplayFast.packedGroup 6 0x4d609a8b8d06962cd40e3834f13b106de5c58b4901fa04d45c6833305fe141cb5982c320662cd419a8b3d046e1c14590835316f606dc56a8b872c92224c433864f1702080c1b3c3151a890d4e31f873885872d241998135171a27641618b3d066a2cd49fb8367026a2e344ec82c3167a0cd459a834915aa256cb5a82d505ae0b640558285204e47ac0dc42c3866604d45c6930506cd04d61998353069a0cec5318b35167a0b0c4ec96b715aa0c2409a436783822aa209ac1c1058a2aa4344813481fb2d245868b352d7203f4199834f171a0d4c1618a62869f0c2c19993f681fb0d3c5898b0d166a5ae418580fd06fa4fda07ec34f16262e2c5868b3501fa225442d8b4916e61ddc5c686a71d9a0d941bd8b3d14c613b46a5434fad722e2c5868b3501fa224c3fe8b4916e61ddc1a79577171a3b340e58a6306ce2cf4b5dc3911fc155de8199576869f0d441a78b8d2066298ab5ccb732d722d2207ecb4916e603f4b5cc1cd13b103f65a482ff16e61ddc07e4b0d97162dcc5a4877726ba2d245868b72aaef072c5314b0d97160bfc3568b0d112a1fa415c80cf039a27649ac8ad5052a2e1a586c33306960d3419a8a63171a2cf498281c5155103f658680fd16d90d261be94e2863f0cec1c8862304d655dc18f41b7966a07ac5c585d906925acc0db4349866a0d2459e8b132d6f08dcb5ac28916415ace3ba8b869487134c28640f581ea1fca51fca4307ee28fa84bd09701615ac617b93fcad5f4f7c6b456ad804a41bab55c3130dd94ffe9ff87e6a0131ab4068900925b15aa618383710781081e36d820705dd5a9e33282070cd55a9601c825d012542ee91f90baad47158c2db83db00554f369e6851eaa5b184433253d18a9654b291dca271d91434e24a849d21a53ba67758ee91d251a0e898827708ae48ea2c0c3b502c64f422bfc57f0d061602b50c04507dd5a7ea618f98ad3b058c72c569b84ce19128fcc03b26ed39e63978e789eb33d6452880171f7939e69ec91f91cf15a6624f8730ad2f2e6c5ce876b16a144ee8ad8493093251240308421008a110426b969322764a1c351486d843621b2b4ac61d04ce4f62b49c6dd0db61012b48c2670c2e3e6ca618bccaa1b1164a86568fa6ee3d9c7c5568d89aa135c88883ed09325a32b04c2532c115a3622084492202169c2b280210811426e8808493213646d2b45c2d905aa06e2b44c0d7057154dea9b80e8aa4b012c24d9524a987135422094c2ad0f49acb1355d1aba2026ab42c44700520e6cb41c39d04995a06b3d8644acff0d9c125567d8d8a1282b3dc7250e56421a93bc03524ed59e60f08279282143f6b1690fcacef0b141848307156d59d610c80330f4957ee32286430e26159cafd51d180761cbc9ec8641049e47429b8c53126e159ce1db8251053559c6308964ca58341ec3fc92c109e553be26294ee887b182421e5415890a5052b2cc6092cb159be12d822910e221ec7b287a31f1600049bb566d8a3e09bc39e866a884f01842138086acd70444715566984aa0864b2d5667aa621912b32c1712b5942e643e8dce825b04b43d3508b80b2422a854d0b921524472956c17b2559598e22d84db089558d62c496350c89598625a8550a3f311248fc92228c4f1abc313565f88f646d298cc03b2631226633c82231131597622a82770e7e196aa13c051284d01ae03585b108114c668df93188f4b014499487a51f1557662d495d8acb719d444c509d8932427237ad4470ab61bd2b2cc67125b9595e21483f0ac6b1c9435154ef811653baae3c39b06c60f0aa00c3ab0dfe4b447ee87352b2e1cca975c6ad0ffe1fac44b92eb04365002ae0c3130dd504161d48104a67b1acc1a682b68f771afca1c46c18762570476646a98d820c3416444b38d521b92084c1092679045e07a847501aa12cc3dd8116ab57591c8038644aac711642128472aaab1c4c8b7549b8a061282906c41326f1325e060920c905b182422b882c986330c40cf81971812526c5fb4c319816325c0c9949b18612d6e15682b109be2d6a417d235105e1ec29d4d3a9171954ee9c795c116d554e601794a4a9cf10749d953ab805e4eac04953d7a0ce3d7411453af84ee115c9d753aba1f2529a907c68f094946e602c95aaa343113c3cc501f883a3f027aad1371d493d2662889ce9d7f163c9074d6d8cd21d2a530cd6d144629842f08a849adb35b450a85dd144135b62f185df14bd2ea6719815d1ad92b4e01d901f07c92a2e5458a7515a629ca545cba915161db45424ba98ee62ea2756c3d50c8a165a73cd52f27b12a363aa8a8c9cc30e741e34d45810208aa69bce611ad52e661d0874c94d329a453984e9150d2b5e56b95631a6d2e3e7108b9895c31c247c841559a8a35ac0aa8d368d271a4c2524adb829e058470d4ad782ca05747184a7f806e29fa533c2612b8d28965c78a6689d713ac56b84ed09d2285a275cadb15c213ac5124d5d9d5a362412a8d5c9cbb555419591a095af2b5c50d4d678c0a3d542fd40cd89b213540664d4fac5a0f1a5d7ce79029e39c25cccd3b27ae35ea53fc16b25d247840704a6794fe299c2748a6e868f0d1c6a54a5d919200aa44dc06f02450c0e44d8225860607e41124a5b9732296a505ca5d14152e665cc85db23712e6653e85e314392e4e012824c94db13642844a5b94da296a5c7cb8f09d6) (ReplayFast.packedGroup 6 0x339a2f0c5e1121e02dc59e824f26961e74408848526fa0f5ca7c45e1829633146838d451a962cf422283d70bc2142c23894f9119117864878b3d010611141eb838106ea142423894f9023e24f42f088dd038222ea6a5c0b7121d35165c9890f167a392caac80b71a45341e19b83d509ce061cadd88ca998b007401380832a6e2cf401d824f26961e748178b93021a37ac48780b71a352ddea4692010386457252ec1a91151243e1eb8f011c0a093c59e934b0f323d9401d808323fa49940c78e771153111445445e1810600a400e8023004e29744aa80ab06ea243c146893c844f01648e6418d8b8a172447b40e38d7a1652041c3cb1a960f145c98ecd049e0ed40b188c701c602dc2f088eb010624f459e934b08221e843f1829704de3814766843f08e6150c0b1934b0f3e1f3484c818f0f323d9401d8059239a47f48128b77066e111c1ed802907b210fc7948c911e4639dc797824d0a9e19ac196818d1fc64b5402e82268bc3352c766824f17260ed407180b702c60f5414585e11bda461c7b545e18516083400e8023087e00ec9a585e123b21e7c70a87cd085e331423940e3878a3b341da8163066e0f5421f83d70176038c49e84730a86353c3cf8d450f9a075c03894f91a0d353e8c9934b1a0d35161da8023087e1e843cf87e30f9a0a5c84a909881c7103c071820d1a36145e8c990f9220d038e1da8471081e058c1ea88eb0516243405588db1b9a038c683802f00aa46448c940e3917211c420788c723e2236c4758943088a0f6421f83d7023e4d5407189410a72247428b81eb1d6933160438543274917862f093ea96f7080c2dc43cb9b0a0cde223801d07962dec19b83c504d655cc1bc864496f70f2c13483cb088e00a400e809b16f619144ecc36f04950cde1e5844707b227647668cc5066e0ab46a289010c861914382900b04a231226a2c26907950cde1e5892f04d20f2c4a489d91d9a111c4808645066e538c6a24cc5817208bc47595491eaa34b24ecc3cb088e0074135957313b20dbc32249d9879609ac4ec43cb888e00a400e83cb078a0994ae84b81861e353a1e5cf2d07963aac59e844507b60f5400e802704aa15dc48089450132165c46386c30d961b244a6891d127e143c07784ef01ae392a1e5c3cb16f70ed476643cb81722cf422383cb005200741eb826521064f1404d824b016a05f418d8b811e1a2dec2098cf319ce348c6628cd9008211448454b7b9c723a7c7838b7b1cd52e066988b811e6e385c88a8e509e1b02e459e83d71e1a343c6798fa1210620346738f65016a56846624f0d9d5649c459e4b819e22104c69848f387aa04941eb822f1e1a3d545c088f29eab088c10d8cf29e1b34b47868f551e792e06a6d8b8091ff489449f4337866e240419e891c866f0cdc19a88fe9b9b070c0e0894293b3111c4ec41b1803a009c04d88d10376071c470894906be2c4c0d84d4b9d9a0f141da89489a8b0a444754c9d8c861914887900a96ef111c21f8b76974f003c0f74b9387ae3c025c0c5711d712dee2bb90a896ef4cac64e4b7384461e925b6c40f262d2cf61ea8ee49003003c0058f611eca200259ac469211d2c8610e841726612c4e16c9022961b0184a914ae7808a136c81a960507dd2926abf8335069a292256ac1691b992aa626c91aa94c7134c1ea8499092642ea34cc68d0d312766014824a9153009c09f836b0289229e193826725d9225e308845d0cd502862268059033e028442dd203213120060c993e28ffb05748078e308fd716cc39cc45d0dc75a9c7f586648dc311349bc46c1a5ee4472355cfb715051a9e12b8ecc8c9f088c57e45cfad0e0fc22e1c0ed2a6e4d6a29fc5c316ee2b9c2e78ba689db2e4c0a1439188d60a0484b43238cea096c9d7827700023ec213fc27f0c3a0934123832304d90d4eb28903c869f00c4244841725e50d1e20f8a508683020429f43158dfe1aec39942c389be11a4ad241b788f6128209ac6a70ed21b8a07ec1072a81039607e8b8b16920bfc09a80e505862cd40db8315171a0e0428396b32c1e033c7a24315836e0b0c59a80e5026a2e2c5a48713062a2cf41b586c0862b1dac92c88930ffa5aea0dbcb8b05862cd40728135169206dc1b58381167a2e341c8876b062a4bac7f0431596920e045c6836b167a0e449ff8314863f579c89f431586d62cf41c08b8d06822d243b586f9072216ec35682ff0572033c18f834716da579c89f831516f50d1e3568b4905fe0ae40678ad511564d644ec434196921dac2738341114e225c9ae41b7826a06dc5a443159fc21ffc40087eb11520adc2b7871e836f2e2c5c381b70d810b0e072837b026a2d245c382c30d81039609a8b8b16920bfc53180e5171a1a9c3b58315166a2e1c3608365167a0e441a786e1112622543fe885b22b2053c1a3434f8b76177c2e28ad517020c24101822c862b2e2c0728b8d14c604d45c38b49062a06f455443158ed61a9c9ae82ff112a1fa415c80cf01a20c544ec40e594c604d45c58b49170e0d3c0728b6c869f06dc3ba82ff0d561b8444a87e92d122cd4161c349058506de2e881b70d862dea072cb4917162e1c3ba813505fe1b140728b35036e583c06780d113b206f45548315a7120c54161c29515a906de2dd85d10b8a2dec5c0863f223503961be80e5058504d65a481b7026a298a161c1c713b1))))) (q (q (q (ReplayFast.packedGroup 6 0xd26134824f05fe02140c686230106111c22283db07aa10fc1eb891d05ea0d2431f8945129207ac35b857f051619ec61b8e8f1872355c432890d1d2e46743c4823720ee3a4c15d91231b850d26223864105fe0214106808307b60f5400e802307ae0cdc35e859528720d242fa88b90966021c0388cfc90cf020c22383db087e0aac9ad8337079618fc48786d9233917a60948e568af7240c0f381e9124912ce4a6808307b20f5c19b89490bd21db43aa89471286253c1fb85cd12810d2649e85f5066d0bfe1de8082859b339c4c4877712e1038e22383db07aa038c320408591ee021435d86d7059a111c1ed83d5003a0f6421f80271f0246bc81482d3062e22d4b3d90f511ce39ac25088e911de03b419a80d51c51021616688f71126326c0c686230106111c1ed83d507b20f5c25988671e9a0eac32185fd0bf64b4411b83490a26021417f87770eea25b47b4852711c2259c07b87f11d6a257a042c3d507b225dc4c1897f126e24a43bc855305e60cd435b896f0af621943c48d43019e02144b086c50a0612a2042c0cf01aa22fc042811e90cf020c16688fb119112ce16688fb0106232447b863f1936162422383db00520f647f1824a859b23dc47d8c9b0106111c1ec88eb059a352c48c86d90dfe190c97c900a860b0fdc76a42cf860a12ca166c8fb11d623dc0418949059a3c1c1e542cd91f623dc4758349123a18fc4a286b71292224c0c6862301060f6c1eb8f4d0756251c7ee92d10aa6192c2bd885f10ce168416682cf1dea252c783c3171f013bd628983d507b21dcc4a1852712821fc449f8eb58d8a526a70bc98b0eb2262247bc8f71936020c47d8e17066d23de47d80831d6a23aa449c8fb112623ac04184470052541c1268c991dea39ac47a877511ed3bd60418eb591f21dbc47a4e6b8dae111c1ed843f0e0a43d484248939936111c1ed8029087e541c1268c9911261b5c2fb8e17233a1c1484248939932111c014824d11f6326c0c6808307b60f64449894b12323d4c7ba8fe3260e144c735894929c61b143b9891d127e250c17c8f690a4e236c99b894092330f2c4a44893993623ec48c80831126232274fc75f130d224e64c8447005209340c6808307b60f647a98f751fc64c1c2898e6b29c61b1414689271306257c3bb896d25b23da4293889311c2259c7ef935e923332642238029049a020c21f890d1d3e24647a99307122a19a43ba85f1122d3a7e3b189149ca30eb47ee4e17888e17dc32048fb888e00a447d830f18ca385c1338e509cd7111c21f86690bda1902728c4470c89385e47d830f088e00a4b4283c106c637361bb824a9a97111c2fb864291f7373447d8d4b010623d43ad93f511ed37366e68d4b0db20e841e0967b06ee4be26e6cd4b1adb0b6c1698d4facf60f126a5c08311f223d43b3875511ee23ec6a2c3131fdd31266918c4911f1348e47a830f1291341e3b4894299cf1dac3b8896e98cb522c63283c0998b099c1e04c9da5120a7264dc18d07aa3b7a64cc4470052099c1234c6587360932624c76711ed2cf616b8fc494030f6c1eb8947201a23aa2e6c5270975063604186810b7606341ed83d712fa40342db82d705c62cf45008c65078e25220c6cc9d1936326404186810b76327464d818d0b3625d44c18949061e3124041844707aa10fc4c28753273208b44c382e3040235b20c6c18d0b9a260a64dc5bb167a326c18989490b9223aa64ec5bb088e59346328c998b7e16f44c14c658762020c6328c9899370c5c59e4c998b760cdc624897698cb0ec42dd80830dbe1dd419b8975189318fc9264c478db22fbe37f908697bf0bcc99e4bdd81aa38925c9c3db07aa038a2e6c5cd11e92cf62238fe90dd61af43204a5d8796261c4c1875f1291243e0418ff126b61bfc1e54337866e26144c1876b1291237646e896f12e21d9c4b648f391aa23443b388d291bb23744c28773131123763b68769130523261e589870ebe260a45dc9230eca24b21e5c3cb0ec61dd44c545e18bc21d8c3b7898c8bc3261c3ac89848797253c3ad894a866f0cdc4a6876712950cde3ba876f131107463ba896e8107111c1ea802907b2020c1e581d118ca319c77a8c9d07aa07441e588bb1de907461e58f2d066e00ec4648b930bc2020c22383db07b2190c2b388dd0f3a20441f1841317be2f74b1a81d091bb0cdc22380830c8a00ec9df8093188e3124b3d86a6866f23241e58083066e111c01483d917de2fc464e8d9491930cdc46483cb11763652464c3cb0106111c4648c9919363cf4b4081d09193178401d83d729fa2e4c04184471192190c322856707c6205c3d18797269643143538bdf17ba59ea464c5e111e522ee041924c9153067c8fd43cb87960f5477285e107ae53e4a6b45e187ae3c0422380830052092c1e583d51dca074401d83271cee47f405b8e0483a31a9c0418ecd078a5622041c3371b0a352c59e83d729f2020c48785e114ba22ec6958bdd17be22a40c7824f167a4d2c3cf87cd0f3a204400e8027265e121446e8d2302ca46242a38cd91192074246ec3db07b21c9ca1f48bb81062e4c1278b3d26961e74817803b003a009c20995591bd64cbc08684852a6e39122f0cb93121e2cf412785e111764cbc05b848519ce17845c9824f167a4d2c3ce902f0076020c00e80272ab237ac71188c9821a54da45dc413016e) (ReplayFast.packedGroup 6 0xbce2e187790ec625ca0f4c37b063a0bcc0f4935b03021aa20f4c2f303d20dec18e8085010618ac43285070d8e3ffc17e462b888e00a431642f38166020c179833705e607a41bd831d0106141c0e8c57b03a225b22bdc7790eee260a17ec2fd12e61d7c4b742fd8eee1d944c542f385e60bf418e837b0a0e07a40418f070af5170e4c3876512d915ee47a877911e11236393830585a63e0217ec2f30d760c741bd85070b86159c0f4808501060f5417e869b186e1ccc1c0857a85fb1aec36b83db07aa0f643939087062a1c1445d81eb1d0a0cd4499876512750bce2e181e905fa24ac17988f9052a2612179c6b703d20bcc1bd84e7063a020c1ed83d90c5614144b185e10b9a25a423a848d106a1e247a18909060a50e47f188c112720cd4455462b810625c43bc898485fb170c0f4837b063a020c17e86af0ee21dbc27385e1124e25b42e681eb0a0a259c5ef895f08ea3cfc3f742fd8b861abc0f480830ee21dbc1bd84e7063a0f541eb85e1124e25b447a85cd0a0a259c4af8475091a20d43c482fd117a3eec4628ed48b8707a41bd831d010a020c2e183db07aa141c315949512d61ddc4bb462b90ce25ac3bc89748b8707a404185c312f21dbc4ba45c3816602140418867066d07a6059808501060f6c1ea81e90b2e219c361833683d302cc4a2837b063a02cc042808307aa0f5c4a485c3129a0cdc3148ed91d2a18ac47581eb03d2247445989008c5702cc04188c31f7d170e22383db00520f6428389430ec21dcc4a7894b0d760c547f1885286f70c742e1844701660dec45a894c86f702cc042808307aa0dec09289451dd21c54770437b87aa020c04288c70ffa2b94059862b10ce251446188eb03d607a41bd48c38be217e44a48947127a1db43aa83f71286253c2e6894086f724041bd891c8c5b0decb3f45c3863a0f5404180850b862b94316837b0c560f540418085118e1ff43b8876f0e260f6c1eb88670bc225b44ba89270b9a259c0f588f5095623144aa900d1185231e74a87151d25231625585f112aa230e1fb897c8ffb0f541eb8ed90e2a3b5a2e6c3d907ae1732316c0830ede02143158867120a25d431687fc8c57020c389862a8b87111c2e1831d116b021439b8381005227622e1c5c310cb020c315c0b3066d170e18e88650c56170c459c37b26b5170e49588b3062e1bb4182c3d5003a009c35f8963060a23042e195c2860b0c5c1ea83d907ae1bc49aa84ab0be225a44ac8305130122ce495808510ce25e41ea88f903d63a42449c6bf0941219e1ed83d5112518ae18e808507b60f54433862b11271af42cb4867888e00a4b3f935a8c5721944bc8909010a0f5449581ed1d2a18ac4c24865863a021422380290e6e1aec398870510a70e0412547fd87aa3b82254c6bb25b50c7618e88c310a646bc469431d90a6234c3fe80b3118e02141ea801d07b2009c15982f310ca22cc073886711aa1cdc35d833309521cc496d88cb0e0a235c35c88ab118a0c743f348678566214c46987fd0166231c042808307b60f541ec87130eb22b9446b83871dc23f8c38a86bf1c620354465486590a6234c05988c7010640a446a876f11a1214e05988c710a6020a3fec0b3118e020c3fe88d310a71dd446847fd8166231c04187fd119a1de446847fd8166231c3fe90291166140c4658027003a03a41ea91af2b86230a3fec083088a0f5400e83d9004e2354287876b11a61eec8d786bf0e23039c25346e59306261c3a989848aff1d744c143738d8a129a1b0cc150e4d0a461b98fa683630e74a8d40b387620214041844507aa007401383c505224f2c1b8835f06ee050c1b083c706260c3c18888f31892039cb5780b30cfe39940a48e328167007401380e707aa22f449380d11c4a08640d880b319990d8622380292d050a46223802905220f1c1ce824685230f1414884470052038a148c3c5003a00a418383110626020c22395d1088e0f54014801d004e092c1b0832705210d2648489070ece24120f3c52d1ee9063647c895912f258c449541558ffa0552071c363049502161a4857f073a3dec0c681e7010a020c1e283d518be3184106801d004659ec07188dd08e255240438d028aff0d2464c83c48577111c01482670495079e1a4844703ce19042c496ab088e079c32085890c8a0d241ec82bb0dca15fc80582e7198915fe2bf83c48dcb0d2416e83c68aff111c322835f088a3fbc38842bb888e19141a4808307aa007421f802705b60b4c1888307210e0f141ba826b211a0a4607396af11e5079e1a482bb1ada0d24952808507aa0a444828927050e079c48a8c37187215fa148c2910516398447e457facf6522a15dc349088e00a41bb82bb0626319215dc34906ee2cf4042820d0c7e4a9c0c686230106111c1ed843f07ae17f443385b924f20e74a4596a905a60bc418890f5116a0aec4bd89750eb625da15dc3d507b207ac35b857f10ca214c3c488950576033c3728893116f1b1425448b5924e24a43ad892c912725844af875b12c91b9606a86e5117d219e042820d0c7e4a9c1a48377088e0f6c1ea801d087e009c1eb83a10dfe3d34b5483c105a60c4487a916301da224c1458975124e22f4433895e9127007401380ed07aa244c48588b71222219e0f58bdc86930d24133886686930d24433c2ff12020214148894886930d2417f88671291)) (q (ReplayFast.packedGroup 6 0x20c0f5802311b9045e0a18b8e804711c40f5811703d2021404183db003a008c1eb82cd07420b3c4ab83c7061e0c4404382f5122e3d3430194f285eb07ac08b808303d20b341d083c705fe0c3c624828b13050b3e041876712aa020c3b3811703d207ac16683a105fe0f141e3833306220c1c69188bd124e178c7fe92d9069222541ba87e911e60344b5842cd93161d9c4c342c58bae0b3c038830283d707ac23881eb0252045c0f48085058a291c0aa42c59a8a045a0f5c117062607a40418fef03d5034e069895c822f0bfc041811712861db44a441178b860bfc162891d022e11c449e411785fe07a44a785cd128204a449f808507be25147e986bd096623aca1c82f5117201c408b42c5a35e170a0f5c9870eda25ca0f4c08303d21cf4372875b0eaa26220f4c085010607a41628129059a46bc17e892b0d723f0c52385bb12f20f7c0f5895885fb020c1628129059a1ac43aa81e9010a3f0c52385bb016625540f5c4ab0bde07aa166c9630eaa257a0f5c73d087e111c3328083059a25e44c2892b11f226040f5864d1d510b3636887550de6249c4ba88f512fa0a8c17a81eb0aa60b349ea896708ea1e2c3f3885f056e1c5c2be42cd924e121400e802701da22f406a8e26858b0b143aa875712d90b164c2876112e107a617f8083129a1d544a4412987aa00741ec80270f761afcacc8129061a1c420aac95b12f60f7c4b2412987aa0f64282889281af0eb47ab40d387be25aa059c97507be257a042c083059a05542f081e9028e034c0aa82fd058a04a4059808501060f544a6891d1dc21c5471880d101ae22e43dd893e82ab0b34059808302aa0c74179c2f3129e1d844a4415582aa034c36b83db07b212340aa850301a640a435d82fd025207a40a380b3010a020c22283d5004e1ccc3828143066e38a40a68e1a866f051c1de89ca863b0b34059808306170bcc4a1415581a61aec17e812903d2051c0598085088e0f5421f87370e624234382838304ca055217ec12901a607a40a3801d004e0bf2166c12901a607a40a3801d004e0b3417ec0ef0f76039a166c0b3059a0bfc48e894d01a607a40a3808501060f6c1ea83d9058a2b941c38fe30d7e24fc277831c859b034c0f48147010a111435d86ff188e1cc41699510858b11141ea83d90a1e1afc2534129a35e034e0598083066e0c2c0f482cd058a24dc19c83cb004e051c222814301060f541bd82fd1ed2238c0948c27188e034c363834a858b0c2c1e58865058a0d8415586c7188d0c2e0598083066e02cc4a583cb061602140418373188e1b0c3638945067e17642df8a00858b0f2c0f4814707aa007401382c501de1b1462c8c468797020c05983cb1292020c05983cb1d3e020c05983cb13050d2e1ea83d92cfa15ea069c1e9028e0f6c1ea801d07b2009c06985030e4e24a4077896101ae305a17ec1e9028e02141ea801d004e1cdc0698503125203bc4b080d71c510b360f4814701660214041801d004e0b341e582fd0bd20d2c38287ef160603bc1b089828bd3020c05982cd12310bf617e90ee859b02cc04183db07b23f8c2f4862b059a252c683894c8c5707a40a38085088a0f5400e80270fde1b14077850b0e6e0db404d8ad68bd30f641ed8fe30e1607a40a3808507aa007401381e71ea621941b48b030e5a0db4077809b02a9170e19b8082861702cc041830b066d079e22280270286079c09f434b9c2e1dac3af898c861716ec1a5833f058a1b1c0f48147003a0c2c04d837d05950c2e01381e9028e111404287ef02860f54b5742c5810a1fbc0f480b301060b143168736858b0aac3638c47004e051c2238029003a0b144a7875d1286140c07485c322690b1615586c7188e009c0a3801d05fa140c074830b05890cfe0f481470166020c00e8027067e03bc36285e90a0618ac3bb877512d918ae1ea89430eba316462e8bef129d17a60f48147003a009c07784a18d8a0f541ec84a0867f07a4059808507aa0f641b0891d05f21ab419f873706664b6444a87e92d1222dc49f433f8106021405981e906e60cfc4a7875d1286140c49f80d707aa38ba1b9c3d518c619fc4a4433f8dfe1b640a3844507b60f541ec80270e4e421c362893f0a16035c7b48e29027e0cfc7a9892e86c3020c1ea83d90ebe1dd41b98361010a1cdc0f4814707aa00742f480850e6e07a40a38445004e4b8a2f4d3ad02a90d860f48147010611141ea850b06c217a41dc8e288bd3051c22283d5004e18ac7b4813f1ea61e242f4891b01ae24c22f4c3390bd11e2646c80d711bd0d8622281470a160f6c1ea83d9004e1cb41b0862b0db23da47f18727027e309c4708129126918ae4b280d712590d861ed83d507b2305c1b0434b83d2051c059808307b60f5400e83d9004e252c1bd862b0a062584069892901de0d2c06b8c17182a20d2069c08303d202cc4a5837b0a06258404283db07aa0f6415587ef126e0ce43c487fd117e034c60b88358e4e38a23fec6c706160b223c4c147003a009c3c480e88fdf1b1c38283690e651e2618586c7058b0b14316c4470052170a315c3d507b259f40428737010607a4059894b06f6051c22283d5003a009c4c183cb25b63da4363813f01de15ec0aa836d0135170e1be824a8af725840a3801d004e24a407780d707aa38c40a38445004e050c56d437b8af625ba18ec0d71c61) (q (ReplayFast.packedGroup 6 0x4404888849922250d3631b8005069a0a7a299c61704990b263668309059107061d586631fb906fe8a09034837b06fc0e281c1037a2672250c6c9218d111ea1b939b288e1234a2b8fd52af106e6265889e820305fc95b84d9003a031c023813f090206e488b810081c3182433a868281bb038400180dc888b0164228920b000647f221fc4212b3a50d21edd68b1fca06e21ecc01d074e47ac7ba4209803a0814104802a87af00748758b710e990f562348a6287872de47f58a828783345410d8cec86eb06d484b436589a62b9a18ad447063e1232185c01d08b6153c22590a720c64952182c32704990bfe29990ea85ef116420e84072b521012179d0ed08b6298a15dc24d06ca091a0a1c34d028507468e0824683770ecc3f941298cfa439a07bc02f2062568a042c1651151008e2cb85fe803b021400e80230c59034e78f819f1c01020e02c916080470ec400e80f70742034c2dd81d1025206ec1e383c50106008c4848307061e312419989891ffa24aa0f4c3751e8907466a280f681a704a47e180d2825303dc00e80831a8a237207bc01d03d1034e23880d281af4e0c72040b39a2e00a60888e40803b007406984710106074407b88010052007406984710106074439683c480530074069847101060744094844700521cdc9c580e2803b4fd435d87bb07b6007436b83d90d761bb416987270942020c09482f308e2035a00ec12910ce0072013ce1f029a38aa00ec6bb235e40a4094873701060c5400e850705ed00761ea801d07b2009c07384a716fa11c405941e78a8e35ea094c4470052079c23880d30d760bfc04181290576311c1828313016618fc125430583ce11c47c080d28577079c238830501a5079e18586ff05760c140f342bb81060c2c36c81d10742353c15682d305760f02185c08301ee0bdc04142ff855a1c140f342f7a7ea0bca0f3c6d70d76421a0c6c3770789055617b900882871acc5ef93330e3d035e43380b3828623fc059876302a9034e06b80d307b60f5404181e90d8629741eb81e7061e0f1c1e282e70319079e069808314ba0f5c06b81e90d860f6c1ea8595010629740f49519078a1b0c1ed83d5031b59ec2cb40d781a6035c0c680d701a610fc0f342f984ee0a4601d91d883cf11cc28181e8831b12840f440f78afe262c3b5898681af1fbc0a180d302aa1f1405940d381a6035c31683a1078e18b4011830f060e18140c640d387aa0a4406987fd0f11034e04180d301ae050c05987750fdd034e36c86ff05f2035c0a180f701a624941ef892105fe079c04142ff8f120f543fe42f987b60f6418541e7924e1dcc49140f781ae1fbc4a583d70f11034e15986ff01ae050c222801d004e03dc3c480b311fe2e64041877301a63da4b0d83c506c60de41bb814501de026c5c7885e81ef0be416e82d3055a050c2238029010603dc6e683c081af1b640a180d70dfe214c37282d305ba0f0c0f385cb124e0be417f894907823dec1bc8333117a402446845cb8786172c3ba80828b97172c0a183c301ae214c36c86ff0dca247417c808301ef079c16e86ff07aa07443a68f690a4e144c46d894101ee1fc449f87fd8a0628aa2e5c83501ad0f5e16e87fc8787035c42982dd05a6260c1e183c712950f0e36183db07aa0a4cac5890683cf0f6c1eb85bb0bc6172c2ee81e711e9035e0a183c30522035c31641e7a01a25f206bc0231312008c22381bb0c8a224c5cc80d703ce2392449c3d52c75079e17c89850bba111c1ed85130a4e25a407b87f112c61b2475641bb80460e849e58f7b162623540f388c1037658e447243c380460f0a365c2d706120d221e1c92b0c5a0c1c1d086cb088e0f6c1e183711d5921969338fc727f1217e46583df119d214e3618c46852310fc239414392aa050c4ab829112b61f163ad808285232554148814312ae020c3ba893d0bef0c3c7f741438286256c01187c512b1050e148831702863e044ac4143887e111c14881430e7a19944aa89530c9a1c4c2fb89510c8218a479542918522008c4ac42918522255c4aa84470052020c3e2895b0ec624f41898e612b8e0932148c8ed12aa1b7c2ef88530c0a2544011895901061dd43ad893d12b60e84148962f123d214e4aa808300461dd43ad8959127a256c41ac6c310030e8462387fd85a60f1a3f7c96112ae0f7c4bb47c58d761eee1828c4686170aac36386a283a307444a1894b0ee62522179c2f306151e2e16d82e7077d15fe2bf87610eb625ba2bfc57f12d91e263628c468ed71d6c3b989728e233a94754859f1d311c2e0778b8e8dcb0f6c1ec82ab2ac91afe7648e8d267117de2fb8b928d6301bc21846ad840258b4142462d85fe008c4a641e9804607a44c6462b889240da1a5c26306950bce2a182f28bd3052c40045e18c2e229a2ecc0351bd517361ec96628b87063c618457d85ee22aa2bdc6d915c10d460308aea868b0d441a244ef8ec62ee218ec0370639133e01d83e28983011ca0644b38d765702246c42b2d410f2e23f937080d7118c035438787423f72011c71300450e0e01887c486f7099ca94437388c653c20a8c03702a10d86304912e869700dca684349aa32359219fc25b17c10ce6018944a866f157c597431d84c6534a181c453099d0bf6019909085eb052485042cf84aa5152166c167205907ae128932482870f6c1eb84c08047) (ReplayFast.packedGroup 6 0x1be24a2c25912891dae0a7876a8d97132c4ec442d89ba10b21e1c5bb07850c2e269830a861b0c3436542a985522d4a3b0c76d0ec128e63b78a3892a31b644a844a18dba12823c4c4490f110e4662883908afb1ae42be4b6786c64b5a5afc5832c691b5601f8b76891f1b5424747eb8ab61faa5a9c1811cf1160612b858086c31b4c1b043918cde0e4245dd58d11752cf620f968c951319ecb2e482d811620b237ac6f527351b7e36f8a888cc3110c330451b82de146a59dd4db20a52cd634684be966705bc8b74b2f8d161a5c39a4b2d965a379c0c98e62965b067c0cb8db0946f2e6c51b8b9c94271db45094b21806a00fc01d8c9e94eb43943ab876915ed25be53a896f150a1ddc529496f8ef225ba53aca7514e61dd45274b03973e2e743ac8b50949318444644a378ea62e7a519c417239d284e3b9877916cd283e5078a5314420a2451b4a0f941e0a341458a12941f283c14a8a32948b5a5c5228ba10eea2d52522c76f0eda1d9c5a947618ef21d845b54a398eaa1db45ab433b949228e4522833b14752b3e8728acf15bd2bfe1d683d694fb1b745e44a7b96c216fc5af466b875a0ea433549518d8a3f9a2efcba31f9a2e6c3af8b50868b25441a285df14f50d1654285d514f90cf65818aff068a2ccc19e8b3a89df4e3ca9d8fcb09de1d9c5b44b0387622cb457f462da2be18b20f5c57103d52bae0b0884695cf0444028924895cb118c30885a92be92b8628a8f2295b7011c0b8809a95070eb496843b98e320b341dc818f2ab60d6a531c19f02c625ca52ec24f24ed288e0ac84cb20b5287602880849403086caf649d9829e064c22a8547133a51ba0f5c1eb223926763e587c90f7e3d94988498d8932426a4c5c04312b524ae4958296931302644ff49878a96064c97a498584a23b021dfc2d7077d25d6244897523c5211e88e88470fdd260e12b8c7a8d831224360491784de245a4c0c25304ae37024bfc25304ae3a1a06fc2b502d2037a4bec06b1faa55e411682d90979201e3208713100d25ee265815926d125e626c88a881bf2e9c06f497789c6547a13dc27b20dd25d69c284f692e7152480c476b88a201643b549718ffa406c001918092df1dcc52a496d85620aac17082d32ae925ae1de82f483d73e4c0f5491984d64f623ffc26923ca006c48c47cf8ace460a37cc16f27290c8610b82890f9e0d641ae87ff0df20c824b4c487091621724b3c01b23c925961de854b03a5258e01b815d22fe47fa3b5c1930ed52586208847692bf0ef42a58b5092a7254c3d0495da73258fc272868d0b291d163a2855092b7031c0154959a88e123422e86110b1e597c2524957973611c45c1453f8b8e14fa4aad2470895254e3f195ec92a3288450e85d11445253e6bd8d69091234ea4a6ccb304a232d24a5c03524de0f8a4a4c2e31fd620da4a3d18b2079082610485b8928b1c5c865494382ca058c7694941893a488a110c22107760a7a487d3130f1a43120adc4cb02b5185630a890e927f0824b51493d88fe12ea49dc61704ce4e1a49cc24f258124de2b384ce85070eb4141412d825a499249ac6d507fd24ce73888fd1d8d24c615a816901b924bea5b8808925b557c320492b841a0a549d28086925341ac493d29d028924963cc92e8885b136c888842c9247140c61248eba10623aa490c78d0bb1247e269846720c642ba48ec0351641246e19983b5078a2afa48cc61727b21aca48bc31b03ed245601e816d04a20ad45d38251056a44f23fec0590ff9244e7b295a11ce52446261844a921f1374225490d88d25582485cda902e236f2484c4c90285241e26f955c920b11ac43e4903822234ea2b2c46b0c224cac2b248fd89b223f2480c4d90afd23fe30b8267179923f60bd85e091f704446d048f989b221f230dc46709a6418c433861b02fe434c95c48f789a621f247ac7bf24a120f630e88669017125424e90a48b430ed417a41fd83fa202c41e85a091e7094455d48f19bc6476c6ff48ef89a611a422548edad5a0512475c86f1d8923a630e88c988ce217c46448e7801e527a472c467265a418a471c1112a55238681282772b09237e8899641224923760888e3a91b7159c46a48d9a016460a46bc16727a1235630b8f9491a700d40208cec91a30ed487848cf828e56b2466d5a10326232e90182cc9193119c9958f910895201e0b388072855231e12882b50e320d72462c31b28d5230e0b38b7489831304a1190c2811b023494948c188ce217a300c6db0dae180245fc58d0b0a22f6880887c803b007459a48bb803a5a4245cc01d234522d600e90ba91670074a184105803a0412084c01d021122ae00e940081f3007407c48a9803a3e62201c01d0805229e00e91f68a5700742954895803a46ea449c01d245121f600e907490df00748f5486d803a411a381c01d0e05219e00e92ce90bf007491f4853803a482241ac01d1f1115fe00e8f9a88970074225402b803a00aa2b2c01d0c223e642bf94c30d16169499d856490030074acb47fd90fa463a3f8c4990b1a444a21cc013087221bc0f947ef891213c23e2c4db20151eee1d4901305091e26b22824a8ed7455c893434d8ade086c1a6471f8436451a372c04110d91ace30b96668d070e84968462da07e126c0bf905f234a56ba2e5c16f221115fe00e861108d65a7c8ce44d7803a4b9483a84d709aa)))) (q (q (ReplayFast.packedGroup 6 0x5a4cadc8a889a83196413b8d5b1ae63dac3d687e322ea358c9e18bed8cf63612544c5a711c3185c2bf933f2339196647a827715122f9c5f58d5b1b0235cc304867500b223847e686591ac61234a23858d0e7a124c2c286a3214a4404393904e951309dc22b842f0c961164a1b939b1fc25a4c2cd85a71a8235546ca867b17da3634b25923915112fb622b8bed04ee153c23084b524aa181c32b923d110a35443f2817b27863b226aac60904aa19d432b887f110a21cc3f293f9189635c26a0c27708ae357c30486750cae350444287e50f5e433c92f95331aa93f3633a82550c1209dc7b5931d0f4e0ef443993f91ae123d669a864b1afe356c33c821b1f8a360430b8fe51ae61164a1b939b084a314cb19939f1afa13647e6964b1a92010c3d388f51a753f9602c93af049e09449ec8d629f8b086c33c82551f8a00049d74fe388b250dc9cd8425273e3f326a0cd5f1a82182491e4fc5843609dc33c82551f89290e2a78a4298cb19d46324fe18852586c2234fdf994a35a42098d728bcf179c29c4fdbacea356a7eac45900920bdc20e936f273e124c084961b09793f3662984029f9735a420b8ca49f8b4ebc14c800b1f8a1f7a185d0ed092a0c2a230c46109a6112a7e3d01f05ee01249b78323abce0c8a2f3ce510a6d0876269845b0afd01e610e856f00f2582c2f34be3986a2f8a735d39f1315097e12f848902da39aa7e2c7d118713efe8418eca9d0b12247424fb18912389a7d3cdc326863752714c25f1c513e6e87f903a9f3341ec86c48b58d9222d27cac1af04fa40ea3d9c0310f6601ea623d5491d4a311c6ff4f93845e33327c8c01707e53e2e26f844a9f1304447214d4f8b52353a11bc465046d3de62d4846314a24c8c25e4dcda6ae064c6e64cf184a633c2670d08319c13d5e89481ce81e30864afe80f100f53d5669d84891af51b461298ea88cb71b44369865a9e9b3c6423b8e429e8b32646718193197d129e22584d5094e1a2c364919c9e87389c91a8e548f8b185446a87c50afd351e0a3814f20da351a79fc91d1d513c1e1e288d113a12cf602483550c2e09a4783857f22ca4cec3c4441f892607ee20f9693167a07ea79ec4d119bd38960888e2696eb00cc0188e248dbb419c0888b7488171b742054f378a1e540c53e91009e1b126ca574f078092479413486170afe45948b34ef58d163fca09fcfed097a138409f4ee98f361efca3b92ae9db33454b2c8cec9933067c64c4ead832606e2749d6931d591c363868e9286870d0c31e833a9d5b163c7564ed78d2e451275ac1e3048d3ab68e489548b97044471b44a184c6172a1a3c41f1f8216148ef8347073223042504e9f89be15fa74bc4c52c053a5630b94349d271c3c2254385ab1a099c30b893b064e092c01281e103c60a1461982e705aa0ea4a65872b070a191a747d2312056497a743c04124313a16060803f0996053c423911d229e070c7ed4e798cea43a413b887b0fca433a735c71d0aee499c735881508765142735d2f724cd2c3623092411619216e0b3854710b5238633a88e09caf0e6c1cf93a08283137c0a04e33843615bca30485b833e216cb254e3180ae2bb20acc4cb02b24c2c9734e298aee53720b4c2b502d2036270dc25b15a5385e1298ea09bd7096c02b80929b9b3d9c92f4d6da3aa06dc07440578f42015c3cc46e588221b926b2c25721c6025249cc9390f4d355e9ba911c9a9f18743324ba38cfa15b45d14c49879e3122210c61d269a41f21a8c04523b610848ad94490b1e0d442524d4b8072481a2f0d3fb0bc1350e7d782969a4749fc04a4d07a13e3dba681c73d290d33f620f839923bd33a6896863488171b6c2054ce7822238ba666d54915a133160178ce880af1f8c4418f6500ad326e9848e5e95db096c94841579d76055c3cc8aec9933065c6584c7b88aa13440a6899d28d931963048864869b19f41a64c6385c20b7c036886c8b47101499185a298c305248eb4ba7879a2e9cb254c5f8f4e0292624cba72049309e33e8c26943b1154349c02f14390d3612c834c8d0f1a1c3494c4784aa596a61cc21b0ade57da1a8c06108fa11e41a8802a986f044417a4be19fda2f8407745cb82de4e342e54c318d1a57e2613c56f269130960cf9178982f13140b2854726c1305686e80ec97df0ed49394be19faa039a078c10d01e12dee2fd8b7b0c092f7e017936c97bb0444b044bcd832651b211ec27327463de211bc23d046e55ac225486b84b6086c96345a39fda523a1ccc41f0b52118caeb834686470f2425042fb892642920fdd0a52369015e12d86750c1209dc22b966f06463e2c7fd902524be0bec32b81fb0b46015c1cc886a97934e7c2014bb9a4be2e9e3d7882c974700ec12d94e926ed12ce3ae8ac509662bba595c58f0c810da63638368947328e45958b549743115c91947b9829e1fbc3dc918c92eb05949818fa512e92e7ea5f8ff726ad2e6e0cf942d240625ca5ccc03b26d92e4eb2387490e12112a5c1c3c511a22d425bed6a51f5e59ca5bbcb9f0e9e2d425bad1e112612cce38c8b3293ab27540388aca92ef25dc2f04b71958a580457947058c2616e22efcba30bbe1c143bb876517691c162ef8ba316ca1d745b043698e0a0da439a475f96862e0c3af8b8696d72e0c5c3875317092da65a1877117092d4e61a94a293b31104afa46f984ae) (ReplayFast.packedGroup 6 0x12dc25e82ef09c21202064c4bb2a9e032245ec04308ba4e6ca1b84250db616b4b0d818117c256e416088bc954719f45af415b82b6210c5e649a980860464a3a91d5184108ee11d937e838f26a455181c71405404e61c8cc8a01f581c2464fd7a1da3f5c521500989f221f27ffc54f2ac53fce1de871528c93fbe2a78fe28c37153c30d4f5988463d6422e84232bb1353e290887c939b4d146a745a388ba012480f841d2d264dbc61886c9227e4984b1f855b02e227347a085a2863f012480f831f26dd3f9e02584292cae4b241f748e98852595c1f786c911d123e622e88f89fcb4b7c37a48e98b0a23a27f1c42f262d365600c8d949f4b3e949e34fe188b61f12735c459084a01847354fd5aa96592a205c2672b1a185c9cd842500c250dc2058c2908fe231c2c9941107464f3a7e6d50d125724aca1b4fc784b2270a7e2c4c5174d3e36886898a820b10bc23940d982ba00dc13b84570cea096c576968f020a1e74004865b0f6a03641518e309f170124a09901f1f8e4dbc2c786a109493d7e34f913e9e870d94aae4e9f808a50dc7f083229d1f130c6144e5d8096504a517c3bd013d24ae2908c28910b05941da82571aca4f1c3d0879f0fc61f34495487f891a125c21594470096504c22c939b088e5a4c34a8ebe820b21fc44288830f361f94977928d0129017e0638173276a0c9c02f916b2806041412642ed818e05cc19382a51cba0bb41738a2e9c8f116c7c543db944e1cec85580c702ea0cb418583da9c67121487641098092504c80f8459083a4dbc17b939f092e042475f84bc920f116c4834d01a9fe340269bc08f02ca34da6cac4292cae0fbc2c2858d0d0e129423e94ca9b1b1484b0c4d719eba5012682c16304c61c5c8224cf5a7f658ca4adcc551ad90c8e20e936f06460fc2366d1c305961b34889412385da0b6c091406d80da256a66dd20520a930ce4eb847113bd2e860b9897696eb116c74f4b7388b6217a51fc45b0b9a3afa51ec14f032642f4a2f4845811a1e9c94f462f947e28f20f6c1610c1219cc38a925b1092211443c87b529da18bc0f680dc915b18244564321850e0c82078c03301e101e6019807892ef099c4bb4b5f84aa38ca06fc25d01bd2cf601c8e468f734bec59e43b789961ee20b6c3b702d926662a489988a1b3eec28649d98892276256ac03516e928ee22e952c864307e419043b982ce0ee24e6d6931399037e01b80de918f2d7c321416d82da231a4ccc67b28fd1b5624486d48dcb19e437240f98e061cc2036c0f900d9265680387490e1214224c2d26b2ab924c6130940491cf402c32144398cf2086c22b808b04aa15bc9348007087122962c7849f2241179e0218fe28a1b2224a0f80ea8673032c393416984ba2b543d0879d0fae1ed4498941511ce05a219ac71328f905a601c81688257196405c812b02f213644cc8335210605e43258b7304ee0ce410c9131188e1eb408887e31c560efe1da8251052d0ce667b83bf199d0cd626c817918820cd408088a524390cd6676827702f2192c08f8e271c4a420c4ca8e88825702e4070812b008e576c19a93c504ee4adc1278339043244c43d687e311a20a5a19cc17f19be336c0c98e8f2b5a345a19ad2b7049e05fc0238e55066a4f14744433584ee064c22b83b5279219d4ad68ea6825704ac19a81830672333cb3487ff1c810ce619c82770c962f3c5e88cdf018205248eb8d1309a6116c2a790ed0896143430f925508f2179a19ac335199e26147154335866a0ce60888c46866b09dc22b8cf719be0ed4128931f03264f24689867509a6116c2bf8d16825739547138ced03262e8408880c10f6205243d387ab2172121403e87bf0f9a3a8c19c812b039e43b419a947894633a8c72a92511c4d0efe0af82b5076a28ec1df8a309333040490e845b0a9e418c4524995876a057c4cc8995077f30cc1ce83be99b709dc95b824f08ae336c67a8193076a4f24b1586751a09311e0198051043246c25b9c2cb0d8e1b34a2d47b3844603043d947918f220a72388c3b50326053438847a5806a105c5b94711a1a2497a070c0e11bfe1c4405c822f1976378c6e3821b082e53848858def1c02185c629845904d2112c95b84d9023e23ec0d993db13491c466ff80b90c963f546f78cbb29c2371a070c0b901c23a9468a8051043259a401991311e4a1ea48178073022209a495b8e3e81c3038438887a5043635c46238269256e333c6c68d0929e63e326c6c61718a658cc68984d92c963d7c66f4d7199fe0144019913104d21ea495b902f19ce01ca3d2cced1d22552401a84170f491c463888fc51a2e3b84623c4172ce91c467538ced284e3a42070c64b009202e407083551faa1c447528d151d8e261613b821922620ed412895908e230d5438882770cf2311c44c94e11309311e67b8d09076a094498e471199da3a6420a8f8c81c302e43258fd501c23c946238d1481c303847e2821b1a2e3bf40198f8281c3192c6768ea70e2203826afce411ce63b8468b8417246935566768ea51d3210547a146598cb235ea5e4c425286e2f249cd4d51a3b602ea64ec3bd19392c7e5c98b86963b0ba42da9322867b13bc19e8ecc957b2c7c55e8295163935060cf8d408cb3196405d4d4d8852162c1f64d418326353247acd5b29c235ca32ccd3511ea10bc32c961b1a821164544d4372736)) (q (ReplayFast.packedGroup 6 0x204e085806f284e204c8368e3f204e38da836c10b102644dc71348138216509c4098f1d284e413c79448138216204c037906d204e3be2836c06f204e413c780505b80de414e04e80ba9027042c89b88131d45413e088819f285a480c0ea50498826238a409c413006a238a085c813021633fa7dac3531a25042e409810b1a12204c6678fb510264124688805908a255c44378cdea09320f47dac813021634244098ccf00b2204c7da902b9a22344c244917a9f6b01644098d1323fe1e9c3df92511a8323e466f412d818205240c9812c9027204c770810b102623b476a8e2f006e47f472f8ba391f23b6c4308ee485db3b1483e83b505d923b605c8d689027042c40988ed174638da613c455033e151c262966d25052e8e01d91fd1c82387c47c8e3b10c239125c8c8f91ce123b6085881311da3bf40ae8b911dee1224aa28e98972311745c888f71df12e46b0e88f91ccd23b6409903d0f3e3e8c3cc8f65007602748fe8f6b24ca09bc0c78b9101a639cc26f88ed11f23b2478b938311ae3cb25c8c03b23fa05748f98b91174639c447c8f1510c23ca25d1c03b23fa40f43cf8fa302ba3fbc5d184892a8a496c7554ba390de39b25c8c15d207a1e647b2805906a6499404e93db11f23c4c24495451d45299e78f895390de39ca409c10b017234ec4a98d7b1b023d540b08989223a204c7d1925b1b0926262bb8d5a92a702e469d80b908ba187447c887d10ce130c6b98d4124ca1e9c3df91551a910c961da871d06b5084e4c48a9a8217042c67f810b0426345a12fc57123c5084e12f8213021608f2182c5671efa536a11ecccf19da299c6884213821633fc0858d1704be0f34085808b199e33b41308577204e47e468a87a10f3221ac10d867d10f21f8c00582990c6223e4137843b03bb40ac66f410b84be077477092df0216096c76f8e911dca086c4a9937683bb097c0ee92df013a3a9ca548f251c82094c9df821b23c61e647ad8f171eca3d8447c800b001e3ffc73993df27b64f8a0eed2df04be07747138e3f259a21ac10d867d0f3207642f48fb50b024b7470f826f1c56181c18241dda5be536c12f812504262e448fc825b1c360c948f187a10916121c63b8f1510f21f8c3eb886b1746086ca21834d03ba57b4306872084273ffc81e879f0f9a057496f83f504263c74a75822d833e5172109d2df29b6057481e87a110f21f8c3cc8f6522e2122c2438213084a01ac96f809d11f24f6c1164213987e3a9461d8eab04b6510c33e95ed189610d4305860d0442084c11e4b919d42478c713425f972233fc5c88d171722333c8248b91184e33b4688857704be33dc8418e8519bd309e61390279efa108cb0d9026984f33b4092822f184e3452824cca5172302e46b480b91b0202e469d92df024a41245c8422d8cfa309c558968b04592e46a6d8d7f1eaa128c33e8b90a0934b7c231809d1afe356c6c28255043657b43ef861d11f221f43df886727b635242619154a08f002c1a950378a9231ea4a4d40f22651d7e8528e568d8b1174308858b0dc506de36281b681cb03943af87630eb62d1241bc45d0c22199441b92d08dc71b8c4a483d690c70a8c431432380320c8c08150358d1a5392819d10326dd40c6a0f8fb726f540b61919436a05700dc060813122921dfa813cf7920471a348a64f7d884601ac2d491e71efa17ea230c61d08c1406e95a95dea03350748fa43478c2211748da8049265610749b784730b9e388c6b6431fa03e10748ef86c9063e129435083469f1b11742d48423080a199499191849ebf14846104ce9805e1c74674904891db0c9c476461b82fe011c30d80b912d91ffe69f8e570ffd1a1669f87fe899f133c12786849caf13642254e4d814a1e6271ac45d10f9388e308845d265618b42a84aa7a3b6511c2158aa715d32ba498b4be18a4246aa574c45d0c2214ac3714aa788ba50dc6a79562954b154498b4a4b8c223e3c1c0864091131544ab145dd813a06cc02192df286e10945f08889078a23445258ae90bba067c6a081631d8917765508aa70bba2a92525ca5514a6292c4ff85dd2c6d209602480b90c221174225932b09a635b4889936f104a5a1a6b6c47b16553536361855b0b2934fe308845d0896140404c92d298ab11ec43e495b837a263c4ad89fe984350dc201939a924711743088d4d124642d21b9c42306e525f6246842b12fa50da5e6cbcd0dc5129e0c2861108ba4cac96f94372736558cadc85ad2ce20f14468844b1166129c8ce84d52202470c7a092d5139613bc71a8d3f1c4658747264bcd8e9a27641718fea96bf3c24ad98f0496574d9c59584a48d0b159c7c740a588aa3d9441480a50a3e09bc39e88968753511c246858f09490bb638e8684854b031c0b9916b054a0c9c17694030d22078c84483a91f192d2e1458b4a9353511c24686c9094a0c9cb09495b821a07340e34599808e031c72b8171220913062cc84c08b4714ac293865d080908eeb2b932d222101b6023845d018e05c404d887d1ada4d4cadf8c55047601b21ccd5df203e0e647af85a29087096c12c8ca28b4757841a385a28cd705f402393ac8b63064c24044b782e60c9c25b94028903053caa9884312c906ae212806b08ba5a4ca1b80c702e60a948b589a909020bbc0d5906a896f05cc063861d276a19ac4ad448180864e6ca1b86db0b62) (q (ReplayFast.packedGroup 6 0x9542bb92671d0e121400a813328e6076418d827a833b4ac43cf8fa30f3a40bc3cc8f650f42201443c8165005e0144131871d19d210d421d9079033a4e8c25084f5038a070c1ae80730d720852476c3cd11d9133e20b84ce921f151c48747cf88ba18443e7490f82ca016422883cf0116067c26291ff1272348a476d567101b20a47b294ef0c0e309a3cbc45100b247b236ac67f276d1afe99a86be8d27114420a87c284270f144688212894f4a143d64467876a1c7455143b780662bf20fec5a527f506e61e6912a814b3e3c80092d2813302640fe88a7014a397c71781b90c22219c76d8ce7246a1e5c64b41fd814a3b7471781b908ce2b9c76d41b9813207f445380a51cbe38bc67f8193076e00dc0dc91fd1db63ffc76a43b7814a23b467f41fd814a33fc05280b91ad23b747178099033e0edc0fe8eda876f029405c8edd1c5e026422e86111cae397c268812d094e3b520fec4c5121e4ba2085c547279902961db80990216229c0528e1f0c221174433844b1c76130c3498e371f1a07f2349c14f032611444ce89651c89133e3cc880d099e419a1dbc099014a042c453845d0c22200422583b7246a494c73643b78c22103c20b8413262e150c3498f8d1ce20edc78a46939dee0edc733410b814a026422e861102161b5471e84550d26587471d8e571c3d1b5608580a5006a026422e86111c7a34ec22a844b098650b40cf87a90f56206c42886d51c76151c28f873d0cca166c9068e371f1a38fc471c4170c9d1b5604c845d0c22395c48c8e2b004e2e6c722410b814a026422e861108ce112c308811102161b547c688e31e26412478e48e3806a2b9ca7a88e28dab3be45738ef688cf027404c845d0c22395c9ed81b300de047c82d8919078a044446889a6821711743088920814b029404c86d5114e042c70f861127be064c9ab8e4508ce1e7c71d88f78f9a25923e7d319237e093c40689371f1d1b5605280990daa1f3c71e88f71c75243e2a38e4c91ef151c0cf84c51c9a4c0a3e7c6d50076029404c845d0c22395c47b8e1f23fa1f3a47bccd12c3a331a36ac0a50217333c05c8d3a814b026430880a5114e042c047815d08ce061c36a47978a862db236ac8a7207a1e643ce879f1ec21ed47d187971a221b5466f47978f2e40f43cf8fa30f3a1ed43cc8f61114e057422e861111ee11dc36a840f1cce112c98b8521286d23de4538ef71cda3c6ca1b92df2ac6064c2948f150d0228123cbd03d0f323d9422e8611237e3dac207826f262e1a16295889688cf023cb0d840f23a2228c0c28e328217026405288a70216119c05c8d1119be261c68d4467914e35ec6a489871b09042e4008098814b02643cb8685014a117447b8611207a05743cc879f1f46042c7898ef90912478cab185670a8624b2085c8291eca11743088467184e558c77b40a58c22344c688819f0a8e058426280a5021523de05c8d7d1af635cc21289488d0b1e5c04c845d0c22395c34287cf1a26587466f47cf811e026422e86111cae129c3d8cef92c3a399a342c09908ba184472b87b10d0a32923d8c09908ba184472b80b91ae6129eb4a84a68f2f026402c87970f623ed402c845d06a63c4c4b08f1d0aa204123d8c0592056016405c8d7d1eaa45ec6bd479780b2114401f845d0c22027472b93db0f2e05748fd4797813a11743088e5727b649943d387bf0b4602e42258cdf098604b22d1cd7d24a23522233c54308ba18440cf89110149042e244880d108244743e784f6813302647708099021638ba0bbc415121d042e0858177013201bc08f8ce7107a3b6c0b08ee503ab1c541de867f13a2267c4f883791e0d05de08580991dba339c0cf942d0f561f340ea8ee48133119c0bb8099021601bc792886f1abd119e04c8e4102ee0264085806f0166047c23391ef222a1e3478b94d5204e3bf2233c45d081e4d3cb0c961b0b46150c79684a31e2e4e0c4ee83bd13b605843aa946482ef02647208099021604fe78f904f1e59026604c813f021605dc0fece3f123a389a0bbc17724e2389a0bbc467081e104c98b8d4f1c6d0266085809903fa04fc028906d00a246640ae903d081e1e7cb0d8fa31e2a122492d8f28813307f4085806f023e1e5c27384890946026420b9114813335fc08881610f62266c738809902ee270c12c8ec68f2f07f409f810b11ee3eac20b88170f2e47ba47bc46711ee3c524e6c08f017507f609f8467021607f44e6848900de044488a81611fe653e20fec10b027e16ec23381fd139a3f1a6a7cd4f14a13f1e09f846711ee3bda0fec5130c9607f2409c06f017507f62098451006a04448f792ab0f1e1e340cc880f1eca20641f183e11ed64bc4906856903f904fe09f8e3d027e042c40994271c7d204e09f8813021638ec262845508ba151ca16819f0f56187443e88511f1a147c71b873d082646a209fcfc7027e41dc24492cb1d4541de09f88131e2541d6a138f1c9fe7152c7f95049882e494a7e3c10b102604fc789848900de128c6be811f022205843d8899b1cde05dc04c8fc71d892486af58920827f204c085813f15ce509c78a413f8216204c573813e8e8744dc750413f827e50b43d387bf24a239b209fc03520ea412422e84730a86014404e8ef7022216a49f48f7914a21d0c991801f08fe051c927813ea0eb103c4714d75882635d2836c4172331) (ReplayFast.packedGroup 6 0x46c70d8087090a3052050c06d00764ddc3cc8f65011e0054231809d06ba028410a942d1a2a50a4207961d1a820c12050c09d002a188c036808f06ba096c04c8043286e30847f68b3b024a386c24283b903664f6c54e826d046a54dc54f811906820aa414580a08773188c04e801500da023c1ae8099024a2cec01d93770f32096c1e6846311f206ac1368b170cfa3c744068f1486bb4b7c05d43059a22503c6894083a4ce0434810406d8c460054231809900da020c30e866b10fa3e341828125045e0a441e288d115850aa604e81b327b62a5a148d5490781085683a8d12837305c421195dd1eb2294429492b28107414c036c01525be02e46bf856d00da35240c98083042a35ea050c1b3024a2ac2041c0150172064c04c8fff117a35f46b190371b0901b600a80b925be35fc33e8099013a23e40d58d7b1ac64cd46ad871d076a086ca30405d81161154b2981b8802b0054036805d0106028476a8efd1cce064c0a593571e021e7c3e6821d12ca3bda050c0a11dc2397c222821d1db5028601d91fd1ce618443e7840f262e586c9f092370f323d947b5826f0d09020e02e806d002a020c76a8e6726ae1e7c7d1883d1dee554c7804083907a020c76d84451cbd020e01d91fd1cda218473b405d80da005404c88a709be23e402e8ee11dfa3c5c01d845100b2059498191fb0f42063c40293a11f920c6c76486f91e59017604c88f900da137c063801500ba3b5477b93030f421e7c40287cd2a423b0413183b91e01017600a809900da137c02e93b51d76098c75d8015013223e476d806d09be031c9e387a10f3e20143e683b91dc9017604c88f909be031c9da825b23f201743d0818f100a4e84835831b028e020c43083251d99020e76189451e3501b60418015013a01b49ed829124ca1e9c3cd82a927c248dc05042a9813a4f6c93287ab0f9a1e9c3cd809905da3b8462e8edd1cbe052c4b8824f05523aec5318ee485db4d5c91b934b1ce630bc0b1824f05523962036c083002a117447c806d08ba028401d80850c221f3c995844b081e104426184e309c24c5c2a182ed11da2e6463e88d91e390bb67898c7529ee089c12788e681433b8476e890f1db5021602c84511e3e021478b4083813a020c9ed801508ba0284148c7b11da9028693287a70f364b3443e84c31caa49943d387bf23fa052c9e940838132188c04e88f9002a023c22e825b010601740cf8edd1e264c0c14881650c3a1e843cc826f100a57ac6898043096e0bb2041c45d00db3b5477c88ed1ded0176691926502ca1e9c8e58eda802b005405088c10132186c041805d0cd60d740528efd1ce63b240c9806d1e590d7678b80a584d20292050c08300ba00546b98d811a92064cad08d850f561f344008d7b029e2592041c86f0029017604c8015010621bc30d866b0172017477b8e671d823c042a5815a80bb028402e8e5f1d762334772405d80ba064c2408eab226e346a050cedb0e863442041c015010635ec0508d49032608562408d848267103cb0c40a19ae6026426f93b51ac609641da871d02ce02840c793a106360d6c4028803109221dc6c2867f0a96447a050c06d1b09020e41e801480db232c93240158266005410a809900da3b8476e8edb2cca502c0cf85471cbe31ec75d406d842a117404c809d0c3a01b40418ef91d4602e4af98d128107117443e84c3013219ac30e835d017256b40a380831dee399c3658ec08107067c04180a10a8e3444af98ea086bb3c5c76486cb1ce5020e93287a9205e1e9c83d87af08a2022c7618e59189e313467b8547010606e40a780352be6407486284f3095e189a10ac099017258ac78f8d171dc24d3c01a948515f904ce00a845d1afa35cc6c08455033e184493287ab10a204cc6bd84c50a8e147c39e91a9081e2a92099c19f24ca1eac3e6845d120235248ba8d63029a51746c24015802a026410a81c502663b7476d8c250cd63aea0e2cef91dee30943358ec08267005422e80990cd621f426181331d4644dc05c8d128267016422883cd042a0264067808b033e47fc1ae87a70f52203c3fc881b0c1618341b080b90266234c7d081c5184a3a221b0ce6d184a39621aec21501320274036c0b900d9085604c809d02fe040405c81b327b6085472f8cff0cd63aec74883b5029a09ee10c89ff21fa27ea10ac099256e093c05c809d020205fc02382151a123be4733942d0f4e1f44407866b1d823a640a685771d0e42e210ac09d013204049ed80b909ce49943d4881b0f4e203c22883cd08ba0264067808b0cd621f446984c30ff2182c306805d038a04cca8041c59f42384c1f183e1187615cc2474133881e104c98b8cf70a8631ea02eccdf226e395200ac45d011635a46be8d7308aa067c02c91ff0f561ebc42880151af613142a381b90a3e181c39e805d1fbe46a202ecd7d002a35ec0cf91791ac6131422a8d7300b247fc3d588510a8e147c3d388731ad2117404c864b013a010c6ad82550aee454c336876b096e352200acd7d1ae601648ff87a9103640bc0cf8d69079a2f9422e809d11f206cc6a491b710fa24f400a8fdf194a1e5c709803526524074257821106c100566b48d7300b247fc3d384d1101e067c04c805d002a358c63d814d0a861ff47f180031afe551c9a040158132010c40787d10f7e35a41e68be717d6022c0c08d5b0082)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a4434f963f042a017c137826d1fa2459c0d1851b2b663b120d1cea12ba63c52096c099004e023c3118015013a23e40d993db017623e4609808f1fca10ac2469081127a0bb427c84fd283e13fc9ef827f140e280c50490eb0ed22b8204cc027002a304c047809d2bc602ec24684f90aa1009e04c809d002a187401385cd16e6068c024823b052208bc69e8623025a0f1439b81c511a22b2211dcc130c3a3e341a6412d8132068c30e8027002a17345b980491826027413289cf047608bc335811f0522391c69e8623063e355412a89b1055204b40888e1f0b623912154c12d0132009c30e8e471a3616c466f412d8132068c00a8049004e2dcc30e85cd1c8e304c69e8ea118ea3444736823b105e3c5471d866b1d860ed40e28aa2804f0264013812d0345071631183572baa3c6a096c015025a344c7518f13038a39bc4178e3d0cd63b1438e83b502b62a8c2a195e305510716751801518260274475835d0e3a0ed45518f1c825b0274096836103664f6ca1687a720f61efc1b9822f052207143358265152209545184373802a012460984c30852578cb2b91df0a861634242847b094a19ac1b984f102ce517c72c43739cda31ec7614361825a0054609809d21060d7414881c586c2188c00a942d184a2b9c3d48ec71d1238ac817839923ea07121b0cea11e2a3b0c12a867d285a0ed4253435d89c613840248cfd069b318c11d412d802a304c26186231a22309467b90830cd6337c18f8ccf025a34220d1c09920a5042e22a819f021650b2013c015182602640d1834d045e0054609834d052201249e288f9013a06cc9ed8027081e2a6433e8d151d4a0edc78e4027a3be40fc27f811f0d9a27ec4d28a9301a2009a1a6c4292bc60a9627c91de834723e404c80151ab635f46a48ca508aa373c0d1803304321e9c3e187bf081e40fc1a640998c3a00541528d3d288e12347238567090a02e46ad8d7b1a92361412a814f01310a963118015013a304c7f29447091a1b24242847b017235f46b9805923fe1e9c83d87bf06ba35ec25293810a8e517c6b182a51a910d7605c88f921020d362d18d3a868347fc7514305892e0fba10ac61d04290bb67b681e3227d0856123906f04da0ca41939102837334b42b78cf28357304c30e83ef07da006c7e78c31048e41bca4e84e4833b04441de90ac8143184499589548133518c92d406d82223dbc66d87cb08663e6200ac06d00d6005405088a71cbe064c04c814b1dca314c76d8ee90f96259204cc06b00da028404c8d690c36502c0abc8c101490286035801508c63b740508d6902ae3b6c50e8cff084a5884a1b415780d602846b48edd033e115447c8e5f029613444ce94bf1dc902860358edd00da0264b32940b2c56397c75d86cb1db501b60358ee1014235a40ab8cff005e067472f814b0326024483c879f08663e8c0368edb29823b92036c01508c201b20cec06b1dc201b40508d6902ae33fc62d80150132033c04e88f91db60d7476f819d2a423aea0abc06b002a4b7c76f81571cbe326c3cc85e910d63a420abc06b17450286036806b1dc2026430d8edb10de397c0c984811dc901b60358ee11dba11540cf806d1ad2028467f8a1d20f23b6c0a588f91cbd02860358ee100da35a476e801508c602642129437095a498c76d88f91cbe22f40ab406d80d63b740cf8455013202e467f90550f4e1eb443987d10fc601b476f866b1d760d34748406d80d63b740cf8455002a02e467f809920aa1eac42884630b52108caee8f59037210142a1817d02fe14741b0406b80da01ac043c08f20a501ae0438015084a50dc050806b042a01b401d8f1702ca4abc3cf87cd035639cc0c989651e5906ae036806b0076085478b92af0f421f5c04c801525be3c94030809d0356262c74681d91efe3a9a10ac08708c20052043c06b00da021c10a82ed060a005430891ab1f1a0dcc1a08f1c86e70054231942d11da3d942678f14860b00542318d1311da3442176cd171e3e287478b4215802a01ac036809911f208543088373010e0bb43cc8f65060a587478e8d130683469c75143059cde50b466f42159e3e58747394087802a222404e809900d623e49ed8015084a021cb4a93170a8601b404782ed0bba23443cf814720fd021e00a806b286e12b4212806d08c63c7cb0e92631ce623e478b406d80d6026404382150c3623040368119a8160292036c08700d601b408c8d171e4a24747534215a0a6046600a8425286e02e46c080a197c24c5a043c06d00d6026404380a102325994a05962b023600d410a82a90446105c48e8afd1d450aa678e8e710d963b1a10ac0351e2a238c789411b9a26337c67b86cb1a21046668b8f1f1e4a00d447140a1994a35f46bf80351f96193a043c015084a02e46c093170a8622246be819f002a2aa4b4a8d4918f6358a036c06b002a026404e92df0b52108c036961b017606e4aee93450a8628ec3338f171ce63cb41378a2e80db00542118a51095a4fa400b92df01323de423c847f1f7a46ac6c08d171e3e05fcb2a8f1680d701b4047809d0176026400a806d01420274047835d084a118c0308a7d00d650dc25c80871ffe01bc01d93770f323d847b287a10fc621e412d83f5023215b47d6843502363c6c80b8e768237454caf6821b1d41046678a886129d5021eac080610086031caff82ef1676) (ReplayFast.packedGroup 6 0x1e843eb8f271d523c84b0e83531cea002c9de82d11d95097e06c815d04be3c9c7548f21208e0dfa12fd03d0f323d9412f964b1d45097e02c80d9207a1e647b280c318521364b2595ef1b9a39f206cc059088e3b8c02c844708ae3b7c76e8e91033e09dc129821b0cf24a2a061c059286e12b42128459019e036412f80c304e63ab493182a71cbe3b7426f8c2906990a9e74f848d0d42483a139cedb18ea3a7a061c5bb00b250dc81e87a10f321e8c43c8f6501863a8463b8c7304e63c5ca868c290a42592c7894273879a01649cd859b00de0fd4304882d04c24b2c2bb87850c6a0a9c20d86f712d22082061d03d0f3a20443da87a30f320f342dd815d00b250dc256806f07ea4c8423b91e308362084411827301863a9c61f882d0ad215cc1b940c389120f3422b808b24ce15ac2bc8c8506e61fd4307885d01860f421b9c4c70992209a139c0592a1a150c74793ee84bf036402c9437095a109422c827306e63ab493191e32952097c78e8e951ce1097e12f8e551d2a3a8a1b9cea12bde3c52139c0cf00b20dcc1398eda86e70d4437a427380b24e6c34a80d9286e12b422c806114fa1094756926306e657bc76f8f1d04e639c21b9d39b0d2a11640308a7d1d2239547518273887e1bd206cc059286e12b42128459019e3aa406c8f1924c63c8425a82731e4e097c77183a90de909ce02c842508b250dc25692631e42137c01b92af0f3a20446458ea9019e3a7c771848924ce30a4795427184e227a42ed89be84e3175c2f189b883cb349c68e8cef167a34aa089c07115e502164148f6508ae0dca02cc085022600dc02c80d903ca3bdc8fe8e6c83cb00dc9578ead0f3246e473340d99e323ab473a405984e6021406c8eff00b20d4c5ba8f2081b3044c06c82711ded036613b827301b200dc95787991eca3dac76a890703c909ce0428113006e09cc1b0ceff18da31a46f58efc84e700dc02c82732d1e0d7678c88611e5d09ce7958f17204a3d9c9574085822600dc02f82731dfa47f44a9808484e7044c067808f03bf00544ac90528227044c22e81df0c22395c00a82731cce064c6099175098625fc4474273806e01648fe821d22ea39bc72c825712c5077e089805f006e3bf48fe88f91ce5044e0ef811303ca09c613b894683cb057401b8ef92c961e9c3cd809704a63a620efc11301b200dc0ef8c6d18d237ac10e8efc83bf153c269845b20c6057401b805923fa4094b4787a70f36025c12b81df043a320c7468e7302f60bca0efce5f1dc252ec75d41139e5e3bfc0ae805901be044c3cc8f210a9e04cca6a4113806e1b4404b40df845a480c8ff40d9a07a1e647b283dd00d600dc06c811301be12240ef81e51e6a3c1479891fd0c2e391c73d41e587ba01ac81e87991eca036408981df077209bc3d08805006e07948fe9265031e3cac0ae821d04e639fc1da827084e708747598e7f04a6136413888c506c1037e06c903d0f323d941ee806b01be077e0cf92651dfd037e0ef815d207a00dc08983b904e609bc1ee806b01b232243cc88191eca0794228805923fa4e8c2318e7506ba3acc06f827086bb087479541e586ba3c3a0efd03d01b21e647b283dd00d6077c289819f24ca2d7a0efc1130772036481e87991eca0f74035803703ca49940c791fd03bd079678783b716bd077e1ee806b207a1e7401b815d22e209cc1378c890f6a1e6440c8f65079a033c047808b08a201649d184631cea077c0f280bd01be0f04138cf3b12763b1206fc79d0f6a1e8440287d7056a0c8406f41df84e609c464480cf0116077c05e8eb3078341ac26f892683bf1dfc2ab81de82270ee4139827107ba01ac06c8c89207a1e7c3e6879d10221e6440c8f65079a057401b808b04b60f042288059044e47cc9d183d307c245c4965840f0ad215cc23181df08c2030c22283ff096220e441f883b10ba1fec42b860d02260eec3fa81d70dee13242a6867f209911161388c890116216422288690fea21742648eae88c71b4c49a4461ac363aca1e9c3c104b6089c1ee806b01b23c8424483c107ba01ac06c83d31e311116305860d25850f4e88c840f2c350f061ee806b01b23bfa1dcc0d9207a1e647b283dd00d63dac77f43b78c2e08747238e691d5a3c1206cd03d0f323d94812964b1b9a036412d825307723bf206cd03d0f323d9492f8dcd2c9640943d087e3076e0ee477e82770cea525c06c43b98c2e3a6c7238e52876f373481e87991eca592c81287a110f248c477e8e6716ea3be21ccc59d07a50b4612e8571293d077e3da878301b6077c08982d086e7151c262819f1d2e194494143619ea214ca1aec21d1e110d3600a8ee1069a3b8a1abc22f14c10d3662d8c571c610c561e78d0885db19e456e42a9807209842b78d71012d08ee26195551885085612b9192838b56fc1b341bf84d206244b38788834709bc5a9412d843200cc81787d324e903c60bf903f0936103c07840998cea43a41da944c80bf009c047809d01760264013801500be187469e8e4727c2188c7f294470ace096c04a87a110f21f8c09691531cee1114780412d9d423c545008f1a8133009c00a805f0c3a34f472393e11826130c22e808f013a578c05d854326561234216825b090a4d8463a405f804e023c04e80bb025a026401380151826023c30e8623008a511c215848d062a06fc24282ed093e)) (q (ReplayFast.packedGroup 6 0x27c6c18d811ab6217c0ef8ca5001a352426f90a703da01b46c241ed800e2fac5f38fe7203635fc9628d7280db001c2a580111b02027c6c1867303be32940068d4909be356c0438d6909ce34ec08f8161022201b40f68c33031e121420783ef003224a20efc45b000e021c6b4885f0022027c6c184571b0218245f58be709ce511c2468567090a36142a5939d147a21dc6a48fa309be496c46b90a7028e358c95a89a8810f001c0ef8d3b000e004404f8d8308ae360430482771cf2021c6b195211a91077e0038011013e360c6c08675000e004404f8d831b0218246c287151312355a04fc007004e3602008c011013e027405d800717d62f9c00a842b008a173a04fc09d09ce004400a8d51000e2fac5f3861120a610aca23848d262e077c02b84970e8a25f439c4011800e083c6bf8011013e103c2178fdb1949027e00381f51afa116c008827708e636142a183bd013e2dd46a4420f800e07d46be845b17d62f9c00884e70c2e217c2e6820f194a44c43d288990f5235a4127881b147e501c3238d7300b24d9c9bd420f8c2e001c0fa8d7d17d62f9c1078d69147e511a107c0070022085c1078d72842f001c0fa8d7d08b6185c22584251b1a50da107c6e51ab507d60038d85033e004422b822d10aa1ebcb2541998cf650f2008c0071b0500360cc800d08ae00440ccc4cb0c12115c422882d00121f1ca9340a3a7023a5c4204087810e0034008c011241502368528eb50d45021e0c9808d18bd021604a8f5d262901ae95880619fee259202cc41d00af012c182961e800f021c02b800707ba01ac02c861700c239d47238f211d52094c9df8799010a3bfc21284592c9e503c78c4085844e001a030c00707ba01ac02c80612c3a3c82030c00707ba01ac02c80570076087478c92e70f3e1f3403091fd1dfd018610e8f19013a102c7658193059a3cba02cc0070076015c02c80431b9a01849df87991eca497c12982f92bde02740428e711cce3f349ed408584ee115c003803b00ae01640218dcd00c24efc3cc8f650146013c43686172c96094c17c95ef07ba01ac04e83db1c8e3c4c78e8ef9085e54342058543110a3b12030c09d187a395430b83db1c8e3a840428ea280b3015c003805907ba01ac7218617013a373470f83851c8e38ac71e81631fa9015e1538043000e00ec1ee806b00de016402b8c89191e322c6468f2b29664ddc3d087990f3e1f5c3e68ea90aee4b2c3c2848506a23bfc030845906823d6c0fa8f7f041a083c10b82b30d723c9c20d84272602207c410810d11021fa41c782b90fe60ed40b18199039d0d4601d93770f323d94932818f07ba01ac3d08805191602748fe82271cea3c841ed93a12a42250c78c831b064a3b2a1a0c1d90bd2262c73a4057854e001c01d83dd00d6015c1a08361295a0be21a0c057190e320c02183dd00d6027422c9437084a12b46e68e731cd60f6c5868f1724c63c7a02bc27708ae00ec1ee806b04b6015c17c859b27360d82153c007007601641398e41183a30646f54057a3f24bfc456400780b2001c02b82d1288e123436482a70b0e0d047218c1b149238f21a0d08106820d36553842b15490d066478c8b2c4a3c82153c2d100b20a9c13942d1802a3b8a153c48d092e4204153805f06b90a9ea23848d0d920164a598f2b05a2320c6438f1f10a605949e38e730f3e3cb40c988f680af09dc003805900ae0a9c76e8e2f18b2317422d83411dbe10bc082961b0a863b9476d867b077a05946b2809f1d762e8472f4341abde3a42153c05908560a9c71e845b1e850a9e325887f23b60a9c7518c3d18825892153d3bf2bde1e648dc8efa80af016402b9447091a159cb378e411906321c78f849708b622d42168f252bde3a9a02bc05918ae316c770805704b64b349e382a684e7390c02f8e40800f144c02c80070682017c00a845d04e610ac2468611262e121499595b3069a306c84e8e3a869b42042a8434180b23b8c721848d21021214ad98f1884e70164770900f05a1001e13994b32c961eb444187e30f4e21cc3cd8277033e115402c93c705a219d4b379377262a433c7fd88ad1896196c2b380070d5e1d042a994471772315c45042d19c823b848408f1684e70164b2587a70f36067c3d5885106824f1c13982a700b2352c10d814b02c60b448ed8e2f1d763b6c5138e5e8683115402c82531d5608b41534273ac961eb43f187a70f3609cc33c867b0682094c755434180b209dc9e38297076a0a9c6a5814702960b448ed8c5918ba3aec4bb8e5e85a324cc78a42a79c4e3a448408ea084e7592c3d687e304ee067c22a928b053a094c131c3bd1d55097e5888471162908b6262854481b347d475040c3883a4c5a042d2af010a1e62045d0f9255d0166047905300b2033ca1b84250116005496f86f522b60d4498b84790a9e25f2045c0592736166c22c806114fa027406184e70116169c06c822d08ae40f43d0879911063d94b25827724be22b42e188e11e3d08b606c903d0f3e1f340ae8f21045a3cba06cc0c31ffe0162045c0c300b21094b0d825f01b240f43cc8f650f42220c43c83cd00b24e6c06184e702ba166ca1b808b1fda52a48b8848b090e09cc22b82a71d4a30fc61d8ea31d4e0d047d483030c1219c4a6f800b04c619541cc873f0e410a9e1538f1d2cb23c7a153d03d0f323d94b254273a07a) (q (ReplayFast.packedGroup 6 0x112c3038c8f1916290c8768713090a020c17982d0810715dca44926680a3005402f845501a604fc02880d902b605fc95b819f049e41543d387a90fa2203c817813301b60864afe803301e201cc0418ee2826704cc0adc13f002a017c0068f1902af59a4750413f82ae034c00680d9027e005402f9081026634620abc0d9017203640698513002a017c006809d1a2233fc68c81011e7a2e9a085cb57200e2d52069c10b01b20034003809d025602e4069801500be34648278f2e8217005402f800d1e32005402f800d0cea592c13b87ad0fc6433c761810b2cd2036a085c15301b2034c0068277021633820a9c0b901b1042e0608c6081bf26bc4d6864d1355036600a805f001a001c04e86591b05034e0068e3b002a017c0998e42802b005406c80d302a6110c48c845b01be02e40068007013a04ac68c8f211d963cbc5cd904f02b5005606f801502a602e406c80d302160034003809d0256346410c803321622bf410e8f2081bf054c06c815701a5005606c80d302a611bc23880df002a184415291b481bf0364006809d000e04ac2a781530172034c68c8f211e5e014482780df02b7233c7214157802a1174308932b0f71036606c8153001a04fe05c8d1081b3034c0a9800d027e005422e861118ea57c41a38f151dee036420a941c827f04fc085800d1e36086413b91310cf6327209fc00d1e31034e0a9800d000e02746418c871e2e04ac795801508ba04fc77e80d309ae3c9209fc00d1e2e054c04e800702563cac00a80b91a2e321c641841d2bc244e409f8e4081a7042c0a9800d013a001c78b812b1e56117405c8d17043200cc34980d30a9e134c0bb4153800e3604085800d000e027432c8d7b1b06005422e86111246395c6bf81531ac6055c98b840f083a10ac6b990191949055e0038d49001a02746bd85430a9e35f49ed8c7a82a7001c0068d7b013a1964b4a8d8282670034003809d0255046e68c8ecb1c86054c73a410b82163a9c0068ea11002036a085c0071ab63a9c085804902360d547518c4101b63a24316845d017218441da8e271cae33b461b904f1ced046e0068ea08217005406dc00d000e0274750812b1d5101b65568aaf0c9a2aaa013c11101b5004631580a30a6d0036008800d004e01b405c8d1880db0034008806d004e011c273810b1cea05c4063809b049e046c795866b23663b2c2608167076a309438e90690b323c8208dc01100da0034013810b2cca39d2085c00d0022009c6458c8f0326042c793811b1d961b2c790845b02661f147954133801a009c6458c8f0326042c793806d02363b2c3658f211d522dcc7f382d102b649c42a1813282370044335806c82170034008806d004e3aa410c80331916323c3498eff02160b440848f2b08ce19ac765410b801a3cfc013c01100da139c013940b02ae004422e80270c22112c26180152be201b4b3284e71c4658fc98b841d2c461cf408d810b02fa3be208dc01100da009ca0580b92cca139c08d417d804e1174308801100da005404e96651c464c5c20793db0f2e166c334826f237e1f7422584e72c7e57c420e96230e7a130ca05810b1d8a3a8caa483be804f001c013801100da02740be80b91e3e034c68b8547285a1eac3e6939303d905f600880b9000e009c0088015190601b402388e91e4a321c68b822f03be0fc48ef8f2d2bca30c4364913f10a6156c73984cb029e064c505896502fa1f2c4ce8ec920f6221a0efc051000e009c0088015190601b402388e91e4a3a9c207841d1f3a21bc77e89130f1901b60068011000e01b40ef8027002a07d41398d1715ce20bc53341f58022077c00a804908ba139c04e8611104a112c6b6936f0d8a444a0efc06d001a390c68c81df001a2b9c790805102223aa410c81f10f1e1e3430b87bf1eca391c21b8e7483bf01b40068d1900a2390c0888ea900223cac10c81f10f1e1e3403e87bf0fa2203c7b29453086e0b4473a8049122a3efa006c45703be132c0c9814f133a049c008925f12ca1e9c3df9155001a07d410786cb0e22043410b8c41187a389c751861704d21acc22d88d5147e1f1419b4217841e00440ef814f08ae132c0c9899d12ca497c3d387bf22aa00340fa87ad0fc609dc036812709ce0efc1488219179e2f447f0811a841f00440ef814f08ae132c0c9899d12ca497c3d387bf22aa003476681f5a8163912006c1df0996064c92f87a70f7e4554036800d0022390468b820f03db19ac76441df8022077c0fa8e551ce659a40f641f583be00440fa820f21063b24b348e88841f44c43d687e304ee39e47538219077d07d60ef8011210601b468b8e7919ed077e00881df03da192c008809d2cca0e1430b80b919ee391c42d8d1283db02e466f41df83be09dc32580112262311c10c87ad02221f8c1df81ed1cb2502c70f41ed813a59941c28e2a83bf004472a96650c2e02e47138e4719da2b9c75140a389ba1c1c225409f9c7e044468a4087a89e092c8b387890652440a036c0b90021017626287f68023004404f800717ce36046c18beb0c1201b46be80871afe077c6528ae700ba00340518d3b1ad235246b1832b1fcd077e003806d1afa13140088d81013e360c0ef8d69088e31246b941df800e01b46be8011013e360c7e28d80810f001c0368d7d098a004404f8d831b0210e46ad406d800e021c6b4845b0022) (ReplayFast.packedGroup 6 0x15fc2368ab9082608b423082b5071d026630b82690c8a190c03690830172192c35691e903ee006c19793c1200101b608480990c2e021c13488d50c8a159c04d940b01be01b433d83bd16120de45b3846f264e15fa04dc627084e086404d83b50731026e08484e704d21acc00d809b0312021c30b864511aa1b0c0f081d9004a159c04c8627006a59dc08581f3084d056e209862a82171f5c3e988150fc20f9414b848504de03b40fb836716ce2ada084c09904d2092c084810a8237151419b81b3032e2a4487e8a9a8217118c1da83c507a619ec584410984d2026430b864b043a0f143229531004a006c0f1809b0a0258cc10488d102b62c243268b068133185c134810904960cac1e288d10c8a185c08d867b043a1c4ca98801b0136141c085825101310cae2318251044d092e8ba80108213021c084940b0496150c23788d50afe159c2618aeb0771092e036810881bf147c742855280db502c30b82690172192c322832b2822092c1d187bb06de0e9c1b193cf050a0ba416b811d037a256c06f81c900d90cae30b82690c8a1cac392864b28164bec313801b03c2078c04d836f06f207dc14282e70d461734195867b12bd0cae28f85530bb60caa08dcecd04a209ca084c39904a2109a04cc11b1d89021e05c8217010e02e497d83d12be255241178099084e19e4134940b0c965384479838f0ae604221e8c61704d2021c023809b028e2b6ca0580cf0cb20ed432186450d6610e42b3871303b200cc10c825103e61f543e988030fc20d6c48b8296810f0f441b08269010e538422a8269010e5384a2784510c9630a427f8f8a810f012430b916525f616ec32583ff0836490c11684591852107480f936f273e1ee4935808687a302641b04007887208641e88373000e09442ee8004813357c416640018c120354213867504aa000431380330432026432a82290ca221c443a887710f620ac81787d31f461f94821800503e60a7c00581db07760ecc0398111039a043c2b7857d0fce077c3f9465986e619ac1e846558ace15dc7e083608ca3086401982550cea49ec114456f89ee13c49fe84330fce52f43f9403d807a0864088926d004d1156024936f08a1042e139864b03ea152439f810a81ab03542134001881e000206ac0d50b76038400840d581aa02e404786510022085c1b080490852576c9e291df07720e6424281ee81ab004405c82170cea15dc3048c6504aa08649fc8485059e21d443d800b205e1f4c3f281f1000a0a7c08680d505660ef44688b7f0a3d000632c80010caa10742158455045a09542b7812d2c51196616684290cab0d8488584268ca30f8407083da8c8f015401a86468c9f096404c4647876a42cc03b462b80aa252a000c6750b3e0004419881d0f0e1c7c21340018b3e19d402a8001017210b2000c0010016086c2b787d91871189e05c82168c470954a33460f8e2a152c33f895f14e60de45ce460da2e607d2305c99f14be01c451045e9ab622eea2f1c25b20b913b64c686191cad02beab784d9064e415c85284ed015e395a12ec25d0db907be15a815f007a094410c81110bba03740f787b700161e4c03945dd82221f543eb87b70f2a554400481f08bb7151c92881971a0d173e38980848a5314a49a84007800e3e9a2e1c00711f516c6003894c8b53001c4c045a3800e242a2cec0071185166600395cc8b1b001c5804579800e303a2b9c00717f515ae0038c0a8aaf001c6da4553800e36fa2a6c007198515160038db68a6f001c6fa451f800e36aa28ec0071b4d146e0038bf289af001c6d144cf800e365a263c0071b3513060038bf4896f001c6fb44b1800e377a257c0071b5d12b60038db0894f001c6de44a1800e32c2245c0071b65121e0038bf68903001c6d6447b800e36ea23bc0071b71118e0038dda88c3001c6cf4457800e2ff222ac007197111460038dee888b001c5ff4443800e32f221fc007196910e60038dc2886f001c6e0442d800e32ca213c0071b8d106e0038d9887ff001c5fc43e1800e34d21edc0071c110f4e0038e0c87a3001c6ce43c1800e36921dfc0071b510ee60038da0876f001c70143a9800e382a1ccc0071bb10e3e0038dd6870b001c6ee4373800e37521b0c0071bc50d760038dec86ab001c65b4353800e37c21a8c0071c1d0d1e0038cbe8683001c6f34337800e381a195c0071c210ca60038de0860b001c6f942f9800e37e2168c007195d0b360038dfe8577001c66042a7800e3852152c0071bd109de0038dd084e7001c6e9422d800e3712113c0071b91085e0038cba841f001c6f241f5800e372a0f6c0071785077e0038c04834b001c606419f800e301a0c9c007181105f60038c0282f3001c6004177857a438415d417196ba2d241ef8b4e82b756ac587415788d6241430e8fcf09a62f32028c67900a1054e39f84530a92213a09fc66f18a206941c840278062009a099c9f10ea627ba095c0072c36027406d8e050237192c1de873f0a922dda078c0071bf9036e003961b1bf9021612d808481b3001c47840d3800e380204ec67b0107001c702405f84b63ea2028c21b0b01005600880b71a2100460038dfa801b00442254007801a001c00a805f1e32054c0ab8d10800f0034003809d0256005402f80db002a017c06c805102fe05e40c180b90235014600a825500be0144790845b09a6)))) (q (q (ReplayFast.packedGroup 6 0x1e74817802f02ca0ca4234841700ee013c48680b1031e0efa0e1ce2705a238ba0a7c1c306520f540a783d087ab0ca427380b517c6088c05b80a50b760f4c1178d7317ce019c9d980590752047c0c38b8f13210f4e20e8d7287a3088c05a80b71f9601ec3c987cd2b3636120e1c329016a360c33c8d7317ce2f8c05281111a7601640a78d6903864ecc2cd889d1ab5070e27380b70b7608bc0e1426384c61a0433c8f2e84c74ac43d087e304de0a748288262838711c405a82230b7601bc2188ecf014a185c6148e47066240ec13c83d10316286c51089fb0cf2070c6c182851dc50f4630b85bb04ce593432292bb0e562e945d8836f15010cc623480ab0a6210342c985332822099c19843bf84460b445118e54874716ec23886ab0a7d053e194806d029e0e8a1d4ce470cbe24321d1c16502c2351c69c414f82ca01b40a78e951a910e1654084eb14d21af42ea8a2486ab11c42944329837e0d5422d83850652115c2228985288d0e161b09437096a16ec9cd869508b61094b498ebf28910d5600383e100760d5400383e1042e1144041854b1852102c2618b3307310dce2b88417000e0f8401783e3102e1e8c958435580de06fa1a7d1d3084d0cde9188426865f43e4862432d80763312195c25b2a0a412a17ac6bb0e610bce0888e4485a3105ca5c41f384320444018825302ba352c3d0879d0fae40bc3da8073007a002c24281f30577159c9bd429384ce25d2142d23721f243ea13dc5b70ccd09de22585cd09ba4442139c45f08921984051854084d7092c05a84a102920b42125d5691942052464f422788f212f4af38b1c842730d42c3858b1f722c742da869520760b8c4aa81b4841f305c68841fd9a4a305c68f41f59a2a346c68c86771a1107b64bc880915fe24ba0f5c73f1595078e22f8900837f001c05d4189a7da093c9a58c110f3a112440889370c81059e1ea82f32436051c2e7415f914e1cac0fe88368267117c5c9411d950e2d8c9e58b18823743e49814119822242b2085d41908a1042622f845b0a8e03c2080c4f5282a18d206fc3ab07ad02962348614813704cc4f9409995e62bbc3a98af080db02d4003c099017201b4308845d0896130c04d80a5106a395c06f8007087e3b1423183730a8e058492e834f108e104c1c285671efa0e3a06fc06d08ba184422580a509c2395c04c80cf16560124036845d0c22112c05284e109c64cac05c911326de318c922400780da117430880a51cae026c05c8099000e0cac221822704320ad42ee88db0009001e1da809902be01b430880a5106a02e4003842d03ea10e430681110a8e3fd2003c09b0172026406780df06aa236c00340df84a2026415a83b500da1174308844b014a13842718835265602e424481eb03de0aec0f683472016201a052c09b00da1174308844b0132033c0528867037d029604d80b90132033c05288d50ace470c06f842d090207d421b81110b41037e0d980cf01be057c15a89fd023e265c7a240df836610fc2578ec5043204440a4819707060bd41498a04814b026c0368099019e34fc0c4409b8202037c036826b1f1e159c96987250e56184448c845d265602e404c8111014a026c2e681091192402c2ad80870cd209bc929822707a6590c1ed807b077a1a043c84109890e3a140c9409b820202941ee80df01320444036826b1f1e159c96986111232117422584c3106e25742f593170a862bac04d410180da09ac969872b1f1e1174308844b265620d4ac393fb0ab620da052c06d04d64b4c3928f8f0c22246422e844b265602940c9820f147e440c08040a580da026406780a5104a0d82052c0df00da09ac96987250c22246422e844b0132440c052810180da09ac7c7804926de1b1206fc06d04d63e3c2b392d30e4a1c4c308891908ba112c261932b0172026422181ed02c21b041aa8049147e255481986c4814b12b42ed834081370cdc1e9896b0a89026604d806d08ba184404c88670c2a046426b409b8136026604c80f0813701b422e861509ce0294a0583b880db01b41db409980da0edc04c83b906c2184422e844b0a265994995862d2c7e397405c8e23262e1074b11804718c61c2436288de8133026404d845d0c22037c3ff84d681bf037c05c962b0885037e13485132cca502c95b8463076a01bc113832b0432046a04dc51300da0ea41df940b020205fc05c84b10366129c13b854d076a05340cb827a813301b404d83bf281612c40b380990172153204dc51301be026c1dc940b0a2659940d980b9193216c410940df82ce053c06f859d2cca131a06fc61108ba112c995826b28164b4c7c7851b099e2764361855b27f5026e01a85470c22117422584c50a260264135940b2bf6104c20b846115ca0f0204cc4c50a8e144c0368269077256b4b3281b3013212c42d18277032e094410940998c2e00d427383dd08ba21f47c795fb12ba104c7c68450810f105c166406d8c4e01b430b8e472cca026413480b9010e0f74aa4822f0c2e192c32186450d8635345d881d1065a45f414282e905ae04742e189c1137619344de40998c4e185c0368e472106599497d808704d2190c2c485830c8a470c389809901be086404d82510731037e1ff841b03ea33d4088822d0bb21e54426899904e5026e8419665156a026c1ff8573056a130204dd0832cca185c97d93fb19ea) (ReplayFast.packedGroup 6 0x1e8443c82291a320a042104095812a00de01b8cce812b000c89085672bb640fcaef80c104c6533c0288cdf029611c404a8f0d02ae1e8438981a328f5030601b845f0006077409c88f909b2429c0dc81a301820aec0648bc1177e327c89095df018e1ceca2c83251eee120a15dc0032afa5494a1f93bd178a0ce2064c45f1cae181c26c800303ba083c43d87a326ee0254016814702c6332c1cb936f07e603242878bcb235a0c92107c6310c66159c38983ed08e229b20dcc00300a23354ada8471207d030609c833f04b6000c09c8bc10182210a01bc03702720964a678ca4806f014401b8d16818350fc19c93bc806f117c00181dd00a204e406088f91cae181c131803702ba068c82288910e26159ca1f83ed04da04cc1e284292b6e06e20d1c6750cfe34ca060c2630112057494887a10f3221e47b081a303fa3cf4060800319ca113c11482bb19b907f600181dd1a5208a42b383ed19de10a41548d24818303047b080892932000c0ee8d29089e08a415d8d0a8347057422f887d0986337c85188b12335000e1318485068e33fc12c825b265e085c1a3800304b2098c196820f011207f49bb8799058a333c5e78bd11a32127424a844f0986068a162c1dd1a2607f468c826302ba0d1c196825926ee1e7c3e687a1109a1f8c67f84852596386c12d800307ea19d4a7c873f077a1524625829f0efa0b140eb434780a2345c1a381fd0c1234621a3c1fd1a32014468b821704c6096c1a3820f0926126424d8003079e117c5e78bd1199e05442054347841e124c24c849b0006098c04481fd03ba01441a38d2717aa2f5c6948cd108be096c85291b52522130c8d041a3a14a0bb2001cd0903ba344c1f180511a2e083c0d18cff08b21074b4984930932126c13181dd04b6085c8a595b903f6429472b800288171d7c66f41a3842e098c229848503ba0964304867504b647e499787a10f32103c44194712766452c66f859b2b7211e425e865705b20ba40d143ff82ca00521f1c1fd1a310f6e16d82eb045654620fec26303fa083c24d83e303ba0f6cab480950f323d8468983e599be494466743db91f2083a001c1dd2ad2337c04a87a10f321f5c7b08d132932494400780032026334a107c26307c6121410781dd1a2507f610b826307c612140ee8cff07ca0f6c9978ad3081e15b40fe93912a02305c68043e5890a098c67f845d07c64cbc2079009262d0f8e02894cf19e10f6e0ee80511a4e305c69043d58cfe487a1e8c1dd00a2349c5cf8d3083bb04e40ee8ca484373ee4a7341dd84b2096c0ee821b085233fc20794cd04b10d5e1148d18862b051400f90608437586c18a825883ef19fc82541dd83ba086c67f81f7250234420fbc1f704b10c560fb8d108437096468a867d0ada4a544468e1b0e26121490d8d1110c253ea0eec3d104b2077467f91f90f421e7443c881104b23454667856d1f5a447430388671a21077609c8d15042e0774033841d2766333c1d4961b02ba40c40c3835683bb345418a825903ba2bb466741dd99da1e843f1879904b219f41e8808910d6086c828800b2bda336496e826f087621bc0ee43d19a323b6412c43bf85ae0c3c1a443318e32095c19841eb972607aa1acc3c50316293a198c54b02ca3e9427943258e063e7a176c45f08950ace30b85cc85431844382426984ce50ba131c139194904ee6888d17027633da12cc0511a2d04ee09c8ca50666085c22f82590276112a12cc259007233b212cc16f0e3a096430390450cea187468c413b80a2085c224826304d204ec12480b504d909a6131844909ce33dc0288d1704b2085c22f80b1004202d41268ca5063633e49e393e50649098e67b80511a2e085c1408d1921d221dc7d182632702344a131c217089223bc68880511a2e04e465281f790c2346a09cc0b5042d014610b845f0c2e112c261813904ce01440368247049224ec6528ced00420c6c66f80390162063c129956926c6025a09cc21702720a0468c826f19ee01b4652816319da095c01c80970f421f8c9e1867b1a350146028821705023464137806d1a36329433d8ced077a55a412990e31a9501460368617042e117c72b8d11194a05947238d130a8e112c27084e3050234642618bd1179e33b401c916f0e260a841338cf700a234548058a28827333dc30b821708be112c6768139031e04ec0fb8269194a0ed40b18d4b0f3e1f340e982631cae391c68885471a25098e67b8617042e117c2258139027607dc1348ca50a66058c0c783b519da352c3cf87cd039e04343cc8f610036009484484c317a22f3c66f9155199e098c68994bf1a35098e30b845f112602942e6818b251d04e66768cf70c2e085c22f844b0162007c00b8021016a091c2998ca5049e0c6c38783b502c6352c3d08799100a3d841ac82b3056a333c09c8cdf21ae04bc16a93531a264714449818a8273085c22f844b0e76391c09c8d111a2603bc2428c16829f20241408267268e0bfc86a802121bd01de19484690446053c0b2802f25621e643ce879f1ec240bc3e6807700e6566c027800904c624340588e77031e4c3a03bc14f25621e843f18223065202dc05284690b7604441318077045e185caca8e4708960cc474c8e3718de3b5402cc22300b219e49db81cd00ae11c4176433180ce0cc481d40599dfe323c02c8f8880ef088c0a782632562)) (q (ReplayFast.packedGroup 6 0x109c06c839905960ad43178505025503662dd80e107c2094c82e88fd0aad0276a9f8426810b00fca238567076e0f742738085018e03641f080d3084e02740ae82532775021601f94470ace0edc1e0858b0836027428e8255000218241f08039252d017620a82cc807f0ee41b0804f00ba047c04283b70006044401f84e701e2031c1f0815d2ab2114404884590f323d84928855709b230a4069808317260c7439f839902f6268a063c00701aa034a042c05d0006044408f804f01e223e40d993db0aae13440a49251131e1f043da889f07c2060c1cc82fd084d0176027805d01e2021406980b907c2096c82e88f90aad0216078845d000e18441f08e5727b648542ab405d86c200fc027805d000e0f840ae807f03be0edc07880910f421e643cf87e3100a3d843e692510aae027404183bd28ba06840cd88fd084e16a41cc8b7d053e0ad4190405d80ba017e05c83e080bb013c1b0805d0b7601bc1e6808902ba48dc3d0879910f21f8c42681df02f20edc06980f1013a1824181923104b6021422987f511221abc2668569104e1f6c04183bd1896152439f829f044a1df202ec05d07c205741db80d300be0b3202ec0e1076d013e22d84d310fa0424027842b2c35013e1b084d3009e0f840ab805c809f013c001854f08b6041416683b9107a031c81e87a110f20f742698599076e30a42c684271262034a063c45b1126031a0abc45b10f9031e0ae91f1059a15b4069404f8a9e134c03781092c36103ca62878f0b860ee401d8075009e17641ee903d08a21e749f48811018e0b320a8d47122d904fe4f285c513d104ee1eb84ee82730a2456841378852586a098c6090655049e38d85750c69043e14483bb0f02014e08780528213017405d40c7884e15641b040c18a86042423940958e1a433202ec3b70002001c06940038006085a028c577252900de33f834a805b10a402583ee800704e46528003006e3442001c12719da0964016832d299e025c3d0887919fe00dc918823d03ba344c262802d065a33fc12c80950006096c04b87991ec2346430e82810a8e014466f832702e6031c86d88af16de006cab681a7027d0146140861d032e04bc7fc90710636043486d8249003654da016c259006e030400a8051024e346412d800300ba10a41f683ef0ace00b4916822880bb19d4304826f0112000c065813103ba33ac6778ea5079e11342cf805c8263182404481dd1a960aa43cc8d0d282e3492093c03707fd032e10d937a80a300dc06082590006014421483ef005a0ffc04887a110f2000c21483ed0ace096c1ab4051806e030400a8259012a000c028912107e60fb49bd83ff005a006c23880910f421e6443c8f610112096c30781fd07ca0c9c1268607282e343a028c0cb08be429c06081dd00a2049c9cb841d22962c7461884bc824f539c01b80c1002a059406582ed04b2025400181dd2c8e049c00b8130824f03040ee80cb05da591c09394e7006e00540b28259012a117c058818f026e00b41f58091045e569cb08879f04161af42a187cd0786074c1de8d2c826f539c00181dd02630fbc23881f50c1e3c8a093d4e701960bb4310845f018200dc0ee8051004202c43a881f503ca34a2065c0370182005404a845f000607740288449045e30c47e784e5064e093484480210036164c915859101624dbc1f78751026e11c40b2838503ea3492060c0950502187401b845f000607740288139018206ac117841d0cd2158c86a90db064e0d7c1b5953d141d03060ee80370aa2578a057c187141d0256028813b006f032c057803708be07740288139012a150c09988d1078a03040938ca9195632b465188430cea1cfc3bd4127818233fc028832d024e33ec6978d33173e19fc6828cdf0c0e395a093c8d100060144746934b0f4221e43f18127033234c2093c675045242dc14f829b07be2d2a060c1dd00a204e46538d271d8a34a4791832d0c1219d468240958196025400185090e26142c0a382631a3201440428d16812b136466f80cb015e00dc67f8095024e337c09c80c11949049e0ee8139194e3b147918d2902961c5c04240cb815e117c0288139050223e421040af88be0774057880901932bfc7ba88ae815f032401b8cff00060774057943f04d6337c06581571a25032e0ee81a31a5102be68c8713019207740288139015e329c6938cd102ba0212057c72d0262141c064803719fe049c66f93bd01962f440574127824e09ac0ab4131819200dc67f845f000604e40a881b90a224ae428587130e5a395c261933b02620aec1628cdf0496055a162c45f00064ae472b8051027234bc66b8ce50bc632aa15dd0d506da436a098c139164207740288ca71a4e33446718d2b02ba096c33f8131208a0c6c30490db1a5106e60ee8d1302f6337c0a3803719fe04e4064819702ae068c0dc8c9f24a23d843e4945d195906e6268819700a2227c66a8cc916da1e120d1c051027234bc65585e319ad055e1e680510272055c654843d193d055e268819700a2055c304889f19a9055e1e694912c190546064803719fe0f3400181dd00a204e45e08bd90cde2f6c5eb8bc50112182433a845304b64afc0a8817b178d0326131803719fe289c66f81dd1a2603065cf8d1a812b014409c83d1195100de0288d170182117c00180510272098ca678095006e44842b38cdf2612) (q (ReplayFast.packedGroup 6 0x3cc01f40498002011400c8e5d06c101160248045059a10440008007069e0f82022c04506c20064840809c808b01141b0809d00020064452845d0c224cac02483f5000e0f84a23842b091a1ce42c39317090a125c574874500ae013c0c9958f182d01161b08001000e0f8400c817d033e0044084848d090a109c12996250089012602e82cd08a2000402486111f1a46aa024c45100ba0b34a86804900021544495810880930174000800700d2114422c83b700920a94480950d0a9e2cb40d9835d068202ec33d873f286e08cc559404988b2000400380492a1a108c2a78a8901750126000800707c22404449804880d3017400080191cba5784182405d80fa017400c806906c1021e880955c80fb021c001807d08ba0004308805d1cae001c1f0855702960b44213408780fa11741ee805d08a21094b0d805e80bb01741db808706c2000400383e10022117400c8451084e02e40018043286e558c0b2837f03b23d7c43e40b9884e0dcc0004087800201f404381be813b06fc0004087869a000203ec3b700bb0174008845108b2192c2dd8001003204241948043179101a6af0845080bb000400384511026017202fc001000e0f841b080f101062404043405d8032000432585bb0bce000a023c25b27ad000602f80010032004406990812bb6000c166805d07c24f9c02393db036608bc33e82231531017600c805f00020044aed82cd09360174069405f80020044069836100be0f8403e8069059a19f42b6825b11f22b4c94a8557090a1c4c90d8083173e03c2034c07d00020044069836100be0f840348fef01e223e40418087973e155a03ec0d3076e00041b0805f07c247e43d08879066d01a61b080d3000202ec02fc011003205fc05c80c700060edc30d805f08a23d640439271084d017e89b842680930d441538b9f08f5011e00c80e10c360eda000c04907c2034c02f82cd084e006400083b70172000c22e819f02fa011c335861d10fa0e647c68451226e0d84b2b961504ee03c49ed917880bf01241f080d30b7619f405c80030446109c117825508ce2aec132839880bb0064025848d26de042c001404981a621840414045982e03c201fc29b053e07e413a83011ee500c64ad81bd038e07240e589a68033006400883b9007e000c024848d003200c4a2386c9094a11f423c86a10856116c239854306ca1a1c24280b907c20174974930d0f3e132c3e68fa309ee020c2ab871512ca034c0c79687274d00fe041806f077204440b0811f007e01bc018811f02c204440848019000e229c0228187133d01160378031023e0584088854b0212011400c8007114e59c41f0818713421dd408c405d82ca017a022c04500ba01a4024c08300920f841dc92e90f422014213816d077201241f0854b00ba0d840698293073101a68ed80d280bb020c024886107c1012605c80458176001c08f800307720584088803f810607540694031807e00c41b083b901e21224b0b83e101720122018c0f10032004401880450212111c25b805d07c2001c000853680bb1184084848d090a4042022c03102fa01740018451008a0064816405d80de017405d8019000e0c7a02ec03108a100fe00c8010806300c4242803f0093000c00c80110772170c3de90110aae0f8400380d317de420c1cc403f803200fc22e8031288e1b2462a84a4807f00c424283cf003200441db83b9007e034c00383e102d62eec00383e1084e212c3d18d4a807f00041f08089244e2492018c17d091a04241dc848d000600c402a844d0032004408f8547022200fc166805d00ea30cc024878f0f1a1e6c40c92b126f20f842e485c5222626dc7e989e08093123400180750f1e1e6c95883e108e2477a01fc19f091a000c21483ed0bb6155cb0a8c12803300fc00c845d0092578c214817d033e035445f83ec809f15ac0d286a2809301a42288049007e0274a2380030032017402a83b901aa466488983e080930ee40348451007e0064166809d288e01a40018049262e103c94d83e0809300fca238003009e0064024911318c60ee403e848508ba11141a984ed0f7a122a03ec031090a1174862878f00fa03640cf87bd09da155a06cc031090a11740d284ed284211da06ac45d02fa067c84e409d8032187400c845d00d2013c3714085845e0d12034c019007e01a400391ab227602ea034c03f083a013c00c845d00d2477c0424069813a005c03483f122ee44fc2d68404813b5a4c20384092b7216b44c64085803200fc7f280ba803300fc00c841d08b20edc273808507c2001c07080d523be1fc42bc841e810b00fc0278019088e273200cc08500060edc00c845124860ee200cc2cd010a000c1db801900aa02741dc80d902a20f840018031007e10a42e1804f01e2109c0698169020a0e620a8cd51007d041601f842707c210a408f80030b860edc30492cd02a21e742ab902f02f601cc041820d0ce6182a06cc4e7018d027627383b902ba031c1f04019810a047c00185c3076e00fc02784e708c200640ae83e1000e035429b4019845a0d4c2148003013a595c1f68fc1003212141f087bd04ba122c1c792ad02f63dd492b82f8813b08b42b3858b0a6e000430483e104c2224433982f8810b114401f804f091a5024a2380850b764e5c1dc83b7007e02142dd80e107c2057424684990856013c078809d01a6) (ReplayFast.packedGroup 6 0xf2c81d90df01963ee424283f103de012c69d4007800203c400080071d4a094c01c80f3016e3c7426994ab1ce2052c04b87a110f2038479281050452040a070c0f3021202de00080b7000e03cc001829102163c9c0708f25020a011a070c00102163c9c7528253007203cc22f89011ce2052c04b879910520384794410b80023a94129803901e6117c0858f25120239c40a580970f3e1f34a5f8f288217001c7528253007203cc04987991ec204147ad800f11f2526473841058ace417c59d40079d4a094c0798e3f020a3c9c0038f1d20ba2e42003c0011c7e0414793800701e5041600081051e4a19d43048ea504a600e4079845f190231fc04987a110f208a459d810b1ce2395c05c820e821700040798ea500720414792825301261e8463f8c8110f208a459d816720ba3c72082cea504a603cc0828e7120ba042610e8f1c820b00040f180f28207241479340f39e52000478a80111afe02dc00192b10f421f8c1de80f31e4e19ec9db8ea481e7000478a80111afe2184792854b016e000c01781651152130c11d833104ce3b1a078c0b51afd02f6000845f016e02d400180f1017a35cc6be8d5b00aa1054a70844d23ea360c3c682810c3a20648de83fa817b000405b8003016a03c4111845f01e602f473384152a72506428b8e751ce639640a78c12817b08bc0a580bc81e70004129825b04ae3a9c74c8e892aba54e40a78ea8817b000c0178223012e1e843cc879d0fae3d8481790c51df23a640cb905d242227ec71b80bd001e550c025922f01cd03c6000822f000635fc77d8f1d1ce23a94148805504a6052c0cb95a320ba27ec3cc879d1c7e029c7bb8f61205e012c50c92112bfa02f41fb893f143d0036000845f0a9e134c00640e188a61cfc2a4948681bb1b7c5478a8d1509036e30c827a81b30dd400040d785b2484a06ac00109be06a41d383151fb9034e5b580d3171a1d6c5c440d38eaa1d9c5c540c7948a284c06387710ed22d82063ca1316c61ddc5d940c1805e17a205dca39160502e624c82fa81073b440b18d8680ff16f42e889ec80d3322c5f38c7f2a7231aa027cd4912061eca022c001016e000c022807f1c7e088c26980b51a7600bc713804f1c6e3e0c8cb94191c8638bcb138e40809f0004713804500fe38fc05a8d3b2c36103c20e91d31c5d011600080b51a7602dc0018e3b02ca01142078e2720b2015471b841d0846070c71f4045800202e47178e3b016a34ec05b800325621e748178083294e38dc02780690ace061c251804502ca39141de8b81149902e60228e3b0092387c26580b9000202d469d80b700064ac43cf8fa302ca027472090d91c8902762c5822e808b02740248001013a020c05a8d3b016e38ec0b2811f1836307c2348e1f030e264405c8e2704a6283431d80448173000405a8d3b016e000c958879f1f460fb424292a90a86584204ec001010602d469d80b7000638ec958879d205e059471784a3294e38dc027818700d2285c1ef8a148107000405b80030432389a03fd61b000202d469d80b7000610a42118e2f1c6e465c713407d9dfa19f477d406987ba000400880b7000601f40348d6880fb00040088b8f016e000c03e8413081e2b54234807f255e45c48f187a11f62391471b87e30432094c1de847300ce0d547cd407f9a763a146a4407d80fa47c469d8fd91a9101f66b48e9119ce50ca034ce9119ce582202fc0011826578c2918808809300040088048809f00040d4903b09be0bb402e82430002137c5ad81a9028a3654027404990de015c26f8b5b03520c8c024404f90de013c02bc00109be0bb40d484690a8209cc1d390c0809f015c027805d8002019c1d493b2809f000426f81a9009d015e000805710de137c17680b7023e000cb08854300fa01747a680691e3638ec33d811113ad0176001854300fa128c02e805f29fd017600080030a8601f42348067080e149c02e4069800601f4251805f80064ac43cf8fa30f9a1e743da902f02ca047c02f80692b3642b48b884f709e2276c7228629099200f40a180dc80fb38bc76d819d1dc9017600084a326d6047c001886f08d2137c0d4906516b601741ef805f00d23c6478d80470cf6035c4f38615201501a68568489077a391202ec11f0006017402fc6170089017643789db13ba017478d867b1e3101760b292b1215a1e743cf8763205e1ed47d18f2f1c8a037401e87ef09ee19d44844057800221bc25180b7023e000c4a78d8312062fb44ed404f820601264939556808b000c08880b305e6240c4308e3a807f02dc00040198002153c23484d31fae0032008c0b50001001e269890480030124000809d008a00fc7f185430c22006472e800707c205f41b080f100763fbc453801127c2155c265916f0e2619042c185891191012604e8045000200fc7f1854308ba184499580191cba001c1f0817d06c201242ab88f90896004426184e109c62e64805871325450126000800707c200640228e5d06c22e7c041403f876e0274037804f002a00fc28980490002001c1f080830e7e19ec4c1839904ce109cad582531635013e01f8513008a0274217800100323974095846f00bd00fe022809d085e036c1db809d00de00540248045013a10bc00080c1000e0f8401d807f00de006406792af02ca1e843cf81df0106109c3f187cd0cf60ef412981d703a6))))) (q (q (q (ReplayFast.packedGroup 6 0x159c008890300660f546c2403380661f7c3f087d12835023602f8011003a162c6c0405f803a162c02f808d2bb63c5a046c05f003a162c753803f003a162c0598003005e159c10c825327b901fe3d094250f39017e01f8003003a159c82087a10f3e1f8c3e6807f2bc6150c02f808d05e638941de86d4811b58247138eab01170574a50408591ba5824750405f800210a401f807f07b6000c12d801d0b0a159c22f802d2bb63a8410c8f5b03b231d4140805e80ff00fc001801d0ace011c03f95db1e3101fe01f8003003a159c0238f892c123aa2034c2231b2101665c78a0e8093000420e914b005e00742b3867d01261e847d9887904de510c81d860707960bb200ec0010092001c05a801d288e000c04280591b0619e4034905f023e240c11789bc80d3000405a801d00b2360c0428049000e511c0018069120634ec04a924307a501a600080b5003a360c0248007288e000c02583f1083a23d202cc001010a0124003801d288e000c22f808d00fe022c02c83f107da012c71b8045044e0bda02cc001011601fca238003003a01240038085011a00bc05a840f083a01a46378eff1dee38dc9579121092e127c3d0879d090a42943f1902f01820bb403d8ef909ba08bc74c80592cb23bf2045c07f288e000c00e8049000e0214046802f019e044404a840f083a01ec0458ef6812b511c08f8049000e00741f6822f2bce26e44da82710b82492c4dd82f70b6501fea238003003a01240038085011a417c04a807f0cf202e203fc00120be0124003801d288e117c71b8c1b183e011420e93b326f6042c11782d905d24c6c2b08e5700fe4f7c52d40b9a88e02140248003022208bca23905f023e26f204ad447000600740248007010a023477f8e4303e63aa2046c02f082a441c7c1878f0f36506495782151e563c6447f8eca810b04fc024c00108520fb404a80490a065842024c00108520fb4b2b801708be01240588085288e02d4025801d172602540618499092603242428f6d0006036c156870d074a02e404692a105da395c76b84f906be56f47228e770f7a3c8a06dc533048a433413682e105ba55f40da40c985d60322061c6d72b320b4c06b80b91cad0256000808508521544b0840858002595c00b845f009202c4025842907da00740d681af026e579c0708355010a16e416f82d72b32359a024c001003a117c0558049012a4ec405195ca812b000422f842900920fb406180db012a13e4a8980848213438400040db88520fb400e8f4b0109032616d822b0c01030e000842907da012424c849308be452cadc81fa809301242a88095800210a4b0840498002595c025842907da0074a2380492c2200041e495cb016a061caf3845f010a3d2c8a58521249611e4225860526ce0b245c0838d0472090c19e40858bfe17ec18b959880ff000405c84ff05d9017e24b849f012a4ad200ec001010a578c00e845f00fe1bc416a805e80ff004404295e3288e000c06180c900fe3e3c127812a80ff000422f80db0e0601fc82f9699224101fe06181090192050ca238003023e0bcc03f40c3810a030a064c00102a2021400e845f000203242ef41518002036c00e86831011042e000841d26f645dc8a540db8002021406d841d2c21036e000810b010a578c00e845f018e051402f839d0742036c0d8414585ae0b8c1e3410980220214af1944700060fc4117804b023e042400382230289042e95e80852bc6511c001810b20be047c179814300fe08bc794814584e226d203fc01d1e46004404295e3288e000c207841d00f61e3c3c6879b1032001c03f859b0dc235e47888aed1c71050e04295e3027f511c148410b8002007422f811902162bfc06f84851f2202c208cc8090001042e00e8f230022511c0018f1b01823612084c0291206001ca0c85ca81e32de4003407f80fe27ac4f785bf13cd01fe03f813e810b03c404241038ba6001a078c01d0aa2000427c890480bf0f5c404401d80be000405a801d10de03c4025847107e103c6042941f0a9e511c078408588e20fb200ec86f288e000caf1801d22264484117811f107a061c5c78007008a088c0428991142e1aa4508401d8002038420e845f07d2007448f84d305c2571443680a70a71007600080b50039039e7c7861106ee190200ec001288e04245898f4f078a21bcaf180e107d2040c00e93cb06be0dc4073802521b50076000944710de578c081849f092e007400088e51e920a0404641098002511c43795e30206127ca0f845f0216093c7c780f90212031c129825b1d7104266c295e302120462085c109288e578c070841d090a000c085812b0233511c00180071af6152c1de81188217000c085812b820a001a085c02f10de042c0b292af0f3e3e8c095854b077a21841ac8a4f149639ca095c02f099625ec27a87710eda439c003410b90de4f84085411984462b02085d5a30f3a40bc00390f31ded0426a2395e3045d041678091951b09040ea0f801101e32e3c0c38085810a001a070d6110001032e86a8000816f283451680711325025e01c806f0b76088c008822f00de0ed455f841d023e26cc481811104ae145c71b40398002105420783b50446004422f8039042a095c3d0879f0fc61f34af6829704de11cc2a190bf031e40ec78040398002105420b840f0b76117c6b48d7300ce539c8a58d5b2aba) (ReplayFast.packedGroup 6 0x11c4042807b0f2a1f8c3c78873003a159c6ad8d731b02015412a867d00f218dc1108046810b356c6b98d8123ea095433e879515ba1f8ca41404b807e004c02e8053045e023402583a308e5012e01f8013001e004402480032a9208bc00e855b1fd644fcadf83ef136a012c481405d8022004c01f80032a9208bc007801d083a05e402e855b245644fc90d95df171e061c08f89031321017e0b3817900ce185caae81bb0796067a024c0031afe10546b94047803a0f741f3847115b22b7424890050269003e009800f007e0a42016c01d011a0124042400f80a6003c01f801d011a017c023808707ce1b242498089023e000c04e8587005a0444ac18c1f112900b62c38567136a105410e802d02fa3a4c6378894810f00fc02f800f000600742b3808d013e161c2c7809718560294016d3df005a310461e8086805b00bc129802c814b0444ac18c1f010d025e01f801d013a047c00183c5014a025cb3540a591a20f144d9409f80be011c044407d802600740468c31097612f4033841d02f20ba408380b10ab602e42da405f80be003c81f840f007e000c017801d011a01f4086807b0f1e1e543cd87e3042a4ddc091957b010a3b24753952504a6352caf6814b1d05021624d85870b1e029203ec05f001e126c81f801d011a49f403e85870b1e021404f80a5a20246b444a409f8dae1b643c584710bbe3252042d03f0e5e11c4786407d801e49f4025849b2072004c01f903f081e5784001801d00fa06045bf80e90582009406285910d2215740bb407d80fa052cb4e407d9d1a03dc02a807d0b023b0202fc00f0093007404695e100be112c2ae80490936004c618922b243612ea02fc4d31279012624d903f003a023445c84710a11003e00e808d0092161c2c7805f02c210740bc8167001e012caef816d092e4ad48e48ebf0e1a06ec9b980da801f003c00e803f0006159c042400f801e00fc001805302ca017c00e8049013a023c0468c3d013e389408f8991030e26f405086791d51027e00e8c3d02c2161c01f80032bbe406c24280a501823a8a007c03f0006017c20e816702f20584024801d0ace02341298bdd2c123d6c00781d9013e012caef816d0806125c75f409f82c200742c78587007e000c0179583008a185c9b28cf51c3d017e0098007007e000c017809f218a1e3c3cd92af1d4200fc001802f013e43143c7879b042a4abc3ca87e3294a017c025801d0092163c2c3801304a6352caf6814712da04042898ec3017a31e42f04101811a0544aae814f1e71027e77b803f000600bc04792af0f421f8c74c82532bda041202fc01d009200fc001856700be027c71b803f000600742b38bdd1d31027e01790c5294a1e3c3cd92af042a027c5ee8eaf00fe3a2a04fce491c5a01fe0a78e3480bf007401f8003005e023c00985670df63a941298d4b013e01fa024c05f0092022601f8003003a159c01496091d4d017e00980070096012401f8003003a017c0338161083a4a1caef816d090a4ad478b80c116e63c7a02fc02f1e2e3bf419792ae809300fc001808f04b600cc02980490209014e0098006808f011c01f800304b650640248e36808f00fc00190410f3a40bc12d802f002600742b3811117ba01cc02a8ea500923a62019d0411f5e0f52016c07f1a95004e02f8033003a162c029803f0006017c019801d0b16159c0469609008e00fc001801d0ace017c01996090222045410c8253005e4abc3d087d7000a1e740968013086a10cc3cf8fa310f2059421485bb07ba023408081270e3a0ae423987ed0a86208c9b08419090a113401680448027017c019801d0b16004c029cea710c23aaa009c03300be00742c5803f0006159c04696090026011e6438c8300523f9c016885f090a030478f4013807e000c00e856700be00ccb04811104a600bc95787a110f2011c009843b0986132c26286351c6a05ac022871d1d963f2473a40138066017c129801d0ace00fc00182191eb6004cb048111005e4abc3cf8fa30f421f8c3cc816501121fd40298045005a121427884f5039a450a022c0451c790006099800083870bb400041bf91de00020a7c14f000106f615d80008377084c00040a5814a00020dcc1ed000105de0bb800083673e5400041b1846e00020d7cf57000106b6a3480008357436c00041a9850600020d3c565000106964bc800083470b0c00041a1872200020cfd0df00010676b3c80008337425c000419396b600020bfd299000105f6ac9800082f34ecc000416d855e00020b5d509000105a6910800082cf452c0004161986a00020abcecf00010546611800082873114000413fa076000209bd061000104ae9c8800082174ee400040db915e0002058c0b1000102a6054800080cb0194000406380c60002064c46b0001030e13c800081730a0400040b584fa000202dc05b000102ce0d48000815b06bc00040a7814e0002055c0ab00010256056800081271194000408d88be0002033c0670001014e019805f04a600742b3803f000608647ad81db2c12044408a802f255e1e843eb8005288a1e7481780530f3e3e8c3f18165182e4e04a1584850afa189401687e7276e30740dd405f8066004400e858b007e000c2b3805f0432360412a94671b09017e0088d5a8067004402f8d5b00be004401995db1af500ce046805f007e000c10c8255003a)) (q (ReplayFast.packedGroup 6 0x17ac34b87490be61a742d38641037e02340e18e5711660f1425d85010022177c7918ecd0242058c0a68d52824314540558a0e81f703ec08a40c180da0012042c6172822093413381b0800703040c98013002202140028c2d0296000c00382d11879000e00180e1002200140428013084631ac8cb8c3c8183000c169869b0d1e0b743a686ed078e177c648400380260b4c16e80c1078e1a3c376854f05c20aac158808d113632441de813b0a0e140c00189cb183503060088013025a04842a1808518ea0014060815918fa064c616412181c204b40088121028e103c00288a3010904b600980110242051c097812d0846021461e800505a2001a096c0e1001e0044009812f05a60b7c09682e111360ac451582ab01da041c00b81210d1e1a84156808d08e2059c0bc95b901fa14840588e5b03861bb432f958d298d04be0428c3d18d6465c002412d97a60212090c2b105560b84169800f1456000c008801318360b4c17082b1055628ac0018121010a2f4c002815d2b06266a001c0eb01de226c001412b8cfe43da093c70305e9048e20a8ed4823f2cc44458b6081ff03fc08ac319113503ce0798b40821f17b402140b38be202ca07bcabd01ee04e45a140f785160a3455f40f396d21de43b68b468167080c18b810c80df274c0388ac8809f11c42ef40418622226a005c0b3028100166ad801300de00fc6c08255001e35a42bb8041009e35ec5f48be50432056c6b9802d1b0608a433a82cf18ca193c43a887b0016076c81787d30fca07c40028299053e15f41c987e9021d01be01f8d81001e35a40278013009649c201fc04f007e35ea027c08d01e601bc6c08801009e06e2037c00f1ad201bc00980f316da03da027c0131ab60864079806f001e35a45f381a7034a4c5c3978801000e352435892d31afa15c4027824f0a220e0c0c08d3a81e7003c6b480131b060454003841701e6356c88591751b0104560798d830026003c6b4808d17d6361445d8d811ab60864918825528820f5207bd2711ab503ce6c28d63076a360c009806f001e35a4046867b078a356c10c825101ee0a7c6b987df10e638a46c0950d043a010c0f58d7c80df36141de854f1afa003c6b4808d002611c403783d701be2bfc1d0813f1ae6104c85b8aa10cfe065c6c089011a9101be08c854f1afa36146c180010cf61cfc0378013120604544f9406f9b0a153c6be8d830e7e19ec00083bd001e35a40468be7002611c40cc8b1f078a2c4c20b84130302001c6b9806f02f2059c5ca85a7097a0f7c346847f175a165c45c80f280df36146c1867b011a13e42258607090a003c6b4804f1b0221946ad404f98e202345f38beb1a92013c27c854f089638d46c28d7d1282360c0a98d3a809f54340098007090a2f9c5f5804f1282070c27e950d0026001c111800f1ad2105c32086451ab6159c52e404f801e35a420b8d491a760524027404d80de013208ac06f023d04360378230820f01bc115404380de08ba001c0430005016e02d8002820b19d4098410188822f3207bc4130c8d03ce0338f3681ab50ec1a44019801e0062067c15f1c69032e18983be818b0524849408181020712049c093163902f606a9006814b13f40db40a381925a9a050c0650415027e0648664813b116c29e409788b6028a044c0b92191021e0338093081902160078c5880fb003c7714079828a2c4c085407781960d7c0d5403f8c2e070c00884e7007e003c0468077081e3f7c0b38f6308e501de00780111ad200fc0018d5b043249c46c080771ae63e14315878f0ace41ec03c854b1b0901e630b82691452070c6b18713098641ca03bc011001e35a46ad803f000649c46c0808d00ce01dc204816700f201eea868f63185101e66b48d5b000649c46c08219000e08bc2b88acd24ee3534af4407787ea00440078d691ab600fc00192711b02086421180070ae249dc12782510c2e30a46b186450c86053c395859506f601dcb1f405f8022573a02ec0291206096c4468ce680a72ef4055893a8097105c07940498c2e5a6a023cf610d6a11341c5812f07f2155437e848e805b108c095401d8c2e070a009c03f0005003e0088013007e000caa4800f011a014c025805d009200b403d87950f1a1f8c40c804700be00746ad8d7d1b020954226867d053201e49bc401d80be011c01f8013001e004402e804900065524016807b0f2a1e1c3f18053003a159c0468d591aee095433e82990bca01e6137861d2379017e01f800f00220174001805f00a5011e02e8053002200fc001800f008e017e6ad8d7329c2360a023c01d0b0e00fc009800f0022017402480032a9200b403d878d1052012c04686112c461cf471a932d0b1e161c5f38d731afa0284880844d1a92079ca43402d80ba012c0298011007e000c0078013003a02344818d5b17ce2fac6b98d7d23ea5384226878d1b0620a40238587005a0284308962303ce340c6a44047807e000c029805d0022003c088801300923604023867d1f25017620e8167009601f4025841d003a023402f404b8022003c00e808d009601740b0841d02ce12d45f38ebe80bb012c0298011007e000c007801d1ab62f9c5f58d7329c25a1c6c1404b80a60044009803f00065524117800f00ba012c238808500f2047c4de867d1b0101e60678047807e004c00780110092000caa4822f00a6) (q (ReplayFast.packedGroup 6 0x402e85d903ae073c2a4818f01023c7c77e93b1005a04fc04b95ca810300bc0098019028e004400292370f3e1f34468805d03ae15243ce902f0bb21e843f180011d1a00d433f81af1d82020477c405d8026000400880051d1a02a40198071043201742a180851d4600440028013005e00d40df84d30c3a041475440a98032004c042802f028e004400292370f421f8c46880011e3e06fc30e8f2b0cf64edc753405d80260214008800500023a341e288d100ba3c7c2a7826d160902160008011000a3a341e2802f0032004c5cf854900ba00a40ba8e7280bb00cc038867f02562e0a01bc007006e2344009802f0002105c07f94291d1a04c47964037802600bc00c8147001e00040c18181000e105c02e8285000900be007802f002235a2017c00f00023b84009802f0032003c12d90410f321e747b087b5006e06040bd8e5f1c5e4944a108edd090a06fc90d86070e2607dc7724037801e3aec00c803702ea397c772801320821e7c3e6802f001e52fc33f8edd0103341430381be80d3096c0944037801e38bc0468019011e061472b8607001e3aec01b8ee4808f0444022402385e617647804019803203fc0098001004601a421180472962011c0008ea6808f008c23880ff0032103c00980690846096c99784850a16136487690670f3220648e7878509ce3a6472a8ea318760154aac814b008d01a6011840f01fe0064009800100d252a48e74069810a03fa011c02301c100ae2d381788047000c04680130a9e024401580810152037c0b380231cae035c0348319069102a60158081001e00047dd812501e100ae046854f01220064008800f002600040158125008602a40d6804d0a1a03c2054c01300860004007812500725524a548acc805702342a7809101fe00640088003001e004c05b80230896395c45984f901ae01a416c82db05aa0c3406580eb009a033406c813b0dce0c5c99d802b0152283c07b84131c3903667b88eab05e650ca048c091023101a608380690691035e17482eb05ae0b8c06180d88047000c007808d0002112430e861f00460bac16b951101d1008e30f861d0006003c046800101ae0b6c011831701d32dec8a89023064a54ba011c5b901aa008a06bc61d0892004c0839511069102de2a780110006003c009800100ce05840b381790b563fb406b80b70c4203a4015804d101654bc0758733057e4fda074c00102420904a97813f0d3203f205bc0ff0002004435f826d0a9e059c7f6808d0026112c72b84d509f21e2425e801b05b203a40838e19016d035e0bc81670a9e0044007808d00260404026840301ae112c45984d5079612f409f8b13047e08d41c440d782ce05e42d581210a9e3fb49de85a702c2000c007801300020904a97813f0e4e1cb406b9023020e5452090c54f09f24dcc0e18241027d04060b08003011a040440584f9089504060bc85a70b56003c009800116fe0af416081070b2e545207fc0110009037e0078013000202047a080ff2a99024657f8f7501b500660088005001e006430e88f9037e037c0a580911cc5037e045801911f218740df80df077a003c0008a530cfe3b8206fc3c5162601dc5d58021033d006600180df0616006206fc00f1dba02460458013005e0044007800101be0404820821501222ea491d8e648203022c3cf87cd020205740b1800f1cbe38bc5138eba820315241de800f002651740eb8e5f031e1cec67340df8296542ca5f408b801e3b92043ce4101163cb2042c001296501b61d7819a80d31bb408380d48073001c20b8122800345d410e8121020204bc0008039283e1bac35e8afa8073000400980e1081e0f14080806d001e04840638039044601a40c48ef0807300040708101001e004c358815702420f140638f23025e2344046803901622bfc0968897010e164c042403981be00e2096d3730796142201cc0ab026a04b2000c12f078a040409086f1000211c47668039002504be080808d02420b541eb812f08e2004c1e28a291f6e13bc76680398086552448d8039000d04be009808d05aa0f5c16c88d1078a040409086171452395c0da8fb7008613bc7919549025b2b045658519152904060908a29025a1b5c2c1812e8003023409d84ef075a0eac0008747027e184471a8101257904c634090e6824304c4394808d001e03841e28121026604b40278157115602c47288801150504ce09880e10006023436b93f30bde04ca090c13101c2000c3948141089204e431f81210dae59342f79480824304e431f814109a63c8c28084fd1d9a04c400983c501c20044001800f0e5204b435881612202477420085ad132a010c0908163000904e60a0844902620f14070800f0e52190c0a4812d027207420a4c5f52c9905060e1863d011a22e4a174139802650bc31c813909f6070a09cc729115650bc31c85670bbe00440968139000a001c0078a331dc904e639487230d4e2fc400e933b09b245a209ac201021904b609680e12c360f1430b8003034e000404688b3038613bc3208c95267d04ce09988e0825b11c4096413189f60072096c3c50006003c046812d081e00440998131018e2384633818917e104c609680030266069c098812d000604cc04682e711c104ce2c191dc82630f14391874b009e000c0468617192a43d2096c6db025a04be046800311c104b62d28613037e) (ReplayFast.packedGroup 6 0xc404684ef00aa015e01b808080ab004c2778031041a00cc00780c71dc200d671a92bd0a46043c4ec400b80160036009808d0062019c00684ef006a06a41eb8077018d00d65c981370101003605984ab02f1002e01883bd00160034255800100260ef400580490022003c0798b43025619ec3408d5d00690126009808d0062003418b8fd3257a010c08382e30bf202040548b42801b031c23890b7168e1d9c5a2400b801e004c018820d0022003401980550092002a019c25b00650036000800c80ab0004066400d9aea35aa005c001001600440c582c7001a23445278a570eda294a006c8d1000211c40058011058e062c007803114ae294c3b3875514aa296418b8fd32b3246bc7a98a4d06763aea005c00100161544006404185c6066a01bc2e305aa041a005c001001a00c4009801108e2002c43783a700ae13bc18b80b30dda05e434684bf05d2041a006c001001a068c00883d90015003600680310026031c01b85f901c100de18b86ef021a1a24171874c8063004c0008031006e13bc0208551011a003c238852300ee025c05b8e352b960b8c1a4803901ed010601880c7006f018402a806f008211c404e84db006200dc29d8013162612fc2119548808301bc0098b130062034c020808500ba0262042c031010a01c404387670eaa2bda043c03115e9021604289f90eb627d2042c7670eaa27da037c3a1011a015403783c480ef11c4293816680df01bc040406180c201241e2406180aa0f14030806f833e008403b406180021d3c008800f078a00c4030867f0cf63cec7798d931e6a2e7c0b280cb1d0205cc06e406180021d3c0188551005e28da02ec07101350156009800100620154030806f0132051423880d300ba1542035c16500d5017600084710022003c053818f0a4a0d540e180390cfe180c15080051e2e0174770406f80aa0184018806f00e211c4069406f80c2400c18880ab01360a2c4e289c70ea62722030c0950a5a2bfa02ad003062200c4030822300de02141cf8095010e1db43ab8769176a0bfc02a4087a0060c1c055808716520a2c5d94087878a0ccc1d88773167205547fe811c810b02ac0428b2705162e72042d003062201bc03880ab010a2c941458956810b1d9c51b87670d9e400c183831100de0bc41cf809501560f141998b3716460a8c14381f9162a4f2c1af8a8b167e03441eb839527fa14d43f380f5172d01be03789e313c21d9c4ef406f80de27d43b989f080df1db43b489ee80c30e7c0188085006d01560e1861d010100c6000808d0026004402a91af006200bc0378087015a02bc0a28b1306260184730804107361bb4acc80b1027e422434686a50d7a007c00b8021097616e4076824d048a07a42248029146a29e45358a71143629dc5208a6f14ca1bcc23a865310c502be018806f010e015400640ad806201bc08c80879eea036c970406f80620154046806f15fe0032037c313200500c602a806f00620034056808585fe38d40468080806301540088013011a0214043808100de187405c886f01b6067c0d08f5300420c64123836b0061021e02a806f00190216037808d05aa02d40d995990162007c00b80ae80df2c4c1898d4500c2400c376853b03662cd2006c0bb00190156000806f1f7611c404686f10dd23f0c7db855105ae0b5434580b7023201542da85c7000d01be00084710022004c04680851452154406b8061016e021c18c805500de1dbc3b193a8810f00040468551002211c40428a2901ae02dc08c85ff0006021c37682070186035406cc4b902cd035e17182d5016a02b40d986ed01620354010827e810b000435e9439011a1bb4523855105aa02dc02a808500dd02de040861d0a5501d60d482ff016101560068471002601bc05b8759170e044c4f9403580023c0c7758d8900aa556401a932f2696465c9d591cf0f321e7410886b5103240bc8cf937900ea0ff42268830819b3c0c2098eea8197393c79d8ef32c2e364a062c0130022003c340867b1d4a3bbc6c791971e1502be00082d505ca46bc08a86ed01da1a3425f800502fe388405740bb8ec202ea05bc9f1170a01c457840858ede0a543b18af880df11c40098085015227543aa806e81532d1c3aa8b48810b021485b408780c2004c001808d0dae066c07d8471002603dc1de89d500de1d54042c9d100e22b12040c3d7012e1d2a030c313078d01760b28061246d011e00081651c2d00de53a8ace805f0004b1e40298002051c08b402385b60b9c1e3400d801a02ec3b88765176d00665798add0eca12ca006c0bb16ca1d5c5b14001802600040018019028e00bc01a803700ba060c0c0817b000a48dc3ce902f0f6a00a47968c951c8a39dc011825b284241740168423090a3c8c006802b243612d43934029805e004c00c814700ba060c00292370f3e1f343ce87b5205e1e843f1817b03020ccc1de802904b600cc33f8219043e08440408111008e2e7c70f4081806a17640e781af1cce06440ca8c6d18d238dc06287f328421ae490b4029805e004c00c814700ba060c00292370f3e1f343ce902f030200dc0008029010e17642a4950e80bb004c017800100ba3cb40408f01226e3aaa040c05d0032051c01780370002004400292370f423cb443c802d1e5e48c4755405d805e004c00c81470022001491b879f0f9a1e7481788d1006e)))) (q (q (ReplayFast.packedGroup 6 0x1c0c39a86bb2002004c1e28223000a004c2dd8042800b2b0c56385d7157d000e00181190009000e00280b90002006c36c80170022000c00780050026032400580211c6a01d400f806300ca009496882d500320e040158186804b00043088f870e5638d4007804d0db2000c45384db0af614bc45b855b0b4a471c073804300650086000801b002e004400780050026002cae484a9004a00842fb803725a200a44b784710a5619742fd402980020dbc0a18186804300040028025001612a400795c9002e17f4010865d06ee545a012c017000a004c005804300420ddc1b18088803700040058031206a000c02b89510dfe1cc436380250952005c00280c90042006c005896f01d63da41b3806501610096005837907423dec0754021941e006e1c0836f0111006636c82ef020e0e845074017801e00140058e35014a0004002801b1c6a4cb4017800b0c7e1cac308836d06fa06340088003001e004c00b8021112e028c055802515ae2e3c06780432a921bec3408417003211c456840258002051c008800b280603ac1b39029009e18145bc8bae8043000471a81470192002c03a93f10cc6229c2bd8b8f29b2567a00bc001028e004400f8017014e04f4385401b8002002c017836d06fa051c0088003000a032481a8057037a02e408c80250042006c4a8807501de00a2017c0010022000c002800b006240d402b8089064e04641b48951005d00c603f8004805f00040a38b8f29b206f2015cf8f019e353441b4005800a004a011cbdf09860072002c001004600142a880e0800b002c01580310022008c2078471005e00d41de800500722d441bc837714e6011c12f4039843219ec754403588e2002c56e951d15c64fd43ad8ade803300640054023800200c4015800b08b6003c0118039006a572401f80410846049c30240418002015c16b845b001616e409385fc807f000401a8057001e002cae4802b0062008c01c82d70b6a002c9f98102806b00ac01880230006116c00587250e5609a431f88b90c72136c35188e70abe156c01a81790dd2038c0274035801609a431f802b0062008c39280030c72116c45c84db11ce3edc01a40238db61b5c0b08023009e180caa480c516e100e60058f81001600fc1b6818d0006116c018802b0082099c01c810900da05a405080a700ae0122020c03f0006116c01081e102d208d4058403f8002000c00780310056002c01f802100a2572401c805500ae01642fe805308b6010202cc01b004a082410281b305dd015e0008ef5001501567c0800a80a300fc00587250e56000c1598f96807f000c018802b001600fc5898039003a185c26d88c71fd200d402780d88073002c7c08b1308b6013c000800f0016532407c868b012600e40628ccc807f000c03c800100a200fc0058055221e0bd202ac001001e002c01f95c9006200ac02794c900a7013c0784051800200fc001845b006200ac00584490e020bd408580790212429c03280a10162012602485b306aa177a024c04f001e5324005403f8c2e002c39587250006116c2e688c70d463fa401a8067007e01068018e61016100fe0058fe9000600c402781790b5e042a01ac03100560314aa480011c8e0044005864315de1fac5798b710eba0de456e8a2107462eba018c00b0dfe0e9cae59089006100ce000800f06fa0e045078b8f014a03ba018c0010db2002c8038fdd05ba04dc0088017003e1bfcae58387017a00ac018837d070200cc81a895101de0162019c72b0c7a1734351403180163f741719007026e1b6417282dd05aa0084085402b801600ac8038fdd026e0b8c16a810700b500ae0198309062e08340098043006200d416d82d3009e002c392872b01c200ac0098041009200442dd803f0cf64ac419987a10fc60ef49db811e80933bfc0088005002601f408d94a68083000416d82d3009e002c392872b01c200ac008800f002601047578d8b1dda465c782402b800200ac0b396610d4501062dd83330cf603fc0208253077a047a020c67b001e01043d087e3243d010600095a32696051c0298d36806b0004008800f041a00d413780411aba012433d82990fbe1e6c43980511dd64d2c6c44051866a002a024c00100223574007800b0e263cd47578d8b1dda19fc02840418022004c02080490022003c4308d6f1ac215dc31140498026364c75b83bd2562094c6a14041802219ec02083bd053a1f7c3cd92b11b01010633d800b0e260ef4430829d0fbe21cc02f947c806b00040059035006200cc18b804f011a0b5c0098043006a177c07c868b0b72059c07e813e806b0004007800b2b92013c2fd40338026010c018810703fe080400082eb05c60b7c00782e9001600d4133836d206a572486686bb006500d6000800b05c60b7c00782e9033a524cae482f50067013c6b34031861e0514019400b80160514018830f0067041c009400d831e036a005c0ff002600341de800b0062083401992b10f421e743f1902f00aa529c01a80411e1e19ec74e829e808300d4009808d0062010402b84ee806b0154009800d077a002c018820d00ba012495e8611081e03840878035013d017600992b10f3a40bca5380331df90156009803100aa0834019800f1dc201060188fd3062e1b5c005801325621e843f1806b031e08341de8003011a19241278297020e09bc02040558026) (ReplayFast.packedGroup 4 0x3c6a005c0050016000cb0b8e448017000c0008e4b02ba00540018001246e1e743da902f1c963ac4088803d17ba0f7ca1940058116000e00188d1000203fc047800b00061cdc0468013078a1c0c7f88017000a00443d08805001a3b140b78257272a0c6c0358331031e130c0e18e5b0685003600280110f3e3e8c07f800b0e2652d2002c001002e002c001808d0026003c07f8713000a3af477382150f4221344cc80911dd9001600080171e26000400b800b0006023438187350d7640041e28b2f000a00640069007009e2dea006c017011a0242002c0010006002c07f8013000a023c3898ed10106095c10a87a10f3e201442687cd06b626644b9831b001a3cca00cc00101fe005c0058003011a1c0c39a86bb22c640041e2802d0846401c302817103320834769858104ae2c2c3ad8b4d01c9005e00080170a26004c07f800302a20064a9a95a30f421f8c9db8ea08033000407f80030a26054400b800b011a1cdc38187350d760f14047867b003238d4453818b14aa25bc3ad852314b100660008f18802f000400580030e6e004c07f87130a96008a008c0ff2562004a002c0010b76002c0018b2f011a004c11183c50e061a0480087350d760044002804f16b22b1453d8f47201a070471a806700e9004600188d0800b00040058003011a)) (q (ReplayFast.packedGroup 3 0x1a200dc009035d006600481d28007000c797401780120a6a00ac009053d00460018f008017000c75540018002000c008800f000a3c04005804b000e474c755400b8002108ca86800b02cd00460018005232e3aaa007c0031e59002600180010012003c468866b1b0a3b9478d8eab26061e843ce88791022004c8cb85591e02001c211802d02ce3cbc918807b1e59002e7b1801c801303fc009800500160034981879d0f6a40bc0b2803b07660ed41dd8045091204440048027051e49b2004c00326061e743da902f02ca00ec97e8489202a044401e802714fe002405f86b700e60adc10887e719261fca006c0010006) (q (ReplayFast.packedGroup 2 0xc3e5879b208203fa001c0010006096c07f4003801200b4003800d000203fc82081650f421f8c00a8017003601c4137813f031e006400090410f4221e40068003001e0012004c00901fd003e99784e92629001e00380010cea00b40014007800219f40034009800200240034001801e000406040098012) (ReplayFast.packedGroup 0 0x260014000801101fe465c00540018002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33179 : (runProg 6 (evenMask 217) (s33179,get4 s33179 0) p33179).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1081 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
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
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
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
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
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
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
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
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5926 := (m.poolC false [43] [24, 58] 0 1 (by decide))
  have Z5938 := (m.poolC false [51] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [24] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [58] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6141 := (m.poolC false [6, 43] [24] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 43] [58] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 43] [24] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 43] [58] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [58] 0 1 (by decide))
  have Z6217 := (m.poolC false [9, 51] [24] 0 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6265 := (m.poolC false [12, 43] [24] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 43] [24] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [24] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 43] [58] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6505 := (m.poolC false [29, 43] [24] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 43] [58] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6517 := (m.poolC false [29, 51] [24] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [24] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [58] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [24] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [58] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6629 := (m.poolC false [43, 45] [24] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6631 := (m.poolC false [43, 45] [58] 0 0 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6633 := (m.poolC false [43, 46] [24] 0 0 (by decide))
  have Z6634 := (m.poolC false [43, 46] [24] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6643 := (m.poolC false [43, 53] [58] 0 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 54] [24] 0 0 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6647 := (m.poolC false [43, 54] [58] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [24] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [58] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h8 h16 h24 h38 h44 h72 h80 h82 h85 h102 h104 h108 h120 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u88 := (R u24 Z1201 24)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s33179 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3596,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u91 Z967 91),Z5065,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1799,(R (R Z6141 u44 44) u108 108),Z1799,Z1799⟩,⟨Z2697,(R (R Z7155 u44 44) u108 108),Z2697,Z2697⟩⟩,⟨⟨(R u72 Z184 72),Z3823,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R u85 Z1190 85),(R Z5183 u120 120),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u121 Z2106 121),(R (R Z6640 u44 44) u108 108),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u24 Z2877 24),Z7395,(R u24 Z2877 24),(R u24 Z2877 24)⟩⟩,⟨⟨(R u91 Z550 91),Z4328,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1402 27),Z5443,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2365,Z6842,Z2365,Z2365⟩,⟨(R u121 Z3136 121),(R (R (R Z7781 u44 44) u108 108) u128 128),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z716,Z4704,Z716,Z716⟩,⟨Z1546,Z5782,Z1546,Z1546⟩,⟨Z2567,(R (R Z7019 u44 44) u108 108),Z2567,Z2567⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3653,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u24 Z1007 24),(R Z5084 u120 120),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1848,Z6217,Z1848,Z1848⟩,⟨(R u101 (R u85 Z2746 85) 101),Z7182,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨(R Z322 u8 8),Z3873,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1254,Z5258,Z1254,Z1254⟩,⟨(R Z2164 u108 108),Z6715,(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u121 Z2944 121),(R (R (R Z7546 u44 44) u82 82) u108 108),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4436,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R Z1473 u21 21),Z5550,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2409,Z6871,Z2409,Z2409⟩,⟨Z3181,(R (R Z7825 u44 44) u108 108),Z3181,Z3181⟩⟩,⟨⟨(R u16 Z734 16),Z4918,(R u16 Z734 16),(R u16 Z734 16)⟩,⟨(R u91 Z1586 91),Z5850,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2616,(R (R Z7046 u44 44) u108 108),Z2616,Z2616⟩,Z3378⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3742,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u85 Z1081 85),Z5120,(R u85 Z1081 85),(R u85 Z1081 85)⟩,⟨(R u101 Z1895 101),(R (R (R Z6376 u44 44) u82 82) u108 108),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R (R Z2800 u102 102) u120 120),(R (R Z7275 u44 44) u108 108),(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨(R u1 Z411 1),Z4116,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1352,Z5366,Z1352,Z1352⟩,⟨(R Z2221 u108 108),Z6744,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2976 121),(R (R Z7698 u44 44) u108 108),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z668 u69 69),Z4524,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1507,Z5710,Z1507,Z1507⟩,⟨Z2434,(R Z6918 u82 82),Z2434,Z2434⟩,Z3225⟩,⟨⟨(R u16 Z783 16),Z4951,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R (R Z1654 u88 88) u128 128),Z5956,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨Z2650,(R Z7084 u82 82),Z2650,Z2650⟩,Z3445⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3776,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1114,Z5154,Z1114,Z1114⟩,⟨(R u101 Z1995 101),Z6556,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2847,Z7356,Z2847,Z2847⟩⟩,⟨⟨Z485,(R Z4240 u120 120),Z485,Z485⟩,⟨(R u91 Z1385 91),Z5401,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u101 Z2320 101),Z6773,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3074,(R (R Z7751 u44 44) u108 108),Z3074,Z3074⟩⟩,⟨⟨(R u16 Z684 16),Z4612,(R u16 Z684 16),(R u16 Z684 16)⟩,⟨Z1529,(R Z5747 u120 120),Z1529,Z1529⟩,⟨(R u121 Z2525 121),(R Z6957 u82 82),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3272⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z5039,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R Z1734 u38 38),(R Z6046 u82 82),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2666,Z7128,Z2666,Z2666⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3613,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z982 91),Z5071,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1814,Z6146,Z1814,Z1814⟩,⟨(R u37 Z2703 37),Z7159,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3833,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u24 Z1206 24),(R Z5189 u120 120),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2135,(R (R Z6645 u44 44) u108 108),Z2135,Z2135⟩,⟨(R u121 Z2931 121),(R (R (R Z7515 u44 44) u82 82) u108 108),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u91 Z558 91),Z4364,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1422 91),(R Z5460 u120 120),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2376 u102 102),(R (R Z6849 u44 44) u108 108),(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨(R u121 Z3143 121),Z7789,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R Z720 u80 80),Z4724,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1550,Z5786,Z1550,Z1550⟩,⟨Z2578,Z7024,Z2578,Z2578⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3666,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1035,Z5090,Z1035,Z1035⟩,⟨(R u104 Z1856 104),Z6257,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2764,Z7238,Z2764,Z2764⟩⟩,⟨⟨(R u72 Z332 72),Z3879,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5276,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2168,Z6728,Z2168,Z2168⟩,⟨(R u57 Z2948 57),(R (R (R Z7550 u44 44) u82 82) u108 108),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z621,Z4460,Z621,Z621⟩,⟨(R u85 Z1482 85),Z5584,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2415,Z6876,Z2415,Z2415⟩,⟨Z3201,(R (R (R Z7829 u44 44) u108 108) u128 128),Z3201,Z3201⟩⟩,⟨⟨Z765,Z4930,Z765,Z765⟩,⟨(R u91 Z1596 91),Z5854,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2626,Z7051,Z2626,Z2626⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3747,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z5136,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u101 Z1901 101),(R (R Z6400 u82 82) u128 128),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R (R Z2805 u102 102) u120 120),Z7281,(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩⟩,⟨⟨(R u65 Z441 65),Z4152,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1357 u82 82),Z5371,(R Z1357 u82 82),(R Z1357 u82 82)⟩,⟨(R u37 Z2284 37),(R Z6750 u82 82),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z2980 121),(R (R Z7715 u44 44) u108 108),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u16 Z672 16),(R Z4540 u120 120),(R u16 Z672 16),(R u16 Z672 16)⟩,⟨Z1511,Z5716,Z1511,Z1511⟩,⟨(R u16 Z2445 16),(R (R Z6925 u44 44) u108 108),(R u16 Z2445 16),(R u16 Z2445 16)⟩,(R Z3258 u128 128)⟩,⟨⟨(R u16 Z790 16),Z4978,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),Z5985,(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨Z2654,(R Z7089 u82 82),Z2654,Z2654⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3786,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u85 Z1131 85),(R Z5161 u120 120),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u101 Z1999 101),(R (R Z6573 u44 44) u108 108),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R Z2855 u120 120),Z7368,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨Z507,Z4268,Z507,Z507⟩,⟨(R u91 Z1390 91),Z5405,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2341,(R Z6796 u82 82),Z2341,Z2341⟩,⟨(R (R Z3099 u108 108) u128 128),Z7755,(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩,⟨⟨Z688,Z4644,Z688,Z688⟩,⟨Z1533,Z5751,Z1533,Z1533⟩,⟨Z2547,(R (R Z6994 u44 44) u108 108),Z2547,Z2547⟩,Z3276⟩,⟨⟨Z896,Z5044,Z896,Z896⟩,⟨Z1753,(R (R Z6075 u44 44) u108 108),Z1753,Z1753⟩,⟨Z2675,Z7133,Z2675,Z2675⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3635,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u24 Z995 24),Z5075,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1821,(R Z6177 u82 82),Z1821,Z1821⟩,⟨(R u101 Z2729 101),(R Z7166 u128 128),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3854,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u24 Z1214 24),Z5193,(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨(R Z2143 u44 44),(R (R (R Z6650 u44 44) u108 108) u128 128),(R Z2143 u44 44),(R Z2143 u44 44)⟩,⟨(R u121 Z2936 121),(R (R (R Z7524 u44 44) u82 82) u108 108),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u16 Z576 16),Z4388,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u91 Z1426 91),(R Z5469 u120 120),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2381 u102 102),(R (R Z6863 u44 44) u108 108),(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨Z3155,(R Z7795 u128 128),Z3155,Z3155⟩⟩,⟨⟨(R u16 Z725 16),Z4905,(R u16 Z725 16),(R u16 Z725 16)⟩,⟨(R u27 Z1554 27),(R Z5803 u120 120),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2589 u82 82),(R Z7033 u128 128),(R Z2589 u82 82),(R Z2589 u82 82)⟩,Z3353⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3708,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1040 u88 88),Z5102,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R Z1868 u108 108),Z6274,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R Z2776 u38 38),Z7251,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R Z352 u69 69),Z3891,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5299 u120 120),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2193 u44 44),Z6732,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u57 Z2952 57),(R (R Z7556 u82 82) u128 128),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z643,Z4480,Z643,Z643⟩,⟨Z1496,(R Z5604 u120 120),Z1496,Z1496⟩,⟨Z2421,(R Z6882 u128 128),Z2421,Z2421⟩,⟨(R Z3205 u128 128),Z7835,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R Z771 u80 80),Z4937,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1606,(R Z5865 u120 120),Z1606,Z1606⟩,⟨Z2639,Z7058,Z2639,Z2639⟩,Z3412⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3754,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u24 Z1106 24),Z5142,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R u37 Z1971 37),Z6510,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2821,(R Z7291 u128 128),Z2821,Z2821⟩⟩,⟨⟨Z471,(R Z4176 u120 120),Z471,Z471⟩,⟨(R u27 Z1377 27),(R Z5378 u120 120),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u37 Z2291 37),Z6759,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7719,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z676,Z4568,Z676,Z676⟩,⟨Z1515,(R Z5734 u120 120),Z1515,Z1515⟩,⟨(R (R (R Z2484 u80 80) u108 108) u128 128),Z6929,(R (R (R Z2484 u80 80) u108 108) u128 128),(R (R (R Z2484 u80 80) u108 108) u128 128)⟩,Z3263⟩,⟨⟨(R u16 (R Z799 u8 8) 16),(R Z5008 u120 120),(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R Z6004 u44 44) u108 108),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2658,(R Z7093 u82 82),Z2658,Z2658⟩,Z3489⟩⟩,⟨⟨⟨Z161,Z3810,Z161,Z161⟩,⟨(R u24 Z1154 24),Z5173,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u104 (R u72 Z2055 72) 104),Z6585,(R u104 (R u72 Z2055 72) 104),(R u104 (R u72 Z2055 72) 104)⟩,⟨Z2860,(R (R Z7379 u44 44) u108 108),Z2860,Z2860⟩⟩,⟨⟨Z511,Z4288,Z511,Z511⟩,⟨Z1394,(R Z5413 u120 120),Z1394,Z1394⟩,⟨(R Z2351 u38 38),(R Z6803 u82 82),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R (R Z3103 u108 108) u128 128),(R Z7765 u128 128),(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩⟩,⟨⟨Z702,Z4668,Z702,Z702⟩,⟨Z1537,Z5772,Z1537,Z1537⟩,⟨Z2557,(R Z7000 u128 128),Z2557,Z2557⟩,Z3280⟩,⟨⟨Z905,(R Z5052 u120 120),Z905,Z905⟩,⟨(R Z1761 u102 102),(R Z6100 u128 128),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2682,Z7140,Z2682,Z2682⟩,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3642,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u24 Z1001 24),Z5080,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R (R Z1839 u40 40) u44 44),(R (R Z6205 u44 44) u108 108),(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R u101 Z2738 101),Z7177,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u72 Z287 72),Z3861,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u24 (R Z1224 u8 8) 24),(R Z5204 u120 120),(R u24 (R Z1224 u8 8) 24),(R u24 (R Z1224 u8 8) 24)⟩,⟨Z2160,(R Z6698 u128 128),Z2160,Z2160⟩,⟨(R u121 Z2940 121),(R (R (R Z7532 u44 44) u82 82) u108 108),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z593,Z4420,Z593,Z593⟩,⟨(R u91 Z1430 91),(R Z5504 u120 120),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2392,(R (R Z6867 u44 44) u108 108),Z2392,Z2392⟩,⟨Z3174,(R (R Z7821 u44 44) u108 108),Z3174,Z3174⟩⟩,⟨⟨(R u16 Z729 16),Z4910,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u27 Z1572 27),Z5841,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2593 u82 82),(R Z7039 u82 82),(R Z2593 u82 82),(R Z2593 u82 82)⟩,Z3372⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3718,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u85 Z1072 85),Z5115,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R u37 Z1883 37),(R Z6364 u82 82),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2784,(R Z7264 u128 128),Z2784,Z2784⟩⟩,⟨⟨(R u104 (R u72 Z392 72) 104),Z4080,(R u104 (R u72 Z392 72) 104),(R u104 (R u72 Z392 72) 104)⟩,⟨Z1330,Z5317,Z1330,Z1330⟩,⟨Z2214,Z6739,Z2214,Z2214⟩,⟨(R u57 Z2956 57),(R (R Z7565 u82 82) u128 128),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z654,Z4508,Z654,Z654⟩,⟨Z1503,(R Z5648 u120 120),Z1503,Z1503⟩,⟨Z2430,Z6908,Z2430,Z2430⟩,⟨Z3209,(R Z7842 u128 128),Z3209,Z3209⟩⟩,⟨⟨(R Z775 u80 80),Z4946,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u16 Z1622 16),Z5872,(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨Z2646,Z7063,Z2646,Z2646⟩,Z3420⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3763,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u24 Z1110 24),Z5147,(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨(R u104 (R u101 Z1985 101) 104),(R (R Z6542 u44 44) u108 108),(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,⟨Z2830,(R (R Z7346 u44 44) u108 108),Z2830,Z2830⟩⟩,⟨⟨Z480,Z4204,Z480,Z480⟩,⟨(R u91 Z1381 91),(R Z5386 u120 120),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2311 101),(R Z6763 u128 128),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7738,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z680,Z4584,Z680,Z680⟩,⟨Z1521,(R Z5739 u120 120),Z1521,Z1521⟩,⟨Z2511,(R Z6950 u82 82),Z2511,Z2511⟩,Z3268⟩,⟨⟨Z830,Z5020,Z830,Z830⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6020,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2662,(R (R Z7121 u44 44) u108 108),Z2662,Z2662⟩,Z3496⟩⟩,⟨⟨⟨Z165,Z3816,Z165,Z165⟩,⟨(R u85 Z1186 85),Z5177,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u121 Z2093 121),(R (R Z6632 u44 44) u108 108),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u24 Z2866 24),Z7384,(R u24 Z2866 24),(R u24 Z2866 24)⟩⟩,⟨⟨(R u91 Z541 91),Z4308,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u27 Z1398 27),Z5417,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2356,Z6833,Z2356,Z2356⟩,⟨(R u57 Z3112 57),(R (R Z7777 u44 44) u108 108),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z706,Z4688,Z706,Z706⟩,⟨Z1542,Z5776,Z1542,Z1542⟩,⟨Z2561,(R Z7008 u128 128),Z2561,Z2561⟩,Z3284⟩,⟨⟨(R u27 Z941 27),Z5056,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1787,(R Z6116 u82 82),Z1787,Z1787⟩,⟨Z2693,(R Z7144 u128 128),Z2693,Z2693⟩,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3602,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u91 Z971 91),Z5066,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1811,(R (R Z6142 u44 44) u108 108),Z1811,Z1811⟩,⟨(R Z2698 u120 120),(R (R Z7156 u44 44) u108 108),(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨(R u72 Z186 72),Z3824,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1194,Z5184,Z1194,Z1194⟩,⟨Z2112,(R (R Z6642 u44 44) u108 108),Z2112,Z2112⟩,⟨(R u57 Z2916 57),(R Z7396 u128 128),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u91 Z554 91),Z4348,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1403 27),Z5452,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2367,Z6844,Z2367,Z2367⟩,⟨(R u121 Z3137 121),Z7784,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z717,(R Z4712 u120 120),Z717,Z717⟩,⟨Z1547,(R Z5783 u120 120),Z1547,Z1547⟩,⟨Z2568,(R (R Z7020 u44 44) u108 108),Z2568,Z2568⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3656,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u24 Z1008 24),Z5085,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u104 Z1850 104),(R Z6237 u82 82),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2753,(R Z7187 u128 128),Z2753,Z2753⟩⟩,⟨⟨(R Z323 u8 8),Z3874,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5261,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2165 u108 108),Z6720,(R Z2165 u108 108),(R Z2165 u108 108)⟩,⟨(R u121 Z2945 121),(R (R (R Z7547 u44 44) u82 82) u108 108),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4444,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u85 Z1475 85),(R Z5568 u120 120),(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2411,(R Z6873 u128 128),Z2411,Z2411⟩,⟨Z3192,(R (R (R Z7826 u44 44) u108 108) u128 128),Z3192,Z3192⟩⟩,⟨⟨Z739,Z4920,Z739,Z739⟩,⟨(R u91 Z1590 91),Z5851,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2618,Z7047,Z2618,Z2618⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3743,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u85 Z1083 85),Z5122,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R u101 Z1896 101),(R Z6377 u82 82),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R (R Z2802 u102 102) u120 120),(R (R Z7276 u44 44) u108 108),(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩⟩,⟨⟨(R u1 Z415 1),Z4140,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1354 u82 82),Z5367,(R Z1354 u82 82),(R Z1354 u82 82)⟩,⟨Z2276,Z6746,Z2276,Z2276⟩,⟨(R u121 Z2977 121),(R (R Z7712 u44 44) u108 108),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z669 u69 69),Z4528,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1508,(R Z5713 u120 120),Z1508,Z1508⟩,⟨Z2435,Z6921,Z2435,Z2435⟩,Z3233⟩,⟨⟨(R u16 Z784 16),Z4957,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R (R Z1655 u80 80) u128 128),Z5958,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨Z2651,(R Z7085 u82 82),Z2651,Z2651⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3780,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1115,Z5156,Z1115,Z1115⟩,⟨(R u101 Z1996 101),Z6558,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2850,Z7357,Z2850,Z2850⟩⟩,⟨⟨Z497,Z4244,Z497,Z497⟩,⟨(R u91 Z1387 91),Z5402,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u101 Z2322 101),Z6774,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R Z3075 u44 44),(R (R Z7752 u44 44) u108 108),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨(R u16 Z685 16),Z4616,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1530,(R Z5748 u120 120),Z1530,Z1530⟩,⟨(R u121 Z2529 121),(R (R Z6985 u44 44) u108 108),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3273⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z5040,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R Z1735 u38 38),Z6068,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2667,(R (R Z7130 u44 44) u108 108),Z2667,Z2667⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3620,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z985,Z5072,Z985,Z985⟩,⟨Z1815,Z6150,Z1815,Z1815⟩,⟨(R u37 Z2706 37),Z7161,(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3835,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u24 Z1208 24),Z5190,(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z2137,(R (R Z6646 u44 44) u108 108),Z2137,Z2137⟩,⟨(R u121 Z2932 121),(R Z7516 u82 82),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z560,Z4372,Z560,Z560⟩,⟨(R u91 Z1423 91),Z5461,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2377 u102 102),Z6851,(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨(R u121 Z3144 121),Z7792,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R Z721 u80 80),Z4728,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1551,Z5787,Z1551,Z1551⟩,⟨Z2579,Z7025,Z2579,Z2579⟩,Z3341⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3668,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R (R Z1036 u82 82) u88 88),Z5091,(R (R Z1036 u82 82) u88 88),(R (R Z1036 u82 82) u88 88)⟩,⟨(R u104 Z1857 104),(R (R Z6265 u44 44) u108 108),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2766,(R (R Z7241 u44 44) u108 108),Z2766,Z2766⟩⟩,⟨⟨(R u72 Z334 72),Z3881,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5293,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2169 u108 108),Z6729,(R Z2169 u108 108),(R Z2169 u108 108)⟩,⟨(R u57 Z2949 57),(R (R (R (R Z7551 u44 44) u82 82) u108 108) u128 128),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z639,Z4464,Z639,Z639⟩,⟨Z1483,Z5587,Z1483,Z1483⟩,⟨Z2416,(R Z6877 u128 128),Z2416,Z2416⟩,⟨Z3202,(R (R Z7830 u44 44) u108 108),Z3202,Z3202⟩⟩,⟨⟨Z766,Z4932,Z766,Z766⟩,⟨(R u91 Z1597 91),(R Z5857 u120 120),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2630,(R Z7052 u128 128),Z2630,Z2630⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3749,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z5138,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u102 102),Z6497,(R (R u101 (R Z1904 u69 69) 101) u102 102),(R (R u101 (R Z1904 u69 69) 101) u102 102)⟩,⟨Z2806,(R Z7282 u128 128),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z450 65),Z4156,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1358 u82 82),Z5372,(R Z1358 u82 82),(R Z1358 u82 82)⟩,⟨(R u37 Z2285 37),Z6753,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2981 121),(R (R Z7716 u44 44) u108 108),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u16 Z673 16),Z4544,(R u16 Z673 16),(R u16 Z673 16)⟩,⟨Z1512,(R Z5721 u120 120),Z1512,Z1512⟩,⟨(R u16 Z2451 16),Z6926,(R u16 Z2451 16),(R u16 Z2451 16)⟩,(R Z3259 u128 128)⟩,⟨⟨(R u16 Z793 16),Z4980,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z1659,Z5988,Z1659,Z1659⟩,⟨Z2655,(R Z7090 u82 82),Z2655,Z2655⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3789,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1141,Z5165,Z1141,Z1141⟩,⟨(R u101 Z2000 101),(R (R Z6574 u44 44) u108 108),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R Z2856 u120 120),(R Z7369 u128 128),(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨Z508,Z4272,Z508,Z508⟩,⟨(R u91 Z1391 91),(R Z5408 u120 120),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2342,(R Z6797 u82 82),Z2342,Z2342⟩,⟨(R Z3100 u128 128),Z7756,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z689,Z4652,Z689,Z689⟩,⟨Z1534,Z5752,Z1534,Z1534⟩,⟨Z2551,Z6995,Z2551,Z2551⟩,Z3277⟩,⟨⟨Z898,(R Z5047 u120 120),Z898,Z898⟩,⟨Z1754,(R (R Z6076 u44 44) u108 108),Z1754,Z1754⟩,⟨Z2676,Z7134,Z2676,Z2676⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3637,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u24 Z996 24),Z5077,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1822,Z6190,Z1822,Z1822⟩,⟨(R u101 Z2732 101),Z7167,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3858,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u24 Z1216 24),Z5195,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2148,(R (R (R Z6651 u44 44) u108 108) u128 128),Z2148,Z2148⟩,⟨(R u121 Z2937 121),(R Z7525 u82 82),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u16 Z577 16),Z4400,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u91 Z1427 91),Z5472,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2382,(R (R Z6864 u44 44) u108 108),Z2382,Z2382⟩,⟨Z3158,(R (R Z7818 u44 44) u108 108),Z3158,Z3158⟩⟩,⟨⟨(R u16 Z726 16),Z4906,(R u16 Z726 16),(R u16 Z726 16)⟩,⟨(R u27 Z1558 27),Z5805,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2590 u82 82),Z7034,(R Z2590 u82 82),(R Z2590 u82 82)⟩,Z3355⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3713,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1041 u82 82) u88 88),Z5104,(R (R Z1041 u82 82) u88 88),(R (R Z1041 u82 82) u88 88)⟩,⟨(R u37 Z1879 37),Z6277,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R Z2777 u38 38),Z7254,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u72 Z380 72),Z4052,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1307,(R Z5309 u120 120),Z1307,Z1307⟩,⟨(R Z2194 u44 44),(R Z6734 u82 82),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u57 Z2953 57),(R Z7559 u82 82),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z644,Z4488,Z644,Z644⟩,⟨Z1500,Z5606,Z1500,Z1500⟩,⟨Z2424,(R Z6883 u128 128),Z2424,Z2424⟩,⟨(R Z3206 u128 128),Z7838,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R Z772 u80 80),Z4941,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u24 (R u16 Z1614 16) 24),(R Z5869 u120 120),(R u24 (R u16 Z1614 16) 24),(R u24 (R u16 Z1614 16) 24)⟩,⟨Z2641,Z7059,Z2641,Z2641⟩,Z3413⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3756,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u24 Z1107 24),(R Z5144 u120 120),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u37 Z1972 37),Z6513,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2824,(R Z7311 u82 82),Z2824,Z2824⟩⟩,⟨⟨Z472,Z4180,Z472,Z472⟩,⟨(R u91 Z1378 91),Z5379,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u101 Z2304 101),Z6760,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7721,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z677,Z4572,Z677,Z677⟩,⟨Z1516,Z5735,Z1516,Z1516⟩,⟨(R u57 Z2490 57),(R Z6931 u128 128),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3265⟩,⟨⟨(R u16 (R Z801 u8 8) 16),Z5010,(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6005,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2659,(R (R Z7094 u82 82) u128 128),Z2659,Z2659⟩,Z3491⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3811,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u24 Z1156 24),(R Z5174 u120 120),(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨(R (R u104 (R Z2058 u102 102) 104) u120 120),(R (R Z6629 u44 44) u108 108),(R (R u104 (R Z2058 u102 102) 104) u120 120),(R (R u104 (R Z2058 u102 102) 104) u120 120)⟩,⟨Z2861,(R (R Z7380 u44 44) u108 108),Z2861,Z2861⟩⟩,⟨⟨(R u27 Z518 27),Z4292,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1395 27),(R Z5414 u120 120),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2353 u38 38),(R (R Z6805 u82 82) u128 128),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u57 Z3106 57),Z7766,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z703,Z4672,Z703,Z703⟩,⟨Z1539,Z5773,Z1539,Z1539⟩,⟨Z2558,(R (R Z7002 u44 44) u108 108),Z2558,Z2558⟩,Z3281⟩,⟨⟨Z906,(R Z5053 u120 120),Z906,Z906⟩,⟨(R Z1763 u102 102),Z6102,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2683,Z7141,Z2683,Z2683⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3645,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u24 Z1002 24),Z5081,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R (R Z1843 u40 40) u44 44),(R (R Z6206 u44 44) u108 108),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u101 Z2740 101),Z7178,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),Z3862,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨(R u24 (R Z1225 u8 8) 24),Z5211,(R u24 (R Z1225 u8 8) 24),(R u24 (R Z1225 u8 8) 24)⟩,⟨Z2161,(R Z6700 u128 128),Z2161,Z2161⟩,⟨(R u121 Z2941 121),(R Z7534 u82 82),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z605,Z4424,Z605,Z605⟩,⟨Z1447,(R Z5505 u120 120),Z1447,Z1447⟩,⟨Z2401,(R (R (R Z6868 u44 44) u108 108) u128 128),Z2401,Z2401⟩,⟨Z3175,(R (R (R Z7822 u44 44) u108 108) u128 128),Z3175,Z3175⟩⟩,⟨⟨(R u16 Z731 16),Z4912,(R u16 Z731 16),(R u16 Z731 16)⟩,⟨(R u91 Z1580 91),(R Z5847 u120 120),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2594,Z7042,Z2594,Z2594⟩,Z3373⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3719,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u85 Z1073 85),Z5116,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u37 Z1885 37),(R (R (R Z6373 u44 44) u82 82) u108 108),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2786,(R (R Z7272 u44 44) u108 108),Z2786,Z2786⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z4084,(R (R (R u72 Z400 72) u80 80) u88 88),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨Z1331,(R Z5323 u120 120),Z1331,Z1331⟩,⟨(R Z2217 u108 108),(R (R Z6741 u44 44) u108 108),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2973 121),(R (R Z7690 u44 44) u108 108),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z660,Z4512,Z660,Z660⟩,⟨Z1504,Z5661,Z1504,Z1504⟩,⟨Z2431,(R (R Z6910 u44 44) u108 108),Z2431,Z2431⟩,⟨(R Z3210 u128 128),Z7846,(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨(R u16 Z778 16),Z4947,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u24 (R u16 Z1623 16) 24),(R (R Z5926 u44 44) u108 108),(R u24 (R u16 Z1623 16) 24),(R u24 (R u16 Z1623 16) 24)⟩,⟨Z2647,Z7064,Z2647,Z2647⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3765,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 Z1111 24),Z5151,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u104 (R u101 Z1986 101) 104),(R (R Z6543 u44 44) u108 108),(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨Z2831,Z7347,Z2831,Z2831⟩⟩,⟨⟨Z481,Z4212,Z481,Z481⟩,⟨(R u91 Z1382 91),Z5388,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u101 Z2313 101),Z6769,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7748 u44 44) u108 108),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z681,Z4588,Z681,Z681⟩,⟨Z1524,Z5740,Z1524,Z1524⟩,⟨(R u121 Z2516 121),(R (R (R Z6952 u44 44) u82 82) u108 108),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3269⟩,⟨⟨(R u1 Z833 1),(R Z5025 u120 120),(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6024,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2663,Z7122,Z2663,Z2663⟩,Z3512⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3817,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u85 Z1187 85),(R Z5179 u120 120),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u121 Z2096 121),(R (R Z6633 u44 44) u108 108),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u24 Z2868 24),Z7386,(R u24 Z2868 24),(R u24 Z2868 24)⟩⟩,⟨⟨(R u91 Z544 91),Z4312,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1399 27),Z5431,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2358,Z6837,Z2358,Z2358⟩,⟨(R u57 Z3118 57),(R (R Z7778 u44 44) u108 108),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z707,Z4692,Z707,Z707⟩,⟨Z1543,Z5778,Z1543,Z1543⟩,⟨Z2562,(R (R Z7016 u44 44) u108 108),Z2562,Z2562⟩,Z3288⟩,⟨⟨(R u27 Z945 27),Z5057,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1788,Z6128,Z1788,Z1788⟩,⟨(R Z2694 u120 120),(R (R Z7152 u44 44) u108 108),(R Z2694 u120 120),(R Z2694 u120 120)⟩,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3603,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u91 Z977 91),(R Z5069 u120 120),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1812,(R (R Z6143 u44 44) u108 108),Z1812,Z1812⟩,⟨(R Z2699 u120 120),(R (R (R Z7157 u44 44) u108 108) u128 128),(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨Z187,Z3825,Z187,Z187⟩,⟨(R Z1199 u88 88),(R Z5187 u120 120),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2117,(R (R Z6643 u44 44) u108 108),Z2117,Z2117⟩,⟨(R u57 Z2929 57),(R Z7512 u82 82),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u91 Z555 91),(R Z4356 u120 120),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1404 27),Z5457,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2368,Z6845,Z2368,Z2368⟩,⟨(R u121 Z3138 121),Z7785,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R Z718 u80 80),(R Z4716 u120 120),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1548,(R Z5784 u120 120),Z1548,Z1548⟩,⟨Z2570,(R (R (R Z7021 u44 44) u108 108) u128 128),Z2570,Z2570⟩,Z3322⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3661,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1013,Z5086,Z1013,Z1013⟩,⟨(R u104 Z1851 104),Z6250,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2755,(R Z7205 u82 82),Z2755,Z2755⟩⟩,⟨⟨(R Z324 u8 8),Z3875,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5264 u120 120),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2166 u108 108),(R (R Z6724 u44 44) u108 108),(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨Z2946,(R (R (R Z7548 u44 44) u82 82) u108 108),Z2946,Z2946⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4448,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨Z1476,Z5569,Z1476,Z1476⟩,⟨Z2412,Z6874,Z2412,Z2412⟩,⟨Z3193,(R (R Z7827 u44 44) u108 108),Z3193,Z3193⟩⟩,⟨⟨Z761,Z4921,Z761,Z761⟩,⟨(R u91 Z1591 91),Z5852,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2621,Z7049,Z2621,Z2621⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3745,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5125,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u101 Z1898 101),(R Z6381 u82 82),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R (R Z2803 u102 102) u120 120),(R (R (R Z7277 u44 44) u108 108) u128 128),(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩⟩,⟨⟨(R u65 Z434 65),Z4144,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1355 u82 82),(R Z5369 u120 120),(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨(R u37 Z2278 37),(R Z6747 u128 128),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2978 121),(R (R Z7713 u44 44) u108 108),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R Z670 u69 69),Z4532,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1509,Z5714,Z1509,Z1509⟩,⟨Z2438,Z6922,Z2438,Z2438⟩,Z3251⟩,⟨⟨(R u16 Z787 16),Z4976,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),Z5964,(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨Z2652,(R Z7086 u82 82),Z2652,Z2652⟩,Z3447⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3783,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u85 Z1129 85),Z5158,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u101 Z1997 101),(R Z6566 u128 128),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R Z2853 u120 120),Z7359,(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨Z501,Z4248,Z501,Z501⟩,⟨(R u91 Z1388 91),Z5403,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2325,Z6777,Z2325,Z2325⟩,⟨(R Z3076 u44 44),(R (R (R Z7753 u44 44) u108 108) u128 128),(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩,⟨⟨(R u16 Z686 16),Z4620,(R u16 Z686 16),(R u16 Z686 16)⟩,⟨Z1531,(R Z5749 u120 120),Z1531,Z1531⟩,⟨Z2537,Z6986,Z2537,Z2537⟩,Z3274⟩,⟨⟨Z892,Z5042,Z892,Z892⟩,⟨(R Z1737 u38 38),(R (R Z6073 u44 44) u108 108),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2670,Z7131,Z2670,Z2670⟩,Z3551⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3632,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z989,Z5073,Z989,Z989⟩,⟨Z1817,Z6152,Z1817,Z1817⟩,⟨(R u37 Z2708 37),(R Z7162 u128 128),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3839,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u24 Z1210 24),Z5191,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R Z2138 u44 44),(R (R Z6647 u44 44) u108 108),(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u121 Z2933 121),(R Z7519 u82 82),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z565,Z4380,Z565,Z565⟩,⟨(R u91 Z1424 91),Z5462,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2379 u102 102),Z6852,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨(R u121 Z3149 121),(R Z7793 u128 128),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R Z723 u80 80),Z4732,(R Z723 u80 80),(R Z723 u80 80)⟩,⟨Z1552,Z5788,Z1552,Z1552⟩,⟨Z2581,Z7028,Z2581,Z2581⟩,Z3351⟩⟩,⟨⟨⟨Z35,Z3670,Z35,Z35⟩,⟨(R (R Z1037 u82 82) u88 88),Z5092,(R (R Z1037 u82 82) u88 88),(R (R Z1037 u82 82) u88 88)⟩,⟨Z1860,(R (R Z6266 u44 44) u108 108),Z1860,Z1860⟩,⟨Z2771,Z7242,Z2771,Z2771⟩⟩,⟨⟨(R u72 Z335 72),Z3886,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5294 u120 120),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2170,(R Z6730 u128 128),Z2170,Z2170⟩,⟨(R u57 Z2950 57),(R Z7554 u82 82),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z640,Z4468,Z640,Z640⟩,⟨(R u85 Z1487 85),Z5596,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2418,(R Z6880 u128 128),Z2418,Z2418⟩,⟨Z3203,(R (R (R Z7831 u44 44) u108 108) u128 128),Z3203,Z3203⟩⟩,⟨⟨Z768,(R Z4933 u120 120),Z768,Z768⟩,⟨(R u91 Z1598 91),(R Z5859 u120 120),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2632,(R Z7054 u82 82),Z2632,Z2632⟩,Z3388⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3750,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z5139,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u37 Z1969 37),(R (R Z6505 u44 44) u108 108),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2811,(R Z7286 u128 128),Z2811,Z2811⟩⟩,⟨⟨Z455,Z4164,Z455,Z455⟩,⟨(R u27 Z1364 27),Z5376,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u37 Z2287 37),Z6754,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u121 Z2982 121),(R (R (R Z7717 u44 44) u108 108) u128 128),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u16 Z674 16),Z4548,(R u16 Z674 16),(R u16 Z674 16)⟩,⟨Z1513,Z5722,Z1513,Z1513⟩,⟨(R (R Z2456 u40 40) u44 44),Z6927,(R (R Z2456 u40 40) u44 44),(R (R Z2456 u40 40) u44 44)⟩,(R Z3260 u128 128)⟩,⟨⟨(R u16 Z796 16),Z5003,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z6001 u44 44) u108 108),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2656,(R Z7091 u82 82),Z2656,Z2656⟩,Z3472⟩⟩,⟨⟨⟨Z139,Z3799,Z139,Z139⟩,⟨(R (R Z1147 u82 82) u88 88),Z5171,(R (R Z1147 u82 82) u88 88),(R (R Z1147 u82 82) u88 88)⟩,⟨(R u104 (R u72 Z2044 72) 104),(R (R Z6575 u44 44) u108 108),(R u104 (R u72 Z2044 72) 104),(R u104 (R u72 Z2044 72) 104)⟩,⟨(R Z2857 u120 120),(R (R Z7377 u44 44) u108 108),(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨Z509,Z4276,Z509,Z509⟩,⟨(R u91 Z1392 91),Z5409,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2345,(R (R (R Z6799 u44 44) u82 82) u108 108),Z2345,Z2345⟩,⟨(R (R Z3101 u108 108) u128 128),Z7757,(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩,⟨⟨Z690,(R Z4660 u120 120),Z690,Z690⟩,⟨Z1535,Z5760,Z1535,Z1535⟩,⟨Z2553,Z6998,Z2553,Z2553⟩,Z3278⟩,⟨⟨Z901,Z5048,Z901,Z901⟩,⟨(R Z1759 u102 102),Z6090,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2677,(R Z7136 u128 128),Z2677,Z2677⟩,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3639,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z999,Z5078,Z999,Z999⟩,⟨Z1828,Z6194,Z1828,Z1828⟩,⟨(R u101 Z2734 101),(R Z7169 u128 128),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3859,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u24 Z1219 24),Z5197,(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z2150,(R (R (R Z6652 u44 44) u108 108) u128 128),Z2150,Z2150⟩,⟨(R u121 Z2938 121),(R Z7528 u82 82),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u16 Z582 16),(R Z4408 u120 120),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u91 Z1428 91),(R Z5490 u120 120),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2388,(R (R Z6865 u44 44) u108 108),Z2388,Z2388⟩,⟨Z3172,(R (R Z7819 u44 44) u108 108),Z3172,Z3172⟩⟩,⟨⟨(R u16 Z727 16),Z4907,(R u16 Z727 16),(R u16 Z727 16)⟩,⟨(R u27 Z1564 27),(R Z5813 u120 120),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2591 u82 82),(R Z7035 u128 128),(R Z2591 u82 82),(R Z2591 u82 82)⟩,Z3357⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3715,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u85 Z1069 85),Z5108,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R u37 Z1880 37),(R Z6357 u82 82),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R Z2778 u38 38),(R Z7256 u128 128),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u104 (R u72 Z383 72) 104),Z4060,(R u104 (R u72 Z383 72) 104),(R u104 (R u72 Z383 72) 104)⟩,⟨Z1324,Z5314,Z1324,Z1324⟩,⟨Z2207,Z6737,Z2207,Z2207⟩,⟨(R u57 Z2954 57),(R (R Z7560 u82 82) u128 128),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z647,(R Z4500 u120 120),Z647,Z647⟩,⟨Z1501,Z5616,Z1501,Z1501⟩,⟨Z2427,(R (R Z6894 u44 44) u108 108),Z2427,Z2427⟩,⟨(R Z3207 u128 128),Z7840,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R Z773 u80 80),Z4942,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u24 (R u16 Z1620 16) 24),(R Z5870 u120 120),(R u24 (R u16 Z1620 16) 24),(R u24 (R u16 Z1620 16) 24)⟩,⟨Z2642,(R (R Z7061 u44 44) u108 108),Z2642,Z2642⟩,Z3415⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3757,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u24 Z1108 24),Z5145,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u37 Z1973 37),Z6517,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2827,(R (R (R Z7313 u44 44) u82 82) u108 108),Z2827,Z2827⟩⟩,⟨⟨Z475,Z4184,Z475,Z475⟩,⟨(R u91 Z1379 91),Z5381,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2307 101),Z6761,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7734 u44 44) u108 108),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z678,(R Z4576 u120 120),Z678,Z678⟩,⟨Z1517,Z5736,Z1517,Z1517⟩,⟨(R u57 Z2493 57),(R Z6948 u82 82),(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3266⟩,⟨⟨(R u16 (R Z802 u8 8) 16),Z5011,(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6010,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2660,Z7118,Z2660,Z2660⟩,Z3493⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3813,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u24 Z1157 24),Z5175,(R u24 Z1157 24),(R u24 Z1157 24)⟩,⟨(R u57 Z2067 57),(R (R Z6630 u44 44) u108 108),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u24 Z2863 24),(R (R Z7381 u44 44) u108 108),(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨(R u27 Z522 27),(R Z4300 u120 120),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1396 27),Z5415,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2354 u38 38),Z6829,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u57 Z3110 57),(R Z7767 u128 128),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z704,(R Z4680 u120 120),Z704,Z704⟩,⟨Z1540,Z5774,Z1540,Z1540⟩,⟨Z2559,Z7003,Z2559,Z2559⟩,Z3282⟩,⟨⟨Z908,Z5054,Z908,Z908⟩,⟨Z1765,Z6104,Z1765,Z1765⟩,⟨Z2687,Z7142,Z2687,Z2687⟩,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3649,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1005,Z5082,Z1005,Z1005⟩,⟨(R u104 Z1845 104),(R (R Z6207 u44 44) u108 108),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u101 (R u85 Z2742 85) 101),Z7179,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨Z300,Z3866,Z300,Z300⟩,⟨(R u24 (R Z1226 u8 8) 24),Z5216,(R u24 (R Z1226 u8 8) 24),(R u24 (R Z1226 u8 8) 24)⟩,⟨Z2162,(R Z6712 u128 128),Z2162,Z2162⟩,⟨(R u121 Z2942 121),(R Z7536 u82 82),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z612 u80 80),Z4428,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R Z1469 u21 21),Z5532,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2404,Z6869,Z2404,Z2404⟩,⟨Z3178,(R (R Z7823 u44 44) u108 108),Z3178,Z3178⟩⟩,⟨⟨(R u16 Z732 16),Z4914,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u91 Z1584 91),(R Z5848 u120 120),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2595,Z7043,Z2595,Z2595⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3721,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u85 Z1077 85),Z5117,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R (R u37 Z1888 37) u38 38),(R (R (R Z6374 u44 44) u82 82) u108 108),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2788,(R (R Z7273 u44 44) u108 108),Z2788,Z2788⟩⟩,⟨⟨Z406,(R Z4108 u120 120),Z406,Z406⟩,⟨Z1345,Z5330,Z1345,Z1345⟩,⟨(R Z2219 u108 108),Z6742,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2974 121),Z7691,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z665 u69 69),Z4516,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1505,Z5671,Z1505,Z1505⟩,⟨Z2432,Z6913,Z2432,Z2432⟩,⟨Z3211,(R Z7850 u128 128),Z3211,Z3211⟩⟩,⟨⟨(R u16 Z780 16),(R Z4948 u120 120),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u24 (R u16 Z1626 16) 24),Z5938,(R u24 (R u16 Z1626 16) 24),(R u24 (R u16 Z1626 16) 24)⟩,⟨Z2648,Z7066,Z2648,Z2648⟩,Z3441⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3774,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1112,Z5152,Z1112,Z1112⟩,⟨(R u104 (R u101 Z1987 101) 104),(R (R Z6544 u44 44) u108 108),(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,⟨Z2843,Z7349,Z2843,Z2843⟩⟩,⟨⟨Z482,Z4216,Z482,Z482⟩,⟨(R u91 Z1383 91),(R Z5399 u120 120),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u101 Z2316 101),Z6770,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7749 u44 44) u108 108),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u16 Z682 16),Z4596,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1526,Z5742,Z1526,Z1526⟩,⟨(R u121 Z2519 121),(R Z6953 u82 82),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3270⟩,⟨⟨(R u1 Z840 1),Z5028,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1712,(R Z6026 u128 128),Z1712,Z1712⟩,⟨Z2664,Z7124,Z2664,Z2664⟩,Z3545⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3818,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u85 Z1188 85),Z5180,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u121 Z2100 121),(R (R Z6634 u44 44) u108 108),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u24 Z2872 24),Z7388,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u91 Z546 91),Z4316,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u27 Z1400 27),Z5432,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2361,Z6839,Z2361,Z2361⟩,⟨(R u57 Z3123 57),(R (R Z7779 u44 44) u108 108),(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨Z714,(R Z4696 u120 120),Z714,Z714⟩,⟨Z1544,(R Z5779 u120 120),Z1544,Z1544⟩,⟨Z2563,(R (R Z7017 u44 44) u108 108),Z2563,Z2563⟩,Z3289⟩,⟨⟨(R u27 Z954 27),Z5060,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1789,Z6134,Z1789,Z1789⟩,⟨(R Z2695 u120 120),(R (R Z7153 u44 44) u108 108),(R Z2695 u120 120),(R Z2695 u120 120)⟩,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3604,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u91 Z980 91),Z5070,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1813,(R (R Z6144 u44 44) u108 108),Z1813,Z1813⟩,⟨Z2700,Z7158,Z2700,Z2700⟩⟩,⟨⟨Z191,Z3830,Z191,Z191⟩,⟨(R u24 Z1202 24),(R Z5188 u120 120),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2126,(R (R Z6644 u44 44) u108 108),Z2126,Z2126⟩,⟨(R u121 Z2930 121),(R Z7513 u82 82),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u91 Z557 91),Z4360,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1421 91),Z5459,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2371,(R Z6847 u128 128),Z2371,Z2371⟩,⟨(R u121 Z3142 121),(R Z7786 u128 128),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R Z719 u80 80),(R Z4720 u120 120),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1549,(R Z5785 u120 120),Z1549,Z1549⟩,⟨Z2573,Z7023,Z2573,Z2573⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3663,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1025,Z5089,Z1025,Z1025⟩,⟨Z1854,Z6254,Z1854,Z1854⟩,⟨Z2758,(R (R (R Z7208 u44 44) u82 82) u108 108),Z2758,Z2758⟩⟩,⟨⟨(R u72 Z331 72),Z3876,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5265,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R Z2167 u108 108),Z6726,(R Z2167 u108 108),(R Z2167 u108 108)⟩,⟨(R u57 Z2947 57),(R (R (R Z7549 u44 44) u82 82) u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z618,(R Z4456 u120 120),Z618,Z618⟩,⟨(R u85 Z1481 85),Z5570,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2414,Z6875,Z2414,Z2414⟩,⟨Z3194,(R (R Z7828 u44 44) u108 108),Z3194,Z3194⟩⟩,⟨⟨Z764,Z4926,Z764,Z764⟩,⟨(R u91 Z1592 91),(R Z5853 u120 120),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2623,Z7050,Z2623,Z2623⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3746,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z5127,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u101 Z1899 101),(R (R Z6398 u82 82) u128 128),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R Z2804 u102 102),Z7279,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R u65 Z437 65),Z4148,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1356,Z5370,Z1356,Z1356⟩,⟨(R u37 Z2281 37),Z6748,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 Z2979 121),(R (R Z7714 u44 44) u108 108),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z671,Z4536,Z671,Z671⟩,⟨Z1510,Z5715,Z1510,Z1510⟩,⟨(R u16 Z2439 16),Z6923,(R u16 Z2439 16),(R u16 Z2439 16)⟩,Z3252⟩,⟨⟨(R u16 Z789 16),Z4977,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),Z5968,(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨Z2653,(R (R (R Z7088 u44 44) u82 82) u108 108),Z2653,Z2653⟩,Z3449⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3784,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u85 Z1130 85),Z5159,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u101 Z1998 101),(R Z6568 u128 128),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R Z2854 u120 120),(R (R Z7363 u44 44) u108 108),(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨Z506,Z4264,Z506,Z506⟩,⟨(R u91 Z1389 91),(R Z5404 u120 120),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2329,(R Z6778 u128 128),Z2329,Z2329⟩,⟨Z3093,Z7754,Z3093,Z3093⟩⟩,⟨⟨(R u16 Z687 16),(R Z4636 u120 120),(R u16 Z687 16),(R u16 Z687 16)⟩,⟨Z1532,Z5750,Z1532,Z1532⟩,⟨Z2541,Z6988,Z2541,Z2541⟩,Z3275⟩,⟨⟨Z894,(R Z5043 u120 120),Z894,Z894⟩,⟨Z1752,(R (R Z6074 u44 44) u108 108),Z1752,Z1752⟩,⟨Z2673,Z7132,Z2673,Z2673⟩,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3633,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u24 Z990 24),Z5074,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1818,Z6158,Z1818,Z1818⟩,⟨(R u37 Z2714 37),Z7163,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z247,Z3840,Z247,Z247⟩,⟨(R u24 Z1212 24),Z5192,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R Z2140 u44 44),(R (R Z6648 u44 44) u108 108),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u121 Z2934 121),(R Z7522 u82 82),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u16 Z570 16),Z4384,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u91 Z1425 91),Z5463,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R Z2380 u102 102),(R Z6855 u128 128),(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨(R u121 Z3150 121),Z7794,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z724,Z4904,Z724,Z724⟩,⟨Z1553,Z5796,Z1553,Z1553⟩,⟨Z2584,Z7032,Z2584,Z2584⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3706,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1038 u82 82) u88 88),Z5100,(R (R Z1038 u82 82) u88 88),(R (R Z1038 u82 82) u88 88)⟩,⟨(R u104 Z1863 104),(R (R Z6268 u44 44) u108 108),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R Z2774 u38 38),(R (R Z7250 u44 44) u108 108),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z346,Z3890,Z346,Z346⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5297,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2181,Z6731,Z2181,Z2181⟩,⟨(R u57 Z2951 57),(R Z7555 u82 82),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z642,Z4472,Z642,Z642⟩,⟨(R u85 Z1493 85),Z5599,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2420,Z6881,Z2420,Z2420⟩,⟨Z3204,(R (R (R Z7832 u44 44) u108 108) u128 128),Z3204,Z3204⟩⟩,⟨⟨Z770,Z4936,Z770,Z770⟩,⟨Z1603,(R Z5863 u120 120),Z1603,Z1603⟩,⟨Z2636,Z7057,Z2636,Z2636⟩,Z3390⟩⟩,⟨⟨⟨Z88,Z3752,Z88,Z88⟩,⟨Z1095,Z5141,Z1095,Z1095⟩,⟨(R u37 Z1970 37),(R (R Z6507 u44 44) u108 108),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2813,Z7290,Z2813,Z2813⟩⟩,⟨⟨Z459,Z4168,Z459,Z459⟩,⟨(R u27 Z1374 27),Z5377,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u37 Z2290 37),(R (R Z6757 u44 44) u108 108),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7718,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u16 Z675 16),Z4552,(R u16 Z675 16),(R u16 Z675 16)⟩,⟨Z1514,Z5724,Z1514,Z1514⟩,⟨(R u104 Z2463 104),Z6928,(R u104 Z2463 104),(R u104 Z2463 104)⟩,(R Z3262 u128 128)⟩,⟨⟨(R u16 (R Z798 u8 8) 16),Z5005,(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z6002 u44 44) u108 108),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2657,(R Z7092 u82 82),Z2657,Z2657⟩,Z3483⟩⟩,⟨⟨⟨Z141,Z3800,Z141,Z141⟩,⟨Z1148,Z5172,Z1148,Z1148⟩,⟨(R u104 (R u72 Z2046 72) 104),(R (R Z6576 u44 44) u108 108),(R u104 (R u72 Z2046 72) 104),(R u104 (R u72 Z2046 72) 104)⟩,⟨Z2858,(R (R Z7378 u44 44) u108 108),Z2858,Z2858⟩⟩,⟨⟨Z510,Z4280,Z510,Z510⟩,⟨(R u91 Z1393 91),(R Z5412 u120 120),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2348,(R Z6801 u82 82),Z2348,Z2348⟩,⟨(R Z3102 u108 108),Z7764,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z691,Z4664,Z691,Z691⟩,⟨Z1536,(R Z5770 u120 120),Z1536,Z1536⟩,⟨Z2554,Z6999,Z2554,Z2554⟩,Z3279⟩,⟨⟨Z904,(R Z5051 u120 120),Z904,Z904⟩,⟨(R Z1760 u102 102),(R Z6098 u128 128),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2681,(R (R Z7138 u44 44) u108 108),Z2681,Z2681⟩,Z3569⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3641,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u24 Z1000 24),Z5079,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1834,Z6196,Z1834,Z1834⟩,⟨(R u101 (R u85 Z2736 85) 101),(R Z7171 u128 128),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨(R Z272 u38 38),Z3860,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u24 (R Z1222 u8 8) 24),Z5202,(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,⟨Z2152,Z6654,Z2152,Z2152⟩,⟨(R u121 Z2939 121),(R Z7529 u82 82),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z589 u44 44),Z4412,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u91 Z1429 91),(R Z5495 u120 120),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2389,(R (R Z6866 u44 44) u108 108),Z2389,Z2389⟩,⟨Z3173,(R (R Z7820 u44 44) u108 108),Z3173,Z3173⟩⟩,⟨⟨(R u16 Z728 16),Z4908,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨(R u27 Z1566 27),(R Z5819 u120 120),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2592 u82 82),Z7037,(R Z2592 u82 82),(R Z2592 u82 82)⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3716,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u85 Z1070 85),(R Z5111 u120 120),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u37 Z1881 37),(R Z6362 u82 82),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R Z2779 u38 38),(R (R Z7258 u44 44) u108 108),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u104 (R u72 Z386 72) 104),Z4068,(R u104 (R u72 Z386 72) 104),(R u104 (R u72 Z386 72) 104)⟩,⟨Z1329,Z5316,Z1329,Z1329⟩,⟨Z2211,Z6738,Z2211,Z2211⟩,⟨(R u57 Z2955 57),(R Z7564 u82 82),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z648,Z4504,Z648,Z648⟩,⟨Z1502,(R Z5634 u120 120),Z1502,Z1502⟩,⟨Z2429,Z6907,Z2429,Z2429⟩,⟨(R Z3208 u128 128),(R Z7841 u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R Z774 u80 80),Z4945,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u24 Z1621 24),(R Z5871 u120 120),(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨Z2644,Z7062,Z2644,Z2644⟩,Z3417⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3760,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u24 Z1109 24),Z5146,(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨(R u37 Z1974 37),(R (R Z6541 u44 44) u108 108),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2829,Z7343,Z2829,Z2829⟩⟩,⟨⟨Z478,Z4188,Z478,Z478⟩,⟨(R u91 Z1380 91),Z5383,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u101 Z2310 101),Z6762,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7735,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z679,Z4580,Z679,Z679⟩,⟨Z1518,Z5737,Z1518,Z1518⟩,⟨(R u57 Z2497 57),(R Z6949 u82 82),(R u57 Z2497 57),(R u57 Z2497 57)⟩,Z3267⟩,⟨⟨(R u16 (R Z803 u8 8) 16),(R Z5017 u120 120),(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6012,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2661,Z7119,Z2661,Z2661⟩,Z3495⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3814,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u24 Z1158 24),Z5176,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2086,(R (R Z6631 u44 44) u108 108),Z2086,Z2086⟩,⟨Z2864,(R (R (R Z7382 u44 44) u108 108) u128 128),Z2864,Z2864⟩⟩,⟨⟨(R u27 Z531 27),Z4304,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1397 27),Z5416,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2355 u38 38),(R (R Z6832 u44 44) u108 108),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u57 Z3111 57),(R (R Z7776 u44 44) u108 108),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z705,Z4684,Z705,Z705⟩,⟨Z1541,(R Z5775 u120 120),Z1541,Z1541⟩,⟨Z2560,Z7006,Z2560,Z2560⟩,Z3283⟩,⟨⟨Z909,Z5055,Z909,Z909⟩,⟨Z1773,Z6106,Z1773,Z1773⟩,⟨Z2688,Z7143,Z2688,Z2688⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3652,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u24 Z1006 24),Z5083,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1847,(R (R Z6208 u44 44) u108 108),Z1847,Z1847⟩,⟨(R u101 (R u85 Z2745 85) 101),(R (R Z7181 u44 44) u108 108),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨(R Z321 u8 8),Z3868,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u24 (R Z1227 u8 8) 24),Z5229,(R u24 (R Z1227 u8 8) 24),(R u24 (R Z1227 u8 8) 24)⟩,⟨Z2163,Z6714,Z2163,Z2163⟩,⟨(R u121 Z2943 121),(R (R Z7538 u82 82) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4432,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨Z1470,(R Z5547 u120 120),Z1470,Z1470⟩,⟨Z2406,Z6870,Z2406,Z2406⟩,⟨Z3180,(R (R Z7824 u44 44) u108 108),Z3180,Z3180⟩⟩,⟨⟨(R u16 Z733 16),(R Z4917 u120 120),(R u16 Z733 16),(R u16 Z733 16)⟩,⟨(R u91 Z1585 91),(R Z5849 u120 120),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2600,Z7044,Z2600,Z2600⟩,Z3376⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3724,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u85 Z1079 85),Z5119,(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨(R u101 Z1894 101),(R (R (R Z6375 u44 44) u82 82) u108 108),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2797,(R (R Z7274 u44 44) u108 108),Z2797,Z2797⟩⟩,⟨⟨(R u1 Z408 1),Z4112,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1349,Z5363,Z1349,Z1349⟩,⟨(R Z2220 u108 108),Z6743,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2975 121),(R Z7696 u128 128),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R Z666 u69 69),Z4520,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1506,(R Z5689 u120 120),Z1506,Z1506⟩,⟨Z2433,(R Z6916 u128 128),Z2433,Z2433⟩,Z3219⟩,⟨⟨(R u16 Z781 16),Z4949,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5954,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2649,(R Z7067 u128 128),Z2649,Z2649⟩,Z3443⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3775,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1113,(R Z5153 u120 120),Z1113,Z1113⟩,⟨(R u104 (R u101 Z1988 101) 104),Z6554,(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,⟨Z2845,(R (R Z7355 u44 44) u108 108),Z2845,Z2845⟩⟩,⟨⟨Z484,Z4220,Z484,Z484⟩,⟨(R u91 Z1384 91),Z5400,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u101 Z2317 101),(R (R Z6772 u44 44) u108 108),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3052,(R (R Z7750 u44 44) u108 108),Z3052,Z3052⟩⟩,⟨⟨(R u16 Z683 16),(R Z4608 u120 120),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1528,(R Z5743 u120 120),Z1528,Z1528⟩,⟨(R u121 Z2523 121),(R Z6956 u82 82),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3271⟩,⟨⟨(R Z852 u21 21),(R Z5038 u120 120),(R Z852 u21 21),(R Z852 u21 21)⟩,⟨Z1726,(R Z6028 u128 128),Z1726,Z1726⟩,⟨Z2665,Z7126,Z2665,Z2665⟩,Z3546⟩⟩,⟨⟨⟨(R u72 Z179 72),Z3820,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R u85 Z1189 85),Z5181,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u121 Z2102 121),(R (R Z6638 u44 44) u108 108),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u24 Z2874 24),Z7390,(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨(R u91 Z548 91),Z4320,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1401 27),Z5441,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2362,(R (R Z6841 u44 44) u108 108),Z2362,Z2362⟩,⟨(R u121 Z3132 121),(R (R Z7780 u44 44) u108 108),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z715,Z4700,Z715,Z715⟩,⟨Z1545,Z5780,Z1545,Z1545⟩,⟨Z2564,(R (R Z7018 u44 44) u108 108),Z2564,Z2564⟩,Z3317⟩,⟨⟨(R u91 Z964 91),Z5062,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1791,Z6136,Z1791,Z1791⟩,⟨(R Z2696 u120 120),(R (R Z7154 u44 44) u108 108),(R Z2696 u120 120),(R Z2696 u120 120)⟩,Z3593⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33179 ok33179)

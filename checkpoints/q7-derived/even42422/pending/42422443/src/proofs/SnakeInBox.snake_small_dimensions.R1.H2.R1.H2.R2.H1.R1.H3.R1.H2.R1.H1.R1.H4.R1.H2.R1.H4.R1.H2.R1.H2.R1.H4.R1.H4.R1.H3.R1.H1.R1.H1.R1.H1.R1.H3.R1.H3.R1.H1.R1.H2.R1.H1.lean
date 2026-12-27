import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s27266 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326211) (lf 57349) (lf 57349)) (node (lf 11745435815) (lf 1135033563021803622) (lf 11745435815) (lf 11745435815)) (node (lf 141300197630113) (lf 1008923977697722454) (lf 141300197630113) (lf 141300197630113)) (node (lf 57731273498665) (lf 8707863092075386617892) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 900803497552822404) (lf 3260743) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1062952877965025420) (lf 117659287601196) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1941709) (lf 16577200160) (lf 1941709) (lf 1941709)) (lf 110620845065368920025317422)) (node (node (lf 10268893321) (lf 3408255) (lf 10268893321) (lf 10268893321)) (node (lf 93696104730989123072213014) (lf 9150593950447406153752) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1549291054145634328) (lf 882783601685987342) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 16712114389)) (node (node (lf 8191210140627843072142) (lf 878296496611885096) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 106115557187765) (lf 9298275991627431346204) (lf 106115557187765) (lf 106115557187765)) (node (lf 17248821471) (lf 1044942875085570116) (lf 17248821471) (lf 17248821471)) (lf 16980484285))) (node (node (node (lf 1335431) (lf 3162395) (lf 1335431) (lf 1335431)) (node (lf 57728185999397) (lf 125354526933016) (lf 57728185999397) (lf 57728185999397)) (node (lf 1459221259480481796) (lf 9372081019704308629600) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 128108608430249) (lf 130855037943876) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 9961593097067773902854) (lf 3211615) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 855780697969049742) (lf 12483166266) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14027448463) (lf 16577708126) (lf 14027448463) (lf 14027448463)) (lf 62129856913489)) (node (node (lf 8043618172539877081226) (lf 1638539) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1515577) (lf 8486258964412544385052) (lf 1515577) (lf 1515577)) (node (lf 16980386011) (lf 1044919785341386778) (lf 16980386011) (lf 16980386011)) (lf 2039929)) (node (node (lf 106113677910169) (lf 1135014320024813612) (lf 106113677910169) (lf 106113677910169)) (node (lf 9298023808194401697948) (lf 1035937876733116456) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 15772442787) (lf 1062971567246245982) (lf 15772442787) (lf 15772442787)) (lf 140204578824383))) (node (node (node (lf 13221568645) (lf 3244337) (lf 13221568645) (lf 13221568645)) (node (lf 128104984289445) (lf 136349911810076) (lf 128104984289445) (lf 128104984289445)) (node (lf 114362699776136) (lf 98415821291534) (lf 114362699776136) (lf 114362699776136)) (node (lf 16040943843) (lf 8781587024572645507120) (lf 16040943843) (lf 16040943843))) (node (node (lf 1728659) (lf 3178861) (lf 1728659) (lf 1728659)) (node (lf 11216124835161333678120) (lf 16644636792) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 123159329751240) (lf 693631317556019208) (lf 123159329751240) (lf 123159329751240)) (lf 111225898279995991730552880)) (node (node (lf 103914654638221) (lf 17047249022) (lf 103914654638221) (lf 103914654638221)) (node (lf 12953526425) (lf 900822190524940316) (lf 12953526425) (lf 12953526425)) (node (lf 1135026967093543068) (lf 882795696313892900) (lf 1135026967093543068) (lf 1135026967093543068)) (lf 8523833435)) (node (node (lf 1351717) (lf 1026927930309902400) (lf 1351717) (lf 1351717)) (node (lf 12819325103) (lf 9297996777246626889772) (lf 12819325103) (lf 12819325103)) (node (lf 125909316706469) (lf 10335338522) (lf 125909316706469) (lf 125909316706469)) (lf 70927023743041))) (node (node (node (lf 11208302727) (lf 3277117) (lf 11208302727) (lf 11208302727)) (node (lf 59926672416805) (lf 102265856147496) (lf 59926672416805) (lf 59926672416805)) (node (lf 1794255) (lf 12013633606) (lf 1794255) (lf 1794255)) (node (lf 139104127590605) (lf 1071971067906097222) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 954862087519273092) (lf 3375481) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 1532083) (lf 136354877866086) (lf 1532083) (lf 1532083)) (node (lf 5839151175) (lf 96766150443016) (lf 5839151175) (lf 5839151175)) (lf 1859763)) (node (node (lf 52228882915343) (lf 963877533110681628) (lf 52228882915343) (lf 52228882915343)) (node (lf 35738222026797) (lf 9298113862040845713436) (lf 35738222026797) (lf 35738222026797)) (node (lf 8265145767599913156766) (lf 15973056622) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 114852675792889672658419772)) (node (node (lf 125905692598437) (lf 117657073221718) (lf 125905692598437) (lf 125905692598437)) (node (lf 96718788228421268288241696) (lf 9297996781644673400884) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1892455) (lf 7674638256163890004000) (lf 1892455) (lf 1892455)) (lf 141304359002305)))) (node (node (node (node (lf 90119) (lf 3211529) (lf 90119) (lf 90119)) (node (lf 15503515811) (lf 139651063988336) (lf 15503515811) (lf 15503515811)) (node (lf 9445602264933595480224) (lf 125357748256868) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 66528037642341) (lf 114361021104176) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 900812294652502148) (lf 3195211) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 26941189316623) (lf 138550008840236) (lf 26941189316623) (lf 26941189316623)) (node (lf 5436465223) (lf 1062947929088426016) (lf 5436465223) (lf 5436465223)) (lf 140203773255855)) (node (node (lf 12416393353) (lf 13087473688) (lf 12416393353) (lf 12416393353)) (node (lf 1515671) (lf 1035911484695953432) (lf 1515671) (lf 1515671)) (node (lf 1794139) (lf 1044913188271620110) (lf 1794139) (lf 1794139)) (lf 16980549813)) (node (node (lf 53328528793629) (lf 107213658914856) (lf 53328528793629) (lf 53328528793629)) (node (lf 139100906021045) (lf 9371720695450234617886) (lf 139100906021045) (lf 139100906021045)) (node (lf 17248821457) (lf 114358605185094) (lf 17248821457) (lf 17248821457)) (lf 70927023726687))) (node (node (node (lf 1597579) (lf 3277089) (lf 1597579) (lf 1597579)) (node (lf 89464347790445215167578120) (lf 139648178307096) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 7822338331541218279556) (lf 9371981942711529554020) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 136904835670185) (lf 15972810822) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 96217938911367) (lf 3342687) (lf 96217938911367) (lf 96217938911367)) (node (lf 8781505959783715618958) (lf 123158187999296) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1712209) (lf 1112519961656279088) (lf 1712209) (lf 1712209)) (lf 62129856716849)) (node (node (lf 88521223397517) (lf 14362894422) (lf 88521223397517) (lf 88521223397517)) (node (lf 4362543145) (lf 6420241642551826022428) (lf 4362543145) (lf 4362543145)) (node (lf 16980336797) (lf 738678309214519328) (lf 16980336797) (lf 16980336797)) (lf 113643749955258445950943288)) (node (node (lf 123705863938201) (lf 1008913530995081268) (lf 123705863938201) (lf 123705863938201)) (node (lf 4362592315) (lf 8486529186987256873000) (lf 4362592315) (lf 4362592315)) (node (lf 55531981545509) (lf 1071984264059142248) (lf 55531981545509) (lf 55531981545509)) (lf 9445881521099733975230))) (node (node (node (lf 1351813) (lf 3391797) (lf 1351813) (lf 1351813)) (node (lf 101716705222793) (lf 94568603549726) (lf 101716705222793) (lf 101716705222793)) (node (lf 1044949476249731208) (lf 98417029251104) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 68726792478821) (lf 9445777897618454413360) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 14295441555) (lf 3309933) (lf 14295441555) (lf 14295441555)) (node (lf 106114751783081) (lf 123159664394326) (lf 106114751783081) (lf 106114751783081)) (node (lf 14698602707) (lf 882782501905924104) (lf 14698602707) (lf 14698602707)) (lf 111830139851395718072385586)) (node (node (lf 1286285) (lf 1035911486507892760) (lf 1286285) (lf 1286285)) (node (lf 16711622809) (lf 837755300114546716) (lf 16711622809) (lf 16711622809)) (node (lf 53332690001951) (lf 1044925282899525668) (lf 53332690001951) (lf 53332690001951)) (lf 16980599003)) (node (node (lf 55528357437477) (lf 1135014321366990912) (lf 55528357437477) (lf 55528357437477)) (node (lf 17114325167) (lf 1026930677746794540) (lf 17114325167) (lf 17114325167)) (node (lf 134705812644037) (lf 130852219371546) (lf 134705812644037) (lf 134705812644037)) (lf 70926889590849))) (node (node (node (lf 1122313) (lf 3440961) (lf 1122313) (lf 1122313)) (node (lf 97318390243469) (lf 117659019165736) (lf 97318390243469) (lf 97318390243469)) (node (lf 1925315) (lf 122055186694195) (lf 1925315) (lf 1925315)) (node (lf 1135037413930401964) (lf 1153049056546455622) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 10268893319) (lf 3473785) (lf 10268893319) (lf 10268893319)) (node (lf 93091568025198314593337380) (lf 138555109113976) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1108007568553951382) (lf 122054918258696) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 8389599349)) (node (node (lf 105014166282383) (lf 1116978478823964700) (lf 105014166282383) (lf 105014166282383)) (node (lf 33539064438813) (lf 9150593952646429409308) (lf 33539064438813) (lf 33539064438813)) (node (lf 9371950412022486253726) (lf 999895883695505456) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 141304224768189)) (node (node (lf 125906229436549) (lf 1026943873429831776) (lf 125906229436549) (lf 125906229436549)) (node (lf 141300197744829) (lf 9298023806540972556346) (lf 141300197744829) (lf 141300197744829)) (node (lf 61029808136231) (lf 1062937480237989920) (lf 61029808136231) (lf 61029808136231)) (lf 141304224751841)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326217) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8486285992611741450374) (lf 86871619387416) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 581699) (lf 136352864600176) (lf 581699) (lf 581699)) (node (lf 13282196226605860044900) (lf 114361826410556) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 1171595) (lf 3244369) (lf 1171595) (lf 1171595)) (node (lf 11142328850567662002214) (lf 136351119769646) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 6375989319) (lf 135800692457508) (lf 6375989319) (lf 6375989319)) (lf 1144045712696787118)) (node (node (lf 32437673631771) (lf 13087522846) (lf 32437673631771) (lf 32437673631771)) (node (lf 1466519) (lf 9372080980121890029592) (lf 1466519) (lf 1466519)) (node (lf 2056411) (lf 720660612170121242) (lf 2056411) (lf 2056411)) (lf 991351)) (node (node (lf 10625612834976808796184) (lf 878300894926897196) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 106115557138589) (lf 1026907583976079390) (lf 106115557138589) (lf 106115557138589)) (node (lf 1153045214564843680) (lf 130851279847494) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 115457138711701987074490430))) (node (node (node (lf 7158066364012550996100) (lf 3375401) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 97318121824421) (lf 95667980976156) (lf 97318121824421) (lf 97318121824421)) (node (lf 12027664488512300269574) (lf 1135043453861691504) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1117020816129196200) (lf 140751448047696) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 927828394254614662) (lf 3457381) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 62125695688749) (lf 136352327729216) (lf 62125695688749) (lf 62125695688749)) (node (lf 1513271053890756686) (lf 135805658841158) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 70926084186193)) (node (node (lf 12684861595) (lf 15302418532) (lf 12684861595) (lf 12684861595)) (node (lf 8120639529) (lf 8412490002516081475612) (lf 8120639529) (lf 8120639529)) (node (lf 16980385997) (lf 936836692819181600) (lf 16980385997) (lf 16980385997)) (lf 1153058410315284712)) (node (node (lf 1008894837821505688) (lf 1135014320561684532) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 4228341791) (lf 9150620980841263448104) (lf 4228341791) (lf 4228341791)) (node (lf 57731139018789) (lf 1153052355886841966) (lf 57731139018789) (lf 57731139018789)) (lf 70927023841401))) (node (node (node (lf 1006706695) (lf 3359031) (lf 1006706695) (lf 1006706695)) (node (lf 6789194545579406164104) (lf 123155906297886) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 876635) (lf 1466508) (lf 876635) (lf 876635)) (node (lf 68726792429613) (lf 1071960072789737532) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 14295441541) (lf 3285391) (lf 14295441541) (lf 14295441541)) (node (lf 105564995961004) (lf 15033303136) (lf 105564995961004) (lf 105564995961004)) (node (lf 5704933445) (lf 1044912088491556872) (lf 5704933445) (lf 5704933445)) (lf 2007251)) (node (node (lf 18144022454295) (lf 1116999920173121560) (lf 18144022454295) (lf 18144022454295)) (node (lf 138001394393243) (lf 8265006121918684200988) (lf 138001394393243) (lf 138001394393243)) (node (lf 69825364418591) (lf 11812306992) (lf 69825364418591) (lf 69825364418591)) (lf 17114816699)) (node (node (lf 88255274414894044227608610) (lf 13422911600) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 35738221944865) (lf 9371909854331165917228) (lf 35738221944865) (lf 35738221944865)) (node (lf 130307497435301) (lf 96767761055776) (lf 130307497435301) (lf 130307497435301)) (lf 70926621089889))) (node (node (node (lf 1188972293469052934) (lf 3195205) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 130304007577741) (lf 11275206696) (lf 130304007577741) (lf 130304007577741)) (node (lf 8634058124478226382986) (lf 135805256433768) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 62129856929895) (lf 8560289163674697580624) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 10671546503) (lf 3375485) (lf 10671546503) (lf 10671546503)) (node (lf 12416622757) (lf 8264843990133075312664) (lf 12416622757) (lf 12416622757)) (node (lf 8120885333) (lf 140746616209416) (lf 8120885333) (lf 8120885333)) (lf 8389566565)) (node (node (lf 105014032031887) (lf 878294296917508126) (lf 105014032031887) (lf 105014032031887)) (node (lf 35738221977629) (lf 9150611967044938924060) (lf 35738221977629) (lf 35738221977629)) (node (lf 6510338081) (lf 882808890453426236) (lf 6510338081) (lf 6510338081)) (lf 141304224719085)) (node (node (lf 8412526037914533249156) (lf 1144037463741677664) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 106115557171377) (lf 109964048597056) (lf 106115557171377) (lf 106115557171377)) (node (lf 1108016365787996386) (lf 9445795903220870905888) (lf 1108016365787996386) (lf 1108016365787996386)) (lf 1157564759124410592)))) (node (node (node (node (lf 1335429) (lf 3260687) (lf 1335429) (lf 1335429)) (node (lf 31339370061861) (lf 102264782405656) (lf 31339370061861) (lf 31339370061861)) (node (lf 1859779) (lf 1144031961552912470) (lf 1859779) (lf 1859779)) (node (lf 128108608659657) (lf 13153910852) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 918828891447050372) (lf 3211609) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 131404458762415) (lf 105565196386356) (lf 131404458762415) (lf 131404458762415)) (node (lf 6375989263) (lf 13154803780) (lf 6375989263) (lf 6375989263)) (lf 70926084202605)) (node (node (lf 120409073901723) (lf 13087703092) (lf 120409073901723) (lf 120409073901723)) (node (lf 1368215) (lf 9371657643955939688476) (lf 1368215) (lf 1368215)) (node (lf 14967070875) (lf 882790198755754010) (lf 14967070875) (lf 14967070875)) (lf 2040055)) (node (node (lf 10625756967207516209176) (lf 1008913530458210348) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 103915996946589) (lf 900825489865179176) (lf 103915996946589) (lf 103915996946589)) (node (lf 15772459235) (lf 1062963870664851536) (lf 15772459235) (lf 15772459235)) (lf 141304358887647))) (node (node (node (lf 4630814725) (lf 3440943) (lf 4630814725) (lf 4630814725)) (node (lf 128104984289447) (lf 123155772080156) (lf 128104984289447) (lf 128104984289447)) (node (lf 114912455598217) (lf 135799082385416) (lf 114912455598217) (lf 114912455598217)) (node (lf 8255283307) (lf 140753327095916) (lf 8255283307) (lf 8255283307))) (node (node (lf 1204243) (lf 3424615) (lf 1204243) (lf 1204243)) (node (lf 62125695672361) (lf 14362935382) (lf 62125695672361) (lf 62125695672361)) (node (lf 1008921229322191048) (lf 1112519964743286878) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 70926084153393)) (node (node (lf 12684861595) (lf 16644137080) (lf 12684861595) (lf 12684861595)) (node (lf 12416622761) (lf 9371720694350722990108) (lf 12416622761) (lf 12416622761)) (node (lf 1135030266031145164) (lf 1071944681640542240) (lf 1135030266031145164) (lf 1135030266031145164)) (lf 1153058410315186360)) (node (node (lf 11208532131) (lf 1135009370007896122) (lf 11208532131) (lf 11208532131)) (node (lf 12953575611) (lf 6862999537914772619308) (lf 12953575611) (lf 12953575611)) (node (lf 128108474425541) (lf 8707800029585975410702) (lf 128108474425541) (lf 128108474425541)) (lf 70927023808625))) (node (node (node (lf 4764917767) (lf 3309881) (lf 4764917767) (lf 4764917767)) (node (lf 8560118009301034123400) (lf 139648580960286) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1794253) (lf 135801498337328) (lf 1794253) (lf 1794253)) (node (lf 13429788193594314358828) (lf 8781713136357328388164) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 954848893111255172) (lf 3482023) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 483379) (lf 126459138850916) (lf 483379) (lf 483379)) (node (lf 16443416773) (lf 7674485120582419595272) (lf 16443416773) (lf 16443416773)) (lf 2056419)) (node (node (lf 18144022421519) (lf 109961632899100) (lf 18144022421519) (lf 18144022421519)) (node (lf 1126003273486450842) (lf 1117002669220626460) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 140202833862871) (lf 13959790672) (lf 140202833862871) (lf 140202833862871)) (lf 2072701)) (node (node (lf 99517145063587) (lf 116561319690324) (lf 99517145063587) (lf 99517145063587)) (node (lf 70922862534705) (lf 900825490267832366) (lf 70922862534705) (lf 70922862534705)) (node (lf 8707908163813707907236) (lf 122056528871456) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 116061638510494949099438144))) (node (node (node (lf 92919001325701) (lf 3342661) (lf 92919001325701) (lf 92919001325701)) (node (lf 130304812884109) (lf 102266124582956) (lf 130304812884109) (lf 130304812884109)) (node (lf 14027432077) (lf 135805659086958) (lf 14027432077) (lf 14027432077)) (node (lf 69826572574767) (lf 8781713142954398154832) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 31338296188937) (lf 3473789) (lf 31338296188937) (lf 31338296188937)) (node (lf 16443154597) (lf 9371900836136794882072) (lf 16443154597) (lf 16443154597)) (node (lf 8120885273) (lf 693632417336082446) (lf 8120885273) (lf 8120885273)) (lf 7852564533)) (node (node (lf 7010483411371519295630) (lf 107212987826206) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 68723570810925) (lf 9150620974244193681436) (lf 68723570810925) (lf 68723570810925)) (node (lf 6510223393) (lf 1071960074803331132) (lf 6510223393) (lf 6510223393)) (lf 17249050813)) (node (node (lf 3154452519) (lf 1135032463510175844) (lf 3154452519) (lf 3154452519)) (node (lf 141300197728417) (lf 9150620994035402981440) (lf 141300197728417) (lf 141300197728417)) (node (lf 1108016365720846502) (lf 129753378816036) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 1157563659344150720))))) (node (node (node (node (node (lf 90117) (lf 3547567) (lf 90117) (lf 90117)) (node (lf 11342766215) (lf 1144040762276560998) (lf 11342766215) (lf 11342766215)) (node (lf 7121298999747529801888) (lf 1035945575461994582) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 66528037642343) (lf 103365904662576) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 900812293645844612) (lf 3293511) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1062952877763625100) (lf 123156845821996) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1679501) (lf 135800424022048) (lf 1679501) (lf 1679501)) (lf 110621361574202983892762670)) (node (node (lf 88520954929289) (lf 3441023) (lf 88520954929289) (lf 88520954929289)) (node (lf 1515699) (lf 9298167903037351002136) (lf 1515699) (lf 1515699)) (node (lf 1549304248285167640) (lf 78074721386510) (lf 1549304248285167640) (lf 1549304248285167640)) (lf 16712114357)) (node (node (lf 1318945) (lf 878300894658461736) (lf 1318945) (lf 1318945)) (node (lf 106115557187757) (lf 9372080982320913285148) (lf 106115557187757) (lf 106115557187757)) (node (lf 15101321377) (lf 1062957273595084868) (lf 15101321377) (lf 15101321377)) (lf 9445872513900345131196))) (node (node (node (lf 1597575) (lf 3195163) (lf 1597575) (lf 1597575)) (node (lf 57727112224777) (lf 10201464856) (lf 57727112224777) (lf 57727112224777)) (node (lf 11953940565910645915652) (lf 1035953266137808996) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 136904835899593) (lf 13959299142) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 9961593105863866925062) (lf 3244383) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1071961176731410598) (lf 136351925076026) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 16040845519) (lf 16577790056) (lf 16040845519) (lf 16040845519)) (lf 62129856913457)) (node (node (lf 1286173) (lf 1638595) (lf 1286173) (lf 1286173)) (node (lf 4362543157) (lf 756690506821730332) (lf 4362543157) (lf 4362543157)) (node (lf 15101288605) (lf 1062934183850901530) (lf 15101288605) (lf 15101288605)) (lf 8121131113)) (node (node (lf 123705863954585) (lf 107214061568046) (lf 123705863954585) (lf 123705863954585)) (node (lf 9298010295745849426076) (lf 109962437984296) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 8634112179769926238370) (lf 1071978766501003358) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 140203773386943))) (node (node (node (lf 1155205) (lf 3309873) (lf 1155205) (lf 1155205)) (node (lf 101716168319113) (lf 138548935098396) (lf 101716168319113) (lf 101716168319113)) (node (lf 1044949476249731208) (lf 78074721787918) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16846282987) (lf 8781650074967428808752) (lf 16846282987) (lf 16846282987))) (node (node (lf 10403111059) (lf 3195245) (lf 10403111059) (lf 10403111059)) (node (lf 11216124835161333661736) (lf 16913072252) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 123159329734856) (lf 738667313829806088) (lf 123159329734856) (lf 123159329734856)) (lf 111225898279994892218925104)) (node (node (lf 10805813389) (lf 878307490654584856) (lf 10805813389) (lf 10805813389)) (node (lf 16711688377) (lf 7822257242551085383708) (lf 16711688377) (lf 16711688377)) (node (lf 1135030265628426396) (lf 90169349292068) (lf 1135030265628426396) (lf 1135030265628426396)) (lf 8523833403)) (node (node (lf 55528088969251) (lf 1035935129564659776) (lf 55528088969251) (lf 55528088969251)) (node (lf 12819325087) (lf 8412580083304722071596) (lf 12819325087) (lf 12819325087)) (node (lf 134706081112293) (lf 114359544709146) (lf 134706081112293) (lf 134706081112293)) (lf 70927023611969))) (node (node (node (lf 10134610055) (lf 3350935) (lf 10134610055) (lf 10134610055)) (node (lf 59927477755949) (lf 105564391079976) (lf 59927477755949) (lf 59927477755949)) (node (lf 1925327) (lf 16577036358) (lf 1925327) (lf 1925327)) (node (lf 1135037413930598604) (lf 1153035862406725702) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 2080579607) (lf 3408249) (lf 2080579607) (lf 2080579607)) (node (lf 1466531) (lf 16643981424) (lf 1466531) (lf 1466531)) (node (lf 6376054855) (lf 103363220307976) (lf 6376054855) (lf 6376054855)) (lf 1728691)) (node (node (lf 88521357615247) (lf 1008892087766876188) (lf 88521357615247) (lf 88521357615247)) (node (lf 68723839311931) (lf 8265105201110486532124) (lf 68723839311931) (lf 68723839311931)) (node (lf 9371954918371161194654) (lf 17181016192) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 14020102025499227619388)) (node (node (lf 125906229469349) (lf 117660831318102) (lf 125906229469349) (lf 125906229469349)) (node (lf 96718788228421268019740704) (lf 9298023803242437673012) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 61029942616135) (lf 8191147090228696973344) (lf 61029942616135) (lf 61029942616135)) (lf 141304358969569)))) (node (node (node (node (lf 155655) (lf 3227913) (lf 155655) (lf 155655)) (node (lf 11745419399) (lf 1135043458626453624) (lf 11745419399) (lf 11745419399)) (node (lf 9445602264933327044768) (lf 1117018065336205412) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 62129454227497) (lf 129754184122416) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 122891) (lf 3342667) (lf 122891) (lf 122891)) (node (lf 34637904994319) (lf 139649520484396) (lf 34637904994319) (lf 34637904994319)) (node (lf 6376005711) (lf 1112518861070893088) (lf 6376005711) (lf 6376005711)) (lf 1144045712696983758)) (node (node (lf 101715631349897) (lf 10470121500) (lf 101715631349897) (lf 101715631349897)) (node (lf 2023609) (lf 1116976278525575192) (lf 2023609) (lf 2023609)) (node (lf 6376087579) (lf 1062927586781134862) (lf 6376087579) (lf 6376087579)) (lf 16443547861)) (node (node (lf 35736342749209) (lf 1116999921246863400) (lf 35736342749209) (lf 35736342749209)) (node (lf 103916399599773) (lf 900815593589293086) (lf 103916399599773) (lf 103916399599773)) (node (lf 15101206689) (lf 122055186694214) (lf 15101206689) (lf 15101206689)) (lf 70927023726655))) (node (node (node (lf 1335443) (lf 3326241) (lf 1335443) (lf 1335443)) (node (lf 89464347826474012186542088) (lf 86871887822876) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 8412634141899923931268) (lf 1117018059967430756) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1117020816129425608) (lf 122059750096976) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 113811198697607) (lf 3195235) (lf 113811198697607) (lf 113811198697607)) (node (lf 1071961176664227982) (lf 125357211287616) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1513271053890756686) (lf 1112516663926652988) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 70926084186217)) (node (node (lf 103914654638235) (lf 15033524320) (lf 103914654638235) (lf 103914654638235)) (node (lf 4362543129) (lf 900814493943431196) (lf 4362543129) (lf 4362543129)) (node (lf 15101239501) (lf 10738565152) (lf 15101239501) (lf 15101239501)) (lf 141303956283625)) (node (node (lf 123708011454621) (lf 1026927929504596020) (lf 123708011454621) (lf 123708011454621)) (node (lf 4362592303) (lf 1026913081534218280) (lf 4362592303) (lf 4362592303)) (node (lf 64328745951333) (lf 1153049057351958632) (lf 64328745951333) (lf 64328745951333)) (lf 9445881518900173848766))) (node (node (node (lf 1613957) (lf 3424565) (lf 1613957) (lf 1613957)) (node (lf 128105521225897) (lf 102265185058846) (lf 128105521225897) (lf 128105521225897)) (node (lf 745551) (lf 98417297686564) (lf 745551) (lf 745551)) (node (lf 68727060930661) (lf 882808885755805756) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 12147990681) (lf 3342701) (lf 12147990681) (lf 12147990681)) (node (lf 106114751766697) (lf 14362214486) (lf 106114751766697) (lf 106114751766697)) (node (lf 14430134419) (lf 76974941323272) (lf 14430134419) (lf 14430134419)) (lf 2023669)) (node (node (lf 1548445) (lf 1035935126880305176) (lf 1548445) (lf 1548445)) (node (lf 11585104751533025091634) (lf 9150422815860589019164) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 69825498701855) (lf 1062939681409040420) (lf 69825498701855) (lf 69825498701855)) (lf 16980598971)) (node (node (lf 55528894308389) (lf 123158725681248) (lf 55528894308389) (lf 55528894308389)) (node (lf 17114325151) (lf 109962706419756) (lf 17114325151) (lf 17114325151)) (node (lf 128108474179749) (lf 999883785980395546) (lf 128108474179749) (lf 128108474179749)) (lf 70926889525345))) (node (node (node (lf 1188963496369373188) (lf 3522881) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 130304007577765) (lf 123156577386536) (lf 130304007577765) (lf 130304007577765)) (node (lf 1925339) (lf 122055186899038) (lf 1925339) (lf 1925339)) (node (lf 9298226494919463764140) (lf 1071986461069115462) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 14429659287) (lf 3539321) (lf 14429659287) (lf 14429659287)) (node (lf 11363716799950966136882) (lf 139654620758136) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 135254360342678) (lf 127552476479496) (lf 135254360342678) (lf 135254360342678)) (lf 8121131109)) (node (node (lf 122606352326799) (lf 1116999920441557020) (lf 122606352326799) (lf 122606352326799)) (node (lf 68723570860077) (lf 9298167905236374257692) (lf 68723570860077) (lf 68723570860077)) (node (lf 1843297) (lf 1044931879969292336) (lf 1843297) (lf 1843297)) (lf 16980599021)) (node (node (lf 6641602578041397330052) (lf 123158389456992) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 106115691323553) (lf 109963645943866) (lf 106115691323553) (lf 106115691323553)) (node (lf 108203214782563847118798886) (lf 8781587015776552484896) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 141304224751809)))) (node (node (node (node (lf 1106053) (lf 3162383) (lf 1106053) (lf 1106053)) (node (lf 1384489) (lf 92369177608216) (lf 1384489) (lf 1384489)) (node (lf 811075) (lf 9371954913417183887446) (lf 811075) (lf 811075)) (node (lf 13282160193960349040680) (lf 122058407919676) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 1269899) (lf 3260753) (lf 1269899) (lf 1269899)) (node (lf 97318524477583) (lf 138550143057966) (lf 97318524477583) (lf 97318524477583)) (node (lf 7449731143) (lf 12013928496) (lf 7449731143) (lf 7449731143)) (lf 1144045712428351662)) (node (node (lf 50031738740763) (lf 13087604776) (lf 50031738740763) (lf 50031738740763)) (node (lf 1564839) (lf 7895918118056491204636) (lf 1564839) (lf 1564839)) (node (lf 1794203) (lf 738675010679635994) (lf 1794203) (lf 1794203)) (lf 1040503)) (node (node (lf 10625756950164884652056) (lf 837764098019508268) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 139101174472885) (lf 1116979577060458526) (lf 139101174472885) (lf 139101174472885)) (node (lf 6913040483) (lf 140746884644934) (lf 6913040483) (lf 6913040483)) (lf 141304358985967))) (node (node (node (lf 1089541) (lf 3408169) (lf 1089541) (lf 1089541)) (node (lf 92919941079177) (lf 13423050780) (lf 92919941079177) (lf 92919941079177)) (node (lf 12027736546106338197510) (lf 1144050653250650224) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1117020815994978472) (lf 129757271130206) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 927837190347636870) (lf 3539301) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 35737416622121) (lf 138551351017536) (lf 35737416622121) (lf 35737416622121)) (node (lf 1513271053890756686) (lf 1112518864292118608) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 70926084186161)) (node (node (lf 1286299) (lf 15436636262) (lf 1286299) (lf 1286299)) (node (lf 8120639513) (lf 774704905331245084) (lf 8120639513) (lf 8120639513)) (node (lf 16980385949) (lf 999887087602483232) (lf 16980385949) (lf 16980385949)) (lf 9445854497302812360888)) (node (node (lf 1008911880453079196) (lf 1144021519816441908) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 8523341883) (lf 9298194933431208296488) (lf 8523341883) (lf 8523341883)) (node (lf 59930162274341) (lf 87970459942926) (lf 59930162274341) (lf 59930162274341)) (lf 70927023841393))) (node (node (node (lf 4764803079) (lf 3408183) (lf 4764803079) (lf 4764803079)) (node (lf 8560118009301034123428) (lf 125354929586206) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 12175328519692063621130) (lf 2023564) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 13429788193594314408036) (lf 8707800059272789360708) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 14295670937) (lf 3309935) (lf 14295670937) (lf 14295670937)) (node (lf 105564995961000) (lf 136354475212896) (lf 105564995961000) (lf 105564995961000)) (node (lf 14295916741) (lf 1062926487001071624) (lf 14295916741) (lf 14295916741)) (lf 2007219)) (node (node (lf 18144022454287) (lf 756690508633669660) (lf 18144022454287) (lf 18144022454287)) (node (lf 855787295844221082) (lf 1026930676673052700) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 105785658228184424664186958) (lf 12617613372) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 16846250171)) (node (node (lf 88255274378863047984037892) (lf 13423370352) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 70922862567473) (lf 9371954890327439704108) (lf 70922862567473) (lf 70922862567473)) (node (lf 134705543946405) (lf 103364830920736) (lf 134705543946405) (lf 134705543946405)) (lf 70926621089857))) (node (node (node (lf 1188972293469052932) (lf 3227973) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 103915460010125) (lf 136350717116456) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027432133) (lf 129754385711212) (lf 14027432133) (lf 14027432133)) (node (lf 69826572574827) (lf 8707863116264642429008) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 14429708439) (lf 3391869) (lf 14429708439) (lf 14429708439)) (node (lf 12685058213) (lf 810731503327019032) (lf 12685058213) (lf 12685058213)) (node (lf 5839167513) (lf 1071931485487415304) (lf 5839167513) (lf 5839167513)) (lf 8389566549)) (node (node (lf 122606218076303) (lf 864777999202385950) (lf 122606218076303) (lf 122606218076303)) (node (lf 68723839311925) (lf 9298185919634883772444) (lf 68723839311925) (lf 68723839311925)) (node (lf 70925010329681) (lf 103363488825404) (lf 70925010329681) (lf 70925010329681)) (lf 17249050869)) (node (node (lf 8412526040113556504708) (lf 1035953271707844708) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 106115557171361) (lf 1008911877164236864) (lf 106115557171361) (lf 106115557171361)) (node (lf 9076870068535266394278) (lf 11006427172) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 1157564759124410560)))) (node (node (node (node (lf 1597573) (lf 3293455) (lf 1597573) (lf 1597573)) (node (lf 26940786647049) (lf 105563317338136) (lf 26940786647049) (lf 26940786647049)) (node (lf 1613893) (lf 9371972933313251541088) (lf 1613893) (lf 1613893)) (node (lf 128108608659625) (lf 114362363281476) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 918828892453707914) (lf 3227993) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 131403519221903) (lf 138550545711156) (lf 131403519221903) (lf 131403519221903)) (node (lf 7449731087) (lf 16577495108) (lf 7449731087) (lf 7449731087)) (lf 62129856946257)) (node (node (lf 6862900449933387776138) (lf 13087752250) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 2023591) (lf 6862945485923151052828) (lf 2023591) (lf 2023591)) (node (lf 14698569883) (lf 84671791153178) (lf 14698569883) (lf 14698569883)) (lf 2089207)) (node (node (lf 88521357631641) (lf 1026927928967725100) (lf 88521357631641) (lf 88521357631641)) (node (lf 139100905971885) (lf 8412580081105698816040) (lf 139100905971885) (lf 139100905971885)) (node (lf 15369789603) (lf 1071971069919608912) (lf 15369789603) (lf 15369789603)) (lf 141304358887615))) (node (node (node (lf 9463472261) (lf 3522863) (lf 9463472261) (lf 9463472261)) (node (lf 128104447402121) (lf 125354795368476) (lf 128104447402121) (lf 128104447402121)) (node (lf 128106595131529) (lf 12013600776) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040960235) (lf 8560172052492199690288) (lf 16040960235) (lf 16040960235))) (node (node (lf 10109185075051814371347) (lf 3539303) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 62126769446957) (lf 15302459492) (lf 62126769446957) (lf 62126769446957)) (node (lf 1008921229322191048) (lf 1112519965414375528) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 62129454063665)) (node (node (lf 10805813389) (lf 16644595832) (lf 10805813389) (lf 10805813389)) (node (lf 12416622745) (lf 6862972507520915324956) (lf 12416622745) (lf 12416622745)) (node (lf 1008926177527169180) (lf 1153009474933358624) (lf 1008926177527169180) (lf 1008926177527169180)) (lf 2056315)) (node (node (lf 15235063971) (lf 1144021520219095098) (lf 15235063971) (lf 15235063971)) (node (lf 12953575599) (lf 7084360466799689891884) (lf 12953575599) (lf 12953575599)) (node (lf 128108474425509) (lf 8781587005880947834894) (lf 128108474425509) (lf 128108474425509)) (lf 70927023808609))) (node (node (node (lf 4765048839) (lf 3359035) (lf 4765048839) (lf 4765048839)) (node (lf 8560118009301034107016) (lf 94569274638376) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1925325) (lf 135802303643708) (lf 1925325) (lf 1925325)) (node (lf 139104127639781) (lf 9445795923012080205892) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 954862087519273106) (lf 3359091) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 417827) (lf 15301738596) (lf 417827) (lf 417827)) (node (lf 1745093) (lf 84671522357256) (lf 1745093) (lf 1745093)) (lf 2056403)) (node (node (lf 34636831121423) (lf 109964250284060) (lf 34636831121423) (lf 34636831121423)) (node (lf 1126004372998078618) (lf 1135017067730141212) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 123710025097375) (lf 14899314782) (lf 123710025097375) (lf 123710025097375)) (lf 70926889607277)) (node (node (lf 99517413499043) (lf 1135023667417153620) (lf 99517413499043) (lf 99517413499043)) (node (lf 70922862469153) (lf 109962840637486) (lf 70922862469153) (lf 70922862469153)) (node (lf 9003056068993060733092) (lf 129753110380576) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 116061638501487749844697152))) (node (node (node (lf 110511187370117) (lf 3162439) (lf 110511187370117) (lf 110511187370117)) (node (lf 846773498580074636) (lf 105564659515436) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1679557) (lf 140749501988992) (lf 1679557) (lf 1679557)) (node (lf 69826438324327) (lf 8781713150650979549278) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 2214797321) (lf 3539325) (lf 2214797321) (lf 2214797321)) (node (lf 9002857885867424759972) (lf 963853890657894424) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8120967253) (lf 738668413609869326) (lf 8120967253) (lf 8120967253)) (lf 7852433461)) (node (node (lf 8191075032088930599054) (lf 1116979578335592478) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 68723570810909) (lf 1116978477548830748) (lf 68723570810909) (lf 68723570810909)) (node (lf 8657838113) (lf 107761535336516) (lf 8657838113) (lf 8657838113)) (lf 16980549869)) (node (node (lf 6912548903) (lf 1144039662764933220) (lf 6912548903) (lf 6912548903)) (node (lf 106115288670369) (lf 1116998268758130752) (lf 106115288670369) (lf 106115288670369)) (node (lf 1908841) (lf 8707655926492527198244) (lf 1908841) (lf 1908841)) (lf 3162371))))) (node (node (node (node (node (lf 155653) (lf 3383707) (lf 155653) (lf 155653)) (node (lf 15503532199) (lf 136352529055856) (lf 15503532199) (lf 15503532199)) (node (lf 9445602264933595545776) (lf 123158725001312) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 62129454243881) (lf 107763951239216) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 7379454317793297612932) (lf 3342663) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 8707709976289488437388) (lf 11543642156) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15906480269) (lf 1112503467907874848) (lf 15906480269) (lf 15906480269)) (lf 140203773485231)) (node (node (lf 10805780617) (lf 3473791) (lf 10805780617) (lf 10805780617)) (node (lf 1564857) (lf 9371954879332323426328) (lf 1564857) (lf 1564857)) (node (lf 1549304248956272664) (lf 936826797214531598) (lf 1549304248956272664) (lf 1549304248956272664)) (lf 16980549861)) (node (node (lf 18144022470681) (lf 1026927928699289640) (lf 18144022470681) (lf 18144022470681)) (node (lf 106115557187741) (lf 7895981169550786134046) (lf 106115557187741) (lf 106115557187741)) (node (lf 141302345490641) (lf 1071964472849842244) (lf 141302345490641) (lf 141302345490641)) (lf 2089087))) (node (node (node (lf 1204363) (lf 3178785) (lf 1204363) (lf 1204363)) (node (lf 57727649128457) (lf 136349643374616) (lf 57727649128457) (lf 57727649128457)) (node (lf 125907840344261) (lf 9150621013826612281444) (lf 125907840344261) (lf 125907840344261)) (node (lf 136904835899561) (lf 14898937926) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 9961593105864873598986) (lf 3277151) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 1071953480082833550) (lf 138550948364346) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14966972559) (lf 16577822828) (lf 14966972559) (lf 14966972559)) (lf 70926084202577)) (node (node (lf 33537319477275) (lf 14228217940) (lf 33537319477275) (lf 33537319477275)) (node (lf 3825639465) (lf 9150341751067296202780) (lf 3825639465) (lf 3825639465)) (node (lf 16980336853) (lf 1071941383105658906) (lf 16980336853) (lf 16980336853)) (lf 8658034793)) (node (node (lf 123708011454623) (lf 878304193998700596) (lf 123708011454623) (lf 123708011454623)) (node (lf 9298023808193998979228) (lf 1117002670025932840) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1876069) (lf 1153043559793819742) (lf 1876069) (lf 1876069)) (lf 9445881521099734106334))) (node (node (node (lf 11074117765) (lf 3326257) (lf 11074117765) (lf 11074117765)) (node (lf 128105521160357) (lf 139648446742556) (lf 128105521160357) (lf 128105521160357)) (node (lf 127556839309448) (lf 135799216635918) (lf 127556839309448) (lf 127556839309448)) (node (lf 1126030764565946594) (lf 8707908134668730171440) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 14161240211) (lf 3244397) (lf 14161240211) (lf 14161240211)) (node (lf 97318524526761) (lf 17047289982) (lf 97318524526761) (lf 97318524526761)) (node (lf 5839167571) (lf 9396355080) (lf 5839167571) (lf 5839167571)) (lf 1007733)) (node (node (lf 12684894365) (lf 963877532842246168) (lf 12684894365) (lf 12684894365)) (node (lf 12416524441) (lf 8264979100320919928860) (lf 12416524441) (lf 12416524441)) (node (lf 1826911) (lf 936838891842437156) (lf 1826911) (lf 1826911)) (lf 17114833147)) (node (node (lf 55528894275619) (lf 107215269527616) (lf 55528894275619) (lf 55528894275619)) (node (lf 17114325179) (lf 864785693971841068) (lf 17114325179) (lf 17114325179)) (node (lf 130307766132933) (lf 122056126218266) (lf 130307766132933) (lf 130307766132933)) (lf 70926889590897))) (node (node (node (lf 11208351879) (lf 3375425) (lf 11208351879) (lf 11208351879)) (node (lf 59927477723173) (lf 13423149096) (lf 59927477723173) (lf 59927477723173)) (node (lf 1695883) (lf 114361222922320) (lf 1695883) (lf 1695883)) (node (lf 1135037413930598572) (lf 1062971565098647622) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 5838725143) (lf 3424633) (lf 5838725143) (lf 5838725143)) (node (lf 1466515) (lf 16912449648) (lf 1466515) (lf 1466515)) (node (lf 5839052823) (lf 9127378952) (lf 5839052823) (lf 5839052823)) (lf 9224480056518695862450)) (node (node (lf 88521357582479) (lf 1008913529384468508) (lf 88521357582479) (lf 88521357582479)) (node (lf 33539064504365) (lf 9150548916650155622428) (lf 33539064504365) (lf 33539064504365)) (node (lf 9371954918371161129118) (lf 882802293383659568) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 141304224768237)) (node (node (lf 99517413499013) (lf 1117010368419266646) (lf 99517413499013) (lf 99517413499013)) (node (lf 106115691421873) (lf 9371954894725486215220) (lf 106115691421873) (lf 106115691421873)) (node (lf 57731273252903) (lf 8560136014899087638560) (lf 57731273252903) (lf 57731273252903)) (lf 141304358969537)))) (node (node (node (node (lf 286727) (lf 3260681) (lf 286727) (lf 286727)) (node (lf 15503581351) (lf 1144052856904466556) (lf 15503581351) (lf 15503581351)) (node (lf 9445602263833815416992) (lf 126457259884646) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 66527500738601) (lf 140749300564016) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 221195) (lf 3178833) (lf 221195) (lf 221195)) (node (lf 61026184060943) (lf 102266258800686) (lf 61026184060943) (lf 61026184060943)) (node (lf 7449747535) (lf 1112519960582537248) (lf 7449747535) (lf 7449747535)) (lf 1144045712696983726)) (node (node (lf 828750302635278472) (lf 13087506460) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1564851) (lf 1143997876692451352) (lf 1564851) (lf 1564851)) (node (lf 1827035) (lf 1071934786035892238) (lf 1827035) (lf 1827035)) (lf 16443547829)) (node (node (lf 53328528793625) (lf 1135014319756378152) (lf 53328528793625) (lf 53328528793625)) (node (lf 139100906021037) (lf 864777997390446622) (lf 139100906021037) (lf 139100906021037)) (node (lf 17248821409) (lf 127552744915014) (lf 17248821409) (lf 17248821409)) (lf 115457138711704186634747966))) (node (node (node (lf 1597587) (lf 3195173) (lf 1597587) (lf 1597587)) (node (lf 89464347826477860678582280) (lf 92369446043676) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 8412670172895966150788) (lf 1117019159479058534) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1117020816129425576) (lf 129756331606096) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 113811198828687) (lf 3375461) (lf 113811198828687) (lf 113811198828687)) (node (lf 1450033) (lf 126456722931776) (lf 1450033) (lf 1450033)) (node (lf 184724396580942) (lf 936856486645727300) (lf 184724396580942) (lf 184724396580942)) (lf 62129722695761)) (node (node (lf 10805813403) (lf 15033983072) (lf 10805813403) (lf 10805813403)) (node (lf 8120705081) (lf 7822194192156302082076) (lf 8120705081) (lf 8120705081)) (node (lf 16980386005) (lf 792721504743063584) (lf 16980386005) (lf 16980386005)) (lf 136905641238713)) (node (node (lf 123708011454617) (lf 107214464221236) (lf 123708011454617) (lf 123708011454617)) (node (lf 4362592287) (lf 9150611973642008690728) (lf 4362592287) (lf 4362592287)) (node (lf 59930430971973) (lf 1071986463082397804) (lf 59930430971973) (lf 59930430971973)) (lf 9408965512754617893054))) (node (node (node (lf 13221798021) (lf 3473717) (lf 13221798021) (lf 13221798021)) (node (lf 128104984289417) (lf 105563719991326) (lf 128104984289417) (lf 128104984289417)) (node (lf 876623) (lf 135800693030948) (lf 876623) (lf 876623)) (node (lf 62129722662957) (lf 1044938474622861372) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 14295474329) (lf 3211631) (lf 14295474329) (lf 14295474329)) (node (lf 864788446912544936) (lf 136353804124246) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 8043744303020015894674) (lf 936825697434468360) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 2056437)) (node (node (lf 12684861581) (lf 83572212760600) (lf 12684861581) (lf 12684861581)) (node (lf 94905178124558541550665754) (lf 9297996768450533867548) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 69825364451415) (lf 1071946880663797796) (lf 69825364451415) (lf 69825364451415)) (lf 17114816747)) (node (node (lf 55528894341157) (lf 125357748936804) (lf 55528894341157) (lf 55528894341157)) (node (lf 1581121) (lf 1117002670294368300) (lf 1581121) (lf 1581121)) (node (lf 134706081079493) (lf 8781587012478017601562) (lf 134706081079493) (lf 134706081079493)) (lf 70926889525313))) (node (node (node (lf 1188972292462395396) (lf 3547567) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 103915728511117) (lf 125355600674856) (lf 103915728511117) (lf 103915728511117)) (node (lf 1794187) (lf 135804585345118) (lf 1794187) (lf 1794187)) (node (lf 1135037413527748780) (lf 1153051255569743942) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 10671546515) (lf 3187075) (lf 10671546515) (lf 10671546515)) (node (lf 11363716797751741530148) (lf 139654889193596) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 135254830145686) (lf 129751499767816) (lf 135254830145686) (lf 135254830145686)) (lf 8121131093)) (node (node (lf 122608365609119) (lf 1134992877333479452) (lf 122608365609119) (lf 122608365609119)) (node (lf 68723570860061) (lf 9371954881531346681884) (lf 68723570860061) (lf 68723570860061)) (node (lf 6510338129) (lf 1062946278478807088) (lf 6510338129) (lf 6510338129)) (lf 139105067180221)) (node (node (lf 8412526040113757855906) (lf 1117015865977405536) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 141300197744817) (lf 8486529196882861523002) (lf 141300197744817) (lf 141300197744817)) (node (lf 131407277777123) (lf 8707863089876363362336) (lf 131407277777123) (lf 131407277777123)) (lf 141304224555201)))) (node (node (node (node (lf 1138821) (lf 3211535) (lf 1138821) (lf 1138821)) (node (lf 22542605918217) (lf 94568200896536) (lf 22542605918217) (lf 22542605918217)) (node (lf 1614019) (lf 1026938370301657174) (lf 1614019) (lf 1614019)) (node (lf 13282196226605860028456) (lf 129754989428796) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 774704907278172292) (lf 3293521) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 131403519221927) (lf 139649654702126) (lf 131403519221927) (lf 131403519221927)) (node (lf 5302181903) (lf 16577331248) (lf 5302181903) (lf 5302181903)) (lf 9372022478413690945710)) (node (node (lf 85232590831888008332066826) (lf 13087637548) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1564823) (lf 8264852999531353325596) (lf 1564823) (lf 1564823)) (node (lf 14967070931) (lf 10335911962) (lf 14967070931) (lf 14967070931)) (lf 974951)) (node (node (lf 10625756967207516225564) (lf 109962706640940) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 106115557073053) (lf 900815594260381736) (lf 106115557073053) (lf 106115557073053)) (node (lf 106993846205060452603936802) (lf 999913475881549904) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (lf 141304358985951))) (node (node (node (lf 2483101701) (lf 3424553) (lf 2483101701) (lf 2483101701)) (node (lf 128104447402149) (lf 116558702215196) (lf 128104447402149) (lf 128104447402149)) (node (lf 98531217821735768159698950) (lf 1144052852273938544) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1925227) (lf 130856782774366) (lf 1925227) (lf 1925227))) (node (node (lf 927837191354310794) (lf 3359079) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 62125695688745) (lf 139650862661696) (lf 62125695688745) (lf 62125695688745)) (node (lf 184725470445649) (lf 1112519963803762768) (lf 184725470445649) (lf 184725470445649)) (lf 62129722499121)) (node (node (lf 103914386186381) (lf 1138800) (lf 103914386186381) (lf 103914386186381)) (node (lf 94300641436780481642561560) (lf 9150359765465805717532) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 16980287645) (lf 1044923083876270112) (lf 16980287645) (lf 16980287645)) (lf 1153058410315284664)) (node (node (lf 1008911880453079192) (lf 878307492936286266) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 4228243487) (lf 9371981909726180720680) (lf 4228243487) (lf 4228243487)) (node (lf 107598678076773038304280612) (lf 114358739402766) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 70927023841377))) (node (node (node (lf 1543626759) (lf 3424567) (lf 1543626759) (lf 1543626759)) (node (lf 8560081976655523119240) (lf 10604118046) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1695949) (lf 96766418903088) (lf 1695949) (lf 1695949)) (node (lf 13429734148749317144620) (lf 8707908145663846449220) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 14295670941) (lf 3441009) (lf 14295670941) (lf 14295670941)) (node (lf 105564995944616) (lf 138553498501216) (lf 105564995944616) (lf 105564995944616)) (node (lf 1745107) (lf 1071933686255829000) (lf 1745107) (lf 1745107)) (lf 2056439)) (node (node (lf 34636831121435) (lf 774704907143184412) (lf 34636831121435) (lf 34636831121435)) (node (lf 1126004373065261234) (lf 1035937875927810076) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 105784551419033653416149022) (lf 13154484292) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 16846119099)) (node (node (lf 88255274414894044227608580) (lf 138551888470140) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 70922862567457) (lf 9298185928430976794668) (lf 70922862567457) (lf 70922862567457)) (node (lf 9003074085041039229124) (lf 10737991712) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 70926620958785))) (node (node (node (lf 92919001325703) (lf 3260741) (lf 92919001325703) (lf 92919001325703)) (node (lf 130304812884133) (lf 138549740404776) (lf 130304812884133) (lf 130304812884133)) (node (lf 1712333) (lf 135805524869228) (lf 1712333) (lf 1712333)) (node (lf 69826572574823) (lf 8781650092559614853200) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 7895918115861830975622) (lf 3416479) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 134702859460773) (lf 8265006119719660945432) (lf 134702859460773) (lf 134702859460773)) (node (lf 8120967255) (lf 8781587002582412951560) (lf 8120967255) (lf 8120967255)) (lf 8389566517)) (node (node (lf 122606218043535) (lf 1008893187278503966) (lf 122606218043535) (lf 122606218043535)) (node (lf 68723839311917) (lf 9371972895929856196636) (lf 68723839311917) (lf 68723839311917)) (node (lf 53332689952801) (lf 1044938477039059004) (lf 53332689952801) (lf 53332689952801)) (lf 141304224719037)) (node (node (lf 8412526040113757855876) (lf 125357412712548) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 106115557105825) (lf 9298167925027583557696) (lf 106115557105825) (lf 106115557105825)) (node (lf 1108013067185963174) (lf 114360215797796) (lf 1108013067185963174) (lf 1108013067185963174)) (lf 1157564759124213952)))) (node (node (node (node (lf 1138823) (lf 3326223) (lf 1138823) (lf 1138823)) (node (lf 57727649128485) (lf 13423018008) (lf 57727649128485) (lf 57727649128485)) (node (lf 1459221260487139394) (lf 1135030259722092640) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 136904835915977) (lf 122058944790596) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 7527046286980775231620) (lf 3277145) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 131403384938639) (lf 105565599039546) (lf 131403384938639) (lf 131403384938639)) (node (lf 14966989007) (lf 2023494) (lf 14966989007) (lf 14966989007)) (lf 62129856946225)) (node (node (lf 8043492070650799079562) (lf 12886040640) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 2023575) (lf 900812294920142876) (lf 2023575) (lf 2023575)) (node (lf 16846119067) (lf 936833394284298266) (lf 16846119067) (lf 16846119067)) (lf 2023655)) (node (node (lf 106113677910173) (lf 107213927350316) (lf 106113677910173) (lf 106113677910173)) (node (lf 7084401006900703232156) (lf 963880282695057448) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 15772475619) (lf 1153035863212425296) (lf 15772475619) (lf 15772475619)) (lf 141304358756543))) (node (node (node (lf 1122437) (lf 3178801) (lf 1122437) (lf 1122437)) (node (lf 101716705222821) (lf 126454307012636) (lf 101716705222821) (lf 101716705222821)) (node (lf 128107132035209) (lf 16577003528) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906726115) (lf 8707746005082144538672) (lf 15906726115) (lf 15906726115))) (node (node (lf 1237139) (lf 3228009) (lf 1237139) (lf 1237139)) (node (lf 62126769446953) (lf 15436677222) (lf 62126769446953) (lf 62126769446953)) (node (lf 114912791199944) (lf 1153057309863182440) (lf 114912791199944) (lf 114912791199944)) (lf 70926083956785)) (node (node (lf 12684894365) (lf 16912572540) (lf 12684894365) (lf 12684894365)) (node (lf 16711622837) (lf 900815593455075356) (lf 16711622837) (lf 16711622837)) (node (lf 1135030266031145116) (lf 11007000612) (lf 1135030266031145116) (lf 1135030266031145116)) (lf 8523849851)) (node (node (lf 15235080355) (lf 109964250579008) (lf 15235080355) (lf 15235080355)) (node (lf 12953575583) (lf 9297969755648862617644) (lf 12953575583) (lf 12953575583)) (node (lf 130307497681093) (lf 87971265249306) (lf 130307497681093) (lf 130307497681093)) (lf 70927023808577))) (node (node (node (lf 9597689991) (lf 3391803) (lf 9597689991) (lf 9597689991)) (node (lf 1417261) (lf 95668786282536) (lf 1417261) (lf 1417261)) (node (lf 1679499) (lf 107764153155652) (lf 1679499) (lf 1679499)) (node (lf 130307900350637) (lf 999913472794427462) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 954862087250788484) (lf 3391859) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 417811) (lf 136354743648356) (lf 417811) (lf 417811)) (node (lf 2007253) (lf 87970057289736) (lf 2007253) (lf 2007253)) (lf 2056371)) (node (node (lf 52229017165839) (lf 954848892238331932) (lf 52229017165839) (lf 52229017165839)) (node (lf 1548349) (lf 8412670146501176623132) (lf 1548349) (lf 1548349)) (node (lf 140202833862815) (lf 15570403432) (lf 140202833862815) (lf 140202833862815)) (lf 70926889492541)) (node (node (lf 125906229436579) (lf 1008923977362178134) (lf 125906229436579) (lf 125906229436579)) (node (lf 96716463925156082222497824) (lf 1008901981559586862) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 9003074083391570215076) (lf 130852622024736) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 141304359002361))) (node (node (node (lf 110512261243017) (lf 3211591) (lf 110512261243017) (lf 110512261243017)) (node (lf 1062952877965025444) (lf 13423181868) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 15906480325) (lf 140754065391744) (lf 15906480325) (lf 15906480325)) (node (lf 69826438291503) (lf 8781713156148537688168) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 3825475609) (lf 3359103) (lf 3825475609) (lf 3825475609)) (node (lf 466983) (lf 9371909843336049639448) (lf 466983) (lf 466983)) (node (lf 6510256153) (lf 9530605582) (lf 6510256153) (lf 6510256153)) (lf 16980582645)) (node (node (lf 8191210140627843104918) (lf 1116999920575774750) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 68723570745373) (lf 1134992876326748188) (lf 68723570745373) (lf 68723570745373)) (node (lf 70925010214945) (lf 936856484028481604) (lf 70925010214945) (lf 70925010214945)) (lf 139104664527037)) (node (node (lf 6912598055) (lf 126456924340326) (lf 6912598055) (lf 6912598055)) (node (lf 141300197695665) (lf 1135012667536048192) (lf 141300197695665) (lf 141300197695665)) (node (lf 62129454243941) (lf 8560226089090658467876) (lf 62129454243941) (lf 62129454243941)) (lf 3195139))))) (node (node (node (node (node (lf 286725) (lf 3178761) (lf 286725) (lf 286725)) (node (lf 11745419427) (lf 138551552344176) (lf 11745419427) (lf 11745419427)) (node (lf 9445602264933595545760) (lf 1035953272043389028) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 66527500754985) (lf 11811733552) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 900812294652502150) (lf 3162443) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 1433647) (lf 136350985551916) (lf 1433647) (lf 1433647)) (node (lf 1695823) (lf 1112511164489383968) (lf 1695823) (lf 1695823)) (lf 140203773452463)) (node (node (lf 12416458905) (lf 3309953) (lf 12416458905) (lf 12416458905)) (node (lf 1515687) (lf 1026904285441196056) (lf 1515687) (lf 1515687)) (node (lf 1549304248956256280) (lf 999877191997833230) (lf 1549304248956256280) (lf 1549304248956256280)) (lf 16980549845)) (node (node (lf 35736342749213) (lf 1035935127954047016) (lf 35736342749213) (lf 35736342749213)) (node (lf 103916399665325) (lf 8264916051025648255006) (lf 103916399665325) (lf 103916399665325)) (node (lf 141302345490593) (lf 1153029266142658628) (lf 141302345490593) (lf 141302345490593)) (lf 70927023825007))) (node (node (node (lf 1335435) (lf 3211553) (lf 1335435) (lf 1335435)) (node (lf 89464347826477860678582308) (lf 138548666662936) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 125908377215173) (lf 9298194966416557129828) (lf 125908377215173) (lf 125908377215173)) (node (lf 128108474212521) (lf 15838576710) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 81605370723245044522893318) (lf 3318163) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 1071961176731410574) (lf 117660629778496) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 16040714383) (lf 16577839214) (lf 16040714383) (lf 16040714383)) (lf 70926084202545)) (node (node (lf 10805813403) (lf 14228676692) (lf 10805813403) (lf 10805813403)) (node (lf 8120639541) (lf 9297915703657241051164) (lf 8120639541) (lf 8120639541)) (node (lf 14698586269) (lf 1153006176398475290) (lf 14698586269) (lf 14698586269)) (lf 8121032761)) (node (node (lf 106113677893785) (lf 878307492533633076) (lf 106113677893785) (lf 106113677893785)) (node (lf 1564735) (lf 9371954888128416448552) (lf 1564735) (lf 1564735)) (node (lf 59930430972003) (lf 1062977064804384872) (lf 59930430972003) (lf 59930430972003)) (lf 9445881521099734106302))) (node (node (node (lf 13221601413) (lf 3375413) (lf 13221601413) (lf 13221601413)) (node (lf 128104447385737) (lf 92369580261406) (lf 128104447385737) (lf 128104447385737)) (node (lf 127557309112456) (lf 135800021942298) (lf 127557309112456) (lf 127557309112456)) (node (lf 1941613) (lf 8781695110963702595632) (lf 1941613) (lf 1941613))) (node (node (lf 12147957907) (lf 3260781) (lf 12147957907) (lf 12147957907)) (node (lf 106114751783085) (lf 14227996756) (lf 106114751783085) (lf 106114751783085)) (node (lf 14430150867) (lf 792710509358350344) (lf 14430150867) (lf 14430150867)) (lf 1007715)) (node (node (lf 12684861581) (lf 1008913529116033048) (lf 12684861581) (lf 12684861581)) (node (lf 16711622825) (lf 8412553052910864777244) (lf 16711622825) (lf 16711622825)) (node (lf 69825498701911) (lf 999889286625738788) (lf 69825498701911) (lf 69825498701911)) (lf 16980599019)) (node (node (lf 29140078370853) (lf 1116999922857476160) (lf 29140078370853) (lf 29140078370853)) (node (lf 12819226783) (lf 9298023798844391161900) (lf 12819226783) (lf 12819226783)) (node (lf 130307766132901) (lf 129752707727386) (lf 130307766132901) (lf 130307766132901)) (lf 70926889590881))) (node (node (node (lf 747680011046158471) (lf 3408193) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 103915728511141) (lf 116559507521576) (lf 103915728511141) (lf 103915728511141)) (node (lf 1794243) (lf 135803645821008) (lf 1794243) (lf 1794243)) (node (lf 1067481769849749676) (lf 1071978764487606342) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10671562903) (lf 3449251) (lf 10671562903) (lf 10671562903)) (node (lf 1482805) (lf 17046683760) (lf 1482805) (lf 1482805)) (node (lf 135254830145746) (lf 114358336749576) (lf 135254830145746) (lf 135254830145746)) (lf 2007157)) (node (node (lf 122606352326807) (lf 85771236016156) (lf 122606352326807) (lf 122606352326807)) (node (lf 68723570860085) (lf 9371909845535072895004) (lf 68723570860085) (lf 68723570860085)) (node (lf 9371954918370892693662) (lf 96766419058736) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 17249050875)) (node (node (lf 125906229502117) (lf 1144031966183538774) (lf 125906229502117) (lf 125906229502117)) (node (lf 106115691421857) (lf 864793390553235514) (lf 106115691421857) (lf 106115691421857)) (node (lf 61029808365639) (lf 9445615759235775758368) (lf 61029808365639) (lf 61029808365639)) (lf 141304358772929)))) (node (node (node (node (lf 548871) (lf 3293449) (lf 548871) (lf 548871)) (node (lf 15503515783) (lf 85772107743256) (lf 15503515783) (lf 15503515783)) (node (lf 565315) (lf 1117019164847833190) (lf 565315) (lf 565315)) (node (lf 66528037642281) (lf 12617039932) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1155211) (lf 3211601) (lf 1155211) (lf 1155211)) (node (lf 11142112670088899641358) (lf 125356003328046) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 5436465167) (lf 16577232932) (lf 5436465167) (lf 5436465167)) (lf 1076488969238724782)) (node (node (lf 1269787) (lf 10604339230) (lf 1269787) (lf 1269787)) (node (lf 1466535) (lf 9372062965723380514840) (lf 1466535) (lf 1466535)) (node (lf 1794259) (lf 1152999579328708622) (lf 1794259) (lf 1794259)) (lf 16443416757)) (node (node (lf 53330676293663) (lf 1144021519011135528) (lf 53330676293663) (lf 53330676293663)) (node (lf 106115557138605) (lf 109961766895646) (lf 106115557138605) (lf 106115557138605)) (node (lf 141302345375905) (lf 129751768203334) (lf 141302345375905) (lf 141302345375905)) (lf 115457138711704186634616894))) (node (node (node (lf 1597603) (lf 3309861) (lf 1597603) (lf 1597603)) (node (lf 89464347826477860678565896) (lf 94568469331996) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 12027736550504854511682) (lf 1144040757645934694) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1049465172316979368) (lf 130855843250256) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 783713206178758790) (lf 3391845) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 26941189365801) (lf 12885819456) (lf 26941189365801) (lf 26941189365801)) (node (lf 184725470322766) (lf 1071964475467087940) (lf 184725470322766) (lf 184725470322766)) (lf 62129722695729)) (node (node (lf 10537361549) (lf 15301959780) (lf 10537361549) (lf 10537361549)) (node (lf 3825541145) (lf 8264916049926136627228) (lf 3825541145) (lf 3825541145)) (node (lf 15101239453) (lf 87970326036512) (lf 15101239453) (lf 15101239453)) (lf 141303956185273)) (node (node (lf 864779649745649816) (lf 1116999922052169780) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 8523358271) (lf 1035920280788975656) (lf 8523358271) (lf 8523358271)) (node (lf 59930430971941) (lf 1153051256375214188) (lf 59930430971941) (lf 59930430971941)) (lf 2105473))) (node (node (node (lf 1105927) (lf 3522869) (lf 1105927) (lf 1105927)) (node (lf 128105521160329) (lf 117658348077086) (lf 128105521160329) (lf 128105521160329)) (node (lf 647179) (lf 1146931) (lf 647179) (lf 647179)) (node (lf 68727060930605) (lf 1062952873400778812) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 12147957893) (lf 3244399) (lf 12147957893) (lf 12147957893)) (node (lf 97318457409704) (lf 139652339056726) (lf 97318457409704) (lf 97318457409704)) (node (lf 1744981) (lf 999876092217769992) (lf 1744981) (lf 1744981)) (lf 2007267)) (node (node (lf 1302559) (lf 107212585173016) (lf 1302559) (lf 1302559)) (node (lf 11585104751532957909018) (lf 9371783744745506291740) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 52232909938719) (lf 1153011673956614180) (lf 52232909938719) (lf 52232909938719)) (lf 17114816731)) (node (node (lf 88253503491431971867082756) (lf 126457260564582) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 35738222010417) (lf 8265105209906579554348) (lf 35738222010417) (lf 35738222010417)) (node (lf 134706081079461) (lf 90170691190816) (lf 134706081079461) (lf 134706081079461)) (lf 70926889394241))) (node (node (node (lf 9740061028098481635332) (lf 3178821) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 130304812916909) (lf 126455112319016) (lf 130304812916909) (lf 130304812916909)) (node (lf 1925259) (lf 127555362455656) (lf 1925259) (lf 1925259)) (node (lf 1957999) (lf 1153052355081388102) (lf 1957999) (lf 1957999))) (node (node (lf 14429642899) (lf 3219847) (lf 14429642899) (lf 14429642899)) (node (lf 12685090997) (lf 7084252369413516525592) (lf 12685090997) (lf 12685090997)) (node (lf 6510272597) (lf 130851011411976) (lf 6510272597) (lf 6510272597)) (lf 8121131061)) (node (node (lf 87421577519247) (lf 1135014318951071772) (lf 87421577519247) (lf 87421577519247)) (node (lf 35738221977645) (lf 8486529180390187106332) (lf 35738221977645) (lf 35738221977645)) (node (lf 8657838175) (lf 1071953477733564464) (lf 8657838175) (lf 8657838175)) (lf 16980598973)) (node (node (lf 8412490009117514285188) (lf 1135030264486920288) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 141300197744801) (lf 9298194943326812946490) (lf 141300197744801) (lf 141300197744801)) (node (lf 131407277777063) (lf 9445777888822361391136) (lf 131407277777063) (lf 131407277777063)) (lf 141303956119745)))) (node (node (node (node (lf 1204357) (lf 3244303) (lf 1204357) (lf 1204357)) (node (lf 26940786663433) (lf 98966247473176) (lf 26940786663433) (lf 26940786663433)) (node (lf 1728707) (lf 1035945569556414550) (lf 1728707) (lf 1728707)) (node (lf 136904835916005) (lf 140750105870396) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 918820095354028164) (lf 3342673) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 105015240155279) (lf 102266661453876) (lf 105015240155279) (lf 105015240155279)) (node (lf 7449862223) (lf 16577429564) (lf 7449862223) (lf 7449862223)) (lf 62129856946281)) (node (node (lf 102815008792731) (lf 13087653934) (lf 102815008792731) (lf 102815008792731)) (node (lf 2023615) (lf 8412426952121298173980) (lf 2023615) (lf 2023615)) (node (lf 16846151899) (lf 792718206208180250) (lf 16846151899) (lf 16846151899)) (lf 974935)) (node (node (lf 10625756967207516225560) (lf 1008900883859898412) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 139101174472877) (lf 9297996775047603634216) (lf 139101174472877) (lf 139101174472877)) (node (lf 15504023779) (lf 1044949472155336784) (lf 15504023779) (lf 15504023779)) (lf 141304358985919))) (node (node (node (lf 4630585349) (lf 3457321) (lf 4630585349) (lf 4630585349)) (node (lf 97318121824393) (lf 117658213859356) (lf 97318121824393) (lf 97318121824393)) (node (lf 128107132035269) (lf 98415687041032) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449976939) (lf 140752387571806) (lf 7449976939) (lf 7449976939))) (node (node (lf 7600842271574514024582) (lf 3408231) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 62126769446959) (lf 14228717652) (lf 62126769446959) (lf 62126769446959)) (node (lf 123709085556937) (lf 1112516666208354398) (lf 123709085556937) (lf 123709085556937)) (lf 70926084153425)) (node (node (lf 10537361549) (lf 1597552) (lf 10537361549) (lf 10537361549)) (node (lf 12953526453) (lf 9297933718055750565916) (lf 12953526453) (lf 12953526453)) (node (lf 16980222109) (lf 1062937482385784864) (lf 16980222109) (lf 16980222109)) (lf 1121531563521933496)) (node (node (lf 1008911880453062808) (lf 107214866874426) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 8523341871) (lf 1116985074618597416) (lf 8523341871) (lf 8523341871)) (node (lf 130307766132963) (lf 8191291195521168441358) (lf 130307766132963) (lf 130307766132963)) (lf 70927023841345))) (node (node (node (lf 4764852231) (lf 3522871) (lf 4764852231) (lf 4764852231)) (node (lf 8560118005452542083208) (lf 136350046027806) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1679555) (lf 96766419460144) (lf 1679555) (lf 1679555)) (node (lf 13429788193594314407980) (lf 9445777908613570691140) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 810733705035399300) (lf 3457393) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 434227) (lf 139653010145376) (lf 434227) (lf 434227)) (node (lf 14295916741) (lf 1152998479548645384) (lf 14295916741) (lf 14295916741)) (lf 2023651)) (node (node (lf 52229017165851) (lf 837755301926486044) (lf 52229017165851) (lf 52229017165851)) (node (lf 9224227824150620029082) (lf 109961632677916) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 105785658228184424395685918) (lf 1146950) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 9372081034554964132026)) (node (node (lf 95119098552483) (lf 139651400097918) (lf 95119098552483) (lf 95119098552483)) (node (lf 35737953509409) (lf 9371972904725949218860) (lf 35737953509409) (lf 35737953509409)) (node (lf 9003074085041039229092) (lf 114359947362336) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 70926084087873))) (node (node (node (lf 110511187370119) (lf 3293509) (lf 110511187370119) (lf 110511187370119)) (node (lf 130303739076749) (lf 95669054717996) (lf 130303739076749) (lf 130303739076749)) (node (lf 15906513101) (lf 130853897338990) (lf 15906513101) (lf 15906513101)) (node (lf 62129856897071) (lf 9445777915210640457808) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1253401) (lf 3441021) (lf 1253401) (lf 1253401)) (node (lf 16443220149) (lf 954846691403137048) (lf 16443220149) (lf 16443220149)) (node (lf 6510272537) (lf 8781713103371979554824) (lf 6510272537) (lf 6510272537)) (lf 7852564565)) (node (node (lf 122608365592719) (lf 1035914785042776094) (lf 122608365592719) (lf 122608365592719)) (node (lf 68723839311901) (lf 1035913683719208988) (lf 68723839311901) (lf 68723839311901)) (node (lf 8657838161) (lf 1062952875548573756) (lf 8657838161) (lf 8657838161)) (lf 17249050861)) (node (node (lf 1368103) (lf 1117018065000661092) (lf 1368103) (lf 1368103)) (node (lf 141300197728433) (lf 9371954901322555981888) (lf 141300197728433) (lf 141300197728433)) (node (lf 1108016365787996326) (lf 127554355527716) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 1157564758855778496)))) (node (node (node (node (lf 1204359) (lf 3391763) (lf 1204359) (lf 1204359)) (node (lf 31338833158153) (lf 123155503644696) (lf 31338833158153) (lf 31338833158153)) (node (lf 1459212463387459588) (lf 1144037459111051360) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 136904835915945) (lf 129755526299716) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1171471) (lf 3162463) (lf 1171471) (lf 1171471)) (node (lf 131404458745999) (lf 123157785346106) (lf 131404458745999) (lf 131404458745999)) (node (lf 16040730831) (lf 16577593424) (lf 16040730831) (lf 16040730831)) (lf 70926084202601)) (node (node (lf 8043618171440365453450) (lf 13087801408) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 9076653869361316282518) (lf 8412471988117571960860) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 15101288661) (lf 999883789067599898) (lf 15101288661) (lf 15101288661)) (lf 2023639)) (node (node (lf 123705863954589) (lf 1135001673426501676) (lf 123705863954589) (lf 123705863954589)) (node (lf 9298023808194401697964) (lf 1026930677478359080) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 15504007331) (lf 1044957168736731230) (lf 15504007331) (lf 15504007331)) (lf 140204578824415))) (node (node (node (lf 11074084997) (lf 3211569) (lf 11074084997) (lf 11074084997)) (node (lf 97318121808009) (lf 10469900316) (lf 97318121808009) (lf 97318121808009)) (node (lf 127557309112516) (lf 78074721230862) (lf 127557309112516) (lf 127557309112516)) (node (lf 16846266603) (lf 9445615768031868780592) (lf 16846266603) (lf 16846266603))) (node (node (lf 1269907) (lf 3309929) (lf 1269907) (lf 1269907)) (node (lf 11216124835161333678124) (lf 1638512) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 123159329751244) (lf 639588122027474952) (lf 123159329751244) (lf 123159329751244)) (lf 111225898279995991999184944)) (node (node (lf 1319069) (lf 16913031292) (lf 1319069) (lf 1319069)) (node (lf 12953526441) (lf 9297942725255005323292) (lf 12953526441) (lf 12953526441)) (node (lf 1135030266031079580) (lf 792723703766319140) (lf 1135030266031079580) (lf 1135030266031079580)) (lf 8389615675)) (node (node (lf 1017911383462019235) (lf 963877535526600768) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 17114341567) (lf 7084387488397454164012) (lf 17114341567) (lf 17114341567)) (node (lf 130307497681061) (lf 8707601877799440515098) (lf 130307497681061) (lf 130307497681061)) (lf 70927023743073))) (node (node (node (lf 10134560903) (lf 3195197) (lf 10134560903) (lf 10134560903)) (node (lf 33538393350181) (lf 98967321215016) (lf 33538393350181) (lf 33538393350181)) (node (lf 1695939) (lf 135802840514628) (lf 1695939) (lf 1695939)) (node (lf 139104127639725) (lf 1062963868517138502) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 954862087519223940) (lf 3252619) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 1482931) (lf 15435956326) (lf 1482931) (lf 1482931)) (node (lf 1761367) (lf 90169080578056) (lf 1761367) (lf 1761367)) (lf 1859795)) (node (node (lf 52228882915351) (lf 954870333855924252) (lf 52228882915351) (lf 52228882915351)) (node (lf 35738222026805) (lf 9150539909450900865052) (lf 35738222026805) (lf 35738222026805)) (node (lf 9371954918371161194702) (lf 15838838892) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 14020102025499227619436)) (node (node (lf 99517413531813) (lf 1035945575126450262) (lf 99517413531813) (lf 99517413531813)) (node (lf 96718788228421268288241712) (lf 7084387492795500675124) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 9003074085041038983332) (lf 792721500045443104) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 141304359002337))) (node (node (node (lf 756688309476966532) (lf 3227975) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1062946280693858444) (lf 116559775957036) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 13758931085) (lf 1112503466699915278) (lf 13758931085) (lf 13758931085)) (lf 110621361578709332567834702)) (node (node (lf 10805780631) (lf 3383707) (lf 10805780631) (lf 10805780631)) (node (lf 516135) (lf 1008889886931681304) (lf 516135) (lf 516135)) (node (lf 8120967193) (lf 792711609138413582) (lf 8120967193) (lf 8120967193)) (lf 16712114405)) (node (node (lf 8191210140627843104910) (lf 1144021518340046878) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 95509714830349899516968988) (lf 1144000075715706908) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 15101321425) (lf 999906878811783236) (lf 15101321425) (lf 15101321425)) (lf 16980549821)) (node (node (lf 11342766243) (lf 1117019164512288870) (lf 11342766243) (lf 11342766243)) (node (lf 141300197695649) (lf 9298276011418640646208) (lf 141300197695649) (lf 141300197695649)) (node (lf 66527500755045) (lf 8781587017975575740452) (lf 66527500755045) (lf 66527500755045)) (lf 3318163))))))
set_option maxRecDepth 524288 in
private def p27266 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x113c22582bf05860a1c7be8cf5043637fc02280b5029e05cc6e68125022a0dfc0c880b905ce03dc0a480d6816b023c05a4c85892612242438c851bd63dbc0ba8f7e9f9712442448d949f933e042448d589f5b124c2448d9a9a0b34143ac8f811f5a3f127e3c4911c553f1624884891c5534167c08495091234143ac8491091236542498489055a121c7178fbd8f323ef27e1c8c311de223a7dec7f50fe20d0c2018177053e159423586909f033e04707407388f63ef2038c073000201c2420c3150805202e161880b11be21027dec4151f7a14e27e0c4d909a63eba7dfc4151f7d3b960738ee49f7f012c2164fbd89b2134c7d84f2b8e3e3caa7ddc55f1f731c7c07984ea9f6f08041514fb588ea121c25f435585c20d527d6c4830a1a3eb27c0cee31f013ece44b882b90c620aa7d8cfaf08e13ca638f8f289f5f190c32086e49f5b052429f4fab82d61dd27d4c09101693e9e1e881949f4b3d5418f872f0ff13e8e0f882f1063d39767338e61092e3972733c48d0916399a7d0c28117893c3e2868f6f1e1e15927cfc13f0a751dd62c387749f3b1e8c2b24f9b8b063bb623d8eec9dc7023c7714f998e960d527cbc4190dc93e562b880fb0331217e477885e9f270d042014f9188f204ea7c7c58f097d3e3608280809f17162c25f4f819f020ab41408a849f13162425f4f87882a10e47a54f8581223b8a7c1c585097d3e061318d8e9eff1e6428684830292160429d8f290abd3df602e8ed29ef71e4c348482991a220a27bcc5631eef14547bac71f09d53d8e0488f629ee715e425a4f718a1a15927b7c7991edb14342c085649ed715f425a4f5f811e3d7a7b4c0931ecf02fc7794f6581223d7a7b1c0b100263d727b0c57709693d7e02e80b09ebb120c0488143012d3d6e38f871b0ad13d6622c84551eaf1c7c38d855e810b090c04248bf917e10823bac7990ac91da63b487750dc93d561f783ff063d3d4e22b845d1ea30b9417180309e9f042c0404843914e210a7a6c16b0ac13d2e025847b09b610a27a4c16502d20c7a7a3c1fb1cfd232645388c88acf0d1408645638ace11842b14f4588c611ac2b04f0381de13a23d4c71b078a3c0a1a9c71b0f510bee170838705f60d4c02481db017e00c27a1c73d0e261ecc33c878c9e7b0b8479e4813902623b4403493d927a24e2445c88b08a53d06438888e9e7f0cf406b4f3d87860d4a76ec3bf08091cd638c873493271c6476e495791be202a39cc7190e7125564c9895706d625524c9c36d06fa264a78bc2a1041a1a2a47ecf1711f93cee47788c29d5f1c647574f3986923aba79bc45d08ca12fa1a6c2d902220d3279ac2d906993cce04980911e630c24182817891ff23fc47e4f2f8a16058408a4f2d862a102a438c8ef10e13b763148edc9e5703cc794c4c709d53c9e43f88df102d3c9644f88ed11193c5678a890e90d721ac43688fa9097239c425485b91fe216a78cc90b1e32243a791c2050be93c862db86e49e3f05fc1754f1d8e3218943994f1b87921a3a789c0d30a75213e1e28f129007200c42742eb85ae0baa78cc18712393c5e47f88e0927b24f43e4891c906f236441b4f15812602442ae817a9e27024c170875106b53c4643488e591ce2392784c09305c23c22787c7450f053c3641b88d911d105fe42488e282f705ec18a817e9e17200c4354f0987720d4a783c7190dfe3c14183873291b71c64381833d0e65201640288db0d913c162cb85f4909323d44244f038ea21ea2428c80510a20c0241ac8e7106922d647f88b491af236446b4f018dba0c7a1eec86507b93bfe170871b0ea21b9277ec2df05f53bee0a287829df31cfc1a5c2d906953bde45a88ff10610a9e3a287a6854b0a9418982a69deb06e41084ef38a260472778c2e106aa1b5418f4ed585c20d4a2efc7191da9176638e82090b3e17ca206c5d90d9e177a204c40d060a1022777cbfb18621edc6194eed827e136c29d4eeb8e161752774c7e7077e1ea212cc34504b104ee09d8ee7811e010c04b4ee58682068408643fd87fa0fb418f48bf90ee184c3ffc7ff117d09de0478277090a011404c48c5918a21ce46f88729dc7120c0218149012d3b861a18738913321c447788989dbf1c6476ec3470e713b6676c83150f553b6e13480989db31c6c27486db0f49096e10285f684ab0954183825a9daf0d2439c4ed586921cda57ccb0f15fa13c457c4ed3812202ca768c20d0b2e17ca767c6ff0e613a4e0478e929d9b103c2d6803708413b2e2d686549d93103c2d9803908413b1e38286e49d8b18ec2384ec3820a035a417c877114e20ba760c5150dc93afe31d86669d7b015c75dc28d01453ae625084bc9d6f14642384eb580723ace10d8eb180a601b2757c6fd0e69028e04580a29d5b008400c8eab849a020a754c34108153a9e47a88dc90f723b443d4ea58d3a1952751c301108e23fc4284ea1850e0b3a74fc23f01053a7602b80a29d37127c25e4e9187961d147484e9991da204a74bc103063d3a5647688209d2711e404c44c3894202ca260c4c108aa130a748c71b0aba1f7c3d44e8f8e3a081418f4e8d878a1d441ab4e8b894e02da343c71b0d0e2ede10685f897632edc616860b17612ede2fe8601176d3a262fe8c109d0f08142f94e858bfa164c2da4e8381d613a211cc24b04720c7a740c32306be0f7a73fc5930bd5) (q (ReplayFast.packedGroup 6 0x1c4c3c64435882210d2217c411085d10ce2088432916317fc7444115811a0452052c08b01490ba616b82e885db0b5c17640a78116029a050c08b014110c62088430915f0ea474048ab824e3762453c2e11f3121b646384891ccd218e2518f6e907721b441d430191ce0c02400c86310012076431881c8b2b23bc2ca445391de114a008c8ef002120b6477882c913f2364458486191ea218205dc8f50175227647a88f2913723d4457485d91ea217219ac8a7066922264538906910f234444e487f91be22f242cc8df1135215646f887e903f23b440f47fb91da1fea429c8ed113d1656455859488a72224229481f910e114a19ac85906690c0642a83008ffb214c18040bb903e02ea008c7fd0021200640080108ff71fec0084e9d892a022c74e4f43808210aa79cc7191e713c8e1db8f429e3b1c747914f0389963c0a153c71b054d3c1e1a38f1c8c2f185c7834f058e3a3c12774c71b1dd13bce0498ef29daf1c6476b4ecf8e323b3a770c7191dc13b4638e8ed084b71c7412d411b8126046a08fc093023d04860498120815f02440574e8b81223a2a05bc091016d1e9638d87a486b70b841ad435985c20d623d6c71b0f591e9e38d87a6823b024c08e44cd882e133204dc08f01350276047809c812b023c04a47378e321cda399c7190e651cc638c87308853105421447ab8e361eaa2fac71d0be92ede38e8bb68bf31c742fc45f18e3a17c2743c71d1d0d17ce38e85f28bef1c742fb45a38832168a216c415085910ae20a842a837f0b8c0df40b1812202c2261c091098502660478098812f023c04b4e838e3e3a0a273c71f09cd13a638f84e889db1c7c2764fd1882a3f42059c4a701653f562508f64914b23444524fd390e220227e8c04d08f613642e9842c9f9f1e2461944eb8a2213aa7e6c72515c53eae0828d05049208dc7a48fab035d37660488dd89f971154230853a9f930a4c77a40c38122058c77981b3003e030c1f583fb015e3f1e149831e91a7229c4694fc58b7217243724fbd88f61054223842a9def105477b4f4d894a14342c18f4c9f6b129c7d6c29b0d1d3eae7a4809107d60b2418f8063015d3e862c684011f3b04fc08281b69c5f04147174f8987f639827c2c04903dd3d2e0458809102a01ac05080f7029e06c2730c05f1cc13bde2238f4a9d4f0fac14c82d29cdb17843174e6180c20c7a717ce2f01b139762f186109c9f128c28685830ac138be00f807e9c5b3bdc11348c5918a19520a1c08f0906050c01d80969c4f10547a5481190c62042044c24d010f021c00980889c471c143c148cb88ea3e221e9c05319e907d61e981f51c211b2618086c91d4e214a0fac8cb09121ad472741ed83ea00640f640b38122019414e80b294ff05bc18f44eb8a1e1b921e9c8cb07a613ac7e388cb07a613ac71148c79cba12442498e7489d7122424586b51cc90f4e4658e2d09d6232c1e9848702d63dbc7b18e610926366a1e9c4eb1196121c24483d31cc113ae46584eb1c592086127831e89d7024415684870a1a16047138e2f0f323dbc7de855f02e61d9c463812309d620842418097003611c2410c8211a61231e7138e2f118e121c7b782ad0b023ef40bb8f85055a0a047368a2f14f62a0c29a8403068229fc27e8a1490af0c0443688569c4f232c2448e26904723bc4114e6d87a2375a735c6330c62165c2fc4e638e561fe272fc4410c5d38b672f84891c5938be4658e610912124c7174e3189aa1b92716ce310d6638b2275c71f08b6048c275853a9c4f1ad47134e5f9cc6397c35e8e6c9cc71acc35a8e629cc3398472f848d1cd5398634e86b51cc13e2e20a847308513e0611280709eff078412a4f6787b6385a465cee311953a3620b84709197232c6a94e79882a01342154e7385c23a326ffc50d0a7537660b18f669b771d3c1a94db988ea3e2a465c0b511963e4415682811abe098c5424841868221040864d0580ba32ce01e807e9197232c05a8f811a0a12441568589081232cc6ec4d9d8e4a367a1abc2e107860d5a682cfb5016933d607d806a99670f445574c85956a2aa43dd8ab089d7131c26e84eb062231fe3728faf083211c246ec3d1057d232e24380b5108b15fc23a84be816b3e0424480b51c210f4e0b588ca816b3e0424a84891b6a02d47c08491091221141e980b5090e3d8a465c0910162018c2c387991ef23eaa45cc8e711710f4e05a8f81092212241e9884582d638aa1e9cf81016a3eb42488489090e3d9466683d31b2a366424385830a1a3dbc7ad8f9d1b3a231c243844d0eba195c46588dd10c6211246ecc65118e024415682bf05860a1c109821b016e3514009802100ca018c18f828111870bc40f543d387a6230c6ca48c784c638b2461c4871ede367205acf81091202d4708486191ba1b2241fc043025e02fc06f444b804207ba05acf81016a3b8c2448d9909123f2c2c0844b1a6120860928d1c889f053c7d440b59f0202d477184891a623664225c26307a20ab42048fa08173105421d8f4a816b3e0424984950922122424380b5196639cc6dc8e791ede05d47bf8d98816b3e042498495092212242438d051f9202d463f8db71b7614343cc8f6f0abe03cc7bf40b59f8a11341318657118e234443088c311de20fc41388c111da20842498489090e143464280b50f323dbc2af81750e3e3dfa05ac3d1090e) (ReplayFast.packedGroup 6 0x452e3db83af07c145262398f42a28f113444884aea28b1ad447a5143891e12bc87f80a2a28318ec334513f8e8a0d4a89ec50d094611c27dec04d1f7944ee24686a1095d44e602991379fca1a8442ed0f511e920ce42e8832a26b0f2c3d65133899a437a898c7590a7144be266905e918f01144634f4588c63d142af83cb0f4d44b631d8662a25720dc42650cfa19e3f6a891c227224616d2894c16b0369030e09680c2a1e71434879512788d6199a892ce852247226c419512188d614ea88fc7291e220f7a88ec5812009446e0218098a23304bc7ed511792ae0f4a88ac4890af2444e1e99111a1f612b2887c513023d40162519004a0034004403510d8e3218b2885c5c51d7d4426252816b0161441e0b581b2a20b1ddc2c6853f08d6198a881c2871f51135e31f863d09b2135a880c40105a943fe40e8896a1fb1ab401a907d11ea43ee4088896a1d743ac21950f9899a431a87bc7770a713ef62e88fbca1eb215444850f3894a1582878d0471f5d43be44a84aea1db05ac79750eb8c023ac241ece99107902160848084a1d314640c050e790e2107a86cc70d21b14396006806c905f00d485541d3905e074a871cfc721c305d405850dfa0be199a86ec057092a0282454c57102ba126402b84e30aaa22a486dc81d211543660f38efca0e310ec8384f5f9ebe0f1c7be50d7851a029286ac11f2102047275dc49b1d75434e1938728a1a30c6415147518a7e14ec38387470dc90f163a883c50f4d433e1e1811ea19b22743b050cb84e20262864c8871101431e2de85cd0dc9431627784309f1f054c7c750bd80ba3f1c73390bca18700f426d8fd901b2037c38681091df943060b781711cce42fe18f90bd8212341285dc0f309d93a9631b8ea49133107c44c8500904308ec41050b180ba42c485a50b9817e00c40dc831f02e20a5c0574fc781623f1c76950b789aa417a85ac05d1fb942ce0ba8177063d42c60588ed3021204047e3c3c71f8d3a7e01f805d1d3d132e2658f74a15f04cc856c0bf023d42ae1e980531ff312442718ff8a15311c408f875306a9429e2868538a14b172c7ec50a383ba00c2850c30502f9427e0ab850b0229427625380b0a137018c032831ea0ff11f483f5099809a116428e851b1fce10b27f2c4931fc929fe0b88a7ea10b02fc8428fdaa12f047c0b888a6a10b047c0b89084a12b04247305093804207c2848c8071d32422a847c03f01014236080831ea11712640ae80a0a11312043bd84dd0a81421e31d8eb781263ada842c8a70a81420e2a0811f21030f0c453507f8ba240ca83ec2231d6141ee19d810ca0f303ec7ef50778076025a83ac485027541ce3bb8eaea0931c0c824507188fa17147a15007807e401a837c4e320c141b627185e3180541ae0ec8030a0d3035c38780d8a0cf05ac2528f64a0cb129c0598f491ec9418e2c6853e9faf129c7eb50618926178c217505f8c7e18f43724fcf8e4a3f3a82ec0d701b21c3c77e505b820a3f7282cc433050e1784347505789c610c282ac4eb0dca18fc238503f8122129c31d85c7207d414e2e28fd8a0a31694210504f88a62282826c41508fa11c2809c4932025412e109806ca08711f48215031893240c2824c33d0e69411e06084cca08b095453250438ba239e2820c4331e4e3a72070c1cf05ce036e070801701b540fe7a38e8ca07b11f42de85cd084e13ac2a0865b08e140ee797829b016605a40b28f49047240e61fd82d2a06f22dc44d85b49d1b1204331877b0ed613ac74686e49fe3058c7f850358782229a819c63b04d6199a818c161014140be2e88fd8a05b129c7af4b9d89c62e7255cc4e31571066e02e819b02d20594815ce6700fd40a624090278eee198a7bdc26b1ef540963d687f4a04701342e8842ca0430f143a887ac9e43170c790501f88aa118c333501d8162018c18f501b898e13a27f9c49b1fe53dee01f823f059e3a9c16a82951ef63a5e0858e96a033405c20f50138b62404a80bc87b10dd40562d88420a02710842f1886f10f610ca808c5c70ccd403e2aa900d914a2202805c87b100d402602282690129401e123807ea00b1e642af43578eaa0d5a801c0ed01e200c2800ce9901413ffe23f813a9ffb142429d84cf083d3fee00f80809d6f128c75b4fd39fa610827fcc80710f610c27fbc455012d3fd6730807e808f11fc02380969fe7014475d4f4783763d1a7f8c1271fb53fbe36d8f749fdb093416944358bc2137c21a4feb852e0d527f4c1b90061135e26b86e49fcf17042e986e48207040c7334fe58bc610ca7f1c6811fc3234c4414fdd807e3f727efc05100d53f7611f807e9fb702fc08e4f8987d63e22659c10519653f6623d804b09b610b27ebc29b1da53e662718dd89f1f01440504f7b9f1201fa07fc0ff020e0c7a7b7c5ef0c593d1e2dd85ed0b453cbe14d8f0f894e3ea276dc50f0a2217043724ed98bde0842744c751078a0d52740c28d1d39237e0b088df1cff002c0504e67846e092418f4dd980ae10c245fc40f117d241e2518f0e91eb122425748f384c6354a477c49f1f1d23b62518f8291cf190c7bd477589461dd246fc08d1e5d236638a8f4691a31c6c76c48c7811e3b6a45ec7151cfd17ae38a85ea883f103c20f4423881e108a20ec40f083910862078420869f0b641a747298e221ca23c7c7130f1d1e4638987908f1b))) (q (q (ReplayFast.packedGroup 6 0x1248f451958d5a4652400c48f081e022c16e82db00a200dc2578801112d11fe23f88c69ed304cc7b45149887245228cec053233949e624491cea4ef144c09c8540820749dc0408103010549de030805f1d2e399c04352758c761a3a900c57109c612442aa4f8d807a3e3275ec057092a480475e52738e6a49c636786ff0bf218ba937c3490e6949b62f188bea4d7010421d8eaaa4d3178c56f526788ee12fa7a5c0511e9549960638030a4c71484238526189fa47428d0c48b23414466028908a9f2f105c7cb509180a2424467a50838906052405f85132106446292fc035043647b27d8c7010e61147e20a84d30a3e3ec292ec5a51d49496e246869b095d39e621b85cb1cf13fae28e8fa91fd648f292cc68f0d1a0f2c32192578aba0d4a92ac50d0b06128c6ec52538f0a1a2a928c05320ad493e23e84370b8a10aa811c47d20450d5e437887910e63a644088891014601b415a84ae823304641ab41d383a61082926c0bf0241492e24c80a0a0a341443335249886e389a923c4c709cd491631b86970ca9490e35688f4a48311cc74d523f80ba3f5a81ac05d1faa48248f54693834246da1c6c38d20691a3634984630d1905fe918817f21a548f605f811aa0af124482b46858d0a1a24238523b8de21cfc3258760a47307f433b88bca46f0dd43288760a46b0cc43944f1788de11940488f1705493be642d8ef891ef0bcc0f942eb8ec60bac47b511f8652183c37787d3223d4896049808f01224892919c6e90c1e1ca21f0c32d0dd20d8c39f83e110d61d82918c6ef05d148be19b922d8e123bf2915c7eb06863aba799cf3301ce0432914c7251b4d489e1b58e14a44b33ec0a98d12a4471bf439842eb90960baa910c3c90f55487e39e878ea43b1de429f52198e06486290dc6bb095d486619e8736a42f0cf43818efca0b3125482c521587361502909c30110720a42908c7770501483e3c08668a41b105c8da492b925a24ac018520b8fba3aba76ec3430fca3b72904c3c70102020c8b4810904020c7a903c72515a548163c284df0abd480e38085de82db1e740b68564a4033c9c7f251ff95823b5c76f8086a3fb264c76b807e857f0e5420440a5814a20f415f477f8efe1b928fdc50d093a15fc2b251f984be475a8fbc04504e602628fac171017e42a28f6c05323da23d2800c5ff14e5021601f808482b3015c7f2405580aa0564050406ba00201aa225c013089541f601a907ca3e7124c8e74fe389263f8c8e74efb8a7214ec36886db1df547c62cb85f080df402c03751ef891e014425791eda1f601b28f5c05d09853a4e01d8e929d63014c758900b1fc904de241813720ed47a617981eaa3cf08cc0dc81eaa3cb02f408080dca3c7173c2df86e4a24f116489350eb806e223c446889110e221ec4ab90eb0841478635d84b49bb312546ec51df88ee12f28eec5cf0b7e13aa73cc4731cf1476e31d8481227a36ec2385195a2fa465282cc0571d3221ec82c80a2a3b307bc0f681bb05ea1b928ebc3d10585436e7cc805721b622128eac479118d474e02984e3201e10c28e8c037083d45ae2bb84ac9e8710ec7a14dd990f63a6402b8dd90142137c8b551cf80a610ca8e6c21b00d9472e2bf84baa39313ac29c41b5816206d403180651ea9471e07984e8a38b171c33251c3818a13328e0c0fb142943de286858121ed46fe23c9076896715dc25951bd806e41e28ddc17106a946e635e84b4a36f0d0420351b581d63dd28d9c315060a043251bca41146a13c451b51b1a22201aa849c013212546be24691ad8d5212ba8d5ca4109f628e28d4c47b0859469e21990f5095d46960a78e8aa34712242bc84aca34315d4256519f88f601042165173892a3762731c48f0959303e25080b0979b12847e3414d8296036a068c55d07961eaa04ec483029a0272064c0d1019200c25d2c04d08592e866078ba50c062e825e5c26b22812f26028900100d92f1e5e58bc90c122f325e0c48b0ada12b25ded1731acd2eee3b98e6297732ee45e38bbd06be2f025dccbb9177e0d9c5dd4bb986c60dcc5dc519d806e01aa8cdc48f01454666536860f15b5465e0a287790a793a5644684ae91bf3a5474c849911bd46562d68420a32716dc275519180a2015c665518f80ae450a8c6c25f1a95462e5418a8109ea2a1a8c4cd490b66369a8c3c73d229a46163b1889d1201460e2b69181891612ca8bfc48f095d45f67a084aea1a71bbc869517b91ca23525bbc60716ed23c642d88f0981f183c3028c0ea2f311ac23091778e3a1c6c34550ef80a201b25f5c04901ad02d615f80b5108643ba5c7cbeb16ae04445c751758c323c125cfcb9f22ea30243068c10a2eb182c3078c0a973f2e8c5d28609173d45ce2718d68a2e31aec47a516f893e12e28b6c637091a207a258c6b5096145ae0a785609cff39fc08a454380ae10ca29ec53d08b2150a8b4c0f101ce02028b3c03b219545960968ef2820f041c1fd81b6a057041401e83eb07ea0fec82e8e61017a40aa8b1c163016145862428ee685df042417780d6a2bf014c218515d9e82107a8adc0810106039c7334ff780763fdc7be50cb890a432a8acc4a71ef919b636687348ccb199422d866ca2af1d142ac8ee8a2ab156477486db1d05454e0188f51040e0c7a3a3c7470e9211c28a8c29f02d23ea28a7c41508f611c28a6c73d0f19) (ReplayFast.packedGroup 6 0x9cc0a382f3215b037c01581f2a06f04bc8564ff78b2640dc2f54c919922354264bc6b5228d325604692da992334ac0428d5f198a1ad46ab8c8f806e23d488b8890810b021464f8085263a32546528c8f06360c5c18e82a300ba3fdc7be80af094a04bc0be4c8f99021ad464b8c8f089a122497f8c90991f1ad4257888f10e23b246474c97a2b20a1c01d8c9724ba07d264bc6b5095e225442188dd24ba325a98ecc53010b3b8c042419187a2049484184fd0321413e046850b209e4bda042c0851ab1434618a90d0a00f0204803843ea6370ef41ca8402a6331e642c087f6a62b15d48d084e3111a214c97b52ff807216cc13088c4a5830b7c17181f0a4bb09cc04e40859dc60212846c6a9126d3e9e35092689edb00f408080bd01b13d0635d8ea591ea3d0480a4b8d9ed2348a042cd5f1aa2355c24486b5095e223c4388ec9010a34f214fc4dd0dc902d6098811e810b34ac0428247007e355c24486b5095e223c79d92ff016a0a7c752925c853f103c04286b51aae1224257888f25fe091c05a81b91f4e358415193150c6e0f241e083bb094a493468a808d08a63db46b183db171a044c5f340b5850e122435a84af111e21c401f829d053e314405a82f30296423401580bd03e20c7c2d281092582107205ac6b511e6354c1e880b4a11b3144179814b17d60bbc84652ff9aae1ad48ac92ff1f52129498a531789c64bda98ac489095e22342078d611ab618dc40f93139ed2345297fd1591aae122435a84af111e3cec0428247007e3e9c97f925ca61b2144418822aa4bb35846a9828104c6497297fc4890d6a12bc4478f3b1d4b358417991e91d4a07c27d3c14f091212bc44b882b1122216401582e3037215e49868d5307a2420c7d381971a2a048c07b92ff14fd4c460069056a61f039c18f530d807e0bcc0a592d305de2fac06f831f01ee133c0bb930b8a024c262718d5aa5ff0bc45f548dd84c62372042cd51010a4bfa983c87b1fc94bfe97f86b51a923634745cec9091245f2042ce8b0d6a357420d843f1aae122447a9195111a000443d8fe5091210c426f805d18a2358482b8085053a0a7c6ad831f02ea4c1608080bd01e93a2e6ae85ad083610fc35a8d570912465400088f5111a21ec24484330bc2223c438841d08623f9444a87ff00ba31446b0905709e202147458d5b0c2a05d40bb82131dea0c7a981c15721054c060a5853aa4bb49740f752ff9a7a16b435a803904c2465422688c4a28f3b2401c85b304c221cc8a388c4a5fb1ab434d8e469c931ab43588e48a42b1aa435d8e7c9187133c20e4243807e090c4615083824a3e9a41fc83f025e120c289911b242a420a97dd16d11194be628985408bdf17bc77a52f782ae142c2aa52f5817e04c45f5481f811a207a926c51924991d463a884709d4b169412e8ea49ba7374c1e98e0ea3eb144c8fa50af8a2642ba979c09100ba00fc7a852f180ba1112977c2971f52428e1de82d083d307a485140c5a5aa047c062905e95b72b6456d860315b9438603190e0a5db110c49152eb88b211ac33452e980ca3f1a1fdc26b0b8e090488681ed05be0fea259c48d0d4a12ca973c29702d202ba679c48d091233ca1fdd01f25ce0a4c14b901d07f6092c16a52e79da63ea4167806302d208e27dac1051a091b7614d92bf22a218ec25386911f6a0b4436e840106a54a661379298a58b12043c092c525294b9602e803d25c710fc041505589024152970c4810cc611ac29c529b88aa4a6a96fc48925bb014c8755097817e425c7ed52db8916207e285881ea5b3014c7f250e3894a01748714eab80ba00f475552d785be0b841d152d585ca0b8408f52d381da039c5f552d1816205bc7e352cf825a058c779801f01614b36121807ea59712846dc52c9817e04c402482f301bd4b1e02e8f8ca58b11ac29f417382e63da28c0c57523014b0e7a084b4a583133c06d51f581223da409991f4a57f12940b58fa89fc7178c7f152bd803600bc0f552bb894a02da95cc45508c619aa95bc70d1df94ad636686d90bb540767a4901c9f6b0a6c253863b1f6a3f5c34882cf05a23ea407883cb067e3a3a959c71f01e60c7a958c39f022e0e92886c71d221930be2f1869f0f1230ba957c3f105a94ab625092ab887a477a954c1011a094a9e3c48ae683a700e40e952378de248da88fc2bd223d0f863e483e0a3a712448e950db892a436a882c4812209404e01c9012a54b00dc67a528d84d64a32951c43d1d5505fe193817e82db161c0b652338f8a48ca7ccc4951f310bbe01e82eea02b00e480a5011806a40522cac26b2021104e209859481770b7405d52a1887a3ab2940c5a125011a4e1de8692a47317f491c51e5807a4792918c3272461479e01f91e68a8712542a151978b1a465a8a8c4a722a1236630088d8918b2314210511b8906446a94fc48323ed48be1c9922ea53b03ac7944f478c823d1a781c71f1e053c1e37f8f06a537118c33452998f02199294bc2f303d94a56137920e95db2bac55a87c915d94a4e94784aea41f1204907529187ea0b52947cf4108414a36240824d007e171c0f6903303de06e40dd86650eee17e4824862ca517039c0c05289893a499a154c3bb05514a1e2bc8e62a50b1e0493b5283848e021a940c7530c8949fe1a986909e373c6c3454e878b2e186c743527d8a1a49ee2c1853aa3d3)) (q (ReplayFast.packedGroup 6 0x7aa998c14f21b94cbe14c831ea63b018c1de931ca657108420f85a5099e4caa996ce9d0cee150a995c04904ce0bcc0a590aca65308e4167532789424c9623a9323888a12f298ed10d26394c8675787350e0215027d1c049258200840318fa2a63f18b40f382d487e30fc416950819ed242bc8408e32a63b07c40e9c2df03a54c5e02482f322fa47a401581bb1dd6037a779c1391de505d60bb8175063e0ff439793188bdf01942f75311889e23d2982c7b102fd1f0e3c28c850f7a1f0c5694fed88023fb28f9c87b23e533c6678888c918b18dc2d68697118939de34d8e769fc71a5c7f152dfa5be23d2953c699254d397e2f08e5e9fbb15cc2554e778d2e1a6473b4f899f123f7297fc6370d32194a97dc58b08ea14fa97ac6370d2e194a035c05100d54b6e38d868ca59b16cc2d68df6a53f4bec92d40198056006406f4e2f899e00f4717526d8a1a3762717c13f1c5d497624f8db88113041404451e58b1636e409f8fcaa3af21cc44884b2a34b1c6438d87f6a2fb099c94b515d8b1a06da8acc6370d3619528a3c58f0981445e2679113a2ba12ba872c81710aa3e62853c2990f361a322cbc6330c62165c2ee509f8416454a842c45f08ae12fa803c7130e2a19fa7aec513027214fa765c2f325e938e60998513210912e623a8589097138ce09992f89c5b11d42bf90a6898f1a6c246917c827b4c1427386d1098e3db48f2813d1df9389624b92f69c0f15c498b4df988aa11842528fcb1bf215026fec05d187641926fcc7790b2137ce31b86971d95376e34b926c9bab04b491e4199817a06626e9c13f0a79207e248881e9ba308947584dcf883206ec0184dc78b6616b46fe4dc1841a17da679c8fd0f19074e19b831e835f16c40e94003835e010c0018f5d035d33c624b881e835f06bc6ac4cef894a05ac05b4ced88822afa675c4cf23a106be00181af00863d72672c6db1eea15a2670d18319bf43d482b4cdd8e3e1c6c2b141af835e3542648c16b10c530162f18612835f06bc0018c91091a12242458d8f0d6a01a420d8c051b2132460d78d5f1aae1ad422784ae980b11046c5816b0b06218c6c985771809323e7a68d5a835f06bc6624c3d868618b260ac7e1054d093e0b19164839f22448c141af839e1ad40019067083604fc082803d187a093c0d782e505be035a127c41b0e3e1b2c36b8c6318da31342ee84e30b6630520d7c003020a01747c68fb5027e419c647824f04763d2405781af0776208498292471ed9323e20d843e987b017401f9006987700fc08592cc97833f0c32c41cf9876352c01c800320ce368461e8d7704be2f04447888d105a21c443d841f099e04fc7da810501b6084c17381cf2622363a5e0d0671782368261ec03920ce36846398c75028a2f044478871202a107c6d384cf1f6a04147b6824f047620847a483e7035d30ee001841b007e01740829006937b0eec15140039dc6000a473c0bd006121e60a78f6890bf00dc76485b304c2086c43c81d310224392042c3bf0f55000e6ac80850006324241fc4df22bd195e01b919481f323640fd80f91c5907d6143868c800707d40018dd1000a381a0fac00319c103863a98358800b15e401b84892225000e00180e1000a325c6e7400381c2001400186b50cae12bc94f81f48caf3754227c88f10e247444488957111a21ec244915f09e646720ccc0bf02f903866ed800581c21ad47b980031122255c0708c97000a00dc1e98df281c3001400180e1234203ec7b986bd1c6637e410d8071101221c48e884cf0a1a120c71c81490b0214ea070c037111e2244416887112ae47442678df9043601c403680f7001a446c0a4825d01c100160cc86b51ee600140cc8003111e224444b8f3b10e2255c41591d1099e4a7c35a803710be18dc88d883f04ba195c6e98759228e14341e9844e90bf323c7144649829e065a002c19900061ad47b986b5191e4a7c01b88951086383c1e8800511b9113e712844f1b810666001929f033215e40fa84ac83334a7c447889710e220ac8e884cf1c2a0f4441f80fb0af206640928dc6889f15d4981437f824a0662002c287112e20ac448895701f615e467a8197009e4692001cc3d19ba000c6768c9719bd000e67686b5000a000c7b942738c6e195a001ccf30906223443d888f1e761ad4207844f0002000c139826306fe195c22987590eba142467881490a7e1604674905719c9113e241888f10e23cec44686b5081e107c267827304c60dfc6778657029220fc3ac854119b61424046916c86ff18dc6774273a53e338a002cced0d6a3dcc676800509123392002c2731876001444a8843111e21c425386b50836103c0488483253e446c671825d07a223748eb82870426113c31a837f099e137426a841d0b5a33ac7a384eb0dca11c44738441081226f21bfd11b04ba4a7c671888f10463cec1bf883f0cb2336c3ac8125228e427c2868ce8889f446c12e929f19c630ec4478f3b094e103c32a86571d960dfc3ae8ceb09ba135467888e71e8e1b92139c8951086223c43886b5081e107c21084cf0b4a09cc671826307a223748eb828704260dfe2d2827319c6223c42f8045107e052466d808d024a113c324837f05ce445c0f8444f912e20ac4478f3b0cae114c3ac8509089d451e24181490a81445e01580de889f129c24185390ad6113c0ca4273808a) (ReplayFast.packedGroup 6 0x12848ea8874823f3b8c08a8e9f087a017482d823f007a047c2558c5310fd12ae0e08c7318ca31249ba92c10af2123434d825d0b4a12ac7e1915890ff045474f843d216a042402e905b047e42c487184870c2622848be887f1c2236246988d951a3a15c4005487f881e047c02e811520b6357c31b869b10fe355c6ad8d151aa6228e2bc800a9143045485a8109020208fc74f805d0c323aac7e4831e90ff34cc6888cf12305184e08a90b108be42d40848101007a017404890b884db09b404e41658836017468292e5255204245e641159dc648fc6b08165247e017401e8115254647ac14985f7023e106c20682870c26350c6a485e30b5a1a5c61146138c6e3b2443b8d571aba234c24985e30d2e1a020b2d23f00ba00f408a92a323d60a4c2fb811f083610346a58d8f18f6369a08ac1151f6a01747c6841b26d1045608f841b022a4b9410981651a8a36646cb8dc71b1200e46ed41658836045497282490426228434d8165189a312c6a18d291a92438c2f185ad1a8e184c8c0887f112105960b284a521c221d2450c41b022a4b94124811f1a9631cc63a90e311cd045608f840f049a341495480f7021204546a28c6718ca36646c4906d1a6200e487186371d9211542308d9510de15c4271881f1132347426781331c664ce484b4115849a341408480f72552047c01e840f091a04546a58c4d1896350c6948e390c6e1a6c871857908aa11846a384ab09c6224482788591a26140405f8133099e037c2a08df924590456246824d255200e408a8875094a059208ac24d1a0a042407b92a9023e01746398c751a6e363c8718fc70af2368422a84e31132133c99c8d7700164204691400b89c6055c97b850b024a2284451882310aa002c08a48cd919a233c4388855084200047f24c7b8bc616c456c4a7d894a4382263c4c71d91239e69b8da126ee369a0b2c69b1d9221cc4488d2b2302356a08fc11f22ce239c7ea84a102ca21d2473c05d023e106c8ae8f8c8787314c628831e835f1e2460c411f8836047c9bc83c314f9047e08f9167035e08fc69e41af823e0f0c7be916708364aa49b78e38823f106c0e0811f0786459c20d81af049a10fc01e805d016245a443a41afa2ce00e41e18f7d052606bc20d92e5255241b498588e718f6443463e85a523ad31ee12e82d525524c2c01e8f7d052e0a4c02e8091217a074c63d8f510d4a26240e389aca6eb312c851c03f05c5239e12e82d518a631441fe43c3835e097420d84a107864b9411f84a125ca08dc124805d0122117c01e8f5111ce0a5c85180ae878706bc12e824d07860b3a0d7c41b035e4dd49bcc23f023d4dd60d784a114fb459c9ba41af835e3df420d937925ca10fc53e5379a2ce09349bad2a910e94c2e7be8297247e31e463b90bca0db3df414b8c6718ca42f271ccf7d052e313462590bc90eb3df414b8c5318a242f20d7c1af07870174048803d08be3d448b3841b05260a5c1e18c5319150f0e01e845f1ea208fc124824d058a239a0d7c3c300ba02bc01e9167083648fc972843f22d2358425284ed247e096c11f841b087e06bc6a48d4320da351a0d7c213247e4dd40d78d5c8787017405784a508c6118422a9167049a34149548eab252a0b4c07b817d1c721a4c09983c3099e1ddc2d2853f0ad6107443a88872616355a9bbd0150d4221cc4489180a6eb00346ae8d612026355a9b8c6a51ac54d3e6ba81251a693aae02e8297015e0ef416941998cd2199431e85da823f3f548f582972512066425092671d564d3c9b880e7021205f4099811ea6e300f46828249058a41749b8852f01b93aae21e8eaaa2bb4da47da4fdd8d6e3f7285fc40122b9322e95490be99133224645831ea58b052c962534f84de4d3a94dc77725354dce31f87a6a69f052c9a748e788be407c94d87050bb61b5c2cd88e7063d4dc695b922d0cc94dbe135803f05c642d414b829325ca4aa408485c7221a0c7a056c461015a04829b6c25d059d4dae469867ea6d3093421f536781ce05f2095c121023a04ac1aa53658202020253ec2c514f93d763c08f5c8eff1dbc3bf4385824204741c2838b05a920ce419822c9e031b54780411f80ba144c08f53638f061b3c322411f823e4b541aa86d51f8d42b626a80c101b1303617990ac97432e846088c0d0c0e2e8a7cfc4811f3d42b602490ac832b0f542bd8194a6c338bc20f423da1d2047a118c23d04620c7a856c421083e169426790aca6bf1224256400b8016415a9aed15304160c7a9adc7770b1a4b828ebd1d708414d6633286671d7e0b54167863d24562edc316526d893a15fc9364f399e7248ac0db5357888a130293dc50d027e49ea1e1c481215e3da41e1929906aa229c31f8662a51315fc9444c138ade1e24609502b88d615027c4c1051f1240aa736c5a51cd94d56951808700c20424939c4c1266611d42c48e9b24e639aa9a9c49900d54d468bb9340a69f1e0494c929525d618f484485da9bff15fc6ff5133a24e44ca9a6c38901bd4d2e2e3917ca5874b0c21053498f0212043355347911a45aa84ac03d01064254043534585c60b3c16a83bb07fa46da0fac5e103e94d0e82487350dfe07c29a0c31f265e0b4c99fc3bf0d214cf62779172a6770a0c167532f852a4cba99cc14b1bf14cde87184a506120c1485e533582623f6a999c71d0e3218c2171c2df05c6)))) (q (q (ReplayFast.packedGroup 6 0x403682b900d2401406e02080bf0266136c8618f539ea649da80bc56d095a43d47cc500f8eee418a7cdc50d1f353fa62bf93009fab10e47e34fc9828e3b9a7e3c49d23951cde38087369f833f0471c4fc3829614fa7d5c48121ed3e3602e92ba9efb08242cf85f49ebb054c86e4f53829602fc9a690ae9e571264271900f22e53b361a186ff1d871fbc39a4eb1835a46dc20483bb059d08ae174912b045523de02488f681d3039c07480b095671ec45594eab8f862b5a74fc053091243ac90d4e758942232a72fc50d200a3cac4314e39882a11ec89e4e359da60f1c058434b8e860d2a714c4810eee4502710c051249537e6380873494bb29c453182b714b9217642e92789be70efc1dc87569bd700f47614ddd8c7640a264cc12d1931376e31d84812279373627189289b93094c03f4dc7815a000a6ccc12920ed35de6bb8adf0c0e29c26cbcae114e618145714d778c06183c5374d4980f201d40184c9b88fa17143314af58a1a1502577c30306220b7c1728c9a831b1ad48f6418981f6284a0c2c189031a06145a8418995ea06245774a9d95322a741b38ab2907b20f446e4d29911a4a1a1e1cee3078532b60a58cac9a230c3418882e105ca046c87492d4995f09ac657427184e2446a682c4f7095932be11f90a2995b1e0496b43c3861e0c3418183110785329e14d84a724e932960ab850b23a5327e09c8c98993b052c1d04c9b821a035a64cc51325a9170e2e19054801f0b341838313080d0026004800f22d9064e41281929917170432240b5817e0d4405a4c7ba0361502463c70d0dc912ae2e584aa815f3b8c6958ee3015d23160a585409187169446148c1918a37cc0009307118102be46380ae98cf170c8c945d984b647c42ec81ee918f3b8c4638c67015a414c77b4c67918e319c4638d591fb2172c63d80351a7931ee1e989571122496c6af48c7918e355253fc04904ce09041798a7e98ef4dac4414c67815a3bda632c4df208d312623e841502961e0471384db1fb240f45e6c4610a8129fe06f802b23d126461a0810c91cf389c7ec85cb088d231e77188c6919f169472f48c7800a3562451c241269521b64ab92a48ca709042e393588957013423d842a891b224447a447f88f63f4402691a90b4a170432984eb22610b8e2408f5c839f073c92842938eee1992136c49309c649443c48881114a154a124c035049109a605f80b48493088c758413d9dc63552098cecd202e4b62037c053044601bc7f2412f8662089a08ac4a1097d02be66280ad815a02bc13640ad815a02bc09740ad822a02bc056805d247e02440988489027a092423f8d3910da4cdc69293151b4504f605788ce82633124057923f0122017412484ab015a11fc6cd40af815e327405690b5047e04c40578a7f194a01740568e9f015e04c49358439193e1a6c38e9269194504c609880af815e0456056805d20b502be05680af08fe355c4c880ad015e11fc048805d0492123499b88a101220174124933710da02b423f926b11ce367a057c115015a00fc11f813d015e42c45e68d7a827b0b8c1348c5c815f264425480ad007e017404890b10526115422f80af118e228c09e90c0932302b402e809118920924255847f1b120174624926b0122092425580ad08fe365c436933713223652624c0ad022a31248f591d518ba0a4a624c0ad022a32b46be90b1179b11544634293815a08fc1494a7fa04609ac2e880d303d921b605690b502120404048805d0492105401f90b8827b02fc7f440ad815a04f4136d23f194d04f60568c9d04da04f405686a10bc61c7456f413d80ba04f49358ca3015909b609e826d00ba49ac05686d70d96128421c914923be175a136cc9f015904f60568131822a326a056c11500ba48fc0488131015a092465740ad815a04c4097d23f1c5102b6098923f266e38d491f813114fe01042559337027a09b443680ad1bba4c5491f8dc8808f04bc023426d90da366c6f58e7504da011c2b88e11025e002c6e640ad80ba29fc255813d015929fe09888cf822a48fc7104131822a017404881311932092620a80411ea1066e24987890ade138c2ab41319dc604f40988d56827b4cdc01e805d25ce3ed47d58e670492066c09e413182624cdc6ad4131919e04c4255849311ce21fc4c8cd1d1a62184e0ab861291cf12ac02e926b1a6a365c69085750016239c6ba429385260a5c64548e793220924255805d09b6052c4738f6d1f8d2646255805d1a0a4aa40848fc711cf136c99c48cf8262017425580ad815a341495481091f8e115426d93392101228e08a8d7d00ba228c4678ed3094a35fc43f8d81049a3aaa098c1151aa902b611b8249007a017404880bf14fe4b44057845f08c202b414b80311fb606fc09886d906a9233e02e88a31da61294057803d22b605f421f824d2551228e01e805d05260a5c645824d1cce10fc9b24671885e19c48c148a190fe356a309c50b0c2521fe3508875839e41ba309c4e32402403483044ab808210e481a41cf90aa073a243c9910396266a0b2c6db0f0503ae07584ec823f09bc957411580ba48fc01e8115047e047c2558ca7090e0592255cc771ea6231a243c1151d3e10f408f90b50212040402e905b047e48fc7e390e30c262284243845522fa231c6bc8d9b1b2234e46d188a31a49047e08a90b502023a7c20d811f087e) (q (ReplayFast.packedGroup 6 0x2d9e5d48b310b4a08f42fd8b9703b60b1c58c871d0c16499428e807703a6019c22183bd175d182e2d28b670c152e5e11e8049047a16940f781b9172e2eac8db831726892eae2d282df07fa1c7458c4b97966216941f58b9708ae2c6438e851d03a52ea6560860d14c92d6658e860d16b12e5e1f58b310b4a2c6438e81d3172e117c28e4b97847a16945cf80d3174a17ec4e64b318b4a08f40698015004e11740f78ba504d62e7c58c871d019611bc236845d08ca08f42fd80d306760b7c17c89cd0a7615043f691b70f060c4c36c93410be527360d68105097e112211ec0d3245e08f422e80cb06fb11b42a0425792d218344a9423d86763bf436786cb019648bc90b92b70bf6046416f89cd03a60ff41df8b3104ae17d41be823d17da2dbc6128c2718520da43d88e16847b08f456e437d86fa385c5cb860120012e5e570860d17661ec45da425786763bf43679217256e17ec12b85f500fa2db64588c0b180e180c60448b191622af2598c33b242e4adc2fd8b310596095c03e8bc696630cec77e86cf242e4adc2fd85f51631273619d8efd0d96032c06380cf245e485c95b82df139a4abc28e8b1896372de43008b2486fb2cc41b5837d163618345a54b3196620da4593860d17012cc65f78601172d08f63038a6c823708f408d49cf96e62d1c1b58b308a3b082428e49cd86262db47478e67082a17ec22289cd1162273a5b6cb19041a11a422b866316c52d9e30686091311182e4c58a050c1627da5b1cee72675046619d83b902324c5477e4b1997522ec46158bab18491476107926482330ee419d82df019614741aa86d502323984772467d8de2192c33e8ff682333c2419d83b90196147445381191de2034c93284570a811e461988790962b25844af84f112d514761dc851d1fb63b5228ec46108ce1472589cb13162a2d8c2a88b6c962b152c2a48b6696272c5458985471631303e0328c0ea637031c06780d324ca24ac493920d09de24a298ac6cd06a92b1e5638acb09e22b8a985cd6904c63682778c1b91de14c1e0f492b6a6030cec16f831f040607fc932c0cf24c94abe10192ae91e31d0c1308761069723c41a548df91ea43d48b9419382a6237c0c94c338d3e1c9461952fd8c8611c297bc5110a1e431c7ec451d88b21472973c7770b214b960ae9352a5af1c94616517f80ae3f94350917ea5ab3c6c89f4e918c7602cc14d8ca722ea3ea43488e910cc5410602b849520814b463988ecf0dfa198a933c4a124cd4b3e0ae8e5aa583123c43788731d3221ec44890dd22e6152425652bb83be2f4a957c1ff00614aa62cd803091fb1bac30487288f2319e43dc83b70e5223f43c852758e9a1e92762c091094e3b12920c437248149ae3ce83c70ac9448622d9120a19b02c403184ec83ab0d0c99041d18dde434c86688e2800f075400381d082af142c0ab900c8bcf179c2f486c8801712440055269882a111291dc60b2475308e2cd81be975f12847d44bad81ce15740be4b9b8c0a17f45cd4bab8c0a2eb25d4cba918462eac2ff8bae984718343038c22984330843944ba98c1e180c3048ba88c3f187c78e524b8cea1e34360890591ae241291fc069021948ee0e58df68a3b3b541aa80bf0a3a42a2919c313060a094290ad0dd21fe4d7a900c47b0a1a3f6426d8415093a3fa4716914f0e0a1d1c32d8782a3d7058c7b2517fa1ea45fa861c053218547a687a84b4a3b33ebc71c51d79bb23cd623590589e3f11dc8604f1191722352610d17b0d8121ae3e6836307be21ac91d4bdf8e7e1d844788f3497a70ce49164bd18f8230825e7c37906d62f7a5c4c6ef1e3e434a5c3c3df1e22434a5c2cb85179e2e1c2a88bd2970b2f445c2854717112f462a4854b17a12f861b0837506de2f828eac307063204328e6c0572397468487f908aa303422c87f91809d6700d475951b1843608946fb4ab38f0a2aca80dc47b2035403e240900e9fab11ec7ea45ef846a17ba40fc411103d464e35a9214a19f1ad497e4e498d6a39220cec19d26350f861d483e0876702fc867434b87660d2a7e3c4751f8d211624e88448a5709ac8e244cb866248ca077c0ef0995147e295851ea153024c8545189a58247628b6c74d08e145a606892211f5101be01a806e9e570584285856d1e55457643d933ca2b71524709513180ae1e6425190418d221a2c14385e12081405e2479016a25712440298cdf8ada337a80ec4a70166454480e50f78b0a384a875ce9d050e3fb27a7c05d1e9e4192874c43b157d1fd63cd87f48b8700d48e645b78b6e170a871c28d2285438625790fb1fbd435e7eb806305364bbc9944eb59d6a2024403895710e221ec448841f22be13bc256418d84360632861c4892361430624f84bea17b10f474d50b98d163c6c6dd50b588c6198a858cecf1f623efa7fdcff310263e0272dc49b21ad395e25092ce802f005c7fd4e559bf2037271fc2bd14b538ee71d8e551cb61ae471e4e3b9cae38ec3558e3e9caf1acc3578e56a147412406b50979e4e45ca836cf750dbe17d2831c1591fc33f8482ac6970bc618dc249868084570c941154eef9c6a0a8a61ac6e31ee92ace82a8eef186a2aca82ac7b90f821ecc5ff4c358fa61ef43e48c34a07b40f48c44e1fa07a387c2d78d40a07b16b42d88d4a90db21b440b50358a2604cc29d40b58a3a02d266fccdf0959) (ReplayFast.packedGroup 6 0xff62b187ef0412115c22e833b153e2cc4063930724ca2d9c03e823d05be076c77e86cb07fa147431684831ab9158e104845708ba0cec54f8b6700fa3b8c24087491d6111be4ae896884230dac59742098676084477e86d10d96034c95b922f242e032c77385a3153e08f416f856308020ff4086807d00ee357431691b51756082458a8b6324ca11bc33145638d260cec1088efd0da2034c917921701963b9c2d18a9f047a254c4b2896112ce0fac8d98dab087a46d42b18af50b21259e2d180cb0422485c917895312ca2584349833b1dfa1b4477391b7035a3dd42b14449a6ae11222b1cb130ac636924b2c33b04223bf436686cb01a64adc7df9217153e0b7c1df88b10f4e0d4c8db84a3139a08e47b7496196821f143d88b7e92a7084490b80cb0b462902108c5a301960844824896112a629024b0c0cb0b46034c51a495f818e033c16383bb17a5254e27d89530b46032c51c49538422412419d80d30b46032c17c895f153e06b45b38b3100fa242c51b926484230cec06985a301960be44af81c1018e033c54f823d055a1004086806900fa01dc108896112ca1fb451b803112a6259c4b6833109963c341174a37819e034c0ed81b9268a1c7c51b496592c20cec06985a301960be44af8a9f0802043403b8119018e02b408d807d047a0b7c4ae9265260e06e445883fd0e3e33744b1cb13178d25764ae84fb12c5258654f80cf06761004086807d00ee084406985a301960be44af896112c9084616f87192432188c1fe861d037208445d4496586760be44af82df16be25a45b4926509de06e45b2871f07f9258654f833b0802043403b807d07da031c06780cb0b4608f408c87ef0fda25a45a58b8124ca4c1c0ed8b3517a60dac8868caa92bf257c906896109e213bc4b58ec312c92f1e8868cb6972f090403e81d924d249925a1c51d0c5a2e5a108c2c7042116ee31684448b47168c08c90ae8b47168c0918bc70b76168c5a18a9f047a2ddc1f580cf018e04149348c7117a70cec0e99301213e0b3a5e3c0cf01292ea60dc81ee8b770cec5e98ba9256e077438685bb17da1b5406385c71686048c54f80d30a7a1e0c2008bef178e07a25f7c45708ce14ea5f6c3171686048c54f80d3067606b459891b724ca1fb422b84670a8116ee19d8bd317521c3495b85bb03ba168c5a1812301a60b7c27582cf0776074c105926508ae3e5c29d85410ece3ac25e9c12301a60cec1208bd3049a2d9c29e4ba98b460b7c8868ba90c5a485c7c2904903720ff25d4cba90b47048c54f80d30676168c0d690d91f9636e47ec81050881168e2d184571686048c54f80d30676120c24087490a7a48b40ed9265178f01dc0864749953e0cec598926503b60a0a2d1c12301a6168c2a084670b461d241658b4302462a7c11e80d306760b7c29e850d16ce2cc483b9265018e2ddc0ed92a1260e443490b859117da18b23a4c12301a64be22d1c119215e048c19d922d2012076c0f28bc704d6079c38482cb168608f406982df16ee443429d912108ce1d2427587830b462fb628e83fc978f2d0c0918a9f047a046419d8b6716621fb49328693236e117c233920d247a0efc2b48b77254616425a1c123047a0464069833b01220094232801d002a023c049845d08da2d0c5e381ad16ce046c5bb92a30a821c2491687ed04d646dc2c88783077e33925e3c46d08ba048c7894b4388da117409180d30a820cec0698a9f08da11745a18b670fda01f47584b43824614ea54fc9211685292e524836914952a0e5418369153d2ed665181d296f3116c8154b43847a0464069833b16f21c24381870d019642bc7718bb514652cb65968b4306d62d825dac53d035a2ddc319824d02192e3e0868e6721292de619d8efd16f210048248bb5035a08f406982df171e09ac6e98f9f0ed6143c8938ca323c52e3e19d8efd16f210048248bb50232032c0d0923d201206b426083eb019e08f406982df1ba6389c3c186d50db2144478087450462175429d81b908ae07bc28e82c70d1a34846d38da91cee2e3a5bcc33b16f204325dac2410c6618c40f38ba897672b5c564855114a12de611e833b01963bf480480d31aba0cec5bd823f16f218c45d4cbab059d2dee39a922b0fde14f25bcc23f26660b7c0f390950c660fb439a4b77a69e34825abc7190e361fc25aac5c70c652d065be8b810f722e0a11ec5fb243208f2592cb57163a256c302851d16a92c8e5ad8b4106d62caa4dcc9b9164a2c843018b22964b183c5bb49b9964a2dec3028b78933f19a4975912e82370ef408d495592aa267c4dc836912d92cc603b8b6695b713343ab86e491631c6c1df81d2847b2ea411e8adb059e22c40f3919916612ec60638dcf0be92ebe03b80671e1e17da5d4cb3115b62eac6bb4b3195b62cc45d58ba916312eae1dd871d041a074a5d4cb3115b617ec19d82df1b2e1c749978ed08237046c0bc4b67835a0432598cb3115b60b3a598cadb116208f42fd833b05be076c0f3892f13ee2e7c58c871d0a3a499403b85f50bee019c32084a726812b6e11e823f20f608f40f188b106760b7c1f58e8f15b522c611e85fb01a60cec16f85a5166208fc5b383eb1d1e22c45cbc445088e11cc5d24b67966208f411f907a9663169411e85fb01a60cec16f8b3116ce10545d2845508b62e5c38e851d268217da5cbc5a51631))) (q (q (ReplayFast.packedGroup 6 0x3b8c6b440958626100c0d081a7037210143f587e1035a07741058211041e1a3411e809504af15cc93d4095812a04140758e1306d2095c7ff8f9122c211043188ba11ce2464c5634257a422462a11ec54501d6158a108c5bb0061082e49b8917056a244a0eec3130636082c78b892b22a6249c0ecc4fb127502ae19d8209008a0c4c20181a7035a0ac204aca6115420ad4546407987620d32033c0670412011419d83130806069c0d680d3012a28e2033c067067608240228313080a100c0d381f70636046406992171dba1fac0e081b9243201e405582f9047a07644b28a43147e28c45228a3b0cfa28f20ecc62f21b20762055c313003a3c5c77a407983720c6c107834e80cf17ec19d8209008a0c4c20181a7035a034c082921908de17ec90c8b25137249a428e4045808a17ec90c80450196031c0338209067601e40ee845d08ae02ac983895c815712dc03380c70196011410480790bf60ef4055821104ae2ebc3a442118676019c06582110089076658e8b23167a2cac1578e0280f317ec19d825304b201e403a807d03b225644ad803084af095c58d8b7084af095c58f85ff1641095e303860d16dd077602280cb00ce0cec0ee821186d64ada0eec067019601144dc85fb0676077477e86cf0be9077603380cb008a095c5cf89b901a62e940ee80450bf612dc18b88b104120464069833b04222cc41f7425784ae24ba1f7cf7d05f108463f88409020a11220eec0d30412019c0658045067648b4108836b03ba033c2fd825900ea01f45b6846f1761077605584b700ce032c022833b245a0824108836b03ba0ef4458879114810dae2fd81e31e0a26e20eec0cb00ce034c1f7404586760114384836b03b90fbe51a86ed14810dae3f5873483bb0824022821103ba032c03380d3147213ec51a4211835a1fb420441dd80ce032c5204095812a28d2022c045116207741048211020a1fc420442118196034c03384b7067604341f7895e808b0cec02280cb00ce12dc18b88b10232034c16f8703242e076c39a8f55021a08441a7c90b05f1084603b8a3283bb01140658067096e0ef405588b1041204640d684090f5e1fbc518833b01a60e9c86c81dd04222d1c58b8b7516ba2dc44a9815f163e077c919807d16a508461088a3e82bf1cfc16c871103f20cc491a88e110b623fc428921f02be0d3a108c33b01a60e9c86c81dd06d62d3c39e821086d71cfc52282118c961bc47918901113a1d7a0eecb4d17062cfc5b08b7316fa2e043a186f70cf21e3448188e5246a2c9c086807d16b5011602280cb00ce02ac4588209023207742d28d5312c2084415881ad081219943d7836b166e2df43268e0a86d70dac3288d6c86d72ce459986791e46192c48286be8563034c29e4211823202ac03380450196354c4b0821105622df41b58b488423019c0658a2e83bb01146a980cb00ce12dc08c80d3139e2cb40ee81ad07de084482484fb12c5077619d92b703ba25524b2c62324312556069811900ce032c4aa84b7062e22c419d810d05f201dc591496396962e041b58b3492c32cec59f836b1651254e37686f317011e465188a4512a628fc5168a3b0c121e42022c0670412034c0228409035a069c4afca35209246aa04ac4fb1481011603380cb12be458410480c7019e3b9c04a8457019609f40228a3292bf0cec16f84b7062e3d540864211968a08445b5495d947629043068a2c808b011404780770062076c04a4953947228ac2a58a448e932d645a94067896e0ef408c8123247a019a349c4850cc5019e03381ad0d2612dc091848320ee46ca365c4551799019e09184b7077a0464033923d1dc61a4e6a98d15024a34aa2ddc45d08da14ea17cc2f9018e033c16f92651b9e119c234920d15b5019e08c8209116202ac25b8317077a0fbc033457388aa11642b245639766168c52c8547149d019e824812301a60cec16f8ee30a7a3f2c384922d1ee2019c0ed81bb09d614ec7cf84750f061b6c741856317662a0c70945638ac6385c70985731c21158e2dd8a4a80cf048c0698fcb1ee214f47d487091dc64124082856300ce3e7c140878314961b6c5418e830b77168c985918a8b4715242a58ace80cf048c0698bef08da019c93245639c2e384c2b780d30a7a168c36d85628b471c2406987831f3e143c2b1ce83176512de19d82090806074c0d081a7035a101445880d3096e3b8c62d44b799ba0ff438f8ee30a7a1ddc63a8c590502098c5c243fd9dc631b2055c8b10412034c19d83bb1756100c0d681a707fa0a8415180ab22421a2a1fec33b04120eec20181a107db0a8484e82a2847b0eec10581d28413082422b845d153e08f419d856300ee04341f583ed04064c043658bb504823bf21f6ca9f019608241f684b70ac60cec03b810d080241241f58ee5019e031c22c845708ba11542d1823d01a616ec34990d917a61c7c38d8f5907f91a4e7728b431162074c2b2871f12c516ee95b8efd0d96074c10785ba8ac712dc54f80c70412116c22b845d08aa0cec98392650ac63bf45cb81db037222c416783bb1756257c345910d055602b4222456387da032c06987090a7912de23d820887fb2c4c650411b8342046a1f6c20908ae117454f80d306762d9c598807b018e4c1c8d4856307da082422b845d06762a7c59880c7260e2d9c03d807d096e0ff45e9910d087d) (ReplayFast.packedGroup 6 0x85410f888d1d3202841da80e3242501ce29785270a6a01ca1d8c4a721ad0e9e26c851e872705f41e5868d0d2216742fa437d893e11dc9338e911d710dae90480b086d309ac329434f853617bc25382411fae3ea4169801300424c721a6c2d7075a3a8c17c434b8a62498a193c3c7261d0be637a837305d10bde380926e85cb0b7c022838f06320c7407f8f92822f045c79e42b1913e2132136d29b119508f62718451089a15b411e88a50aa619cc33d918304af43d4217423d89c6113444088930ce108ee2b7826c846f1ee457d42358c6e126c44542118c0624da107c4a50b0605ac7b8420985463ea2101c2a3257d07fe3c484e3159d074e0a98b8a837b0b7c1728dea83730d2c3b141a1864e2e220ccc57f0a1a3f0a08dca7314de17fc53640cf95360d7c55240c7876a038c428409d80a2123c404887d111e3f7c682843080f3106423481f680eb1d5c7cb4045808a0e441c98075056101de0cc840c80eb01e43868045071e0e441c9833b05be06b406981a100ee078c0de80cf018e02740dc820300ea074c2a0845d0236115c018840b0b363ab42eb411b862e046c611803083a70c4c11b840a8373027403c8077018e033c19d81bd03c6034c386804508da119c22c92af0852177436b859b03a635241f29232813b01141c98391071e034c0ee4077834206b406980790e1a01141c7839107260cec179809d16ce01dc0ff82090b222de436581b90a1a453c2ee84190b364992104c43d087210320ffd2eb0902150204ec04505e6034c04e80790e1a0e3c1c8839316f2389c9078597081907de20a84570cd217720eecb79241d06f603e8b668343011417987e707d206b406980790e1a0e3c1c8839306762de42c0810d241e068436b85d7017217720d0c04507260e440dc8b79018e033c03c870d06760b7c0de84eb0479046e906811a813b01e44b2809c82bf0efc1a9411b882a106422b899f0bb904661df87e5081502ae6a882611a7902763818719008a0cec16f92190e6a0fe41f4810d03a608ec84a4095891e438203cc04507220e041c9833b05be07740698b79041206e408d807908ce143c288850d1d063ba406780c705ee2dec04a83e9013a01f4598862d221a00c42cf81fe813b18cc747862a812b0cec0ee81ad01a60824022839105ee2dec03c850d0a223ba408d838f013a0e4c2c8843d15862b146b187b1158101e6022838104d201141c981dd035a034c1c8854108ae06e410486cb16f20cec12b8581019e031c0d0807900ea4abc458821102321b7c7ba4079812a01141c9839103ba06b406986cb04ae0cec104858103423d6c824811b0bf60e3c034838106ba057c05583e503a607dc5448a79150e29245178a5b0e7e01e41988832815741241c985fb071e06b41c0833b0155057e82483930bf60e3c0d6838106760ab4055c40b074e0efc1dd8a77151229e45438a491516296c37487b102bd025619d81dd035a082412b85810342011417990490726034c1c8854108ae0e3c04e81b90d962de4055838106ba0be4156840b06260efc1dd8211012a46d436f811900ee083c54a8a930f6208d20d0c3bd034205e217cc04503ba095c2c090490726034c1c8854108ae046c1c78209013a06e43658f5b0c5a011428e81d307ca354204acae914e62b7404a8651039236fa12bc045072607740d680d30722150423a811b037208245bc85910fce0fa43f7823d0e3a443403e862a847b011417b80c7019e0e041c9833b05be06f40758ada846b2a545498a8f151a2a4437488f10ca2352a107cd51055e299208dc0c702350686056840a8237077402283910726046c0d0857f08ea3a0c2648c7a83430cec022839303ba034c08d82f324320e3c104919f015606840759155013a06b41ae858108160e9c1dd820f087e08f2107cdf7041e35441308da6841f29dc5428a89150e2a2c33c86e90f66461a0d0c33b008a0e4c1c880d30372046c38f920d05e6033c1079219071e082404e83e503a6147411a411b808a0e3c104809d07260e440ee80d30d960e040d0871b04ae0d3c22c834d015a0be408d8568869b0cec0228209071e027438c831b0e3a0d321a7c33b008a0e4c0ee80d307221b2c104838f013a068412b871906361c742a0850d05f20d361798253163231c217cc1ad07ee164212bc7190e3a11d463884bd00fa2c620d0c1dd01a601141c8839303420efc3f382570afe11d46dd854084af07740d681a1077e082419d87e708160b7c73380d3233e0b7c21f90948343011417b81a0813b00ec04e423d88160c4c1298b9e834301141c9839101a606e4104919f16f202ac1c7838106760b7c0ff84190342033c88d8b7b041e08f403b8d5d1c3e2aea11ec4190062167c11acb191ab90846238856908ea16420dec41905be074c73081bd0061083e95781d307ca094a0dcc45d06f9068636c84190dbe00fc8c481b906fa0682104c1dd040706b483d41ff89d62b6a0eec04507220e4c15841b988ae11740d0c03f00ea41aa08cc2f3037e4992088c31b25d102ae022838f0726199204aca411546044452b406780ca02c2022c209067601141898403035a019c06981ff0406033c0638095015600c4495893909f62492055c0292635025690b82352431019e19d8209008a0c4c20181a1035a101408c80d300ce02ac91687e1019e031c04a8257047a)) (q (ReplayFast.packedGroup 6 0x281c4d8898d14020c940e5867511b20bb445b42d78e261ecc39e89ad13ea26244fe82d7064a072c2c982f7241a278c2628805108e22b4174875d0b690bde26780dc85b30b643d987b513d50b6650387bf13dd089e0688a3113921ecc4e240d1879a28c44e380d1044e27543118962844f034451889f91492281c07189db0dee27544b189930bf618744c6904914020ca415e81fb1362164c0e58227224625bc41840e3803600b417b8df90a5e3cfa068ca31149203445458a5b05b2038c51887cd083228344ec89f514b21a1c37989d313c627f44c98717098a18042c98989209226b416b81cb05f2211c4268805113e1d6c2da40e394621f3437f926f141a27644a78a5914f1034652d8a3101c60d345068a310f9a03444e9845f12c6187492c434d949228c2071ca3101c6292216cc52f0a81038e52d8a310f9a106420b8a0d134625e452c83ab13c61c5c072834d13ea3c1c37f898924de3bfc19481f90566253c4db818b05b20d8c07183dc869b28c43e689d313262624824832903f226b40e5834c951b0e2c7444a5b94b628c2545ca31079a271c091801b005a2a2c17b904901bd2a2e091801b005a428a0d1c3cb03462eb2544c3cb24ad258e4b192689493292450387d713dd29263e687cf13d50e26384874b07121e0a0f9c02f003629240f94a59882e2962541c70d0bb925be45a869911b125ae20c84150dfe17723e4c419082a17542ee862525791506518846708ae006c016896f0a821f244b582f7214529e627989e2941728c400d802d01ae037c0d682f71415273e017801b06864d0a4d5c46908be0eec99f499b803600b472a46518c96266a305c4570036025a243c9f50ca2281a17ac60b139d07ae20c8415005e006c20685d505ea07aa17ec4150036008c117d2e325d908a611782fd0451071e24381c7039226aa06ec01b005a037253bc52d13b129b61e18f20854f0f2c1534a6588d2115c312866294b71f2449d4a598ab2139a522c9ff0c1227ca3cdc4690832117c3cd498b9316291450246018bfa18044c44a578e361d147cb42f986460be2527c7b11275292e37f85da94933c1c0f54a458c0e2622521c623124529062348467068637cc20349c7938e281c50287c91389282e50589ed13de1f144f54a0b9482281c3e88a0a94831f2c3e38a049397272c4ea87cb13a5283652087c10f9a2832520ca090f6e281a4e3ca4113921f144e34a418fa61f345054a3f92761f1449f4a3d9e3a24ca51dc417127613fc27a8909236a24a251cc02f0036008c016892a946f3a6443d932c9317180c302898a946b08142fc4a33926619d44a04a319dc6358a517c5c704f528b622b801b01311c2e38580de936b269c1b389b4939f27d44c2860f13ed26fe01a806a9287271c4a184f9137d273622b801b01320e5404b49b992320d7c48d499fa0b234a24b6c91f127e0dcc48c40c7818e20c411349698bf610fc4914967882a11044914965882a4bb24b1c01b004647f20ecc1d91255079625280910a2e4bf20edc1db03ca00c20dfc0310bee07a40df405f80be3dd24b0c3091e59140686485008033052c00c41658da205924afc5831f39257631d849f0d21002e2b8800a92b711dc1358668927311dc49c49598b8e35724aac6bd1b55254e74090ff235d24e62c781148917122c7ee492f8be2127c492c20d1e0a1a2a485c71d0e322e82482c87101392146290853321a9212671f8a848f370c4c2fa8f1a8bef1064954459d8bea17dc2ce87a309461a422f9c3130f3617ca193c345064d0eb61de83bb1f51038e07183ad10a111e6164847885630ba41588e8485db212417649018f9a0af41ef48f187364aea08bc38b022d22c60d38f92912718240e6817e9117183c0e3817e90b70cdc1c784028d8319dc91c8f110d8114fe286853e9067426c05b48138072444a3c8c337071e1012106c68b041a1a423becf7d0bea106401847718c761a2a3b6c4d509ba31fa3b2c7650cc51d7e12e8e93015702ac6af42639aa6098c6a8475180823e2a25dc46108b212ea3a4c63b0902129c8bb8f9709d63b12388c46d1d890c9e10083268daf09d433246cf9fb23bb47e88eda83bb1e040ee46cb9fb203047f3459b8a221d1c2a041dda41e11240ee401985e600642cd468d8b1a4872339c673201d19f656a8ad30f922aa233dc57723c119e67678fb1235119ce63391048ce347c460146619fc241ba32dc5e318ee4b62329c4d309d61d42319c4eb0c63134c7d7914e8baf0c2418281808b77196c33084708097012c23d84db1ea511b6287846d08c216da2b1c5e323e230b213cc46908ae09e42b186688b3f000489b459b84ea23da2cbc7650ee23e5a2b1c76d0efa3e5a2aac21b006a0fa2097c1f9056a04ba29ec63b08ee4b42298c4830275149e01a91148a3f128c4378f3508dd147623984371d71145609985131ed20ecc0c044d98d761ab470191671c29132626b902886af0144247803706ad049e7f88163024e11847f544b7a1ba43fc92144ab8fca1e9a23cc33f04020942237c86f10e63764448856b26bd117623c8fc881830304024814b05e6135406f444d893a1454238444988d6422485b43f99c6a05f21fbc0371fa643ba039c4a700e50fbe24484e30ada15521f4c05121de204c75d43e58096493a1e3c4db1f55087e21d84aa842b47bc8a184af012a) (ReplayFast.packedGroup 6 0x24c407a87f30fe224ec37486030e52434c199891912120b7c0f1870d035a01e403a885a81eb189426540cd819a0efc068879d061a1f8c49f80f5123d0c3638d80cd061a106420b83bf01a21e5c37285ef127d033649f80d9019a1f9c3f286f2840b106451a40cd927e03641148469005e006c011845f005a247c48b8937056e0f8c06680f5044e1f8c3478933210a24ac33b8e410aea390a07ac917126e0adc1d580d90f5e11a420c845f12761ba419680f50d1e08142fa85fb0c42186c394917b0c5503d619686e901b21ebc810891b06c621ac1ef893110d23a1c47289330c061ca2066c91f0786036438d84190036105c01187950f6a1b942f787e30aba156449d8911125203d44b381870102243406684f1124d0f8e1e1893f01b20f8c07a89228bdf036423384570ff21c0429c43e3922e247c49b82b70756036422f80231da608a4234846708ae1e4416483e30ff2089c347902112360d8c2f78e0287c703643d784150fc624ec374832d07c621a447289690e511e461148db31bbe378c3c8908514b237323c8c2291bc6378480b8dde81eb1ed438d8415004600b421f84410f22208403e855d0ab203d23dac58521091e4620a90850ff218a421f47138f221c4c4ee84ff13c91e464a3895109ea25123b2cf7501e615923aec417238d1d6e37a86e9135d1c4e27c84f713d91bee22b801b012e273445846f3805e006c011802d0ca11b0e04c86c18156245235fc93b12360cb439483a906c63be44704651947624aa326c4171f71132e23484570832105434686ff03c219a42ea4487890e2684328899c890f121c327864d13f10b262c79084845308a449f84cb049a0b244b3462b8bf624dc06c87af083224c4315864b0bf219bc35f42c98bf6036449b87af055a115c22f84a9097a189c3148621126224ec499864b0d821b0c48b88d50592239448f832d11f9132e22b841508be132c9918964899710641148f1d126624dc11f84cb0c0617f449d868d1261132e114823f08323c7449f893708d2115c00d84cb058a245404c86690c9e369a265c933126e11a420a801b08be245c34786771b52432c2068e7d0663192c4984229855a244c49f822905ff24ec49b8457082a117c265860f11c223fc17f871300d2259c25e833108890bfe06c87af08320bfc0fc81fb0eb6245c4998941176e19bc8a64331899623ac78588e911ae183c374833101b21ebc22b845f0952421425e8c210d861614337864b1262186451987e72042247c37d891a845303643d782ad08ae117c3ae85fb126e07244b384a9210a12f43f787e30c3a247c4a086f3126507262fd89130036008c03480830c46187449889330de2192c11481c90396245448c87650382485a3b2c38f070e247c48d8329075221aa114d12504511d7620a801b004608bc90c89191226115c20a802f0036008c22f8937097a111403f85df0dfe24c40f8923a8eb710640fc81fb122e1a1c499471386621c4a3a8c37306c62692389c22d1e1a132a37dc32907520d8c48046f38e7a0ebc925468d8832105452540e381c6262c30789fc8cdb11ac7a2461f837a3e2203ac3bf00e9185e37f87c88c1718fc3b245ef828a1a32226c417089904be307812e8b6b0d045b3437586ea2f3a2a0c4911c0d0bde28682f689d312848b144c588ea37fa255c47d22150a7614e85ee880b10e43a843eb877e305206cc75901b10f9e04780aa87bb1254898439180ca3e8a1a6d3331cd50bde23a8fe885db160472f42e78d423012062c46b01890ac66578f7a8187326406142278832187a0f9c0d9127d0736113894081b328c417680d8823313e44a740e3883217ec4c585f513fd036606c8a31147e281206cc0d106861c640718227083203645208407061a0c4c1df83b913563e5c82489b3137617e437386ff06ce275c4c981a681b30364068834301c6089c234846708be00b41ae892312c6264c30e862320921cd437386cd034e0efc08c8a8909561a3c163838506b6052c1d141c7838e26144c181cd1301069e504898f140627ec4d9864b064a03760e582b081b328c44e580e301a20d0c5188227098a04641e183bf0e3211a4233841708be036477091b50e6a1874366815f0f4e158434780e7265d036606883431bf2038c5188227098a0efc203801b005a03740d3839101b1069e4d487cb1359037617380dc81c7034417b81a70356038c016801b035a03620d3c2f7044e119c20b845f034e0c5418683bf077a0ee403a83e713e226ec4bf85650e0613a44d989e706ce456a0d3c1a705ee0d345168a3107ba11a422b866903e602aa1eec9990f9626721a6c1a705ee0d0c20283950f22282a0d3ca31082a006c011834d145a182c16581a7210a01fc22089ca869b28c411384c507d60bdc1a1834d0cda12aa1a6c2f708d2115c22f834d058e1a3c30b866305ee0d3416583f5139e0a0a1a6c3dd0699131650487cb13e10f7617b81f3a09207ca1a6c3f505ee0d0c90b834d034e266a1a6c3f505ee485c50540d181a2247a17bc93b14620bb63e2893685b307f448b42d7947206ac4864227844e24fc5278a3080eb11a42338317077201d2113ca31044e0b6407182ed20920bdc4d886fb1dc23b342fd82d713a90bde51882d901c60bb437987b3044e3b8476685fb13a60b5e4c9861d05ad0bb64ed87b313b10b5e51882d713f2))))) (q (q (q (ReplayFast.packedGroup 6 0x119c22b8419082a008c22f802d081a17548fb86cd026a06a40c981210aba44d407383cb03023b4c059868701c635aa0c9c09901a204d407b87f90ad61fcc03a82290832008c22f81a3016235ac0ce85f10f3234b46b48cff0326345a0e3c46908ae19a40f541478452380c09a8147034f24fc48c837b1219051e1148e03013201d420c8147033a17d418988b112d906764c5898713fa183c4ff41478452380c4b688b1062626ac7238f0511620efc310413580ea115c00d802308be01fc087d269097a2592071c0e31316261a04cc0750132043c37f801b0046020c03f86230bbd043e22b809908be043c25e862324d1043e52189648133026403a802f003607c423484570cc608a406e81351bf5037603a8140813301d4017801b03e211a422b866301ba0d74114811906863b740e687ef01320a0404b819d021e05064898919039624c2087c46908ae198c087813587c624fa087c46708be1594011802f003600b47008941125603d62a58910813301d4017801b03e211a422b86630452026424382a881bb01d4114846908ae03d433492bd0c2e03742439085038e37ec08c87ef03e503d649f846908ae03d422f80dd097a050433190850ad61c6403a82290832105c06c87e30fde04641e18e03026a051c37286e70e5649a403480290be2069c0878985130e18043258e44821f07444e189a71736043a0e8c73d01b21ebc19483af1202219443388ff113a45343b086750c9627ca014c469003600a4011845f005a08343be868a828f08a4234846708ae006c1bc87568283188c346413581b21ebc4c489ad1412271419286f50e7a0ebc1ef886910ce212c44e82e90ec2072c323896b13e904664898937057a247a06ec075082a006c011896700d2020c21f85fb0c4624fc30e81191226246449883e312660c9437a80dc823326244fa89ad13fa072c37881fb0455043e08786f5064a03644f989e903f61f8c3f7822d034e270441a83af10d22402087c1cb0c9637ea07ac075005e006c0f886ff08ae008c22f80f505fa12f493485df00fd03d603a802f003607c422b802308be188c04184bd12cd01d649f810f00ea03d40878147127d03d60f083e280eb01d40878647127e08a407a8285028d03d603a810f0c8e08a422b801b04fa026203ac10f0c8e24fc20c841500ea1b4c2ee83e280eb03d403a8479040208a419f82530776006c01181190c4e17f40404119927e0f8c08740f5821e24fc08c80f507c504661e18119061207440a0839f00ea24fc06c87f307921fe40878647040208a4011845f054202c42ae813483a324fc087864704520e0c0a3c147126d046603a893f01b21fcc1e4832b040208a4129825102320c7a0a3c64f1229046649f80d900ea1fcc1e4820104520a8449f80d90656043c03a801b0046117c058836b01d21934313833102310506087814702820e6432381df0452115c00d82f8833f106420a8a82828f11a420c848703c61c340fb4141821e191c11481df1dc60a12087c46908ae051c3318669021e050419c90d88283115c2348147127e03640e8866301ea1fcc0878e8905ca0ccc0878e11045224fc2348457028e198c07a875b03a20f0c03a80d90fe60f24334832b044e080420b802304f60fb47db85fd0c9a1e4c7908f7f0232250c26c84ca821f01d449f80d903a211a422b81470cc603d43f983c908321a1c3fc86690656089c3d782010452008c1ae83ed1f6e19343c9810f02820e8417085fd023224ec48c83ab0341050620c841705be231a087c55d082e2a340878a6d04a5043e1cc875b033e0d7406c87af06120d140be810f1286246c1d48bde826b08a41c1827f074204d40a0817c828f089c114845700361b0c114822705ae115c00d827f028e025a1c1c45700360de61c582f9812e09fa16bc227045209f416b42e58ea226d216bc45700360264154c2a91229074603a82010452089c19f82530bf611e41dd893f01b21ebc23484570036008c16b86630cd22994313893b01020b9448c82f906ba0e0c0e8873f12350be61dd801b0046020437d827a85af080419f825308f20eec22b801b00460be404b89cd0df6048c201808105ae18a451d42f984fe1b02154ce15231a35b2113c93f01b21ebc20c81c1044e03d40f081e3126e24ec48a891906f205fc2fd86031479089e49f80d900ea10641e1855905520be411386870fe50cae38c871b0fe50be60e080d90f5e106420b89371212247c498893306561bc474288b31136227c40188e311f20be447e891912761c0c0ef87190dca245439d9236855311a422b8663066601d41008229082a17bc15480031c7a39648468e528bdf01d4199893f0402106431285ef0be915661e18075045215641dd85fc8c4b0364234802f0036008c22f802d0d161f943f386508c4328cc49b45fd840211a4011845f07da3edc8bb83268ab30ccc2ac85ef848e259a2acc45f00460f0c03a85590e320c9c058820104520a843cd82a48ab30f0c49f80d900ea080411480230fe61c6c1e4832707d9132e06c87af0d7d0eae30189df09f2252a08cca050232278a186c30d075628121f1c9310c9624da1d5c30d13fa17fc4fa433388be24fc46580d8861b29142fe860313ed03363a1807999e6434a03ac45f08d203343488205045224fc4a08917126e24cc06c87b31e46240c45c88e52472) (q (ReplayFast.packedGroup 6 0x170403983a70ca5050600d863b090a3b14253808f1bb6050423685ed0d2640a496a877083a33b8c69540a180a614344318581200a053c26f80a11e4e457a0e6c71d25b507264828ec8835318ec2538ca722ee06a20e3c42107ee21bc10980c720b21a240af82cc837715248af41ad80d212a477b40c780a63a6443d919b03ea49e204ac85d03fa47b404a832f018d06ae8598832835317b40a041a7806e01a4254888f111a21c443d8421119e49e20d1c4892526444c47a92df10ba47b42c986f7112207ec4ab9123065e46720cfc50d2239067613d912683271744332418fa526444c37b8ff6831710840c3ca3710dd061622791ac8283006c31d84a7012212043888e8c826b01442478035042904be32c800706e60b0a094c1ef03da06ec38786e4823b0b6c16e87fa82330e6c91641178d6e3daa087c185031e062c0c38af081eb052488d808f0a26006c05f8043206e04741d981810bae039c078906905f6035a06cc481250a420206ac01b078a376c3d440d18dea0baa066c01b1b7645b41a940978912469a03ac6ad096e237c8c780e500e901e6110830080eb0ed4909402f8912376474a402da02e3682014c5c70c15008e18b840a8037006c51880d500ea247c49b80230fa624ec37e8a570606482a011c01b1462035448f89370f82250200dc01b01aa01d42348419082e117c3d787e90fbe043c01185e10d1600a4196802d05be1c240178097126e250451983af00f20f7c1ae80cd0b2e1b9439d874b0f1a246c481836111ca245407a80d0819b0c2c6548cbb245a090498f40978bc2106420a85fb13160c340f185da80f3219447f886911ca043c1d78029065a008c03a801b0f5e1ca436286ed0f1a19d453b402f805a043c03a80d5005d00b600d80750fbe250401480230bc2043c00d80750fbe1ebc1d7802d0252064c3a18937123228cc3018078805b00a401187af005a246404b890311ca08448694097821e0ebc014832d0046178400d80750fbe1ebc49b8a331236180c3c690d3170e1b1c470836f116a24542f5838d05b100b608783af0052008c2f0801b00ea1fa43d78919065a106420a835f115e2e1c43485fb061a212c38285db038248c2014c01b00ea1fa449d4023803601d43f4893b126e00a401189330e3a00b404b810f003601d43ef87af0832105c4a0891912260ebc869911f11d20dbc4dc8837122a0b843a5838d0dca245c3828141025d025e01680970e3a043c00d80750fbe1ebc2348419082e117c102861b0d220f0c3b480cd123224c448a836f112503360878075071a0b144dc8e02812f043c00d80750fbe1ebc06a8119025208140c98941123219bc1d480cc805f04644788128805b01d438e87090832105c16f87670dc9008e00d80750fbe008a014c01b00ea1f7c2fd8023805224ca00dc0d5123e00bc00d8023005a24ac06c8075026a14d44938419082e28c43b98767033a246404b835f12360b84372871f0e32045c494409780ea1d9c3b98779012d04d603a846708ae243429d8707026a28c43bc8767033a24641b880978786025a0cec0750ece1dcc20c841705be1b9438f87190e26119c22b80cb1e2503460688930832701d448d8937071a0adc48b413581b224b2094c915057624da087c0d5123d03d637585ff0e51036606a891f0fae24da04bc02f005a006c011892b00ea119c20c841708be295c37289411eae025c70940d58036036403a846908ce106401784170046117c01680f50fc21fb41e189271256250449b8707012e1d9c372871d22ee3d5c06a40f580ea0f0c087870714ae03d2087c0d9124d00a620c80290be1036603a8419005e006c20b8023005a0364518810f0e361d14094892b126e0f0c3e886e50dfa24ea094c075021e455c49487450e36106420b83c30dca1bf408bc4f11275043e06c80f5946201d44a089370f7248ac49d40d980ea00bc00d8023005a1fb43f581d881ab28cc65c4097812e03d204cd193219e391204bc5450a8e1d74494407581aa026490c8333012e01d449f89370392259a06ac097021d03460f3819e812f01d4489893f013201d408c8337045211a42338457126e082c15c83bb122a216c1c790d90cc60f8c04b8e1512360db448680d5035614e204bc45700363b541408129012d026649f80d90f5e026406885fb127624640d0813500ea244c49b82b9122a046410583bb123224fc11484690046117c1ae81a706ce246c744811701620fb410682a4828f06b475441358132043e03a891305fe24fa071c0031ac9037634d8d6e81a3026403a80d105ea00bc00d81f101ba37da068c09900ea08a423484190036105c011845f005a034408c893f01b2038c087813500fe067438e85f50be20c3c189820d0f263e4c37281470e1504d6068813500ea046400d8023021e01fc1a080e30452051c20183bb0415051e1ca81c6826b01d400d8023021e020c20a843f08ae006c04b807501a20464234841908be42143f38925125e24dc5198da8821f115c22f810e81c7105400d8023059208ba068c09908ae006c0688097045235ac49b893b00ea183c48940d180ea051c0e382290786026420c839501a20cac3f987f901c609e409a81a91a5a35ac0ce85f50be217cc18c80b30f32060467f8d6902ba25c44bc860f12f9038e04c814700ea071c1ca80d10ff21fcc1c581230452) (ReplayFast.packedGroup 6 0x10ec7a184290b7217246298632835311ec6268d4724a215046618d13008210ec7a1851308521724318415b894e02440e88579091212b44478f3b0c8e0f0c2868d5508f6453c0f28635004a0bd4020843b1e8602b421485a501563f0432a86b518b1009623d850d189a3f040128383198500966268579091212b4446887b222a457c01984df2352411c7e24015802212241e180151b4e31c46c084810c76056c684805721b6367c28684a305720aec0128d211eba205c42a84310866137c2f0868b09b63f643cf90f882b7120463892f70589005600883c302b6005400e81950352070c8388d0b21b636820e1cccf21b632fa0d4c82f20a636820caccfb004f436c6a3401d9afe436c68040158af2005400e852720a60c0a00ec5791b063404240863b03ce0aec17d8d871a3220944468153096a1af46b292951ae204940ca40158946352c67d863b05724104012801d002a009c9128f151255056e6af80bb894e120431d81a9058a45dc16f40118cde15e48d1888f111a21c474c80110c8e3b241d782f88023468c4478871111a214c002866f095202ec6d38df719a200e4008841f1a12133c1d482e91b3e150469040bba3462234002866f078612a4170835f0b4a06740088cfc80ab341c2a08cf88023468c44788710072107c268835f111a21ec74c88950af21224208808b00ae48547ae8e9d00aa45cc2a1811d02b61c5c27984f103fa22f445b88bb017620ec42b80110386071414883d70669067604f819d07550b862548d4b189a330c240863b05c20b14633819c875f4d7c4488957111a21ec44788710952371c0018cc301f30ab407c419d894e371c05684810c7645dc0ce43ab99a632fc61c84810c7606a40cec6630f0206721d4c0910572371a17eccd3197e024415c42df833a319c16f408d9dc635740e88ee31a7a023405c82f4811b0744771808d05fa35521cfc0b919a90dfe902867e85fb191c25485792346223c44688711d323b246a6836705f333ec90a8f5d029e0be2046cee303a202341cf837f1b5a369c6a58d8305fa0c0a1bfc37f0752357417e8d5520e233121d4cdf720a635021cfc08d1dc607442bc9287242a223c0a7815310e20be401c841f099e2e341ccc0d91a290e567b48d2485f33da4689408d9dc6074469e808d072a0be46d38d831b4220bc181c0b919a50be6254830305f20e640578d091a02341c838882f197d0e666b28d691ad620bc8388cc685f31aa47b9889112ae3acc17c8cc485d3120417443038606368c4178cd4872b0744771808d1a7a00e41ca8d0b1a0e4684447888d10e2214c20f84cf0a82036467c439583a23b8c69e808d09520de477181d10072468c4478871083e133c44688531ab603642a08d14871712046d185411a4a0ba671992e72069023669e808d05d2342468590531a010ba61748d5e8707010421d842885d31294048850d0786120411382e909520dfc0578d6520a635aa1bfcda920a63612174c2f905d10c0e6d490711b090ba62bc82e90d523dcc44889571d663312174cc791b0a335426b805305d2044e7d58db0811b34f42bc8005234600e4447889710e220ac20f84cf19fa12a41818cc5015a35442868091094a120411386351f56122420881731a2a023422981130f022312089cd151ac60f6c13d80e10812354c12f908302262efa1bcc3671b590dbe31d902686db15d42588fb32605050631d8141094e45da04ac9530c6e122434d925b112a234c80384c7006e200404a418d806a063217ec03520f243ec17e436ba1fe3d720c5c03903160d821b3c0af00050c0e6e3830300050d86244803925250d7e01c928f23450d2e1768e0d07aa380a19bc50d094a089a174c2e90b850cce86d8d5a81bb1ad406e43318e2a1c5c217432f817e0ecc115432b894645e47ab43299d020a3441e432587a20dfa186c44105fd0c0e0578cf681f3014c01b90c324f201b407c8420812b015c92d869b111a450c74c809521b90c068e88eb322ba201a17fc89112ae014c01b904b111e2234438887b084239b421942fd8af20f4c25a8a37100d0be617c8d5485f7436c82c84a31afd0be68388d5c85eb149c66241a79122255c20d8053006e412c0d342ed87a23d9a174d0fb23710b9625191771d82089a170ccfb00ae472c82c84a31a8d0b7e3c086628253010411f812883b7109c264412988f609ac81185d109a6135c335876b0251006e00d81da837f006c0df41e58036079216ec01b0b750b6e00d859a85b3006c1a542d78036400a166c01b26b90b2600d92ae858b006c76242bb8036421a15cc01b1bb50aa600d85b683d3006c0f442a180364bca142c01b23e909f600d86848193006c06442798036476a125c01b1ea1090e00d8746845f006c89e422d8036454a115c01b215108a600d8eb6844f006c2384031803600c210ac2752389084646f84d518c900860108242833b006c2408ec508da0672105cfa900c60f2c0be42058036093431d803d1bb6128c00e802700fe0404084932f1db24d420fbc4811d7d07d635490e283e745f44618a7e83e31ab492185af178107be176853a83d7147c7644187830e107a0f3c63b07b904be2d7821d025d04de00d8137094e3d7c02e803b205a02cc04782771bb605f4184831d01d205046e441e38eaa0d620efc24b07e1076600d8fd108f6129c048842b0852))) (q (q (ReplayFast.packedGroup 6 0x474352816782ce383208ecee31a7e042c2158d6f11ea04742278cc6823b23d44468ee320ce35a411e881f1156345a085cee3095235b40018e8b1d9233fc06e92c10a3e35a200ac3af01723b8c24480390216005475a8cd0802b02e413e80150d7a042c08e80111dc606740d38cd519ae079c144d017199d069e24482e0823b325c77184a91b4e334c0c681a705e9042e00a86bd04fa02e401c8c9700223b8c08e82891b5236ac0858d0903ce367c960841f0842133c2d2935a821731c41e1906502160ffc2c68e29036e051413d42898d7a06741e180391dc6120410c863b051210842d2839885131af41e18ee32582147c63681671b4908667718218833b0f0c771819d043331e40b38db0833b10ac6228d0f02cf04fc339411d802202e477184a91b5a06346d790171b4200f4082819f10c604fc85681671ee9039677192c10a3e368200ac0150172106c2548cec802b02e41b085a504fa3b8c00a825d01ca120475f8d6081cb3b8c0554015817223d4446887b1d32225442184890072444c26783610b52169413e8c9700223b8c20880150116015c74e90dd0a8645cc08e828905161c542f580e51176215c10c82c307b20f3c0ce935b1ac5067670a91971b5d005605c827d192e00540088ee31aba12a47718c9706c216941e1839f033a419c6d184e3007a04fc08290ad09ce2b2a1cfc3610b4a12a47718c97031a1204686863b07333afc1e2866284fb3b8c354925f198a12a477180b9192e254c0c68011091200e43549113099e46b44468ee308220e7c8338d5b04fa0e621cfc95307e109f611e8c94831b000c68540b99dc602e46a84169827e403a05cc13d075e004405c8ee308f605a4354818d04fa369c1cf8cd1075634248338d9f09c615b41f38dab0f122b2c4688ae687cf16343bb8ac9248e139c287853887573b8c1f3439f8d523b8c02983ed0aaa338426f8d091e9a367a13ec6a900223b8c13e90e9198909f63548ee300a60fb42aa8ce109be323c67e418d88f63b8c130818d24b6223c79d91590b4a0de47a18d5c82d33b8c6d4816920a636b20b4cee31b5206341cf40b981723b8c244801102d234046c08d65094e10ac6c183ab0d6a332425791eb20ce3d944468d191afe053c429850b07dd05a60088ee302d233fc6b583f7198e014c18081a59f3635a20b4c0111dc609f46848df702d2367c7a6906709be0fb466841699dc6129c23d809118de31c42a284e30ada0fb4668804100ba3d948328f4f02d242ec0858ac900fe16340d289931b5603345538acd0f7a2b3a13ec0111dc60fc404883f708f610642158415086a3d34107850d1922160c13e8cef00c63ca477d8f74886b3b8c667818d1b4110ae1e180ba882b3b8c20a8cc4883312246258cc30176352c35a9145039e22346a3887b082f20fc7a6441589c60fb21fbc43b258d0fc67718cfc87db1224759900b22bd02e605c813487cf0f8c7cd8d9e87c7015c7718ce11e561af469083e31b5504d67718d5c817304d477180b91aa90f8e289812d825a403a05cc01100d2015c771847b20e2010421d8f430852172426983e3078635b463a83ed07ce02e21f6cee30a8a3384271856d248e1af4600858d1b5d0f8e21d847b008210a42698f430b9241c4771901707c6324c62c8d6907cf47641f3827f13290f8e00883df8d6a0ed428683dd8946160c01743b59dc6356a051c4a300ae3a6443d80a321ba0a1c0a7868f086a393a09acee3076a331c6b28d3f026a35b431d84ab19360f163c0827a826b3b8c62b8c550cde122409a90170d6235a40508e0c876b12a47718057076a3504664844107563acc4908d83100e0ae443d90571afd0ed60088ee3076a0f141ee905319a50f761da8ee300ae122410d8eb3006a2f24403814f1d3221ec051915f050e137c72783d50c76171464d80c720521dac89f815f246629721ead0571b410f1677190531a950ed677183af031a33121d7cee31a790eae7718d41031a35921bccee31989076625381d906f2111a0f7c58103dd0ea68f48fe485c33acc170911087073fe475943799fa23d1c2e5863308590bee02b82fb1b890dae7d5834b08122fc21afc6bd1ec10d5e35e8014866b3ebc113430d86d6486a181c63b0a3e4142180c48919bd0bee84585751d3222348f042f98eee2d5c33942f585c24d7a174c60700e10b861ab830085bf1224254830c8453178492941958946065207cc517044d005601b885d23da086c00a40239dc603e466240198f0209d400c9349029608a41798293074a1124122802281f33b8c25481d108820a4455f86a901f10a460028d84845309d494b41fd88120d2c55441fb89c635fa0e1c1c3249907ce25481c5800635520e1d3351d11065628b8643044d063e68c80951981056e12081f281f300146b240b99b3e36848388cce811b0de46c14025895203e40014015806e12248f681fb031d00467718d5d03a23b8c0468011002a009400e81950a4e02e40e1402583a215e424484ad111a3a641e1850d0946056c23d80250a4e3314020843b0852071462293311eb507161e189211f8106a618e831702f23d6a012c47b0af21224256888d1d3233ec7ae90dd1a26489411486430049056e74c8d011eba437443c8d18802b07442bc84891dc6023400a84ad111a214c43d801107860244253815b1aaa11ec0d482f50082) (ReplayFast.packedGroup 6 0x741e18ee3202e0104081c1e71ac501060208c6d1b4a1ddc0c384010b1a1fd4081401d8902027c7718d8703ce00746bf808903a10696072863b002217ec1e180571dc612a467081a5039207442bc84b5111a3a6482c8f5d0946406c68f41c9808217ec55f8935057231b40c386791f9a36920c3c4810eee0dbc2c68186834b10fc6bf89d10571039609680111dc6039435086b71b0a36c47d081d121b60f1c6d140e580223b8c09e81f100ae338402081a5078600442fd8ee30b06072433c81db01ca36c20edc577240d07263bb8fab157e2d5c0ed41a580ae004477191371b4504b624083c300223b8c0d286a10d761adc6b28c591ade38340f3836f1ad217342de90db1e5613ac0e8812d1a2d069677181a51aaa07240e88579096a223474c8f5d00ae33842408ee31ab60aec68a41c980ae33847718f9b1ab506960088ee3039206940f8c1d10af212d4446887b02b235820d2c05719c200447718d611d7a06920e4cd651d7a36120c3c5cd0b7a109c8e44073800e061c00885fb1dc6122403986a10d761adc67f8d6f1c1a1204048863b094e0dbc162822f124a14246b48bbd0f0a15b42a98f2526bd01ce0088ee31d4a01cc0e88579096a223442983f10122072431d84a703e241341108e390a2635a42a08d16844307440e480911dc600447528579096a223442981f1112a210c1e1821d23f2088431d8e391c2631b46244221802207440e4863b094e02447718ea50af212d4446885303e24134284887b0912138c21782290aa507c631d8091090208bc1628d7f0a26150468c41c98122004475283c30bf63b8c0e48c591ade35942f18875008235a4252850d209a18f426b85f11f56383433c92d6839300442bc84b5112a1ffc4218ee3043a47e40e481f101220f0c1108c79189235e2110c21d01220f0c17385a5233e356c252850d209a314c26b41f180223b8c43a8d6083930044752813c80e707241f8863b07863b8c048805d094e419c7b28e350166053c85d81f100824134284822118da144428790651d2e431c03f919f067e01cc1d381b6844315b41f78f25096907c600885fb1dc612a421f8ab91afd072600881f11e8207220f8c0111dc633fc6b7906710ea35a20e4cee307e2419c0e480411ab611f400885fb1dc615b4271887f07ce36c433c8fcc839300447718d8510ea35fa097c6a10d7635ba03ac4a30ad211ac34a402d99aa02b4686400780223b8c003807519a602b4685812f0d421adc6d68daf005a062e431819f029e137c84b90dc825f3b8c0568d0b025e36b4771805719c23684251850d002223d4017888f111a160c4388e9903a240547ae8d832036348a097cee3015a342c072c057226e004203ac01101ca004435685af248622543ff812f111a21ec1568ee30316237c2a187170bca313c03a418b9dc633140c3cee304f904be11087270c29039692188950ffe234c4478f3b111a16bc35684890bc621d431b9137248a4bd482a8e5d0cfe002413287250e461d041db91850f1d028e921888d10f6225446986ad0912178c31b913720c219fc2a68008800f3b8c0038d5081433b8c6af40079dc6357c008821d0d76490c2d7826103e2223c44a8f3b105a210c3ff812f0caa001c16186150c721bbc191872505d502262b684e307cd004609a8011075d005627e919c802300540088089006a061c11e80a10316028c2868583013a21c46758f9e8147106c0348ee3091212a422080a305fe03920c5c0a1006a3b8c244850d0b0607240c585a50516358c3528813099e3e7a0e4c4810a1a19bc20d80691dc61224254844105fe12cc0518d0f01224afc252820f052e4dcc11340a38b06028a050c2e11dc612242c182f5039236b4050829505f34d1c6d742f59dc6122417a844f01cb45ac0728d0e85eb160c1e18401234a0bd481d8cfc85eb160c686813f220d0b8601a8ee30912131c22784ad22d615ac6d7813f0802441c6858219013a46744389260852b128c8eb423d830e00447718f9b1aa908664038957146e12320e4c035039108160298ee31d32031c86e90310f52053c6ea8d1883773a6443d81bb21b9069e2888226830f0224771912b1ab503961e18db118fa40ea051c3c3027e0be2044cee31a7a04d4044837900220054771827d049a00e424481a7049a08f42c18039014603940c383c304320cac102418780723b8c0c585a50516061c6b1428b8a1a3eac81484cf08c611bc20f40e59dc612247179113083e21bc0728a371b5909f60568cfc847b02b4126819d03d7405c1da41a7a2d6223c4389360833b3b8c6838301009e32ca051cee31d163b2426386b110de21cc74c889126be15ac2b6819d01463b8c74586b11d9221bc74c887311224d7c2b6819d098e3a740f582871fda36c2051c50d049a02b41e18d0d1a1e3a9c2008fed0eea4c640519004833b02b468390eb1b49061e2bb86a515a102267718d5d06f23b8c044843b1aa9022600a80890021047609f861f12bd042e24484110ada08f467884ac81730a6c0e6903a81470a5439792b2802b02e400a8011023a3b8c67f8d3f021600e40ce8ee30912405c6b481871c1a1a948b58d6f111a18ec05141879dc63eac0f384cf030e35ba0cecee31a7e042c240848911ea204c44684cf10f645cc93d8bbc823b02e400a8ee31ad600447718d3f02163164649842b1ade)) (q (ReplayFast.packedGroup 6 0x440e88ee3012a1ad447a888d1d3221ec86e9173029e137c72790171ab50256039801103a23b8c04a90171b42128c2868583031600bc35e8dae812b0f0c039801103a2001c77184890c76120480b81cf111a486c8b5809512b23d1c814866318fa36943b5877b1c6249ea04ac0071dc645c447a8959031901ce0508ee3095201cc323809501c7038c67f4095812a01cc05081d1228a223443d810324a205a204ac0730c8e028400881d1000e3b8c254809519f901ce050801103a23b8c24484a90132061c02981f103ce01cc04882b9060205a490d8d9e83e312a4771809909020f0c00381c118b233fc6b282c5207e00dc288850f1ad6068c8f186b71bba38320f3c4810c760f0c33780071dc617ec7a385c72052198c3b5877b0e9234041ab8d0e831b37744aa41879dc6001c0e8801107860722050c0a1095201a4089c8e7000d0286050801103a2001c7718113202e061c6638d69043e128c28685830316392401741878226028480b801107be0742089c0a100ae00440e880071dc612a41e1818d043e044c6b68da70d7633846d084a30a1a160c0c58dd91b5e223433d41138142015c00881d1000e3b8c82181e718b235ac0c38e0d02261adc4468ce124aa35a20f3c007208600440e88ee303ce31c41f18187039e36ac446835e83cf015c0088ee30d7633840e7888d0cf607c463e81e718d907c600390430022074477181871ac5073e00881d11dc63a6443d90dd22e6053c26f8e4f1ab506367e88c3919a6063431d80891e8e1b943b58c9a8143001c25481cf1dc633f40038ee301420a8461b40a1802207440038ee309520284048847b009a30e40ec41cf80d2239a0e4c0a1198906767718288831b111c8218cd2814333f46298dfc813306346c140958006317462f8dfd199101ce6848cff1d3e3402008cee31ac201cc0e8801101320f0c05081c9000e0904771841124b6223474c887b012a067404590dd22e64a7c2a78d5b18a604720cecee3188a04740ce40958392496c2fd8ee3035a0de404a81039dc6040a04ac0951aa907267718d0b1dc6001c8528d8318ea405c6d0811b023a334a0ddc007015a06120d6c007030b12a447340a1815a12a4050869b19da001c2e5804d0d360904056809106f221742f0818522124afc53e801f21260a5c886862d067a0b320c2c1cf0769026600880730131040e2278d008133026477181031aa2496c4468e991dc63a0467e41039dc6342c02b8d6d03ea342a04cc4a900063b8c6aa90a5000d004603981d1026a004404c800701de44dc027905a81df3b8c89b913900ae32fa04ccee3015a02646d38cd10d3623d40d68102813302b40c240119dc635740088ee3226e015c67e401189523b8c0018011013236040d68cd120ce367c08584e31a422b2c077824e802344e41bc80111f4d061677191372272013c66991090146333a096d1371ab90226269902280e706940398647000e070477180890b8e06ec0968185055a09ac149813d006e4dc40d1418580e6022409681bb02ce3b8c2448d01030a33fa0ddc0071dc606ec9468cc482cf3b8c0b341bb9dc60fc40b3c05703ea3542044c073000e3b8c254808900d23ef489c8d091b02046e10c8037089e467404e8e6309fa439a044cee31aba001c77184a90bc60224135811b087e059c8bf8cbe82cf00fc2ec8abc8237001c13583c3095201347de85d10bb208fc09487190235022677180891aa1046e2f1811b15b2183457040899dc63af467e407387860744771809100e612040448c792256368c252850d044e04fc224927a8113001c0e8808907f601cc1e18ee3225604b40b488f50d521a9462c816682d33b8c244888d089e21ec20b8d7e825b001c2e38fd881f318fc07c408980e6014c03481d1000e3b8c25480891b523ef46c08301089e367c259850d02d236aa081c44f1b01022603483c3000e3b8c2548fbd225644e463c8da31b0a129496f80890d6e09ac9778db114fa08c4880408980d2001c77184a9025e4b7c7de8d8480e70744039800706f204d41238fb480e7074477185fb00e6022483380111f4e368a044cee30912335466785e31e9a44ec26f825680e717ec0e880071dc601cc056805d002204bc61d8adf0bc602246d887391f9902262a28481011101ce771887f19a9004612d8fb4800f0ebc0088ee30912001c87e824920fa201c4ab8e9910f622448af84df00e643740a7812d037636b46d0818b1c9e040a0ddc12d0022001c83e88071d3201cc74e8287091221ec8e785e11dc606ec31d868f0946356a0ddc011000e09240d2cee31ac104b6008800720fa201c039848912ae22440dd84ac80e7001c008848920fa201c43d915f09be473c2f08957112243f40298ee300e64944089812d034a329c1ea819f1b5d0696683819f1a1d04b6008800700d212a42fd844704464112089c6b71ec1040e0e881171b5d039615c8da480e70044003907d101221c48088489100e21ec8af84df12ae224487e83c304923b8c6d68c791a1a02446c292511b4614342528f4d229e074426b81170225010643084cf0ffa03f4283401d8e4e1c8c364400786f2001c03980110bf61224254801d0836405421f886f10e621ec4489173095a13d427b84ef158228749018ab6803b004477180e5034a1adc081801d03a2436c1da401d825a039400881a50d6e) (ReplayFast.packedGroup 6 0x2860a5815a8133005400883c3000e3b8c05680990d62028414e818d18be031c6c3418d9dc600440568175800a3312063c17510c502866c0800519a102660568ee3091212bc04c8cc505be355204cc0151dc636049888cd0812f3b8c02a80a080eb030496480b5053d00be02a80111dc612a468580991b0602b40634015805e015c02a80111dc6005403a84b72396053c0a98f691a3d01d68e58da0802b3b8c0088055005e062c00a818700ae025c2f084b7029e450c14388df09be054c03a418780223b8c6d7857d023b48540a78153171900be771802f19f9039626d804b210100be01780ad01ca06b408e418589b613ac878914e823b02b402a8ee309120474921888d10f6331496e81fb22bd04760088ee30912360c6d08cd325ba4682072c02f015a001c1e18ee309520394629811c81cb00bc0568ee3091203946aa86571989039601780ad01c90476048847b009a0762072c05500223b8c6c180c7800a0bf2017cee319fa3b8c6a880e500aa3b8c01780c7023a11ec25380111dc6122447a8897105606141428d5b1a2a0db46a94185894e01540088ee31c2a36842ba9303050a348a08ec00701ca11ec7e884a701223b8c1e18fd90296030426d85c105b6314c372411789b60b6c36540c79dc633f40638ee301ca045c6a88ee300aa0a040038fd1012208bc31a81e5002205cc26d8359023a067c2c0871f0786001c77188f5111e3cec23f8d5e823b060c3c1834b08122ff45f38bc511e6489a08bc0e5018e07941e180071dc6314c36540e59dc601540f940c79dc6015423d80a183e633f202ac0110306001c77184810c760154063895920663774050834b0812247415c811721b635a435e80e4822f00440c18ee3000e1204063895920660612063c05500ae18ec00880071dc6045c35b80c704d638a48e580e508ca267a063c1170d7601540088ee3018e47346b441178bf6015402b848100220f0c0038ee30952460408b907f20662f2c2e785bf0ed6047463684eb0422478a08ec2b9087e274208bc01100aa015c8c08183000e3b8c24480c71ad2047418682fa818f00440c184a900aa17ec003818b05722484063834b08122472063c63b0142174421f40558c76120400880071dc601544ac90331bba061c33180c719fe1af468740c78902256481981831bba18ec050840906960f0c04884a7058a0ae416c85130a52031c08b857516a1061e00384811dc601544ac90330022060c0c2cddd0c760284204834b155d045e08b863b12b202840c1812516ee316c81f411789020b142898d21188e40fa063cc6d207e367a02ac48100220f0c0038ee30912015483f826b20662f2c71485a50b9e16fc3b58749188a340468791e309d6045c2be86b7111e2234961887110f6000420e8431099e319202ac4810786001c77180550d761adc67f8c591c1a0b148ee8ddc80ab001c00881831dc6031c08e8489095e22344298d5b00aa3b8c6a8800709020b142888169002215d424484af112e20ac7718d152606354a0b4c781029609d417983a3074a0ee41ad411d8c761204049851302663da405f8227058a0ecc0c080f101ce4b4c765801b03d2040e86a92b8818f24d415c40a184ea4d2204ed1371ac102566ad80759a2a01d428c81c280e722846b0402d815e00b2017c6ad0d7635b200ac6ad0d6e36ba008c0071dc612242548011012a00bc034810302d223d425686b10ad601cc0c58295100e21bc47380151b0d01ce08180a1005e01a40038ee3095201cc438809d006e0472039c0a11dc600bc2448169095a01a400384a900e6201c4738d7f002b00548e84073812a00bc2448169095a15ac0508ee32486367c47a86b11b4a07440398401177600440038f4718da040c02983c310f6031c862879323a21b946bf84d3009a172c8d44169820602840178069002207440038ee30952223474c887b21ba45cc0a784df1c9e113c08ec8e71afd040e77181d1002201cc0508cfd21da356a050d12b005f01cc00881d11dc602840178d5b094614342c18f57023900be77181d10142333c2c18ee303a2004403980a1012a333c0b484a30a1a062c081802e82d332fc8768cce82071ac466b40a18786001c00881d11dc6405c0e4409580e600440e88ee3091202540508169030a040c6d084a30a1a160c0c58dd905f1061601b80070c7609ac2408e2920662f2c18185a50ed6071a0b4c07303a23b8c0b48c7519a6040c08e8da082d3028420d8073002207440038ee3095218ec24085952066256421f8169056208fc48541699dc6001c0e8801100e6120481989590b7e173c1358e29012a0f0c61c8cd7033a13ac35b83dc81433b8c04a8007014205a46c18069030905a60348073078600440e880071dc612a483f863b04d61204714859520662f2c6c38d810886173c2df876b0d6e27441728d7f040a223424540a19dc6001c0e8801100e602540508d8319a6013410f8da7020636842c1818b1b5e19e40ed4103a02e0252050d07f18be41fc1588cc8812b01cc156801103a2001c0e08ee3014218ec13580950dba31141588cbf006e068c2408e290b2a343c35b8d08814301cc1e18007002207447718d0b18ea0a6c7eb8f2f016645440318f49046240e204ad07f04d61b7468040739dc60254039801103a2122480b8d69094614342c1818b1bb24d1c706409580e6)))) (q (q (q (ReplayFast.packedGroup 6 0x22e045823482230c64088411da0923abc12281ec808b00fc18c83070466479c0228ff481c71f2c071411b990a1f0c75587d515d5044e5718ae70f622b92085c7b3111503f660f8c1d0f6e2fca07cc7d10f7e2baa077caaf15420d8c572409d812a027470b40d381a629d2071c7d10fae2ffa06ec7b30f962fda069ca6107c2298a067caa315d20d8c55840bb87960332051cac315821ec4562409d953a033c1b18373152d02360468bb906ea2f8c1b28be8812b2acc576408d879a2f845dc40199dc60062039c75506a9015607d8d2a80870fe40584041904e20944118e991cfd00ee13d8664803300646ab4031a56a00541a98924804b0b241294019803209c40128277003100960008e09000237d431d84810032023c11780011c5600040188025003218ec240808f045e00ec83a8ce704360b1428784e70292010c577814104aa111c5ce403b800233646db8053070500c60128001003236d401d8143011e01741258136804b000470484810002009415d80311c5600047718d45199a00d410d9251201643ba018c4810576027c00080311b2a050c07a403189020aec04f803101ea000486d8d30806312040008d991ab1009631d84810032023c11780011c5600940008dc2804b015c012402da07e02ea014c481058a14446ee85bf0b9e1d22012d0e52061007604980bf006100660008d58802b0c4c7828f1a802306cc0db832705a1003616688328013099c98b40079dde3b4a002c48122810006254800102260022000c0090002015c0038ee3043e04b400880011dc60024003821f001a00546d48005096d00360068ee30012001c10f800100ae005400883c3003200746d385790d420ea200ecc530251006663c81291b5900367718009000e087c0008057013a44dc0fa8d6a8013000404f80111dc60274006800924b603bc4468e9921ba3d740a78f69031d00267718001001a002404e800700320074669811b1b05007624083688033003404e8ee30032360489c8cc880330034771809d0002015c89b811b19a100360008ee3013a003492d888d1d3243740a780111eba4c4a006c009000200440038ee3001a4a342bc811c801b12a421f8007001208fc04e800100ae004477191371b4e15e4240826b12b2485422581ed22fa054c84780d321023482004c09d02ce0002002c14f02a60e52000c0071dc6000400c80051a12087c0d640059dc6005400c8d0d000a496c4488859111a21ec44a87ff11a6223c00885790c6e1a6c61f8c43000e000402684890bc6415489b90610cfe0edc006805b00b200242708741004a16942d385ab2352007402040258c22104c00e4019803206ec00040198002001c254805500323b8c00a8d0d000234247d391f11fb1006600380010952015404e80050c6e3b8c00a80dd000e0004026848924b6225444688d310f600646b585e30146418433f8d6909be1e1428684a50abe160433c8e0d0e4a158c7ec4019813a0014771925b112a223c79d801501ba00047ec86370b4a19546ae87ff11a6415415782e6800b00047718d5f205e001a000cee319fa001477180011aaa191c00a80110306001c0e08ee3091212a41b380031b4600b42ba91a10cae0092000c13d002a3b8c0088005012a00542548ee30022060c0468481000e01cc2e380010132006435486a51ad238340858029012e345a00cc5c7013212046b78da31af21af40058db11a4a00a404b4001802a12a47718011030602340398001000e171c240801103060f0c771801901c600a404b8d150216356a071c579030612a42c881fc80e73b8c00a80731ab9000647a888d10a6005400881831dc612242548da306020e2c000911681331e0436b402389024a12002cee319fa0014323801500223b8c2548095038900167718cfd013200540088ee3012a3554048850d002a12a477180110306023424084a5044e001c2fd8959078600140118247221a027435486a51c1a031e7d580af89ba42da04ec0150349001600a84a91dc600440c1808d000e17ec4ac83c3091212bc0028895111a225c42188d310f620ac1988173004600646b08d51002215e400380910a1a120425282270c6a17ec0e08ee30912313c68a8d5321060c941e8814f02a2055407e8f8d050e1a0416085e92619026600a801103063b8c24484a90132191c06386ad013a160405784a9087e060c063809501c6000c6c3872507b630447708bf0818f36a468483671b01027604c8ee30a1a005400884892486225444688d310f60274057cd011a1a167c8ca409d8d5a191c0c184890952129404e8d850cae00b4001409d8bc618dc1bf9060813304d4254843f1dc6005424480991a163404686913b25ba1a8489b888d197e000443d911320c2133c2788fab23fd0266254843f1dc600540088183000e1224048808d094a02540b9848101f204bc0b480991aaa444c267836a81333b8c00a8001013902560c184a9015e0a44016402fa1b6367a00ac02f000e12a400a8055843e239a00acee3002a3572017c02f03d63b8c6aa805500223b8c04a8174804b223c446889110e221ec4ab8024812f3da48dd90ae812b3b8c2548dc719f900be01780551dc6062c0c380950d62358a04ac02f091212bc446887b0a8617848b984df1d3243740a780111eba015c8a182870a8a3b8c04a402f805e3b8c04b809919f9) (ReplayFast.packedGroup 6 0x3552022c04500b30ccc6ab402f805e3632022c475004211142bf8cc51aae35740ac888503b620740b48d14804333f40c18021008a10f402c85c7048e2d5404c80851aa219bc152828d014f2f6c5ca82bd17b1021620487eb028612e202cc045087a008402c828d1cf2060c7e380851b1e35ec6c5869d259e067440d850b1086346c46e81391ae5021614681830cde08d46d081c51c2604e40bd8d1f054a074a02cc0211aa101160228cfc80af057409f4045804219bc42280451ace36346c5828d0d464b3c2b8881b1112061c2c48d9307b61c943c487d8808b01646b582351b3d008601f866f047e046c010826b25120b5416785d904da3b840428287008a015c6818d07185e343a022c26b047e0b3c16a83bb078631c402240579632015c6c582231b25015e24d805702b2221440e80a702ba369434f8725025d0086337811b047e00846848d0b1a06178c1028d01118207d412e8ea120a900863378021023708fc01f843d25464a0c030808a804308fc6ae8d570042357c83188c1050e4db201cc0110072046a0b0c235199d046e08d8cfc827f054c68f411b998a03ec24d8d3d006a01ac0a78153262503de07d8079a5ca356a02dc94d02ce2c32013c0271a8500e60c5803919fa016c6a8843d1f8e355c1468e9d102e21547cc8d5a80b733f46ab8d5d00b33af46a84039831600440c1866f078603dc6228039087a0934043808b06320c1c1898b8e807333ec6218c3f055a060c3378d091a06178c1028d01007216c402c8d0b2512341c0fe887d110221c445284230a82133c67c8513037501662d880390bc6124c31b869703ea016c82a9013117e19fc41c83b703f2016403c40f7831600f407b843d049a4d5207bc0f71aad041e2bf853e81f3436c6bf40f79f0e015c6aa8d3d20263572045c34d069249ca010cd550bc619bc7ea930903f5005e0a781531ed2084a008c1d10a6233f4010818b002e0044662405184421582008c13f0b1619bc422801100a208646dc91e508c2491c97d821f1e72022c07c8da5046a364a045cbbd1ad2304c70640518b1604fc42280f708ea01442aa82351b1e350c0458e791af503de23a8229046639e46bf4051908a126c2c58d67177a35a48af8881114a0144706914723ca10dc2678d65006e068a028cd690ade066c0b08ac880230f0c09f884523ca491c267858b098210dc24d8051002235ec01b90e71e9500466dc846125f6162c26084370cde211400884e31f322b244408885110e207407b8e21043e168a028c13f1b72118497d866f108a479492384dd09aa118c2c5810708ea4b142ca82190ed641cc77e821f1ab601446318d431b263c843c4856f0236407c5f28c1b0596072c5d3405189c6304c6b140118eb201446bf8da1006e107c43b886f11923a6443d85430bc200446d28f3925fe16942d9862d0482351a008c49b080200440d9825d029e09cc33b80a681ef100485f8767036603dc89a85030e421fda11ad0e51d01068e0d18d66846735a40458da0845335a42aa8d46843f162c97d82a707d606ca0ecc1d91b3508760ec8ccc8427076468e421183b232d20dec1d91b6906c60ec8d88820b07646a240a583b235f200bc18f087a162c25d813f007a04147ce92fb2506005c91780d6804307441148f91045200846ae408b806e3fcc40a88711ffa022a010c21f0b1600846a880a51882311465f8d031ba2092401b8232814b3af46658c6318c208942aa83e91a8600dc3678d7a804304fc2c58f9d020a06f41e681b1029e0ef41088cfd0d46041401e849b051a3af472d80a518c6206c12e88430582084c10e8cb31fea00846a1423399f61b3c680421f843e0ab41084161829e35a4781816122ca345a114c1d91bae14c40c542238d3e3f3a110c2a70abd087e2c584c123ca136c2224219a01e11846dc42118b163b8c6a88f9d027e3b8c629861e840b3f540fd84e31a0d011602282aa83fb05648378d0683f7101421c9149248e19c202dc1f520aa124c34b85e30c6e19fc1db901300ae016c14741f58b5a2332008c4012202469400841ad812606b2094c2990252429a004c14b0011045e0a5811683e73b8c6ab41f1855a46c412a8a7083d7144c099832e822f11ec08b4145828a49f20f4c50b2019079e0a283f50b06441a0f2d25109c614020eec4db01b1076e26d903483b312a40c741c98ea60722039c3550ea601ca0e7c0ff036907263aa8226838f103452941c58d3a0ca2000c0011c35070e4798d5e835f138c0d741bb826606920dbc037212106b605f8dcf00e901062b880408273144c09c8f6907664a2c76540418932142c0928041210506967ed83b31eda06020d1d0191f3100060008e188117103c0458ff2833b103c04592ce83271fe41df87f0831f3b8c0c5c18b0002355a0c6d0bb2199062e7718d58830f0a945ee408b903a022a0bac26b032502261e1826b1fa211f42e8808921bd037606e8bd117e905a624d8f8e82cf49d43d2874f044d056e31e85f882ab38440008e0e82a3120423585110a1e478c331407380e63b5404982268287115485a40f9828603e457187bb15cd050e56b8ad30f722b420a0c461217100b60a0802c80eb327c03a413d8926196a096ccad025903763e680dc826f14f400c4111861e044206ac84f01a904d65ab8fa4825f19bc2b1412d82960772094c3130b39)) (q (ReplayFast.packedGroup 6 0x144c84483b3007a3da485780bf08c6024c108815505c6008c05a82ef0ab61354730928b0dca035c2fb805f870e4d2202bc513001212040238093001e027c113863d026642bc06c90891a2213540578eff063a084409f8514808f002431d801908ee024c24f80418a26089a004cee3001100be23a8513026642bc28a83b3114e041a004c00f1ac23b8c0c78475008200bc0c78009055a011c4768408808f0104017818f001223b417682ad02910106004802f0082015c02f8061008e027c0bd8e1307a237140a980f680c30024017805f1c26015c020809f01ea387403081531b89018607d91bd006e2024406806b10e220a424a841f0322372a02fc18f008203ec01780090ae205740db9119102e20644ab8855105249440cb83d11f02392c9248e4c80af002401780611c260f44020818f00be002404f817b00ae03de03482ad149a210407b40618082002407d802f0ae2057488c8817103221544149251032e0f446b9405f88ea127c0f54059a1b635ca020c02f031e002404f8059025e03d466d8ce919c6054c020404ba1b6384a017c02f08ba063a017c18f00c2002402f92410096052c26d84c5013e05ec1568159005e015c07b822523aa0964523406180be027c0c78061108a0146098805080bf017c0c78009013e052c03084751a46363c86d8f5d1b42206c09c8107028222246d387591b5e0f6c2bd86b924521f6a02fc05f031e11d42b590c080bf0024156818f013e01840a58475093e0414286857f05ee041c0a081a909aa1dbc09f87a30202158402f929d1e5225840874101893e11d4030814b007a05e408c80bd02021d7c17980d680bf1354286803d0ac225d402f824b0ed904663b7814b007a3cc40bc8311017a04043b680d7132e0bcc08c4105831e027c030809f02f6063c00480e502a629442c481290d662952072cd1f21b6346a030c49f0a26327c030810501c9052614081c314f5050628681ee827f15fc2868fbb23f504e623a857f027904162bf8f5680133b8c6a88ee302863b8c004401788ea052c060877f020d00260c588450012041400b413180ae056407d8037036e01ac24a8d8a820b356c0db8cc480c311d424f80930a2604cc05f8f69215e0ecc115818106a24a2c18e876d027e036c7198589071100260c58475093e005c1e1809f00c2232c422810502f6015c0048129027204c40a08e151b42363c0058d22828316b43558b931d9e2e42098cd211aea04c46cf41399b3a1c946908d750263002c6c641299b4a364c0a48d268013106c004903d038d002611f8008820b024c2898133017e3da485781a5076608ac0c08351063a1db200bcee3002d02960a9815d1b89005e00b80a5031503ce23d8130814b3e1c4228050804f138c09c4017804e0874052801701f608740d888e7092a26fc08240e58afe11d424f80930281009e0798051093e027c1e18e271fb2492401780e502f6015c0ac802702523f442e091d501d6177c8ba816118c6243c0c2416181f6436c86e8c6d102e06144ab897705d225ea0accccf199633040a4c50b115104a6072805701ef03ec50840f3813e3554286857f093e136c7ec80f724920bdc7168705120e03cc0cf855f0f3e388a079c0f302f23dd4094816480f3127c3cc858511da15cc22c845b041a401434580f320d9009e07d8027006a01e20a1c00f1ac105060ca813e80c311d485e8060827f144c049876d206904f621e916e81cb11cc07241398862220444385048263012c0f5412f829246fa08ed0f71c2d003e04f800e823712746dc411180d207c2010c02104f103e6235814081ef11ec0ed40a1860e044204cc51b2385022e4ae801881130df400c403980720b12043cf1f0031021625281aa80c300f4951824d087a01840458086808b136c8f2403988ee0062010c49f0031003e771800e802303ec037400f8022062c01c8cfd0042003c42280451cf202148c88098808b0084022800f108a022407d80a1205e046a050c0fb036e35a47fd8d9e811333446638ebd1995003e00780450042331407b8037205e014607c8d7a801f0114135802108ea060c337850d093a15fc7e38f570112111412085c70a5616544518293023a18f43168bb7001e17e2022c021008a32fc07d805119fe0284683812f1cf2340401b90ab1a0504be6838d09044a01c4403887b24a2340a050ccbf19fe060c07d849d0afe232c68783db0af62aa450f8961132101460228d0b0c6e008465f847500a2341c24b812f1cf234046818037081e341c2b880fb09c6494444c904f10fa133c67c887101424202097c04500a2341c68580211a12340c34b8cbf0c6e11d40298fe5026204f44408d010f12229468785410b12076c67c40518042011465f80fb0cde143424e857f025e39e41208d01006e340c2498053233a2024403887110f6107c21084310866133c2d284df0bc238b4316855f0fba0142097c045004232fc07d81831a16342434b857f093a143431b8cbf0cde340c2f18131027a34043c291fb0abe03cc7ba86db0dbe19142f8914f1e66252208dcd651ff6360204cc09921b635a46bf886d1d0102660b08cc6810b46446658d671af621b47f94045808a39e401080850666332c04c8d8a810b011401091911aae39e49368807198a4a946aa4045808a021204cc1b71af502160108e27198a355c6ae8d5f0262) (ReplayFast.packedGroup 6 0x36b208fcded1cca39ec07d8a2907a6288c403867523e5042e08280231c6e03cc004851d00263b8c6d78d93001202b41bc925110fa21c46c38ec91a9e02fc178813317d503ce004804b0786128407b80a1063e03cc7718c7c81e7002425080f70142004c082804b0f560f0c18f80f325961c7c6448c83190e323434c81ae81e7002425080f301ef0024031816f016103ce004804b07861284050831f00121c6438f804b020a1eac056837901f615ec07983fd0e3e1e2465880530922138c11b802681e72c3457c8b0f160a1f142968b10812f002425084bf098211cc9784023801202b400484a101e64c9c00440138012012c25080ad23be004c04b92990046109c992409989c603da025c00909420a5c0b88fa88027002425091df015a004c27480b102de012c185810d012e4a64313800904de0b54289826907021e041ae80ad06f202648e08c8081331c6c38c8c8101f628945148a23144e285c0858a12812f002402586d5012d012e00484a1078611dc025401380260f0c04c4013801212848ef830b023e04840098e75080d004e00492670942477c09084770e32004c865801f020a049442880cd18f9049673a80088243002400f826f2532189c167851301520e1208fc0090daa007c25091df02c604ac08f826f2522189c893411f824e002204cc00900c61284050831f0472002404884a108ee047c026801f020a063493380a1001e144c8878057024214bc054809905a60aa461e411b9f5a002208cca2314360af4509410f84c6357a082c1730011040e3c082148123024400440cd812a24f4066410185662e8a02dced700b50026771800881ff38d411684c281f33d4c0f540f78f122bf2010c0211ee903d6250932508ea128425f83c301423ae473a809105363f5c0e68fa900260e9c92c9175085903660e4835a819705d4296902281874bc475c408b84863b1a033c0910942089a02bc63b02b50136039817107823ea200cc01905b1003623b8f82800711d424e850d00ae01640108003001a3dd2000c11b0002022a006c3150f4d000e24e813e8003083c7a6800101ea129453e8fef01b100061e18001094a14340b680f502d6129403382028003161c0b584a501ea000c7b887951ec6143407b800119ba024420081e70186441c53e81b51eea4a740aa8e7301961b7c7d586450506089c29b808c800705ac2c384a514fa4afc001926b07923de2001c58702d6337460784a5039d00060b5858719ba129407b8001181e29f461a81b51eee05b407f40018786000407b929d02d6161c66e84a5036900060b5858701ea00040269023094a02442868f712352453c3ca8c8a800303dc0b5858719ba03d42529109003e004c03280631eea14347d586d10db61b7c371816d1eaa003400080030462441c89486450676024c8498537026a175207bc58702d643ca07ad0ed01220ae4422800300023d342c1809105721434884806302d611ec7ba8f290da20514483853881d71e2407540f18632018c00340eb892e138c2f1906f1106220446988a50aa6155c228814f22061a0a06cc7a702ee0362072c4a122d10386302860f17f1035e1e480cc816718ec01c80b301f20b6406b40d987923ea206bd1750cc502d6003806302fa0822036c03500a60f44405806c814b1244013409f89f22a1a049c091066d00260048cfc811f174c2128334810b0c7418c831506124344042408b801206f2035c9e102ce3062030c7790331017e2a284e32176305a02bc2270cda015c2af40598db6145c02b87650abd015e28b874d044d008636f8645089900661219362801b02440064009801200840a140158032127c23b863b0b8a249400a80cc80a303ac823404781c2078c1134009890604ec004404194d629cc27d84f509fe299c534929d142500be43d92511aad00860c7925d00133b8c004400f81260102004cd2b1dc6050c0048087001e00242bf8018801f3b8c0048087001200bc04f800f02f600641f2849f0c763f642c48020805f00bc0078050805f0024035802e8063006424f863b00c200c413a8004805f002400c84770c7600bc2bf8f37045d00be00480191f0e11dc31d800f013e05ec02b8059029600bc09e8533008d00be00480191f0e027c007817b00ae01640a5849f08ee18ec072815300be00bc204834b12e6089a02fc0090032127c4654059801e002404f817b00be022c0a98a2b024a0164709408b801e039202fc0191f0e18ec24f9177025a09d4043801908ee1e0431d8663093e162485e803080af006424f863b2556232c02b80870ed614cc16c80611e32017c0fb406b8c76006423b849f011e089c8df8523010d01864928015227d00864928015014a243c010405f82be0b1c04540578032127c23b863b12b600c43314047800a28bc331402f8a22006424f84770c76006c3318521010d006e492835301f20c4c782400f9dc6003c0ee8008801f0024023802f08ee003c24e857f05c607aa007c0470036003a025c5130126089c05780d8801f003c66a8d85036e368a017c00f03b1006e02380930012003c04f851300960d7402b80bf02663da401e83b303b2127401785d725160c6407880d720ba06fc00d81028097144c02380930012003c04f805708c602fc09990af1ed200f41d98061093a1454945831901e2035c0df805f00963942030c1331a22))) (q (q (ReplayFast.packedGroup 6 0x36005884501ba030c0228f8706f2014c92480b920ae22044528541022a2214408857101f60794267809902420f0c7ec8473014233d483e8071006603c430784292132288c028808e80173b8c9248f8706f2002c8d880f3008a01640108085008237dc6ba8035105e097c036800d00f2367a042c379030635cc07d83d11426298c8d9813c808349240228f8706f2002c07991b100b200843d78183014203ec7c08a13100e03a4086887b13220d249288a6300820f4408e405986ba49247c38379001646c4079804503063f64050805923aa03a44c8810d1e0a298c1a4833b14de0f6c5398a5f0342180c0884059808a3e1c1bc9249001603cc8d881888043060c0aa810b14c5002e7718fd90ba2357c0228f8706f203ec0058f81100e21ec40787ff044a49247ec85a50d5e18543928d5724a200846b180791ab500867c38379008a03ec7c0880710f6014c7f28d60801749247ec85d10b82174c0228f8706f211cc0508ee309b631bc6388d8d022e13ac6ba83d10016367c2bf80891c5a016403c808b010a0084823400b81f649442b8800b1102348441486491ed102ee00f80bd00850006000810e8123024405d400981ca002205ac001016a002206cc09101b101360268008800f0004003800880cf019c004402181220082049c0930011022e048808a8007024400140b3801202440594059812201620afd2670011021600480010109023e048808e82bb0634004401581220052023c091008d045e048811682b700044de40258122000401241598122059a01dc0010075055e80e80088087010c004402d805a0022014c02900110556000834a828f00040a3415380023eda0a7c00112c1052604882dc815700040554145875a00220a1c09105b1050604882d6827f3ae400440398072002209ec0011f2504ee0008e3a81d303a400441399c6a002209ac391001104ce00090d082634bc4004412fa55a0022096c001057d04ae048824282533b4c00440b7816e0022032c0650011018e0318008824f00046b641218002316208fc091044d046e00082a2822b000468b41138002100a085c00108110416000840a81ff000414040fd800209ea07bc0011c0903d6000825080bb017400440f380020952078c0011a7d03ae7d48008816302c400440e38986002206ec0011ad1035e0008d50819700046b740c38002359a05cc0011ad502b62528008814312840044045808a0742044c091240101ae08a8008801b00242508da90d3a1a9c6d38dab001a24e46cf90ab1a69016e0048091094203fa027c009000203c2025c00900ca0804261402780020c1c189840a8047024400480bb01ae3ea200cc71d0e362c6404a8cbc8027000413f4011a5960022000cee30012008c0c784a100220a6c7d4814f1fae013c0448001039a006405080131a4631cc6c78d37216607a46d040238012063c00884a105363ea40008013108a0322008cee30032357c0c792890012063c25091df24ce02b41bc858b004e111406580231b46367c6c58d47002234ca011c0090026063c25092670b16009c465856b015a0de406e80f30096008c0758d20809700240c792670b16004c250802701e6232c23b80ad06f234bc07d809102ce03746c687890d3e016c61940279aae00240c784a10a3a232c933858b0ad6004c056837900a6356c92880f3110a20440118d19254a36f2011d25111022294271850b1c4a08ec69d40198012063c9658018800300042398022800300248a883c30172000408a88ef0095008e0048fd70786454405c800109420284061845b0236009c2fa86d900460d4a013c027001100660c78019108a0ed2013c29b0d2100667718d571dc634ac00480ad06f2014c0ab800901223b8c0098d1b015a0de40c7806b0a3a346401b849100a636f407185450c8e12840c680fb0ae24944013887d0e4221c423a88cb08423b2425f8d270b4a344c08f932b069e46cc07485b500320332071c009031e1514071829b1cea4882071c0090942004c10584c280d700240c7854501c601ac77180131cea0372079cd390ae203ca071c00909420284009829b1fae3ea4031839280d7024400487af0a8a3b8c0c784a101c611cc25f8167031a15ac07986990f1201ac2718d8d216230ca079c009002602b41bc8d251a7232946c840e38012063c25080ad264903766938db11a7636ac3098d9281930c2485040a981221eb43a681a68027004c0c740a58cfa038c05287cf0f8e2fea052c0e317fa1f54618409781ba03f2025c0090942028414d8fa924b217d436c864124fd008e2c780968027002473a83c300460294004829b094203dc05081cd00960c7c0ef83b11f52004c23a8ee31d7212fc14192590c320d3a052c009015a03d204cc0530149008e00492cb0012024401184a101ee004c0568567021a0d0416982d508ea003c7b490af01524a041c680c91c65008e00480230a3a012c08287ab094203dc00980f30642042c72b84751dc63ae425f84ed013204846c58d33001202b41bc80fb18d6368c6348699161a2bec3c5878709c213940898b0b209218743118af316122c1c37c85e682271c8427881130a5a2bda090c0090132128425f856b015a0de49538d3901f6364408fc0530922138c0138afb0f722bf204cc009015a0de46c18037023e026469c81ff1bd1026607d8d8f0132) (ReplayFast.packedGroup 6 0xf6c1ae80d1142d00661ae80510082014c1a1838f072e284c5128a17144e018410d9304802f063c23a856b00d50056085815514350046004802f031e11d404d8055142a00140004009805e063c004805d014211d41e180871d36001c18d803c8013028400480e900ba04e4058807908ea002c002813f108a01ac092807b00fa4d9c76b8147001e00440038641003a00ac07c80170a5a3bac00c4011840e0072004c09908ea02842bf815d0b120174058800b000a3b8c0088013001200fc0128042802300140008a85142a2a0409d805b013d00260028ee301fe3b2c0094005831e04947718d63031e00440028ee30f021ebc695857b0012412400f8015012e035464e4015803e0024013818f00223b8c69580fb0f5e15fc00d8029002a3b7c39c803900a100a6050899300a2046402780a6803f00243d7818f002202841a180528013063c00880051dc6009c695857b01f61ebc3c084810012053c047801f16062bfc3e28b00803f1ebc050857f004628a451287b1144d00263d7818f000a1e0405280950afe006c0044015805a00a40028781002a1ebc0c78fc70902028400884c10036056404a9049004e007c91f8df90299007e38c818f09820f0c05080050f021204182872d00fe00c405b801f1de603641d0852f0a46133482f806680630c140c78fc7002202840028781090205f4958800f0cba015a016c0050f0200543d7818f1f8e120405084c10036056404a802706120c6439c8735020601a40184029831e13047e380150036028427690bb00c604cc05b401b8f5e063c1e180050f0212040168137003500560c78fc70f5e0f0c0028029006600b400a4033831e13040148ecd0f5e3f1c24080a1000a1e040ac80a28053063c00887af1f8e00143c084810cc61994896846b24ea04b40ea80a2804f1ebc0c78011014200143c0848100de01e4422813f00ca0214013815a801b04940c74005831e011c24083c300da011c0068005006600d40148fb10e661bfc9704029806a0014771804700e2060c08580a518fa0f0c01483c3090201640334035806601c400281550306042c006800b0142011c2408739003638dc09f813101c604e40ae80851b8200d40a98a62806b2abc0708aa709c639a2019c071030600342408309060e04fc00580a10262010c28980328053017c97540059dc60f0c05080470902162401a87f1032602a4002802901f900d62408047001a3b8c005803b090216245ab83c30052054403380350c7e012a01dc03b01fa1bfc03b403596ae12040a887370a71003603780350bf63b8c05080710306011c2408647027e0494011800d00a2188c30e862902aa412401d8a63155e2ad454c8aab155a070410b86f90cea3fda036c57f01261434716806d015d01c60c7801103a1015e183834700ae18ba01cc07f00e1006e0508083012a00243d0863b0072006c89640658016028409f802302620254071813700fe1ce202fc15101f9012e18283432049011e0c7815f0096148401c85330ef61ddc240818f0142004403381490cbe011c38c8eaf060e0c1403980c50169012e2bf818e808f00bc240804b090200d43bb81f7203e199c3bd85910a66002c09f8047009e04c4021800706360312025c06b031d00d60c7848101420f0c01680350b121ddc5ab81930fe202a40638092806b0f0c0168011014200d4240815f0afe057402f877b0a66148429681430292197c316804b0066007c86a9133062e02d202fc3c3005a01bc2bf80110216002404a8e370142057424080470216025470b856b00a2191c077809d019e019415e815501a6017c19c804b04ee01a2032caad156a2a9c33a854d0aa2474c737402d807245e401640358e3a00d40c783c3005a2edc2fc806501c500d638e86e10c7a063c240803500cd017e2c48d3a80b70004771809111b61cc439c834706863ec437f9223060a032493b80ff00e602340f68e151c2e4b345eb8bc30f6e2f52029c145020901060a2805e805f00440c7400184ba446c0008d5e802f0174044805a8007010400140018316002c6aa8001015609746298c5108ea00bc04980170b32168447b402f829611d41798c5318a202846ad802f00ba01e401e808700a604e405882871aba355c06c92d30cc20e740be8d6107e6055a017c037181a00bc43740a7869248fa038c0a700e204045f84071856a0adc5cc4025861203b4073814100e2075c01240ad908a063a04cc47500d5023e1a0923e80ff0c1c182811a80f3028402e8128807b017401e80b1025201e4193807e80d301a407a408b80d203ca03fc07f06f101e603c837880e301c41bc408982120de203ec07d06f101ee03d8378810f10f41bc403d807a0de201fc03f06f1017602e8378810b02cc043401b88c2006a041c7af0199000e2bf8002806349c41a64015802a00c200bc017031d013605f80ba808f013402340418082063a040c475020d01fe02e808080f30174041407180ba01fa037c12f06f101b60568f5680c30894028405f867e041202cc0af0a71014e02481ac80a33b8c06b404581ee002c0c7404188ea018201ac46b08ee028463384bf0286198a019c0a10072001a010c0d9074100360a283430225002e7718845001649240228f8706f23f6405080b90186037407d800d23e2032c2f1806f01e2174409386370d2e3f8c02f828701d5)) (q (ReplayFast.packedGroup 4 0x140088013018201240018007098a013406f400788ea0f0c05084dd1f5e047c00785250041000e004802f031e0284074923f068a0c14183830b08ea001408d8007026a03ac0019367001e166403a40119dc6001407f400d801a002407d8070801b00440c784750142001400b812b001a285c1cd8709024a1e0a006ca0f031e00bc006835d06e2286c092810a801b005c00a801100a2001400680191c2e38543598a22803300642fd800d00a20e5c50d8a1d00362894314811880370024028818f001600bc0028a230fa6379c6f8885f02fd0066006802f2446289400c83971436006c6f787d31445006e00480611426022c0f08a210c12288a00cce170e4a379200bca0f0022063c5138081002e285c1bd8125031e11d4050802f0012008c514801b14360064085401b8e7a0c8c3db80d0802f063c0408a27002a283c0088475014200bc006801706ba0ddc0858a1a802f008c8248a29144a1ec439e86e91c2e1d8c1c788fb14363c2c196914a802b00440048051031e11d4050802f001a00541ae8017143e15fc0118a290032286c1ed801d144e1cf400d83872092286451286e90371006e006818f08ea028400b8a1f0afe008c514801b003b00bc008800d002a005c50f839b0a5a036a00dca270e7a0024028802f0022005400c8a1b07ae) (ReplayFast.packedGroup 2 0x1f300e200240008ee3006e42ac0568d5a800300040a58071001201140008123031e002c77180ad1ae235fc1e88f95104a21ec9288d7a8003000c0068009005e063c05080e9247e0d140478051000a00044248a7a80070034004802f031e0284074923f06760c14185808f1dc6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27266 : (runProg 6 (evenMask 217) (s27266,get4 s27266 0) p27266).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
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
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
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
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 20] [24] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 46] [58] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 20] [58] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [58] 0 1 (by decide))
  have Z6408 := (m.poolC false [20, 29] [58] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 34] [58] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 51] [58] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 54] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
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
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h6 h8 h21 h36 h38 h44 h72 h74 h85 h99 h108 h110 h120
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s27266 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3327,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u91 Z967 91),Z4704,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1652,(R Z5761 u36 36),Z1652,Z1652⟩,⟨Z2651,Z7558,Z2651,Z2651⟩⟩,⟨⟨(R Z189 u72 72),Z3647,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R Z1145 u85 85),(R (R Z4805 u8 8) u72 72),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u110 (R u101 Z1939 101) 110),(R (R Z6300 u21 21) u85 85),(R u110 (R u101 Z1939 101) 110),(R u110 (R u101 Z1939 101) 110)⟩,Z2829⟩,⟨⟨(R u74 Z593 74),Z3882,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u27 Z1377 27),Z5039,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u44 (R Z2245 u36 36) 44),(R Z6891 u6 6),(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,(R u121 Z2975 121)⟩,⟨⟨Z775,Z4256,Z775,Z775⟩,⟨Z1527,Z5190,Z1527,Z1527⟩,⟨(R u110 Z2464 110),(R Z6997 u6 6),(R u110 Z2464 110),(R u110 Z2464 110)⟩,(R u110 Z3204 110)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3441,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1004,(R (R Z4745 u8 8) u72 72),Z1004,Z1004⟩,⟨(R (R Z1735 u36 36) u38 38),Z5852,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2683,(R (R Z7595 u21 21) u85 85),Z2683,Z2683⟩⟩,⟨⟨(R Z322 u8 8),Z3752,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R Z1195 u85 85),(R (R (R Z4845 u8 8) u72 72) u120 120),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u101 Z1988 101),(R (R Z6432 u21 21) u85 85),(R u101 Z1988 101),(R u101 Z1988 101)⟩,Z2865⟩,⟨⟨Z670,(R (R (R Z4010 u8 8) u36 36) u72 72),Z670,Z670⟩,⟨Z1394,Z5083,Z1394,Z1394⟩,⟨(R u110 Z2358 110),(R Z6928 u6 6),(R u110 Z2358 110),(R u110 Z2358 110)⟩,Z3052⟩,⟨⟨Z809,Z4364,Z809,Z809⟩,⟨Z1549,(R Z5377 u36 36),Z1549,Z1549⟩,⟨(R u121 Z2532 121),(R Z7028 u6 6),(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3252⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3547,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1028,(R (R Z4765 u8 8) u72 72),Z1028,Z1028⟩,⟨(R (R Z1866 u99 99) u108 108),(R Z6030 u6 6),(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨(R u101 Z2738 101),Z7665,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3810,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R Z1226 u8 8),(R (R (R Z4865 u8 8) u36 36) u72 72),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R (R Z2062 u72 72) u120 120),(R Z6715 u6 6),(R (R Z2062 u72 72) u120 120),(R (R Z2062 u72 72) u120 120)⟩,Z2884⟩,⟨⟨Z711,(R (R Z4048 u8 8) u72 72),Z711,Z711⟩,⟨(R u91 Z1426 91),(R Z5128 u36 36),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u110 Z2380 110),(R Z6949 u6 6),(R u110 Z2380 110),(R u110 Z2380 110)⟩,(R u57 Z3117 57)⟩,⟨⟨Z883,Z4532,Z883,Z883⟩,⟨(R u91 Z1590 91),Z5452,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2577,(R (R (R Z7323 u21 21) u85 85) u99 99),Z2577,Z2577⟩,Z3273⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3602,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1108,(R (R Z4787 u8 8) u72 72),Z1108,Z1108⟩,⟨(R u101 Z1895 101),(R (R Z6066 u6 6) u99 99),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2796,(R Z7774 u99 99),Z2796,Z2796⟩⟩,⟨⟨(R u74 Z511 74),Z3858,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z4895 u8 8) u72 72),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u44 Z2172 44),(R (R Z6806 u21 21) u85 85),(R u44 Z2172 44),(R u44 Z2172 44)⟩,(R u121 Z2943 121)⟩,⟨⟨Z739,Z4160,Z739,Z739⟩,⟨Z1502,Z5163,Z1502,Z1502⟩,⟨Z2430,(R (R (R Z6969 u6 6) u21 21) u85 85),Z2430,Z2430⟩,Z3180⟩,⟨⟨Z922,(R Z4634 u120 120),Z922,Z922⟩,⟨Z1629,Z5596,Z1629,Z1629⟩,⟨Z2594,Z7426,Z2594,Z2594⟩,Z3294⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3352,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u91 Z977 91),(R Z4720 u120 120),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1656,(R (R Z5775 u36 36) u120 120),Z1656,Z1656⟩,⟨Z2658,(R (R Z7570 u21 21) u85 85),Z2658,Z2658⟩⟩,⟨⟨(R Z193 u72 72),Z3663,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1154,(R (R Z4811 u8 8) u72 72),Z1154,Z1154⟩,⟨(R u37 Z1959 37),Z6338,(R u37 Z1959 37),(R u37 Z1959 37)⟩,Z2852⟩,⟨⟨(R u74 Z605 74),(R (R Z3976 u8 8) u72 72),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u91 Z1381 91),(R Z5047 u120 120),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2276,(R Z6897 u6 6),Z2276,Z2276⟩,(R u121 Z2979 121)⟩,⟨⟨Z781,(R Z4300 u120 120),Z781,Z781⟩,⟨Z1533,Z5221,Z1533,Z1533⟩,⟨(R u110 Z2475 110),(R (R Z7001 u6 6) u99 99),(R u110 Z2475 110),(R u110 Z2475 110)⟩,Z3219⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3472,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1012,(R (R Z4750 u8 8) u72 72),Z1012,Z1012⟩,⟨Z1760,Z5856,Z1760,Z1760⟩,⟨Z2693,(R (R (R Z7603 u21 21) u85 85) u99 99),Z2693,Z2693⟩⟩,⟨⟨Z343,Z3757,Z343,Z343⟩,⟨Z1199,(R (R Z4852 u8 8) u72 72),Z1199,Z1199⟩,⟨Z2011,Z6488,Z2011,Z2011⟩,Z2869⟩,⟨⟨Z699,(R (R Z4020 u8 8) u72 72),Z699,Z699⟩,⟨(R u27 Z1399 27),Z5088,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u110 Z2365 110),(R Z6932 u6 6),(R u110 Z2365 110),(R u110 Z2365 110)⟩,Z3074⟩,⟨⟨Z816,Z4444,Z816,Z816⟩,⟨(R u27 Z1554 27),Z5403,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2551,(R Z7032 u6 6),Z2551,Z2551⟩,Z3260⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3564,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1032,(R (R Z4769 u8 8) u72 72),Z1032,Z1032⟩,⟨(R Z1870 u108 108),(R Z6042 u6 6),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2758,Z7684,Z2758,Z2758⟩⟩,⟨⟨(R u74 Z489 74),Z3816,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨Z1232,(R (R Z4876 u8 8) u72 72),Z1232,Z1232⟩,⟨(R u121 Z2102 121),(R Z6721 u6 6),(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u57 Z2929 57)⟩,⟨⟨(R u110 (R u74 Z715 74) 110),Z4102,(R u110 (R u74 Z715 74) 110),(R u110 (R u74 Z715 74) 110)⟩,⟨(R u91 Z1430 91),(R Z5134 u120 120),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2389,(R Z6955 u6 6),Z2389,Z2389⟩,(R u121 Z3137 121)⟩,⟨⟨Z896,Z4548,Z896,Z896⟩,⟨(R u91 Z1597 91),(R Z5467 u36 36),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2581,(R (R Z7330 u21 21) u85 85),Z2581,Z2581⟩,Z3277⟩⟩,⟨⟨⟨Z141,Z3616,Z141,Z141⟩,⟨Z1133,(R (R Z4791 u8 8) u72 72),Z1133,Z1133⟩,⟨(R u101 Z1899 101),(R Z6081 u6 6),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R Z2803 u120 120),(R Z7793 u99 99),(R Z2803 u120 120),(R Z2803 u120 120)⟩⟩,⟨⟨(R u91 Z546 91),Z3862,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1329,(R (R Z4901 u8 8) u72 72),Z1329,Z1329⟩,⟨(R Z2219 u108 108),(R (R Z6813 u21 21) u85 85),(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R u57 Z2947 57)⟩,⟨⟨Z758,Z4178,Z758,Z758⟩,⟨Z1508,Z5175,Z1508,Z1508⟩,⟨Z2434,(R Z6977 u6 6),Z2434,Z2434⟩,Z3188⟩,⟨⟨Z929,Z4652,Z929,Z929⟩,⟨Z1636,Z5661,Z1636,Z1636⟩,⟨Z2613,(R Z7458 u99 99),Z2613,Z2613⟩,Z3302⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3359,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z985,(R (R Z4734 u8 8) u72 72),Z985,Z985⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z5783 u36 36) u120 120),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R Z2668 u36 36),(R (R Z7580 u21 21) u85 85),(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3691,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R Z1170 u21 21),(R (R Z4823 u8 8) u72 72),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u37 Z1969 37),(R Z6368 u99 99),(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R Z2856 u120 120)⟩,⟨⟨Z621,(R (R Z3984 u8 8) u72 72),Z621,Z621⟩,⟨(R u91 Z1385 91),Z5056,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u110 (R u101 Z2310 101) 110),(R Z6917 u6 6),(R u110 (R u101 Z2310 101) 110),(R u110 (R u101 Z2310 101) 110)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R Z798 u8 8),Z4320,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1538,(R Z5299 u120 120),Z1538,Z1538⟩,⟨(R Z2486 u108 108),(R (R Z7007 u6 6) u99 99),(R Z2486 u108 108),(R Z2486 u108 108)⟩,Z3236⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3508,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1016,(R (R Z4754 u8 8) u72 72),Z1016,Z1016⟩,⟨(R Z1787 u36 36),(R Z5869 u120 120),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2698 u120 120),(R (R Z7611 u21 21) u85 85),(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨(R Z348 u72 72),Z3780,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1205,(R (R Z4856 u8 8) u72 72),Z1205,Z1205⟩,⟨(R (R Z2035 u8 8) u38 38),(R Z6596 u99 99),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,Z2873⟩,⟨⟨(R u74 Z703 74),(R (R Z4028 u8 8) u72 72),(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u27 Z1403 27),Z5096,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u110 Z2369 110),(R Z6938 u6 6),(R u110 Z2369 110),(R u110 Z2369 110)⟩,(R Z3099 u108 108)⟩,⟨⟨(R Z825 u72 72),Z4464,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u27 Z1565 27),Z5409,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2557,(R Z7036 u6 6),Z2557,Z2557⟩,Z3265⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3572,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1036,(R (R Z4777 u8 8) u72 72),Z1036,Z1036⟩,⟨(R u37 Z1885 37),(R (R (R Z6050 u6 6) u21 21) u85 85),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2771,(R Z7703 u99 99),Z2771,Z2771⟩⟩,⟨⟨(R u74 Z500 74),Z3823,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R (R Z1251 u72 72) u120 120),(R (R (R Z4885 u8 8) u72 72) u120 120),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u44 Z2119 44),(R Z6727 u6 6),(R u44 Z2119 44),(R u44 Z2119 44)⟩,(R u121 Z2933 121)⟩,⟨⟨Z725,Z4112,Z725,Z725⟩,⟨Z1483,Z5141,Z1483,Z1483⟩,⟨Z2401,(R (R (R Z6959 u6 6) u21 21) u85 85),Z2401,Z2401⟩,(R u121 Z3144 121)⟩,⟨⟨Z905,(R (R Z4574 u36 36) u120 120),Z905,Z905⟩,⟨Z1620,Z5487,Z1620,Z1620⟩,⟨Z2586,(R (R Z7411 u21 21) u85 85),Z2586,Z2586⟩,Z3281⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3633,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨Z1137,(R (R (R Z4795 u8 8) u72 72) u120 120),Z1137,Z1137⟩,⟨(R u101 Z1904 101),(R Z6088 u6 6),(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2807,Z7808,Z2807,Z2807⟩⟩,⟨⟨(R u91 Z555 91),Z3873,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u74 Z1347 74),Z4914,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u44 Z2226 44),(R (R Z6817 u21 21) u85 85),(R u44 Z2226 44),(R u44 Z2226 44)⟩,(R u57 Z2951 57)⟩,⟨⟨Z764,Z4192,Z764,Z764⟩,⟨Z1512,Z5180,Z1512,Z1512⟩,⟨(R u44 Z2442 44),(R Z6982 u6 6),(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3195⟩,⟨⟨Z933,Z4672,Z933,Z933⟩,⟨Z1643,(R (R Z5713 u36 36) u120 120),Z1643,Z1643⟩,⟨(R Z2641 u99 99),Z7487,(R Z2641 u99 99),(R Z2641 u99 99)⟩,(R Z3311 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3386,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1000,(R (R Z4739 u8 8) u72 72),Z1000,Z1000⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5834 u120 120),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2676,(R (R (R Z7588 u21 21) u85 85) u99 99),Z2676,Z2676⟩⟩,⟨⟨(R Z296 u72 72),Z3726,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1183,(R (R Z4827 u8 8) u72 72),Z1183,Z1183⟩,⟨(R u37 Z1973 37),(R (R Z6410 u21 21) u85 85),(R u37 Z1973 37),(R u37 Z1973 37)⟩,Z2861⟩,⟨⟨Z660,(R (R Z4000 u8 8) u72 72),Z660,Z660⟩,⟨(R u91 Z1390 91),Z5072,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u101 Z2317 101),(R Z6922 u6 6),(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R Z803 u8 8),Z4344,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1543,(R Z5363 u36 36),Z1543,Z1543⟩,⟨(R u121 Z2519 121),(R Z7013 u6 6),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3245⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3539,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1022,(R (R Z4761 u8 8) u72 72),Z1022,Z1022⟩,⟨Z1857,(R Z5956 u6 6),Z1857,Z1857⟩,⟨(R u37 Z2708 37),(R (R Z7631 u21 21) u85 85),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z406,Z3787,Z406,Z406⟩,⟨Z1214,(R (R (R Z4860 u8 8) u36 36) u72 72),Z1214,Z1214⟩,⟨(R Z2058 u120 120),Z6684,(R Z2058 u120 120),(R Z2058 u120 120)⟩,Z2877⟩,⟨⟨(R u110 Z707 110),(R (R Z4038 u8 8) u72 72),(R u110 Z707 110),(R u110 Z707 110)⟩,⟨(R u91 Z1422 91),Z5101,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u110 Z2376 110),(R Z6944 u6 6),(R u110 Z2376 110),(R u110 Z2376 110)⟩,(R Z3103 u108 108)⟩,⟨⟨(R u65 Z859 65),Z4506,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u91 Z1580 91),Z5431,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2570,Z7149,Z2570,Z2570⟩,Z3269⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3586,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1040,(R (R Z4783 u8 8) u72 72),Z1040,Z1040⟩,⟨(R u101 Z1891 101),(R Z6056 u6 6),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R Z2779 u38 38),Z7766,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u74 Z507 74),Z3830,(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z4889 u8 8) u72 72),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u110 Z2160 110),Z6740,(R u110 Z2160 110),(R u110 Z2160 110)⟩,(R u121 Z2939 121)⟩,⟨⟨Z729,(R Z4150 u36 36),Z729,Z729⟩,⟨(R Z1498 u85 85),(R Z5154 u36 36),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2414,(R (R (R Z6963 u6 6) u21 21) u85 85),Z2414,Z2414⟩,Z3158⟩,⟨⟨Z911,(R Z4608 u120 120),Z911,Z911⟩,⟨Z1624,(R Z5532 u36 36),Z1624,Z1624⟩,⟨Z2590,(R (R Z7418 u21 21) u85 85),Z2590,Z2590⟩,Z3289⟩⟩,⟨⟨⟨Z181,Z3641,Z181,Z181⟩,⟨Z1141,(R (R Z4801 u8 8) u72 72),Z1141,Z1141⟩,⟨(R u101 Z1935 101),(R Z6096 u6 6),(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨Z2815,Z7815,Z2815,Z2815⟩⟩,⟨⟨Z582,Z3877,Z582,Z582⟩,⟨(R u74 Z1353 74),Z5028,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u44 Z2233 44),(R Z6885 u6 6),(R u44 Z2233 44),(R u44 Z2233 44)⟩,(R u57 Z2955 57)⟩,⟨⟨Z771,(R Z4240 u120 120),Z771,Z771⟩,⟨Z1518,Z5184,Z1518,Z1518⟩,⟨(R u44 Z2453 44),(R Z6990 u6 6),(R u44 Z2453 44),(R u44 Z2453 44)⟩,(R u110 Z3200 110)⟩,⟨⟨(R u27 Z941 27),Z4688,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1648,Z5744,Z1648,Z1648⟩,⟨(R Z2646 u99 99),(R (R Z7498 u21 21) u85 85),(R Z2646 u99 99),(R Z2646 u99 99)⟩,(R Z3316 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3339,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u91 Z970 91),Z4708,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1653,(R Z5763 u36 36),Z1653,Z1653⟩,⟨Z2652,(R (R Z7567 u21 21) u85 85),Z2652,Z2652⟩⟩,⟨⟨(R Z190 u72 72),Z3649,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R Z1146 u85 85),(R (R Z4806 u8 8) u72 72),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u110 (R u101 Z1940 101) 110),(R Z6316 u99 99),(R u110 (R u101 Z1940 101) 110),(R u110 (R u101 Z1940 101) 110)⟩,Z2832⟩,⟨⟨Z596,Z3883,Z596,Z596⟩,⟨(R u91 Z1378 91),Z5040,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u44 (R Z2247 u36 36) 44),(R (R Z6892 u6 6) u99 99),(R u44 (R Z2247 u36 36) 44),(R u44 (R Z2247 u36 36) 44)⟩,(R u121 Z2976 121)⟩,⟨⟨Z777,Z4264,Z777,Z777⟩,⟨Z1528,Z5192,Z1528,Z1528⟩,⟨(R u110 Z2465 110),(R Z6998 u6 6),(R u110 Z2465 110),(R u110 Z2465 110)⟩,Z3206⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3443,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1005,(R (R (R Z4747 u8 8) u72 72) u120 120),Z1005,Z1005⟩,⟨(R Z1737 u38 38),(R Z5853 u120 120),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2687,(R (R (R Z7597 u21 21) u85 85) u99 99),Z2687,Z2687⟩⟩,⟨⟨(R Z323 u8 8),Z3753,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R Z1196 u85 85),(R (R Z4846 u8 8) u72 72),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u101 Z1998 101),(R (R Z6436 u21 21) u85 85),(R u101 Z1998 101),(R u101 Z1998 101)⟩,Z2866⟩,⟨⟨Z671,(R (R (R Z4012 u8 8) u36 36) u72 72),Z671,Z671⟩,⟨(R u27 Z1395 27),(R Z5084 u120 120),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u110 Z2359 110),(R Z6929 u6 6),(R u110 Z2359 110),(R u110 Z2359 110)⟩,(R u44 Z3066 44)⟩,⟨⟨Z810,(R Z4408 u120 120),Z810,Z810⟩,⟨Z1551,(R (R Z5378 u36 36) u120 120),Z1551,Z1551⟩,⟨Z2537,(R Z7029 u6 6),Z2537,Z2537⟩,Z3257⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3550,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1029,(R (R Z4766 u8 8) u72 72),Z1029,Z1029⟩,⟨(R Z1867 u99 99),(R Z6031 u6 6),(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨(R u101 Z2740 101),Z7680,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u65 Z443 65),Z3811,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1227 u8 8),(R (R (R Z4866 u8 8) u36 36) u72 72),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R (R Z2063 u72 72) u120 120),(R Z6717 u6 6),(R (R Z2063 u72 72) u120 120),(R (R Z2063 u72 72) u120 120)⟩,Z2885⟩,⟨⟨(R u110 Z712 110),Z4080,(R u110 Z712 110),(R u110 Z712 110)⟩,⟨(R u91 Z1427 91),Z5129,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u110 Z2381 110),(R (R Z6950 u6 6) u99 99),(R u110 Z2381 110),(R u110 Z2381 110)⟩,(R u57 Z3118 57)⟩,⟨⟨Z887,Z4536,Z887,Z887⟩,⟨(R u91 Z1591 91),Z5458,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2578,(R (R Z7324 u21 21) u85 85),Z2578,Z2578⟩,Z3274⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3613,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1110,(R (R Z4788 u8 8) u72 72),Z1110,Z1110⟩,⟨(R u101 Z1896 101),(R (R Z6068 u6 6) u99 99),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R Z2800 u120 120),(R Z7775 u99 99),(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨(R u27 Z518 27),Z3859,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R (R Z4898 u8 8) u72 72) u120 120),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u44 Z2175 44),(R (R Z6807 u21 21) u85 85),(R u44 Z2175 44),(R u44 Z2175 44)⟩,(R u121 Z2944 121)⟩,⟨⟨Z752,Z4162,Z752,Z752⟩,⟨Z1504,Z5165,Z1504,Z1504⟩,⟨Z2431,(R (R (R Z6970 u6 6) u21 21) u85 85),Z2431,Z2431⟩,(R Z3181 u46 46)⟩,⟨⟨Z924,(R Z4636 u120 120),Z924,Z924⟩,⟨Z1631,Z5606,Z1631,Z1631⟩,⟨Z2600,Z7429,Z2600,Z2600⟩,Z3296⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3353,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z979 91),Z4724,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1657,(R Z5776 u36 36),Z1657,Z1657⟩,⟨Z2660,(R (R Z7575 u21 21) u85 85),Z2660,Z2660⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3670,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1156,(R (R Z4812 u8 8) u72 72),Z1156,Z1156⟩,⟨(R u37 Z1960 37),Z6340,(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R Z2853 u120 120)⟩,⟨⟨Z608,(R (R Z3978 u8 8) u72 72),Z608,Z608⟩,⟨(R u91 Z1382 91),(R Z5051 u120 120),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u37 Z2291 37),(R Z6898 u6 6),(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u121 Z2980 121)⟩,⟨⟨Z783,Z4304,Z783,Z783⟩,⟨Z1534,(R Z5225 u36 36),Z1534,Z1534⟩,⟨(R u110 Z2476 110),(R (R Z7004 u6 6) u99 99),(R u110 Z2476 110),(R u110 Z2476 110)⟩,Z3220⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3475,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1013,(R (R Z4751 u8 8) u72 72),Z1013,Z1013⟩,⟨Z1761,(R Z5857 u120 120),Z1761,Z1761⟩,⟨(R Z2694 u120 120),(R (R Z7607 u21 21) u85 85),(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨Z345,Z3767,Z345,Z345⟩,⟨(R Z1200 u85 85),(R (R Z4853 u8 8) u72 72),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R (R Z2032 u36 36) u38 38),Z6520,(R (R Z2032 u36 36) u38 38),(R (R Z2032 u36 36) u38 38)⟩,Z2870⟩,⟨⟨Z700,(R (R Z4022 u8 8) u72 72),Z700,Z700⟩,⟨(R u27 Z1400 27),(R Z5092 u36 36),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u110 Z2366 110),(R (R (R Z6933 u6 6) u21 21) u85 85),(R u110 Z2366 110),(R u110 Z2366 110)⟩,Z3089⟩,⟨⟨Z819,Z4448,Z819,Z819⟩,⟨(R u27 Z1558 27),(R Z5404 u120 120),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2552,(R Z7033 u6 6),Z2552,Z2552⟩,Z3262⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3566,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1033,(R (R Z4772 u8 8) u72 72),Z1033,Z1033⟩,⟨(R u37 Z1879 37),(R Z6046 u6 6),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2764,(R Z7688 u99 99),Z2764,Z2764⟩⟩,⟨⟨(R u74 Z497 74),Z3817,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1238,(R (R (R Z4879 u8 8) u72 72) u120 120),Z1238,Z1238⟩,⟨(R u121 Z2106 121),(R (R Z6722 u6 6) u99 99),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 Z2930 121)⟩,⟨⟨(R u110 (R u74 Z716 74) 110),Z4104,(R u110 (R u74 Z716 74) 110),(R u110 (R u74 Z716 74) 110)⟩,⟨(R Z1469 u21 21),Z5135,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2392,(R Z6956 u6 6),Z2392,Z2392⟩,(R u121 Z3138 121)⟩,⟨⟨Z898,(R Z4564 u36 36),Z898,Z898⟩,⟨(R u91 Z1598 91),(R (R Z5469 u36 36) u120 120),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2583,(R Z7365 u99 99),Z2583,Z2583⟩,Z3278⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3619,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1134,(R (R Z4792 u8 8) u72 72),Z1134,Z1134⟩,⟨(R u101 Z1901 101),(R Z6083 u6 6),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2804,(R Z7794 u99 99),Z2804,Z2804⟩⟩,⟨⟨(R u91 Z548 91),Z3864,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R Z1330 u10 10),(R (R Z4902 u8 8) u72 72),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R (R Z2220 u99 99) u108 108),(R (R Z6814 u21 21) u85 85),(R (R Z2220 u99 99) u108 108),(R (R Z2220 u99 99) u108 108)⟩,(R u57 Z2948 57)⟩,⟨⟨Z759,Z4180,Z759,Z759⟩,⟨Z1509,Z5176,Z1509,Z1509⟩,⟨Z2435,(R Z6978 u6 6),Z2435,Z2435⟩,(R u110 Z3192 110)⟩,⟨⟨Z930,(R Z4660 u120 120),Z930,Z930⟩,⟨Z1640,(R (R Z5668 u36 36) u120 120),Z1640,Z1640⟩,⟨Z2616,Z7466,Z2616,Z2616⟩,Z3303⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3382,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z989,(R (R Z4735 u8 8) u72 72),Z989,Z989⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5822,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R Z2670 u36 36),(R (R Z7583 u21 21) u85 85),(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3692,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1180,(R (R Z4824 u8 8) u72 72),Z1180,Z1180⟩,⟨(R u37 Z1970 37),(R (R Z6402 u21 21) u85 85),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R Z2857 u120 120)⟩,⟨⟨Z634,(R (R Z3988 u8 8) u72 72),Z634,Z634⟩,⟨(R u91 Z1387 91),Z5065,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u110 (R u101 Z2311 101) 110),(R Z6918 u6 6),(R u110 (R u101 Z2311 101) 110),(R u110 (R u101 Z2311 101) 110)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R Z799 u8 8),Z4322,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1539,(R Z5307 u120 120),Z1539,Z1539⟩,⟨(R u57 Z2490 57),(R (R Z7008 u6 6) u99 99),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3239⟩⟩,⟨⟨⟨Z35,Z3509,Z35,Z35⟩,⟨Z1018,(R (R (R Z4758 u8 8) u36 36) u72 72),Z1018,Z1018⟩,⟨(R Z1788 u36 36),(R Z5870 u120 120),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2699 u120 120),(R (R Z7624 u21 21) u85 85),(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨(R Z349 u72 72),Z3783,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1206,(R (R Z4857 u8 8) u72 72),Z1206,Z1206⟩,⟨(R (R Z2036 u8 8) u36 36),Z6620,(R (R Z2036 u8 8) u36 36),(R (R Z2036 u8 8) u36 36)⟩,Z2874⟩,⟨⟨(R u110 (R u74 Z704 74) 110),(R (R Z4032 u8 8) u72 72),(R u110 (R u74 Z704 74) 110),(R u110 (R u74 Z704 74) 110)⟩,⟨(R u27 Z1404 27),(R Z5098 u120 120),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u110 Z2371 110),(R Z6941 u6 6),(R u110 Z2371 110),(R u110 Z2371 110)⟩,Z3100⟩,⟨⟨(R Z827 u72 72),Z4468,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u27 Z1566 27),Z5410,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2560,(R (R Z7069 u21 21) u85 85),Z2560,Z2560⟩,Z3266⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3574,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1037,(R (R Z4778 u8 8) u72 72),Z1037,Z1037⟩,⟨(R (R u37 Z1888 37) u38 38),(R (R (R Z6052 u6 6) u21 21) u85 85),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R Z2774 u38 38),Z7745,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u74 Z501 74),Z3824,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R (R Z1252 u72 72) u120 120),(R (R Z4886 u8 8) u72 72),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R u110 Z2148 110),(R Z6728 u6 6),(R u110 Z2148 110),(R u110 Z2148 110)⟩,(R u121 Z2934 121)⟩,⟨⟨Z726,Z4126,Z726,Z726⟩,⟨(R Z1494 u85 85),(R Z5151 u36 36),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2403,(R (R (R Z6960 u6 6) u21 21) u85 85),Z2403,Z2403⟩,(R u121 Z3149 121)⟩,⟨⟨Z906,(R (R Z4576 u36 36) u120 120),Z906,Z906⟩,⟨Z1621,Z5493,Z1621,Z1621⟩,⟨Z2587,(R (R Z7412 u21 21) u85 85),Z2587,Z2587⟩,Z3282⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3635,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1138,(R (R Z4796 u8 8) u72 72),Z1138,Z1138⟩,⟨(R u101 Z1932 101),(R Z6090 u6 6),(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨Z2808,Z7809,Z2808,Z2808⟩⟩,⟨⟨(R u91 Z557 91),Z3874,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u74 Z1350 74),(R Z4987 u120 120),(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u44 Z2227 44),(R Z6854 u99 99),(R u44 Z2227 44),(R u44 Z2227 44)⟩,(R u57 Z2952 57)⟩,⟨⟨Z765,Z4210,Z765,Z765⟩,⟨Z1513,Z5181,Z1513,Z1513⟩,⟨Z2443,(R (R Z6983 u6 6) u99 99),Z2443,Z2443⟩,(R u110 Z3196 110)⟩,⟨⟨Z934,Z4676,Z934,Z934⟩,⟨Z1644,(R Z5734 u120 120),Z1644,Z1644⟩,⟨Z2642,(R (R (R Z7492 u21 21) u85 85) u99 99),Z2642,Z2642⟩,(R Z3312 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3388,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1001,(R (R Z4740 u8 8) u72 72),Z1001,Z1001⟩,⟨Z1712,Z5842,Z1712,Z1712⟩,⟨Z2677,(R (R Z7589 u21 21) u85 85),Z2677,Z2677⟩⟩,⟨⟨(R Z297 u72 72),Z3727,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1184,(R (R Z4836 u8 8) u72 72),Z1184,Z1184⟩,⟨(R u37 Z1974 37),(R (R Z6412 u21 21) u85 85),(R u37 Z1974 37),(R u37 Z1974 37)⟩,Z2862⟩,⟨⟨Z665,(R (R Z4004 u8 8) u72 72),Z665,Z665⟩,⟨(R u91 Z1391 91),Z5076,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u101 Z2320 101),(R (R Z6923 u6 6) u99 99),(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z804,Z4348,Z804,Z804⟩,⟨Z1544,Z5367,Z1544,Z1544⟩,⟨(R u121 Z2523 121),(R Z7014 u6 6),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3246⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3543,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1025,(R (R Z4762 u8 8) u72 72),Z1025,Z1025⟩,⟨Z1860,(R (R Z5978 u21 21) u85 85),Z1860,Z1860⟩,⟨(R u101 Z2729 101),Z7648,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R Z429 u10 10),Z3792,(R Z429 u10 10),(R Z429 u10 10)⟩,⟨Z1216,(R (R (R Z4862 u8 8) u36 36) u72 72),Z1216,Z1216⟩,⟨(R Z2059 u72 72),Z6696,(R Z2059 u72 72),(R Z2059 u72 72)⟩,Z2878⟩,⟨⟨(R u74 Z708 74),(R (R Z4040 u8 8) u72 72),(R u74 Z708 74),(R u74 Z708 74)⟩,⟨(R u91 Z1423 91),Z5103,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u110 Z2377 110),(R Z6945 u6 6),(R u110 Z2377 110),(R u110 Z2377 110)⟩,Z3105⟩,⟨⟨(R u65 Z866 65),Z4512,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u91 Z1584 91),Z5432,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2571,Z7150,Z2571,Z2571⟩,Z3270⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3589,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1041,(R (R Z4784 u8 8) u72 72),Z1041,Z1041⟩,⟨(R u101 Z1892 101),(R Z6060 u6 6),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2784,Z7767,Z2784,Z2784⟩⟩,⟨⟨(R u74 Z508 74),Z3833,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R (R Z4890 u8 8) u72 72) u120 120),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u110 (R u74 Z2161 74) 110),(R (R Z6766 u21 21) u85 85),(R u110 (R u74 Z2161 74) 110),(R u110 (R u74 Z2161 74) 110)⟩,(R u121 Z2940 121)⟩,⟨⟨Z732,(R Z4152 u36 36),Z732,Z732⟩,⟨(R Z1499 u85 85),(R Z5155 u36 36),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2417,(R (R (R Z6966 u6 6) u21 21) u85 85),Z2417,Z2417⟩,Z3160⟩,⟨⟨Z914,Z4616,Z914,Z914⟩,⟨Z1626,(R (R Z5547 u36 36) u120 120),Z1626,Z1626⟩,⟨Z2591,(R (R Z7420 u21 21) u85 85),Z2591,Z2591⟩,Z3290⟩⟩,⟨⟨⟨Z182,Z3642,Z182,Z182⟩,⟨(R Z1142 u85 85),(R (R Z4802 u8 8) u72 72),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u110 (R u101 Z1936 101) 110),(R Z6098 u6 6),(R u110 (R u101 Z1936 101) 110),(R u110 (R u101 Z1936 101) 110)⟩,⟨Z2817,Z7846,Z2817,Z2817⟩⟩,⟨⟨(R u44 Z583 44),Z3879,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1355,(R Z5032 u120 120),Z1355,Z1355⟩,⟨(R u44 Z2235 44),(R Z6887 u6 6),(R u44 Z2235 44),(R u44 Z2235 44)⟩,(R u57 Z2956 57)⟩,⟨⟨Z772,Z4242,Z772,Z772⟩,⟨Z1519,(R Z5187 u120 120),Z1519,Z1519⟩,⟨(R u44 Z2454 44),(R (R Z6992 u6 6) u99 99),(R u44 Z2454 44),(R u44 Z2454 44)⟩,(R u110 Z3201 110)⟩,⟨⟨(R u27 Z945 27),Z4692,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1649,(R Z5747 u120 120),Z1649,Z1649⟩,⟨Z2647,Z7509,Z2647,Z2647⟩,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3341,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u91 Z971 91),(R Z4712 u120 120),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1654,(R (R Z5770 u36 36) u120 120),Z1654,Z1654⟩,⟨Z2654,(R (R Z7568 u21 21) u85 85),Z2654,Z2654⟩⟩,⟨⟨Z191,Z3651,Z191,Z191⟩,⟨Z1147,(R (R (R Z4809 u8 8) u72 72) u120 120),Z1147,Z1147⟩,⟨(R u101 Z1941 101),Z6320,(R u101 Z1941 101),(R u101 Z1941 101)⟩,Z2847⟩,⟨⟨(R u74 Z602 74),Z3884,(R u74 Z602 74),(R u74 Z602 74)⟩,⟨(R u91 Z1379 91),Z5041,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u44 (R Z2248 u36 36) 44),(R Z6893 u6 6),(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,(R u121 Z2977 121)⟩,⟨⟨Z778,Z4292,Z778,Z778⟩,⟨Z1529,Z5214,Z1529,Z1529⟩,⟨Z2469,(R Z6999 u6 6),Z2469,Z2469⟩,Z3211⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3469,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1008,(R (R Z4748 u8 8) u72 72),Z1008,Z1008⟩,⟨Z1750,Z5854,Z1750,Z1750⟩,⟨Z2688,(R (R (R Z7600 u21 21) u85 85) u99 99),Z2688,Z2688⟩⟩,⟨⟨(R Z324 u8 8),Z3754,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R Z1197 u85 85),(R (R Z4847 u8 8) u72 72),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u101 Z1999 101),(R (R Z6440 u21 21) u85 85),(R u101 Z1999 101),(R u101 Z1999 101)⟩,Z2867⟩,⟨⟨Z674,(R (R Z4014 u8 8) u72 72),Z674,Z674⟩,⟨(R u27 Z1396 27),Z5085,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u110 Z2361 110),(R Z6930 u6 6),(R u110 Z2361 110),(R u110 Z2361 110)⟩,(R u44 Z3069 44)⟩,⟨⟨Z813,Z4424,Z813,Z813⟩,⟨Z1552,(R Z5379 u36 36),Z1552,Z1552⟩,⟨Z2541,(R Z7030 u6 6),Z2541,Z2541⟩,Z3258⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3551,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1030,(R (R Z4767 u8 8) u72 72),Z1030,Z1030⟩,⟨(R (R Z1868 u99 99) u108 108),(R Z6032 u6 6),(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨(R Z2748 u85 85),Z7682,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R u65 Z450 65),Z3813,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1228,(R (R (R Z4867 u8 8) u36 36) u72 72),Z1228,Z1228⟩,⟨(R u57 Z2067 57),(R (R (R Z6718 u6 6) u21 21) u85 85),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u57 Z2915 57)⟩,⟨⟨(R u110 Z713 110),Z4092,(R u110 Z713 110),(R u110 Z713 110)⟩,⟨(R u91 Z1428 91),Z5131,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2382,(R Z6951 u6 6),Z2382,Z2382⟩,(R u121 Z3132 121)⟩,⟨⟨Z892,(R Z4540 u120 120),Z892,Z892⟩,⟨(R u91 Z1592 91),(R Z5460 u120 120),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2579,(R (R Z7327 u21 21) u85 85),Z2579,Z2579⟩,Z3275⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3614,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1113,(R (R (R Z4789 u8 8) u36 36) u72 72),Z1113,Z1113⟩,⟨(R u101 Z1897 101),(R Z6070 u6 6),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R Z2801 u120 120),(R Z7788 u99 99),(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨(R u27 Z531 27),Z3860,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R (R Z4899 u8 8) u72 72) u120 120),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u44 Z2179 44),(R (R (R Z6809 u21 21) u85 85) u99 99),(R u44 Z2179 44),(R u44 Z2179 44)⟩,(R u121 Z2945 121)⟩,⟨⟨Z755,Z4164,Z755,Z755⟩,⟨Z1505,Z5169,Z1505,Z1505⟩,⟨Z2432,(R Z6972 u6 6),Z2432,Z2432⟩,Z3186⟩,⟨⟨Z926,Z4640,Z926,Z926⟩,⟨Z1634,Z5637,Z1634,Z1634⟩,⟨Z2604,Z7440,Z2604,Z2604⟩,Z3297⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3355,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u91 Z980 91),Z4732,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1658,(R (R Z5779 u36 36) u120 120),Z1658,Z1658⟩,⟨Z2662,(R (R Z7577 u21 21) u85 85),Z2662,Z2662⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3689,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1158,(R (R Z4814 u8 8) u72 72),Z1158,Z1158⟩,⟨(R u37 Z1961 37),Z6344,(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R Z2854 u120 120)⟩,⟨⟨(R Z616 u108 108),(R (R Z3980 u8 8) u72 72),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u91 Z1383 91),(R Z5053 u120 120),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u110 (R u101 Z2304 101) 110),(R Z6899 u6 6),(R u110 (R u101 Z2304 101) 110),(R u110 (R u101 Z2304 101) 110)⟩,(R u121 Z2981 121)⟩,⟨⟨Z784,Z4308,Z784,Z784⟩,⟨Z1535,(R Z5264 u120 120),Z1535,Z1535⟩,⟨(R u110 Z2477 110),(R (R Z7005 u6 6) u99 99),(R u110 Z2477 110),(R u110 Z2477 110)⟩,Z3233⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3489,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1014,(R (R Z4752 u8 8) u72 72),Z1014,Z1014⟩,⟨Z1763,(R Z5863 u120 120),Z1763,Z1763⟩,⟨(R Z2695 u120 120),(R (R Z7609 u21 21) u85 85),(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨Z346,Z3775,Z346,Z346⟩,⟨Z1201,(R (R Z4854 u8 8) u72 72),Z1201,Z1201⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z6538,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,Z2871⟩,⟨⟨(R u110 Z701 110),(R (R Z4024 u8 8) u72 72),(R u110 Z701 110),(R u110 Z701 110)⟩,⟨(R u27 Z1401 27),Z5093,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u110 Z2367 110),(R Z6934 u6 6),(R u110 Z2367 110),(R u110 Z2367 110)⟩,Z3093⟩,⟨⟨Z822,(R Z4456 u120 120),Z822,Z822⟩,⟨(R u27 Z1559 27),Z5405,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2553,(R Z7034 u6 6),Z2553,Z2553⟩,Z3263⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3568,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1034,(R (R Z4773 u8 8) u72 72),Z1034,Z1034⟩,⟨(R u37 Z1880 37),(R Z6048 u6 6),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2766,(R Z7701 u99 99),Z2766,Z2766⟩⟩,⟨⟨(R u74 Z498 74),Z3820,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R Z1249 u120 120),(R (R Z4880 u8 8) u72 72),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z2112,(R Z6723 u6 6),Z2112,Z2112⟩,(R u121 Z2931 121)⟩,⟨⟨(R u110 Z717 110),(R Z4106 u120 120),(R u110 Z717 110),(R u110 Z717 110)⟩,⟨Z1470,Z5136,Z1470,Z1470⟩,⟨Z2394,(R Z6957 u6 6),Z2394,Z2394⟩,(R u121 Z3142 121)⟩,⟨⟨Z901,(R Z4568 u36 36),Z901,Z901⟩,⟨Z1606,(R Z5470 u36 36),Z1606,Z1606⟩,⟨Z2584,Z7375,Z2584,Z2584⟩,Z3279⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3620,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1135,(R (R Z4793 u8 8) u72 72),Z1135,Z1135⟩,⟨(R u101 Z1902 101),(R Z6084 u6 6),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R Z2805 u120 120),(R Z7795 u99 99),(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨(R u91 Z550 91),Z3866,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R Z1331 u10 10),(R (R Z4903 u8 8) u72 72),(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R (R Z2221 u99 99) u108 108),(R (R Z6815 u21 21) u85 85),(R (R Z2221 u99 99) u108 108),(R (R Z2221 u99 99) u108 108)⟩,(R u57 Z2949 57)⟩,⟨⟨Z760,Z4182,Z760,Z760⟩,⟨Z1510,Z5177,Z1510,Z1510⟩,⟨(R u44 Z2440 44),(R Z6979 u6 6),(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3193⟩,⟨⟨Z931,Z4664,Z931,Z931⟩,⟨Z1641,Z5693,Z1641,Z1641⟩,⟨Z2621,Z7480,Z2621,Z2621⟩,Z3306⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3384,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z992,(R (R Z4736 u8 8) u72 72),Z992,Z992⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z5824 u120 120),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R Z2673 u36 36),(R (R Z7585 u21 21) u85 85),(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨(R Z294 u72 72),Z3694,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1181,(R (R Z4825 u8 8) u72 72),Z1181,Z1181⟩,⟨(R u37 Z1971 37),(R (R Z6404 u21 21) u85 85),(R u37 Z1971 37),(R u37 Z1971 37)⟩,Z2858⟩,⟨⟨Z640,(R (R Z3992 u8 8) u72 72),Z640,Z640⟩,⟨(R u91 Z1388 91),Z5066,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u101 Z2313 101),(R (R (R Z6919 u6 6) u21 21) u85 85),(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R Z801 u8 8),(R Z4330 u36 36),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1540,(R Z5330 u36 36),Z1540,Z1540⟩,⟨Z2511,(R Z7011 u6 6),Z2511,Z2511⟩,Z3240⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3510,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1019,(R (R Z4759 u8 8) u72 72),Z1019,Z1019⟩,⟨Z1791,(R Z5871 u120 120),Z1791,Z1791⟩,⟨Z2700,(R (R Z7625 u21 21) u85 85),Z2700,Z2700⟩⟩,⟨⟨(R Z350 u72 72),Z3784,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨Z1208,(R (R Z4858 u8 8) u72 72),Z1208,Z1208⟩,⟨(R (R (R Z2037 u8 8) u36 36) u38 38),Z6624,(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R Z2037 u8 8) u36 36) u38 38)⟩,Z2875⟩,⟨⟨Z705,(R (R (R Z4034 u8 8) u72 72) u120 120),Z705,Z705⟩,⟨Z1420,Z5099,Z1420,Z1420⟩,⟨(R u110 Z2374 110),(R Z6942 u6 6),(R u110 Z2374 110),(R u110 Z2374 110)⟩,(R Z3101 u108 108)⟩,⟨⟨(R Z828 u72 72),Z4472,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u27 Z1570 27),Z5411,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2563,(R (R Z7099 u21 21) u85 85),Z2563,Z2563⟩,Z3267⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3575,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1038,(R (R (R Z4780 u8 8) u72 72) u120 120),Z1038,Z1038⟩,⟨(R u101 Z1889 101),(R Z6053 u6 6),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R Z2776 u38 38),Z7763,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u74 Z504 74),Z3828,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R (R Z1253 u72 72) u120 120),(R (R Z4887 u8 8) u72 72),(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨(R u110 (R u74 Z2150 74) 110),(R Z6729 u6 6),(R u110 (R u74 Z2150 74) 110),(R u110 (R u74 Z2150 74) 110)⟩,(R u121 Z2935 121)⟩,⟨⟨Z727,Z4130,Z727,Z727⟩,⟨(R Z1495 u85 85),(R Z5152 u36 36),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2404,(R (R (R Z6961 u6 6) u21 21) u85 85),Z2404,Z2404⟩,(R u121 Z3150 121)⟩,⟨⟨Z909,(R Z4584 u36 36),Z909,Z909⟩,⟨Z1622,Z5497,Z1622,Z1622⟩,⟨Z2588,(R (R (R Z7414 u21 21) u85 85) u99 99),Z2588,Z2588⟩,Z3283⟩⟩,⟨⟨⟨Z175,Z3637,Z175,Z175⟩,⟨Z1139,(R (R Z4797 u8 8) u72 72),Z1139,Z1139⟩,⟨(R u110 (R u101 Z1933 101) 110),(R Z6092 u6 6),(R u110 (R u101 Z1933 101) 110),(R u110 (R u101 Z1933 101) 110)⟩,⟨Z2811,Z7810,Z2811,Z2811⟩⟩,⟨⟨Z560,Z3875,Z560,Z560⟩,⟨Z1351,Z5005,Z1351,Z1351⟩,⟨(R u44 Z2229 44),Z6861,(R u44 Z2229 44),(R u44 Z2229 44)⟩,(R u57 Z2953 57)⟩,⟨⟨Z768,Z4226,Z768,Z768⟩,⟨Z1515,Z5182,Z1515,Z1515⟩,⟨Z2444,(R Z6988 u6 6),Z2444,Z2444⟩,Z3197⟩,⟨⟨Z935,(R Z4680 u120 120),Z935,Z935⟩,⟨Z1646,Z5736,Z1646,Z1646⟩,⟨(R Z2644 u99 99),(R (R Z7493 u21 21) u85 85),(R Z2644 u99 99),(R Z2644 u99 99)⟩,(R Z3314 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3390,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1002,(R (R (R Z4741 u8 8) u36 36) u72 72),Z1002,Z1002⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5848 u120 120),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2681,(R (R Z7592 u21 21) u85 85),Z2681,Z2681⟩⟩,⟨⟨Z298,Z3729,Z298,Z298⟩,⟨Z1193,(R (R Z4838 u8 8) u72 72),Z1193,Z1193⟩,⟨(R u101 Z1986 101),(R (R (R Z6416 u21 21) u85 85) u99 99),(R u101 Z1986 101),(R u101 Z1986 101)⟩,Z2863⟩,⟨⟨Z666,(R (R Z4006 u8 8) u72 72),Z666,Z666⟩,⟨(R u91 Z1392 91),(R Z5078 u36 36),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u101 Z2322 101),(R Z6924 u6 6),(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z806,(R Z4356 u120 120),Z806,Z806⟩,⟨Z1547,(R Z5374 u36 36),Z1547,Z1547⟩,⟨(R u121 Z2525 121),(R Z7015 u6 6),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3247⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3545,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1026,(R (R Z4763 u8 8) u72 72),Z1026,Z1026⟩,⟨Z1863,(R (R Z5980 u21 21) u85 85),Z1863,Z1863⟩,⟨(R u101 Z2732 101),Z7649,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3795,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1219,(R (R (R Z4863 u8 8) u36 36) u72 72),Z1219,Z1219⟩,⟨(R (R Z2060 u72 72) u120 120),Z6700,(R (R Z2060 u72 72) u120 120),(R (R Z2060 u72 72) u120 120)⟩,Z2879⟩,⟨⟨(R u74 Z709 74),(R (R Z4042 u8 8) u72 72),(R u74 Z709 74),(R u74 Z709 74)⟩,⟨(R u91 Z1424 91),(R Z5105 u36 36),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u110 Z2378 110),(R (R (R Z6946 u6 6) u21 21) u85 85),(R u110 Z2378 110),(R u110 Z2378 110)⟩,(R u57 Z3106 57)⟩,⟨⟨(R u65 Z872 65),(R Z4516 u36 36),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u91 Z1585 91),Z5441,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2573,(R (R Z7294 u21 21) u85 85),Z2573,Z2573⟩,Z3271⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3591,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1095,(R (R Z4785 u8 8) u72 72),Z1095,Z1095⟩,⟨(R u101 Z1893 101),(R Z6062 u6 6),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2786,(R Z7771 u99 99),Z2786,Z2786⟩⟩,⟨⟨(R u74 Z509 74),Z3835,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z4891 u8 8) u72 72),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u110 (R u74 Z2162 74) 110),(R (R Z6780 u21 21) u85 85),(R u110 (R u74 Z2162 74) 110),(R u110 (R u74 Z2162 74) 110)⟩,(R u121 Z2941 121)⟩,⟨⟨Z733,Z4154,Z733,Z733⟩,⟨Z1500,Z5159,Z1500,Z1500⟩,⟨Z2418,(R (R (R Z6967 u6 6) u21 21) u85 85),Z2418,Z2418⟩,Z3173⟩,⟨⟨Z918,Z4624,Z918,Z918⟩,⟨Z1627,(R Z5568 u120 120),Z1627,Z1627⟩,⟨Z2592,(R (R Z7421 u21 21) u85 85),Z2592,Z2592⟩,Z3291⟩⟩,⟨⟨⟨Z187,Z3644,Z187,Z187⟩,⟨(R Z1143 u85 85),(R (R (R Z4803 u8 8) u36 36) u72 72),(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u101 Z1937 101),(R Z6100 u6 6),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2824,Z7849,Z2824,Z2824⟩⟩,⟨⟨(R u44 Z584 44),Z3880,(R u44 Z584 44),(R u44 Z584 44)⟩,⟨(R u27 Z1364 27),Z5035,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u44 Z2236 44),(R (R (R Z6888 u6 6) u21 21) u85 85),(R u44 Z2236 44),(R u44 Z2236 44)⟩,(R u121 Z2973 121)⟩,⟨⟨Z773,Z4244,Z773,Z773⟩,⟨Z1520,(R Z5188 u120 120),Z1520,Z1520⟩,⟨Z2455,(R Z6993 u6 6),Z2455,Z2455⟩,Z3202⟩,⟨⟨(R u27 Z954 27),(R Z4696 u120 120),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1650,(R Z5748 u120 120),Z1650,Z1650⟩,⟨Z2648,Z7542,Z2648,Z2648⟩,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3351,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u91 Z973 91),(R Z4716 u120 120),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1655,(R Z5774 u36 36),Z1655,Z1655⟩,⟨Z2656,(R (R (R Z7569 u21 21) u85 85) u99 99),Z2656,Z2656⟩⟩,⟨⟨(R Z192 u72 72),Z3661,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1148,(R (R Z4810 u8 8) u72 72),Z1148,Z1148⟩,⟨Z1958,Z6332,Z1958,Z1958⟩,Z2850⟩,⟨⟨(R u74 Z603 74),Z3891,(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R u91 Z1380 91),(R Z5043 u120 120),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u44 (R Z2249 u36 36) 44),(R Z6896 u6 6),(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,(R u121 Z2978 121)⟩,⟨⟨Z780,Z4296,Z780,Z780⟩,⟨Z1531,Z5215,Z1531,Z1531⟩,⟨Z2471,(R Z7000 u6 6),Z2471,Z2471⟩,Z3213⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3470,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1011,(R (R Z4749 u8 8) u72 72),Z1011,Z1011⟩,⟨Z1752,Z5855,Z1752,Z1752⟩,⟨Z2689,(R (R (R Z7602 u21 21) u85 85) u99 99),Z2689,Z2689⟩⟩,⟨⟨Z326,Z3756,Z326,Z326⟩,⟨(R Z1198 u85 85),(R (R Z4851 u8 8) u72 72),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u101 Z2000 101),(R (R Z6444 u21 21) u85 85),(R u101 Z2000 101),(R u101 Z2000 101)⟩,Z2868⟩,⟨⟨(R u74 Z698 74),(R (R Z4016 u8 8) u72 72),(R u74 Z698 74),(R u74 Z698 74)⟩,⟨(R u27 Z1398 27),Z5086,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u110 Z2362 110),(R Z6931 u6 6),(R u110 Z2362 110),(R u110 Z2362 110)⟩,(R u44 Z3072 44)⟩,⟨⟨Z815,Z4428,Z815,Z815⟩,⟨Z1553,Z5402,Z1553,Z1553⟩,⟨Z2542,(R Z7031 u6 6),Z2542,Z2542⟩,Z3259⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3563,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1031,(R (R Z4768 u8 8) u72 72),Z1031,Z1031⟩,⟨(R (R Z1869 u99 99) u108 108),(R Z6040 u6 6),(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨Z2753,Z7683,Z2753,Z2753⟩⟩,⟨⟨(R u74 Z488 74),Z3814,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨Z1229,(R (R (R Z4872 u8 8) u72 72) u120 120),Z1229,Z1229⟩,⟨(R u121 Z2093 121),(R Z6719 u6 6),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u57 Z2923 57)⟩,⟨⟨(R u74 Z714 74),Z4096,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u91 Z1429 91),Z5132,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2388,(R Z6954 u6 6),Z2388,Z2388⟩,(R u121 Z3136 121)⟩,⟨⟨Z894,Z4544,Z894,Z894⟩,⟨(R u91 Z1596 91),Z5462,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2580,(R (R Z7329 u21 21) u85 85),Z2580,Z2580⟩,Z3276⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3615,(R Z139 u99 99),(R Z139 u99 99)⟩,⟨Z1132,(R (R Z4790 u8 8) u72 72),Z1132,Z1132⟩,⟨(R u101 Z1898 101),(R Z6072 u6 6),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R Z2802 u120 120),(R Z7789 u99 99),(R Z2802 u120 120),(R Z2802 u120 120)⟩⟩,⟨⟨(R u91 Z544 91),Z3861,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1307,(R (R (R Z4900 u8 8) u72 72) u120 120),Z1307,Z1307⟩,⟨(R (R Z2217 u99 99) u108 108),(R (R Z6810 u21 21) u85 85),(R (R Z2217 u99 99) u108 108),(R (R Z2217 u99 99) u108 108)⟩,Z2946⟩,⟨⟨Z757,(R Z4174 u120 120),Z757,Z757⟩,⟨Z1507,Z5171,Z1507,Z1507⟩,⟨Z2433,(R (R Z6973 u6 6) u99 99),Z2433,Z2433⟩,(R u110 Z3187 110)⟩,⟨⟨Z927,Z4648,Z927,Z927⟩,⟨Z1635,(R Z5659 u120 120),Z1635,Z1635⟩,⟨Z2606,Z7452,Z2606,Z2606⟩,Z3300⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3357,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u91 Z982 91),(R (R Z4733 u8 8) u72 72),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5780 u36 36),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2665,(R (R (R Z7579 u21 21) u85 85) u99 99),Z2665,Z2665⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3690,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R Z1169 u21 21),(R (R Z4820 u8 8) u72 72),(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u37 Z1962 37),(R (R Z6352 u21 21) u85 85),(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R Z2855 u120 120)⟩,⟨⟨Z618,(R (R Z3982 u8 8) u72 72),Z618,Z618⟩,⟨(R u91 Z1384 91),Z5055,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u110 (R u101 Z2307 101) 110),(R Z6900 u6 6),(R u110 (R u101 Z2307 101) 110),(R u110 (R u101 Z2307 101) 110)⟩,(R u121 Z2982 121)⟩,⟨⟨Z787,Z4312,Z787,Z787⟩,⟨Z1537,(R (R Z5273 u36 36) u120 120),Z1537,Z1537⟩,⟨Z2481,(R (R Z7006 u6 6) u99 99),Z2481,Z2481⟩,Z3234⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3495,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1015,(R (R Z4753 u8 8) u72 72),Z1015,Z1015⟩,⟨(R Z1786 u36 36),(R Z5865 u120 120),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R Z2696 u120 120),(R (R Z7610 u21 21) u85 85),(R Z2696 u120 120),(R Z2696 u120 120)⟩⟩,⟨⟨(R Z347 u72 72),Z3776,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1202,(R (R (R Z4855 u8 8) u72 72) u120 120),Z1202,Z1202⟩,⟨(R (R (R Z2034 u8 8) u36 36) u38 38),Z6562,(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R (R Z2034 u8 8) u36 36) u38 38)⟩,Z2872⟩,⟨⟨(R u74 Z702 74),(R (R Z4026 u8 8) u72 72),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u27 Z1402 27),Z5095,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u110 Z2368 110),(R (R Z6937 u6 6) u99 99),(R u110 Z2368 110),(R u110 Z2368 110)⟩,Z3096⟩,⟨⟨(R Z824 u72 72),Z4460,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u27 Z1560 27),(R Z5408 u120 120),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2554,(R Z7035 u6 6),Z2554,Z2554⟩,Z3264⟩⟩,⟨⟨⟨Z88,Z3570,Z88,Z88⟩,⟨Z1035,(R (R Z4776 u8 8) u72 72),Z1035,Z1035⟩,⟨(R u37 Z1881 37),(R (R (R Z6049 u6 6) u21 21) u85 85),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2768,(R Z7702 u99 99),Z2768,Z2768⟩⟩,⟨⟨(R u74 Z499 74),Z3821,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R (R Z1250 u72 72) u120 120),(R (R Z4882 u8 8) u72 72),(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨Z2117,(R Z6726 u6 6),Z2117,Z2117⟩,(R u121 Z2932 121)⟩,⟨⟨Z724,(R Z4108 u120 120),Z724,Z724⟩,⟨(R Z1473 u21 21),Z5137,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2395,(R Z6958 u6 6),Z2395,Z2395⟩,(R u121 Z3143 121)⟩,⟨⟨Z904,(R Z4572 u36 36),Z904,Z904⟩,⟨Z1617,Z5481,Z1617,Z1617⟩,⟨Z2585,(R (R Z7398 u21 21) u85 85),Z2585,Z2585⟩,Z3280⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3632,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1136,(R (R Z4794 u8 8) u72 72),Z1136,Z1136⟩,⟨(R u101 Z1903 101),(R Z6086 u6 6),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2806,(R Z7796 u99 99),Z2806,Z2806⟩⟩,⟨⟨(R u91 Z554 91),Z3868,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u74 Z1345 74),Z4910,(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R u44 Z2224 44),(R (R Z6816 u21 21) u85 85),(R u44 Z2224 44),(R u44 Z2224 44)⟩,(R u57 Z2950 57)⟩,⟨⟨Z761,Z4184,Z761,Z761⟩,⟨Z1511,Z5178,Z1511,Z1511⟩,⟨(R u44 Z2441 44),(R Z6980 u6 6),(R u44 Z2441 44),(R u44 Z2441 44)⟩,(R u110 Z3194 110)⟩,⟨⟨Z932,Z4668,Z932,Z932⟩,⟨Z1642,Z5700,Z1642,Z1642⟩,⟨Z2627,Z7485,Z2627,Z2627⟩,Z3309⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3385,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z995,(R (R Z4738 u8 8) u72 72),Z995,Z995⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5828 u120 120),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2675,(R (R Z7587 u21 21) u85 85),Z2675,Z2675⟩⟩,⟨⟨(R Z295 u72 72),Z3696,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1182,(R (R Z4826 u8 8) u72 72),Z1182,Z1182⟩,⟨(R u37 Z1972 37),(R (R Z6408 u21 21) u85 85),(R u37 Z1972 37),(R u37 Z1972 37)⟩,Z2860⟩,⟨⟨Z647,(R (R Z3996 u8 8) u72 72),Z647,Z647⟩,⟨(R u91 Z1389 91),Z5067,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u101 Z2316 101),(R Z6920 u6 6),(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R Z802 u8 8),Z4342,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1541,Z5361,Z1541,Z1541⟩,⟨(R u121 Z2516 121),(R Z7012 u6 6),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3241⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3512,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1021,(R (R Z4760 u8 8) u72 72),Z1021,Z1021⟩,⟨Z1856,(R Z5954 u6 6),Z1856,Z1856⟩,⟨(R u37 Z2703 37),(R (R Z7626 u21 21) u85 85),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z352,Z3786,Z352,Z352⟩,⟨Z1210,(R (R (R Z4859 u8 8) u36 36) u72 72),Z1210,Z1210⟩,⟨Z2048,Z6676,Z2048,Z2048⟩,Z2876⟩,⟨⟨(R u110 Z706 110),(R (R (R Z4036 u8 8) u72 72) u120 120),(R u110 Z706 110),(R u110 Z706 110)⟩,⟨(R u91 Z1421 91),Z5100,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u110 Z2375 110),(R Z6943 u6 6),(R u110 Z2375 110),(R u110 Z2375 110)⟩,(R Z3102 u108 108)⟩,⟨⟨(R Z829 u72 72),(R Z4500 u120 120),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u27 Z1571 27),(R Z5412 u120 120),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2568,Z7147,Z2568,Z2568⟩,Z3268⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3579,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1039,(R (R Z4781 u8 8) u72 72),Z1039,Z1039⟩,⟨(R u101 Z1890 101),(R Z6055 u6 6),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R Z2777 u38 38),Z7765,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u74 Z506 74),Z3829,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z4888 u8 8) u72 72),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u74 Z2152 74),(R Z6730 u6 6),(R u74 Z2152 74),(R u74 Z2152 74)⟩,(R u121 Z2936 121)⟩,⟨⟨Z728,Z4142,Z728,Z728⟩,⟨Z1496,(R (R Z5153 u36 36) u120 120),Z1496,Z1496⟩,⟨Z2407,(R (R (R (R Z6962 u6 6) u21 21) u85 85) u99 99),Z2407,Z2407⟩,Z3155⟩,⟨⟨Z910,(R Z4588 u36 36),Z910,Z910⟩,⟨Z1623,Z5498,Z1623,Z1623⟩,⟨Z2589,(R (R Z7415 u21 21) u85 85),Z2589,Z2589⟩,Z3284⟩⟩,⟨⟨⟨Z176,Z3639,Z176,Z176⟩,⟨Z1140,(R (R Z4799 u8 8) u72 72),Z1140,Z1140⟩,⟨(R u101 Z1934 101),(R Z6094 u6 6),(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨Z2813,Z7814,Z2813,Z2813⟩⟩,⟨⟨Z565,Z3876,Z565,Z565⟩,⟨(R u74 Z1352 74),(R Z5025 u120 120),(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u44 Z2230 44),Z6881,(R u44 Z2230 44),(R u44 Z2230 44)⟩,(R u57 Z2954 57)⟩,⟨⟨Z770,Z4234,Z770,Z770⟩,⟨Z1516,(R Z5183 u120 120),Z1516,Z1516⟩,⟨(R u44 Z2452 44),(R Z6989 u6 6),(R u44 Z2452 44),(R u44 Z2452 44)⟩,(R u110 Z3198 110)⟩,⟨⟨Z936,Z4684,Z936,Z936⟩,⟨Z1647,Z5737,Z1647,Z1647⟩,⟨(R Z2645 u99 99),(R (R Z7497 u21 21) u85 85),(R Z2645 u99 99),(R Z2645 u99 99)⟩,(R Z3315 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3403,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1003,(R (R Z4744 u8 8) u72 72),Z1003,Z1003⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5849 u120 120),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2682,(R (R Z7594 u21 21) u85 85),Z2682,Z2682⟩⟩,⟨⟨Z300,Z3750,Z300,Z300⟩,⟨Z1194,(R (R Z4842 u8 8) u72 72),Z1194,Z1194⟩,⟨(R u101 Z1987 101),(R (R Z6420 u21 21) u85 85),(R u101 Z1987 101),(R u101 Z1987 101)⟩,Z2864⟩,⟨⟨Z669,(R (R Z4008 u8 8) u72 72),Z669,Z669⟩,⟨(R u91 Z1393 91),Z5082,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u110 Z2356 110),(R Z6927 u6 6),(R u110 Z2356 110),(R u110 Z2356 110)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z807,Z4362,Z807,Z807⟩,⟨Z1548,(R Z5376 u36 36),Z1548,Z1548⟩,⟨(R u121 Z2529 121),(R Z7027 u6 6),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3251⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3546,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1027,(R (R (R Z4764 u8 8) u72 72) u120 120),Z1027,Z1027⟩,⟨(R (R Z1865 u99 99) u108 108),(R Z6029 u6 6),(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,⟨(R u101 Z2734 101),Z7651,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3799,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R Z1225 u8 8),(R (R (R (R Z4864 u8 8) u36 36) u72 72) u120 120),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R (R Z2061 u72 72) u120 120),(R Z6713 u6 6),(R (R Z2061 u72 72) u120 120),(R (R Z2061 u72 72) u120 120)⟩,Z2881⟩,⟨⟨(R u110 (R u74 Z710 74) 110),(R (R Z4044 u8 8) u72 72),(R u110 (R u74 Z710 74) 110),(R u110 (R u74 Z710 74) 110)⟩,⟨(R u91 Z1425 91),Z5113,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u110 Z2379 110),(R Z6947 u6 6),(R u110 Z2379 110),(R u110 Z2379 110)⟩,(R u57 Z3112 57)⟩,⟨⟨(R Z878 u85 85),Z4524,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u91 Z1586 91),Z5443,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2574,Z7317,Z2574,Z2574⟩,Z3272⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3599,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1106,(R (R Z4786 u8 8) u72 72),Z1106,Z1106⟩,⟨(R u101 Z1894 101),(R Z6064 u6 6),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2788,(R Z7773 u99 99),Z2788,Z2788⟩⟩,⟨⟨(R u74 Z510 74),Z3854,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R (R Z4894 u8 8) u72 72) u120 120),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2170,(R (R Z6793 u21 21) u85 85),Z2170,Z2170⟩,(R u121 Z2942 121)⟩,⟨⟨Z737,Z4156,Z737,Z737⟩,⟨Z1501,Z5162,Z1501,Z1501⟩,⟨Z2429,(R (R (R Z6968 u6 6) u21 21) u85 85),Z2429,Z2429⟩,(R Z3179 u46 46)⟩,⟨⟨Z920,Z4632,Z920,Z920⟩,⟨Z1628,Z5587,Z1628,Z1628⟩,⟨Z2593,(R Z7425 u99 99),Z2593,Z2593⟩,Z3293⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3645,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R Z1144 u85 85),(R (R Z4804 u8 8) u72 72),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u101 Z1938 101),Z6140,(R u101 Z1938 101),(R u101 Z1938 101)⟩,Z2827⟩,⟨⟨(R u74 Z592 74),Z3881,(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R u27 Z1371 27),(R Z5038 u120 120),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u44 Z2242 44),(R Z6889 u6 6),(R u44 Z2242 44),(R u44 Z2242 44)⟩,(R u121 Z2974 121)⟩,⟨⟨Z774,Z4252,Z774,Z774⟩,⟨Z1526,(R Z5189 u120 120),Z1526,Z1526⟩,⟨(R u110 Z2463 110),(R Z6996 u6 6),(R u110 Z2463 110),(R u110 Z2463 110)⟩,(R u110 Z3203 110)⟩,⟨⟨(R u91 Z964 91),Z4700,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1651,Z5750,Z1651,Z1651⟩,⟨Z2649,Z7544,Z2649,Z2649⟩,Z3326⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27266 ok27266)

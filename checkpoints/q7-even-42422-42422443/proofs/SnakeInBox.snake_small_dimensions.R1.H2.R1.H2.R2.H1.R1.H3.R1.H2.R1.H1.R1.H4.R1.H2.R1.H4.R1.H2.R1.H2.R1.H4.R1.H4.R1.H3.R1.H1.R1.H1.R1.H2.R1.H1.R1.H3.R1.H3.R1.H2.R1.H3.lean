import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s38591 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408153) (lf 1062957271447273514) (lf 57349)) (node (lf 11142112669538808283150) (lf 954870334661230632) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 7449862223) (lf 1080966175620202554) (lf 7449862223) (lf 7449862223)) (node (lf 139104396091565) (lf 14764925020) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 147335430619140) (lf 3178833) (lf 1062958370958999622) (lf 147335430619140)) (node (lf 1564823) (lf 878307492533633076) (lf 1564823) (lf 1564823)) (node (lf 122609976631495) (lf 9150422825756193669166) (lf 122609976631495) (lf 122609976631495)) (node (lf 1859795) (lf 999906875724562444) (lf 1859795) (lf 1859795))) (node (node (lf 102815008792731) (lf 3375485) (lf 102815008792731) (lf 102815008792731)) (node (lf 103916399599773) (lf 1008916280780783688) (lf 103916399599773) (lf 103916399599773)) (node (lf 139103053717661) (lf 140749501890572) (lf 139103053717661) (lf 139103053717661)) (node (lf 68727329366109) (lf 15972810766) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 125906229502117) (lf 109961632899144) (lf 125906229502117) (lf 125906229502117)) (node (lf 55531042054213) (lf 1144039659006836836) (lf 55531042054213) (lf 55531042054213)) (node (lf 13134604257418382426180) (lf 1062947929356861476) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 70926889590849) (lf 107762474844186) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 1138823) (lf 3522857) (lf 1153042459476590634) (lf 1138823)) (node (lf 16174653609) (lf 878297596391964716) (lf 16174653609) (lf 16174653609)) (node (lf 14430150867) (lf 1080987066341130336) (lf 14430150867) (lf 14430150867)) (node (lf 69826438324271) (lf 81365202747404) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 14161240211) (lf 3539287) (lf 14898937936) (lf 14161240211)) (node (lf 12953526453) (lf 1116999922052169780) (lf 12953526453) (lf 12953526453)) (node (lf 16711852233) (lf 9298167925027583557696) (lf 16711852233) (lf 16711852233)) (node (lf 16712114405) (lf 999920069864292364) (lf 16712114405) (lf 16712114405))) (node (node (lf 990895282651873428) (lf 107212853936152) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 9298023808194401632412) (lf 1026937276360065108) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 105785658228184424664121374) (lf 130853897093134) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 141304224719037) (lf 990873288056324116) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 15503581351) (lf 136349911810115) (lf 15503581351) (lf 15503581351)) (node (lf 98531217821735768226848834) (lf 1135043458626453624) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1099008066820014244) (lf 891816092325429308) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 141304358969537) (lf 882795691481841700) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 4630683653) (lf 3408183) (lf 120958896275516) (lf 4630683653)) (node (lf 1466531) (lf 1116987274916986924) (lf 1466531) (lf 1466531)) (node (lf 12544308434414017740820) (lf 8855211861385427648542) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 9372026984762097385646) (lf 999883785980035084) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 7822230220957885309074) (lf 3457381) (lf 129757271130206) (lf 7822230220957885309074)) (node (lf 105016045559963) (lf 1035935129162006586) (lf 105016045559963) (lf 105016045559963)) (node (lf 6241869851) (lf 9298240000213807661152) (lf 6241869851) (lf 6241869851)) (node (lf 2023655) (lf 90162772344846) (lf 2023655) (lf 2023655))) (node (node (lf 6509813785) (lf 954870333587488792) (lf 6509813785) (lf 6509813785)) (node (lf 12953575583) (lf 1080981567642140758) (lf 12953575583) (lf 12953575583)) (node (lf 70925010329681) (lf 1071955127537877012) (lf 70925010329681) (lf 70925010329681)) (node (lf 70927023726655) (lf 108861583835156) (lf 70927023726655) (lf 70927023726655))) (node (node (lf 58827026571307) (lf 878307491057238046) (lf 58827026571307) (lf 58827026571307)) (node (lf 1646791) (lf 774711505353801768) (lf 1646791) (lf 1646791)) (node (lf 7315742819) (lf 16577495108) (lf 7315742819) (lf 7315742819)) (node (lf 9482770506747171569856) (lf 882795692287361060) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 13356032135) (lf 3522881) (lf 1062957271447371844) (lf 13356032135)) (node (lf 9002857885867424759972) (lf 1008913530592428078) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134705007206549) (lf 8412526040109193527340) (lf 134705007206549) (lf 134705007206549)) (node (lf 958547) (lf 107756703268876) (lf 958547) (lf 958547))) (node (node (lf 7895918115861830975622) (lf 3359091) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 35738221977645) (lf 1008913531800387648) (lf 35738221977645) (lf 35738221977645)) (node (lf 9224371956933029675162) (lf 12012830732) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8255135803) (lf 107757508788238) (lf 8255135803) (lf 8255135803))) (node (node (lf 29140078370853) (lf 1144021517937393688) (lf 29140078370853) (lf 29140078370853)) (node (lf 17248559295) (lf 1117015862219309152) (lf 17248559295) (lf 17248559295)) (node (lf 7181492323) (lf 98417296883748) (lf 7181492323) (lf 7181492323)) (node (lf 9445881521099733975230) (lf 140747421515796) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 33538124849165) (lf 1116999920575774750) (lf 33538124849165) (lf 33538124849165)) (node (lf 1925315) (lf 1026915283510263852) (lf 1925315) (lf 1925315)) (node (lf 68726792478821) (lf 1062958375723958342) (lf 68726792478821) (lf 68726792478821)) (node (lf 3178765) (lf 122056797306916) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 548869) (lf 3244315) (lf 13288128554) (lf 548869)) (node (lf 130854635823270) (lf 1008913530189774888) (lf 130854635823270) (lf 130854635823270)) (node (lf 16040714439) (lf 1135012669683630144) (lf 16040714439) (lf 16040714439)) (node (lf 9298240007368016167084) (lf 14898937907) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 25840603750407) (lf 3293521) (lf 9445723866517553774662) (lf 25840603750407)) (node (lf 9076653869361316282518) (lf 954870335466537012) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14430150857) (lf 8265006135112823734324) (lf 14430150857) (lf 14430150857)) (node (lf 2007157) (lf 1153029265336860684) (lf 2007157) (lf 2007157))) (node (node (lf 6862900449933387776138) (lf 3539325) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 106115557138589) (lf 1080973874818842696) (lf 106115557138589) (lf 106115557138589)) (node (lf 9298167940976811344028) (lf 12012830734) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 114852675792889672658288700) (lf 693635711844433940) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 8412490009117514285188) (lf 117658214293590) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 11953940565910645915652) (lf 1117019164512288870) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 130307497681093) (lf 108863664209962) (lf 130307497681093) (lf 130307497681093)) (node (lf 70926621089889) (lf 999883785980477466) (lf 70926621089889) (lf 70926621089889)))) (node (node (node (lf 1204363) (lf 3457325) (lf 15972810794) (lf 1204363)) (node (lf 1581225) (lf 878304193461829676) (lf 1581225) (lf 1581225)) (node (lf 8043744303020015894674) (lf 1080989265364385892) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 110621361578709332299202606) (lf 107756703039500) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 10182836929063844724740) (lf 3195229) (lf 15838576720) (lf 10182836929063844724740)) (node (lf 12953526441) (lf 1144021519816441908) (lf 12953526441) (lf 12953526441)) (node (lf 15101141145) (lf 9372026958916594040896) (lf 15101141145) (lf 15101141145)) (node (lf 16980549845) (lf 14898937868) (lf 16980549845) (lf 16980549845))) (node (node (lf 6375596059) (lf 878294296514854936) (lf 6375596059) (lf 6375596059)) (node (lf 4362592315) (lf 1080980471888609364) (lf 4362592315) (lf 4362592315)) (node (lf 140202699579551) (lf 98416223141908) (lf 140202699579551) (lf 140202699579551)) (node (lf 139104664527069) (lf 7305757411287486660628) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1333096278779019300) (lf 139648446849150) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 127008023060679) (lf 1144052856904466556) (lf 127008023060679) (lf 127008023060679)) (node (lf 13208400242012121219110) (lf 16577429564) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 141304224751857) (lf 999889283538305060) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 1613957) (lf 3522871) (lf 130854501072956) (lf 1613957)) (node (lf 33538661720085) (lf 1144008872681259052) (lf 33538661720085) (lf 33538661720085)) (node (lf 14295916693) (lf 9371954882630858309662) (lf 14295916693) (lf 14295916693)) (node (lf 70926084202577) (lf 1153006175592333324) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 1237015) (lf 3457383) (lf 9445804944504986124382) (lf 1237015)) (node (lf 855787295844221082) (lf 1116999922454822970) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 6107586587) (lf 9372081019704308629600) (lf 6107586587) (lf 6107586587)) (node (lf 13872528070710259515448) (lf 11006148622) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 158336117096472) (lf 1008913529116033048) (lf 158336117096472) (lf 158336117096472)) (node (lf 17114325179) (lf 1135024763170685014) (lf 17114325179) (lf 17114325179)) (node (lf 6510321745) (lf 98416625795098) (lf 6510321745) (lf 6510321745)) (node (lf 115457138711701987074490430) (lf 999880487445594132) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 90067113590792198824411146) (lf 954870333990141982) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 876635) (lf 954855490448949288) (lf 876635) (lf 876635)) (node (lf 7449960491) (lf 1112519962998456388) (lf 7449960491) (lf 7449960491)) (node (lf 3162371) (lf 8707745998485074772004) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1253509) (lf 3227973) (lf 8707854102468317904964) (lf 1253509)) (node (lf 466983) (lf 1035935128356700206) (lf 466983) (lf 466983)) (node (lf 52232641470535) (lf 8265006130714777223212) (lf 52232641470535) (lf 52232641470535)) (node (lf 811091) (lf 122052099260428) (lf 811091) (lf 811091))) (node (node (lf 10268893333) (lf 3506547) (lf 10268893333) (lf 10268893333)) (node (lf 11658630518499585720364) (lf 1035935129564659776) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 68725987057749) (lf 107764152565772) (lf 68725987057749) (lf 68725987057749)) (node (lf 17114816747) (lf 13288128526) (lf 17114816747) (lf 17114816747))) (node (node (lf 55528894341157) (lf 92369446854696) (lf 55528894341157) (lf 55528894341157)) (node (lf 17248559289) (lf 1135030259721961539) (lf 17248559289) (lf 17248559289)) (node (lf 15772475619) (lf 1112496871106445348) (lf 15772475619) (lf 15772475619)) (node (lf 70927023841401) (lf 891797393312661530) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 11068532865973856059428) (lf 1144021518340046878) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 8634058124478226382986) (lf 1144008873822109740) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 68727060930605) (lf 655411) (lf 68727060930605) (lf 68727060930605)) (node (lf 3293453) (lf 9445795905419894161444) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 286739) (lf 3277089) (lf 655402) (lf 286739)) (node (lf 12953444521) (lf 1080956278874701864) (lf 12953444521) (lf 12953444521)) (node (lf 12396716473473078771784) (lf 1144024266984898632) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 9298240007367613317292) (lf 1112519964743286878) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 9961593105864873598986) (lf 3424597) (lf 130855172161606) (lf 9961593105864873598986)) (node (lf 3825639449) (lf 1008913530995081268) (lf 3825639449) (lf 3825639449)) (node (lf 16711950551) (lf 9372026952319524274228) (lf 16711950551) (lf 16711950551)) (node (lf 8121131061) (lf 1062958370958917644) (lf 8121131061) (lf 8121131061))) (node (node (lf 8043618172539877081226) (lf 3441023) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 139101174472861) (lf 1135017070347386952) (lf 139101174472861) (lf 139101174472861)) (node (lf 1826911) (lf 108859637678094) (lf 1826911) (lf 1826911)) (node (lf 141304224768237) (lf 7231862348601457147924) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 1368103) (lf 125354795688036) (lf 1368103) (lf 1368103)) (node (lf 7822338331541218279556) (lf 1117024658312331376) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 134706081079461) (lf 122057803939882) (lf 134706081079461) (lf 134706081079461)) (node (lf 116061638510497148659564608) (lf 120956614574106) (lf 116061638510497148659564608) (lf 116061638510497148659564608)))) (node (node (node (lf 1597587) (lf 3457327) (lf 8117450201319434911804) (lf 1597587)) (node (lf 1080969475363537064) (lf 954870334929666092) (lf 1080969475363537064) (lf 1080969475363537064)) (node (lf 46734814781461) (lf 1144046257217454192) (lf 46734814781461) (lf 46734814781461)) (node (lf 140203907735759) (lf 122052099031052) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 99516071190675) (lf 3162463) (lf 1153051255569743952) (lf 99516071190675)) (node (lf 16711622809) (lf 954865384912748602) (lf 16711622809) (lf 16711622809)) (node (lf 1008923978503880856) (lf 8855446078252865290324) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 16443416757) (lf 17180917772) (lf 16443416757) (lf 16443416757))) (node (node (lf 122608365592731) (lf 810731505138958360) (lf 122608365592731) (lf 122608365592731)) (node (lf 4228341807) (lf 1135023667417153620) (lf 4228341807) (lf 4228341807)) (node (lf 9371954918371161194654) (lf 135799618797588) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 9445872513900345131228) (lf 8117450179329202356244) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 162731479343142) (lf 878296495940796446) (lf 162731479343142) (lf 162731479343142)) (node (lf 8486466154191170060422) (lf 8855446045267516456984) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 131407143297191) (lf 135802840023108) (lf 131407143297191) (lf 131407143297191)) (node (lf 141304224686273) (lf 7231970443788607258660) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 1105927) (lf 3473723) (lf 8191246189211708604484) (lf 1105927)) (node (lf 103916265447589) (lf 837765197531136046) (lf 103916265447589) (lf 103916265447589)) (node (lf 14832804037) (lf 8412490009113151242280) (lf 14832804037) (lf 14832804037)) (node (lf 1657395039200706640) (lf 891802890870751244) (lf 1657395039200706640) (lf 1657395039200706640))) (node (node (lf 10268893331) (lf 3260781) (lf 10268893331) (lf 10268893331)) (node (lf 1126004372998078618) (lf 1144021520219095098) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 14832853203) (lf 9372081032898448162936) (lf 14832853203) (lf 14832853203)) (node (lf 16712114361) (lf 120952453414926) (lf 16712114361) (lf 16712114361))) (node (node (lf 2885984291) (lf 1035935126880305176) (lf 2885984291) (lf 2885984291)) (node (lf 1581121) (lf 1026943869671735392) (lf 1581121) (lf 1581121)) (node (lf 15101321437) (lf 999897533902471194) (lf 15101321437) (lf 15101321437)) (node (lf 141304358887647) (lf 1153002877057892372) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 90068884532267569981440010) (lf 1008913529518686238) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1794253) (lf 1134999475544096808) (lf 1794253) (lf 1794253)) (node (lf 15906726115) (lf 135802974240838) (lf 15906726115) (lf 15906726115)) (node (lf 3293443) (lf 8707755005684329529380) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1646745) (lf 3211591) (lf 8781650085962545086532) (lf 1646745)) (node (lf 1564857) (lf 1116999921649516590) (lf 1564857) (lf 1564857)) (node (lf 12618104419007622332438) (lf 8412724198492798189612) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2056437) (lf 891816085010481164) (lf 2056437) (lf 2056437))) (node (node (lf 1253525) (lf 3408249) (lf 1253525) (lf 1253525)) (node (lf 11658900736126696718380) (lf 1116999922857476160) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 1567320846287716436) (lf 122052099334156) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 9372081034554964132026) (lf 130849266335758) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 88255274414894044026257412) (lf 95667981738030) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 581699) (lf 1035953267949748324) (lf 581699) (lf 581699)) (node (lf 1876069) (lf 990890335318802468) (lf 1876069) (lf 1876069)) (node (lf 70927023808625) (lf 10335109146) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 15906349229) (lf 878297596123529256) (lf 15906349229) (lf 15906349229)) (node (lf 129757137707204) (lf 1116988375569465390) (lf 129757137707204) (lf 129757137707204)) (node (lf 13429788193594314407980) (lf 129749620490291) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3244303) (lf 12616957994) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1138821) (lf 3375401) (lf 999920069864292394) (lf 1138821)) (node (lf 16174817455) (lf 1134999474403246120) (lf 16174817455) (lf 16174817455)) (node (lf 1513271053890756680) (lf 1135023664799907924) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 69826572574823) (lf 16577822828) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10134659219) (lf 3408215) (lf 14764703824) (lf 10134659219)) (node (lf 8120705081) (lf 1035935128759353396) (lf 8120705081) (lf 8120705081)) (node (lf 16711868569) (lf 9372026955618059157562) (lf 16711868569) (lf 16711868569)) (node (lf 7852564565) (lf 655372) (lf 7852564565) (lf 7852564565))) (node (node (lf 121508719730837) (lf 109964249595915) (lf 121508719730837) (lf 121508719730837)) (node (lf 139100905906333) (lf 963886881576763476) (lf 139100905906333) (lf 139100905906333)) (node (lf 69825498701855) (lf 417806) (lf 69825498701855) (lf 69825498701855)) (node (lf 139105067180221) (lf 8707601874500905631764) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 11745435815) (lf 131951865454704) (lf 11745435815) (lf 11745435815)) (node (lf 1630279) (lf 1144046256076603504) (lf 1630279) (lf 1630279)) (node (lf 1099008066820260004) (lf 2023466) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 141304359002337) (lf 130852219371546) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 1409392645) (lf 3473717) (lf 9445615774628938547260) (lf 1409392645)) (node (lf 417827) (lf 1026927928967725100) (lf 417827) (lf 417827)) (node (lf 64327135043605) (lf 6641602572536254922782) (lf 64327135043605) (lf 64327135043605)) (node (lf 9372026984762366017742) (lf 9932275724) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 117110136316053) (lf 3490145) (lf 9445732885811436437596) (lf 117110136316053)) (node (lf 67623924883483) (lf 1008913531397734458) (lf 67623924883483) (lf 67623924883483)) (node (lf 1794139) (lf 9150621006130030886998) (lf 1794139) (lf 1794139)) (node (lf 974951) (lf 882790193923571726) (lf 974951) (lf 974951))) (node (node (lf 122058542669978) (lf 864774700667502616) (lf 122058542669978) (lf 122058542669978)) (node (lf 8523341871) (lf 1008923977362178134) (lf 8523341871) (lf 8523341871)) (node (lf 1843297) (lf 12013699092) (lf 1843297) (lf 1843297)) (node (lf 9335178535360133824700) (lf 8781532965983954173972) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1384613) (lf 837756401438113822) (lf 1384613) (lf 1384613)) (node (lf 180324806475844) (lf 837756402578964510) (lf 180324806475844) (lf 180324806475844)) (node (lf 1108016365720617126) (lf 1112511166905303108) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 141303956119745) (lf 103365099356196) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 1237127) (lf 3350935) (lf 9445624786226239815748) (lf 1237127)) (node (lf 134702859460773) (lf 900827139535339566) (lf 134702859460773) (lf 134702859460773)) (node (lf 14295802005) (lf 8855446054063609479208) (lf 14295802005) (lf 14295802005)) (node (lf 17248952557) (lf 1062939679260966924) (lf 17248952557) (lf 17248952557))) (node (node (lf 14429642899) (lf 3375473) (lf 14429642899) (lf 14429642899)) (node (lf 68723839311931) (lf 954870336271843392) (lf 68723839311931) (lf 68723839311931)) (node (lf 16846151899) (lf 135799618306060) (lf 16846151899) (lf 16846151899)) (node (lf 8523849851) (lf 882808885621522446) (lf 8523849851) (lf 8523849851))) (node (node (lf 15235063971) (lf 1116999920173121560) (lf 15235063971) (lf 15235063971)) (node (lf 8657575993) (lf 1080987063388209163) (lf 8657575993) (lf 8657575993)) (node (lf 140752589668572) (lf 16577151002) (lf 140752589668572) (lf 140752589668572)) (node (lf 140204578693311) (lf 122055723565076) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 59926403964965) (lf 1035935127282958366) (lf 59926403964965) (lf 59926403964965)) (node (lf 1794255) (lf 864785696924631084) (lf 1794255) (lf 1794255)) (node (lf 1941613) (lf 13288128563) (lf 1941613) (lf 1941613)) (node (lf 3482023) (lf 1071946878650286116) (lf 3482023) (lf 3482023)))) (node (node (node (lf 122891) (lf 3162443) (lf 140750642741316) (lf 122891)) (node (lf 1564851) (lf 1144021519413788718) (lf 1564851) (lf 1564851)) (node (lf 14430134423) (lf 9150611975841031946284) (lf 14430134423) (lf 14430134423)) (node (lf 2056439) (lf 1153024867290284044) (lf 2056439) (lf 2056439))) (node (node (lf 10404224882845061103626) (lf 3506553) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 139101174472891) (lf 1144021520621748288) (lf 139101174472891) (lf 139101174472891)) (node (lf 139103322218701) (lf 974860) (lf 139103322218701) (lf 139103322218701)) (node (lf 68727731888189) (lf 1071977664975962126) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 99517413531813) (lf 102265051504698) (lf 99517413531813) (lf 99517413531813)) (node (lf 1630403) (lf 1117018061242564708) (lf 1630403) (lf 1630403)) (node (lf 64328745918533) (lf 11006271524) (lf 64328745918533) (lf 64328745918533)) (node (lf 70927023743041) (lf 9445579727140221845530) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 25841409253391) (lf 864783496760524840) (lf 25841409253391) (lf 25841409253391)) (node (lf 5436465167) (lf 1008905283047260212) (lf 5436465167) (lf 5436465167)) (node (lf 130307900350637) (lf 135805658841168) (lf 130307900350637) (lf 130307900350637)) (node (lf 3195157) (lf 107757508788266) (lf 3195157) (lf 3195157)))))) (node (node (node (node (node (lf 90117) (lf 3490073) (lf 1071964470836232234) (lf 90117)) (node (lf 11142328850567594852390) (lf 963862688562855976) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 6375989263) (lf 1116994972639232058) (lf 6375989263) (lf 6375989263)) (node (lf 139104127590605) (lf 16577691740) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1206988890263601156) (lf 3211601) (lf 1071965570347958342) (lf 1206988890263601156)) (node (lf 2023615) (lf 900818890849321012) (lf 2023615) (lf 2023615)) (node (lf 122609976533143) (lf 8855446057362144362542) (lf 122609976533143) (lf 122609976533143)) (node (lf 1859763) (lf 13153894412) (lf 1859763) (lf 1859763))) (node (node (lf 120407194837147) (lf 3391869) (lf 120407194837147) (lf 120407194837147)) (node (lf 139100906021037) (lf 1026930675532202056) (lf 139100906021037) (lf 139100906021037)) (node (lf 139103053652125) (lf 98416222961678) (lf 139103053652125) (lf 139103053652125)) (node (lf 68726792364093) (lf 17180917774) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 125906229436549) (lf 109964250284104) (lf 125906229436549) (lf 125906229436549)) (node (lf 11953940565910847266882) (lf 1144039662764933220) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 13134604257418382426148) (lf 1112518861339328548) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 70926889525345) (lf 891797393983979546) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 1204359) (lf 3162411) (lf 14898937898) (lf 1204359)) (node (lf 1581229) (lf 810742500255236140) (lf 1581229) (lf 1581229)) (node (lf 14698586323) (lf 1117015863360159840) (lf 14698586323) (lf 14698586323)) (node (lf 69826438291503) (lf 90162369511436) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 7748434236364146507923) (lf 3359067) (lf 1062971565098647632) (lf 7748434236364146507923)) (node (lf 12416622761) (lf 1135006071473012788) (lf 12416622761) (lf 12416622761)) (node (lf 14295834777) (lf 9371954901322555981888) (lf 14295834777) (lf 14295834777)) (node (lf 16712114389) (lf 14764703756) (lf 16712114389) (lf 16712114389))) (node (node (lf 120958896808084) (lf 711652313336627224) (lf 120958896808084) (lf 120958896808084)) (node (lf 9298010295745849426076) (lf 1035944471856726100) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 105785658228184424395685918) (lf 140749501890574) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 141304224653533) (lf 999880487445282836) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 15503515783) (lf 136352529350776) (lf 15503515783) (lf 15503515783)) (node (lf 98530627489893313900199942) (lf 1144050654123114616) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1892455) (lf 999902483382517820) (lf 1892455) (lf 1892455)) (node (lf 141304358904033) (lf 891802890870800420) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 4630814725) (lf 3424567) (lf 8781641074365243818044) (lf 4630814725)) (node (lf 1466515) (lf 1116999921515298860) (lf 1466515) (lf 1466515)) (node (lf 12544308438262509764628) (lf 7379535385880762466334) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 9372022478413690945710) (lf 10334978060) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 7822230218758660702340) (lf 3359079) (lf 130856782774366) (lf 7822230218758660702340)) (node (lf 138001528627387) (lf 1080966174479351866) (lf 138001528627387) (lf 138001528627387)) (node (lf 6376087635) (lf 9372026976508780085344) (lf 6376087635) (lf 6376087635)) (node (lf 2023639) (lf 90165322481678) (lf 2023639) (lf 2023639))) (node (node (lf 6510092319) (lf 963853892469833752) (lf 6510092319) (lf 6510092319)) (node (lf 17114341567) (lf 1080981571400237142) (lf 17114341567) (lf 17114341567)) (node (lf 6510338129) (lf 738675004706947098) (lf 6510338129) (lf 6510338129)) (node (lf 115457138711704186634747998) (lf 8781541973183208931348) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 58827831877675) (lf 900806796221415454) (lf 58827831877675) (lf 58827831877675)) (node (lf 1646789) (lf 783718704608559144) (lf 1646789) (lf 1646789)) (node (lf 7315742763) (lf 1062957276212330564) (lf 7315742763) (lf 7315742763)) (node (lf 9482770506746634698944) (lf 8117450188125295378468) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 1253511) (lf 3547567) (lf 1071964470836330564) (lf 1253511)) (node (lf 9002857885867424759956) (lf 1026916381881040942) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 134704470204565) (lf 9297969755648862617644) (lf 134704470204565) (lf 134704470204565)) (node (lf 1007715) (lf 108856349114380) (lf 1007715) (lf 1007715))) (node (node (lf 1253401) (lf 3391859) (lf 1253401) (lf 1253401)) (node (lf 68723839311925) (lf 1026926277485690944) (lf 68723839311925) (lf 68723839311925)) (node (lf 1810525) (lf 16576233484) (lf 1810525) (lf 1810525)) (node (lf 17114833147) (lf 999906875724562446) (lf 17114833147) (lf 17114833147))) (node (node (lf 24741763391493) (lf 86871888715806) (lf 24741763391493) (lf 24741763391493)) (node (lf 12953559225) (lf 1117015865977405536) (lf 12953559225) (lf 12953559225)) (node (lf 106993846205060452603936802) (lf 135800692228132) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 9445881518900173848766) (lf 738675006653104154) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 59927477723173) (lf 1134993976845107230) (lf 59927477723173) (lf 59927477723173)) (node (lf 1925339) (lf 1080958479038808108) (lf 1925339) (lf 1925339)) (node (lf 68726792478765) (lf 1071965574978715718) (lf 68726792478765) (lf 68726792478765)) (node (lf 3195149) (lf 129753378816036) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 155655) (lf 3277083) (lf 1062958370958917674) (lf 155655)) (node (lf 11745468585) (lf 1026913083346157608) (lf 11745468585) (lf 11745468585)) (node (lf 16040845519) (lf 1026930676673052744) (lf 16040845519) (lf 16040845519)) (node (lf 8855504637150434525356) (lf 14899142750) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 9961448981879698046982) (lf 3342673) (lf 122059079008326) (lf 9961448981879698046982)) (node (lf 1515577) (lf 963869285632622644) (lf 1515577) (lf 1515577)) (node (lf 16711868629) (lf 8855301945472603127860) (lf 16711868629) (lf 16711868629)) (node (lf 8389599349) (lf 108857020432396) (lf 8389599349) (lf 8389599349))) (node (node (lf 8043492070650799079562) (lf 3359103) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 139101174472885) (lf 1117002668079775816) (lf 139101174472885) (lf 139101174472885)) (node (lf 9298167940976811278492) (lf 103366105989134) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 114852675792889672121417788) (lf 84672327663636) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 8412526037914533249156) (lf 117660831678550) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 125908377215173) (lf 1135033559263707238) (lf 125908377215173) (lf 125908377215173)) (node (lf 130307497681061) (lf 108859637678122) (lf 130307497681061) (lf 130307497681061)) (node (lf 70926621089857) (lf 10335420442) (lf 70926621089857) (lf 70926621089857)))) (node (node (node (lf 1335435) (lf 3359023) (lf 17180917802) (lf 1335435)) (node (lf 16174817449) (lf 864785695783780396) (lf 16174817449) (lf 16174817449)) (node (lf 1744981) (lf 1135032460892930148) (lf 1744981) (lf 1744981)) (node (lf 140203907735787) (lf 108856348885004) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10182981044251920580612) (lf 3277149) (lf 15972810832) (lf 10182981044251920580612)) (node (lf 12953526425) (lf 864793392365174842) (lf 12953526425) (lf 12953526425)) (node (lf 16711950489) (lf 9298276011418640646208) (lf 16711950489) (lf 16711950489)) (node (lf 16980549813) (lf 1071978764487606284) (lf 16980549813) (lf 16980549813))) (node (node (lf 2080563215) (lf 774702708119928856) (lf 2080563215) (lf 2080563215)) (node (lf 4362592303) (lf 1117009265149542484) (lf 4362592303) (lf 4362592303)) (node (lf 140202699514015) (lf 846775146168942612) (lf 140202699514015) (lf 140202699514015)) (node (lf 139104664527037) (lf 103364025614356) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1333096278779019300) (lf 139651064234110) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 8486466157489772093634) (lf 8855148807692109463576) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 13208400238163494748198) (lf 891820490371940420) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 141304224751841) (lf 11006197796) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 11074183301) (lf 3359035) (lf 140750105870396) (lf 11074183301)) (node (lf 93091568025198314593337380) (lf 1144021519279570988) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 121510330785989) (lf 9372026940224896368670) (lf 121510330785989) (lf 121510330785989)) (node (lf 70926084186193) (lf 90162772344844) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 2080579607) (lf 3539303) (lf 130857722298476) (lf 2080579607)) (node (lf 1126004373065261234) (lf 1135009370007896122) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 8255135771) (lf 9298276037806919712880) (lf 8255135771) (lf 8255135771)) (node (lf 1693419988264583224) (lf 1071946878649925646) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 158336117375006) (lf 1026904287253135384) (lf 158336117375006) (lf 158336117375006)) (node (lf 12819226783) (lf 1135024766928781398) (lf 12819226783) (lf 12819226783)) (node (lf 8657838173) (lf 882803943590625306) (lf 8657838173) (lf 8657838173)) (node (lf 141304358985967) (lf 9932767252) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 90068884478223274941366282) (lf 963857191004717086) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12175328519692063621130) (lf 1008898685977493544) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 7181459499) (lf 108857020432435) (lf 7181459499) (lf 7181459499)) (node (lf 3195139) (lf 8781532974780047196196) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1384581) (lf 3260741) (lf 8781641078763290329156) (lf 1384581)) (node (lf 516135) (lf 1080959577409585198) (lf 516135) (lf 516135)) (node (lf 52232641372183) (lf 9298023798844391161900) (lf 52232641372183) (lf 52232641372183)) (node (lf 811059) (lf 344076) (lf 811059) (lf 811059))) (node (node (lf 10268893333) (lf 3539315) (lf 10268893333) (lf 10268893333)) (node (lf 11658900736126696767540) (lf 1080969473014235200) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 12839492374438441861204) (lf 108863664209932) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 17114816731) (lf 1062958370958917646) (lf 17114816731) (lf 17114816731))) (node (node (lf 88253503491431971867082756) (lf 107213659275304) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1153027620231151800) (lf 1135030264486920288) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15504007331) (lf 891802890870874148) (lf 15504007331) (lf 15504007331)) (node (lf 70927023841393) (lf 84667764391962) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 11068532865973856059404) (lf 774711504212951080) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 14832738501) (lf 900815593455288366) (lf 14832738501) (lf 14832738501)) (node (lf 68726792429613) (lf 1466448) (lf 68726792429613) (lf 68726792429613)) (node (lf 3326221) (lf 882808885621522474) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 548883) (lf 3326241) (lf 129749620490282) (lf 548883)) (node (lf 1433769) (lf 1080971124227833896) (lf 1433769) (lf 1433769)) (node (lf 1513262256791076936) (lf 1008922875233304660) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 1957999) (lf 1153057309192093790) (lf 1957999) (lf 1957999))) (node (node (lf 1204243) (lf 3490133) (lf 140750776959046) (lf 1204243)) (node (lf 8120639541) (lf 1026919680415924276) (lf 8120639541) (lf 8120639541)) (node (lf 15101255833) (lf 8855301948771138011194) (lf 15101255833) (lf 15101255833)) (node (lf 8389566565) (lf 1153030364848504844) (lf 8389566565) (lf 8389566565))) (node (node (lf 103914386186389) (lf 3473791) (lf 103914386186389) (lf 103914386186389)) (node (lf 103915996946589) (lf 1144024265844047944) (lf 103915996946589) (lf 103915996946589)) (node (lf 53332690034719) (lf 135802974158862) (lf 53332690034719) (lf 53332690034719)) (node (lf 141304224768221) (lf 738671708118220820) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 3154452519) (lf 125357413072996) (lf 3154452519) (lf 3154452519)) (node (lf 8412634141899923931268) (lf 1117024662070427760) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 130307497435301) (lf 135804584968234) (lf 130307497435301) (lf 130307497435301)) (node (lf 116061638510497148122693696) (lf 122056126218266) (lf 116061638510497148122693696) (lf 116061638510497148122693696)))) (node (node (node (lf 1597603) (lf 3375413) (lf 107764756545596) (lf 1597603)) (node (lf 1466419) (lf 1008900883859898412) (lf 1466419) (lf 1466419)) (node (lf 64327672045637) (lf 1135043456009207928) (lf 64327672045637) (lf 64327672045637)) (node (lf 140203907735727) (lf 114700) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 99516339658901) (lf 3211615) (lf 122060555403356) (lf 99516339658901)) (node (lf 9150449853405299277976) (lf 954870335869190202) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 1117015867253227672) (lf 9298239993616737894484) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 9298276040562678857908) (lf 1153051255569743884) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 104464276209814) (lf 878300893584719896) (lf 104464276209814) (lf 104464276209814)) (node (lf 4228341791) (lf 1144030862913814612) (lf 4228341791) (lf 4228341791)) (node (lf 9371954918371161129118) (lf 990890334245060628) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 9445872513900345131196) (lf 8191237155624174780436) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 162731479343140) (lf 783713205909569566) (lf 162731479343140) (lf 162731479343140)) (node (lf 8486466157489704943750) (lf 9372026936926361485336) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1108016365720846534) (lf 990899682174271556) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 141304224555201) (lf 7305757420083579682852) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 1543626759) (lf 3522875) (lf 108864805060676) (lf 1543626759)) (node (lf 103916265447573) (lf 878304193596047406) (lf 103916265447573) (lf 103916265447573)) (node (lf 16443482325) (lf 7084360464600666636328) (lf 16443482325) (lf 16443482325)) (node (lf 141303419363565) (lf 90165322481676) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10671562903) (lf 3309933) (lf 10671562903) (lf 10671562903)) (node (lf 1548349) (lf 900825487919087680) (lf 1548349) (lf 1548349)) (node (lf 16846135515) (lf 3422666764) (lf 16846135515) (lf 16846135515)) (node (lf 17249018041) (lf 344078) (lf 17249018041) (lf 17249018041))) (node (node (lf 2886000675) (lf 1080947482781679640) (lf 2886000675) (lf 2886000675)) (node (lf 4362592317) (lf 1026943873429831776) (lf 4362592317) (lf 4362592317)) (node (lf 141302345490653) (lf 1112511164086730778) (lf 141302345490653) (lf 141302345490653)) (node (lf 141304358887615) (lf 8191345242015231868948) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1417261) (lf 1026907585788018718) (lf 1417261) (lf 1417261)) (node (lf 1925325) (lf 783720903631814700) (lf 1925325) (lf 1925325)) (node (lf 16846266603) (lf 990900781685899334) (lf 16846266603) (lf 16846266603)) (node (lf 3318163) (lf 990882084149657636) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1646761) (lf 3227975) (lf 9445732872617296904260) (lf 1646761)) (node (lf 1515687) (lf 1135002772938129454) (lf 1515687) (lf 1515687)) (node (lf 12618104422856248573974) (lf 8855446056262632734764) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2007267) (lf 990895278289027084) (lf 2007267) (lf 2007267))) (node (node (lf 12416393365) (lf 3424633) (lf 12416393365) (lf 12416393365)) (node (lf 106115557187765) (lf 1135012668542779456) (lf 106115557187765) (lf 106115557187765)) (node (lf 1567320846489067604) (lf 122057803939852) (lf 1567320846489067604) (lf 1567320846489067604)) (node (lf 2072701) (lf 999920069864292366) (lf 2072701) (lf 2072701))) (node (node (lf 99517145063587) (lf 107214061928494) (lf 99517145063587) (lf 99517145063587)) (node (lf 680003) (lf 1035953271707844708) (lf 680003) (lf 680003)) (node (lf 59930162520133) (lf 1112510065246175268) (lf 59930162520133) (lf 59930162520133)) (node (lf 70927023808609) (lf 1062934181702877210) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 130304812884133) (lf 810740301231980584) (lf 130304812884133) (lf 130304812884133)) (node (lf 5436465223) (lf 1135002774078980142) (lf 5436465223) (lf 5436465223)) (node (lf 13429788191944845590572) (lf 129750358917200) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3260687) (lf 1062952873400696874) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 1204357) (lf 3408169) (lf 14764703786) (lf 1204357)) (node (lf 1974447) (lf 1135014319756378152) (lf 1974447) (lf 1974447)) (node (lf 5839167571) (lf 1008923974744932438) (lf 5839167571) (lf 5839167571)) (node (lf 62129856897071) (lf 15972810803) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 10403094675) (lf 3424599) (lf 1062970465587003472) (lf 10403094675)) (node (lf 3825541145) (lf 1080962875944468532) (lf 3825541145) (lf 3825541145)) (node (lf 15101239497) (lf 8412724209487914467392) (lf 15101239497) (lf 15101239497)) (node (lf 7852564533) (lf 129749620490252) (lf 7852564533) (lf 7852564533))) (node (node (lf 103364630364308) (lf 126456924258315) (lf 103364630364308) (lf 103364630364308)) (node (lf 7084401006900703232156) (lf 1008922874092453972) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 69825364418591) (lf 1466382) (lf 69825364418591) (lf 69825364418591)) (node (lf 139105067049149) (lf 882786895388819476) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 15503532199) (lf 131954482839664) (lf 15503532199) (lf 15503532199)) (node (lf 56630687899719) (lf 1144046255204073539) (lf 56630687899719) (lf 56630687899719)) (node (lf 1062975421309026468) (lf 129754385449002) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 141304359002305) (lf 140747824168986) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 2483134469) (lf 3506485) (lf 8117459208518689669180) (lf 2483134469)) (node (lf 417811) (lf 1035935128222482476) (lf 417811) (lf 417811)) (node (lf 12544308438262509879364) (lf 6862963501421172195358) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 9372026984762366017710) (lf 1071938082556772364) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 117110136348821) (lf 3514795) (lf 129757136912476) (lf 117110136348821)) (node (lf 94905178124558541550665770) (lf 1026922978950807610) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6376104027) (lf 9372026971011221946454) (lf 6376104027) (lf 6376104027)) (node (lf 974935) (lf 10334978062) (lf 974935) (lf 974935))) (node (node (lf 122058542669974) (lf 878307490654584856) (lf 122058542669974) (lf 122058542669974)) (node (lf 8523341855) (lf 1026938372113596502) (lf 8523341855) (lf 8523341855)) (node (lf 53332690051153) (lf 16577101844) (lf 53332690051153) (lf 53332690051153)) (node (lf 9445872510601273245884) (lf 9445615752638705991700) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 12416524453) (lf 837756396606275614) (lf 12416524453) (lf 12416524453)) (node (lf 180325276262470) (lf 963857192145567774) (lf 180325276262470) (lf 180325276262470)) (node (lf 9076870067985174806694) (lf 13153894451) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 141303419248833) (lf 8781496945983028166692) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 1368199) (lf 3375425) (lf 990899676335702084) (lf 1368199)) (node (lf 134702859460757) (lf 954870335063883822) (lf 134702859460757) (lf 134702859460757)) (node (lf 16443416725) (lf 9371954888128416448552) (lf 16443416725) (lf 16443416725)) (node (lf 140753663541484) (lf 1071946878649925644) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 10671546503) (lf 3441009) (lf 10671546503) (lf 10671546503)) (node (lf 33539064504365) (lf 963875882702389312) (lf 33539064504365) (lf 33539064504365)) (node (lf 14967070875) (lf 98416625664012) (lf 14967070875) (lf 14967070875)) (node (lf 8389615707) (lf 999902477677985806) (lf 8389615707) (lf 8389615707))) (node (node (lf 1017911383462019235) (lf 1134990678310223896) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 11806492703664705601592) (lf 1080987065200279648) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1859683) (lf 1062947928685772826) (lf 1859683) (lf 1859683)) (node (lf 140203773386943) (lf 8707863083279293595668) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 33538124898317) (lf 1080950781316562974) (lf 33538124898317) (lf 33538124898317)) (node (lf 1925327) (lf 900814493943660588) (lf 1925327) (lf 1925327)) (node (lf 62129722712165) (lf 13289021510) (lf 62129722712165) (lf 62129722712165)) (node (lf 3514795) (lf 120957285662756) (lf 3514795) (lf 3514795)))) (node (node (node (lf 221195) (lf 3195211) (lf 990900775847329862) (lf 221195)) (node (lf 1466535) (lf 837768496066019380) (lf 1466535) (lf 1466535)) (node (lf 14967038151) (lf 9150666019036560490540) (lf 14967038151) (lf 14967038151)) (node (lf 2056419) (lf 891820483057057804) (lf 2056419) (lf 2056419))) (node (node (lf 10404368998033136959498) (lf 3539321) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 103916399665325) (lf 954873085252239432) (lf 103916399665325) (lf 103916399665325)) (node (lf 123709890863261) (lf 2023436) (lf 123709890863261) (lf 123709890863261)) (node (lf 70926889492573) (lf 14898937870) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 125905692598437) (lf 107214867234874) (lf 125905692598437) (lf 125905692598437)) (node (lf 1728707) (lf 1117018065000661092) (lf 1728707) (lf 1728707)) (node (lf 64328745918501) (lf 12013830180) (lf 64328745918501) (lf 64328745918501)) (node (lf 70927023611969) (lf 7305793443383040573466) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 61026049810447) (lf 878307491728326696) (lf 61026049810447) (lf 61026049810447)) (node (lf 6375989319) (lf 864793393506025530) (lf 6375989319) (lf 6375989319)) (node (lf 139104396091621) (lf 999920075568562268) (lf 139104396091621) (lf 139104396091621)) (node (lf 3227925) (lf 990899676335603754) (lf 3227925) (lf 3227925)))))) (node (node (node (node (node (lf 155653) (lf 3162395) (lf 108857020432426) (lf 155653)) (node (lf 16040452263) (lf 963877533915988008) (lf 16040452263) (lf 16040452263)) (node (lf 7449731087) (lf 1135009371148746810) (lf 7449731087) (lf 7449731087)) (node (lf 139104127590573) (lf 1062970470351863900) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 147337511018506) (lf 3244369) (lf 1153030364848586822) (lf 147337511018506)) (node (lf 1368215) (lf 900827139937992756) (lf 1368215) (lf 1368215)) (node (lf 9076798001593970114710) (lf 7084387492795500675124) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1728691) (lf 1062957271447273484) (lf 1728691) (lf 1728691))) (node (node (lf 102815008776339) (lf 3416479) (lf 102815008776339) (lf 102815008776339)) (node (lf 139100906021021) (lf 1026930679290298440) (lf 139100906021021) (lf 139100906021021)) (node (lf 9298167940976811344076) (lf 98416625664014) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 114852675792889672658419804) (lf 1071986461069115406) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 6641602578041397330052) (lf 116558702665812) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 11953868501719538221060) (lf 1080990367493259366) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 13134604253569890156580) (lf 107764152565802) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 70926889525313) (lf 108861986488346) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 1335431) (lf 3195179) (lf 1062971565098647594) (lf 1335431)) (node (lf 16174817453) (lf 878300894926897196) (lf 16174817453) (lf 16174817453)) (node (lf 14295916691) (lf 1135030261869674592) (lf 14295916691) (lf 14295916691)) (node (lf 110621361578709332567834702) (lf 2818686988) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 1220629) (lf 3490139) (lf 1071978764487606352) (lf 1220629)) (node (lf 12416622745) (lf 1135014320561684532) (lf 12416622745) (lf 12416622745)) (node (lf 16711852185) (lf 9150666030031676768320) (lf 16711852185) (lf 16711852185)) (node (lf 16712114357) (lf 1062970465587003404) (lf 16712114357) (lf 16712114357))) (node (node (lf 1302559) (lf 878288798956634136) (lf 1302559) (lf 1302559)) (node (lf 9298023808193998979228) (lf 1035944475614822484) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 140202833862871) (lf 806229005626982420) (lf 140202833862871) (lf 140202833862871)) (node (lf 141304224653501) (lf 9932455956) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 8486285992611741450374) (lf 138548935221372) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 98531217785703672605851654) (lf 1144050657881211000) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 61029808365639) (lf 1112511166368432188) (lf 61029808365639) (lf 61029808365639)) (node (lf 141304358904001) (lf 90165322530852) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 1220741) (lf 3473719) (lf 122058407919676) (lf 1220741)) (node (lf 1482805) (lf 1135001673426501676) (lf 1482805) (lf 1482805)) (node (lf 14832804051) (lf 8855301933377975222302) (lf 14832804051) (lf 14832804051)) (node (lf 1974385) (lf 1062934181702746124) (lf 1974385) (lf 1974385))) (node (node (lf 7822230220957683957892) (lf 3408231) (lf 140752387571806) (lf 7822230220957683957892)) (node (lf 138001394393243) (lf 1080971125435793466) (lf 138001394393243) (lf 138001394393243)) (node (lf 8255168603) (lf 9298276029010826690656) (lf 8255168603) (lf 8255168603)) (node (lf 2039929) (lf 990882084149297166) (lf 2039929) (lf 2039929))) (node (node (lf 6510092313) (lf 963877532842246168) (lf 6510092313) (lf 6510092313)) (node (lf 12819325103) (lf 1117010364661170262) (lf 12819325103) (lf 12819325103)) (node (lf 8657838175) (lf 806234503587856410) (lf 8657838175) (lf 8657838175)) (node (lf 115457138711704186634747966) (lf 9445624759837960749076) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 32438747488291) (lf 900827138461597726) (lf 32438747488291) (lf 32438747488291)) (node (lf 745551) (lf 837761900137103400) (lf 745551) (lf 745551)) (node (lf 7449960547) (lf 1071964470836232243) (lf 7449960547) (lf 7449960547)) (node (lf 9482770504547611443392) (lf 8191237164420267802660) (lf 9482770504547611443392) (lf 9482770504547611443392)))) (node (node (node (lf 1646727) (lf 3178821) (lf 8191345268403510935620) (lf 1646727)) (node (lf 9002839869819446395028) (lf 1026927929101942830) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9003002017000365523092) (lf 7084387488397454164012) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1007699) (lf 5369053196) (lf 1007699) (lf 1007699))) (node (node (lf 3825410069) (lf 3424627) (lf 3825410069) (lf 3825410069)) (node (lf 68723839311917) (lf 1026927930309902400) (lf 68723839311917) (lf 68723839311917)) (node (lf 68725987057755) (lf 103358119960588) (lf 68725987057755) (lf 68725987057755)) (node (lf 16980599019) (lf 13153894414) (lf 16980599019) (lf 16980599019))) (node (node (lf 55528357437477) (lf 86871888125982) (lf 55528357437477) (lf 55528357437477)) (node (lf 141300197728441) (lf 1135030259721961483) (lf 141300197728441) (lf 141300197728441)) (node (lf 15504023779) (lf 846775147242684452) (lf 15504023779) (lf 15504023779)) (node (lf 9408965512754617893054) (lf 8191093043734633545754) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 59926403915789) (lf 1135014319085289502) (lf 59926403915789) (lf 59926403915789)) (node (lf 1794187) (lf 1116987276057837612) (lf 1794187) (lf 1794187)) (node (lf 68727060930661) (lf 1153030368271532102) (lf 68727060930661) (lf 68727060930661)) (node (lf 3244301) (lf 130852890460196) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 286727) (lf 3178785) (lf 120952453726250) (lf 286727)) (node (lf 12953444525) (lf 1026927928699289640) (lf 12953444525) (lf 12953444525)) (node (lf 130856783569094) (lf 1080973872201597000) (lf 130856783569094) (lf 130856783569094)) (node (lf 9298240007368015970476) (lf 16577708126) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 9961593097067773902854) (lf 3375445) (lf 8781650087062056714310) (lf 9961593097067773902854)) (node (lf 4362543157) (lf 963877534721294388) (lf 4362543157) (lf 4362543157)) (node (lf 14430150809) (lf 9298023803242437673012) (lf 14430150809) (lf 14430150809)) (node (lf 8121131109) (lf 999907975236206604) (lf 8121131109) (lf 8121131109))) (node (node (lf 8043618172539944263818) (lf 3383707) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 106115557073053) (lf 1117002671837872200) (lf 106115557073053) (lf 106115557073053)) (node (lf 9298154428528259072156) (lf 107764152565774) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 114852565098911132447113276) (lf 8707556838504631844884) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 8412526040113556504708) (lf 123155772432480) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125908377247941) (lf 1135033563021803622) (lf 125908377247941) (lf 125908377247941)) (node (lf 125909316706469) (lf 135802974158890) (lf 125909316706469) (lf 125909316706469)) (node (lf 70926620958785) (lf 1062934181703188506) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 1597579) (lf 3408175) (lf 1071986461069115434) (lf 1597579)) (node (lf 1974441) (lf 878307491996762156) (lf 1974441) (lf 1974441)) (node (lf 51132995625029) (lf 1117024659453182064) (lf 51132995625029) (lf 51132995625029)) (node (lf 140203907735783) (lf 5368823820) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10182981059645083369476) (lf 3293533) (lf 17180917840) (lf 10182981059645083369476)) (node (lf 16711688377) (lf 878307492936286266) (lf 16711688377) (lf 16711688377)) (node (lf 16711753881) (lf 9372062987713613070400) (lf 16711753881) (lf 16711753881)) (node (lf 16443547861) (lf 15838576652) (lf 16443547861) (lf 16443547861))) (node (node (lf 6375596047) (lf 878296495538143256) (lf 6375596047) (lf 6375596047)) (node (lf 4362592287) (lf 1117009268907638868) (lf 4362592287) (lf 4362592287)) (node (lf 9371954918371161194702) (lf 891811142442729492) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 139104664395965) (lf 7305793440084505690132) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 162730472685604) (lf 756691608145297438) (lf 162730472685604) (lf 162730472685604)) (node (lf 7896134315035445444742) (lf 9150395792063801491480) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 13208400242012120989734) (lf 1112497972765573188) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 141304224751809) (lf 1071946878649974820) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 13221666949) (lf 3391803) (lf 9445795918614033694780) (lf 13221666949)) (node (lf 93091568025198314593337364) (lf 810743599766863918) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 121510330785941) (lf 7379472340983537303592) (lf 121510330785941) (lf 121510330785941)) (node (lf 1657395039200723052) (lf 846766893925957644) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 5838675991) (lf 3195245) (lf 140753327095916) (lf 5838675991)) (node (lf 9224227824150620029082) (lf 1135014320964337722) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 104576584825608357357961242) (lf 9372063014101892137072) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1693423836756623416) (lf 108856349114382) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 158336117375000) (lf 1026927927625547800) (lf 158336117375000) (lf 158336117375000)) (node (lf 17114325167) (lf 1144031962425442390) (lf 17114325167) (lf 17114325167)) (node (lf 8657838161) (lf 891811142845382682) (lf 8657838161) (lf 8657838161)) (node (lf 141304358985951) (lf 1062930883168305172) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 90068884532267570048622602) (lf 963877533244899358) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1695949) (lf 1080956280015552552) (lf 1695949) (lf 1695949)) (node (lf 8255266859) (lf 108863664291910) (lf 8255266859) (lf 8255266859)) (node (lf 3227907) (lf 891802891542118436) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1646725) (lf 3342661) (lf 122058944790596) (lf 1646725)) (node (lf 93696104730989123072213014) (lf 1080971124630487086) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 12618104422856248672326) (lf 9150485875051465343020) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 111830139851395718072385586) (lf 130849266024460) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1253527) (lf 3252619) (lf 1253527) (lf 1253527)) (node (lf 11658900736126696767532) (lf 1080971125838446656) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 1567305453124927572) (lf 120958292295692) (lf 1567305453124927572) (lf 1567305453124927572)) (node (lf 17114816699) (lf 122052099571726) (lf 17114816699) (lf 17114816699))) (node (node (lf 88255274378863047984037892) (lf 94568470110252) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1597507) (lf 1144037459983581280) (lf 1597507) (lf 1597507)) (node (lf 15772442787) (lf 891811143516471332) (lf 15772442787) (lf 15772442787)) (node (lf 70927023841377) (lf 990876586591207450) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 12684992677) (lf 878296496611885096) (lf 12684992677) (lf 12684992677)) (node (lf 15906480325) (lf 1008901984512376878) (lf 15906480325) (lf 15906480325)) (node (lf 13429788193594314408036) (lf 974928) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3162383) (lf 891816085010481194) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227941) (lf 130849266335786) (lf 77978150488493595035746308)) (node (lf 16174669993) (lf 1116985075893731368) (lf 16174669993) (lf 16174669993)) (node (lf 1513271052884099144) (lf 1026937273742819412) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 69826572574827) (lf 15838576691) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1812111379) (lf 3539285) (lf 9445804931310846591046) (lf 1812111379)) (node (lf 4362543145) (lf 1026927929504596020) (lf 4362543145) (lf 4362543145)) (node (lf 16711868617) (lf 9298023806540972556346) (lf 16711868617) (lf 16711868617)) (node (lf 8389566549) (lf 120952453726220) (lf 8389566549) (lf 8389566549))) (node (node (lf 121506572230805) (lf 3506559) (lf 121506572230805) (lf 121506572230805)) (node (lf 139100905971885) (lf 1144024269602144328) (lf 139100905971885) (lf 139100905971885)) (node (lf 69825498701911) (lf 120958292295694) (lf 69825498701911) (lf 69825498701911)) (node (lf 141304224768189) (lf 8117306064141126238228) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 6912548903) (lf 126454307315814) (lf 6912548903) (lf 6912548903)) (node (lf 8412670170696942895236) (lf 1135039056821846128) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 134705543946405) (lf 417834) (lf 134705543946405) (lf 134705543946405)) (node (lf 141304359002361) (lf 8781650062872800903194) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 7158066364012550996100) (lf 3391797) (lf 8707746011679214305340) (lf 7158066364012550996100)) (node (lf 434227) (lf 1008913530458210348) (lf 434227) (lf 434227)) (node (lf 51132995510293) (lf 1144052854287220860) (lf 51132995510293) (lf 51132995510293)) (node (lf 140203773485287) (lf 130849265795084) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 117108525703317) (lf 3318163) (lf 8707863122861712195676) (lf 117108525703317)) (node (lf 1531963) (lf 963872584167505978) (lf 1531963) (lf 1531963)) (node (lf 1117010369560772760) (lf 9372026969911710318676) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 991351) (lf 882786895388639246) (lf 991351) (lf 991351))) (node (node (lf 122056462254230) (lf 837753102903230488) (lf 122056462254230) (lf 122056462254230)) (node (lf 8523341883) (lf 1144030866671910996) (lf 8523341883) (lf 8523341883)) (node (lf 9371954918370892693662) (lf 999897533499818004) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 9445872513900345000124) (lf 107762072190996) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 11342766245) (lf 810734803673841694) (lf 11342766245) (lf 11342766245)) (node (lf 1646665) (lf 774706007795662878) (lf 1646665) (lf 1646665)) (node (lf 1108016365720846502) (lf 1112510067393658948) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 141303956250849) (lf 846766895268331556) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 2617368583) (lf 3178813) (lf 8707755023276515573828) (lf 2617368583)) (node (lf 101716973625493) (lf 864786795295408174) (lf 101716973625493) (lf 101716973625493)) (node (lf 14832803989) (lf 8265006128515753967656) (lf 14832803989) (lf 14832803989)) (node (lf 16175194349) (lf 999889283538255884) (lf 16175194349) (lf 16175194349))) (node (node (lf 14429659287) (lf 3285391) (lf 14429659287) (lf 14429659287)) (node (lf 35738222026805) (lf 900827140743299136) (lf 35738222026805) (lf 35738222026805)) (node (lf 14832853147) (lf 12012601356) (lf 14832853147) (lf 14832853147)) (node (lf 1153058410315284664) (lf 129749620178958) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 6644129827) (lf 1080971123154092056) (lf 6644129827) (lf 6644129827)) (node (lf 4362575929) (lf 1035951068926492768) (lf 4362575929) (lf 4362575929)) (node (lf 17248821471) (lf 10335182874) (lf 17248821471) (lf 17248821471)) (node (lf 141304358756543) (lf 120956211920916) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 33538124898341) (lf 1026927928028200990) (lf 33538124898341) (lf 33538124898341)) (node (lf 1679499) (lf 810742501396086828) (lf 1679499) (lf 1679499)) (node (lf 16040943843) (lf 999907980940656710) (lf 16040943843) (lf 16040943843)) (node (lf 3416479) (lf 999889283538616356) (lf 3416479) (lf 3416479)))) (node (node (node (lf 900812294652477572) (lf 3457353) (lf 129755526299716) (lf 900812294652477572)) (node (lf 1515671) (lf 1135014320159031342) (lf 1515671) (lf 1515671)) (node (lf 14967038163) (lf 9150593961442522431532) (lf 14967038163) (lf 14967038163)) (node (lf 2007251) (lf 12616957964) (lf 2007251) (lf 2007251))) (node (node (lf 1515673) (lf 3449251) (lf 1515673) (lf 1515673)) (node (lf 106115557187757) (lf 1135014321366990912) (lf 106115557187757) (lf 106115557187757)) (node (lf 139103322218709) (lf 417804) (lf 139103322218709) (lf 139103322218709)) (node (lf 70926889607277) (lf 14764703758) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 99517413499043) (lf 98966516621364) (lf 99517413499043) (lf 99517413499043)) (node (lf 811075) (lf 1080989264223535204) (lf 811075) (lf 811075)) (node (lf 59930162520101) (lf 999897534573559844) (lf 59930162520101) (lf 59930162520101)) (node (lf 70927023808577) (lf 7231970438291049119770) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 129754989961380) (lf 878300894658461736) (lf 129754989961380) (lf 129754989961380)) (node (lf 6376005711) (lf 837768497206870068) (lf 6376005711) (lf 6376005711)) (node (lf 139104396091627) (lf 135805524607056) (lf 139104396091627) (lf 139104396091627)) (node (lf 3293455) (lf 1071960072789655594) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 1335429) (lf 3424553) (lf 1062970465587003434) (lf 1335429)) (node (lf 12953428137) (lf 1144006673658003496) (lf 12953428137) (lf 12953428137)) (node (lf 6107603027) (lf 1144031963566293078) (lf 6107603027) (lf 6107603027)) (node (lf 69826572574767) (lf 16577839214) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 14161191059) (lf 3473751) (lf 1071977664975962192) (lf 14161191059)) (node (lf 8120639529) (lf 1080971125033140276) (lf 8120639529) (lf 8120639529)) (node (lf 16711950549) (lf 8855446067257749012544) (lf 16711950549) (lf 16711950549)) (node (lf 7852433461) (lf 130849266335756) (lf 7852433461) (lf 7852433461))) (node (node (lf 120956816408724) (lf 138551552344075) (lf 120956816408724) (lf 120956816408724)) (node (lf 9298023808194401697964) (lf 1008922877850550356) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 105785658228184424664186958) (lf 2023438) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 141304224719085) (lf 891794094777778196) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 15503515811) (lf 136349911810059) (lf 15503515811) (lf 15503515811)) (node (lf 56629748359175) (lf 1144046259834699888) (lf 56629748359175) (lf 56629748359175)) (node (lf 1099004218327990436) (lf 882808893070671932) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 141304358969585) (lf 9445795899922336022554) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 4630618117) (lf 3522869) (lf 108864268189756) (lf 4630618117)) (node (lf 1482931) (lf 1080958477897957420) (lf 1482931) (lf 1482931)) (node (lf 12544200348022960848916) (lf 7379472335485979164702) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 8855513644349823500462) (lf 738675003700232204) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 6641530511650192507012) (lf 3309923) (lf 130856648556636) (lf 6641530511650192507012)) (node (lf 94905178124558541550665754) (lf 1026927929907249210) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6241869907) (lf 8855473106447699329120) (lf 6241869907) (lf 6241869907)) (node (lf 2040055) (lf 1062934181702746126) (lf 2040055) (lf 2040055))) (node (node (lf 999903581552459926) (lf 900827138058944536) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12953575611) (lf 1026938375871692886) (lf 12953575611) (lf 12953575611)) (node (lf 70925010329693) (lf 1062947928283119636) (lf 70925010329693) (lf 70925010329693)) (node (lf 2089087) (lf 891794095449096212) (lf 2089087) (lf 2089087))) (node (node (lf 1515689) (lf 878304192522305566) (lf 1515689) (lf 1515689)) (node (lf 13490512069) (lf 1008893188419354654) (lf 13490512069) (lf 13490512069)) (node (lf 1925227) (lf 13154803780) (lf 1925227) (lf 1925227)) (node (lf 9482770506747171700960) (lf 9445579732637779984420) (lf 9482770506747171700960) (lf 9482770506747171700960)))) (node (node (node (lf 1630343) (lf 3408193) (lf 999906875724660804) (lf 1630343)) (node (lf 134702322458773) (lf 963877534318641198) (lf 134702322458773) (lf 134702322458773)) (node (lf 134705007206597) (lf 6862999537914772619308) (lf 134705007206597) (lf 134705007206597)) (node (lf 1007733) (lf 1153011673150554124) (lf 1007733) (lf 1007733))) (node (node (lf 14429708439) (lf 3457393) (lf 14429708439) (lf 14429708439)) (node (lf 68723570860085) (lf 963877535526600768) (lf 68723570860085) (lf 68723570860085)) (node (lf 14698569883) (lf 98417296834572) (lf 14698569883) (lf 14698569883)) (node (lf 8389615675) (lf 12616957966) (lf 8389615675) (lf 8389615675))) (node (node (lf 1351717) (lf 1135014318682636312) (lf 1351717) (lf 1351717)) (node (lf 12953575613) (lf 1080987063388209219) (lf 12953575613) (lf 12953575613)) (node (lf 6913040483) (lf 1071955127940530202) (lf 6913040483) (lf 6913040483)) (node (lf 9445881521099734106334) (lf 129752305074196) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 59927477723179) (lf 1080971123556745246) (lf 59927477723179) (lf 59927477723179)) (node (lf 1695883) (lf 954857689472204844) (lf 1695883) (lf 1695883)) (node (lf 68727060930667) (lf 13288529990) (lf 68727060930667) (lf 68727060930667)) (node (lf 3547567) (lf 8707854084876131860516) (lf 3547567) (lf 3547567)))) (node (node (node (lf 352267) (lf 3260747) (lf 999907975236288582) (lf 352267)) (node (lf 1466519) (lf 878304193998700596) (lf 1466519) (lf 1466519)) (node (lf 14967038103) (lf 9372026947921477763116) (lf 14967038103) (lf 14967038103)) (node (lf 2056403) (lf 107757508788236) (lf 2056403) (lf 2056403))) (node (node (lf 10404369013426501148682) (lf 3187075) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 103916399665309) (lf 963880284506996808) (lf 103916399665309) (lf 103916399665309)) (node (lf 139103322218653) (lf 130853897093132) (lf 139103322218653) (lf 139103322218653)) (node (lf 70926889492541) (lf 1071978764487606286) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 125906229469349) (lf 105563586388032) (lf 125906229469349) (lf 125906229469349)) (node (lf 1859779) (lf 1135032459752079460) (lf 1859779) (lf 1859779)) (node (lf 59930162274341) (lf 11006828580) (lf 59930162274341) (lf 59930162274341)) (node (lf 70926889590897) (lf 882790194729222170) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 61026049777679) (lf 900827139132686376) (lf 61026049777679) (lf 61026049777679)) (node (lf 7449731143) (lf 954865386053599290) (lf 7449731143) (lf 7449731143)) (node (lf 132507057823949) (lf 14764703795) (lf 132507057823949) (lf 132507057823949)) (node (lf 3277077) (lf 999906875724562474) (lf 3277077) (lf 3277077)))))) (node (node (node (node (node (lf 286725) (lf 3195163) (lf 999907975236206634) (lf 286725)) (node (lf 16040583343) (lf 1008898684836642856) (lf 16040583343) (lf 16040583343)) (node (lf 14966972615) (lf 1144016570403504186) (lf 14966972615) (lf 14966972615)) (node (lf 9298240007368016167116) (lf 1153042462899437660) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1206988890263601156) (lf 3260753) (lf 120959567364166) (lf 1206988890263601156)) (node (lf 2023575) (lf 954862086377865268) (lf 2023575) (lf 2023575)) (node (lf 15101255893) (lf 9297996781644673400884) (lf 15101255893) (lf 15101255893)) (node (lf 9224480056518695862450) (lf 1071964470836232204) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 120407194820755) (lf 3441021) (lf 120407194820755) (lf 120407194820755)) (node (lf 106115557138605) (lf 1035937878545055816) (lf 106115557138605) (lf 106115557138605)) (node (lf 8265136760400524181660) (lf 98417296834574) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 114852675792889672658419772) (lf 7231817312605183361044) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 8412526040113757855906) (lf 116561320050772) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 11953940559313576148996) (lf 1117019160754192486) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 13134604257418382180388) (lf 108856349188138) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 70926889394241) (lf 990876586591518746) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 1597575) (lf 3309867) (lf 15838576682) (lf 1597575)) (node (lf 1974445) (lf 837764098019508268) (lf 1974445) (lf 1974445)) (node (lf 14430134419) (lf 1144037461124431968) (lf 14430134419) (lf 14430134419)) (node (lf 110621361578709332567638062) (lf 103358119657484) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 46732801155093) (lf 3178845) (lf 1153043558988234832) (lf 46732801155093)) (node (lf 16711622837) (lf 1144013270727770164) (lf 16711622837) (lf 16711622837)) (node (lf 16711950537) (lf 9298239982621621616704) (lf 16711950537) (lf 16711950537)) (node (lf 16980549861) (lf 1071977664975962124) (lf 16980549861) (lf 16980549861))) (node (node (lf 2080595983) (lf 756688309610414104) (lf 2080595983) (lf 2080595983)) (node (lf 1564735) (lf 1080980468130512980) (lf 1564735) (lf 1564735)) (node (lf 140202833862815) (lf 806234503185203220) (lf 140202833862815) (lf 140202833862815)) (node (lf 141304224522429) (lf 7231970434992514236436) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1384489) (lf 138551552606332) (lf 1384489) (lf 1384489)) (node (lf 98531217821735768159698950) (lf 1144052853146370172) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 61029808136231) (lf 12616958003) (lf 61029808136231) (lf 61029808136231)) (node (lf 141304358772929) (lf 990882084149346340) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 1351813) (lf 3506487) (lf 129754989428796) (lf 1351813)) (node (lf 33538930286629) (lf 1135014320024813612) (lf 33538930286629) (lf 33538930286629)) (node (lf 14295916741) (lf 8855446048566051340318) (lf 14295916741) (lf 14295916741)) (node (lf 62129856946257) (lf 1071941381091704844) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 7822230220957885309060) (lf 3424615) (lf 8781713150650979549278) (lf 7822230220957885309060)) (node (lf 138001528610971) (lf 1116994971498381370) (lf 138001528610971) (lf 138001528610971)) (node (lf 6376087579) (lf 9372063005305799114848) (lf 6376087579) (lf 6376087579)) (node (lf 1693423836756623476) (lf 999889283538255886) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 158333969612824) (lf 1008889888743620632) (lf 158333969612824) (lf 158333969612824)) (node (lf 12819325087) (lf 1117010368419266646) (lf 12819325087) (lf 12819325087)) (node (lf 70925010313297) (lf 84665818234906) (lf 70925010313297) (lf 70925010313297)) (node (lf 115457138711704186634616894) (lf 990873288056635412) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 58827831894059) (lf 954849991749959710) (lf 58827831894059) (lf 58827831894059)) (node (lf 876623) (lf 900812294920405032) (lf 876623) (lf 876623)) (node (lf 8255299691) (lf 1071964475467087940) (lf 8255299691) (lf 8255299691)) (node (lf 9482761497348356702400) (lf 107763145932836) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 11342651527) (lf 3195205) (lf 120959433146436) (lf 11342651527)) (node (lf 9002857884217955877012) (lf 1035923581135798318) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1761367) (lf 9297996777246626889772) (lf 1761367) (lf 1761367)) (node (lf 1007667) (lf 120952453414924) (lf 1007667) (lf 1007667))) (node (node (lf 1261038683667218452) (lf 3473779) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 68723570810925) (lf 1035933476740448320) (lf 68723570810925) (lf 68723570810925)) (node (lf 68725718605909) (lf 103366105989132) (lf 68725718605909) (lf 68725718605909)) (node (lf 16980598971) (lf 1071964470836232206) (lf 16980598971) (lf 16980598971))) (node (node (lf 55528894308389) (lf 107212988186654) (lf 55528894308389) (lf 55528894308389)) (node (lf 17248559293) (lf 1135030260728823904) (lf 17248559293) (lf 17248559293)) (node (lf 15772459235) (lf 882803944261713956) (lf 15772459235) (lf 15772459235)) (node (lf 2105473) (lf 90170288537626) (lf 2105473) (lf 2105473))) (node (node (lf 59927477723149) (lf 1144001176099864606) (lf 59927477723149) (lf 59927477723149)) (node (lf 1925259) (lf 1135001674567352364) (lf 1925259) (lf 1925259)) (node (lf 62129722662957) (lf 135804450734160) (lf 62129722662957) (lf 62129722662957)) (node (lf 3260685) (lf 140748495257636) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 548871) (lf 3211553) (lf 122052099571754) (lf 548871)) (node (lf 1433773) (lf 1035920282600914984) (lf 1433773) (lf 1433773)) (node (lf 62128917192777) (lf 1117002669220626504) (lf 62128917192777) (lf 62128917192777)) (node (lf 9298226494919463764140) (lf 1062971569863491678) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 9961593105863866925062) (lf 3391829) (lf 129755660517446) (lf 9961593105863866925062)) (node (lf 3825639465) (lf 1008905281906409524) (lf 3825639465) (lf 3825639465)) (node (lf 15101255881) (lf 8855446060660679245876) (lf 15101255881) (lf 15101255881)) (node (lf 8121131093) (lf 13288128524) (lf 8121131093) (lf 8121131093))) (node (node (lf 8043618171440365453450) (lf 3408255) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 139101174472877) (lf 1135017066589290568) (lf 139101174472877) (lf 139101174472877)) (node (lf 9298167940976408625308) (lf 108863664209934) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 114852675792886373586534460) (lf 6936714443421567451156) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 8412526040113757855876) (lf 123158389817440) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 8412670172896167502018) (lf 1144040762276560998) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 134706081079493) (lf 120958292295722) (lf 134706081079493) (lf 134706081079493)) (node (lf 70926084087873) (lf 1071941381092147226) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 1335443) (lf 3440943) (lf 7305793462074738245692) (lf 1335443)) (node (lf 1974465) (lf 900827139401121836) (lf 1974465) (lf 1974465)) (node (lf 51132995624981) (lf 1135039057962696816) (lf 51132995624981) (lf 51132995624981)) (node (lf 132507192058031) (lf 120952453185548) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10182981059645284720644) (lf 3342685) (lf 1071986461069115472) (lf 10182981059645284720644)) (node (lf 16711622825) (lf 900827140340645946) (lf 16711622825) (lf 16711622825)) (node (lf 1117015867253227720) (lf 9372081002112122585152) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 16443547829) (lf 15972810764) (lf 16443547829) (lf 16443547829))) (node (node (lf 52228882915343) (lf 783709907374686232) (lf 52228882915343) (lf 52228882915343)) (node (lf 8523358271) (lf 1135023663659057236) (lf 8523358271) (lf 8523358271)) (node (lf 8265145767599913156766) (lf 98416223453204) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 139104127525053) (lf 882786896194338836) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1333096278779019300) (lf 774706006654812190) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 8486430125394151096454) (lf 9298023787849274884120) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407143526599) (lf 107764152664132) (lf 131407143526599) (lf 131407143526599)) (node (lf 141304224686305) (lf 1153011673150603300) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 13221798021) (lf 3440955) (lf 891820483728162884) (lf 13221798021)) (node (lf 93091568007182266614972436) (lf 878300895061114926) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 117112149942421) (lf 8264916056523206393896) (lf 117112149942421) (lf 117112149942421)) (node (lf 1657395039200723024) (lf 882795691481792524) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 5838725143) (lf 3244397) (lf 140753461313646) (lf 5838725143)) (node (lf 1126003273486450842) (lf 1144016569262653498) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 14967087323) (lf 9372081028500401651824) (lf 14967087323) (lf 14967087323)) (node (lf 17249018101) (lf 5369053198) (lf 17249018101) (lf 17249018101))) (node (node (lf 1335331) (lf 1035911486507892760) (lf 1335331) (lf 1335331)) (node (lf 17114325151) (lf 1144031966183538774) (lf 17114325151) (lf 17114325151)) (node (lf 12987084341976450695248) (lf 990890334647713818) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 141304358985919) (lf 1071938082557263892) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 90068884532266470469812234) (lf 1008893187278503966) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1679555) (lf 1116985077034582056) (lf 1679555) (lf 1679555)) (node (lf 16040960235) (lf 108859637760070) (lf 16040960235) (lf 16040960235)) (node (lf 3252619) (lf 108862657576996) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1384601) (lf 3162439) (lf 8707863109667572662340) (lf 1384601)) (node (lf 1515699) (lf 1116988374428614702) (lf 1515699) (lf 1515699)) (node (lf 12618104422856248672278) (lf 8855392013067104190508) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2023669) (lf 882808885621522444) (lf 2023669) (lf 2023669))) (node (node (lf 12416393365) (lf 3375481) (lf 12416393365) (lf 12416393365)) (node (lf 11658900734477227950124) (lf 1116998270033264704) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 1567320846489067610) (lf 135804450734092) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 16846250171) (lf 655374) (lf 16846250171) (lf 16846250171))) (node (node (lf 88255274414891845003001860) (lf 107213927710764) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 565315) (lf 1144037463741677664) (lf 565315) (lf 565315)) (node (lf 8634112179769926238370) (lf 135800692539428) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 70927023841345) (lf 999883785980166170) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 15906218149) (lf 783718703467708456) (lf 15906218149) (lf 15906218149)) (node (lf 15906611405) (lf 1035923582276649006) (lf 15906611405) (lf 15906611405)) (node (lf 13429734148749317144620) (lf 2023504) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3211535) (lf 990895278289027114) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1106053) (lf 3309861) (lf 140746078945322) (lf 1106053)) (node (lf 1581231) (lf 1116999921246863400) (lf 1581231) (lf 1581231)) (node (lf 1513271053890756686) (lf 1117009266290393172) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 62129856929839) (lf 15838666860) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 5570207763) (lf 3359063) (lf 999920069864292432) (lf 5570207763)) (node (lf 4362543129) (lf 1035926879670681652) (lf 4362543129) (lf 4362543129)) (node (lf 14430052505) (lf 8855446063959214129210) (lf 14430052505) (lf 14430052505)) (node (lf 8389566517) (lf 122052099571724) (lf 8389566517) (lf 8389566517))) (node (node (lf 121508719730843) (lf 3309953) (lf 121508719730843) (lf 121508719730843)) (node (lf 139100905971869) (lf 963886877818667092) (lf 139100905971869) (lf 139100905971869)) (node (lf 53332690001951) (lf 122057803939854) (lf 53332690001951) (lf 53332690001951)) (node (lf 139105067180253) (lf 90169885884436) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 6912598055) (lf 126456924700774) (lf 6912598055) (lf 6912598055)) (node (lf 8412670172895966150788) (lf 1135039060579942512) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1099008066820260036) (lf 974890) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 141304359002353) (lf 129752707727386) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 1089541) (lf 3424565) (lf 8781532987974186729532) (lf 1089541)) (node (lf 483379) (lf 1026915282369413164) (lf 483379) (lf 483379)) (node (lf 64327672045589) (lf 6346436652957855711262) (lf 64327672045589) (lf 64327672045589)) (node (lf 140203773452463) (lf 81369229328396) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 99516071190661) (lf 3342687) (lf 8781650099156684619868) (lf 99516071190661)) (node (lf 33539064422427) (lf 1008908580441292858) (lf 33539064422427) (lf 33539064422427)) (node (lf 1117015867118911640) (lf 8855446079352376918102) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 1040503) (lf 9932275726) (lf 1040503) (lf 1040503))) (node (node (lf 999903581552459926) (lf 878304192119652376) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4228243487) (lf 1008923973604081750) (lf 4228243487) (lf 4228243487)) (node (lf 9371950412022486253726) (lf 9932529684) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 9445872513899808129212) (lf 8707745989688981749780) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1384615) (lf 878300893987373086) (lf 1384615) (lf 1384615)) (node (lf 44535120453701) (lf 810734804814692382) (lf 44535120453701) (lf 44535120453701)) (node (lf 1108012517094375590) (lf 999906881429028932) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 141303956250817) (lf 8117414159328276348964) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 4764852231) (lf 3309885) (lf 8781541999571487998020) (lf 4764852231)) (node (lf 103915996881045) (lf 878307492130979886) (lf 103915996881045) (lf 103915996881045)) (node (lf 16443416773) (lf 9298023796645367906344) (lf 16443416773) (lf 16443416773)) (node (lf 17248952559) (lf 11006148620) (lf 17248952559) (lf 17248952559))) (node (node (lf 10671546515) (lf 3309935) (lf 10671546515) (lf 10671546515)) (node (lf 35738222026797) (lf 954868683447631936) (lf 35738222026797) (lf 35738222026797)) (node (lf 14967070931) (lf 98416222961676) (lf 14967070931) (lf 14967070931)) (node (lf 2056315) (lf 130849266024462) (lf 2056315) (lf 2056315))) (node (node (lf 11208532131) (lf 1116976279800709144) (lf 11208532131) (lf 11208532131)) (node (lf 8657575997) (lf 1035951072684589152) (lf 8657575997) (lf 8657575997)) (node (lf 17248821469) (lf 12013748250) (lf 17248821469) (lf 17248821469)) (node (lf 140204578824415) (lf 8707854076080038838292) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 24741897609229) (lf 1035914785042776094) (lf 24741897609229) (lf 24741897609229)) (node (lf 1695939) (lf 837764099160358956) (lf 1695939) (lf 1695939)) (node (lf 16846282987) (lf 1112511167039520838) (lf 16846282987) (lf 16846282987)) (node (lf 3449251) (lf 11006509092) (lf 3449251) (lf 3449251)))) (node (node (node (lf 106507) (lf 3490121) (lf 130855037943876) (lf 106507)) (node (lf 2023609) (lf 1144009972192886830) (lf 2023609) (lf 2023609)) (node (lf 14430134471) (lf 9371954890327439704108) (lf 14430134471) (lf 14430134471)) (node (lf 2007219) (lf 1071960072789655564) (lf 2007219) (lf 2007219))) (node (node (lf 1269787) (lf 3473785) (lf 1269787) (lf 1269787)) (node (lf 106115557187741) (lf 1144019867797536832) (lf 106115557187741) (lf 106115557187741)) (node (lf 123709890928797) (lf 1466380) (lf 123709890928797) (lf 123709890928797)) (node (lf 68727732019293) (lf 1062970465587003406) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 125906229436579) (lf 107214464581684) (lf 125906229436579) (lf 125906229436579)) (node (lf 1614019) (lf 1080989267981631588) (lf 1614019) (lf 1614019)) (node (lf 55531981545509) (lf 1112511164757819428) (lf 55531981545509) (lf 55531981545509)) (node (lf 70927023743073) (lf 103364428267546) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 1433647) (lf 837761898996252712) (lf 1433647) (lf 1433647)) (node (lf 7449747535) (lf 864790094971142196) (lf 7449747535) (lf 7449747535)) (node (lf 139104127639781) (lf 130853897093200) (lf 139104127639781) (lf 139104127639781)) (node (lf 3326223) (lf 891820483057057834) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 1597573) (lf 3457321) (lf 1071977664975962154) (lf 1597573)) (node (lf 1417385) (lf 1144021519011135528) (lf 1417385) (lf 1417385)) (node (lf 6107619411) (lf 1026943870812586080) (lf 6107619411) (lf 6107619411)) (node (lf 62129856700463) (lf 17181892736) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 10403111059) (lf 3490135) (lf 1153042459476590672) (lf 10403111059)) (node (lf 8120639513) (lf 1116991672963498036) (lf 8120639513) (lf 8120639513)) (node (lf 15101239449) (lf 9150593972437638709312) (lf 15101239449) (lf 15101239449)) (node (lf 16980582645) (lf 140746078945292) (lf 16980582645) (lf 16980582645))) (node (node (lf 120958896808090) (lf 85772108652568) (lf 120958896808090) (lf 120958896808090)) (node (lf 9298023808194401697948) (lf 1026937272601968724) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 105784551419033653416149022) (lf 135805524606990) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 141304224719069) (lf 81369229508628) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 11745419399) (lf 136349911965816) (lf 11745419399) (lf 11745419399)) (node (lf 56630687948871) (lf 1135043454868357240) (lf 56630687948871) (lf 56630687948871)) (node (lf 9003074083391570215076) (lf 1112496872717058108) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 141304358969569) (lf 846766893926006820) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 2483200005) (lf 3359031) (lf 12617121852) (lf 2483200005)) (node (lf 1532083) (lf 1080971124496269356) (lf 1532083) (lf 1532083)) (node (lf 12544308438262509879316) (lf 8412490003615593103390) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 9372026984762365821102) (lf 84665214124044) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 7822122132367603810436) (lf 3391845) (lf 140752253354076) (lf 7822122132367603810436)) (node (lf 94905178124557991190806554) (lf 1035930178205564986) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 8255152219) (lf 9150666047623862812768) (lf 8255152219) (lf 8255152219)) (node (lf 2089207) (lf 1153006175592333326) (lf 2089207) (lf 2089207))) (node (node (lf 4362330137) (lf 954846693215076376) (lf 4362330137) (lf 4362330137)) (node (lf 12953575599) (lf 1035945575126450262) (lf 12953575599) (lf 12953575599)) (node (lf 6510338141) (lf 1112518860265586708) (lf 6510338141) (lf 6510338141)) (node (lf 70927023726687) (lf 8191246162823429537812) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 32438747504683) (lf 864777999202385950) (lf 32438747504683) (lf 32438747504683)) (node (lf 13490512069) (lf 1144001177240715294) (lf 13490512069) (lf 13490512069)) (node (lf 7449976939) (lf 13154312260) (lf 7449976939) (lf 7449976939)) (node (lf 9482770506747171700928) (lf 7305793448880598712356) (lf 9482770506747171700928) (lf 9482770506747171700928)))) (node (node (node (lf 13355901063) (lf 3440961) (lf 13153992772) (lf 13355901063)) (node (lf 6936804533563976614036) (lf 1008901983371526190) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 121510330671253) (lf 7084360466799689891884) (lf 121510330671253) (lf 121510330671253)) (node (lf 958563) (lf 103358119886860) (lf 958563) (lf 958563))) (node (node (lf 14429642887) (lf 3482023) (lf 14429642887) (lf 14429642887)) (node (lf 68723570860077) (lf 1008911878976176192) (lf 68723570860077) (lf 68723570860077)) (node (lf 16846119067) (lf 135800692178956) (lf 16846119067) (lf 16846119067)) (node (lf 8523833403) (lf 1153024867290284046) (lf 8523833403) (lf 8523833403))) (node (node (lf 55528894275619) (lf 1143997877564981272) (lf 55528894275619) (lf 55528894275619)) (node (lf 141300197744829) (lf 1080987068958376032) (lf 141300197744829) (lf 141300197744829)) (node (lf 7181475939) (lf 90163376373796) (lf 7181475939) (lf 7181475939)) (node (lf 9445881521099734106302) (lf 130851816718356) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 59926403964941) (lf 1116979578335592478) (lf 59926403964941) (lf 59926403964941)) (node (lf 1794243) (lf 963864888726962220) (lf 1794243) (lf 1794243)) (node (lf 62129722712109) (lf 16577511494) (lf 62129722712109) (lf 62129722712109)) (node (lf 3383707) (lf 8781641061171104284708) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1269899) (lf 3342667) (lf 13288210502) (lf 1269899)) (node (lf 1564839) (lf 864790093830291508) (lf 1564839) (lf 1564839)) (node (lf 14430036119) (lf 9372062976718496792620) (lf 14430036119) (lf 14430036119)) (node (lf 2056371) (lf 990899676335603724) (lf 2056371) (lf 2056371))) (node (node (lf 10404369013426299748362) (lf 3219847) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 139100906021045) (lf 1008916277022687304) (lf 139100906021045) (lf 139100906021045)) (node (lf 139103053717709) (lf 135805658841100) (lf 139103053717709) (lf 139103053717709)) (node (lf 70926889361469) (lf 15838576654) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 99517413499013) (lf 107215269888064) (lf 99517413499013) (lf 99517413499013)) (node (lf 1613893) (lf 1135032463510175844) (lf 1613893) (lf 1613893)) (node (lf 64328208785445) (lf 16577232932) (lf 64328208785445) (lf 64328208785445)) (node (lf 70926889590881) (lf 8191237158922709663770) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 61027123585039) (lf 954855489308098600) (lf 61027123585039) (lf 61027123585039)) (node (lf 5302181903) (lf 1026922980091658298) (lf 5302181903) (lf 5302181903)) (node (lf 132507057823917) (lf 14765416540) (lf 132507057823917) (lf 132507057823917)) (node (lf 3375385) (lf 13153894442) (lf 3375385) (lf 3375385)))))))
set_option maxRecDepth 524288 in
private def p38591 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a1c3af862d0add2ac635d86bd0ce21a7c58b8aa30f061db454d8aa706861d7c3b086130c5a144454b90e7032a434444ec89d1507237c46444b191962a4c01683d500320e5c5478a870d7a0f942588a8305620e0436a869f15461414511c4e920cd285635e86a122ee09cc36a48cb8d7a1a9415386d48573008400c916b0056091400c86bd05721b54350818b0d461a7c34486770ce227cc147823514061aec03f8f0b15fe28545978b1f0f061db40b38b2716660d0c168875f1562184c31682dd1646092c0ca88cb107928564f98a030d7a0ae436a86890d421a7c351802b048a00640c58aff1e160f541f28505005a0e5c338828f08ce00a450a8b7d0f061db45ba8b8106861d8406880c312963c541128a22942b0f541f2850508ce1af40b3917b142a12b4587876d16260d0c8b04a1582ce0a3c12280290032030c50a8f15846a1aec06680a7049e3c54419853d0fbe45fa57fc3d5005a00641cb824500522c6c5a8816722f62bfc25680c321f6251a785c02d07aa00641cb824500523c2c58d8b5102ce45ec57f84ad018644ec87dc0a71e2d3c2e785802d07aa00641cb878721f62df40b38145227612b4587917b87023f1a8b7c90510013c2e1ea83e50a0a00b400c8397048a00a456b8adf15c62bcc0b384e91f860e0456984ad018644ec0538f14857327cc1228a0308ce1af41f283dd00fe00a400c827104ea0ab436882b122de129c25080c305722b5c56f8939014e3c2c57b917915ae2b7c1f283d50a0a2bcc2748f549e17119c1f283dd0e7a14542968f588573119c016802907ca10a400c8245018609d4138826f0d7645ec06681451636106c34e80a7057219ec7858ab70dce450c5b3876f16d93c2e34e828f046a1aec03f82d5049a3adc78588330fbe225c8738511025e04f44e742b9851e08d403f82d10d0e2adc2ad82d5049a3c947858833057223863ef88e10cd945fe44b90e6a2fb44c43ff517b87ca0f7403f913b128e1dec4af91798dc645568aa8760a2ef15942db517590ba45ce4828834a2e309d4138807f026545a6376876095171f7c41f826c94071af4010801915161b5415891690d7a2a2c36a82b1055a45c424a8a02a2e31af454586d522df0ac48b3c021003201d240ec8f5103945360a18922a27b243446150fb965e1e1c56b4b1795461e1c53f4a8b804200643528b1721f62a2a58bc01900422c5c87dc495093201d250aca1512b52cde01580210ebe1d84319862d08fa453258bc02b0d4a0064350818b0d461a7c4f983e507aa2c5c59d8b4902ce45b459b8505142b13a47ed4a0395b6250c0a28b3693e7285435e916d140e27cc4fc913d0d3e1b541588145124d27fe13690fb0ffd27ce8b68a0722ce284435e807f0056008415686d50ce219dc34486a10d3e1a8c3528a0b143227fc4f9876d046a28741a187610ebe0b4428886330c5a27dc50781a50dba1ae42ae8289019211f4501841b2202439a8b6c021003245aa8b3c0210032459c503916b895645a62538074a2cf1af43c7878313f2286415691658d3e1b5246ec8df11b9458e1a186e322c303443b0515f8622047a8aec67f0511232e86887dd1195456e59b8b5507362bfa068c3e507ba01fc016802b0042006429780d1026545663578264a2af1afc1a687610ec619fc1028288a2ab04cc29751538dc61cc40f88734a2a32bbc3c78b60a29f0384144514d834a0a228a5c07f0052006406180bf023e0c4c18482309e870e6c7a151498fb6200a8a3c529027945165b083e507ba2bbc88a87870d7e451286fc23f21bd45165cf86e30eba1d7c1a7852ea28708fc35f86ed0d0d288e511816502c22a4a511ca3702ce288a8a0cae302ca28aa89fc23d04c1099611e8264a27b28644fc8787140d44ee4a3895b0f0e24e289cc021003244de0788074a26b0cc40df86dd057708dc15d50df8dda437a899c165035544c64868896a25f1b8c3af512d82ae06923fec8d50ff944ae26a810aa25308fc16586790511097e11e825e8e771cec3388736a24f08fc37382ce98a70a641498c52a24b08fc16451238d521ce22d0c6c1033a15ac2da459b8b3619cc2d051219946330c3c58cc699973294665876f1999447e3568596a23b1e9c1a18760a2371d4c3e2511986d20d84144511788f60eb2467c8cf10d323b443444738d7611ca1d7c379075d44565d18b610ef62bba889c9131063237c4185111833616e2068c0d301a214bc1f28034a21f15942da41cb80fa072a411c8fd10451f3e04187e50f9e21a41c3510d85420daa885c7e722132354455482786de15f402183868fa71f4c4134817916a205a883c4d70d0d209647f8824a1df43bc412510589b60fa2875c03b21d6020e03b8082811f01e4047510388de4406336889921ff2414471486f91fa21ba87ec26d106643ee486883ea1f3208c47e87e0a1ef015c04750e5869e1b8c87250f58fc21fb647e87eca1e723f440250f1900e43be47f87eea1db234c45a87e8a1d705b440ac7e511da2052874c4e90d2a1c2245cc8bb1171439e20d846ea1cb1afc29387990ec1438e2058640a1c31b040cd8288a1bf0d2416850dd86921bb416650db8d7e18dc86cc1a10b75435e24280d5096d4356146823502d20b841254cb98d721aec65c4c8186520cac64050d3851a0b541ad50d18aba16a2363c6b50d8d2eb614682971759) (ReplayFast.packedGroup 6 0x1414283807f1aa63c5408d4497805600643c6849714561aac3538729031607d278ac31106323c526a9c0d10d8a2d8425983d507ca1414283807f0236354c169831122f645e48c3c78d12722bdc5019185828226fa8c1d14911f1099e11e8266a303249c498893522ff0b6c54f4b6181a211542298b60a2f71dcc3ba8adea2c308d4149869122c145e65cf8a06962f01fc11f8b16a2db1b8c399516383621b2c89cc81f11be23da7dac23d0542098a24bd139092d2d861f283d500fe2d8408d850b1f6a458c3c49139133208944b6516b925608944a9516380fe046c4c651398f121dcc3c68af714562bac37186010e653ed603f83d507ca046c285802b0032074c7da823d04ce098c0c482a1131a1e243b9878d15ee2bac37185fb0e653ed603f83d507ca046c285898d03a600ac00c818500fe449c08d87890ee61e3489c91631f6a25f28b1c6e3154e45ac54f4fb580fe449c08d873322c605842a68fb522d70b6c4bc516395362a9c32a86bf06861d7a89cc07f023625a25b0caff0a0225a45b09139131945861268835228b1f5447886caa2731e344be9115861e25b287dc30b062a3c56515878d14652d865b0830b131a1e344be4b6185a62d825cfca9f151d2d8654f897495ff0b4c1f283d50a1612c418682b916560c2457f4b2b940e1dfc50c4aff953e2b1e547877f15452a7e14e86b5046a1a440b08a418d96092c4f9d17311e112c624b8b670f022b7a24bc77f0f1a2bca15cca330efe2912068c07f005600644f982b909622a7c11a828f092e138c87d80d116562d8457f84550a02114408d8b9f05a61a5c3c38aef061a0bdc5208185158e058436e824b106e1f5c483870d0bb217ac2cd8b7895ff2d844ab83e507aa01fc01480190186141408d831115fd2cae4ab8a9f046a01fc01480190aa213f427b8135173e2cac06189df0d2e029c08d80cb05a60934543cf151069034687d807f2272125c88a82b909622a7c5cf869713e60a3c11a83e507aa00ac00c82d3150e29040c28161049620cc41d87df0fb6225c449914516c214143b68787091a2e8c577834301a215147f0514589c601fc2a8849f0952124c09a8b2b16162d144ef86bb0836033c238843b076e3f5a543d0fb06020c3415c9115173e12c44f983d5005a0064577831d0f0e1e145b08b91093e12a45958b0b07222a1c2ff81ed0b35445615c849721f601fc27e8b61228a0c4457791150286277c8abc0d3069e04ca8a2c07f21f644e6078811a82730d040994135826a0a0409c4497857201fc6d28497227143ee15c899e94df1afc8b14497892e27cc15c84b1153e01fc01580290032126c2518b61017a047c537830d148206140b0854b1fb529be251895709362bfc5b0449793e60ae42588a9f051e01fc014801922ae45845cf90fb01860314254811f0622125c8a88b90892f2a7c1478b2b0d3a43ec052823500fe00a400c80c5023e0b4c12688330fbe20ac8b08b9f06222bbc18c8a41060a2b1c19480c3092e12a48a28613222a45ac5c381950c6629bc0df8202a2d701fc0148019018603142548497023e0c448a2862d2229458654f8b2b0d3a08d403f80290032267c08e811f014a030c16984a9092e09345b08b45107613a420d87db112610fa8abc2b9227243ea8aac149228f1f8c89dc8ff101d43ee03f8da5823a267a591c6a70bf6165c558c67b0e612a1e54f802b00322de40c5816722f5280e1a78a8689630ae403f899f1562047455882b9133e2c8c58584b100fe046c6a98317061212a42a88b9f15de255c3b78ba3140601fc1a7813895630ae44cf8b23161612c459589f3014a02cc4ab829b1b4a138c08c8ab1091e13f45a28b9f0836033434a843f111e3c563ea880101cd2ac65b08aff16c20a841b583411561369615c899f016636944ab4f0b8d561cd26d2c07f023e0c5c1848b9f15de1dbc3c38ba316c215642938a029b271f744304b23857212c41da91391646267c6a9c3e507aa01fc08e811b062e1412591c2b91646255c07683b522720a9403f8d53173e267c08e811b0612154418982fd15de04d45208ac70ede277c5d1915714de06fc76981271ee1354e11e86ab04c60c5c4cf4b2380320ed401080e300e92c5e19e82c896271ac418584f50e6912c6258849f0936459a587c34f140704fc4ef44b185722d842588b45091a255c5018aff828a2bba501c2b909622d14246895714062e445b0856f173e1db45d18343150e2ac60a089de950f01fc06e91468adf0a84358823d005600642b744b18572280c5c88b61047a0f941ee807f08ce12c414186790d7e0b442968ba3222a2b1c3b68515173e364c6a9830b056e3692501cb610d6208f43c1877722a22e7c5d182a106161b8c13184550e6912c615c822f096115be185826104c6115439d85fb0c020622258c46716c21ac411e83dd005a00845779115228a1e1c3168633173e2e1c1d98a6f0dc612c42b789570172128c1318b0b062a0bfc1cd8a41158e06fc804456f828a2d82258c46707ca0f7403f827104ea455215cc02100320ae425084a500e90ae646582b91406119c35e89f307ca0f7403f916d151e12c435086d504e209d41568a7f162e1dec8bc8aa68963232c5478a8708ce00b401483e508521af41f3802b152612c42568931019a2ac436a826f04e20ab453f8b170f1e1dec54d8aa70dc6)) (q (ReplayFast.packedGroup 6 0x26148738988928701fc08e830b12e124fe1a8878b107e24d609f895292471b8c35f911d0ec20c9c1a4834f069a20fc49a892312721e2c4a9493593f21e2c508492381960a7c49186a70e621814118492f92fa0c5c53f49238d6a24bc3c58aab14aa248c571492f8d6a2b0c5358b75124708dc0c9868d1e2920fe4df878b13b520be2fd873a8faf1b8c8c887d7105e1a24346868f107e1cc42fd8ae313a6232609f894a907f464427a8ad7127e04fc4e3482f8fae464441784fd123e258c09f897c905f1f5c8c8883f105e249a41fc6e30d7e23244d6875d0a4a0d341a483270fae464435a829d126a1b2c47787df107e253c491892f1286064c067826c929f1b8c35f875d0a4a46445b0894e935b1d6c2ac494f853a0d3419391910d6a1b2c47787df107e09b40c98a55027e26ca49ac2371556253c49a48c98fae464437186bf233e1d7c3b086130c5a18cc288852511920a7c5b0882f149a08dc555894f827e26e2417c9f9027e26b23ebd1910c8a1b8c37986bf0d6a0d0c88e8219233e1d7c28885510a4a184c31688c9053e2d844a789e313d627dc4f78a0f037e08dc198819704da210c3eb882f0405278e35f911d0a4a08641a1919f0a221d7c31688c916c20a7c3098a4d046608d48a782a113c5293635a89cb14ce2afc0c983311e29272e35a81950d9623bc3ef883f112e230c13685a90cd211bc55a83331395278e35a8a4d14f6064c19882371e29275e48688ee929f1a2434686910e6a1cc418585fb1525232635a8927124624bc49a8943053a064c1988237019e09b441f88470fbe1f6c477889f0d961984237466b8d7e048406886b515ce0d0c8a5919f0aa2464488e87630cfa184c8b382190c5a2324345866b124e248c497894f126a0a740c98331046e1b2c47787df107e230c13685ad0192033c1cc8485128519ae35a866b135a26cc4eb89b913c6064c19882370fbe2b2c46180c916c216b41cc84848cd71ad40658b4913ee294455f89e303260cdc3ef8acb118619ac2d44b4981960a7c35a823706662b2c4f78a0f032e3c52565c29f0d6a278c3ef883f04da06540c98a6693c70a7c4adc6b51aa5232635a8a1912b62d248a08acb13c62e2c14e8237066609b441f88450fbe1f6447788c92325459e06891a30242008400c9167032601d48b1849b0d1e4682573c0d115ce46a68d487810efa2baa8d4cb950f162bca573c121044e2b9c4ad8af3027e46444f15141832206540c98b8b14e6443e316834d04112b9e06887810d1627e414e86b50d9623dc3ec881f0d7e458c0d98191032a4504573862d221d458e14e86b522c5469e89c81b0a34b237c40f4a4594561e04522514b81a2452c8b351a394321df450851a1965e1df45935167842e08bc39b514b824203440fb916700fe126c117914b023a46728c8c07f0a4e04d28a7c6bf005200843af8761166e4644293914ea33f01fc11f86ed05a146764d2877d13314456551877d153525c64ba829f0d6a08d4348897112f2258c0c9833101963c56136883f0fbe354e47786ca96c3033406589ca8e6f29ac3be8a728ab71a44365412181a22d842ad812114661cdc25882251aa51cde5198a970dc6088c56f878b16b6180439b8f1513192a5e5b38b6d0ee245ec88a8b5a8243156c5b080d10f121dfc54b89eb024245e24f5ca1913d6284488ac30f05eb180439d4121952e0d0c068877f0ab62d8435a807f053a04845228d5312b608645398193169244548ce87ff0fbe20fc1368331159608fc17a82c8a33b01fc07380a5023a269288ac07f046608d411b8ac715960c1c1644b49819a032c5a48a0313c5048654b80d10f12156c5b0807f222a28f4187918f0242266288aca970dc6156c5b080d10d8a467425986a9222a1cd28ceca970dc6156c5b080d1004200648cf919d091201d28cfc3430d7e08f41508b36a33b01fc01480190186445439d81210c0225b288acf1522292a5e068878d0ee61e242ad8b61096228ac5758af70c021b8c39b831912f9156e0688a9722f6156c8cdcaf70f1a2db22adc0d1152e12c45b086e30ab6281c56f9195151e1aac39a83171319466642f919791ea23ca8cac2e1153d156e06884b103a601fc3c4878d15d627e42ad8a7f153e0b4c16d91271555156e14e86e30d7e1ad41f283dd047a1aac39885d90bf64504571868d0d9623c43ea88bf0b06156c2ae868715ce18b43af875d069e11d42974a9781a22a5c8ca4b67a32e2db43b48b66a32f1dfc3b98ba6a32b08bc6a951918056008431686330349354e6a98b5b0efe2e526a9c77d0f122d9a54bc0d116c2354c169831106160be48c89195152e2a7c53d5195931a1dcc4d44a978d7e0d0c371875f118f2a7c309829d0d6a2a3c3c48a9b0c5a18cc54b8a4d032a06fc1988203105620bc3ef87d711de231c8c9c6cb0cbe16a28c8c0d116c2354c8c6c31112d1354e0e98d530f121dfc3b9918d232226a41a189a50d7e1cec37186550ebd464603f811ea31f00a400c86e30e6a1aa435580c2a31b0f9c1ea8b99172a1cec371860b230f1a9c39a4d5380fe047c4c64b6181a21b141f283d5005200645b085070966354c08c80c3230e0a841b58343231a2db43b8822f16b546363c48773231708bc5cc5187a2f6461c8bd894715be2db45019189827e273a8bcc7890ee62e641128a489aa703445b083d507ca) (q (ReplayFast.packedGroup 6 0xf5403f84fd023e1cc44a1c3190c1524be33585250a4e00841ee83af00fe2c2c5c38b4513be0e6c7c281271dd119ae37186bf07ce0f7433544978ef21e2c06887d517450486068892f02421f5424b493f8d7a459241ac2350d2220d2497c22d01a1231e23d852e918746244a3483d888a1a1a41ac6b505262902417c34d0c660664104481f8cfa1cd23eac6bd0dab0abc8b2466b8ec2200c2b7c34d0c79125e24b8b5b17221e345754497a2a2125c3c48ade8ab70d0c1b544978f161e345ad446d81e2030a15cc6bd055e1b52130c6bd0da9048611480d181a21ad4090846d057209843c6855b107a27e4371829d0ade19ac53f86910d9623c43ea883512fa1a443c6807f224e2aac11b89f9053a046c08f80a5092e0584127466b87ca0f5411e86ab054a098c39a80b30172141a2b7c2b901a2156c130878d13f21e24575892f05a62a7c1138a2a8ab7034413087730f120ae423681210556156c5088b990d7e0d0c371919f0ebe0dac56182d3061e0c2c4638a3c8ab703441308773057211b4090856f0ab620fc05989a88ab71dcc50e855b154e0b4c187866a8fb31ad434790e70d961cde4eb88968adf0aac1a1856f06220daa2b7c2ab07ca0f5435f8a6f06861b8c2468a030ebe1cdc28386550e61156e03f91270ee61e24015801905560dac1a1833f143a2e645538acf22f229dc11282db02c206fc0c28f9e84c30ae4236812101a2281c3ec881f16da1dc45ad88c308da034409082b9140e1f6440f8b6d0ee22d6c15583e507aa00ac00c823d0d5620fc2b7830b01660984283855b105e0622461ca07151e230c58b8225156e45fc51948c385a60c3c54f8a32903f0aac1a1836b05a60c3c1858b9f14651f66068846d140e0a7415c81210d6a20f456f86bf0dc61e2c5ad893f11861b2c47b87d9103e06ac4a18a8f232a089c519494382ba0f941ea823d0d560a944a18261016602e487d850702ca1cc42fd8b5091870a7435a865f0d121a34347869116a22c6c54785fb091a128c11e82a50172250c398815d088a06ac34388190aca1f7c5aa915b118616aa4a1c6ab04c924fe0c8819503262d548878a5e9263033c873483da2f6466a2adc1d322f22a5a15cc0d108da0ae4258c98d0efe269215cc55b01a211b42588b2b00fe047c1698309061a2b1c54f82b88e6f1afc1f283dd0ce219dc3b08b370a5d156e068846d09622d9c1a1812105562bfc1b5446d8242034403f849f08da03c408e84fd0e6e156c8d4883d043624c48b1819314aa1e0453949318d161a3c597473780fe1cdc08d483d94321e044fc4737907a1a4449891a32352085c8b181930e6d24c641e82d3045e089c522831d12621dd43c08ba7126b0d248cf4931953e27e241ecaa3222a1e041178a7e849b106c8a2823500fe20d4447824d087e0b4c271811e8fbb1f7441e492b846a0932401c6bf0dc61d7231bc905111d11b64b48121092612a424f80d10d6a0a7431b89851302262434786cb11de1f7c44b841b0d6a11b41cd89950d82200c4b180cf21ce144428d89a90dc61d7488e862d124f25f43c58998900701fc09a80d30a4e04cc4d483410eea25f2236c07f08e211b40678511026a258a31bc0d1134a1e044be822f2339156e03f83090235048606886370242156c5d387810efa462c57b47dba306039a335ca9f1491156e06881210ee21dd43b48b95045e2bca090c6370242034401480190cd6248c2ad895f0ee2254c3ed80bd0ade02fa3edc83f1262249c3ed82d3061e24aa3edcb17230245aa2adc0d1053e19ac09080290032156c49187db014a02f405f80e706160a84243836b06822d823edc1210cd6034414f855b124601fc41f87db01ce0324065813912c51f6e090866b01a2248c31b87db22e20d041b582d3061e46344a189748fb70f941ee8975014e261427a84870a6e15622adc0d1053e1ad440187db11f2156c34786ca8ab719ac31b80d10ab62ccc3b8822f164d248e27e8922907f08f418582a10d56098a2adc0d10cd618dc09084f51246156c3b889a88ab713d449189a909ea248c243855b107d248e03f915e8ab715bc40187db11f20a7c35a855b12e920fe40187db11f21ffc3ef8897053e1ad403f8b410d960334330846f0a22146c09a89da8faf1b048bb466b8c6e048406886b50cd61f5c052891f090e116441f878b0eea0a645cc895f169a033407388030fb623e4365868d16462e0241fcaf7107e24e248fc07f0052006405f80c3062e047a41fc29f0d6a01fc2438adb019a039c3ff88030fbe1f6c44b88f90d96198423785110a3604d44df47d78cd601fc08e897d00fe04743ba89a88cd701fc2a884fd026a25f43ba895f027e279a31bc12101a21afc33586e30fae18dc2a884fd2322447441f897d0f1624d231bc0d1024219ac3eb807f1246149c49f863713f2463408f89688c6f0344090866b0fae248c29385110a4a24fc31b894f123e463a4a7c07f023a25f248fc92f05a600a400c8245153e02f418c8a2a8c6f1b8c48f8b61129e18dc3548b130e6a26d41698311061e250a48fc07f12e2047c48f497185a60c2c187893112572a7c495494f804200640658637093601d24a1ca9f12d918de37186bf06861d7c309919f053a00a400c894f06220c2c05f8975128608d43488637139626524a7c6e30d6a01fc08f87350d121b2c47787df112e) (ReplayFast.packedGroup 6 0x241445f484d920a2132266c90d099920ae486882a8ac722d42b148b1916a245a42bc8b510ad1f3647687cc90e723b4439484591fa21123e4c8fd0f91229647e88b08cdb23ac33648a391d219b243ec8e50cd921ee473866c8ac722f42b144cd9146133243cc8a509990f2e43e83ca908f21ec1e5484590f20f2a136c84704d9210e422826c8f97210c13640158f9600523e8c7d100291f363e680148f931f2400a4d5380fe04d265cc3ff00f243da629c0490725279e1bb89e693c70ce44f1424d8d8209325d6c6bf225d14d61bb8534974f1afc88e4ba380fe44aa5cfc29d18a52e663609110821b01fc086410980fe0422087c07f021d044603f811087670de41d943ab86f20eaa3aec6bf0eb92e5614c8bac85a308fc16842cf847e0b3a3b2c6bf0ec91d7e35f875e821701fc085442986f610a21c8c37707211d8e35f87628147090c0514263847a098a2dbc6c10b6d2e4636090d88b771b042dd45b38d8216ca5c5c69b21a916d636085b48b731b042dc43b186f20ec21d6c37907590e3e1bb838e872f0ddc1cb439586ee0e521c9c3770725056e120815a890b1b0c2424a0386ee280a5c3c7a90fa903463b380d096db1ad465c4b6788120fa2595c4d31655299e1f58a66918f101c4634b618de6142246bc8b511ad021e03b85c303be021a5adc73f0c4d2d5602483eb06ee11441e18390969b012c0c44b49807a07942be87ce968b016402d828896830edc01e841511061f8c0404b378e0613ba420c5550f89063e136866d21fe21020c3c18f003a061a599c6a70e712cbe15082ab01792cae268868695472a8c1fd83fd214921261368863109129de3e18a770f89201e47f8806964f244458dd1970d8d22a689d88a88fc723fc3f14b1386f60fa2587d0310df640e2585c23f21b923565708af90ee62bc2455c8ab11aa21aa375c6eb0ec12bfe7ae843520e90b3611f834705992bde33d85d70b6e190a579c54b09dd2bbe11f82cc95d711542824ae7848a030a56fc4210d0d238e471866c95b700940c44ad7804a0612569c4ed159f297c44148cd919a23fc44147f991fe1fe2565d08b08063ba2563c7e710220532561c0ad0ff723b43fd4805900a23f4432489b91ea226a165c23f05952afe0a3880511fa203252ac75114a92ade445881390b2204a55ac3e91557175c2ea8686954f0ddc02483c307252a8e54d9083080241f254dc3f707ea4232447d16f111d2a5e2678a5122da14ca547c03107d129fe3ad853294f71d4431f4a778d3e1ce2539c6e7059529be1be86868a7b14f42774a6b84aa030a3f5c8590fd5299e2288506902323544084a5f91fe22a252ac5550a65294626787510aa614ca526c07f013644aa524c3c7140d291636186bf0a6d290636186bf0a59254e4fc809512a5202e46a880a947b115408c85089467195c31f4a2b809201d238ac7150e421a1a50ec05d077e0eba503ca070105286622c80be94231c0c0f385f121da0212507c243048200d2503d0ed0be1234e45a88d30be1248e01e8922940701341f5845f072127e603b8039010127de0ca90d0810f00e404390ed0bdd18c645a88d28a6b013c1ca45318a6a0f64298462b8c6218ac1f449ef8d7e0d248b447618d7e1d824f5c6e70e65279e02483c30729278e36c86b70ed618743a249df847a02cc152826293af01fc164c23f0591272e0a890ea90ff21fc1e549c790ce220a4dfc03d010626d620989b38fd6216444542c9868e0b224d6c9ad136512c6258899e935b26bc0df89b89217275c48549a991fe2332090c767024126568ba892a91e7217c35a868b11ea23cc364493980fe0d0406e8132918724e44618ade927326548a68938932b05148c249898d460ae209cc3e500fe0f74299852d08fa04e215ec2370579261613a8271026525c6486890a92bf131c09780fa92af247c041486791fe219a4a9c0fb125f43cc3f0492381020e1448fc7eb10b221b23f8c87311da1fc244bc8b111fa2202430c86110c6242241bc8f5106d212e053892a8fbf243442546cd8d6a1b3236ac0cf0fb119ae2ae8580824303441168120892f01fc17f9126849b066c2db41218242125c3358aeb049a127424f8b9112a61dd45cc90e5027e276a126c4970242093427e8998849b01fc36a811d0daa125c090866b15d60294593807f023e247c18b84ab09262a6c5c88b41051a1a7435a824c8dab125c4cc466b9246266224bc0d10452125c09080d107aa00b401480190faa2bbc35a877115ee1afc37190e5137e1b5433986890d521aac3538ad714fe0e5c57182930d9623bc3ef8897125e1d84335827f0b6e0e644988adb091e124c569893901860e044a7c0a71e6924c6067841b08e124be288852512622b6a36ac6e30d7e1f5457783e707aa24bc4a787610cd609e413f895f0da9253e35a807f0aa21cd4169897d023a0c5c052916114fd251e4f9892a925f126c254892f0aa2247c4a7492f893600b401483e5091e10a437186bf07ce0f543b0866b04f21a1c2b286d5928e13f44be4497824203443c584970d7e1b8c36a892f093612a44ab8971161e1d824b8c07f0aa2247c6d249478dc625c4398492f8d7e1b54497819b128d25c68a9860a92bf0f7401680210aca45dc34384770759251e49786e30d7e0f7401680212322277c4a383ad092604fc4ab49478b6e45dc339899f07ce)))) (q (q (ReplayFast.packedGroup 6 0x44be205912ea5031304276527f8fc6077c04251b58c22182c37291b49fe707947f9517780ee075c0a89176a4fb1f343f2527b9106104a93cc5d30ba211742258686a4ef1fdc4455275908a220200ac095002949ce2a484129397075c4e552718e4614128fcc59323f149be2c981ef072e4544305526d82a205b2439c873110949ae4d98080a4d32b3c27952679366020a932c4c1108d498e201812d01212ad61bc8ab4a4c31fb4927525f804601d292ec4db0275496e2e7863ea4b31fdc43f524b8d5e492a8d5d1ab0a3d2bbe3738aeea4af038c061525589b2135c9125253808615f41c452518b862112927c05707fe0232926c47f0759492e0c0913ea493170c423524788b2445a922c51f08ce0eb255ac4091569490e2e181caa39b043c8e6810aa48301741bc83c111cd48fe37d854b09e548f614986c8a47707ec65c5239903a06c291bc47b0b6a0eca91ac095239548ce37683490ebd48c61da88e6a45f0d1c087517f808245fa916c8a50a3d48ae45e8706a45304b429f91e6a44f137c26e9224a29f17548a752258b12163c343522394be452a910d14b23be1fdc457521fa1b243bc65c5117877a0e4200ac07b06e2015c0938015222d48760ce856b02b5486e022845f152e02fc06286af01de44fa90cc5510a09481e024837707da314c1c8858922a2481c8a7521781ea03b414452158fc627e2909c129120548462008844a41f0a94131520d87022b92905c02f0126062c12280a8889b11348db5209899e1544283514b8a7e452a903c4df07d1481608a809b021d480e1f4810f0dde0b2a900c1f517b547fe0bb8034a3fb04a42638902a39704a426380fa94d7155c28240f381e629aa265c3ed2395132626484cb087e47ee44988a2a3f307bc0c351f787da43da8fac95f022147ce02683ed08b20e428f8d03918a544ae2608127225603ea8f7ca8b103206c28f6caab21fd47ae8778090a38b0de48e251e9825a05228f3d1df0292479640887f2a26f011489b4a51822a29428f1c047037201d28f0c0610511477e201812d0119477604d91db808a115407880bea3b311d421451d780ae0ffc8eac12721eb023487a8080a3a7024c08851d183f60242230c3ef0e52118428651cf8b9e43fe03f90fea39b0d1c45d51cb8b26457a8e4c593152d471e8dc8080a38b173c5b351c3923e36928e0c7fd0fcd057e0af80aca37f119c21584b4a37b100c097809082e705cc01a51bb810646e648f8386a36f174c8dac5d10d0d46ce358913ea36306140c4859104c546be1d281f70b4618f28d6c1d721b317240a890d8a357211c45951a986ee0fb41f44a19809a28628c0c3ed2301464e2019192969b00bc0c440c7969a098a060c0c7003603028cfc3ef0b22162c8cf438b87da16242c7838b165614342fb83e8a347137434351a187de181c589c7290e2e2cac5898686a33f2cac28585070e2e20f28cec3451175457e2e781ef22bd466e21a8904a32704bc046519187260e441f485890b1e108c26c8686a31f43d465c518d8fc6020a8c5c3ef23131c8c30349238fd21f843e987ed12454616006808ea3070fb41df91818b26314a8bfc435070945ee3f791798fc602128bbc7c922eb1f840415171809e164c1cb516fa1ea020a3b2c3490dda1d928b5c583118221ea8b4c3cd07b6182a8b3d0f90395459622c8396a2c3173c8afc6550c15456e40583caa2a3174c2e8914f888e115c343514d898203fa8a5c4bb09d921b643691458fd602028a0c7e1010143de024845921ed44ee3f18080a23b1aa439a510fa21e4472897c7510a5944ae40587f30119447604a80faa22f1fbc04651158d5a1192888c6ad0b3d17862f084f0a21f20146d2510582a2072a87fc40b220943ee3568598a1ef0f0c1c850e780ba00d286ec48d0759231645f88c4a1b307ec0e550d78c8614c42d190d588ce0e9a869c1570069113e2278686a1a300e4041508d879213ba81cc58d0b2a1a1a6d2c43507112d2687984c101f6004c4224af789822a8e04a80fe9537026c0854a9787d6013422f839694ff10241d64a7391ba210a0afc15f0f91294604d80be93ef0004047495f8dda0d241654953825e23ac498c00b011906de0db81bd0511248e047800d0395245e2058a96921b19e457b490580ee248a481c07b12a51f3e01e87ce91ff1b0c86b48fd86de2d2247ac40b14fd23b635d893091d701ec4af48e98d7227da473c407222d072603e81c8839f01f40e748e58d7243422d5c6b90b5516b635c85ac8b531ae42d4438586de0e120e8c07d03a1073603e81cc87130dbc1c4438386de0e0a1c3c36f070d0afe11b82be88df1aec23748e38d76439a364c6b50d911b2e35a86ca88e31aec23847478d6e1d1a3a4c6b70e911d0e35b87428e8b1adc3a243a786e20e9a07cc07b01f103fe03d80fe81fb01ec07e43a186e20e821d2c371074903ee03d80fa812301e4048424b846a092a127c235049d022e03c808a811b01e404643a386e20e8a46fc32921a5020603b8080810b01dc04248bb847e29ca448caa307e62a6a431c40b14a1214e43188529043218c410487d91ea21f23e5c8f50f95216647a88908fef21643fb484791fe211a00ac8ff002921e645d8878913f22ec44f48939176224a43bc8bb10ed230646f88c09053237c414487591be21d245fc90511c522f64828902916b) (ReplayFast.packedGroup 6 0x165a722c119018138fe34786c898d713d4354873098cf149c1a7876297b340e4027839697ab2f5c5ea82d517b131960f7929698c7318c81381e71fe1318e0ef81db208d317e62f8e3f03ba391262fc1db03ce3dca62ecc5d18d6318c16a8c6698bb317463282dd18bd317616c82e318b94c0e6f783b71bbd4bde05c92f6a60300f404152ff87f2023a97ec7270a114bee440841492a743cc3f6840312a546f63f18883082946363299296983f46f460f87ef000a46328e3c03d238d036606c8034a5f3202c3f38082a5ef1ac413252f59e960edc7a052f39cae15f4756466792e21adc19c92b50cce2a2a978c3f901214bbe1fc8414a5db271c20a52eb80820e12974c69124794b7e3ee8908a587465c46d49018fbe240293dc03d12af255c1c2522d87e61052900c6c10d7e18e2878c04b01791f3e1b787ce983f46f4475d0f111d5177e5a28074875312141d484b688f711ec7e383eb1fae3f6c2a485df183e220c9004c1f88f648b47e345df88f63f1c1f58fdb1fae15242ef8fe1183e0fb47f18e5707a60f441e686450c96191c7f38fe50ea214cc31f812503ee3eac76481df07f245ec04852758b7e0fdc42252318bba21126bec4190bde0ed42b8839494671d445194c1f88f63f1c1f68fe31cae307c6be8882983f307c91885551fcd48c629c847b1f8e0fb47f18fd70c9648069008416a45b0fb47f18e571afb1f8c9618084983f3f8429c85df88f63f1c1f58fdb09763f5c72b83ed1fc60fd42ef84ef183e1f8403b87e31106105c2ee8845001e1fb48ef8ec8983f01dc0408085001217a42f19275082d177e03b88a7115e44243f588870102021420b80090bbe211223dc47b1fad143e17782ed051a093a281c1250a5d13ee26080fa89f327e4264d10b09d911ee1e884c90a7215242a1854d1fb63f847f38e5709f213ec1fb83f31fca11ec7e744fb80ee2d0427f44f987de3f8c27c850307a60f441e68d7f1af619143238fe510c61d4489780dd0f8618fc10291188993132478b920109f63f6c2878fcf147b4b3c1db89179106219c8bf450f89923c5c27d8fdb0a1e3f8402e84c91e2e0f3c72b836f2462466a27dd20109923c5c1e68d7f1af60fbc27c84fb0a063f8c72b89f90fc6220c209841725620ed4322864b0c8e3f3c7f38fe500ba0eb41d7847f0b6244643e387c30da61d4c14444c9879a13241da83b71f9e490402e8fe1075a0fd423389171fb613e408a8e571ece4b142a184c7025248b43f04917922e13241db8fcf24823f8429d84bb076a01741e683ad08ce0fd4459851f025a3b22264d2e5147a1322524c4c109dd13265248fe1183e02941b78d7d1af249cc20a8fdb07de046408a8fe31cae3ee47b38077120a4b140f387eb0f9e1a642b985db099221fa524ca491fb60fbc7f18e5725be150c93d450f8976152421a84ed115e1fac28752e780ba0eb260fcc1f25bb0edc27f52db89760fd4423524980fa492260fc4f91fb629269398a3d9106245e3f1850fa58a395a27fd2411f9d13e61f783eb1fae3f8c72b8fc709f23f9c32592e725ca3f5c1f78fe309f23f9c32583eb1f8e395c01e83b71f9e49047f08541082e4b7444144f99fae0f4427c83f507ee0fcc7f08fe51f9e154c23d44f987de0fac2cd8fc71fc63f5c1e884f9076a0edc7e785572482307c7f08727147a3c5c2878543110613fa27cc3eb1f8e395c01e83ef0b363f8c7eb92db09f21c9c7dc81e7010629243f186450c8e220c7f284ff122e150c7f049179cae0fac7e3803d07de3f8c3938fb903ce020c3f087ed0e3e13e41e983cd122e1d44092863f03ee024476452db87de4b6c7f152e7a5862922972d2011fad4b6e7eb83eb1f8e395c01e92db25c71f943f1886911060e14209842b0a721422900c3f91d91307e72b83eb1f8e3ee47f181e71fae307c7e783b724014b8602b83a4983f395c7dc83eb1f8e00f47f181e701061f8c441859b1fae0f3c02e88e71fc20fd42a184ff8826105c60f85e50702309427f8c128a1f1f8c72b92c321a1142628483d10a1d4b7e01e92dd8fc64b6e961808288f711ec89752c98fc61fb49648080a5b3442427952d78e7e148296ac057074522ae45584f0a5a70e1445584eca5a326cc20b52cf876e49ca966c88108254b2e3f487f501064b26000808c96c3170c0e74a49807a020c3f188830fca21a41e8838508321054215853916c22922963c9c707094b1601e80808bc30dbc01e843501021f843f287e7108a21a488485e107114b0e0ef8faaa5830f0403a849907594afe0408e56950f2a1c12752bd832a06ba95dc8cb0309184634686c68c1318241e98610a57314945d352b789b6043295ac3390e894ace00b802503194ac61db8412a55f0ddc1f583e8a55b1b8c3cc8730a5571a4436552a98dbe0af2953c30906d54a9636c8744a5471a5414b82e310954a863cb834d0c662eb294fc62d0ec54a7618b89dea5371a3c3ba9284a5331aac4ef42cd82020b3294bc5cf0c194a5637187608a7b12ec29e5293899e102c1f4529180760794041528f80020202871c75121c5206e426881aa47348e4483528da4d649ca938c55724e1054e0a981970395231646288e8a517469441c522fa45e2a6a45ac1ab116a160a944c3e30c1522d645a881aa50f179c1c352858d9246641ad52838aa644ba231c44508a646da227c463089d)) (q (ReplayFast.packedGroup 6 0x155c575432797020844571832f0de603443b3807f0d8a1b243e088fb0aae364c1ad82d327a5084610b8a6317021bcc1f383d507ba07dc19c821116ea18fc303861d13c6244c418832701a208741b38a37162e17a455d81bf20590c9e0688a0b0326080c1b38b17157606fc73c421186721b64068876700fe1eec3db8b5116f21a2c1158a0b053a1b2447789710e8e144428c851513a62cec1a080dd027903461f3801900420f74014832701a204845be882f17021dbc3b4876d15c62de45a882110552232c25584a7093a12445318a9304c2252c5818b1f01862cec1d68673014e09345b886430c463d0a417c32701a208a449a882f064e04845be80d115c61e143c08b7516f2232c110831c905f0c9c0908b7d01a20f9c1ea8e5d15763b7c5c08f7915c61e143c08b7516f220bc4658a630442183c7cf4f79864e04845be80d107ce0f541158b750c0e1df47f988cb16f13b7e193812116fa03443b5876f16ea08ac5714e5d82422df449a8b1717021dbc5714e49a6fa2aea24bd2e915250c9e1938a3700fe39740f684971dbe3de409389d31322354c08f811b04464ee42a880b315c62d44464c1451295125e1938a371cba07b403f84971c922aec9c29125059e275c57182710ce2274c131899101662322724c327146e39740f7902b00fe0adc7248f9d0b86088c57182d90be63afe87680849cbb0c9c51b8e5d05a607d47de8ae327922a4c9c68b7927122aec16c8b7d0c023afc1078a62a71301fc9c44ebf85a60c9c51b938b14160a742ec902b07ce0f5403f8b750c0e4ecc3668abb11ee0adc46e938f1d7d3ef61938e79844628da72ec327146e39741118ae29cbb3974194832f27a139768158327146e39745498991062639e47de803b02a2205291ec7e901053fa687c92429cbb0a341ad885f103a0c9c51b821f041e282c53181930361125e01580191526062c9e4821d15c50c9e81581d307ce0f5403f8e5d0c1e3fa453181bf1576125c89386e705a22a4c16982f904e20c9c571893f051a2de4826c35b0d2248f27f4ce5d07aa0f9c0e9821b0c1539760e9802b00323fa472e818d03124f7c75981db209a264410982fd14c606fc55d53df805600640e9818d03124f7c5be8497157606fc1098a62a7bf17a41168b749fd3075c0ec8eb29cbb3fa47d781df1cb94f2616a93c8a50b0a54348878b25094f7634586c8a7b7064c0d553d98d2e24aa9ebc31909fa4f5603f93d3823e26429e8cabb126a2e029e7c69104954f3615093cb8d5644fa9e4c2e315764ecc5be4ff38422298c58b8abb043a3e7e549802b003228dc0c681bf05b63e7c7f98e5e9d83077c76053c7837206229bec07f26f94f1636e82bca7870d343b153c18ede4efe36c8746868b0d1416853bd868a18fa8a9c69f22a548f68cc923ca77707b40c653b9805600649dbc18d043e062a9dac1c50f914ece03f8303224d4ec64b88744a75f1b2438488bd11e147ae20291eb21b14d962029364a75b271c20b4815810620540b853ab8e2e4d229d4c07f026a0f941ee89390f661e6c29653a78ae210ac1c453a5a42a220a9d1c28504114e861f283d500fe046c08f80bb0a094e7e36f874698cb1954632539d85461abc0be8264a45b48b49cdc9b301094e662b891c6a72f1b7c28c8746a72b014c02a87caa7270d041b548c39aa6230a9c8c2a704c54e3e0fd864ca71b0a9c352913ea35f0ffc8d74927924e267a9c5c3e707aa0a8c0bc81f5227e088435786ab0c0d4e2689282cf04e219c489f53878d6202ec7da538585e62c5a9c1c6590e4a18329c0c8cd0be14dfe113863ea6fb0d14892537b8e5e18329bcc539082d4dde0ef8082a6eb001407d5359a6b2147a9b9c7f7116d4dc60238251037606129b3c71f26cd4dbe3968686a6db11fc2d88288a6d71a1c555837d25254da62a48416a6cf1c4c343425f854a097a9b2c7f5011d2b3e56784eea6c70f8401a536180a604ac046535f8d4a277a81ad0011d0a076c81a4adb802e2b6a3fac7f511ae189a9aec05d075d4d6e2b285b2a6b322dc3fb808ca6af075c8d690f921a14d56260812701f94d4e3e981cea6a30adc07f408b824e052c407880d100e1fb4048808b078a002c07d534f84ae06129a6c1b502ae06129a5d10b01094d262c8858b0d0d4d1e96889f8a68b14ec9a1c3f5082d4a261e89288a68301241ca533f8526093a199c2370666212299ec1950aba16aa99dc3f70c8e105a547c07f09be0b14547533987fe140a8b5c3f70829171e2df85c722d546be02b87ed10de46bc04753378312061c0ac82590d0d4cd629f84bb166d4b5646685eea48b12ec45287ed0a7e477c09680512489140e43787ed00ae4b5404684670a05054e0a988e4a6670fbc1f185f50a194cc687e92a2a65f13bc8a288aea65b0de41de88e6a65724bc040527186f2239a264c4c901091986267844387de49c221ec4430cc210f2994c0cf11c5478627486950885017e02f91e0a64f00e404089b324594c9647d86caa64742a4990c3b7211d4c7e47f84ae803b00bc00e80c2a63b06ac98dd1390d952b1e56392c4a633106c21f531786824c4298ac887082526d64da808096cf0de45b353138aba063a988c2ab06d54c3e1c09074951f2a3c087530d93e6093a985c3eb00920e5a984c3ff25a94c1e1fc841282d700340b5530583c2020a7b9c72f0e5a) (q (ReplayFast.packedGroup 6 0x4b12497c5390a150bbe6af841484670fbc9bd40c7818e061a0e4c03d0392074c0b7919d247a369c49787d30466386c6ca85c922e108ce1f785cf1aaa376403f84d516cd07260b783ef1b4e24bc1198237233a350c0e482ef1c36173c32a840918ca458490087290e2e162c59591c500fe351c16781db144d0bbe01e8237047236540ed85c9010643e40e741c9807a08dc11c82351b0e076c04187e90fa6215c0e481fb1c36319437982ee9abf271c1c34d4382de46741f78da7125e00f411b82391af235ac6a18d5f00fe13540ed91c50106386c3f485c926a535e601e81e11af2020c2b88d950fd245848d651c383f604b48f551ad8fa646b470d4d79807a07846bc8082a2e308dc11c81db039d37f608a91dc925f08ec11b8127258a24bc07c416f82de37f2704c72f1f3d35e63f4881721a52b0e25d851e8c430244310852082df05bc5614d378fc222942904ac3958634da473c61d0a41225e25d853b0c2e18849a288970a4105be6f488e71c36101401e8079047208d48ce80f1258a15248b887e90fce1f8c8e19137102e442444191e3034e104c6ec8d79248205bc70483812295479e357859691cf467403c88e722e30dbc028917091cf37a41fc91e71bb24b141bc840911ce1f849228e08a43303c48f151e7a33a470e1da92c50fc6220c57183c11b9546761b7807900ae45c611d8239007a49f4962456f8ade18e28b2c047278d455e1e09136958700f411d823513f210d4561512780964d3a88bc03d238627e286ac547082d434e11c8235007605c2561cac30fc943461b78904a05b15242764a4d822a29327f9c3bf18a5245e48b92729f7b133c90c4f9f89aa045c2864f9d897613e27bcc5a321aa14ba48fc91f21a13d0e90b80749dbf4e6c9b444119106104276dc5db108939e68cb884e9cbb101c1f44e49876e209a71fc0b10069354e1fa853b08252c0e1fa8b02973f12ec2774b8187d229be1bd8a6e96fb0f142094b7987ee191c20a43fb86e212ec1fd884496eb149c3b04b71809a45925a8c4ed07ea442498a4b3b8806491258fc3ed22e12c6e02491169607150c2094aeb825a100c29f84bb26b12b8e1fc9272957712ec9084641825a479a181c303233918ee32083db0c7527ce9e789f325d12a4e1bc806121a5298e2ce83ed0b3128de23e852e94171d8c4f783430641274e36e870893231a4c36e85e50e0d04e634981389297145c99448c98d6202e490748c3832e186c472449785ca17ac38343278d1a084614e86c8827b0b9c0b4824a827317ac36e82df0e0d034603f80d10ece08445be813905a6449c55d813d146e0b5c16d8ae3152626443d68327270e4a645bc8911163e252c8cb829f1c7d04f609c82d304222df40688767027a2b8c3d68b79064e24448cb882f14164e2c24b482f853a1b32193c07f04222df409c82d3224e20bc55d413d84222df409c82d300fe449c55d82d51526264494c894b027a05145a8413d84222df49eb8990827308445be80d10ece04e45718327027a2e0449a879515762de4461829910be465c366413d84222df4193813d15760c144c8413d82722b8c19780d1064e1d9c03f88c30dbe216c3ef897125524e7c3a285110c262324531812913a60d2c9d1813c91931b7c068876702722b8c19783271186216c4b887450fbe0aec42f919704222df430e81bf16ea28dc3d48221062a2de45498b9f0d221b22193c13915c60c9c42d897110be465c03f821116fa449c55d832901a21d9c9ea855716a223245c0879516f20a6436648f388aa098a464c0d10ece4e7c28885191aa6274a09cc21116fa03443d9879b16a22e044648abb066a23cc41793a90272243c4e9884d0a324aa40938eda91e70d9c06848c980fe0be489348c384222df4068876711be2a4c18b8990864f01fc1088b7d224e2aec068876706520d6c461829505320a5c5058b7912962e1c193482f84222df406887670f661e6c9d48b511702274c19a9396842303443b38211105e2b8c3d08b790d1623cc46489d79636241a479c6f3042203444178ae30f4e24d455d82d305ba2a4c9d0899091930844068882f15c61e845bc868b0f4a2dd449a8abb0dba1d9c03f87090e0e138c2f48991146e0c3408f482f905e2d44464882f16a2084403f814322ae274a417c211126a2aec19482d901a21d9c3cf8b71118623cc5bc432796ea2d442568b03081e40fa108c21115c60c9c531882f05a60b64724482f84222b8c4178295052e275c505482f905e2e041088ae3065e03442aa8b711aa6274c461885b12e24f0428d8b3b090e124458f929b16f1230e0688b710ece0d6a193cb8104222b8c19780d10ece0c9c4618aeb16e20d6c068876710be216c8cb897113c62dd43da93dd16f12dc614c829716f212ac4a548c385ca230c51b4aeb96a20c9c1088ae3028a275e037894a91870b4c171938b152520be06882110de61f045a88b8115c60cbc3b3882f163e275c1ad81431185275e5c0821115c60cbc36c80d10ece216c42e8971117a4f04874851911870b4c16c89d313ae2aea417c3e507ba122c252882e864f08441f283dd064e1a2c34a8b79163e122c252849d105f14b44614327941626441088ae3052a0c9c5bc8b81065e1bcc068876700fe20bc169835b10b625c44f193c116ea14443da813516a214644e9482f87ca0f5403f811f0236) (ReplayFast.packedGroup 6 0x515ca2f83f90bb63f9c42285570e4e12e44ab549f807a23f4041927b1d923f5c3f1842b28be0fe44418fe7137e49cc29c92fd1fb5527611e82410309526e092924ea92b077c7699495202152660dc93992551525e1038288a92b00f404091c70fc6179c44192eea9272b8c4d9c9b32589524665c861b22e1054e1ff805722e24c2491d936123be054aa47c127290150c611e9430a91b4dac4ab548b8a921c0c9d954898aaa44baa43c04b04ae4aa4893802f02b2447c062548583da045c5a68ba2a90725c43a35481856e2d8400880f8a8ff0d9c118547d86ae0bc2a17c64b285d51ee6f58ddb876e376a270c4e107d151e625c8110a8ef077c81454758de60c72a39c195263b0a7498e547188062112a37c8cb031551b60f68230a8d714e446354698d5e483aa33c05d0761518e7818eef1dba3b4ca3185c328b9519637d85eca8c7192c781546183be3c7aa2fc64b28ad517637e8a06a55307b495451bb8ae246eaa2dc3b71f9d516635e86bf0f89515e1fc9266a8ab077c0f28faa923f3adc48f8ef4a8a7237443d536d88121f1c3e186d30ea6017c1d6936d075d514639387c2a89f16fc32385f0a89b16fc32385eea8971014963c1fb1247248c04151a3a34604428c2c3f901061fa43f087d30fda46149215007a58e1052289c03d00ee0dbc1fc8083137e499c3e787e90fc21f942ed87d30fda21a442280911972023c0928513250e218c8034ec183ca3b0276dc07707f23b6c9775257840e1d4c31d483d88a620f2579c6fb15e5472e8e5812924ad255e01e85050856255aa24c6b70d7218929fac4d5022e142a2b1c25727e905560aa8562a5db191c1fb92eca88f191c1fb9266a37315c48dc4b9f8a7e2e7aa22c245030d4bf608c92fca88707dca05418f8652063aa20c33d05f222ea079c04b01e54cae99591caa87f0df40ac8034a87b08f4061543b8afa3f5aa1cc4d5022150de30a851ca86b48c427754338d4e167a128c2510565228e07888a290f303c422a84b6812f025c04a8878a8630a84144542f8a9a1062887c4c1221d4f0620093c0a85b116c12e80c2a8571304924c43509d910469248410a4a3220c6a9407d80fa49422e3d2491cd517162e285c6a853232413186ab0a11233e1c388cf0be550860928a4c957f04a455f9234a20716fc1fe8844886710cc2169102a80b0d0c3b1444988925082451c455280921e643c88a2a84f07dc31d536b8e261c7c9b5415391c622740a952d9a2fe10d496c886a859f1bbc16754258a0a508e24587bca7730adc9dc5421813a361a262c4c5031d484603e9210a83f11d4897541d8eae1bc2a0dca8311ed256e89e895aa4af05240499256a8330c4c0c5541785c627ca04fc09f0069505689c86c8a82744e40d75411847a09040c5540f8a9242ca420c7511081094e07782531c8906ee0dd81b505114a1e0068001250e072aa06c113021d502e2e181d92209502629487c0a7ef011c0dd93f6a80f00bc0c2540584ae3912a01c3b71d1d500612b831ca7ff004405653fd8136044c05f53fb87f6229c99a53f9813e04429fbc2550309147e09484c70a3d456e03d84c722b648d29fac09b022643c29f9c43522954fc626a810ca35712ec29f91aaa7df155c9f553c180f64f029bec4db26f94fb608b850898df31cc2438c6ea5ab4b549a1472da7d6141c3968b2aa7d7142c28484531655481626a9204a7d3152c9f3c357029547fe0c191fe969b006c5a653e5847a09040c653e383b607847d253e182464df408f53df87a20f8c306533387de1824999860e9feb40240eb8fce9f773fd47dd81db1f594f761db90869feb07840eb8ff4a7af3f6c21a8f16a7ab07c43978608923f247c8bf5267a4ce1052075c5270a5212ca04cc09901d603829cdc3ef0e5e4e6c9e853d38d820eca9e8c1f104654f3e1f7860707c614120e4c3cd03914f367a58f8b0aa248d485053c99fae075c80853c787ea4f062638844a42312ec2e49210a773131c09480fca76713bc27983c50702104a9d4c23d047e0c8a9d1c243047e043a9d0c0d701a643c285cc5430a9a42e29cfc09b0226012c12b80c4a347137c8d1539b87c6142a9a1c54326854e5e1c289c7938e10629c7c141082d4e2e4419344a7134b440405387803e00cc0c2538584a2061a9bec09b02214dee1e683db0c1d4d66357913ea6a319c433d859ca69f1114286534d8d860374144533f863a040419253158e4a4a5297bc2a127254b8688c823096b710045ad52cf8d4e167268cc387138e354a0b7c16f1a314b062b892ab8de61822954c257030d225e1e38896950f0a445435177807645da00ac3ff00294a6e14c929aa21f01048874b4980f62d22505c8031415125e3498496a54f0fcc967529d80ba4b0291bc407246d284603b8a1093e70a4c4f9413d8d2604f294cc4c126a149f63be93dca48f1a34365523d83ce02128f5c2a1254d47761a5813aa3370dbc8cd456386ea158a6d2c0411b49476614993cea35b011c9a6519d865e4f028b8c3ff25c143e619a939e9c371a4499f4da785264aaa6cac3352551361e26b91d89af301349234d6b86124e1a6aac30b2799351e15292f69a871aac94e4a278d420ae20e4c3db0c1905be11b823902de07242de85cf1c3636540fd8a268393072439783ef03e208dc11c860d0caa386c6ca81fb0b92289e0e887d30fd2))))) (q (q (q (ReplayFast.packedGroup 6 0x4ac22e6c24928f917169cc93d48af34e64304443f885a17120a9c03d087e3f742bc91bb02de00f4041927b0fd21f843f287d30fda21bc43483870dc24b8c6f6909920224414855933320fe0ffc02b91712612054c9b091df0aba1732999d2410782102459d90a0a5c700f404187e31106455c5719287a10e2c0c6f446e1a5c64f54943803d01061fa43f087d30fda43cc999903f1f161b848085333a4f610ac02283f922ae26fc29c93cf0e521c8c07893330a9a424a999c05d078201d415c84b6a5c700f4322865528ae4b5e85592aba20a40428dcc23104e208222e6c5cd08651b8615b812701fe24c407c4579887e15e477a8eef0a9226fc1fa83f31df6490477445799fba10fc01e8eef0dc23b74041927b238e1fa43f087e3085615c43e990f3110615e458192871df63aec76984cf056e03fc4df854d08863c0a07fc3c5078e03fc00881ce8dc310fc7ee8eef007a07c408c808323721b8243ec87d11b61932944c5470dfe4eca29ec6ff0a794a1e1f79205149a0d1c9ea82cb1176174c3034d139a1e344c343526787c614328c2c3f71df93f7621f80e91fba42a4074803d0106455c3f1908f1106490458190c0a2af00f404187e510d20e1c3f188830fc221bc3f6927b28ae143c983511b8fda21bc28751058b92512a7eec0e91dfd3dde0fb9104887f10fc7bb8fdd03b6074c01e836f120a471c040842b0ae21f8c441901125de4c1c1fc92730c8a153480d9289088640aa7eec43f03b63b4a7bbc43f1b530b4c63149c78dfe13ca4a5c59d22c110fe0e980e9007a252c21f903f208e0fe4a49904107de271c08a91c701023ddc2b887e1024e45843f69049012207ec7f849c781d2411ca49904107de0fe401e91c7010215c43f192e322c2220c39190490a06412a21fc03d138e36a421f811301023e2c3f091d712a641fc7e8d241214110fe6d4804506de10fc84c92c5120a1f8421590f301e202fc049809b1f163b6e09384fa887f074c1b78905238e10ac2b8843e9b5300f4a498da9022604640408f910fc2475c4a990871bd349048594da9a926074c6d48edb037237a276dc1d31b52524c8e38571255237a67ed81d7203536a601e86e10ae20e1c4348885260e4bbc29c86452735271e07490a9138e03a4a4990bb0232074c1bf94870bb5316e17f80c498ab40740eb8fdc94a3402c0eb8fd08a1f524428749c78372176a4a5cedd1da6075ca4c8ec8925f271c1c3491fa5564eca3e7c53908251b8639783ef27aa144c21f864507c610ac49793968bb73f8c0eb90268af3191432a916b1e01144e39783ef0c1d140e324916a825f1014263812f25ad131662c8c5b0ef2315221fc72f26650e86096924e81d3525448f803d06de01dc1d0903f01061fa43f087e50fce1fac3e987ed21e621bc434881122120e1c1c285790ae650ec2158ded1bd23bbc80885c3291e3e2c21f909901d23d2c218815320fe01741e0924123c64284071812d0806477c0a3936110fe01541aa8353098910fe2e193352142054c920907e81d3026c03f80471bde37ac5288a4d240a03a40778125068e0a249278a9320fd0e86a4a803d06de23f404187cf24f6511c3f487e10fce1f8c2b887d30fda43cc437910911062c0ca17894b0372011ca0886e1291636a41d0945707f24c1c76d86450a72143c25c85031bbe4244843908b201244bc289840b0ea2523c23a81f71f0a18fc03f85da8743525401e944701061f8c4418b03285e23f43e7927b0fc21fb4437894b0ae2011c0dc94110fce4424370948b087e36a43f288690fd21f4c48f8ed328c63c0477d8ef51dd23adc2e186570aae102c3a884cf07e64c9c1d0852c9b53011c0dc805d078249048f190c31c1a42cc86280ed0812195c2ab929d075e16c490b9119223510fe47e87cf24f600f4a2380830fc21fb443787e31106252c0dc942f16061f9c88490f30fd21f4c2158571014a0114a0886e1291636a4078915707f24c1c287843ea2af3b4c7808efb1e063bd44318a51024a520475d4da991fa1f3c93d803d288e020c3f087ed10de1f8c441894b1b1706e4688c05d22ad1b8601e80830fc6220ca178b030fc221bc3f6944724f61f3c48f836f1fe236a476e9049208a412c8c293071db62b8c32b81f70a72143c25c90410dc240f24a5cb031d923f84983850f09fd1b8620487510a5a18fc24083e70bb70f4ca4643a188ce0e8c1d092870b46509a287d1712612493c65c819711ca22744a544cd868618fa21fc7cf007a020c3f391090fc6220ca458b030fc243cc3f488570fa615cc2bc927b06de01dc93385db0bca211420e843f111a22543ee850f046e1b8447084cd1a22523c6c54c6d840a525a626c2432879247ea4a949f008e06e40f6891f0f9e15c40c4814f28be00f404187e110de1fb43f487d30f9e15e493d90110b86512c9218153215607e483f83c10812313494e916318d9517ea4f81b903da525448f87cf007a020c3f188830fc21fb41b78b0328ae517c1fc8edb260e511c32284b90a72140c1b3823103ee461465c9451a04649048044503a18a433c20592410a06424a48fceef292a527c0dc87cf0ae24aa448f803d01061f8c4418b03288e50bc77d8f011e061d442a9865706ce5142a50c1131535527ea4a949f2941512e01e944aa94300f41b7807711fa020c3e7927b1d9211ec7eb87e127ae) (ReplayFast.packedGroup 6 0x49044fc87e311061f9c88488111ba636ac6f28549222e4ecca5787850295241634283f90122493c6898d8903f6378a342c23f047a3454690854907ee52940a58d2306a21c9418e45c5940609e413e823f0486355ca6484d5022e0444092813b120a17145aa8d0d19d236146e38d9d07f200e40fd85c903b6248a2e2c5c524821a12689c68304f60fe40468051246d17161db85c5076e010492787ef0fda1f8c4338d328d0b1a0c33f86770d0a344c6758d891b42378c694c1db22092416121823f09aa0444092807f07de173ca6a840b21fe4abc1b68d291a5619544828d410b8b171466a4d418082173c8d787e110ca34ce44089f9070a4c1c215854d08863402482c6830cfe19dc3428d1319d60fe448289b50856535a695cddb1a5334346748dab24c227e266bc1ef284d280e50194d107de08fc1218cd71a0634a469283f900fe532426a8117022234ac09281db010a1f843f6924f012234b40fd91c51a81280e69994e11a7253941da8a0323e633a2501ca031a96537c03f94d329ce36ac930d2610fc1539e1da80850102074c01d942723e6359aa72cd5700fe534ca3d54e19a06280ca708d0c9a6753946998d091a06341468a8cd500fe534c68783f324e6220c3f1808529c7074c0eb94271a0d34cea7194e71b6647dc69954e787f22b8c44188810fc61fb40408085000200dc01d81d323be023409294df29d2539c69354e9848208f42c9818ca9cf08fc6a2937d1ae9538e1fc823f19b6335c6768ce900fe2b8ca40888100a21fb4a7154e5847e53841fc851319b6335c676807f15c6534c4408ceb0fda015ca71d1df011a33cc092937ca9c31a0c33f86770d0a340c6828d1519aa011403f89b321ce344aa6fc23f04860494093812d1a96533c6db54dd847e090c6a794cf1bf531862ec86830cee08f40ae824903c615f42cf8c60a84f06e4a1354db8e5e4ea2a6cc54d2561535e1f785390a9a14143918de4a9ab0fbc8e249b5807226d2873c24104860de487354d386f20904121804521cd534622a806c932b0a3416a899511bd533e26d811080db01140788c4c80cb01940368a0ea99b1a5c4e954cb812a44aaa64c4d5274543b60f2929121da5132a63c54320d953163f092c4a98720340a454c181360b14a06540183da500243dc87510f552fe3578686a97b052456188a5101952ee05580a907020b8c2f9516188ee4582928c84724a12e661ab8792952f2e649ad85a103110e2e08c872f27520e2a501c3b523e50e2e1f6837702321cbc501845f152e0e2ca5cc3d90a1952de2c983ed16e145860509160a8530a94a1453a5a74a1f92a54c659295152d632c94aca96740e4a58c0a11b0d52be2a49346a95b155c39183ef279e118c30354ab87de4ccaa54c7230c114fd60949235098e4fd25fcc24917f147ee8fd843aa94f0ad408854a58a9a192420b54a3888a3e7aa4fc08303ae3fe2a4cc09b2819525e37e92d6a92b0a740d5548f8e0613caa46d211114e2e7aa45cab7029152061bb8049141d4f1e263812900ee1004995808100261f843f188a5278e220c290861526854c1601d9304a8fb0c7418d872f0239518e2a68416a8bf192483c544b9d0607947e35447944a059c51c543d849205c2a1dc03b00723c4240ac24910292336466944ca85f516c7eb4d3d9a7e34f41445335876e4242976d1092669338e976882699c3338c6708288a59f0df41e783e10c1a4b3c3055427808e5272a01ce6303aa39c29fac807116614829e6cce103aa339a9e4c3c90a414e9643483889f73500c74c49bf937e3eac0ed8fb8903f19d440f539b8d8612ca6cdc11923b536066cd81d71b014e6639783ef273148261f79208a7333e7c24d9332a5fb133c1f7855325f94e5e2ab87230f8526ce4d992a6a6df115422153338e5e4fd297ec72312ad4b8e38d936e9b1f363c88b8d2894a329440f281df1f4542e62a490b8a5a3152c84b515d8cf245727fad2d1010503f69e483b71fe9004607c80fd00220f240e752d786ae0bb2955d25d021d4a1e18980c2a2c311142144931824e24c427d45cd88aa4bf2289c5c50a26054c2e64fdd85ee04424dfc1d703c23fc22e6c5cd137e466c84c49bf9e9617361b783f90b9a466c4fc91c7120a1f843f187ed10de220c94392ef0a1e104a2e6d4931ea9171628981531d6e466c77a45139fba4b8c1f78153007a144c2e289bf01061fa43f2885710d20e1c2b893d51e9645840f792d70b9e181c3798723207e3f5c2e690aca2c30fbc8b092d6937f144c9cc93d5274917160a992e31fba144c01e83f90b8a020c93d89bf22ae1f94215853910d20e1c2b893cf0e4615342a190931f5f490486245c5a5c63f740a985130b8a4ccc9cc81d307de3ebc8b086090372061c8b287291f6a098c0ab91b88a270dbc322865527364e5c85589f9238e24143f08571085643cc95581d3274a0fbc39785131f3e0f8c9e68504a7c74124324904aa74b40fc0ed9010a73700f43228f4b24d64bba9cbd3a525dd4cce79581db1e493f760a98eb725c60dbc4fc89050fc610ac4418eef16063bec267924108863ba47ee8f02a5c7054c0748eff01d242a40748f5d242a1fbc438888325de4c1c1b78b03238e2414860850f237749048474fbba7c640fa7d7c1d307de45843048fbb0e4627e43f188830a06412c0ed81e11f5d3f762a686e187e6)) (q (ReplayFast.packedGroup 6 0x196877940a8033019468d8cf7028e006201bc8832592220200cc27904fa006407b813319ee049c1fc80850fc21f8c3f690f312a6220c046924f1262002c07d84b9006e104c289853900d636ac4638db680d7270c5aa8dd2806f33dc00c808507f2049c3f087ed011a0004028800d249e1f9c40887e510d2254c965881704f209f407b8133006e012401b806b0d0619dc01b80470b3e0ed411e8089187e30e461b81670481022601b8069008e01141da82270112090413d8dbd041234e213dcde124e2383a120cd6d24e235d2104c57d24a6029c0b840898292103c5d54037876a09041218037044e087c03a80e30292103c4ed89dd006900de4d889af141d0066104801900ae33dc1fc80850fc21fb40468cf70032082402b8371024a04b404480371aad071e1db8512806f0fe403c823f048602143f087e70fc61fb48848883011a477c09281c7022200dca6e420999ee051e0e98147284e36020a3c1d303be0794a138d608207191ca57403789721524a1a9368803333dc00c87e1020601fc0408085006e00ec0e990e7284e35b2081cd5b25223514a1381d30109006600c8103028e355c0e3c23f048650e20a3c27904fa490409d410380321fb467b83f9047e090c6a68de100fe082490284d5022e34b40888da1007227e409281e70fd21f943f3808d0c621fec4088051001652046d58513076a36ac6d08de11b12170c08180e323c635b40fa8c60820752ec0a340198fda0fe411f8243003202348ef81250206049404494dd19ee0fe40e392411aa1071e02e812500f208fc121807f02225204a6984b909b6537c2f08d34811308fc1218d5b299e383a00cccf704f609e4137827d00a200040e380191c0a356c03f80812902534c3f38dc31a7a44249f992411c1d00660078051001a208c67b83f904f209f411f801929020efc1ee807f07ce35241d681331a9e077c92181fb0a9249140fb80891aba273c6a889ad0a4a4dfa00cccf71b7a0fe403c8241047a0f2c20c857d0d0a006403f93b71a891a16a6990e7008e35c469385e1248212ec6ba441984f209f411f824301a2534c20c92410276044425c88450b86363a20ccd4f222e34921e5c6830cee165a0e3c0511a9a378403f94811b5651ec07441039a9a533c6ea40ff82a200fca1e408b94be0fe403c854909824da442385dd09dd01b6440933a80cb09ec13c826f04fa08fc11e810301ee04cc0368cd519c20fe4093806507de03fc0f8872f063a0d441b38d010a9a022c0a581f7101a26b43f681c681ff03dc11f8ce7056e2ee4a68811a80cb335c66e812707f209e4137827d04f6338407b8241047e090c676854901fe0f2c15b8ce703e226bc4d88bb500ca047461e804529a600d46758063076e313422c8ce8879730ec5dc81f1023d03fe260812704f209bc13e827b19c201ec11f93cd01fe4d544dd880b0fe60f2c0e0809081ff074c2608127047e08f40e181bf1692022c453835128ea13ba036c27904fa03dc099806d0d0a342466b8d070076075c04087e90fce1f8c44187d3101624140948d1712ca03fc2a68d2325fa258a07fcd09082610641fb80ff0c8a348415b85cf27a2342a4b2c9651a55241666b8d07007602043f3880b1a12075c4828d0913720adc68581f1135e26c40328c3c937308fc4dc8c43137a01924e1c05d29020efc4e1490592ca24146874965876e258e5aa8d0c920b53449208d03246a345a342c06d04f209f407b813307f2049c34281d303e202143f087ed21e6254c927808d001603e448282b71b4649046d049059b2249046c44685a84e1a146b0803b23ae02046c487e112a649046c84685a84e049c1fc80f7047e08f434287e10fce1fb48798811012202340fb8051001626b407c81bf13622ed45078065008a30f408d947d06a208bc0a5840f18811a164fc8081010a00ec0ed8d271aca171608c94da80db01b41fc85c50002001401b803d007644ac6d98d7103de53a22e2c3f923ae02043f087ed21e6254c4988dfb2482374a036cd091a2a152426085c51a061a14215806c8d0b538c26445c59a2a342407b80a5012a27e408e87e10fce43cc88492991492342c37981f12751040e50185c5020624143428d56929701241c8468593f21f8c44187e722120494052823f04860824088812309b607c44a58d151a2e2e7c3429344929712e41fc812d1bf61524a57868509dd2416092823f0486335466d812d0222136c6794103820633da342c6f30c8a4f7a0e3c27904de09f413d8ce10d0619dc048808d03f6014467e94272902252a081ca0304f209f411f823d00ee27e43f087e70fda20440818209026635246a78d0512c625945db8bb912ce15241fc8091249e023403281bf038e052c6a68051176a211416a927103e212ec6d1420984f209f411f8243021249749d1410393f21f8c44187e7221220443f087ed014a09ec13c8241047e090c08e812300fe07c4081811107be0f4425c84db120a082434283f9011a014401a8c470c8a196485c8416988f07c49ef831100d608c2482c1f104f2195494b86f30e4a4c5485c8559029613bc6238c490ef2381a081c1f100fe27e43f388110fc6220c3f087ed04f209f409d8103120a173c32a840b235209e413e813b13f21f8c4418d131a2a34349538d2ba482343a689c40b13f21f843f683f90122493c0fb863f0ea2) (q (ReplayFast.packedGroup 6 0x533266dc377259d3356025942c93870ab44e14cd1813648ba127c69d049d208e19a882289bb13748b045cb807a50ea0aac5cb02a9026602c809899570a7493e4c6181a647720afc03f02bd316e20590d6989301fc9014c47a8224cda621c3ed24dd310600d920a987b451c9624c39a48a2bac3f0928e98631d2c31c4bfb8fda283a5fbc03d23ad2d9e92090449693100c03c87ed108a003c8ef4ab786e2440a55ac405024e2d243f08081000200148954a33881628ca558c4c90fd21f8c2158631110635f252ac3b722ad276e7f99341079a43724dfc88317ee22024a5c1271779139644184e52675231e0ef92c68fe31fc498448afa8320622436c633069a1d7a31ac6a71562167a2fbc4ff1996166627f85988a1f17dc66584ff0a1d17de3b887790ed632aa2ccc78519a113fe3c5877509fd143e3b88769194d13fe3c08cce89f70cbc94d44f1807a4e94041447b807a21b41c4445f8fc21fb48ef442188560e3a203d2150fdd005e00b8fd6871f452c91088af000245120e5c4df2981054e8aa89f88207012404d811508be486c4ed8f9e802f395c0818f6702a637f478b80171fc2150c5aa8fc709aa01fc972847b1afe35ec0e58fe31d9204b44fc89b5006e1f9c27f83b526864cec408805d22c219143258fe502963f9c55a840916ce0d442ab86cf075e18d43e241cb82a62d547e3803d24d6054c5aa8fc7007a005c7f0854302063d9c26a807f25ca11ec6bf8d7b08264d0ca2d8645238a3f94a528fe708864dbca56842b1e2e15c49d289f882a711ec0a990f71f8e395c01e807706de040c7b3809b01e2011400b8fe11fb614ec25d807f25ca02044d987e10fce1f8c7e788452212220c1bc8d1100ba16f427684ef268a00d421586f30bba191400e80bf1fc60a8c08993590c0d054e72b8f17002e3f847ed853b25ca11ec12089b508564f5c1da894b1f8d040e00b8fe108f6395c0818fdb02a601241e190f707223c5c215824082a7005c7f08e571f8e4b143f089531d91040e72b8b551f8e00f400b8fe1098e4b942a181292656240c96280931e2e1f843f387e323b60114078845521e6229440888830232472c28f8b03271a119c1da84b4802f3f5c00b81cb1fb64b9423d8e570a92144c4da8fc721ee3c5a00bc0171fc6072c7ed92e508f60ed40a98fc706ee3f5c72b92411f9e2adc7b3802121ee43fc78b81031fc9072e7eb81cb25ba29520e5ce570a2629520a9d2dd1fad00860248c5307221ab42b38598802f072c7b3807b18621f8c44187e510d21f849728fd7002e16f42e78fe500423f1c1b7884509823f6c96e85031fce19842158bfb0709008600b85cf1fca0f8c7eb8c310fc6220c972847b1afe35ec01081531fb649e4330838f1fce17dc32493790a090ef62e983db00ba2c6c46384210759054e00b83e30b7a072c7b3807b18621f9c88487e121e61fac972847b098221fc1b880131f9e13ec092946b09da10ac58d4021802e3eac2e78fe518621f843f683bd1f9e48ec76440179fae054c7e384f11f9e0ef42788fcf080e11ec6bf8d7b265a0ddc00b8021232113c60e58f6718621f9c88487e121e611ec6bf8d7b0a1e0ed40248c5321ee2d541c892550b1e162478b8fdb0856111c3438af7098213c427682b50de6151c378874d1fcd143e61887e311061f849728ec9137e10520a9c50f248250bc0a949bf8c8a21bc3f68cb922e252440fb85a31fca102c31e415382a6395a287cf17248230c476484ff9fae3f3c3f188830fca21a43f0886f0fda4b94020942f25624bac20a850f070d072e7d58c3909fe3f6c61e8fd71d92136c03f8c310fc6220c97281cb1fca102c2e794d510c646a47e78fe729b23f1a0e5cfab18621f843f687e90fa64b942e481fb011e00340e589bf1cad13fe7eb8ec91f5630c43f188830fc21fb49729273188213fc7f24c4189b601fc23d840b0b9e47148d4945b1f8d30f626d8c310fc6220c972847b2666045c2a9810b1fae3f9c01891cf294a3f9261dd3e1256d30e626d807f18621f843f681251d924b9423d8091249e07ec7e791c51fc930de26d807f06f23972618c47b257e001c0008e5713f200f40428f171f8e0ddc6188f6709b6473c7f28ec9137e026c97294a1281a3eac09282b503f6172404690ef03a130c66188fdb257e001400092e522563b22618d2bf14aa2fee01e8e5697ef201c3f6893097eb01fc9034bb788563ef2438c7ef10e2220c5db4bd5908a45025dbd49125dd13fe91d84fe9757154c267912f0ea211d49b59424956f11ec87b8ec91e2e00e48eb4a5596aa3f1a51ecff321f62c6a2b5c19d0ad616da507c127249d280e04287e90fce18c4884908d0be5276e08c809b18b648124e7c0cb06664c924e1c7b704c126ee3c094169373092c94581ae849f0a44053824e918b1ae42ae88c4935f30c46168773184126b65ea89ad17ea0b5c5fb49ad85c20b6c5fd496592ca26b464f8779198d26b63bb878f195925963c587890ee2328a4b1c04b04ae0632482c64b2095231e9128ff2908f077c88248238dbe0aea3f9c3ef0e464632342c40b14a91a0e00c8dae8bc300eca2b4419885602b21eec1ef0b390f2e2058a7a84fb22248b5427ba4ee48ea13cc5cf07de4a4a120c53b1f390826483919725d1051e55b814a81f715240208917086a0f14969408980ae532a035c3f31479) (ReplayFast.packedGroup 6 0x127c98582f300ce05cc1e8810f01f905ce00a830b1a2e127c033930b1f3e03f636084a928ce370467d8d591bbe2fdc68e4067802a019c1a182a501fa08f40db8d85060e01a429a817280cf019c07ec01504b20a946ae8d1706160c2424f8beb26161a9412d84a9002e1544344830705e60d44071823d06ba50c45a281b717fe06441d688c90d022afc07e93230afa31448b18c78957f3cd48368abf1f011a067dc8e8280cf005418583091a2e127c082830705e60a9411e8d3b00ce05ce078826480cf19ec1be8681008e311c0b9806707ca143269dcb2b1b21345e00a8309061614246a38307008e345c0dac1b50a69345e00a8309061614246a3804701720c1c2228d1707ca0f7c25c84d509a6133c0518067188e33ec69d8e0d2426356268bc01506120c2c28480b9088a11442468d851a8e0c1c179850b079a0f4c29686f11a2e36040874d17808e005418380e3014605cc6238dc119f637bc7068d590a86345a0b9c3cf07aa019e023806702e536060378b4c9abb00541858307045e182268ac3cf07c2183a1cbc3ed072d02be4fc91c1015d30ae07e8fb89853146419d93be81a3264c0688034984f26044c18034984b187495a4c0b8ee6302a60ec68f0d2a30ca605c6c71217242c87c4beb879a52e25e3c3cd07a214ca5dccbbb1c192c5e4b9819312d52b1e3bf8c2e919320bc463851320be41b468a9052918f3a647548d151d1d20be54d8e32802b01c400a453582ae0622283c3cf07be141a1cac193292a0a7412fc68f2635042620285bf118d00561178014820b0f4c93340b38a364ca200acbeb0d5e232400a825f016e0e5405986ab020a08a41118109002d09769798e8282131824084825d18522f8458b8c1d1855097612e8be717ba2f8c2f2930e84bb05945e68bc90bce4c3a084cbc7181605945ed401597d61abc35286ab0cde097441788c90a6a041411e806f0446459456d8b4d0c1236040ab8d5d1b0a44640848bb9002a26bc7b0904b219a362485f4015829e0d44071853909262b1c2d08f611f363c0c8498041002920be464853502ba04141a880e300de088c10b916515b62d346c081571aba3614a148ba30a72124c2d08bb9105e053461e8fb8920b411c482903e97733e048198ee51a822ee22d0d467075a10242d04c118d7a1afc3de4beb854a03c41314ac797d6304456382df17c61dac5f44ac7a08e1bec5638e72961f30945879046984b1bfc37e9068982330bc6198771186926be4d78c110f061dac6134c1198661e246124c0d83b6079c8004beb9802300c3b88c06905f30345e38beb181e30440c98771181e2f1c417913929292ee60938bb89aff0d046bf4d9188521bc43434d8f86ee17ec2cb4d858d7e0d0ca184d81854a098c337823d262e44640ab8d8483530a74a0a81a89aff2ffc0994d5d824650e408d41dd9cde07747304bffa556042258bcc2b17fe0b7c5f04105854a0cf40828d8f227d2a6e2898ee4820b0cf4152823d059619e45a28104952713a485e49df8e06357210cd4950d160862377d0991d46421c0e39066833f191c85e4105833e2c5c152833d059645744ef8a9b224a04143388263016e2a4c11e867903761bbc33d895f262236046bf81a51b22089432b935b018d36461eb863f0b65086689c86c6833f0a9419e82cb22ba19c4131823d0cf206ec377867b1176360458b820d033e08640638d7f06ee0f3c624c60d0b2d30762f4904693bf363c4ef4c1b83ce1c0c5014a9b9b220cf460d8a9b2249306e1ec83df18912efe19e82ca97772eec5df8c1b0a36309a5dfc5190a2e30725ddcbbd177614545df4d91854a0cf41318d8f8ce20b2a6c4c703086a30626c2c2a504c61abc8b24d8182ae44a26bfc0b71c7d20b6426882c94c7298c1c84d7d824e254ca614d7ba446239e09684bb07f215243f788831166024447393689aeb204c0a44d718bba2e7a624c3d1189135b601e8d65a2de477a045c3f9024e44ac04680130fde1fb4440808a9ac307ec9b24d5da07e40cc81e8d4d1ce91c2e0bc870a9ab71a343644d5792e21d22374c6e90eb935467bb863e9a9f0dbc90844f9886a13e25ecd03917b21a1c358818c9a9b0edc0744d4b8a9249a493940d793de0d3c09a813b0dd6035c0874d498d224ba46a2d22b11e135067ff82b71f0115b6338867b0b3d1386019815b0d0219ec2b684e09a7b034c29381369a6b04b40938f929a0f341c3644d338dbe1d12696c6190e8a193c46e89129a17059c00b4c49a24a0b2c04d84df18912e061fc89bf15c52d0686891c716821f8c6858b809a57493c93b86e09703220c37045f58e2e17d43948b809a4f173c20591a89a4b0fb458d4d2388ce30e62018c389a43150c01e93c680db49d40364d1b92a6531268bc12922aa4b1268ac05719d92336466933a9a274ce4687c3e3235d34362be90ec9a17446c3f04d099092211429188a1098611c2683d2c30c9d21863c282d906b621844c84d058dba1c1c48082bc9377059c4dd4d03832644ca385c2a327951976385865d0e1d340615388f299fb0d0409d4cf382f24e32665c7791991321617382df19090f6e1ec83db0de1251e348894725d1321e16b82e505c2321a27fc50f199613fc6544ced960649dc8ef4ceba3be49dc9a14ce980920efc02e807499cf40cc670c57d002d143e39e850e82070fac0814cdd85ba)))) (q (q (ReplayFast.packedGroup 6 0x16dc1be8034980f12ec1fc80790a92239c96d86170c2a301604893730a41300e1fc89bf082d30061958193052a47ba5ffc54b138d2ff639183ef0cb207bca5a860d27be16448db84450885113636e8d48820b1cbc119844d0209134e269850c97e70fe47fa4bf1997e33043c08c9c97df0f042d7935c8bb710ac2ed472da7d61cb422292e297db1b0c36083aa97d3195494b4be784ea09c409d49eb85a627ac4d64be58efe13a466e4be38e5e04125f0d287017d2f7e92a8d2697bb1cac3064bd78b8607642f74bd58e5607cc68a496383e6258a4a3c293128d2f4e255807497a31c4438e8a6e979f129c56a472b8e321cac5374bcd8d56098a5bec1970c462392375c637117a1bac21d46298e7e2d6c31483c90b4614742339466811b0fe4046927715c513ae4358869221222145be84ea976b12ec5da4bcb89b6042a5a8c53b09762d425e4c1fb03b2487a2d8c40b10ca343c2d84bc58b7e0fe40ef81fb1246001c000817724852f0e0fb8af78e7a18fa402c30d06d516c61db886510d24ce444285390dc1118657b88051b4911361f184610899018603085b1075d2f062b8918a977711f40994bb98b9e19549e84a7b8816194c53d4bb580f251c25d6c235065a43f44d74aef869a1b8c94a8bad0e6a09e43994ac7853e1a2c9d74a978f6613d488e49d7855a098245fc68f083622fa4d7c69705c6092a4d2c41b014e11024d0c4f70ab1267e18492f6933b05744f949158626048a059c51b067602cc9df889f122925a635293909203040409a42c982020b2206fc6a5054e099206cc0df01b1093e34c824f10a716144608838905703340734829819a106c053847122fa039a384c30515dd1bae33287088ceb1ba4401860c8c3f0fdc32490d48bef02fc0618257023d0f761ee86068bb715c4278456584461f1a29ac1d7220914a60fd803b03ae248a284c42b13cd137e25d84b18a764cba212c4a109361f1a1aec73f27e90a9628785f7195d09f613e944e8307060c00b427d8c6209f210cc53f158507a641088fb042106a655b87e0830715f46de4177a1de4bfa0b1c0191bd5041e294834f01ba1d8433e848481fb0cdc0658a8a816339e436540638efe1b3200ac01506ce018a033c37706fa1672031c2a5002a176c12b80b1091a019c0c1817713ae058c5e486af06120c2c031810701fa07ac8ff8309061626944b4899f02ba0d7411781e9286206440d4821883d70dec1bb83cf0a1611920d4c4b109be263c8ff410785e60c1c10b818302ee095c3578309061608f421280a3035208bc083810d027649040f485350aca1a1c0f58757152d137e30f8c330f0630b20f5c3db0a5907a635f89af1c3d041e21284d509b6137c08384650dd640e45dd89af1c2506a6141834127e2043423284df207102c600a85db02ba275c0b18bc900e212bc361835d016105ce0c181770d5e08f48ff817301fa14c2058c217061250c411781910162308c6098bcb072a2fb2058c30706120bcc18581a91866303c61680b1081e1e0c80b41a986120c2c284830705e607a40f5861f035219d45e088292041187e3c48ac683d70c241858bf3178607ac30f4829837e30145e281930c3f1dfc0d445db80ce0a940789158816302c45f24535847a50c45a281a48a631bc4537416380de058a15dc377079e18342cf425d968a44b2082c1050465058e10b80150612058c5e1801506122f245f8830b17e61a2c8b181eb861206440ca8bef0d820d74a184163857614d424f8bc9002a0c1c18482f30616058a0f4cc1d0d1630620b1c2d306ba08bc2ed81631866301460c8bd1183a064c0f488ef17b507a60df83310fbe20ac0da882304061b5c5da8c3482c717a412e8c17134226746018bcf183a1b7419881bf226a064c4288853106220a4484820303d207ac386861f0c2e058c2738bd484bb1df412e8bc5226a2404298425d84ba32aa2edcc2d185e2f342ed8bdb04bb1a2c47788f711e21f7c46e88bd226a30043be85e904ba1c1c32686d7176b184c3af42bb97920054183830905e60c2c5f28be717ae2f0435a829d042e2f4c1178be3057623bc4b8823713c60cc40c98be91516124c5dc8bdf019e2ed25edc29d0d952ee62938cfc94c732ac14e91a693af019c078939c8bb71a3c3458cb28a6b0d9c00a45318dba17a43838c1d0d16305a15dcbe519562f9a12ecbd7180230146038bfd180617a436c8c1d13ae1c1a0dac1bf06620aea05bc68f0d8d02be531859c80cf019c6a38015060e0c24179835d091a127c03481b91b0a50c45a68d7f0a622ee2034c0470369019e078801506ba01a44f3806f015e019c6ae8015060e0c2467d8ea31c723a0ca1884350a6a097460a40af80e2019c00a830706120c2c1a880e3015e279c5ed8be117ce2f7404283810fce419c40884e9029902be6ae8015015e02dc12b8229188e176a057cbff1aba038c12289e718a23d7401c8aff015d3146034801500de311e0f281df060e0d7400b85351b3250c25ffc0671aba42ec5fbc1df20352fae47b88f1118218dc2c2866908752f2600a836711952afe0b280168ceb2f445e584e917910f96093803682e70f9c9b140fd87ca0f7c01a40b1980606fc5f84067802a0c1c68b830905e60a94033801b005e02c42a880fd19fa0434051867504ca01bc0c440fd89aa134405140679a2e124c00a83091a2e) (ReplayFast.packedGroup 6 0x2e74371895f1e1638fc54e4f77a71a1a7c54e8a6f0dce38fa10ec21d1aaa3d9e509816715393c5e09290f49d9347d431f4e798a96153482d4e7387be0f3c25284ab0a0937566ea8b9717261e045764e679cba2d8c5b5877d16bd397672e8b970f122e8272ec7830efe2e4a72bcb0116221e0c5844e3f97ba0b545148ac50ef21e2c56891531591384e3798bdd144a0bc454e8e0f8ef21e2c55491531541381e3718de5173a1dd45c94e0595221dec5544dff949628fc3b88a429bcb37943bc878b174937ee6fd87790f0a2ea26fdcb9d0ede2e5a6f7d0e527c1379657c877115e137566d28af50efa2bc26d2c78b0f0a2e826c3c78b16c5345609690f480230adc00840f987be03e2497c92f13a205144e04cf78fda21bca484c03833616ea5eec379212642b41bb9079038e3ac25dbc6ab03152d0654082dd15592cae9068ad8938f271c16b82d9148d271e51682df15e926fe4df8a2d05b62a024dfc2d705aa2892497c141027e2b8248bc8c714520b9c56648c785b60b7452348ab9252051450448878a92300a435c3b707fe01dc5a092c4901f0f841e781f117b9202e14e8da08ffb2bd455282d515991f6e353859682ff06dc970417582ea05fc01a4461819a0a7c3ed86c8888b22043f692f103f6399a1c4c01703ca078c73a402187a600821aec07f09aa535212ec5711c663a641fc825c81f300c408583010221010607c8ea90b263a0c2b8804b1c72010475180ab9b4a21ac88493f2808303e47548cfb19ee15c42c985910b16012c26e80ab269207cc7418e3900820fbc7b9835d1d5e1fcc94b8eb10c8a3a642a0892f076a1a0423b8d1486bb164c26e858b1ee633ec2c88cf716560fbc07c8ea90ae2012c0558e3908020e24721883d0a0a110c29c835d1d610e262c984dd0b163dcc1f78cfb19ee15c42c8804b0156528c9a440f999f633dc2b885930b22162c02584dd01564d2407c8e4304860e2463b8ea2871315c42c9804b1c723a0c21a8da510d6442422283c50711111612e8e38871313b40ddc5491d3103e607c81271c6503e667d8cf70ae2164c2c8858b0096137405593491c723a0c8878ea307de3dcc2228fbc81af34ac74740ab83e63a0c71c804119f633dc2e987191cd602ac06b8ea3086a3694432886b0fda1ff488493f31d521364378874d0eae1d6475880f91c86152c27683c50712468c9fc801b005e024c0568245037606121c4ceaf024a474471940f98a9650aa06bc0ab0e32174c0f98e3919f633dc59582330de203e4754880b1c8652ac08b87a301ae4fc207cc5d303e608cc32283ef0e323a0c71c8041176e1d343ab8eb11d5e3a641c4854d07ee4eb2055c7190ba607cc71c8e83056a0b1472184611d460fbc119864510163aa45db80951d06010474c838910ca21ac43490f30ffa221455180f901560f149c7480b8c8a48d4405888726863a62320c547138d137673a804b1c7233ec2c98cf70b1615c432086f31c663a644078ea30e461c5c758854d06ae1374721811b024e052c41e880d2412254c75444dd99f633dc9a485930b16090c63b84dd118d203e741843504ba0f1445546419d32164c741804b1c72010467d8cf70b1616442b88e3307f209747518b2b0c820e1c4348885082615345fe8eb08c830fbc7198e9907f23a0c02083b50d02017493891e31d52038c2a1812d0c8235f40a4800b1c86203c408807f0ff2221ca6a80ab082e3abc215864914d63ac212ece991d06369448b886b0d0244249208d868133289c95d404b99ee33ec6f28ddb1d46375422493490b263a0c74c92411d1e15c471983ff01e2012c67d8cf715c615244418881137e34ac43387ed10de390c092838319724c248b8809b26fa10ac0fb84670b46030c07982c7013205f412e82889bcb38cc0788593118e378e02e8de18782478a6edc45507de11249d58fbc9bab164c0dc8d110d01361e9f98ea88487090c050934899df09cc13191ac99b333bc96c8cd89a7306843eb863898f742647a5911720bd22ae4558da498ef20f46c34bdf97be31ec63b877118e931fe02b845e98fb1af42574c7b8eee1e2463f4bdf98f631f43b98c728eb7125421445b99bfe34e467b919b1b790e4e5ef83ed072515a62db85b90ad21d6c205863e97c3030c5f0938c9ba716740f785968b6b09fc3a985b49b8f01740d185b69b6f081c519445f88be27e269dc6e30d3e1e543994c2f814e30ba54bc7831a75160e3718311152d125e0b285eb0d260c9c47b88f1118222f42c18663092d36ce8cc8cb29b5f1b9c39c4daba8c23d326d1ca750f0229c26d0d4150365027e03f8059013d364614f87db1b131a3c365488f883620ac44784409b031a5c0b0824b25164f6a6bfc0f7057935761848fb49ab31eb44eb4d47a5be092a69dc4e90cb9345e3c2835a8203040416842098412337217ac4fd05e9345620492e685eb1ebc17a4b338c0a2cca687c0d3020204ca384c50122450d1e08083470e111c2e18a870a85930c041644cb386560d6a657c16113e531e60ca81b098a3289c30449c38d42270a623d1bd010930d635189d698671aec136889f08e530be14893d8985b25ac4bb8167132526e634d8167137103f635c819701f9308e0c980fc983b506c2d44c1981960cca60bc043200d231e34088c6834318e40d0863e982b0fb42c9860a98270fb41c84c0f8ad6)) (q (ReplayFast.packedGroup 6 0x2f458789a70e761a7c16984650e624ab44c38a8f0dce26ac34e80a710960c6c4bd87791e6e3cc4783883303a613043ef84ef104622b42e188d2961f09144b389a3161607744bf80ef17ba0df41bb837b0de61dbc58789ab063e41d48a186fb0d463cc40538986a00f259c25589a292cf2c2c0ee897f01de2f7414c87810f1a1dd44d3898f13564ab487286a912ce261c2ac85110a4a1b544c54b0b83ba25fc5ee83df06fa0ddc1bd8031225a401c4d1878d0eea263c4d586bf21ca1b8c0b1810b12ce4b8c5378b0b0d5625ec4bb82d51eea049c76c500783ba25fc89680ef17ba0df41bd86bd200e263c3bd89ab225f058c9718d3aa00f07744bf912d0d3e1af41be8377003e0dec01884f5095602fc4c389210d064b8c53789690dce25dc803897aa25b2f741ef83cf0a16269c2868781093a268a894cb93173a1da45cb51238ee62e4a88dc783131d2ede019801f0d4e2eda887c16910694436185910ca20b257c48b44cd867e13327e4c1691f91440e2f28a38a1f7044c08a836b27260cf49f050ef94861df451f50e78a4e27ba81ac01f006202f424f80c49fc3512c83a445386fa0de47f041dd844608bc22980ef17ba0ddc0ee8c0da0ea192c82f41dd86ee28fc81a81dd03be30347f550dd94362dfc6858aa48c5f2ddc2f58b9688a70ddc077907508a6088c1bb8e8312de077c7ff445386ee03bc83a8bdd07be0f3c18683111ffe18bc29c854b20ce1414741845303be275c523877f148518be1bb80ef20ea2f7482f83771ffe0de482983f30c96105c441927f1d0509a65ed8af083670df41bc862f172106b60d982690359435ea23816102ca2a5286acaf517ba0de46ea8aed142a1e0c5748ae10736124456e508d92be29f2825d04b17521dec5b5504b8f0e1dbc5b74fe39fc62e843c68b6aa0430f841e7837d06ee183430381f30eb1401e16a9001814e3c9a7facba50ede2e827f3cbdd1fc61e043b78c6717493f965ee8af515e21da43bf8af918ce2b82154ca1305522bb26f7ca271bdd3f8e3c0878716c53f8631685b29e230df41bc8b73049a283271fc6bf0dc629ba4d7c28d135d384e54a8b21129a2cf41488a569bff029c7884a57814e223a161c4e9131d08766d18a5681df0874116821d01de17ec2ff82c317ba0ddc6f7822f2066271c6ff8e13145a1e045234e1386fa0dec71f8acd15ea0b843ba8aa51c262ea271fc37d06f60b9c172876915022ab457c8e138d5e450a6ffcdff1485383e7f08a1a9bff2e841728af09bdf0df41bb8033003e4aec3acc6a10b3903be10e80ef05860ddc019801f206608b410d8227041a06247ff8a2103aa005a10ec3e1079e0b0c077855b043a182c0f781d306ee40cc83b8fff002e3a0c98287e90fa64364772455b86ee36f210ec3e1079e2f7410e860d19b63794161837b26921d642ad4de586ee37022adcbdd043a336c2ad80998066007c04c4d41944e06122adc3e1079e2f74077821d0c1a1b9c1bc837d0b660b0c1ef8377006237fc2ad8de51c1e37bc568903320ee0b6c6a0861b13562aa40888a79069647aa707cb890ee22e3a6f7c3770da3186483b455b97ba03bc10e8dff07c20f3c30686e706f20df42d9837717262e145ce8ac50eea2bb42ad821714d9156e0df8623200508761be83771ba6181435082231ba9083683b8fff03f63b92105ca6d14e21df453a40ef85862f741f0837707ae0de432a92010da236f4077820b1a721d642ad8dd4841703bc1bb86d11b7a0de482982c320660f5c1f0865524020f7c1e7837d005a00c430591a122be181c0e993cb002e1bcc741821d260a1fa43f088570fda384c1248f35041616dc13f88bb1c7e0bb46a0811129363b92105c1d317ba0f841eb856f0c7a18e445d820d1bde38fc3c48af081df0ddc3688dbd058640cc1eb83e10caa48045ee83cf06fa00b41bc82730b6e18f431c8f9f1fc61d6458986ab0c16457c106820b002e0acc10e8e0f049203bc79a4fe387c20f3c306820d1ba93e7e1f083cf06fa0ddc53786e307bb0f7430646d187ae0f8432a9201079e0df41bb8379119609bc7cf8273055e1b442db8a6f1fc618e437183dc9fc70f3c1be837706f64e1c2ce91b49f3f0f841e7893f04c21a84303426f84de19dc130475987c20f3c1be802d07ae2c4c371918685870ddc6e08bdd05861d626b0cd6117191d667cf837706f219143ac868120be005c7728fff007615347e3c1d717e51d667cf86450bc30ddc82f80171d0620bc2f081d71ffd0e760b08016858707c41f083cf1f3e058c395860f0caa00cc00f837b269206e495d837906fa16cc0b1864517ba00cc0138fc7043608bc0d2801f004e0ed403a837906fa16cc1f083df06f603b490b82c30de21cf43ac84851fb60e746b04fe193f61e0450b4d6197121e04574439d86ee0de483b90531ffe3b942e4839d1ac13f6e1bb83791faf2e347e7cb4b0736414a7e3c3790c8a2f741bb8fc7174208bc83b90531ffe3b9457a85c900ae07ec3ba93649f8f0de41be85b317ba3f1c586822f15e21e1c3b78b63174a319c25489e1027e25627e3c15d17ba1a2c3c0822f15d251cc4fd4fab95aa2c343c08b109f3f0ddc6de880e9f3b37945ce8b930eea2bb26f7c3df003e00c4371895f223a38fc0628def15c13dde3718de49c1f2f747078a80843b074c5ee8b77043a2bb47bb8b930eea) (q (ReplayFast.packedGroup 6 0x435a37ac69f0d7a0df41bb837b25c629bc69d86e71c0a059c7d882d515721dec56841ad84d215c40d68aa521ba1a6c12c828d0132138c4118bdd06fa0dec37a84f7166208b46fd84911696106c21d88950fba2e2c523894f1ce6450c4ae8acd05aa212a37ac3df079e262428241ad84d2096404c882317ba1bd439880ef06ee41d413485eb04b206b41138a24835b059c4d78839234a06b2398c6930f0e1e142718a9d16be12440b384f7168626bc594841b161e20ea37ac2690d2609645ee87870f0a026427188230dea2a745af849109ee2d0c594841b087622543ee92a30956255237ac2690d2609645ee87870132138c41180ef06ee41d437a822d13ea282411a84f70922280450286bb083610ec446889511c21f742ba89ae84d3096404c882301de2f741be8377003e00c41bc873104d22fac4688b7f152a28343c38b53049a13dc253849116e612ac5908b05167a25340618a4897d70ddc2cd8b7f0f022dea398c37d06ee13f4398943317b72d4c3c68b7a8e630df41bd86bd11a22d4c3bd912f170509a612c809909c6208c5ee826916fe2a543c287810f0e1a5c5bb8b7b16a613dc2488b21167a106c21d8227112a435c3ee89ae84d3096414a81dd01de2f741bb856d11a2375483a826917423fd455086fd10da368c6c08585844e290a134cbdd01de09644688781154a234c8ca8a4684b303bc1bb82590b36096404c84e3104607745ee837d06f62b94134816317b62bd427e850115c22b6434c858513f62e1c578877315f21afc9718c0d1502369c5f58169044228b22c2c1dd15ca2f6c57a80ef06ee41d40b182590132208c1be837b0e620c642c292e321ae35a2398c1dd104602645ed8af50a022b6434c84fd15c209642718c0d1502059c680873115e134061bb825903ba2f6c57a8823013213f45708c0d1502059c7d880ef0d3e1ccc3738aad03ea26fa606c1dd01de2f74355938d0e662bc4371877315f12f6e0ee80ef04d20ddc83a85eb1647089c516426983ba2f7457680ef06ee303212cc8230066096400f826903ba2b94077837720ea4eec2c2c31706262bd42f58a2c84d3077412c8ae502ba0264271882301de2f741bb826915ea1a4c83a86fd0bd628b45918af10efe2b8427b8ad90b0a05e44fd8beb17b51616572815d06fa00cc00f83791502062c8ec824d10722ba4460855d0b092c8e134825901320f7c1e78033003e2c8c28286a31a020ae40c54b2386ee2f740ee826915ea03bc83a86fd0132208c00f803109ee2b6446584ab150224ec0619000961f224c21d426984b20264271882303ba13f42808ae115b20774572815d0066007c1348af10faa51ba134c69903ba03bc1348bdc8e632fac6d342698ee62be45f586e31b4e1ccc3558a8084b303bc1be837704b21f6c0ee80ef17ba2bd41bb90750dfa40ca12cc15d10460774077837d06ee0b4c12c8319062605ec57a8a8113f61a5c147824b22e623c42cb86a104d109664118099022e0774077837d06ee1cc458782590b2d2c3e57a8bdd0066007c18e8185144e2bc43b490df15f11cc61be83771ee5026641181dd01de2f741bb8033003e02645878af50e760c5c18c8f31030a06343538b23144e1cc47bb8aec9e6307745878af501de1cec18c8b0b1459026658780989c0f0e6c5c24b0f81de2f741bb90750df618d61bb90668133208c0ee80ef17ba0ddc019801f01322c3c39d8317063218d4798818d0d4e2c8c70387309e6303bc39d831917ba0ddc7f08a430f1608b451f4635961e208c077873b063200cc18b82d301322f741bb801f030a18d47f08a43144a27b414c87750f161a4486b8a4b147e092c9508839144246949ed4b0f813207745ee8dd5161e3c1e1138e79837237fe077837d06ee00cc00f818923ce06126cacc6713c92c3e077837711a62a1e7f08a468b3f1abc2cf48d397ba07742f8c2271ba9026641185f10132093c46983132719234e1278aa511a6253c15c4a49814e0e6c796494f86ee007c01886a3166229244ae8be1129d29261be837706f212b424c824d1fae2c42469caa501de23445bf869b06ee286c0b38fc311a62f74255854b16d5234e1bb837b12ba234c24586a308ca2d2c05280cd150d234e4ae8377003e00c45988be11bfd23461be837711a1093e077837d06ee093c456c6a10b2d093e0ae8033003e232c0c5837d06ee0de415c824d0d462e3412784ad09323f3c588424f96fe15745988aa5049e257204cc033003e22b404c88cb03192346350859e915b17c452380ef161517c641180ef17ba0ddc019801f0e761a7c39886e7062e0c644568967031a234c2f88fe1147117c618b83190066007c34f8967031a0ddc2f88fe1144917c63bc8317063200cc00f869f12ce06341698377051a1a6c5478b0b147e28a45c389ed21ae3f0c7d0824b0b8620cc2f887df11a236548848a4896170ddc7f04a8f86ee41d2469c82301de1cec18b83190066007c34f8967031a1cc4371837714962aa44698b830bce3f224b3c37d06ee165a469c69f01de1cc437188230e760c64525803306ee007c5ce9075170e4aeca2548ad97ba0ddc73c482383ba03bc5ee897f1616259c4d188230f0e1dec4d389ab0d3e1b8c398482392ce268c41188cb12ed208e4c7896713462c2c0ee897f01de2f741f083cf06ee007c1bd83d70062091414690071242) (ReplayFast.packedGroup 6 0x1ad44ae88c51662362447d84b506f2149408389ef13ca306456648c586fa0ddc1bd86ad223e450c2ce85ff159a05740be89c7106a2a92429c1b5049e2e845ee8fe306a237545d4845309363584598885300e6383a429c68f032a458a127c1b517522f741be837b06f2214c51386a1142a20c450d9143171a093c14a8195159a1ae424884ab046e0ca45a5895d019a47ba429c1b516fe02644298b6b094e2c441c0849d1661214e0da8787162212b4428c14512b920b60c58d0a8f0f232c5bf80990066007c1c08b310d460ae40c590dc836b2f743c381b5105a2144825824f10da19c415c88d290a320b40da8099093a214c42884a70366253c248834d0c6621b463387630ce21b5c376851109560ae44628201065a26245008b2512822c6446a8ab293130e045068b73129a2cf455e88d5852a0654066839b046e30ca462c9fd15f62c1449e8afd155e2c1c14a81950d2a033435d841b046e0ca4989485190a62f743c280990e622142429cbdd0f0a0df41bd8379144e1a8450a84ab106237ec5948a1312aa2e1424891430d2a0a5435c819516862b14066823706520b6454588331096232c54e482d836a2f7404c882d10a612744c488c51bf6129c418894e918b2f743c2809907c20f5c1bc849121ce319c41186d70956129c4628a15106218f2462c61311aa2c244fe8afb160a2bf4557862d0d2a106c11b88c5160d2356398862d13420e045328a0d16e6253459e88d51579268652d8a01164a250458c8ab311ab1ae406688d49313026451384a7129e208c33882b8929f2c545c183811669214e5ee878701320df41bc904b14c2041c1958b390d76214c51388cb057209345a98a910d462d5c11a828d163a065c1c08b01095a2524066933090a72f74469824e905b06d45ee8787105a093c53089d110a6234e4698b53106320c46f748d5846e3002469c571141200cc00f88cb0316342c548485386562f743c3809906fa0de451388cb057209345a98a910d462d5c11a828d163a1ae40cb8381160212b44698948905b20b442948d3a546032c87e4853836a2f743c289dd095604fc4aa4851894e2c22416c1b5045a20b2418c5ff0be120b62538781803e009c5e9458594ca0e0452d420193aa0e044e441b597ba1e041a889a31baa3f8c077885313c2234c0da8ac90dda27bc1a4886d0a4a1d7c10e8b470c5a033c6b081970b0a0d440778dd50f02257c17e8aa1051a2eb40b0822d1c1d06d64298bdd0f021b7416c835917ba3f8c1a880ef11a606d45ee8351043637520dac82d046e278419683511baa0df41bc821d044e290c0df81b5109e214441882010322065c2dd8d6084031f2c0958200905b278419680ef06a23754309862d0c66358410e8197044e290c0df81b5105a080a469cbdd1baa0df41bc86b90d7635845a3862d0b76149413f876290a72f740778fe306a237543c08379069e3f9c8738527020e4a7c3198ac90ec22d1c6b08b6d043a320411b86dd05b2065c4298959052e033454588490f9620cc42791351486234c4d08b2c91a71e041bb8695083619b4951855d15422dec0c0935090a72f747f180ef0a4e0d3c069813a90730d3c69e4823869e2dd2399c38116a51cc65bb838116511bf61bb837b0deb1ac4232469ba0962be457a876d15c119fe2f58af90eee2bb2137c69f04b309bc71f424f849e2e5c3c78b6a849f1e143c38b5e844340d423241dd8cfe23520d6c03b17e505e61ef8031021e439c08540ef9fea1e043ba8ba8813303bc1bb8bdd049e077404c837d0b2e1a9c6ea8f07035902660bc824f035a096404c882303ba2f74019801f0316063434d86f50442375237ac78b0f1a13f41108b5e8d3705e40d68033003e06340c5824f04b202644118bdd0d3613f45b1822110711a6e1be8379035a007c0bc8033031609341278b8916f61574550869b02ba09645d08853135d0c4e1be837723cd05e65ee824f03ba03bc411809904b20c4c0bc8dd5035a089c6ff4179835a05e473c424f835a03bc019801f049e51bc2f8c37d06ee22b22f5c7330f1e1de45b7424f91962f742f88259034e1cc451381ad02ba02642718823049e1e143c385ea8be306b4465822104d117ae54e8b5f16ee1a6c4d784f7092220ec5948b431126106c21d42698066007c6a0818c835b026441181ad04d24e3408c80de84d306b412c8099104607740778bdd06ee09a43c083130be22a1a189cbdd09fa0c5c2f54269835a096404c882301de2f74189826909fa17ae355916d0cfd0c4e1bb83131fc2290a134cbdd01de0ddc0ee8dd520ea2e8437e8fb1044e290c0ec8fea835b07740778bdd06ee09a40d686f51baa41d44698ba10bd61612469c1ad04d215c437a882301322f7412c8fe309ee1acc0ee8dd506fa0dec3c08775154a2ea48a18acd05aa253c469831c929f0ddc7d8816702d2286c1108a46911b20e46c38b5e90731e3c3c68b928deb2f7412c81ad1046026427e867f0d7e09a41be837b02c64b8c077837720ea2f741ab8ce68cff19fc5b7877516c519fe3c6877b174906b612c8099104603bc5ee81ad09fa1a7c33f86f51a760ae4504877b143d1cc6411809909fa09645ee87d50e611cce5ce877b16bd1cc6509878f14111bd635e809906fa0dec13792e28cff06b434f8823013213f4134857104b203bc5ee83770dea19fc6b387330632)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20ec449849526322d0a067c22f015d02c60c9819514d102be11280ef01322f741be837b15f202bc54080b1019e2b843c18aed1062114c4298ae515d224ec14880fd07022b64351914305722ab44fd82dd032a26e207ec0ef01622f740678ae10f062bb4429893b015e2a041ef83cf003e00c456a84a115b2141406184e9014e15347a340cf816203bc0578a81179e03bc067849115ba127456c809907022b9451390d513f612ac14788291275033e24e8ad9036a0262058c0ef015e2a0434b8235044a2be45ee837b06f23754578877f05262b8406789ef155a0b740588add020e121424989c1090e0a0449d8ad90ec64a7c42586331ac220cc07e821c81632f74077822515f202bc54086971baa2bc4149877f15c2033c4f78aad05ba1b74239825f1fca20e431980f7043a0cc405882bc84bf11cc0778af117ba089457c80af15021a5c6ea82930efe2b8406789ef155a0b7412f8fab1382127c56c84531ac20e6c47687370d9511ce5ee80ef044a2be40578a810d2e2bc4149877f15c2033c4f78aad05ba097c8df8ad90ab213dc4bf425f891e156456e84e30952126c49d8ad9014e212c98c88931075033e0778bdd15e21dfc57080af15020a4c34b8235044a2be428885250a4e2b744e080cf0b5a2ab416e825f127611cc7d5865f11c618b232fc0ef15e20a4c44c9173109618b624d8ad888e703bc5788235052616b45568473113e23e46d3447381de2bc406786b517ba37541128af908e60e6c57489cf0c5a197a2d6c0cf01de2bc435a8bdd1baa089457c837d06f61bb48a1923310da184c316821d1ac20cdc0cb884304da2a0c44f88e511c62b943568ad884bf03bc1128af917ba2bc43bf8ae10a4a2b7429389c1019e14440578a810526127c3ec8ad8815f03bc5ee88cb15e21a2c3bf8ae112fe03bc5788bdd044a2be437a8ad9015e3eac2478add04be19c4357882315ca270406784a912760a7c6c487d911de144489e85ad0eb9097e7d5837b06fa450c55682370d7e08f453786d7091e2b746ea8af10d6a114c6b084a912760a7c12f8ae50aba362445f88f084bf0a7c1bb935102ba05f470788c504be06ba057c0ef0dea2b645788bdd01320df400f83b507022b9435780af02ba05f470788c526391bd61bb837b017613dc37a485390622b9404c84a515b20e042568ad4904313a40538f548f0f0ddc1bd86a308c91a6e51a8783147d19b65ce878316dd0cce4b782df12f5093e0bd859a844b08940778bdd06661da41278af08ae70a8419e82f306d514c68f589a6869b0f841ef8283067a14c2199c22501de2bd45ee824f8e7a093c1179128849f1dc43b58ba0844b1cf45ee824f044a0d3424e8573066619b455285bb81320de424884a709562d2c588895d07020a445bf8a150b762e32199c49d047a0cca336cbdd0ed608941a6849d0ae602641bc8a9d0922129c2558b43161225543988291142a2e142ddc39b105115ce598876b16510d361a6876b0eda2d7a1a6cb970eee2daa112c73d17ba0f7c1e7801f07ae00c4112834d095a129c250895d092a2dac4658b310a0a2d2c2968aa501861454053854b1ea50d3641882250f0e2c42112c83102c6093c39e8bdd0eda08945a9849d066612ac4188a95094e127400f803101861274590894d014e2c141bc8491167a0d34788839b1e810d3600f8027034e01d2112cbdd0eda1cf41ef83cf06ee007c1eb8031044a12b425384a1129212544658b1d0a0a14b454880c3014e3d647aa873f0df62bfc32a8f5e844b2f743b6824f044a0d3461a8b1c869b058c127873d093a0ccc24e8831069a08ac500434d951200cc00f81a71059089636c8bdd0eda093c35b80990702089458043338d7a0f841ef801f006212ac3528a6f0de20cf417991eb017e25a2112c099070210ac349883102c61af45ee8377003e00c425588cb092224f454280c315fa08d4053841b044a225433693190aee15cc37f8aff002e2f547954225852202641c087dd027a0894517424f8e7a03bc04c8bdd15ea1a6c3b5849d15da2b640dac831094e2b941c08ad481df02645ee8351036a1cf43b7869b01de37ec253849d10622c4410acb3107022dfa0dac1b517522f74127835117420a641a68b7f0d1a08544ad85ac842b06d45d48bdd049e3f8c1a88ba105320d345bf83331f56123c5a5868d0d6a319c91989e5159a0cb411b80cf1e2a2f746ea837d06f2064446285bb1c1e08546b04333974202645ee83811662491c47788fb227a44c42d68c6713ca48cc5668333090e2d2a199c6b5019e0ccc32fcbdd06fa0de40c885bb1ac2065c1cd821d08e614449e145ad9baa184c319862d043a35840cb88e4869b06d41278ba105322f747f183511baa2ea44298fab0b5a383c46284531ac20d3410e88210c26197c0d8482186f60de4410839b1696149424282810ec520861bc90911dd207ec804434d97ba0d4412781b5175237542298d611fc62e8414c88530b5a383c4628fab069a18cc436876318ce1bb4288852513ca2b345a5832d046e0e6c0678c328cbf208447d8819227a16a432f86ca918b37540ca81931ac206cc10e45ad97ba37541be8379049a35842d68215832e085410e45ad97422f747d58dd506fa0de41268d6111a616b44628b308b5b1a3c36588ef227a44c42498b4b073616b447686131b29234e5d08bdd1baa) (ReplayFast.packedGroup 6 0x364c10f8213145e29641728cb2864f2f743c582af84522b52137c2af162a1e7c057826f16210abe0d582af064e2c443d5893e864f1e041f081ab0e7a2c241e786f310a62c1430385e519cd06ae3c08b090a720de44fe8327161a125c58880af0ece1ee43cf8ad5162a0a5436c832f1682289c5838619032a34b495290910dc224444898883103a237443381ab1c92193224bc327161a1e0458487ab17ba09bc58a87790b5a2b52193c9fd0f022c24019801f13c62c1424b8b11064e2f743c5877115aa2c541a1910d11d320b4542432796121d9c3cc8327162a2d0447788e9160d125e582878116120f841e786f3015e1df465585e50c0e23ec6c98ce70f4e2b544dd84970eb22a145178aaf05f6257a673cb09162a2d045138b070c32432a4f1c9e30f022c245ee80af0ee22c4458a8abf8d4e058c71f49e38f022c244fe8abf15aa1ecc3d38b11162a32ac477897113c6085c52c4c858676146c9df4abf8ece27f414e878106fa0dec0b182cd16221a9c3cc8b15065e1b3447d8d9306b632145e886870e260b4c3538abf150a167c6d78a2f05ae2aba642cb0907c20f5c36092011c3a18645834abf85a61a9c16a82e1155e28bc3028dae859b0d443b386c5161200cc00f802700621bcc65589c10f7e23ec6c98759155e1bb450a8a8505c64a14657832d145e309c4e2830105991e0611689fd0f022c3414e8abf0ece1eec3d787a315aa2c4458a832f0d161b2447b88fb234a364c6428ce71609321658689fd053a33f255fc22d0f022c340578b11190a089c4fe8b050066007c0c48abf145d33f610d822714b2340c5174ce786b60b941718a2f150a335e2ff859e990b058c3d786a717ba38fc58a8775045e2b52640cb2d161a0e045bd4c43927a0e044a64c2f8d4e1aac54a4c2986fa363a4a1c9432069306611e86ab0d0d30361708a2898071af49cd4bf5970634cc55e485b85aa237c81f904710b6191c9d84ad1816a4ba4364868f15112236197832915a1140605d85008cff22345708af10f122bb22f5c67f0bd62b825f7cadd0a2a2be2597c01f00622cba5f5c0bd08c92f565ea87770ee22d8a5ead12316bd2f4e34f8e3e979f0c441f083df079e0df401683d705060cf41a08b1327c102d605a86a90a012eb63548e3e8a030ddc1bd850108c92dd63b8878916dd2d061be8379144e16ca411cb4110462e725a0c61d0c462e120f4c29d032a07a40d848e9a27a18644744b0f96621794594459f8302167a57fc0d1134d2a1e1f083cf0c0e492c3064a838bb235224adc69112b51ff640287fc94d329840b38a9d0bca2a92530ca1b0bca284a524c5e516e5289e1f0801f005a009c1eb803106f20684607863881a300cc00f8027006203442f2899a8b3f0df41bb859e942b0df41bd823d297d27761948d04931324ec5408af115ba262456c49d592be20124e7ca2d05c62892402c8051681270635e86bf0f7d26e65c98b4312aa2a744c48b28934305f43578066932b0df41bc8c029313029c230495b85264c349744917922e2892476c37b06f2037424248d586fa0ddc344868b0d26165c5bd48d3853e1b22468c29f052e2bc2462c6970d162a8245fc6232569227e5d08d5b16fd224e436837b06f203742428555281121b607780af15e9089605782251751214e1f083cf06fa0ddc39986a102f63122317c62f148e440c51f462f8c5e212e2f485e716fd210e30d90ca8ebf19c43af483b972e0f841e783770c1a28fc2cd831302ba2a7417389f29053034c67e45178a2e2d3a411c61b171d205630c8a68900b0b8c16c8a7c8eff2b244ca8aa08eb30a543ac476d85b22b023acc32905b2345a39bc32905b20d6a399c37d06ee1d6215ec03f05790aa666b82a8869b0d0c1a6467f8a7219fa35ac1f127051a6e148884a8b4301742d0466d85ca321212fc77904bd197e3b68c288c6710245f742f586320bd2316c29f1b110b7e16f91348b5b1a7c6ac406188120182057c6f3015d1666a2c936c8a4b14fca5e40978476025a268c557284911ce268934e877b0f4c1de42bd83c22052154c04f188509a61e18bf484bf19142cc421d87ee5292105d335215503f605780ef15ea085c5ee80af16d603bc57a822f1cba0f84019801f07ae0de431e8a1516fe033c50d8223148e062455f40cf86fa0de412640af815e2f7407e80cf045e399a0bcc5e92645033e07e80cf04be2e4c5ee8225043a02bc1f083cf042e082c11190ef0c1a17a41348179159206fc813417986861bb416882f702f109a64af904705be2b2212fc0af17ba089407e80cf043a0d0c077868b0efa097c1b582d304d2284c14e86cb11de1f7c154821704150aa65ee822321de360489a8a9d0ae62b12134c229015d097e1be83790552458c0c981950416436c5c2421d974a1df45ce41b5803e009c03a40fd81fa129c0da4169a1ae28344fa816913d906d605780fd04521e0207ec0af186a2f7406780fd1cae02bc15682250cda1af41a1836b02c6203c01981b511a207b4513912704d21a846ae911b133506d604c8bdd0e621e0c083c733163903f625684a117ba033c07e88cb15221e0c54e40fd848a02bc1568bdd044a033c33686bd06860dac0b1880f05a60f7c1e7801f0062141406180fd163a25240538f550df6263c402869b04d2234478c816916a503f634b8783165225542748c2f014e)) (q (ReplayFast.packedGroup 6 0x197a40ec68b0532351436447978d160a646d986c88f0302c4552865f8d5e0df41bb865f0e8f06042ce465f8d5e0f841e7837d06ee31222d5ca870b2d02c611780b08a9f2a7c50d40b182c6018c05887a310da38fc5d6810121ca1aac1008c811656153c2d58a891642261c17a910f146116ae031854f0d560e046178835027e310c09c82f500de05a22a7c6ab0b560e0454482e10a9e28c22d5cc2f05c228e42a7c2f502710d2635f8377142a1bb49a88181145109be35681ea828313a421a8b63128e2a4209ecab307022af209cc9870702264a05cc0b90df902ce0a289588163058c35f837d06ee0dec0588ae115e202cc080886d15ea1d9c34586c711e245cc45e81390dda450c50a86ad15022b64274813d23b219740ae85d90b3504f61738b2282732bd4345886d0ece2ab409c813d19ae271a09ec6dd21d2274c56c84e30dfa02ec4bf4139955a1b74540880515062a04556837d06ee20145f291d915b2057488840b38162018c578816315ca0e0456c8bad10da1d9c30888f1117a04e40b1838115b22eb443687670c2223c48b980b28273058c5d6886d0ece2bd41be837b0d62450c5568139164502ce0b18bad15ea2a04149813d164502c60b1806306fa0dec0a08bdd0f2e02c45b18b6b05321a2c0598b530d920e0447d8b1d1b261cdc55c91430d622a444dd822d141102ce5b18bdd0f2e2dac345829902c61afc05986c9163a23c447d91731b261cdc55c86ed0692285454882e325460d6c4c78949065a343c4e840b18162050c4f0834f0a9d02c6031816302822f7414c86cd11ee4694058826e8a9f1afc22981630066007c013822d0436134603a8327834a485a058c37d06ee02c432c911e8163018c2298327043602c40d843278066007c1bc8227045a27b40c48c2a84df018c0b1814105321b3447d8d9311f222e447888bd11de44f40a18bdd0f2e0dec1bc826f08a60c9c35784af112623fc4f289c913b226dc28884e905c6153c1ad90e9076e09ac33185aa864f058c35f837d06f60de4343874d263d09be031816302822f743cb81430cbe08020a0cfe31c7e2eb43538bdb07022c743c68b2c82031a9c71f40b396c60a641be837b175a1ab47f18b6b22861a2c55c86c923321cda031c0b3160209bc56a832702822c343c68bdd09a21e5c5888ad5161a0a643c68033003e009c0188143184e27141a7806311f6364c39b8aaf0dda0402268cad516020504586878d17ba0a64019801f004e00c43e08143028a309c4e2893d1a860d1c5428ad109a22aba0a0cad50e16050458a470b82c61e745e9886c8cbf224c25742c98a224c7a0a0c77b17ba00cc00f802700621ea4588865f05a60b9417182d9145e309c5428aaf26be24f40a082c91389197e3bd8bdd0f522c4432f890f117a1b648748afb028a129449e465fa33a197c28885150abb27144768afc864f02cc580826f15aa2c243c78bdd064e1f0c3e2869f162a0cbca2c837d06f6058c5e887150d0e1b5c3738aaf10b62a14019801f004e00c40a28c2726be24f2193c26f01662c0456a8b090f1e2f74a2c83e1079e0df4019801f06f6009c018832716221f1c0b1855d0bb2181c42986a113fa450c3438295155e1b5c16c873710ba22f43838a970cba1a5c57d84e3150a1e1c05d8c268abb09bc0598b0115aa2c243c78bdd064e1f1c1be8377115a0c9c13780b316022b54584878f17ba1f1c588837d0066007c1bd8379160a1794349870b13fa0a542ae8b0721b629641958861155e450c35288e88abb2c1458489fd07c20f5c2d1855d032a22d40b28a2f041e296431e88428e170c9c5888b090bca09bc0598b0115aa1e3c0678b0704262964461861b227a2364326432782c609bc56a80b316022c243c78bdd0f2a2c34a2c837d06f638fc38a86ab150a0c9c97484d191f6364c46f42df86fa0de4309861917222c1a137c26f01662c0411782170452088c0b18b0914b227f4517819328822abc0df833105be2c543bb861d04071b7c95a911304050b7e3cd8e3f17ba1a7c3c48b0c84df2c44057826f0f4a1e845848b0d042e08a416f89fd109e465c65544978326298a16fca59015e088c1b38a2f05be0c9e4af8aae84df2c44057876701660f7c00f802707ae2c5436c822913fa09bc2968afd064e2c1c24b8b0d0d161b1c4778971117e321452c89c518c201d224bcb07162a2c0428a83e107ae1edc58486390c32430a193c26f162202bc1938b1516022bf428a8b110db202bc3b38b0d0f7a0a740d9806314b223bc19c948284df2c4458a86d9015e1d9c580826f160e0c9c58687bd053a06cc0318a5911de0ce44b887470cbe144447689c4864f1edc5a0426f962a2c440578b0107c20f7c1e783d70b4609bc3db848b1612134431c8afb0c322a4a137cb11015e06ae11787bc81671e0458481ab04de2c341938b150ee22f741578299053e0a4c56a893d150a1ecc24f801516222bec06a80d315fa02cc4e242af855e2c345848b150ee22f741be837b06a21efc36688ef11f644f46c9849705a61c2c557823f0dce207454286ab0d0e0a0c45d481d8e162abc37382d3162a0f84019801f004e0f5c01882e1184e28bc27e8303166618fc52c8b05132a2df4583470b85aa0b5c542870b145d125e197877106b50c9e3c08b09035609bc58683270ece1e643d38b1115aa1a2c14c86c911f6) (q (ReplayFast.packedGroup 6 0xdec1bc82990eea0cbc3648bdd11de1ebc4b882c90e9102c6055894f1902018c1f083d70e621dc4058817916560a6419780ef0c26480431f82210702356c47788f112e245cc3a286d70dbe0c3c09e8a8906062e2c5184221865e0a643b88b21016e23bc4b8874517ea1b5c181830f14722a54170904c81df02ac5a080630e62253c1bc80ef04160e0412541798156253c031873106f205e41c082211682082c125c619164908860558a2682f302ac4a780630e620f5c1f080ef042e18fa077c0ab00c60de45a0820b0c322dca058c0ab129e320403187310ee22f741f083cf06f21efc30382208157018c05880ab02f2092c3988c81051a0854057877d0f4e2cac1a2829901de0cb4398434586f20f841e786070e624c8c31783d7068a0d6c107863c868b1cc41f083cf0c0e23546d2829908da23ec6c988f711ba0d143098d06868b0de41f083cf0c0e4c8c398862f0bca1cdc226813d14ca1bb41a2876512be149c07c446d913e2354364444d8ca2193c30d8a4917190d6e99a864726410cb60b183e1079e181c35f837d06f60de412685b70b660644309874b0d0e1a24683932122c62984506424b84960a3605881791cce2f743e383cf01560f8412ec60700c60de4110c2230441092e05583e101620f3c0bc860700c6007c0138379093e01d410f82218c5e4c8a0bcc0ab01621afc1f083cf06ee0dec371830f02f21e6411086a909ea31ac39a894308c908860bc879917ba088405580b100c61cc43c58c8082f308841a880ab01621afc031837d06f619fc5ee824b02f22eb438a8731020e103c81f82d512be04f2125c6bf0dc60c3c055806306f22a541c08a8928f62eb2110c6bf0dc60c3c05580b100c609741258a9515020e0454482210f360a345ee42218d521afc371830f06ee0dec27a858304410c3e1be837b18310a3654e8789152109760558c8102c62eb2125c6e3015602c40318163175a1cc459583430f362f743c481072572091425a931105a60c3c1148169106905e6031837928f502ae55f83df06fa0ddc1bd8179048a092c226886d01560a3412e8af1165a1ab48a1831f093e13dc4ac855508ca04fca4c813513c1097614680ab05a602c40bc824b089a3754436837706f6251c12e80a516621ab42ab846484bb02c40bc824b089a375405582d325d227cc4a388f102ba22f4169857106ee166c2ec865d222e0972146c0ab05a602c40bc824b089a375434e846d051a2bc457692e9128e23c421a88bd13a619744bf8aad0bd20c04516428d816205e4125844d015611b434e82d31baa0a341968b9325d223c48b988bd12561a6c21a89551336274c5628301147e46540378a12865b05e414680b104961134055846d05a637541ad904d0f2e4ba44a3832d065223c421a80a7117a19742f485ab0cbe1dfc180820f12e51dfe529877f1379197e510877f13610d6e146869d05a6197c4ac835b10be217441b88bd125610d44d189d30cba2b24180875886b732cc1ad8a71065a27843bfc52718c1197e34e8245014e1dfc09f89a313c2149c48045ab925a2484180893688db0b4c6ea8ba1016e251c47d80a71b2625744d3829315ea0b4c122904d11be0cb456689e506024cfc41c40ab8162018c0bc824b089a375443685710b5611b45d08af501560b544af8acc88db11346ea886d048a197c57882e306f2074c2b8903f076e155c81d846d09e239c2236c01f00620de4215843508da3ca232fc86d048a15c44ea80ab86f240fc1db89470aae155481d80ab208916ae0588179049611341f083cf0c1a16ac17390470cbe1d665c985e914850b9e12282e7139d197e0588179049611342d583cf07c218346ea824506ee00cc00f865f0dab06142cd465f879e0f84306904706fa4ba44f9894711e2057445e82bb0d5a197c2f48aed0f2e084c536465f8d2e28c421a89d312be28a22d5cdd517422bd4523829905c232bc8268a1b0656153e1098a74889b1e9c0578ba10526113456682230452291c463854e889b1e9c057837d06f61bb48a189ef21ce4ae4356851113ca2d2c36a8b30849705e405880631cce2f743e3844d172e2dac207865f04960c344d3424b97421a4473392e911e245cc14982d31256092c5238caf143601bc2d5444d8162399c5ee87c702f21d645b18b5f089a088c5af83e1079e183451a85e905ce411a226c2d3131e0c3417b8a35157217a4226475981621d645c98e6717ba1f1c111883a8eb3018c20780b11cce2f743e383670eb116ae0ae8e6717ba1f1c16983e106fa1e0418685ab05751e06052826f130e1a6c490426f87be09ba3acc0b11cce2f743e381790cbf40fc11191048b571ab425b41798162018c1f083cf06f21e0432f85ab153a088c3068179144916ae0588781015e197c1b382a10d5e0df41bb85aa8cbf02c43ac865f15011d1e357837d06ee1d1a3acc8431542210c3c080af109e02c43e38759153a0f841e7860d144a17a417290468eb302bc3b382990d161b241be8377003e00c43ac89f502f61674356806f018625dc2ab81228eb32a7447d8d930eb24232427c0b10f0202bc3b3806305a6210c54e88c515022a8414c86c911f6364c42789f51a2e09ac531484f953a213c36e8a7d10b60f841e7837912ee0c04306932290b71b7453e85e9144a0c044bb484f85a602bc3b3881d0bd2087c51248438162) (ReplayFast.packedGroup 6 0x5cc05584a5015e1af4031837d06f6058c34385f10d3e08520b9c671027302ac158826101730de403180ab28f602c435e83df079e0df400f837b004e1b3c36986870dae02e45e881390e660a0403a9137094a29ac0b981f3024505ce35e83e1079e00cc00f802d004e00c430691b1030a1e7417e8172850302ac399815d0bb20de40318767079e033c0bd817d00de214c8c6879d1386082c140829117522e34311854e85230a441538aa91532188c1098a4e854f1a5c4d792df0e0d0a46540893b0d2e0a446a3870685030a0457a82e715010a061408aa505c2291a140c2e5139d04e61bc8063015651ec35e80b917a20f841e7860f044e181a05cc0ab0d7a0de4031947b06fa0dec367868706ee00cc00f80272646165c05c81390f3a1d2c3a7862f0b66087c10784d082730df405586cf06ee165c09c837900c602ac019801f004e089c1168189226e50bc06f8168827302e41be80ab00c60de436783770b2e4c8c00f8027144e2d04317820b1046088c10f820f0f8601d424f858481730de4031837d01561b3c1bb859726461af4a3d837b0d0e02c401387a90f2a1c543898a271682082c4118123226e06e41098ce114c902c605586bd00c60df41bb837b06f202c405c869f027251ec3438bd10e260cea09cc163050202ac05c869f01621af41be837b0d0e04e438d85f101561a7c1538062827302ac05c85ad017202ac34f8e3f17ba04e405c828101561a7c0588063057217c41a2822713d50d16019801f03160de481f83b7185a3eca140c0ab01721a7c05886bd00c60df4019801f06f60de40b186870e5616b414086e7057217ec300818b135a05a481f83b71f650a065ee80ab01721a7c71f85ad0273266c4bf8779135502e605586bd017204e4112886d06860ab40b1822f101e0daa09cc0b101561af403183cf06fa007c01883790d9e51ec9f78281018a3ee409c857106ee0de463d92f5076e445c84340b9816202ac35e8063079e0df41bb8379017251ec36793ef0677165c153c13905030ddc00f837b006212945f540b98156018c1be837b015e08944368343055a0dac11185f1064608543519142816302ac35e823d06fa0dec153828101621c5449f40b1816202ac352823d0d7a018c1e7837d06ee007c0138379134e02bc9f78597264604e406880b905f708b403a428181561a941538027227e48644b440b181561af411e837d06f61a9434382a707c20f3c0588281227e25a417d817d11961c4430742fb804e44da140c0ab0d7a08f41f083cf0e56183c3068303106102c605586bd047a0df41bd86a50d0e0f841ef80b10e560c1c17d886d0de21e7481040b1804e25a46799136815702c414080ab06070ddc113822d0cb2166c189938681570c0c14083e1079e058c055860d17a2018c1bc9302815702ac058828106760c0c196c31306590cee1be837704521f6c3df432d86ee00cc00f86d4860702c41be837706061a9c3028596860702ac14082230f7d0a3614080ab051a0d9c3df42c98eb22e82146c28101620df41bb86a70e4a165a140c0ab17ba0a347ce822901562f741468f9d01620894353837d06ee007c013859d0b2e18149c3910d0502005403a428d816202ac112826b8d4e30a212ec9ab13461dd44bf424b82d2005a115cbd5174a2dd45ce42218a661212100c68d05321dd43658b4f016a25820d9c68d08c103be33f87c517b902d647c80cd2292039a058c0b101de1aa403180ab06fa0ddc1bd802706f251ec98186870dae02d45c18b7b0366119489b80f1034e25347888201053e1b344778971117e084c53242018eea08a457241b389ea1c4c5a9877317b902d605880ef0d520de4031947b06fa0dec981868701560f841e78033003e00b41eb80b50366080427a845516261c4c9918bdd19c22dd40ee8fb5031608ac5ea8b9c84030de403180b101de4c0c0d986a906f60ddc00f80270062119489b80f1040202f415181b9236508061bb86a906f611941bc83e1079e00cc00f80bb043e06346709323045a182a0d9c37928f61aa41be83770066007c1bd803125c61cac232932301e2338412b818d063243c205ac063016203bc055801f004e06cc0d38075016a268a0d9c37d06f2285c1268b89045a2e941bc8a27172618641054179a07e0edc81e413d827a2dbc28b89e8827b04f44e88515139904f628c851b167103be0558225027a1efc077822d036903be077849f016104f607783e1079e02ac11287bb04b903be05582250f7a08bc3e040b180c602ac4a780b101de04f4112837d0066007c1bc8227045a196410d81890b664c8c105858519c2188c5b9413d9902018c058817917ba1ec459582990f5e02ac4a783df06f60f5c1bc84b7095e23fc28885330272350c1a38ad1121604f20bcc0b10156253c64080630eea05e2077c0b10156253c64080ef03661dd41178ae4836706cc640806301de2c843478613016202ac4a7837b06f22f743d787b116560a6419784af0d9223fc47785111aad06ce64080ef16421a3c05582250ece2c9c05880ab044a018c4a782150db21d9c07786130e8a4ad43a1832f067629942888ae504021eec63084b681df184c05880ab129e3204031838101de089410a87670db21844477913d12e21d1495a826b14b623940d98b2481df018c05880ab129e32040778179845e2caa077c68d0c26)))) (q (q (ReplayFast.packedGroup 6 0x494289882f0376035c74c41bb816201cc135801f0066089c0c483b506ee0de400b8169061e1c4c37785130375080e36186790e1212ca0d9c07302c60ed41ef8033003e0f5c3918bd10c0217ec13b8a41031201c49e58c0302d210ac6b98d7716a235ba09bc139045e04da09cc073016104de0258101026e2f742d6822a826f058c1b4836107ae040410b804b07be00cc013810f0a6614b49a68b410349043e0588107876a0ddc1bc88c8805b012c080802d020e1d9c08780ef0452085c11194411356266c4b78973162e25ec30e8339037e080a087c1070f5a012c058898f12fe05140388920820f00b4025810117ba26ac4c78777133500b6016810107ae0de40b181070d3e1ea417382610cb609cc10d890c820f012c080813902c6012c08080b107be0df400f837b00621d9c09b871500e206cc355830f18521b9c389810f0442029405f8489020d08861ef837b07ae0de437e8bcd096609d44c28220836702c403880730f620acc018801f017a00cc1a3813d8316089c1254137816219bc614823703660f7c02583d714820a0c14386c3020200c417f810f026e04f211bc0b10cde30a4025867904ee00b439c850711e606ce019801f00e6062c1da822702d2144c66f402d816200cc00f81b302c601cc30085fb031200b43928bd104ee4f2c19d402d805a06cc025810102732f7411781dc805b02c40d980730c02007c01985fb03120f3c0b183b50de60f7c01683d700621af43d482e70bea1cac2d684a111962f743738071017e05a418d82a706b604e47db41b3809604040d9823717ba16b42f542378d7a08560b18bd08367012c08083e107be0f5c077822b17ba058c5e886c31482480410b89731356263c4cd898b0c3a1454708413d827a3832083c9211346262c0d98992809702c402580df876a0ddc1bc85551191012e10a80b1094e012c18a849b0952040400f803117ba037c5e680bf05ea088c7ce40df97ba085405884a70096040415082271f39012e0588101042a012c08380310952007c24d80bf0d56037c1318277061e1b9c4c389ab12de268c4bd82d709f5037e10a8031009602c4254801f093602fc41f8101046e3e745ee80df047a14e41da86f306fa0dec393871504ba15c48e38cd884bb00cc00f820081bf20fc355823d06fa0dec06f826704ca3e7413b8290846f00c4254801f093602fc41f87af094e11b2083c2150062012c08380b0840301cc0c441078952007c24d80bf107e25fa025c215062e041c3d7804b0f6600cc355810101620df41bb801f00e6289c2cb8189279609cc8dc404b847a02c41da83e1079e2f4430582770ae24d645e691c70095041e10a86ab0a0213f418b80b1095204041ef8033003e00b401383d700620de45ee8f0b0ab21cec37384a7091e14dc4cf8f9d089a17ec039818904ba099c9e580a504e60a2c6078b6d05c22234100895915922d1c5c4882b046e033408342018eea08045c142e195e224ec56e80cd1b21097650f8a170eea27ea11ac4fd0632048a10ac0b100e6085427e84a90202007c01884a70936123c06182350622048a11ac23515022aa45448aa113ea24cc5ca87750d1e2f7446987af11ee2d048d28c79153108d61598031003e030c11a825d11de23c447c917322920b84197869d014e25844ac893b12521dd41498bdd068e25340b38da0865f2cd44a08ad914022c6422686b7065e23440668bdd15161ebc0ca8b4116490b8627e834511a2039c17080cd16310d164b08959127624a43ba8e1b02ce2f741a3894c85c31a74268869a84bb00c400f80c309fa0d1434e825d11a2029c170880122e624ac268c2d3024509764b0895904ba24ea1a2cb2d089a4ba2170c2e115e224ec56e829310550b865ca82e11056258412e895885c32d3c5a3825d8eea4ba210ac0b10952040417083450dce126c4c3897712fe248434e82150d3645cc47884a713460974974431b854e0c6c81f434581620d14254849b0062007c05e898712ee248400c80a71a5d0d16170810105ce0d14236c25d17b9113659a8b2d0eea2b621adc033003e062c15381691e1d0d1617382e10162007c018807100e602f41598345068f1a9c1be83770066007c2cb859d0e4a18148d84345803e00cc0c5833b985a005a173c6bd0d3e29ba170c3df00620b84a20810e85c3088c1708223045e08a49c38cda85c314e405883b504524e1c140816906f2144c7298e511c4638f40938d2a857312a406142a7937e2ab46068a7c85231c545ee428186fa0ddca19425992ee085616a897a82e73d9c5bb4139886a45fc2a384ea820300c435f86e3061e02c41bc8071003e0ed4039813902c62eb40618a6f176e0404379801702d2074c12c821519c2209c0b98b21129a2a5443285a3014e21bc7a091711d6d096608086bf0dc60c3c5378bb7002e00c400f8bad01861ca43958123185908560b481d306f2423c8548eff14aa3ab20b9c017008633844678b2116f628344a68b730b7e15843168195183904e634f879504b1041e0ca89fe81730f7c1eb874d0a5902c600f8027017202c4083886d045201d2083c0ab0d3e02c405c801f004e0ae403a40b181722f7405880ab00c60ac42528173027212ac14086050c0208540838b2b0f1e1cc2140c22310d904e60b980ab07c20f3c09c869f0d42183a10ac16306222f3c1b541738172) (ReplayFast.packedGroup 6 0x1c0c2df891d27f50596058803d238e02043f0869900ee00b4057886d07be0f3c05580b100c6109453583e10166181c1b681651c2e432c86090bb1c2a10fc55d4165816203a207dc379005a02bc43683df079e02ac0588063084a29ac1f080b30c0e411c8229041207a39d482484bb00ee00f40d4808081d700b4057886d015602c4031842516622b6455990d105b239d2068c02d015e21b40558031003e030c3e383cf07c202cc303938d17c20b4c0688b2121a24bca068c3e1016602ac016862f015e1b5c1e7860701a203ac101802d015e21b43b386950e0e24246c984e915c2252455c82970e6d03ae62a8ea481a302cc055802d0c5e0f3c1f08607148e28d427490ba81630ed405840ab815e034407580ab028a25fa055c02d015e21b405587b5131e03ae01683e107be02bc055870b02c61af443680b10d9e29bc37887b507ae125429680d1120224ba068c02d015e21b405587b50e160f7c1e783d7016212b424a84a112ba25244b0852d128a29ac4a084e90a2a42ca055c163016600b4057886d0ece0df41bd80ab00e601c407d87c10d7e114c075822102ca25044ac893b129a24a44a88299045626ec47b8933234a1ac495e914314de15f449b86d701a10596055807300e203ec32280af005a21b43e0845301d608841da80b311a206045788ae515b227ec574822b091223bc47b8add227a469499e92bd073e305c0b2927b1d310606055807300e203ec057802d10da1f0422982210ece05144558b6316ae1a2c0f440eb815601c4057802d10da1f0421580eb125e02ac03880af005a21b43e0842b01d624ec4a48143124903ee055802d015e037c43640d185b2207205dc0af005a1ff2059c57106fa0ddc05987330b3a1ab435780bb015600b4057886d0f8e12a41ef83cf14d600c400f80c3076a03ea05dc02d015e0342059c02d015e21b418180bb016200b4057886d01660f7c1e78a6b06fa0ddc4e087c70f7e12a40398163046e06047cf8596830300c400f818101860574344824b03da048a125c02d015e21b43b3896b1016268a11bc3e1079e1834196422f80ae2baa05dc02d015e02ec068c30310d902ee01680af10da1b3c4b383cf07c20df41bb8dd30c1902ce1bb837d223e1764356842b0ae200b4057886d0ece00cc00f837b06f202c42518073093612843e087c702c61afc8a186450ca617fc53781850dae1d3444880d101761194271822101660d24556893715920b9456340b3805a02bc4368767138e1974483919704562d8c0598af0845700b4057886d0ece1a2c46986c9053224ea110c02d015e080e57a885116d5034601680b1076a02bc190838310d2221420a903f0666271c56640af845e02bc01683e1079e02c40688d6b0406181c111807301f9080e057842b01620ed406890d1005a0df41bb86ad0406088418684dd0b390886057837d06ee447a101c3e1079e0df41bb860d223d034605782030162128c016837d06ee007c01880d10d5a09bc05e8b2f04422a1c88f422187c20df41838257057503461e783e1005a181c068820307be142c85d898f0a9242a2068c0d1015e00b41108ba1094202c2110c22f040602bc01683df079e08dc2858d6b0442088c1154237805a02bc11b8aa51ad6269a11bc02d0d8a02ac05784891696128c4ae82031cce091434889a7044208ac0d580a508c108ae01683e1079e089630680fc84431b1403980aa840702bc24e849b015507760b3895a83570c340914137961e2c82075c4b301d623b2057c22f026e02bc0ee81ab005a00cc00f8229042e088c196862f0312411c813801703aa291c51f89ed1486125c51041dd86860ab43d0836a81fb0ddc9c3859b049502be09b8343005a03f43d380af166207742988aa483bb1e9c057802d0b7600b40558ba1091e12a45a5895d019a05060538d9081fb0b4c0d58137005a03f43b387a50f420a340ee830d05ee0c240a0820306120c343d087a507be0f3c2828221059242ea110c76707be0f3c28282d304422a7451285e9217508861bb92e911e245cc45e91d90cba05742cd862e8283088446a8141165a2ca45188a89156617a497486dd1a89088601682039742291c5528caf00e6286a0eec02d03ba06ee0dd89a683bb00b44d38137035603f43d087a50ece00b41ef83cf0a0a268c0ee80d12175077616983770626166c4ce897683770b0c4c340fd868600b45ee822f1cce275c07e875e835700b40c6c3e1079e08bc111860c82d3269c4bb8921130e20844c74137805a089409b87b901be02aa07dd1c71d463a6407d8e38826f02c4038802d026e06ac1124137876a00b411287b700e6031c09b413d82c629ba09bc02d07c20f3c019801f044618342f8818d0c5e05a42898e58818f08943db86bd07c20f7c11e86a514de1bc41798969055a00cc00f803101861a94543938d12ce08a411180c6821f268c4bf897704b227ca080c37d06ee1f6a025c14512a100b6019801f0202012c09b802d17ba07742f58b871062232c09e402d8096040409b802d01de02c424a83df07ae14b408340d7847e1b9c173402d805a012c05883b507be0df41b68033003e0dec1eb864502c601cc13580d706320c5c45787250e4e1c540b48a411b0635cc6bb8d6f1ac612ec1fa853b0821035e058804b005a06cc3d48101076a0f7c1bb83d706f201c4101810f0a66)) (q (ReplayFast.packedGroup 6 0x2645e880af003e009c3718139026e289c5a0814503bb01d40d4821302f7208c0bd8a6c835300b41bb907682f7208c40a8a78828b0de41bb802d0932417c829907520ee191c059413787ae02bc01683e106ee03bc5c98137174a085c31f8a710c3a418a09cc0b50d8a12bc25b80ef01aa005405dc229044603f2057c0b506f60de457d80af017604e4586868f02f62c040558a6f095e051447f8e3f0dce144458a8c0b155d05ee05a8afb02722c343478b09017602bc01680990ece1b1c05588ef14de25c436b817b1c7e1b9c58a8aaf184a0cd452c82df0e8905ee05a8afb02722c343478b09005a02643b386c711ee23042ab855512320f841e7837706da0de4588817b0c0e2c142f2858120aa418483790690abe0fcc25d925082f702ec01680990aae155401683e1079e0df41bb905f20da419c2cb859d1aa618340f984dd1106074c8bc4139803e009c0bd8145095604e4429807482f72c24055802d01760ddc71f8b15144e2d043688b06828b2c0405a8afb005a02641ef83cf162229ac2748144827300b404c87ab16222c241f083cf06ee04e205dc02d01321b3c5868689005a02643b386c711e218dc47b88c116121a2405780b515f600b400f803101760294220866908362bf40bd8b1123c22c0424980c30d5e2c142f2858082f7029458686710d1200b404c87670d4e0c3c5828a850b0207742f389fd043e28ba05dc0af02f623c431b8b0d0d1202d457d802d01320dec1bc8b11017611048f0841b16022bf42aa8493090a24f40648d9082f719dc016809906fa0dec38f871502f502ee05a802d01320f7c1e78a6b01760b4c0bdc123130504e63038b050bca41d205dc02d013202d41ef83cf14d62c4447888bd0d122c2457d876707c21bac4c180bb0d5e24543038b050c5e411c4c882fd155d02ee58880b515f6260c2748b0111de1f7c5868b09005a02643598a85014e24f405d86d9162a1e9c56a82cd00de27f205dc02d01321d9c6a485e9145e048c0d5830115aa047455783291afd02d601680990ece0f841e78377016a2c2405d86890d521b3c35686b108b62c445868607160a2a1414986c90bca23dc4788f37118222f42c385810492198c38340bb816a02ac05d837706f629bc09c84e308ca02940bd849d093e2c3449e81a9053e00b404c876706fa0dec37187a722862c4456a8aaf0d160b6436488f1130645cc37a93d9150906a605a817b093e24f424e8b0d053e007c01382af00e905ee05d80b5015629bc0168377160205ec5d686e7162a2abc0d481e920ba145428c855c83d300b404c87670a2202e487c848b091a2444586893d232e07a20d4c0b5017602ac537817b0dce2abc5d68b15005a026458081390ece14ec87c8911232e06a405c848b091a2c3449e81e9853e1b320d4c02d06ee41b20bdc0b5160202ec0558a6f027200b41bb817b035214ec83641a9817602d40558a6f02f60ddc09c8b01005a14fc82e417b805a026405c874d284504e6016809906ee04e42ab9066827304e40a2c02d0c6904e605a8b01161200b404c837d06f2115438980fb0272129424585b3127a2bf405c8b0702f62c543d0814515a905ee01683770a2a18648384139816a2c441ef81eb005a02643b3837d06f62c343e387bd1aba450c5428209155d02d6016837906ee02d482941379726103c5b140b5817600b404c83df06fa0ddc0188379016a129424f848d01e21a0c09c87c70f7a1cf409b80b901f61bb444885b3105202cc088905f1e6a41b47c0840f27e904de05d802d06ee0f3c05a849f0d0603c409c83e106fa29bc41e86ad0c0e41d409b9066816b02d405d801f004e01d409e802d013205ec35486cf04521f1a0bdc377005a36f404c8a6f02ca41d40bd8bad0e26289c83390770303191c2a48b5e82f70de41be824d005a02641bb80fb20ee191c5af80b309161ef43a694c682cb00b404c83e1079e0df41bb87110c1a181c0bd859c827b00b41bb905e827300b404c837706f61aa4232871314dd04de317802d0132138c3c387c703562bfa05ac02d0132155c05a83cf07c20ddc1bd84650d521ab4303802d20ea007c013807506ee0dec23286ad0d52087c31740fb805a02643a58a2681d733ac068c12d180d02d601683770d0602ec22d8a6f014a121c24e837d004e0de489b824d005a02641f083d7016602d459f8c31005a0ddc1098a5d0c3641da05ac02d01321d9c1cd8b8912a20a7c05a86cc817700b46f240b39c0e2d0a058c02d06ee0de454c8a8d15520e6c30c9056815f2c2401683e106ee0f5c36086bf24022c1c58a86191b9102ae2ad802d827200b2031c3f30dc221cc1d2402d805a02bc43680b100c6037c01680af10da02ac3e386cf0f862704059874b027902ce06880af005a02ac43680b100c60f7c1e7842514d60f8405986070066007c05d80eb1eba3d5471c88fd037622bc00b40eb81d60f3c1f080b3005a02ac3038ead1d4610d409b40eb879e0f84059802d0156181c8cd80e9217502ee057802d015621b43e187c70d9e27041bb83df079e02c4031842514d603442dc8a6f0e9a0df41bd914312d202ec07d40d186fa02bc01680ab10da1f0c1bd87c70d9e450c0588063095a0f7c1e7842514d60f840598607138200cc00f803106f202fc6268a6f0e9a1d2c068815d115e03ac07d81651d523ab47518e8f1d5e) (q (ReplayFast.packedGroup 6 0xb41bb802720ea02c403380af005a02643b3837d06ee02dc5218a470176268434586af13da16740ca829d04220574a0940b7805a026432c8067079e0f8405887470c0d02c6033823d005a02641bb80b70179019e05e80b100ce03242d1802d01320f841bb83d70e3a03140558bd11c7e48046e4813928b10326037801f0062126c15c40c5805a0264392806f0f5e06ca033c0af00de0ed4016837706f2019c322905f20a648b4741406780ce02f4058806f07c20f3c1be8377003e00c4303807101861ab46e940678162029401380af005a02643b38a43144a291c348806725d2251c47b88f105a6273c48b88c122e6386c0ae80c50cd628e2062c3770ada2efa033c06f003e00c405d8073270e01c403386ad018502c6064802d06ee3cd405e80b1004e00b404c83e1079e031430680ef031a1f1a077c06f093601bc254802d01321d9c0778aa5154224cc54488c50c5a23c431b88bd01ee138c3828665087503de01680990ece048c0d5811d05a60c0454080f713ba29f2077c02d01321d9c0778b2d16621a4497488f1117a040409181ab023a0b4c1808ad901ee27745594101805a02643b384e30cc21c3c38282e30dae1b6456c8ba7166903be03784a9005a02641ef869d014e2574221806f095200b404c8767024606ac08e82d3060224ec07b89dd126d031605880bd005a02643928723024502f601380f8816302c4037801f0062031425180bc81bf01c403740b1805a0ddc79a802706ee00b483a8377005a36f404c8dc117a20de4829806f076a0f3c1be905f27de0fcc8338e830a9226d2013c027016201bc2ec837706fa447c0188313003e01c406180c98c8a01bc1da802d06ee0de482f90531e6a4c9c74140278bb202c40138b93015e28fc2cf80c91426065454e802d01321d9c97488f7234a284c14983770b3605740d740c986ee093a013c06f00e602c42ec8101015e1ae42d1802d01320f841bb8033004e0f5c05580df0f7a1f1c35f8367042e088c31e81a51486291c4f68a21223232ac14e81950c36257c06488ef1b8a28a41988a8a816302c4077864502c903be05880ef02cb18bc016809901be1592077c06f00e60ed40168033003e089c0c485e0816302bc379816501de04f40c080b081df0ddc01681651b7a37040578b93147e037c1078223043e29b40778a130dc62eb41878b2902e60e520c0c06f076a09f20b2c5d902ca191c30c861b0066007c0c0820f043e299453c813713e21b8c187882d149d06060578a4b14421afc3718213061e03f20b2c6450bb2168c016809907c20ddc1eb813f20ee289c3a5863d061e084c10780fc828b01cc037413f805a0f841bb83d72402372209bc02d06ee36c206fc06f005a037c04c40af80de00cc00f81d3015e02ec039810f8312042e0168b0a81f300b454740f583a600b404c837d06ee00cc1bd8dc11b7a41d438a903303c6459400b40bb805a02641f083cf06ee02ec30740ed80de01cc19640af80de01cc05781d3065902be0e9802d01320f841e78377015e183405dcdbd016f37045e840b5805a026439283771b3a367c5e840af805a0c0c04c406f80de02bc322802d06ee41b482f8379005a0ddc829934311021fb41d08ee4815f01bc00f802705f602d4016837701c602642aa837920a6370403781630c8a0f7c1eb85330a5a049424680af20ce417c1f9854929164da2057c02d01320f3c0578fbc816b00b41bb80991b8201bc0b1875508a6086c0c040b387e64ce497d40b1805a02641bb865720ed02be389871f14dd01be0168099017615541bb906d005a026405d855706ee419c057802d017601bc23380b5092602c405988f710ea0ee41bb822f1dc902ce01680990ece02dc366829f128102c605d813700de124c4ac802d0132155447689e1016204fc1148af0816302ec0378493036901be0168099017602c43cc873d026e02d425a85550a720f7c1bb803106f2417c829906d00de03c41f98f3527ea3e04059811112be0f7c018810b02220f841e780f905fa0892059c02d026e02d425a80ed013202ec0588555069e04ea058c02d06ee370409b80b5096a03c407a806f028a02ac05d802d0132155c057837d06ee00cc00f837b06f22f4438a8bcd021e062c8298f351682289c819801701660924058410f979a00b404c87b30ece1a9c1408daf02ba4e1c11a810e828b04dc01680990f7e2d0451381a90273085c0bd4137817600b404c801f004e12ac3cf8b41144e077205dc0b5005a026409b80ab017604e43678a6f028a1d3c1a687c2828b0df41bc80b5026e02ac05d802d013204e43678a6f01f616cc00f8027028a060403a885302ca00b41bb821f033318bc83a41818066009c0378326828b02d409b80ab017600b404c8145042e1f0a0a2c0b5026e02ac00f8027028a485c1098074828b0f3c05580b5026e00b404c81390d9e29bc3a6837d06f6450c3d08379017603ec2d980af07be29ac00f802700620a140cc848500ea44dc7ed8c61022206044b49021028906060168377100a047418f81bb206104e61bc802d013202d409b80ab01760df4019837b004e12bc25b87c70f7a23fc06a80f500de1d543a882890b66085c0d241378d8631f205dc0b5005a02641bb837b06f22f4409b8a6f05ce0c3c38f84af11fe02ec3a881a920be419c0c09074817702ec0774137805a) (ReplayFast.packedGroup 6 0x27a06cc01f01b105f600f8aee82f7007c8e74177803e09e20b9c01f23fd05a600f929282cb007c8f64159803e43fa0a2c01f0c5504fe00f83e8806b007c01a413d8b7e191c03b803b03ca4a4450387e10fc6139455b41398786460209bc4db1fba2f2a087c1d521b1042e0fb8a32820f23ac8c94101a47649dc5bc40fd876e0fcc724857d008616c432282ee81f7257c31d40f98c3e1bfc2a38ace81ef154499c40f58ea234e2077c4cf1756102c52040ed87c61a1206fc4cf250502de2ab80b681af164c30440cf870e33dc43240cd83f605dc86c40c992c602f489340c78312061c0ac86b10d0d031611c823b0f9102f60cd87d6817707ec97840b98ff64ffa05bc72307de15e40e98957238e0f8c5e040b58a2642d45aa906e81631ab456f40ab8982240a04cd23f00e710ac9a040719b5638da037c05707fe44ac00291d680cf0efc1de8c368097150c9c44033a4d60872018c2a302fa4d62016c01f033a068c01a4027a2f6283a00fc02d013201bc013801f0f521284181804a803f01c400f8027005a02643d680670065007e00f868900de009c01885d912ce12840254071803e1a240378027006217644b3802d01321e843ca84250097007c0258b7f0d322cc2025c01f0d2a1a4c5904031803e1a241f083cf06fa0ddc01883dd01f100c61bb802d0d06009c35e809917a241d200fc027005a02641bb804b003e1e543d687a915f22bb45a08a270da22ba200fc04b004e01bc016809907c20f7c1e78377003e00c406f807301621ee43d084a10a0a031c06180ab035601c2058c04b15ea009c037802d07be0f3c1bb84a1094e141456c8a2315c101ce013806f005a02641ef83cf06ee0f5c25387b70f3a2b8457a84a1092a141456c8bef0a5a13a4832404b80960a5414b802700de051425689288097012c1a88033004e00b404c87950f52019e5138b4106ee41dc107817a8067019c013802d01321ea435e83e1079e0df41bd860b00e61c54033806f0066007c1008027005a035c1bb938d054e40ca039c02d06ee007c6e193e50306042c51c4067804e1a7c06b86bd005a02644b38711016a181418782a68097012c013802d01321e741ef806f094e0f5c24a852d020e01ba025c04b047a009c35e86a514de1b5c1a8806f005a02641ef83cf06fa0ddc1bd83790942129c24a85050f8602e407d91430b66019c35d90531b7641dc833906d08d211ac29f8b571572169c2d2818e80cf0f7c1e78505005a0ddc5a58b1914462ce2025c04b00cd01c630685f10331019e013806f00ce12540384067804e01bc03386a112ce408425084a7095a02c2033c06f00e60f3c1f08607004e01bc0338495167902c60558031003e030c1ef83cf0a0a048a025c46700e2012a055c031003e030c1ef83cf0a0a05a2038c06f004e00b404c879d07be0f5c253852d0c8a00c40378027005a01c400f837706f2128406183df079e141482f906d20a6419c79a83f30a764d1c741404b88ce009c1f083cf0096183430381ef0e65012e025806f004e19c44b3802d094212b4709807300cf00b41bb8033003e062c83a8a69002d012e01386bd005a02641bb86cf1b7a29ba013c06f005a02643b383e1079e0de403380b1016e02ac01386c1009612a405d86070f7e4d6c247874b14de285424d868913122e5405e80c512b22a8452b8b2c818b009c36083cf07c2019c05b80bb0c0e00b404c80b10f7e0de4037935b0e96285402584a90ece126c24780ab14de1a244c48b950d9223dc46e80270d820f3c1f08067016e02ec303802d013202c43df837900de4d6c3a58a15009612a43b3849b091e02ac53786891372184c2ec864c817b01bc02580b7016200b404c80bb0f7e123c1bc8027079e0f84033860701561b049ad874b14de1a243eb8191019e28148b18b468177009c033802d01320df41bc86530b65012e01380b7016200b404c87c708a61f02013c0b1004e01bc57480bb16ae01c402540bb804e2e240588ae9053202dc5c6868b00ce1764037802d01321d9c254895101761e8c24d8557091e2e3c3648b25167e1b644788461117a265c05280a70e0e2a641728915147502ee0138b8901622ba414c80b7171a1a2c03385d9005a02643b383e1079e181c4e087bf0d9223c445e80bb142a1b5c376876d0e0d02ee0138b8901622ba414c802d01321d9c05b8b8d0d1601bc2548951091e2cfc36488f10c6e2a644d2849b164902de0588067004e02d405b8ae9017608f411f8a9905aa2b0205dc027016e02ec5ab8067005a026438e83df06ee0f5c5e88e3f0d8629045c78b3f0a2a36e205dc027016e2e240588ae90532246c033802d01321c8c03783b506ee0de429c87af0952126c3cc8b8512a21a0c5928b8f17a21b0c6d6813f026e36d459f83fd0c2a03343ec83fb259902de033802d01760262058c067005a026405880b701771b0410a40b7805a0264058879b00ce1ec410b817b015604fc5e840b1831a019e016809906fa0de403380b10cae16ca058c067004e02c41138a3a816301bc0398033003e074c076810e80cf019c016809906fa0ddc1bc8145065a03e40588dc101fa18bc2d98b410e960c3a058c02700ce28ec5c280f901ea212a057c7530c7d019e09e81d301f200b41bb837920a63a0c1f9806f076a00b41f0837707ae311c04286470fc241dc8d7882e804f))))) (q (q (q (ReplayFast.packedGroup 6 0x1240a08eff1dba347411c915107da1ad412542778fc6220c1f99273076a1fa43e9813d047a17640108efb1e023c0c1e581f728163b4a137c03b1dea060c04187e311060fcc93983b51dbe15243f3910904de0b4c024814104723bec22b84590496099c75b81230aaa2fe2137c03b01061f8c44183f324e60ed42a487e7221209aa0c1c03b01061f8c44183f324e60ed43f391090fc2452c0c1842b028301246098efe817b419c01d83f30a9202049c487e10c8a1fb4772805723ae43d41d08cb91f020494836826f20ea02f481981e1028102f626d81f71dca015c1b8839903e23ffc10691770b9e102c049863d1796044409b8305046202f4304414184de41d401d80810fc21fb47728cb903ee0e8483683f300ae43d409287e7221220443f488b110ae15249c48645041a03b420590790282496a137c03b01021f843f68ee5197207dc1d0906d07e6015c87a81250fc6220c09e823d20ee091e076907882831cf40a041fd90de015c1b881fd0c2e186c42283a7097e12f423788991142213442482bf06aa091c174426b8e06523c0398a0284cb29148a84263856a474a12ec5470c962fca12ccf790c7905062a486410dfe0d5c9f48791029a0bc40658140849f06745aa803b23ae3e0402b83f306e237f479a89f908be43d43f0906d024a1fb465c824f20ea0fbc0bd820c849f27e43f188830fca1fec3f4863120da1f846df8dbb09c601dc0f2823d012e41e44319076849b41247af8e1d0715092e78186491e01057e96d938a812f49d4a26944f0db615d42bd824b012e057a125c41d23f509062a49388847f510c1e5423d8c96518a11dc09322ed08e677f8ef5182647cc2a4842b1d6e13b4940824109723aec77d807f1a4d08de42282b5012651e20bac7ed00ae023c0fb902302ea40ac11ac5cf14f505d61e190cd004215543a880570fda21bc0478175249d01ce2b88072845f12ec29d8acf268906be2ea872c832f015c0cb87d107924d4a0cbc09500f6054415b87cd10122a8a083c057020d042e093801081eb173c32a84cb235e102c7bf406b873201aa067c40b01e9022e205819680d7018c1f98019019e3a8c0358cfb099639ac7198ead0b86015c04581af1c863aa4205810b0ae2165411793690c8a192c75882150ea211d45558d38845f220c44089a90fda32e492781f7024a03b4758864b28c9089e32b90e2821738cc02b808b1c8633ec1f9801913ce111c22b842b1556042c9b486450c963ac451982150aaa1d4424582170f89042e441888114be1fb491f8cb902163ac2035cea30a92033c741868100d64a9c71c888110de2324417840b1a562e0498481251c86119c113422b8d7e026c8d1895f22864e7c21194a0844f4df426d8537044b52844af421589b652220f5c13920cd065e26c85d7027d033e0678e331d463abc2a481eb267503f691d9277043903be1638686819f018c1f980cf1d5a3a8c7578e3323020ed40f59272819f3a8c7578e831c6607ac9534065850e0a0c0998a4480c701940318221019e03bc2a18ea9002e03f471940ef876e1b84441888110ce21bc7248e2300ae33b469593091caa049423384cf0816154429740cf80323ab400b83ef019e14e42a685431d623aa43a888630ca6037c0778939272d033e30981971c65018e03280cf00c504060808e6a83b3076471240cf84420edc0678eaf19c60852067c3b71d5e338c711406380ca088471980651d5a015c1db8ced1d520fbc1db805707e6006426780171d5e033c2b88cfb0aa252d4758854d0c92140c6958063182e22244408127085622c43f68e430a0a32e4a5586f30c462e6473a422196aa3a0a10dc5cf2311033e02183b7019e086a0cbc3b700ae33b40218d2b0dc2018c09588831102219c3f6886f070a0e1c65c93090aee065c471889d0b51086e1f983b700860bba100c4630a0906ee5aa9076836b15342a190c8833b2d5477240659c663a8c0ce82010376005c1f981b51cd60f0c0ec85c300ca00840d7821103ee3aa45198eb0836b06d474142158202392a0ddce33040206ec7578bc91cd5084632586fb27024da2104c5710a1106ee71982011d46152472d933b11021fb40dd406580ca32e2101c0f10136044c50c4201833a3ab20dac57d036907761039216835f01e41f98371097649641d0419d87e63a8c00b8e3300ae067474181dd1d5e01241f683c321ee304c71c842b299648840d741dd80920fb47198cfb0a9200641e18c130856454410081dd0fde297c41284f30de618340e990d91cd508061f9864526d207ae44087ed03b90676719805719ea33e42a483f306fe0edc03592a7036a010c69588c919da2e0471c8883110215dc092812b1c86297c433886f09b60e141d194a1086639d425f819c83d3006c92f41e3979604dc09141dda47639aa0ddd23b1c95068e21583b5034506d61db92a70086357a0d9ca730c9906be754817b1c8506ae836817b1f0102268338f351dca02247c041a9a3ca4fa20d2c40b2402441c09f41a38de6352a0cec6f909dd066e03d92648333095c893801d88b203c400e4195a42e177a0c8c6f303e218220c7c3c30ea21a145e384d909ae47c20c4c6550311063616283da831707b4a3f40ed81da28ca0c4c1f10e324a5a0c1c07709be0fec2ee93448303192c2a3938882eb04940fb8c5a803f007c0ba409f803e) (ReplayFast.packedGroup 6 0x18c09c8023011a02d205ec0230082025c81988710fc602140ed8ffe816b025c8338fff04f62b8a046c513008101ae011861300c604e4020809700d621ac01c80810fc21fb41068cb880d73cd443580968047008c00c806b2195008e0118b5501f9008e04680fd00c6006403580b5076a06e400c8047073244dc70c90f708b203c4011805b00b20f341e989e701e617dc66a87d718da190c2c68b45069e08aa05ac08d01fa0064035804107e602d477b901d00ae33b485a80c7208e076c0428c470fc21f8c32288830f9e02f2063c063037207b40cc40b5811a03f4031801900d606e402083f306e24a349398001000a220c44087e30fda21bc04283a50746074c2d18467016a33b465c924f00de07dc09280c7208e076c62f81cf2049031e03181b9033102d64038d1f1daa076c82392a90b1a036c07b8ebc811b0064035804107e63bfc02b808d208e048c85d8f5d18c601bc4fc803908be3e5c3f490f52182136c42b81250d0a043486682b50dfe4b5a046c01900d63bfc02b804100c60fcc04683b521763d74037854913f252bc01c845f1f2e1f843f3864521ea43043f68811024a32e40fb8088811b015c00c806b00820fcc676808d007227e44da9327251a1f8429c8645017a02d2046c057008233b403181ed01fa006403581b9008e0fcc7ab8d3f1eb601bc2a49273011a3c34440888b024a01fc26d87ed10de204c65c917126120f0c0fb85a308ce022406681450eae07f41c68447018d03f6020801900d603d60e39074811306e4a368351026e053407181e880d7018c09c806b0082022402081c71dcd0226435907680d7018c0f780410b9e195404483ef0466457c04b886b01fa03d4435805719da01ac0808f7f1ffa41140ed8026820301ac267840b00ca376a07ec04100c602240f785cf0caa08cc1f7809710d6015c8198fff1e6a076c22f80270355025e41783b71dc9022602080fd10d60224031865503de03d404b906681eb06e40238399076a370489b802500b6016456d93f7030a1f5c63682311b0a18ea04bc04100de015c32a80630b9e2b8c676808d110204943f6886f01ea46bc65c917101360f640fb8096811303f403181b9008221ac02b865500c607bc1f98f351b82022401c89f908be43d43f0906d024a1fb42058cb903ee08c492d81e30eae090c5a640fd9dea01044d98ee481ef066c0e1914c81b7072c227939e8167228c031406b8b9e0fbc0ac801e808301045aa806a808338cc02080b3027a0402020cead016638cc035801900c633ec02094b51d6203f473540b381663aba062c3ef1c1102ce03580b306fe0882059c3990d0202cc417805719da3aa2059c3990d02036c2058e3300d6031407b8175081602cc71940f780d6133c7428eb30a9a1b8407b8880822b13541f5804f03da045ca428ba3021a163401780a1058a2f62059c06b099e154405940db80d60fbc031804122bd034e397811903e6095c1918325067a0b4200fc5cf07de01fc26a8115149a026c09f8cd10276036c06993a10ac6007c0b991cd26f507f6a5989e6839f4df44af80cc83071d5c48641758c963ac20a0c3ef0ca6086a09ec3990d0100b60168c0e81f70fb455340cd881614dc1f18642818b218c06f812508ce1fc492740978b46528407d811080c70e6404b8062817b102c689409f858e468a04bc1c7002e0fcc01d824f017a025c0f281e103ae027c02b901b0a92020487a93890fce1f8c32291091106104c1da812d024a05d4811409f87e63bd42a4808127121f9c3f191091106104c1da8140812f093c05e8183012e012409e803b01061f8c44183f324e60ed476f86450a921f843f6924f024a32e419b81f70742475c02b87e722121fa43e9881706e20e6411b80c502ea03340a881f922ee024c04f83ed1826314c2158571205a13cc936817107920a3c0e781b110364f1204fc04902c6411c7cb8021219604dc26d8bcb0222102c18082c10c7a08c42b581bd013e43820bac0490a92058c81383ed182610ac81684f309721bcc7f881f10c1a072413240c5809204f401d80830fc6220c1f99273076a3b7c2a487e10fda0e843f391090fd21f4c40b826307da304c629842b0ae240b42798bff079203140a881cf05ba05c2062c03b01061f843f6924f19720cdc03b837100ae03149b091d70fd2215c0ba902900ae21bc30d81fd0d760e9a131c2d3073200ec04187e9102e1f843f683a1249e32e40fb87e311060fcc93983b5027a08dc76f8645024a475c02b83711f2e008426d8263019a45dc865809308163b22131c13d204d08de02481631a6a383486083ed23e609a46098c531eb2103481184470ae2489407f8189208904f61f9803b01061f8c441823d027a176493983b50fc21fb49278125197207dc1d091d700ae1fa43e98371004208dc13b84db04de05442e1917704c6073a13bcf9914663e6a137d029146640aa11cc90501da412211bc12500ee34d481181510b8645dc11b81ce812f00ec04187e10fda093c05e8183197207dc1d091d700ae058c1f983711c063e448598049078601fc04b90bb0726406c06690bc812f0f0c8598e01007601dc04187e1018a1f8c44187e50ff61fa431885d9047a008485f8a33217a51342b889e7012e11647aa41838076020c3f188830fce44241f98ef51dbe49cc32283b5030609bc13b814182c6)) (q (ReplayFast.packedGroup 6 0x24c4081809b1f0903d62b8891e80f710d403d911681b70fb407d80b903124892064c017003e036c064903d1f0a402474780f50109032600f80db07f2058c81e90091d1e02143f487e70fc6205c408888301fe421c064936881ff01fc6fe81771e82422c07f812d00c615c40a09092819302143f188830fce44243f48817007605446ef8ddd1bb201fc1fc85d90c26152494683b50192414c0808f41008a03c404d81030aee15fc1c09289276613b432686f9097a514a081c03b09e205c42158ae6820303fc92485770afe4a2425f84bd10f9032602480fb23e60e4c60985710856032207ac7e90fc21f4c879810a81b7036c7288fb303b63e8a06dc0db280503ce3eb863a81b7075c0f08fec819b14ec25d8ad32689032601d81e10992025425d8f3e817301241e18447182502d60de803123660e5a04ac249260a0af405c87e4807f07cc9c2401f8046007c7168023007e132c00f8e7d03de19541cc85cf01923ee41f793d10fe6319481f8e9f024205a474b8357019a04b42a2880d0295007e32a85cf012a02d432a85cf003e102c900803f02c603241f7855122be05ec080811b233d007e02b8023207e00fc26580c901b6007c077905d1ff23cbc0ed80f481df015c1ff8023007a03ca06dc02301b61fbc3f18807258a3df4098905c807f19542e7803f012b4f44064407ba58213ca01fc0c9004600fc74c40638a8a4f9a01fc03f00fe173c1f7816900463eec777802300f6018c3f08083020604ea031c0570046018a03dc057004601ec3f080638fda477c850403f80463e2c0648107007e018c32a802302c60e647dd80ef004601ec3f08bfb1ddd01ee980808300763f0201fc5cf07de041c0b484cf0816008c81f8655007e3eec08d813712da25d4107822324b625f449a82d512f100fe03d83711ca638dc7328e2d007e025415b815103aa065a09dc03b00723c4a083c063004640fc7dd81071d863bb4767803b25f24ee2083c023020e03dc7ea4107820e254c0029174826f0fbc13386b10e521432098d3b91ff104561f786070bb6141207ec08b0349032601180c9213103de01d91d681eb00e46b240f39a2a4282077c3ed16e2173c20592011a721d5c2249224819303bc8fb80c881df032405a805700460dc403184cb01de3d2c00b8f8b012a45dc80840ef819202d403184cb07da05ec02b83ff004603bc22f90a081df3c4c7a4803b1a29032603180c9016a008c82f803d0caa015c1ff802300de4b147c590f50fc2049409687ed214232e420584db26fa07dc112925a81b7015c01191df141e3e22066c05700461fb48d791df08163a5a064c063016a015c011905f1e9627e488b84350fc21f9c2b887ed221232e40fb865508be428411a90ad17fe152c81f819109e5031e2b580c8816b008c777409f80fe026c01a408d80fe489c09f406380463a6202dc27f0fae15ba02cc1e703be3fba027c07f0136058c02781ed04ae036ca1f858d256501062e9883c8047027c02c808d00c6010401183f3016a02143f087e70fc61fb488488831972493c1d081f7024a016c32385bf018d016e11e805a818f02143f48631188e17bc1da857108b24d0205ac063004617646318040811b027c02080231a9a0fcc0318edd011a022691e87e311061f9c88481e70a9249cc1da826a80c70164063809e80b302d402c809f0046176402083f318c602143f087e70fc61fb488488831972493c1d081f7024a018c3238bc526d201aa031c3f30082008c11e809f00b7016c5aa90bd16aa42cc07690be80b717642a48edf24e60ed413582392089016605a802300820fcc0668bc503be009c04287e10fc61fb44418cb9249e0e8411e81f7024a01647cc8f9301da3e6a02cc0b50082008c06681df010a1f843f6924f024a32e40fb83f30fc6220c11e83a1178a027c03181ed02c606e404480590072016c322947f1c3e045485f405b8082027c02d8bf2811302143f188830fce20440f681b90a923b7c9398645076a51fc04490c481d7463c4fc40cd813e02d403181ed00ae058c0dc802300820fcc7928d99007227e487a91d70fc21f8c0928f710fda220c08a8cb9047a406c0fb902b26d21914a3f40b5813e01040118d4d00c60fcc75b8d1d13f21fa43f387e30fa64424441823d1e0602d47808ed303be0f0c04680bd0a9209ac76e40bd8cae058c0dc804703da0d9ca3681f7040a081c921814f242e4dc42ef40b58082008c6a683f30c8e4da404640b383da521a04fc097013e01040118d4d07e6077c04287e10fc61fb44418cb9249e0e8411e81f7041a0494123906c813f01040118d4d1ffd02360ce8ef480d72d5480d405b80ae14e401183f300321524675823d16aa018c70190bd2166063c85f405996aa3d52011c08d16aa01ac85d8eff00ae386404680b300c606e40118019008e0dc41e1845901e244dc4f381e900b601642ca858d0bee03cc0758289218204c404f81fc816701ac01180411eba3bfc01c80810fc21fb491d9026811b010407a806b80460064020806307e601ac04691c901660edc04b8dc11bfa2ff47c09079024e00dc10e40b380d6023405980632392010428980bc811b018c04683b523020edc0f781b900d6008c00c804106e2025c8338dc100ae03c489b81e9004a016c02c8adb19aa01bc07593f70512162c7c0906d0262468c22480ee811b) (q (ReplayFast.packedGroup 6 0x2d14636817308f24cfc07041d583aa12843ad41d5a42e1b4c2ef411d85a20c84a00811c839f00f49c441cba1123a4c82c91171e89071e0bc902e8357109c0d541c39d1e421c82991171e8106f69818dac833b173c1e685fd1a71031e2508b1e802b01d4021801f0b9e195426581ef18ca072430483ef0ae2164402d8d390ec227bc33e804703721564094819d037a085c31e858b0ad616dc0c2828504e60054242836b0966031c88a41bd82fe424a0cec8cb13ae067418e81b3a07e39c481d9045205e00f40bc8d188357036424241a59d1e144c829419d9196275c0804121878204820a0c1b9008504a60a090b90a8a4b42083c1071dc6049c7bf4107825a04a475c40db881201740a283c100c23d0a03ac0430372041c02181f3008e5274204805d028a0f04030807501b6485a0cbccbf032e330202fc40900c22fb402f419b998633043b78c9c80bf017c92682888333006ca0341978ed2330a0c8cc9319160b74653418f807a4cba0c4c95f277a44920bfcbf102fe33143c58ca082ff1e143c1877d193d05ee3b58783194505de1d9848f075d05a626c941c8183116c06041458d864f4a0a0d0b9215904f61a7834b0c7d04ee4b29121197e1dd464e4107808604ec2c88107081204c42e78655240207bc0b18cef242e378a09dc1070caa010c0f7860903722b6c0c386ab241e3782098c04303de06e406d4101820231743368c8d05b6325208fc50f054a13fc12f877d1959041e6c5804281b7195410380da82030d446438c5c81b7496c1a1823081931bfc9f48357024a529c17640a3825a018a046c3f9020d010e0649241011a3bbc064804306ba028c0468e991f16346c85040a3808602340518deb0202417a051c043011a028c5aa8fc081470324021835d011a2d547708f7d1cfa417401d89530fc2527a021c08d2132028c04680c90812005c7778e99008602043f081311fa102d60ad809e8147023406480a3016a39f47708fc120b6102409d40b5816a058c06d40b581920fb458d805d077e29fc08f848d011a40fc0648409077e2fb402e8a7f07da3fcc2c48b1b009233a405a821f0452058c5f489ad0dce02c2051c08d019210242e780a31f82173c06484090146023473e905b1dc204ee01d80810276490482e413b82621f82051c07f00ba0fb4a4080a3235104de1e08a7e82630f0459d410387824d72051cff3077e2fb4913408d81920234051810302620d7402e8ebb258a1f843f188a5110604dc9208efa826f0fd42a18b030a3e0ed42338a7e8263028c71941038146067404640a38192490409880a30192023400b8bb906ba34d4204805d0b9e4b143f487e10fa643cc28983b514fe119c08190451f26078408590228207150c081413181924904064808d06ba3aa469a8bb90a860d7472180191cea254c406888100c6052c58193431d620d441da86450e4604862ab85988147032492080a282030324204835d099e01941f78b1b1fe61174225858902021a1a051c0a307f20324046835d002e34d401d8b5520da3e04995800b21e9040638b87570caa2fa4107925a81470884046c0c92482028c04680c90b9e040477a840900ba152496287e10fce1f8c452910911063bec1e083f509764fcc9a18a7f1d6e19142338d110a3a084c57b4101811a38ca051c0c924820234772801901b6028a046c0c924820234064840900ba173c0808ea3216604b42a18513076a29fc2338103807a0fe496293890fc219143f688a525e22f0c2914101820202341fc80c9081201742a48103258a00f4a4987e10fce4e241da87ed21e62cec884864526ba24c47c9921d013e3d640f8807a820715241fc840900ba0f049ae8a7f08ce3aa40968b3b1586229c45988b727e6201c3fb8e39126201140818e4282030324920808d0bb2184c0808ea302de00f400b90b3208238040f09305025a150c6b68bf30fce20440318149029619341a98297272a236a080c08d07f21764064840900ba184c2a48121258a00f4a4987e90fc21f9c3f19389076a205c3f690f316764424441935d12623e4c00b904503c2382c0b785d92046487404f81011eb1027e022809e824315241fc840900ba184c1e08a7f08ce39d467a8cf91d5204b459d8aeb0a4a2034440805500a6018c0a5934306a60a5c0d9408d8032032404680db2482419c204805d078229fc2338e83023730e483640af815e05fa083c081251a1f841da8b3a811b0324920808d20ce028e06483c108122fb4030801907da09a4051802b09c1023600c80c9081201742a4808d078229fc5f68467020e30e47e283ed163635e41348487024604d44a58f64820f041c727408d8a920fe400c80c90812173c08d803b2712020494686450fc20ed490087ed21e62cec498906d011a3e4a08dc54900320324204805d078229fc741810787822fb41f68b1b1af209a42438123026a252c5de812d1c81040e90e809e81b7032420483c117da036a051c05d078229fc23b847f08122fb400c83ed00922c6c6bc8269091a121c0518ce9006a08b41df80190812173c900808d023e26644c0840f131902361f6808d1fe503fe5f3939281eb04b40a940c9803e41fc00f8ee90192005c0f88bb907f2058c32a801f1bbe4024747908701b605440eb803b0a92020482987e90fc21f9c3f188170fda43cc884888300f63d0402280f101ea) (ReplayFast.packedGroup 6 0x41947bf88871dc503fe1f7872f018a045c119860908e61ab48db406380c603fc08181691d3205dc81f417f88ce168c1d8417783123bba0b4c16927aa15c474c8eef025a100401e8d1b010211ec3f0842b0fda031404881fb1ed505a69e885d10ba607c40b180151bf23a740168f4f107a03148fe8f8e8207018c82f40ff81fe018c081903f213205a41b786ff291a40420b4c545002a427474e84bb0dfe063a081c7670ab21514031801503e2040c097873f213a418c74e873f0a8a308477884bb1a3613e47c781131e9d04be3b3814119860d4440193c302fe3144118410381fe018c0818e99202242646a794c4820700540818545213a3a7425d8ef1080604b469b92c48207151439f876b213a3a7425d818e81ff018c00a905b1ff212ec831873f0a8a1004770812d03f63012021c8891102235c4528042814744042384063833a05a40c183ef014615043b3801500c61cfc0bb810303a607bc07f87630eca1ba4a02880304e2181c9ac812f1c4e39348e18e5e825f0d5c0c840ff8e7e03fc1118e2706ae32a2081c3ef0ece1cfc2a080150cea0fd420b8889116203fc71383570f261bcc30681c9020503fe39f8767025a04bc07f835719c905de1f780150e5e07c49e881c90cea040e2de8cc307ea008c20b888911ae189c31285a302ee040c715417799d607ec02881771cc5018e1fa85411c6a105c675812d1106222c00088671026061c0318e76830f33fc1b781f127a2061c01685bd022e06520cec0150146060c74381690e7e0fd42a087671c5204b40ce8e6f06ae050407f940518ce311207fcc4b01fe32a20ced3d11cc216f40fd87f50175065671d915b1c8d060e0518767002a15640b485410ece06541fa8541082e22043f6888314be2d745ac8ea71c6a060c0af812d25e207c463981c11cd9065639f818482d3028c00a816883073a9c29e8e7682d3192475740a382d2060c051817d807a00ca097c3f50a82105c44088a50fda008c39f876719d604b49b0805518964bc4290852317ce4e4c0ff84c30d7611c465488a106b22122051c17d02d2060c1fa8541032a105c441888111161f8c452881313f2028c76c8eb500c604945268106814704bc0518f751bfa3c9a0cac73f07de0fd42a08767002a1cbc0f893d1039219d42de8cc31736008c20b8883111222043f188d7278227e45ad86250b46065475c8dfd1d69065667581fb00a205dc7fb418387ea150400a81cf0305061e9ea93a717c5060e1fa8ee70306105a0b4c1690c9205f400a81871e0241240c4cc3d0145061e3248019002a4f442e985d11e02387468d883d018a3e620b4c64902d105f62a08767002a15640be873f0c920616661940510060416082817e82fb0fd42a0801502fa073c1fa8ee720d64d140c1c12d006d05f600a817d03064b143f388112212061477c80a3208506163b3853d27c5060e773903720d6028c454853c82fb005483b81f10a260edc848803d1e0242f40bdc4df011a1bcc0e44173878a4cba0b4c01520ed05066619405193904c658f8c150dca447208ec965027604743c6877b1999047609d896519521dcc65241058ec61d74138867104c1031e063918081fb1554a0f40f3859e0622070c40b030500b62e2802c819f006c0d540b18f0a05ea04ec6c3016101d62eb816880d3195c92b405b8d3a1a6a021c4010c5100b608c8104805709fc2b4401f877e0ef200ac02b0ca6173c02181ef003e45a403a80150ea218e42b59164803f00ac32980750b9e033c00ac043003e01d404e8015099600ac39186f320fe422c8298e8f210e12ec01e84b0805700b4205802b003e01d404e80150086173c32a81ef099a011c0dc8217221a18f42b58184805b00ac00f8075013a005402185cf0caa07bc0dc802d22d2061c266910c805b010c0dc804703de1954015801f00ea027400a805b252a44340c2856b042e18ea015c02b01f600b201fc6730cf61cd2016c02d081600ac00f8075013a005402185cf0caa07bc8af920107aa011c0dc916500d204c411881870ad61aac31c817d034a00fc1da8194805b0504015801f00ea027400a80430b9e19540f7915f046245a45a68adb07aa081c94a8639008e00b2015c0430372010c00f8075013a005402386050b9e17ec301858b0b22038407e802b030a232c2058d390eae48049a480290b2615c40798c770e6903ce0158bb9224e0c5c49381ca81c3007c03a809d002a17ec02186050b26173c0dc8231040e081494a8d3907b203841da88c881c34a5430285fb037208c40fb80470b26027407087170e5e0b2c46481bd038e485c2ef81e917ce0444340908b20123ba47c281db183d03860dc85590252232484981bd0276485c4658ad723c5027600c8dcc802b1954021801503de182200ac6550086005420585cf240201d469c87572692164c2b8801f18ca0fbc22481c280b709fc1a1833f01e5005602181ef0086005432985cf039248043048075231a06743a5934900b60f5402381b901c204741b48217168a18f4016856b013a46c208ec04300ea00543298609231a0674070895f0b9e0724900874b2692016c1ea8571182a1fcc00f81b30202070c04e8255168a05ca070c043002a194c2e781c9240206e4023860900ea46340ce874b2692016c1ea93df0fe60d9ca3f8205023a090c0ea81b928fe08141b3921704a2)))) (q (q (ReplayFast.packedGroup 6 0x4b42229342800749040018eaf28ee02140e187e10fce4424861819b1e01000e920813b030e000c0c18647077e0174083811d0a9252bc0e1806d208a077c2608f6f009e3c8a001d241077e01740c391e3039215c407181b902ba191c2df813b0a924cec44189a90bda1bdc38085bf0c8e152499d888911ae5124445881311061fe444091371d52064c0018e2519a63884908837500260dcc0a680a911c220cc4d74187a482061c323811d038607940ef8fa8830f490409d864726d222042a481cb1d52064c0c341cb8c8e01741df88cd0ae2314c9a081c9079a10ac51583ad043e08b463741c980ba0efc4ed41c3810a1f8c4418549082e0f141e381c2838f3b145e28fa6838701245588084838316f450341bd807a01dc1b780810976137c91887e0836722940de4065899e102c032855301be218c32b875109061204099936b036506fe0c98880837b12eca1b8aba8377074c2fc811483670d043e140418cb21c8ca5485570c1a4f7c60885050ace01020d6c0151d5d06ae0eb815122ce4c02087c543021d068e00a90ba833b1f8c9bb41038cb2155c08141078d86041a00dc6451d52006c75841938fda064a01fd181163e068c01f419b9ae206120c9c12d032606120ccc03b1f8d065e2e48528832b049c055406d80ee191c1fb806d00124e220c9c89725e106461fa853b158506060278fec82e7151c37d81730301063e44189a917ae39aa0c3c1d91c45061625d8b4881432f2c95b80a103322d3416294be830716fc3238a1082ef136c61d416980fa1f849bb40958072025209dc3f50275059e00a909082c3490474040438a82010a0afc023210d051e1fc83f51c61010e02184168283008c84840fd87c603f455540c184b6030209dc3f9230904de011905282634984042412f88ce047e02e8136823b150c1fa8edf271208bc2f18002821f07940d641078d820ec2082c0e301ff150c07a40d780463ba2067c0231cf5032e011908e818f008c8044003800600240af40b980463a3a058cb551de902769a58b3680c712ec29f84c8805f00bc067405f87821c9c090836506be017a02dc5570b9900fe0f780d6806702e491280fa8037150400a803300361cfc07f802d0ece027200dc033003600b43b3801500b6200c04e8541007e018c08e8223045231cc62c8451163e35541ce8c8e80c7138c1bf8767119624fc2d68c8f05160ac464e8451176232c434e80a7087a22543ee8357125500fe2a086f300321d9c01f811d044608a4639813118b23554031403f807e207c37986bd11961a7c2d68687191e32743738c9705aa08bc821405b802a00b401985410ece016c04ecb550ab1016e3b380ff013a1cf40cb82ad0162032a019c01b0a8200b43b380150c924f8c1ab810500b6200c063810717be00cc75740c78ece031c46587d50b5a005c2628c8902ce058464d860518d1041e111811c820b192400a837f0ece06ec2ac405b8a821d9c02d94050209016e32485410ece016c08390bd021e047c664877d198d047e3b587711989043e61a89d70b1e4f3a083c54100b60fd41f6876709761bfc2778b6519922da44538771108a33142de89d70b1e181a07fc767030902763b3809c81631d9c111809d820a066a02dc0b119963282019c1db2051006e2a085d9003200b41f6837f0ece005416981f10cea00cc04e873f025e1564271872f27a24f5422893df199e163c5f1801b196a1a5408c811f1aba0bdc6488c990dba1c34483883710b2016c21d8bb30836124c65d409d805a2d5404e401b8d7a124425391b70852006c609409d806600b41f68767002a07c433a85590a8207c46398767013a0d8c10b822919063164065819706160be464791f9192e05840df8fac8197275c49f858f0c1102762a08cc30ece32740cd813b0ede031c3ea88cb18b2018e6478161045e3f7a019c1f105a600b400a864900664f4470e83e701fe09347cc91fd1d5d00ce3b38559005a0fb400a81f10cea19240f885411d5e1d9c70e82a900661bcc3b5877d01621824663858f13ad00ce85e8017097600ec997401183b60042016c0632142018c00a80cb005a027482280330a9a0d5c861817d00460874746888311162094409814d01c60f0402e8e3123c639540878e6880670d5c2a68e8120e20874019888b0072204c7999421029502760b1872f03e24f449ea80c501fe07242e985d1013a1b049cc83ab0046375a07fc16303e203fa016c063002a1534016904506ae041c0a0904506ae05f47208e310a9a049c0a3821c82833aac7ca92c50fce20440a581271df9041e1ab854d20e208744458813020e052a016c01500c6032c0f8802d218619241fb854d043a073c4408e411cd238c43f68127017500b67408db920e200b479980390065040e1f7872f03e24f449ef82008197018c06590a081f34b14885807a8197040c3b385590252018c00a90c307ee19240b4904506ae32740a081771d4233c437f8c211982048c40f864918421d041ab8c9d0ece008c10e80f91106222c11482170972297c4098c59190643ec32093e9029a188c0c9827505160ab4155842b019632f41d48c33196d05de9c48223007a31cc0ed8ffc82d3018c75480630ece04a42ac8103002a430c1fb864902fa3a0483294af1e66044c6104103802a018c85090c30c92040c0be8ea11c82221c71841038c92) (q (ReplayFast.packedGroup 6 0x58c0dc806d00460fe401a803d01d20ed49819009108e170c0ef9377124642443f487e303ee1f4c441823d2126195c2aa8751044e28cc05e83e707a617542eb8bab1b8e16dc53b822323c644dc01040af82c601b401183f90006294405780b10c96414c804908b002e00f467093011ada170c0de87e900aa18c440b87d301b102be03680230006166c52880af016619143259053034a40246ef80172122424c670840f0b8606ac20585550ea231c40fb863f044607d407e87210f8502ce0118ebf016603a4670942f17ae4022059c00320a502c601180b3007a03a4a1780b1211502ce01180031f7e043c82840b183ca0332057c0230006414c0748d0d285d0226312817f0a4501b60b1806d008e06e404486450c8e05d475780b90812017408f80db07824a741b0875323c6124c3e24089809e01b475481471c6602e4096805d0782150c20b91e31116038c6ba406d811201a4027814706de01b43238ea91d5e38cc751807901720f04204811f025a2cec23388a71ae246aa044c16300d24bcc001859b00d601b4322864702ea3abc2ab80b900be150c1c481f518e101b6035806925e6005c0c7934280d7013c754406980063a0a015c207005601a202cc1190165013e92080b8806b000c09b402182ae4594a3491ac803f033c001c003002a008477f804f00ba0efc0018a7f08ce102400f80350042005461c92412181013e00180150042032a01acb550042068c00140218006058c00f80350042013c02c81ed03723b4c68e81df0046070c774864b077e018467480891e05016601080b0809f008400f816300060054760804f16aa005c7698ef50076170c94881730fd23c0c3e98058809f035c010c035003e000c1fc806b004205740dc81ed009e0efc02e8a7f19d207242b8849900da170c0ef84930a9208445018c75189e1c0440540898cae0774a3f406d809e01741df800314fe119c204806b00da007a027c035004206e4035801f00460fe406385c303be08440e180850c8a1f843f690f3126207b46ef90931f0a51fc02781f701123d02010c06b003e058c001801500420efc02e840914fe005c233803b03ca4a4412e87e90fa601b42e1805918723eba02cc3bf00ba041c53f840900920162036cc392482408a010c06b003e008c001801514a2070c04286450c961fa43f087e70fc61f4c884888303362b8c1da80c7002e424c8458021047d01ae01a801f02c6000c03581b900da0efc02e8061020e33a45aa81c9203615c42e181df015e191432590bf03ba062a057cebf0bdd01ae00f83f902c6000c00a804900da0efc02e840914fe041c5aa801700d6079494885c30fd21f8c3e98883047a42fc02cc65700b202ba06cc5f3013b05444e58b6102e20a3c91c8cdc811300e44914035803e000c00a803518c6036476e80890a92027206cc01f000604741df805d14fe102401a846707f2022461c8b66815f00846a88016806b2d5477a8003023a01741df801f02c600541fc8c63015e478c0718b552036410491e87e90fc21f943f387e30fa643cc3fd88111106042c11e8f91217e00d40a485431bd100d603f85c303720efc02e810714fe0124092812d216612040bb82b516c20734003814f03ee027c01a8a331eaa31042ca8aaa815f000c00a801f023a0efc030805d14fe102450e85af18c60fe4083816300922d540fa8021002e056c51e901b00764a441ea85c312461f8c06c81f7110608f485f8657015d01663a9847f00b10476011811d1dd102761e2809c823b008c036903d003e0fe404440cd8a862fca036c02316aa421a00fc003002a007c7564059836e036a00fc0030172490408f814708ce007c7198ea9025a2bac25d8191001e171c459401f96aa3a8a001cb550006057c00f8058807f01b400b401f8006007c06b800307ee008c066811d027600fc1209369000222043f692ff03f647dc78e413b80460fdc036411d80460fdca57806d007d033600180b8815300cc1348719031900fe1fb8645007e005a036c1972011007e00f80598006050200fc01f0c8e000c0654013810a004c491401f8006008c00f805907ee152420b88810fda008c44380b9268e0904000808f03f6402c6c68f691e3a02240c040599dd638ac76681df0385007e1fb8549082e220c41287e300460164715801f1ca101665288ede803f007c0fd819728163a4200fd00b2522398a001c059003e490409d80031dea42f48c18063a036065c00b4003803e000c85d40599d46007e920800300b2007c0368d25230610ac0548ed71d963bf40eb806281530e3c861406d80ba0efc78290c7071e10ac58d83cd1a460eb200fc059248204ec00c83bf00ba041c036801f1a4a0fb48c1842b0152033412580171df61ad403181e11db9033612080cd00763b1a054cd250856460c1c78017032e408a036c0592482000c77f854900ba0efc03691e301c643040c9812d298501b600b90c1007644ec47340599d5e49040018ead1c6634942158d7b1d51004e0039166800749040018013216e3a9c77c819f268633ac4418001033a407a009c00324820efc02e810700da478c07181c90ae2004c32385bf0152150c9a192d51106077c02c87e31da227e46be8f21009e3db2054d019178a3bca009c647002501b603680032482071c0f290b30a86072a036c64700064904009cea11c5e) (ReplayFast.packedGroup 6 0x8400c83ef001207bc0208023006e017492091e301c605f401dcf6101fe431201bc17d212500b600f8021001207bc0dc8023000600dc016821d20a6419c83c92411a2219648368f35007205ea016c01f001206e401183f90006220c01687e303f627e478d8d111fed00de010800903de006400183ef0082517c011802100320fbc00481ef0082033400f81b907f2000c20b8883111222041f287e311ae22944fc80371a2237f47bd4037804603341fc80031e5a3cec02e9241078200dc799402d910622043f187ed13ee020200fc06906de007c05c8ea324823aa4068804a803f008400481ef07f200641f7804101723ac492083c11cd63aa40fd8042803715c4a2240098012007c3228021002a1764001801b009e00ec01f802d0c9a236c44d90c307f24b143f087ed26c22294011812d071e06442168470809f00240108015217a00ec00d80030042007c322803f005a00241f78019002a013c02e83c1020e433c8618723295a155c0208d1b0bf2074c05f8f98809f008c0108015212a082c05b403f801201aa01dc009004200540019076803700840d68009803e00fc004836f01620fe400b819700360344811401b807e006c1fc8062801302c401f800307f200240cb803b009e02043f081931ff9013e01f80090006006c1fc81971ff50026058803f0036007c0018fc31f8a03440c98009228100fe034836f009e006c00f8ea901a23a8a00dc01b003e19241fc8017032e40ac00f80b1003602741fc8017032e408c28983b5007e0174083840f007a00840b7836f004600640818d9700aa3fc204ec09d003501560968079260a43d43f087e700a601543f688a5102202440a581ff0c2e18741aa8d08803702c4010801f003602c406581d3002e3aa48e18e6a8163490401f804e813b02cc00b406d804200542a48543216d01ae920809c803f01ac00f801700da490401080152186150c0cc902880db007c04e406b803e00d2025cea91d4606fc9a1401f803e0fe40258017032e00fc920803d07f202c201fc02307f200fa025c3f90096105c44087ed017249047358ea9025a02ea025c54300d500de096873f0111007e0108023002a000c00f8e8720ae3f2c92090710a8601b200fc01f006e0fe40cb803b0046000c7fb924100963ff2066c0030a86153482c924120e500de00f802307f2000c7df92411f8a04b401b9342803f000c7278003019a3a242a6801f00ba0fe492083c11d0204b439f821d1112220446b88a501134f2404440cf822e4ada066c003003e0fe40668e7f26d222040c98160819b007c0018e612482032c74081d32385032e0108019018f0fbc02040bf89aa0452059c3f90006065c7ff409d804602360b3802080db06648014035835a00860108eff006a01b428983b5011a06e4010932100ba490468891e3218204147ae408d80da00840598eff013a490401a808d00423d74860804501e2346c7cb8dfd0226026c85d8421017d02ce0108eff00da0fe44fc87e10fda4d843f188830fce2044452809d2482023416980350042005c70b8e152182150c09691df2686054c978814b00aa039419587cb10be409c65985350ef2432c0978522811b008477f80350042411c96287e722121fa440b8513013a0234920803d1eba005c8608d1103c2346c6b681a71f2e00340b68dfd0702452c85d408da4820fe401a92c50fc21fb49b087e710221fa440b803d0042005c70b8e15218207841248543025a117c978808d0295027601a80212642144a046cc0102d5010e324804280db008475640358042000c83a402180da00d400c8021013a017405992410782041c8f180e301e23adc4fc87e70fc6204488488831df60fd42a193f3268608f499d814d1dea19147818f0106a20232059c09d00ba01b401a8019004202cc1da8107002e490468692911df63c043f183f5023e0184441847f268608f432281bd1e06031c77a40b380da03a401a409d80460084774405f80063b9201ac0031dca008602f802100da00d40dc80b31a22017407483b508120ebc2d791e314fe03540308163007a0fe407181070372011c92080bd26ee1f8c441823d01b64a7424980cb082e191404e8f6101ea4312065c543281e431432b80c7a232023205ecf2501fe408a059c05f03720084688806d0042017c01a803d01d20ed402e91e301c602cc7af924101fe430a059c3f90c8e2f1492080b18096408a057c657013b44642da87c4806b017c0dc802100da00d4688805d00060f048f180e31e6a000ca6380f520d901f602e800324820f04688907123c6041479c405f804201b402f83f9007a008c670801721da079494887e90fc21f8c40b87ed114a220c9b0823d00fa49048118d6d025a150c006805525e243ac0b8828f0362206489886670a46148420f847080fb4a443f487d3102e18c43f081e509e200f41b785c3035607e403e85f309ce0272046c11f08ee18cc9b3812080bf00d4010816300da0fe400180af002e00ec94887e3110608f483694c720f24d0c99d864520ee017c204808d20cd02be01183f90006005c94887e10fce1f8c3f6881111064d846dd8dbf20da40cca63812d23be2c0c0a5805507720d4c1aa887704d900d69208021815e01b40dc8021006a03a405883b50046422c09685431ada014489b91e31e82038c0a940b180da077c0634021815e))) (q (ReplayFast.packedGroup 6 0x58c014402b808237f4022402981ea005c00c80290056144c1f8932300b205cc0f3805b0081011e23e804680b700f404187e710221fa442b80450262047404d84db024a0324342807c80b34c0c07880db0082011601e91d7017d00ae28983b50816154422a804501e237f443c802b11963914061817303d2087c11487d501e60402014c0290032016c0b98059020603fc07c81e7031d016605d803d0a264c8c0f3808300b21f9c02792ed0075016e00b80f1008a00a400c805b01fe03e407e806f071e02f421593fc80b702ec1b7803d0a264c8c02c804f007612ec0b4807680b300f402b8d15011900a600c8017005237f40b98d3500b2040c07f81e70261016669a803d0a264c8c03887e10fda493c0278d1b012d00a600c801700b6046422a80f100b237f46cd8253018200a413084b5076a144c016c0ff005a03dc05e40db8892044c060816481770ffc56540a7802a055a049d48917761a12043c5c7025a100c3f788b3249e0864097803e802f005400b40478ea2195c205863f034231b488c86d31081005e07a815d0032005c0238513264601044fc87e722121f843f68cb9249e07dc092811d017610d40768190808f006400b80410a264c8c06d8551099e102c4fc87e10fda1fa442b930302c600f41b791d7249e02fc0928a3711ea14cc43181b70eae01f4023864500d200f42e18087021215c40c98ce0808f01f43f6924f024a475c05f8cb900ae058c03c80a7008e01a4165817318c60444a4b80932769036e02080bb80ae117c04640a787a60f441e687ed00f2015c65c924f08be07dc092863f014e34d406f89ef27e2044408b809302e61f2403581c5292e0412053c3d307a20f342a8805707fe1fb4437924f197204940fb8258808f037408b81ae802f03d40ab80470032144c0ae8163023e11fc23b86330782102402e8145002e02ec67091170239005e2e5840907824d742d1924119c20e644fc87e90fc211ec31888170fa61fb42188439002e079486980a70b8605440aa8b610be61b740bd887b0275029e035813d23be029c00681708177018432b855722324d9c2cc40af880601e40af81370b8604b48d54047803202ec27181630812011c02e81b9028a0f04920929d0c66047c06d806126ba478c233847f092602bc094811b02ba13e425d808c81770064920840900ba05140dc804702c60f0494e8633023e036c030935d23c611dc23f849301c61234057808d0176048403d812903be066205dc163032e03a406a8d1b031202ec0998172832f04f40ab819700f904f609e8062832f04b40ef8545032d04f64fc812d0a8a4552099d2e327d9017e11d805e81bf077c03540dd80fe135409f406787da019a032d24f012d01660dc80588057102c06f886301ba04cc09e802b07ce0f4c0324199825a065e8aa8084832752140b94191a47e01f2039cc1b00e6523a084c1e728b9001e0fd810903be001c7f48084831f04b4098402f802e00bc034418d817e346c046418b824a0ad40bb402f880a065a014c029005d061e0fd806c80e3079c0414003800601c20c1c0031b5506060018df282ff000c857417d800642aa0bdc0031bd905e60018df482eb000c6f34173800640fa0b7c0031d3505b60018dce82d7000c6fb4167800637c20b0c0031b95057e0018e6482bb000c7a5415b800637e20abc0032151054e0019080829f000c809414d8006428a0a3c003216105060018f4c8277000c1dd413780063a52090c003213504760019098822b000c84f410f8006425a085c0031d2d041600190a68207000c83040ff8006413a07ec00320b503e6001905c81eb000c82f40e980063cba072c0031e3d03660018f4881af000c7a340d580063d42068c0031a61033600190a48197000c84e40bf80063e2a05ec0031ef902ee0018f088173000c7b540b780063e32059c0031f1d02c60018f62813f000c7c4409d80063e1a04bc0031f05023600190a080fb000c856407b8006403203bc003200901b60018ff880d7000c807406980064042031c003202d017e001901480ab000c841404f800641f2025c0031e79010e0018fcc8083000c83f403f80063a2a01dc00320f500de0018dd0806b000c842402d80063f02012c0031fa9008e0018fa48043000c7e9401f80063f6200cc0031d31002677780038012008400a8f01003e008c00480031536025c1da8ee900323bd400492411df612ec29d805d004600f41b7807707ee020427c82411a421f8475b81b31d76119c2d0809e803300240118003012e3ba49208efb1a3a00f41fb80210032150c6908ebb09aa05f49c48f030c8a032ca5a87230aae06ea011c0091c65007e02f8009804a007c0048021002a008c02e92410782478c071802d006a01b496287e7102247a4861403580420fbc011800900ba00941e091e301e2038c920801f003200540f78041036a430c07a8f5e805b009400f8009004200540dc807c8047008c00f808c804b00d400fc01f004200240f781b9004600b428983b5006e344489b8025224e05e46949008806f00b400f8513076a00dc010800903de05f496287e10fce1fb4884803f00ba49048f180e30076196405e80bb025a503c859807b1eb100fe011802127ba15247a090930cb203e201bc02d003e008400481ef0372008c00c83ef008200fc6888036807f00b400f8513076a) (q (ReplayFast.packedGroup 6 0x34448f180d901c600340009228800f001c00284050016012c04b807701e207ec2e48563002e004a003c00b002a0394003923b02821fbc09c87e3258a03a200ac06901e200140dc840503f6172491d80130fde074c0ed87e302e64b1412b8563224e007405e4005800a172455a8405001e007c0dc8d110076015c00d81eb002100160dc800f0016039403d8d110982001403b400f803e37f401088a3001e05cc694803d0372344405c91d700ed003e4518173037234446fe8b5501fe02f450781270fde1f8c4038825001e0052010cb5501ea007c6fe802124820632010c01f00562d5400f8dfd0059007e005815c803700f48ea4015a47a4b14081401180f6001c090400f88aa52dc007817300224b14036400f87de0464069872f09a5003604087e1114a1fb420280268017000c0be801b002a27e43f39109001e00340b98d292482007c005807b27e601aa005c17313f21f943fd87e10fda058c01c84d5004601ac124818923be018c00584190885007e0358d1b017100360079241002a063400a800d0a6a003c4fc87e710221f8445287e911ae006c2028163000601741e0801f00d601ec0f8812d2956031c3978117018a14e40318a0b093a052c39f825f0111007e0078015001a0e6421a8020801b003c00a89f90fc21fb43f487d30fd60dbc00d840502c601e40f8802924c602440478125024e00340058031004617240e8887f056a12e408681172482009400f810e8063490404f402983f6008e4fc87e7221201741e09241020e01ac9f9802300f6478c5fe80e30279003e00a801b005200c40f8806913f21f843f687e90fa610140fd85c92476498c048808f0086013c0928127001a002c0dc809703a2003c15a80cf007500c600a81731a5201a2014c0150a6a01a200ac015030e00a407f924101f2101c9314029802a061c075401b802a00c4014801a8063040c003806c8053211c034401f8372003a00ac0150272007a013c53f097604b4310818480434d5c1c79450803f00bc00a800302d6056c07d8139078601245aa80330ae2007c60980cb085606541c78095016603340b9806704d2489c16280a900aa14ac1b8805700be044200ac015003727e43f087ed000605fc00d81fb029d006e9318cb92376053200ac015000e01a200bc1db02e50056001817c801f4b143f287fb007210d488b801b0159001609380408007003c00c8003002a008400280b700de46ea002c0030032003c01080172482009c04b81270156012c87b83d107a6001401a8db701250016260854b0df62bcc99788a7000a43cc76d40278032000c007802100de02fa010c017002a00845aa81208043005c9208b55007602745fb8026801f005c001800f02e6006402384e3002a058c920802102a600dc0f3803f010a0f4c3f487e7008a215c4088035292e062c9f44021802e0f0c0248003001e05cc00c804709c600540b1804d02f206040b3803f07a6011439d814706ae1bfc0148021024a04ac0528459013603c40bb89e701860ad412280310ae60bac62b8baf10aa0a6c3f680e71972308c3ff404d89c6079c381808502621fa43f3812510ae44240bb82b505da050c039400f8032011c00180a7002e080c9208163001e012c01b807713f200fc0ef87e707a6442402280350a961bec91f82091405003e00b820309b6102c1ff8057001e034452280391e2d003e00b8203078600540b1803f07a60114007818301aa02142a586fb0fce280c88485710131003e00b8163007e0f4c02289f90fce4424007842b0321003e00b816307fe015c01c90f5024a27e43f087ed197207dc3f48631007e0f4c022924113ce52c42b8800f28aa01a42e185f30df601f2023c019002e000c0238173002a058c9208b55007604840ba81e7007e021409883d30fd20494022885702ee045415a9496808f000c00b811d09b6154408b8a66808b011c10a403f8786012403f81590722022c8a7402189c6048c0b9873b00520d5c0928c0902ee2f2c19e8229262207a2007c163037216340f680a1207203841628075062e46b2001c08d000600fc0078021002e2d5400a80b7024201bc02981528043005c5aa812d014a0dfc010853f071e014c02687e1101a229c040814902962e7c00082970e020112026c7ed12a60192010c12d013a131c4a980410fc200ec9488d1103720082007c017000611644f383c301e200fc02680150136080c0618173006244dc02891df0fde1f8c6d48084800700fc02c808d002a014c001814118fe054a001c003001d014e00b804907860e3c2158391079a348c08f400f871e14fc25d812d0806012c0b68161007227e422f8437085e4cbc3f0800f00a61bdc4528bb5043217040514003825a005402b813108be000a02cc01716aa0472022c88f15d500fe01f811f08ce011400a810b02de04dc575800f015d00fe01f83710176042c022813709760054043816e808b2d5400b4041a49e1fbc403937523ad00a60d4924e802f03d400b80290032010408f8467078249042048015029a30e468d81211bfa02da020c5d900520f04030863300ba005c6889241003206e410f859b19c202d409a8d35187e079406f8d1b016100a607a804100b2102c00c803d005200540b18645002e144c9919303008a01fc6fe84db01e20fc408e813f01b6277c63181c080b303bc00c4029802a) (ReplayFast.packedGroup 1 0x120064001817d005e0014007800b0002035c04e80f10ac605cc03d80111a5207aa000c0070372002c02e83c12482)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38591 : (runProg 6 (evenMask 217) (s38591,get4 s38591 0) p38591).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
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
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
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
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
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
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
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
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3934 := (m.poolC true [35] [4, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [4, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [4, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4177 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 50] [4] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 29] [24] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [58] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6217 := (m.poolC false [9, 51] [24] 0 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6241 := (m.poolC false [12, 20] [24] 0 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6349 := (m.poolC false [17, 20] [24] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 20] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6413 := (m.poolC false [20, 34] [24] 0 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6415 := (m.poolC false [20, 34] [58] 0 0 (by decide))
  have Z6416 := (m.poolC false [20, 34] [58] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6433 := (m.poolC false [20, 51] [24] 0 0 (by decide))
  have Z6435 := (m.poolC false [20, 51] [58] 0 0 (by decide))
  have Z6436 := (m.poolC false [20, 51] [58] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6517 := (m.poolC false [29, 51] [24] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 51] [58] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 51] [58] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6659 := (m.poolC false [45, 51] [58] 0 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6673 := (m.poolC false [46, 51] [24] 0 0 (by decide))
  have Z6675 := (m.poolC false [46, 51] [58] 0 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6691 := (m.poolC false [51, 53] [58] 0 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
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
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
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
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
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
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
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
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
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
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h14 h16 h38 h52 h68 h72 h80 h85 h88 h104 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u71 := (R u88 (R u72 (R u68 Z385 68) 72) 88)
  have u70 := (R u88 (R u72 (R u68 Z391 68) 72) 88)
  have u24 := (R u88 Z1201 88)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s38591 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3433,(R Z7594 u85 85),(R u1 Z3 1)⟩,⟨(R Z1169 u24 24),Z4280,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u37 Z1972 37),(R Z5134 u14 14),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2794,(R (R Z6659 u52 52) u116 116),Z2794,Z2794⟩⟩,⟨⟨(R (R (R Z269 u8 8) u14 14) u38 38),Z3689,(R Z7773 u104 104),(R (R (R Z269 u8 8) u14 14) u38 38)⟩,⟨(R u91 Z1388 91),Z4428,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2207,Z5529,Z2207,Z2207⟩,⟨(R u121 Z2942 121),(R Z6996 u70 70),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z647,Z3873,Z647,Z647⟩,⟨Z1534,Z4564,Z1534,Z1534⟩,⟨Z2374,(R Z6098 u70 70),Z2374,Z2374⟩,⟨Z3175,(R (R (R Z7168 u52 52) u71 71) u116 116),Z3175,Z3175⟩⟩,⟨⟨Z927,(R Z4150 u14 14),Z927,Z927⟩,⟨Z1726,Z4690,Z1726,Z1726⟩,⟨(R Z2562 u52 52),Z6390,(R Z2562 u52 52),(R Z2562 u52 52)⟩,⟨Z3277,(R (R Z7358 u52 52) u116 116),Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3515,(R Z7622 u85 85),(R u65 Z24 65)⟩,⟨(R u88 Z1240 88),Z4316,(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨(R u121 Z2093 121),(R Z5174 u14 14),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2821,(R (R Z6884 u70 70) u71 71),Z2821,Z2821⟩⟩,⟨⟨(R u65 Z450 65),Z3724,(R (R (R Z7808 u52 52) u104 104) u116 116),(R u65 Z450 65)⟩,⟨(R u91 Z1421 91),Z4460,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 Z2263 108),Z5736,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u121 Z2974 121),(R Z7022 u70 70),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z722 u70 70),(R Z4052 u14 14),(R Z722 u70 70),(R Z722 u70 70)⟩,⟨Z1550,Z4600,Z1550,Z1550⟩,⟨Z2406,(R Z6162 u71 71),Z2406,Z2406⟩,⟨Z3197,(R Z7221 u85 85),Z3197,Z3197⟩⟩,⟨⟨(R u91 Z980 91),(R Z4179 u14 14),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1786,Z4724,Z1786,Z1786⟩,⟨(R Z2593 u116 116),Z6498,(R Z2593 u116 116),(R Z2593 u116 116)⟩,⟨Z3297,(R Z7491 u85 85),Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3574,(R (R Z7719 u52 52) u116 116),(R u1 Z44 1)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4358,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2141 u44 44),Z5218,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨Z2857,(R Z6927 u70 70),Z2857,Z2857⟩⟩,⟨⟨Z508,Z3780,(R (R Z7843 u52 52) u116 116),Z508⟩,⟨Z1476,Z4496,Z1476,Z1476⟩,⟨(R u37 Z2285 37),Z5848,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7082 u71 71) u85 85),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u16 Z784 16),Z4088,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u91 Z1585 91),Z4634,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2443,Z6226,Z2443,Z2443⟩,⟨Z3220,(R (R Z7261 u52 52) u116 116),Z3220,Z3220⟩⟩,⟨⟨Z1046,Z4212,Z1046,Z1046⟩,⟨(R u108 (R u68 Z1853 68) 108),(R Z5073 u14 14),(R u108 (R u68 Z1853 68) 108),(R u108 (R u68 Z1853 68) 108)⟩,⟨(R u37 Z2706 37),(R (R Z6556 u52 52) u116 116),(R u37 Z2706 37),(R u37 Z2706 37)⟩,⟨Z3313,(R Z7523 u104 104),Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3619,(R Z7745 u104 104),(R u65 Z130 65)⟩,⟨Z1355,Z4396,Z1355,Z1355⟩,⟨Z2162,Z5437,Z2162,Z2162⟩,⟨(R u57 Z2917 57),(R (R Z6961 u70 70) u85 85),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z560,Z3833,Z560,Z560⟩,⟨Z1511,Z4528,Z1511,Z1511⟩,⟨Z2325,(R (R Z6050 u70 70) u85 85),Z2325,Z2325⟩,⟨(R u57 Z3124 57),(R (R Z7129 u71 71) u104 104),(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨Z894,Z4120,Z894,Z894⟩,⟨(R u88 Z1641 88),Z4662,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u57 Z2499 57),(R Z6350 u85 85),(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3260,(R (R Z7289 u52 52) u116 116),Z3260,Z3260⟩⟩,⟨⟨Z1112,Z4244,Z1112,Z1112⟩,⟨(R u101 Z1899 101),(R Z5096 u14 14),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2758,Z6590,Z2758,Z2758⟩,⟨Z3372,(R (R Z7557 u52 52) u116 116),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3445,(R (R (R Z7601 u52 52) u85 85) u116 116),(R u1 Z7 1)⟩,⟨(R (R Z1200 u71 71) u85 85),Z4288,(R (R Z1200 u71 71) u85 85),(R (R Z1200 u71 71) u85 85)⟩,⟨(R u101 Z1996 101),(R Z5146 u14 14),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2801,(R (R Z6673 u52 52) u116 116),Z2801,Z2801⟩⟩,⟨⟨Z317,Z3694,Z7786,Z317⟩,⟨(R u91 Z1393 91),Z4436,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2251 108),Z5601,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨Z2946,(R Z7000 u70 70),Z2946,Z2946⟩⟩,⟨⟨Z665,Z3879,Z665,Z665⟩,⟨Z1538,Z4576,Z1538,Z1538⟩,⟨Z2378,(R (R Z6118 u71 71) u85 85),Z2378,Z2378⟩,⟨Z3181,(R Z7180 u104 104),Z3181,Z3181⟩⟩,⟨⟨Z932,(R Z4158 u14 14),Z932,Z932⟩,⟨(R Z1737 u38 38),Z4700,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2573,(R Z6414 u85 85),Z2573,Z2573⟩,⟨Z3281,(R Z7372 u104 104),Z3281,Z3281⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3531,(R (R (R Z7628 u52 52) u85 85) u116 116),(R u65 Z28 65)⟩,⟨(R u88 (R u72 Z1244 72) 88),Z4324,(R u88 (R u72 Z1244 72) 88),(R u88 (R u72 Z1244 72) 88)⟩,⟨Z2112,(R Z5179 u14 14),Z2112,Z2112⟩,⟨Z2831,(R (R Z6891 u70 70) u71 71),Z2831,Z2831⟩⟩,⟨⟨(R Z480 u14 14),Z3743,(R (R (R Z7812 u52 52) u104 104) u116 116),(R Z480 u14 14)⟩,⟨(R u91 Z1425 91),Z4468,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u108 Z2267 108),Z5749,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u121 Z2978 121),(R (R (R Z7027 u52 52) u70 70) u116 116),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u16 Z728 16),Z4060,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨(R u27 Z1554 27),Z4608,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2427,(R Z6182 u85 85),Z2427,Z2427⟩,⟨Z3201,Z7239,Z3201,Z3201⟩⟩,⟨⟨(R (R Z1010 u4 4) u24 24),(R Z4186 u14 14),(R (R Z1010 u4 4) u24 24),(R (R Z1010 u4 4) u24 24)⟩,⟨Z1799,Z4732,Z1799,Z1799⟩,⟨(R Z2616 u52 52),(R (R Z6520 u52 52) u116 116),(R Z2616 u52 52),(R Z2616 u52 52)⟩,⟨Z3301,(R Z7496 u85 85),Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3579,(R (R Z7728 u52 52) u116 116),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1324,Z4366,Z1324,Z1324⟩,⟨(R u108 Z2147 108),Z5297,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨Z2867,(R Z6931 u70 70),Z2867,Z2867⟩⟩,⟨⟨Z512,Z3789,Z7848,Z512⟩,⟨(R Z1494 u85 85),Z4504,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u37 Z2294 37),Z5852,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R Z3074 u52 52),(R (R (R Z7091 u52 52) u71 71) u116 116),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨(R u16 (R (R Z799 u8 8) u14 14) 16),Z4096,(R u16 (R (R Z799 u8 8) u14 14) 16),(R u16 (R (R Z799 u8 8) u14 14) 16)⟩,⟨(R u91 Z1592 91),Z4642,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u16 Z2450 16),(R Z6242 u85 85),(R u16 Z2450 16),(R u16 Z2450 16)⟩,⟨Z3236,(R Z7267 u104 104),Z3236,Z3236⟩⟩,⟨⟨Z1063,Z4220,Z1063,Z1063⟩,⟨(R u37 Z1885 37),(R Z5079 u14 14),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u37 Z2716 37),Z6564,(R u37 Z2716 37),(R u37 Z2716 37)⟩,⟨Z3317,Z7528,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z178 68) 72),Z3635,Z7756,(R u72 (R u68 Z178 68) 72)⟩,⟨(R u27 Z1364 27),Z4404,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2181,Z5457,Z2181,Z2181⟩,⟨(R u57 Z2926 57),(R (R Z6966 u70 70) u85 85),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z593 68),Z3840,(R u68 Z593 68),(R u68 Z593 68)⟩,⟨(R Z1521 u14 14),Z4536,(R Z1521 u14 14),(R Z1521 u14 14)⟩,⟨Z2341,(R Z6062 u70 70),Z2341,Z2341⟩,⟨(R u121 Z3142 121),(R (R (R Z7141 u52 52) u71 71) u116 116),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z901,(R Z4126 u14 14),Z901,Z901⟩,⟨(R u88 Z1650 88),Z4667,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u121 Z2525 121),Z6364,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3265,(R Z7323 u85 85),Z3265,Z3265⟩⟩,⟨⟨(R Z1117 u24 24),Z4252,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u101 Z1904 101),(R Z5101 u14 14),(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2768,(R (R (R Z6613 u52 52) u104 104) u116 116),Z2768,Z2768⟩,⟨Z3378,Z7565,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3472,(R (R (R (R Z7608 u52 52) u85 85) u104 104) u116 116),(R u1 Z15 1)⟩,⟨(R u88 Z1232 88),Z4298,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨(R Z2032 u38 38),(R Z5156 u14 14),(R Z2032 u38 38),(R Z2032 u38 38)⟩,⟨Z2805,Z6684,Z2805,Z2805⟩⟩,⟨⟨(R Z324 u8 8),Z3710,(R (R Z7792 u52 52) u116 116),(R Z324 u8 8)⟩,⟨(R u27 Z1397 27),Z4444,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2255 108),Z5649,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u57 Z2950 57),(R Z7006 u70 70),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z670,Z3883,Z670,Z670⟩,⟨Z1542,Z4584,Z1542,Z1542⟩,⟨Z2382,(R Z6135 u71 71),Z2382,Z2382⟩,⟨Z3186,Z7205,Z3186,Z3186⟩⟩,⟨⟨Z936,(R Z4166 u14 14),Z936,Z936⟩,⟨Z1760,Z4710,Z1760,Z1760⟩,⟨Z2585,(R Z6430 u85 85),Z2585,Z2585⟩,⟨Z3287,(R (R Z7384 u52 52) u116 116),Z3287,Z3287⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3540,Z7691,(R u65 Z32 65)⟩,⟨(R u88 Z1249 88),Z4336,(R u88 Z1249 88),(R u88 Z1249 88)⟩,⟨Z2126,(R Z5189 u14 14),Z2126,Z2126⟩,⟨Z2840,(R (R Z6896 u70 70) u71 71),Z2840,Z2840⟩⟩,⟨⟨Z488,Z3750,(R Z7816 u104 104),Z488⟩,⟨(R u91 Z1430 91),Z4478,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u108 Z2271 108),Z5798,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u121 Z2982 121),(R (R (R Z7033 u52 52) u70 70) u116 116),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z766,Z4070,Z766,Z766⟩,⟨(R u27 Z1564 27),Z4616,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2431,(R Z6204 u104 104),Z2431,Z2431⟩,⟨Z3205,Z7251,Z3205,Z3205⟩⟩,⟨⟨(R (R (R Z1014 u4 4) u24 24) u52 52),Z4196,(R (R (R Z1014 u4 4) u24 24) u52 52),(R (R (R Z1014 u4 4) u24 24) u52 52)⟩,⟨Z1815,Z5038,Z1815,Z1815⟩,⟨Z2639,(R Z6540 u104 104),Z2639,Z2639⟩,⟨Z3305,Z7512,Z3305,Z3305⟩⟩⟩,⟨⟨⟨Z88,Z3594,Z7736,Z88⟩,⟨Z1344,Z4374,Z1344,Z1344⟩,⟨(R u108 Z2154 108),Z5321,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R (R Z2885 u24 24) u52 52),(R Z6950 u70 70),(R (R Z2885 u24 24) u52 52),(R (R Z2885 u24 24) u52 52)⟩⟩,⟨⟨(R u91 Z541 91),Z3814,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R Z1499 u85 85),Z4512,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u101 Z2307 101),Z5872,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u108 Z3094 108),(R (R Z7101 u71 71) u85 85),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨(R u1 Z836 1),Z4104,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨Z1606,Z4650,Z1606,Z1606⟩,⟨(R u108 Z2462 108),Z6274,(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨Z3245,(R Z7271 u104 104),Z3245,Z3245⟩⟩,⟨⟨Z1068,Z4228,Z1068,Z1068⟩,⟨(R u101 Z1891 101),(R Z5086 u14 14),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u101 Z2732 101),(R Z6572 u104 104),(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3325,Z7536,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z185 68) 72),Z3644,Z7761,(R u72 (R u68 Z185 68) 72)⟩,⟨(R u91 Z1379 91),Z4412,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2194 u44 44),Z5488,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 Z2931 121),(R Z6983 u70 70),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u108 (R u68 Z606 68) 108),Z3859,(R u108 (R u68 Z606 68) 108),(R u108 (R u68 Z606 68) 108)⟩,⟨(R Z1526 u14 14),Z4544,(R Z1526 u14 14),(R Z1526 u14 14)⟩,⟨(R (R Z2354 u14 14) u38 38),(R Z6081 u70 70),(R (R Z2354 u14 14) u38 38),(R (R Z2354 u14 14) u38 38)⟩,⟨Z3155,(R (R Z7150 u71 71) u104 104),Z3155,Z3155⟩⟩,⟨⟨Z908,(R Z4134 u14 14),Z908,Z908⟩,⟨(R u37 (R u1 Z1672 1) 37),Z4674,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2541,Z6378,Z2541,Z2541⟩,⟨Z3269,(R (R (R Z7328 u52 52) u85 85) u116 116),Z3269,Z3269⟩⟩,⟨⟨(R u88 Z1136 88),Z4260,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R (R Z1957 u70 70) u104 104),(R Z5112 u14 14),(R (R Z1957 u70 70) u104 104),(R (R Z1957 u70 70) u104 104)⟩,⟨(R Z2777 u38 38),(R Z6617 u104 104),(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3385,(R (R (R Z7584 u52 52) u85 85) u116 116),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3508,(R Z7618 u85 85),(R u65 Z20 65)⟩,⟨(R u88 Z1236 88),Z4306,(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨(R (R Z2037 u8 8) u38 38),(R Z5163 u14 14),(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,⟨Z2811,(R (R Z6692 u52 52) u116 116),Z2811,Z2811⟩⟩,⟨⟨(R u65 Z434 65),Z3718,(R (R (R Z7804 u52 52) u104 104) u116 116),(R u65 Z434 65)⟩,⟨(R u27 Z1401 27),Z4452,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2259 108),Z5704,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u57 Z2954 57),(R (R (R (R Z7012 u52 52) u70 70) u104 104) u116 116),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z716,Z3934,Z716,Z716⟩,⟨Z1546,Z4592,Z1546,Z1546⟩,⟨Z2392,(R (R (R Z6153 u52 52) u71 71) u116 116),Z2392,Z2392⟩,⟨Z3193,Z7212,Z3193,Z3193⟩⟩,⟨⟨(R u91 Z967 91),(R Z4174 u14 14),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1765,Z4718,Z1765,Z1765⟩,⟨(R Z2589 u116 116),(R (R (R Z6436 u52 52) u85 85) u116 116),(R Z2589 u116 116),(R Z2589 u116 116)⟩,⟨Z3293,(R (R Z7393 u52 52) u116 116),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3568,Z7696,(R u1 Z40 1)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4348,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2137,Z5209,Z2137,Z2137⟩,⟨Z2853,(R (R (R Z6913 u52 52) u70 70) u116 116),Z2853,Z2853⟩⟩,⟨⟨Z501,Z3762,Z7836,Z501⟩,⟨Z1467,Z4488,Z1467,Z1467⟩,⟨Z2276,Z5829,Z2276,Z2276⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7058 u71 71),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R (R Z774 u71 71) u80 80),Z4078,(R (R Z774 u71 71) u80 80),(R (R Z774 u71 71) u80 80)⟩,⟨(R u27 Z1571 27),Z4624,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2435,(R (R Z6218 u52 52) u116 116),Z2435,Z2435⟩,⟨Z3209,Z7255,Z3209,Z3209⟩⟩,⟨⟨(R u88 (R u68 Z1027 68) 88),Z4206,(R u88 (R u68 Z1027 68) 88),(R u88 (R u68 Z1027 68) 88)⟩,⟨(R (R (R Z1842 u4 4) u44 44) u52 52),(R Z5061 u14 14),(R (R (R Z1842 u4 4) u44 44) u52 52),(R (R (R Z1842 u4 4) u44 44) u52 52)⟩,⟨(R Z2645 u116 116),Z6552,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3309,(R (R Z7518 u52 52) u116 116),Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3613,Z7740,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1351,Z4384,Z1351,Z1351⟩,⟨(R u108 Z2158 108),Z5399,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u88 Z2900 88),(R Z6956 u70 70),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u91 Z554 91),Z3826,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1504,Z4520,Z1504,Z1504⟩,⟨(R u101 Z2316 101),(R Z6036 u70 70),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 Z3106 57),(R Z7118 u71 71),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u65 Z866 65),Z4112,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u16 Z1625 16),Z4657,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R (R Z2485 u80 80) u104 104),(R (R Z6280 u52 52) u116 116),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3253,(R (R Z7283 u52 52) u116 116),Z3253,Z3253⟩⟩,⟨⟨Z1102,Z4236,Z1102,Z1102⟩,⟨(R u101 Z1895 101),(R Z5091 u14 14),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2753,(R (R Z6585 u52 52) u116 116),Z2753,Z2753⟩,⟨Z3335,(R Z7544 u104 104),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3661,(R (R Z7765 u52 52) u116 116),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u91 Z1383 91),Z4420,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2200 108),Z5496,(R u108 Z2200 108),(R u108 Z2200 108)⟩,⟨(R u121 Z2935 121),(R Z6991 u70 70),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z639 u14 14),Z3863,(R Z639 u14 14),(R Z639 u14 14)⟩,⟨Z1530,Z4552,Z1530,Z1530⟩,⟨Z2369,(R (R (R Z6087 u52 52) u70 70) u116 116),Z2369,Z2369⟩,⟨Z3168,(R Z7161 u71 71),Z3168,Z3168⟩⟩,⟨⟨Z920,(R Z4142 u14 14),Z920,Z920⟩,⟨(R u101 (R u65 Z1698 65) 101),Z4682,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2558,(R (R Z6385 u52 52) u116 116),Z2558,Z2558⟩,⟨Z3273,Z7352,Z3273,Z3273⟩⟩,⟨⟨Z1160,Z4270,Z1160,Z1160⟩,⟨(R u37 Z1962 37),(R Z5120 u14 14),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2786,(R Z6624 u104 104),Z2786,Z2786⟩,⟨Z3413,(R (R Z7589 u85 85) u104 104),Z3413,Z3413⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3437,(R Z7595 u85 85),(R u1 Z4 1)⟩,⟨(R Z1170 u24 24),Z4282,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u37 Z1973 37),(R Z5135 u14 14),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2796,(R (R Z6660 u52 52) u116 116),Z2796,Z2796⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3690,(R Z7774 u104 104),(R (R Z270 u8 8) u38 38)⟩,⟨(R u91 Z1389 91),Z4430,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2214,Z5568,Z2214,Z2214⟩,⟨(R u121 Z2943 121),(R (R (R Z6997 u52 52) u70 70) u116 116),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z648,Z3874,Z648,Z648⟩,⟨Z1535,Z4566,Z1535,Z1535⟩,⟨Z2375,(R Z6102 u71 71),Z2375,Z2375⟩,⟨Z3178,(R (R (R Z7169 u52 52) u71 71) u116 116),Z3178,Z3178⟩⟩,⟨⟨Z929,(R Z4152 u14 14),Z929,Z929⟩,⟨(R Z1733 u38 38),Z4692,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R Z2563 u52 52),Z6392,(R Z2563 u52 52),(R Z2563 u52 52)⟩,⟨Z3278,(R Z7362 u104 104),Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3517,(R (R (R Z7623 u52 52) u85 85) u116 116),(R u65 Z25 65)⟩,⟨(R u88 (R u72 Z1241 72) 88),Z4318,(R u88 (R u72 Z1241 72) 88),(R u88 (R u72 Z1241 72) 88)⟩,⟨(R u121 Z2096 121),(R Z5175 u14 14),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2824,(R (R Z6887 u70 70) u71 71),Z2824,Z2824⟩⟩,⟨⟨Z455,Z3733,(R Z7809 u104 104),Z455⟩,⟨(R u91 Z1422 91),Z4462,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u108 Z2264 108),Z5737,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u121 Z2975 121),(R (R (R Z7023 u52 52) u70 70) u116 116),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R (R Z723 u70 70) u80 80),Z4054,(R (R Z723 u70 70) u80 80),(R (R Z723 u70 70) u80 80)⟩,⟨Z1551,Z4602,Z1551,Z1551⟩,⟨Z2407,(R Z6166 u71 71),Z2407,Z2407⟩,⟨Z3198,(R Z7222 u85 85),Z3198,Z3198⟩⟩,⟨⟨(R u91 Z982 91),(R Z4180 u14 14),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1787,Z4726,Z1787,Z1787⟩,⟨Z2594,Z6514,Z2594,Z2594⟩,⟨Z3298,(R Z7492 u85 85),Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3575,Z7721,(R u1 Z45 1)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4360,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2143 u44 44),Z5248,(R Z2143 u44 44),(R Z2143 u44 44)⟩,⟨Z2858,(R (R (R Z6928 u52 52) u70 70) u116 116),Z2858,Z2858⟩⟩,⟨⟨Z509,Z3784,(R (R Z7844 u52 52) u116 116),Z509⟩,⟨Z1477,Z4498,Z1477,Z1477⟩,⟨(R u37 Z2287 37),Z5849,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7087 u71 71) u104 104),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u16 Z787 16),Z4090,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u91 Z1586 91),Z4636,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u16 Z2444 16),Z6237,(R u16 Z2444 16),(R u16 Z2444 16)⟩,⟨Z3232,Z7263,Z3232,Z3232⟩⟩,⟨⟨Z1051,Z4214,Z1051,Z1051⟩,⟨(R u108 (R u68 Z1859 68) 108),(R Z5074 u14 14),(R u108 (R u68 Z1859 68) 108),(R u108 (R u68 Z1859 68) 108)⟩,⟨(R u37 Z2710 37),Z6558,(R u37 Z2710 37),(R u37 Z2710 37)⟩,⟨Z3314,Z7525,Z3314,Z3314⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z172 68) 72),Z3620,(R Z7746 u104 104),(R u72 (R u68 Z172 68) 72)⟩,⟨Z1356,Z4398,Z1356,Z1356⟩,⟨Z2163,Z5441,Z2163,Z2163⟩,⟨(R u57 Z2923 57),(R (R Z6962 u70 70) u85 85),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z565,Z3835,Z565,Z565⟩,⟨Z1513,Z4530,Z1513,Z1513⟩,⟨Z2329,(R (R Z6052 u70 70) u85 85),Z2329,Z2329⟩,⟨(R u121 Z3132 121),(R Z7132 u71 71),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z895,(R Z4122 u14 14),Z895,Z895⟩,⟨(R u88 Z1643 88),Z4664,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨Z2511,(R Z6352 u85 85),Z2511,Z2511⟩,⟨Z3262,(R Z7312 u104 104),Z3262,Z3262⟩⟩,⟨⟨Z1113,Z4246,Z1113,Z1113⟩,⟨(R u101 Z1901 101),(R Z5098 u14 14),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2762,Z6594,Z2762,Z2762⟩,⟨Z3373,(R (R Z7561 u52 52) u116 116),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3446,(R Z7602 u85 85),(R u1 Z9 1)⟩,⟨(R u88 Z1228 88),Z4290,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u101 Z1998 101),(R Z5151 u14 14),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2802,(R (R Z6675 u52 52) u116 116),Z2802,Z2802⟩⟩,⟨⟨(R Z321 u8 8),Z3696,(R (R Z7787 u52 52) u116 116),(R Z321 u8 8)⟩,⟨Z1394,Z4438,Z1394,Z1394⟩,⟨(R u108 Z2252 108),Z5604,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u57 Z2947 57),(R (R Z7001 u70 70) u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z666,Z3880,Z666,Z666⟩,⟨Z1539,Z4578,Z1539,Z1539⟩,⟨Z2379,(R Z6126 u71 71),Z2379,Z2379⟩,⟨Z3182,(R (R Z7184 u52 52) u116 116),Z3182,Z3182⟩⟩,⟨⟨Z933,(R Z4160 u14 14),Z933,Z933⟩,⟨Z1752,Z4702,Z1752,Z1752⟩,⟨Z2574,(R Z6415 u85 85),Z2574,Z2574⟩,⟨Z3282,(R (R (R Z7373 u52 52) u104 104) u116 116),Z3282,Z3282⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3536,(R (R (R Z7629 u52 52) u85 85) u116 116),(R u65 Z29 65)⟩,⟨(R u88 Z1245 88),Z4326,(R u88 Z1245 88),(R u88 Z1245 88)⟩,⟨Z2117,(R Z5181 u14 14),Z2117,Z2117⟩,⟨Z2834,(R (R Z6892 u70 70) u71 71),Z2834,Z2834⟩⟩,⟨⟨(R Z481 u14 14),Z3746,(R (R (R Z7813 u52 52) u104 104) u116 116),(R Z481 u14 14)⟩,⟨(R u91 Z1426 91),Z4470,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u108 Z2268 108),Z5750,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u121 Z2979 121),(R Z7029 u70 70),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u16 Z729 16),Z4062,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u27 Z1558 27),Z4610,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2428,Z6190,Z2428,Z2428⟩,⟨Z3202,(R (R Z7244 u52 52) u116 116),Z3202,Z3202⟩⟩,⟨⟨(R (R Z1011 u24 24) u52 52),(R Z4188 u14 14),(R (R Z1011 u24 24) u52 52),(R (R Z1011 u24 24) u52 52)⟩,⟨Z1812,Z4933,Z1812,Z1812⟩,⟨(R Z2618 u52 52),Z6534,(R Z2618 u52 52),(R Z2618 u52 52)⟩,⟨Z3302,(R (R (R Z7497 u52 52) u85 85) u116 116),Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3589,(R (R Z7729 u52 52) u116 116),(R u65 Z69 65)⟩,⟨Z1329,Z4368,Z1329,Z1329⟩,⟨Z2148,Z5309,Z2148,Z2148⟩,⟨Z2873,(R (R Z6946 u70 70) u85 85),Z2873,Z2873⟩⟩,⟨⟨(R u27 Z518 27),Z3792,(R (R Z7849 u52 52) u116 116),(R u27 Z518 27)⟩,⟨(R Z1495 u85 85),Z4506,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u37 Z2296 37),Z5869,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R (R Z3076 u44 44) u52 52),(R Z7093 u71 71),(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨(R u16 (R (R Z801 u8 8) u14 14) 16),Z4098,(R u16 (R (R Z801 u8 8) u14 14) 16),(R u16 (R (R Z801 u8 8) u14 14) 16)⟩,⟨(R u91 Z1596 91),Z4644,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u16 Z2451 16),Z6254,(R u16 Z2451 16),(R u16 Z2451 16)⟩,⟨Z3239,(R (R (R Z7268 u52 52) u104 104) u116 116),Z3239,Z3239⟩⟩,⟨⟨Z1065,Z4222,Z1065,Z1065⟩,⟨(R (R u37 Z1888 37) u38 38),(R Z5081 u14 14),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u37 Z2719 37),(R Z6569 u104 104),(R u37 Z2719 37),(R u37 Z2719 37)⟩,⟨Z3319,Z7529,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z179 68) 72),Z3637,Z7757,(R u72 (R u68 Z179 68) 72)⟩,⟨(R u27 Z1371 27),Z4406,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2188,Z5462,Z2188,Z2188⟩,⟨(R u57 Z2927 57),(R (R (R (R Z6967 u52 52) u70 70) u85 85) u116 116),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u108 Z595 108),Z3841,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R Z1523 u14 14),Z4538,(R Z1523 u14 14),(R Z1523 u14 14)⟩,⟨(R Z2350 u38 38),(R Z6066 u70 70),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u121 Z3143 121),(R Z7142 u71 71),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z904,(R Z4128 u14 14),Z904,Z904⟩,⟨(R Z1655 u80 80),Z4668,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u121 Z2529 121),Z6365,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3266,(R (R Z7324 u85 85) u104 104),Z3266,Z3266⟩⟩,⟨⟨(R Z1119 u24 24),Z4254,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u101 Z1936 101),(R Z5105 u14 14),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2771,(R (R (R Z6614 u52 52) u104 104) u116 116),Z2771,Z2771⟩,⟨Z3380,(R Z7578 u85 85),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3475,(R (R Z7609 u85 85) u104 104),(R u1 Z16 1)⟩,⟨(R u88 (R u72 Z1233 72) 88),Z4300,(R u88 (R u72 Z1233 72) 88),(R u88 (R u72 Z1233 72) 88)⟩,⟨(R (R Z2033 u8 8) u38 38),(R Z5158 u14 14),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨Z2806,Z6688,Z2806,Z2806⟩⟩,⟨⟨Z406,Z3713,(R (R Z7793 u52 52) u116 116),Z406⟩,⟨(R u27 Z1398 27),Z4446,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2256 108),Z5659,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u57 Z2951 57),(R Z7008 u70 70),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z703,Z3884,Z703,Z703⟩,⟨Z1543,Z4586,Z1543,Z1543⟩,⟨Z2386,(R Z6136 u71 71),Z2386,Z2386⟩,⟨Z3187,(R Z7207 u104 104),Z3187,Z3187⟩⟩,⟨⟨(R u27 Z941 27),(R Z4168 u14 14),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1761,Z4712,Z1761,Z1761⟩,⟨Z2586,(R Z6432 u85 85),Z2586,Z2586⟩,⟨Z3288,(R (R Z7388 u52 52) u116 116),Z3288,Z3288⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3563,(R (R Z7693 u52 52) u116 116),(R u65 Z33 65)⟩,⟨Z1254,Z4342,Z1254,Z1254⟩,⟨Z2134,(R Z5190 u14 14),Z2134,Z2134⟩,⟨Z2841,(R (R (R (R Z6897 u52 52) u70 70) u71 71) u116 116),Z2841,Z2841⟩⟩,⟨⟨Z497,Z3752,(R (R Z7833 u52 52) u116 116),Z497⟩,⟨Z1446,Z4480,Z1446,Z1446⟩,⟨(R u108 Z2272 108),Z5812,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z2998,(R Z7035 u70 70),Z2998,Z2998⟩⟩,⟨⟨(R (R Z771 u71 71) u80 80),Z4072,(R (R Z771 u71 71) u80 80),(R (R Z771 u71 71) u80 80)⟩,⟨(R u27 Z1565 27),Z4618,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2432,Z6210,Z2432,Z2432⟩,⟨Z3206,Z7252,Z3206,Z3206⟩⟩,⟨⟨(R (R (R Z1015 u4 4) u24 24) u52 52),Z4198,(R (R (R Z1015 u4 4) u24 24) u52 52),(R (R (R Z1015 u4 4) u24 24) u52 52)⟩,⟨Z1817,Z5053,Z1817,Z1817⟩,⟨(R Z2641 u116 116),Z6546,(R Z2641 u116 116),(R Z2641 u116 116)⟩,⟨Z3306,Z7513,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3596,(R (R Z7737 u52 52) u116 116),(R u1 Z99 1)⟩,⟨Z1345,Z4376,Z1345,Z1345⟩,⟨(R u108 Z2155 108),Z5341,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨Z2887,(R (R Z6951 u70 70) u104 104),Z2887,Z2887⟩⟩,⟨⟨(R u91 Z544 91),Z3816,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1500,Z4514,Z1500,Z1500⟩,⟨(R u101 Z2310 101),(R (R Z6029 u70 70) u71 71),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u108 Z3097 108),(R (R (R (R Z7103 u52 52) u71 71) u85 85) u116 116),(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨(R u1 Z842 1),Z4106,(R u1 Z842 1),(R u1 Z842 1)⟩,⟨(R u16 Z1609 16),Z4652,(R u16 Z1609 16),(R u16 Z1609 16)⟩,⟨Z2464,Z6276,Z2464,Z2464⟩,⟨Z3246,Z7278,Z3246,Z3246⟩⟩,⟨⟨Z1095,Z4230,Z1095,Z1095⟩,⟨(R u101 Z1892 101),(R Z5088 u14 14),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u101 Z2734 101),Z6578,(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3326,(R Z7540 u104 104),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z186 68) 72),Z3645,Z7762,(R u72 (R u68 Z186 68) 72)⟩,⟨(R u91 Z1380 91),Z4414,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2195 u44 44),Z5490,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u121 Z2932 121),(R Z6986 u70 70),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u108 Z607 108),Z3860,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1527,Z4546,Z1527,Z1527⟩,⟨(R (R Z2355 u14 14) u38 38),(R Z6082 u70 70),(R (R Z2355 u14 14) u38 38),(R (R Z2355 u14 14) u38 38)⟩,⟨Z3158,(R Z7158 u71 71),Z3158,Z3158⟩⟩,⟨⟨Z911,(R Z4136 u14 14),Z911,Z911⟩,⟨(R u37 (R u1 Z1677 1) 37),Z4676,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2547,Z6380,Z2547,Z2547⟩,⟨Z3270,(R Z7329 u85 85),Z3270,Z3270⟩⟩,⟨⟨Z1139,Z4262,Z1139,Z1139⟩,⟨(R u37 Z1959 37),(R Z5113 u14 14),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R Z2778 u38 38),(R Z6619 u104 104),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3386,(R Z7585 u85 85),Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3509,(R (R (R Z7619 u52 52) u85 85) u116 116),(R u65 Z21 65)⟩,⟨(R u88 (R u72 Z1237 72) 88),Z4308,(R u88 (R u72 Z1237 72) 88),(R u88 (R u72 Z1237 72) 88)⟩,⟨(R u57 Z2067 57),(R Z5165 u14 14),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2813,(R (R Z6693 u52 52) u116 116),Z2813,Z2813⟩⟩,⟨⟨(R u65 Z437 65),Z3719,(R Z7805 u104 104),(R u65 Z437 65)⟩,⟨(R u27 Z1402 27),Z4454,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u108 Z2260 108),Z5732,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u57 Z2955 57),(R (R Z7013 u70 70) u104 104),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R Z718 u70 70) u80 80),Z3954,(R (R Z718 u70 70) u80 80),(R (R Z718 u70 70) u80 80)⟩,⟨Z1547,Z4594,Z1547,Z1547⟩,⟨Z2401,(R (R (R Z6154 u52 52) u71 71) u116 116),Z2401,Z2401⟩,⟨Z3194,(R Z7217 u85 85),Z3194,Z3194⟩⟩,⟨⟨(R u91 Z971 91),(R Z4176 u14 14),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1773,Z4719,Z1773,Z1773⟩,⟨(R Z2590 u116 116),(R Z6438 u85 85),(R Z2590 u116 116),(R Z2590 u116 116)⟩,⟨Z3294,(R (R Z7394 u52 52) u116 116),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3569,Z7699,(R u1 Z41 1)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4352,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R Z2138 u44 44),Z5210,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨Z2854,(R Z6915 u70 70),Z2854,Z2854⟩⟩,⟨⟨Z504,Z3763,(R (R Z7837 u52 52) u116 116),Z504⟩,⟨Z1469,Z4490,Z1469,Z1469⟩,⟨(R u37 Z2278 37),Z5834,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R (R Z7064 u52 52) u71 71) u116 116),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R (R Z775 u71 71) u80 80),Z4080,(R (R Z775 u71 71) u80 80),(R (R Z775 u71 71) u80 80)⟩,⟨(R u27 Z1572 27),Z4626,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2437,(R (R Z6220 u52 52) u116 116),Z2437,Z2437⟩,⟨Z3210,Z7256,Z3210,Z3210⟩⟩,⟨⟨(R u68 Z1029 68),Z4207,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R (R (R Z1843 u4 4) u44 44) u52 52),(R Z5065 u14 14),(R (R (R Z1843 u4 4) u44 44) u52 52),(R (R (R Z1843 u4 4) u44 44) u52 52)⟩,⟨Z2646,(R (R Z6553 u52 52) u116 116),Z2646,Z2646⟩,⟨Z3310,Z7520,Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3614,(R Z7742 u104 104),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1352,Z4388,Z1352,Z1352⟩,⟨(R u108 Z2159 108),Z5402,(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z6957 u70 70),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R u91 Z555 91),Z3828,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1505,Z4522,Z1505,Z1505⟩,⟨(R u101 Z2317 101),(R Z6038 u70 70),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 Z3111 57),(R Z7123 u71 71),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R Z878 u85 85),Z4114,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R Z1628 u24 24),Z4658,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2488,Z6282,Z2488,Z2488⟩,⟨Z3257,Z7284,Z3257,Z3257⟩⟩,⟨⟨Z1103,Z4238,Z1103,Z1103⟩,⟨(R u101 Z1896 101),(R Z5092 u14 14),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2754,(R (R Z6586 u52 52) u116 116),Z2754,Z2754⟩,⟨Z3337,(R (R Z7553 u52 52) u116 116),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3663,(R Z7770 u104 104),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u91 Z1384 91),Z4422,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2201 108),Z5503,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u121 Z2939 121),(R Z6992 u70 70),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z640 u14 14),Z3864,(R Z640 u14 14),(R Z640 u14 14)⟩,⟨Z1531,Z4556,Z1531,Z1531⟩,⟨Z2370,(R (R (R Z6088 u52 52) u70 70) u116 116),Z2370,Z2370⟩,⟨Z3172,(R (R (R Z7163 u52 52) u71 71) u116 116),Z3172,Z3172⟩⟩,⟨⟨Z922,(R Z4144 u14 14),Z922,Z922⟩,⟨(R u101 (R u65 Z1703 65) 101),Z4684,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2559,(R (R Z6386 u52 52) u116 116),Z2559,Z2559⟩,⟨Z3274,Z7353,Z3274,Z3274⟩⟩,⟨⟨Z1164,Z4272,Z1164,Z1164⟩,⟨(R u37 Z1969 37),(R Z5127 u14 14),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2790,Z6654,Z2790,Z2790⟩,⟨Z3415,(R Z7591 u85 85),Z3415,Z3415⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3441,(R (R Z7597 u85 85) u104 104),(R u1 Z5 1)⟩,⟨(R u88 Z1181 88),Z4284,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u37 Z1974 37),(R Z5136 u14 14),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2797,Z6662,Z2797,Z2797⟩⟩,⟨⟨(R (R (R Z271 u8 8) u14 14) u38 38),Z3691,(R Z7775 u104 104),(R (R (R Z271 u8 8) u14 14) u38 38)⟩,⟨(R u91 Z1390 91),Z4432,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2222,Z5587,Z2222,Z2222⟩,⟨(R u121 Z2944 121),(R Z6998 u70 70),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z656,Z3875,Z656,Z656⟩,⟨Z1536,Z4568,Z1536,Z1536⟩,⟨Z2376,(R Z6106 u71 71),Z2376,Z2376⟩,⟨Z3179,(R Z7170 u71 71),Z3179,Z3179⟩⟩,⟨⟨Z930,(R Z4154 u14 14),Z930,Z930⟩,⟨(R Z1734 u38 38),Z4696,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R Z2565 u52 52),(R Z6410 u85 85),(R Z2565 u52 52),(R Z2565 u52 52)⟩,⟨Z3279,(R (R Z7366 u52 52) u116 116),Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3519,(R Z7624 u85 85),(R u65 Z26 65)⟩,⟨(R u88 Z1242 88),Z4320,(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨(R u121 Z2100 121),(R Z5176 u14 14),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2827,(R (R (R Z6888 u70 70) u71 71) u85 85),Z2827,Z2827⟩⟩,⟨⟨Z459,Z3739,(R Z7810 u104 104),Z459⟩,⟨(R u91 Z1423 91),Z4464,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u108 Z2265 108),Z5747,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u121 Z2976 121),(R Z7024 u70 70),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z724,Z4056,Z724,Z724⟩,⟨Z1552,Z4604,Z1552,Z1552⟩,⟨Z2414,Z6170,Z2414,Z2414⟩,⟨Z3199,(R (R (R Z7223 u52 52) u85 85) u116 116),Z3199,Z3199⟩⟩,⟨⟨Z985,(R Z4182 u14 14),Z985,Z985⟩,⟨Z1788,Z4728,Z1788,Z1788⟩,⟨Z2606,Z6516,Z2606,Z2606⟩,⟨Z3299,(R (R Z7493 u85 85) u104 104),Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3577,(R (R Z7723 u52 52) u116 116),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1307,Z4362,Z1307,Z1307⟩,⟨(R u108 Z2144 108),Z5264,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨Z2859,(R Z6929 u70 70),Z2859,Z2859⟩⟩,⟨⟨Z510,Z3786,(R (R Z7845 u52 52) u116 116),Z510⟩,⟨Z1483,Z4500,Z1483,Z1483⟩,⟨(R u37 Z2290 37),Z5850,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z3052,(R Z7089 u71 71),Z3052,Z3052⟩⟩,⟨⟨(R u16 Z796 16),Z4092,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u91 Z1590 91),Z4638,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u16 Z2445 16),Z6238,(R u16 Z2445 16),(R u16 Z2445 16)⟩,⟨Z3233,Z7264,Z3233,Z3233⟩⟩,⟨⟨Z1053,Z4216,Z1053,Z1053⟩,⟨(R u37 Z1879 37),(R Z5076 u14 14),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u37 Z2712 37),Z6561,(R u37 Z2712 37),(R u37 Z2712 37)⟩,⟨Z3315,Z7526,Z3315,Z3315⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z174 68) 72),Z3632,Z7754,(R u72 (R u68 Z174 68) 72)⟩,⟨Z1357,Z4400,Z1357,Z1357⟩,⟨Z2168,Z5443,Z2168,Z2168⟩,⟨(R u57 Z2924 57),(R (R (R Z6963 u70 70) u85 85) u104 104),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R u16 Z577 16),Z3837,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1515,Z4532,Z1515,Z1515⟩,⟨Z2332,(R Z6057 u70 70),Z2332,Z2332⟩,⟨(R u121 Z3136 121),(R (R (R Z7133 u52 52) u71 71) u116 116),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z896,(R Z4123 u14 14),Z896,Z896⟩,⟨Z1645,Z4665,Z1645,Z1645⟩,⟨(R u121 Z2516 121),Z6358,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3263,Z7315,Z3263,Z3263⟩⟩,⟨⟨Z1114,Z4248,Z1114,Z1114⟩,⟨(R u101 Z1902 101),(R Z5099 u14 14),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2764,Z6598,Z2764,Z2764⟩,⟨Z3375,(R (R Z7562 u52 52) u116 116),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3469,(R (R Z7606 u85 85) u104 104),(R u1 Z10 1)⟩,⟨(R u88 Z1229 88),Z4292,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R (R Z2009 u71 71) u104 104),(R Z5153 u14 14),(R (R Z2009 u71 71) u104 104),(R (R Z2009 u71 71) u104 104)⟩,⟨Z2803,(R (R Z6676 u52 52) u116 116),Z2803,Z2803⟩⟩,⟨⟨(R Z322 u8 8),Z3707,Z7789,(R Z322 u8 8)⟩,⟨(R u27 Z1395 27),Z4440,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2253 108),Z5606,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u57 Z2948 57),(R Z7004 u70 70),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z668,Z3881,Z668,Z668⟩,⟨Z1540,Z4580,Z1540,Z1540⟩,⟨Z2380,(R Z6130 u71 71),Z2380,Z2380⟩,⟨Z3183,Z7185,Z3183,Z3183⟩⟩,⟨⟨Z934,(R Z4162 u14 14),Z934,Z934⟩,⟨Z1755,Z4704,Z1755,Z1755⟩,⟨Z2577,(R Z6416 u85 85),Z2577,Z2577⟩,⟨Z3283,(R Z7374 u104 104),Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3538,(R Z7630 u85 85),(R u65 Z30 65)⟩,⟨(R u88 (R u72 Z1246 72) 88),Z4328,(R u88 (R u72 Z1246 72) 88),(R u88 (R u72 Z1246 72) 88)⟩,⟨Z2122,(R Z5187 u14 14),Z2122,Z2122⟩,⟨Z2837,(R (R (R Z6893 u70 70) u71 71) u104 104),Z2837,Z2837⟩⟩,⟨⟨(R Z484 u14 14),Z3747,(R (R (R Z7814 u52 52) u104 104) u116 116),(R Z484 u14 14)⟩,⟨(R u91 Z1427 91),Z4472,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u108 Z2269 108),Z5751,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u121 Z2980 121),(R (R (R Z7031 u52 52) u70 70) u116 116),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u16 Z733 16),Z4064,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨(R u27 Z1559 27),Z4612,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2429,Z6198,Z2429,Z2429⟩,⟨Z3203,Z7248,Z3203,Z3203⟩⟩,⟨⟨(R (R (R Z1012 u4 4) u24 24) u52 52),Z4190,(R (R (R Z1012 u4 4) u24 24) u52 52),(R (R (R Z1012 u4 4) u24 24) u52 52)⟩,⟨Z1813,Z4988,Z1813,Z1813⟩,⟨(R Z2619 u52 52),Z6536,(R Z2619 u52 52),(R Z2619 u52 52)⟩,⟨Z3303,(R Z7499 u85 85),Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3591,Z7731,(R u65 Z70 65)⟩,⟨Z1330,Z4370,Z1330,Z1330⟩,⟨Z2150,Z5317,Z2150,Z2150⟩,⟨(R (R Z2881 u24 24) u52 52),(R Z6948 u70 70),(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩⟩,⟨⟨(R u27 Z522 27),Z3811,(R (R Z7850 u52 52) u116 116),(R u27 Z522 27)⟩,⟨Z1496,Z4508,Z1496,Z1496⟩,⟨Z2299,Z5870,Z2299,Z2299⟩,⟨(R (R Z3077 u44 44) u52 52),(R (R Z7098 u71 71) u85 85),(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩,⟨⟨(R u16 (R (R Z803 u8 8) u14 14) 16),Z4100,(R u16 (R (R Z803 u8 8) u14 14) 16),(R u16 (R (R Z803 u8 8) u14 14) 16)⟩,⟨(R u91 Z1597 91),Z4646,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u16 Z2455 16),Z6258,(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3240,(R Z7269 u104 104),Z3240,Z3240⟩⟩,⟨⟨Z1066,Z4224,Z1066,Z1066⟩,⟨(R u101 Z1889 101),(R Z5084 u14 14),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u37 Z2720 37),(R Z6570 u104 104),(R u37 Z2720 37),(R u37 Z2720 37)⟩,⟨Z3321,(R Z7531 u104 104),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z180 68) 72),Z3641,(R (R Z7759 u52 52) u116 116),(R u72 (R u68 Z180 68) 72)⟩,⟨(R u27 Z1377 27),Z4408,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2191 u44 44),Z5470,(R Z2191 u44 44),(R Z2191 u44 44)⟩,⟨(R u57 Z2929 57),(R (R Z6969 u70 70) u85 85),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u108 (R u68 Z600 68) 108),Z3854,(R u108 (R u68 Z600 68) 108),(R u108 (R u68 Z600 68) 108)⟩,⟨(R Z1524 u14 14),Z4540,(R Z1524 u14 14),(R Z1524 u14 14)⟩,⟨(R (R Z2351 u14 14) u38 38),(R Z6078 u70 70),(R (R Z2351 u14 14) u38 38),(R (R Z2351 u14 14) u38 38)⟩,⟨(R u121 Z3144 121),(R (R Z7147 u71 71) u104 104),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z906,(R Z4130 u14 14),Z906,Z906⟩,⟨Z1659,Z4670,Z1659,Z1659⟩,⟨(R u121 Z2532 121),Z6366,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3267,(R Z7326 u85 85),Z3267,Z3267⟩⟩,⟨⟨(R u88 Z1132 88),Z4256,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u101 Z1937 101),(R Z5108 u14 14),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R Z2774 u38 38),(R (R (R Z6615 u52 52) u104 104) u116 116),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3382,(R Z7579 u85 85),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3491,(R (R Z7610 u85 85) u104 104),(R u1 Z18 1)⟩,⟨(R u88 Z1234 88),Z4302,(R u88 Z1234 88),(R u88 Z1234 88)⟩,⟨(R (R Z2034 u8 8) u38 38),(R Z5159 u14 14),(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,⟨Z2808,(R (R Z6689 u52 52) u116 116),Z2808,Z2808⟩⟩,⟨⟨(R u1 Z411 1),Z3715,Z7796,(R u1 Z411 1)⟩,⟨(R u27 Z1399 27),Z4448,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2257 108),Z5661,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u57 Z2952 57),(R (R Z7010 u70 70) u104 104),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z704,Z3885,Z704,Z704⟩,⟨Z1544,Z4588,Z1544,Z1544⟩,⟨Z2388,(R Z6146 u71 71),Z2388,Z2388⟩,⟨Z3188,Z7209,Z3188,Z3188⟩⟩,⟨⟨(R u27 Z945 27),(R Z4170 u14 14),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1762,Z4714,Z1762,Z1762⟩,⟨Z2587,(R (R (R Z6433 u52 52) u85 85) u116 116),Z2587,Z2587⟩,⟨Z3291,Z7390,Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3564,Z7694,(R u65 Z34 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4344,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2135,(R Z5192 u14 14),Z2135,Z2135⟩,⟨Z2843,(R (R Z6899 u70 70) u71 71),Z2843,Z2843⟩⟩,⟨⟨Z498,Z3756,Z7834,Z498⟩,⟨Z1447,Z4482,Z1447,Z1447⟩,⟨(R u108 Z2273 108),Z5813,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7043 u71 71),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R (R Z772 u71 71) u80 80),Z4074,(R (R Z772 u71 71) u80 80),(R (R Z772 u71 71) u80 80)⟩,⟨(R u27 Z1566 27),Z4620,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2433,Z6214,Z2433,Z2433⟩,⟨Z3207,(R (R Z7253 u52 52) u116 116),Z3207,Z3207⟩⟩,⟨⟨(R u68 Z1018 68),Z4202,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨Z1818,(R Z5058 u14 14),Z1818,Z1818⟩,⟨(R Z2642 u116 116),Z6548,(R Z2642 u116 116),(R Z2642 u116 116)⟩,⟨Z3307,(R Z7514 u104 104),Z3307,Z3307⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3598,Z7738,(R u1 Z100 1)⟩,⟨Z1347,Z4378,Z1347,Z1347⟩,⟨(R u108 Z2156 108),Z5366,(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R u88 Z2889 88),(R Z6954 u70 70),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u91 Z548 91),Z3823,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1501,Z4516,Z1501,Z1501⟩,⟨(R u101 Z2311 101),(R (R Z6030 u70 70) u71 71),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R Z3100 u116 116),(R (R Z7104 u71 71) u85 85),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R u1 Z849 1),Z4108,(R u1 Z849 1),(R u1 Z849 1)⟩,⟨(R u16 Z1618 16),Z4654,(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨(R u108 Z2467 108),(R (R Z6277 u52 52) u116 116),(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3247,(R (R Z7279 u52 52) u116 116),Z3247,Z3247⟩⟩,⟨⟨Z1100,Z4232,Z1100,Z1100⟩,⟨(R u101 Z1893 101),(R Z5089 u14 14),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u101 Z2738 101),Z6582,(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3331,(R Z7541 u104 104),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u68 Z191 68),Z3656,(R (R Z7763 u52 52) u116 116),(R u68 Z191 68)⟩,⟨(R u91 Z1381 91),Z4416,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2197 108),Z5491,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 Z2933 121),(R (R (R Z6988 u52 52) u70 70) u116 116),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u108 (R u68 Z611 68) 108),Z3861,(R u108 (R u68 Z611 68) 108),(R u108 (R u68 Z611 68) 108)⟩,⟨Z1528,Z4548,Z1528,Z1528⟩,⟨Z2367,(R (R (R Z6085 u52 52) u70 70) u116 116),Z2367,Z2367⟩,⟨Z3160,(R (R (R Z7159 u52 52) u71 71) u116 116),Z3160,Z3160⟩⟩,⟨⟨Z914,(R Z4138 u14 14),Z914,Z914⟩,⟨(R u37 (R u1 Z1678 1) 37),Z4678,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2548,Z6382,Z2548,Z2548⟩,⟨Z3271,Z7343,Z3271,Z3271⟩⟩,⟨⟨(R (R Z1146 u70 70) u85 85),Z4264,(R (R Z1146 u70 70) u85 85),(R (R Z1146 u70 70) u85 85)⟩,⟨(R u37 Z1960 37),(R Z5115 u14 14),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2781,(R Z6620 u104 104),Z2781,Z2781⟩,⟨Z3388,(R Z7586 u85 85),Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3510,(R Z7620 u85 85),(R u65 Z22 65)⟩,⟨(R u88 Z1238 88),Z4310,(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨(R u57 Z2070 57),(R Z5171 u14 14),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨Z2815,(R (R Z6696 u52 52) u116 116),Z2815,Z2815⟩⟩,⟨⟨(R u65 Z441 65),Z3721,(R Z7806 u104 104),(R u65 Z441 65)⟩,⟨(R u27 Z1403 27),Z4456,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 Z2261 108),Z5734,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u57 Z2956 57),(R (R Z7014 u70 70) u104 104),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R (R Z719 u70 70) u80 80),Z3966,(R (R Z719 u70 70) u80 80),(R (R Z719 u70 70) u80 80)⟩,⟨Z1548,Z4596,Z1548,Z1548⟩,⟨Z2403,(R (R (R Z6156 u52 52) u71 71) u116 116),Z2403,Z2403⟩,⟨Z3195,(R Z7218 u85 85),Z3195,Z3195⟩⟩,⟨⟨(R u91 Z977 91),(R Z4177 u14 14),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1775,Z4720,Z1775,Z1775⟩,⟨(R Z2591 u116 116),Z6494,(R Z2591 u116 116),(R Z2591 u116 116)⟩,⟨Z3295,Z7396,Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3570,(R (R Z7701 u52 52) u116 116),(R u1 Z42 1)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4354,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2139 u44 44),Z5212,(R Z2139 u44 44),(R Z2139 u44 44)⟩,⟨Z2855,(R Z6918 u70 70),Z2855,Z2855⟩⟩,⟨⟨Z506,Z3773,(R (R Z7838 u52 52) u116 116),Z506⟩,⟨Z1470,Z4492,Z1470,Z1470⟩,⟨(R u37 Z2281 37),Z5843,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7065 u71 71),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R Z776 u71 71),Z4084,(R Z776 u71 71),(R Z776 u71 71)⟩,⟨(R u91 Z1580 91),Z4628,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2438,Z6222,Z2438,Z2438⟩,⟨Z3211,(R Z7257 u104 104),Z3211,Z3211⟩⟩,⟨⟨(R u88 (R u68 Z1032 68) 88),Z4208,(R u88 (R u68 Z1032 68) 88),(R u88 (R u68 Z1032 68) 88)⟩,⟨(R u108 Z1846 108),(R Z5066 u14 14),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2700,(R (R Z6554 u52 52) u116 116),Z2700,Z2700⟩,⟨Z3311,Z7521,Z3311,Z3311⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3615,(R Z7743 u104 104),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1353,Z4392,Z1353,Z1353⟩,⟨Z2160,Z5431,Z2160,Z2160⟩,⟨(R u57 Z2915 57),(R Z6958 u70 70),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u91 Z557 91),Z3829,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1507,Z4524,Z1507,Z1507⟩,⟨(R u101 Z2320 101),(R Z6046 u70 70),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 Z3112 57),(R (R (R Z7124 u52 52) u71 71) u116 116),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z883,Z4116,Z883,Z883⟩,⟨(R u88 Z1634 88),Z4659,(R u88 Z1634 88),(R u88 Z1634 88)⟩,⟨(R u57 Z2490 57),Z6286,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3258,(R (R Z7287 u52 52) u116 116),Z3258,Z3258⟩⟩,⟨⟨Z1104,Z4240,Z1104,Z1104⟩,⟨(R u101 Z1897 101),(R Z5093 u14 14),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2755,(R (R Z6587 u52 52) u116 116),Z2755,Z2755⟩,⟨Z3339,Z7554,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z213 1) 37),Z3666,(R Z7771 u104 104),(R u37 (R u1 Z213 1) 37)⟩,⟨(R u91 Z1385 91),Z4424,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2203 108),Z5505,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 Z2940 121),(R (R Z6993 u70 70) u104 104),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z642 u14 14),Z3866,(R Z642 u14 14),(R Z642 u14 14)⟩,⟨Z1532,Z4560,Z1532,Z1532⟩,⟨Z2371,(R Z6094 u70 70),Z2371,Z2371⟩,⟨Z3173,(R Z7165 u71 71),Z3173,Z3173⟩⟩,⟨⟨Z924,(R Z4146 u14 14),Z924,Z924⟩,⟨(R u101 (R u65 Z1704 65) 101),Z4686,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2560,(R (R Z6387 u52 52) u116 116),Z2560,Z2560⟩,⟨Z3275,(R Z7354 u104 104),Z3275,Z3275⟩⟩,⟨⟨Z1167,Z4276,Z1167,Z1167⟩,⟨(R u37 Z1970 37),(R Z5129 u14 14),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2791,(R (R Z6657 u52 52) u116 116),Z2791,Z2791⟩,⟨Z3417,(R Z7592 u85 85),Z3417,Z3417⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3443,(R Z7600 u85 85),(R u1 Z6 1)⟩,⟨(R u88 Z1183 88),Z4286,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R u101 Z1995 101),(R Z5137 u14 14),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2800,Z6670,Z2800,Z2800⟩⟩,⟨⟨(R (R Z272 u14 14) u38 38),Z3692,(R (R Z7783 u52 52) u116 116),(R (R Z272 u14 14) u38 38)⟩,⟨(R u91 Z1392 91),Z4434,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u108 Z2250 108),Z5596,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u121 Z2945 121),(R Z6999 u70 70),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z657,Z3876,Z657,Z657⟩,⟨Z1537,Z4572,Z1537,Z1537⟩,⟨Z2377,(R Z6114 u71 71),Z2377,Z2377⟩,⟨Z3180,Z7178,Z3180,Z3180⟩⟩,⟨⟨Z931,(R Z4156 u14 14),Z931,Z931⟩,⟨(R Z1735 u38 38),Z4698,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2567 u52 52),(R Z6413 u85 85),(R Z2567 u52 52),(R Z2567 u52 52)⟩,⟨Z3280,(R Z7371 u104 104),Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3524,(R (R (R Z7627 u52 52) u85 85) u116 116),(R u65 Z27 65)⟩,⟨(R u88 (R u72 Z1243 72) 88),Z4322,(R u88 (R u72 Z1243 72) 88),(R u88 (R u72 Z1243 72) 88)⟩,⟨(R u121 Z2106 121),(R Z5177 u14 14),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2830,(R (R Z6890 u70 70) u71 71),Z2830,Z2830⟩⟩,⟨⟨Z475,Z3742,(R Z7811 u104 104),Z475⟩,⟨(R u91 Z1424 91),Z4466,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u108 Z2266 108),Z5748,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u121 Z2977 121),(R Z7025 u70 70),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u16 Z726 16),Z4058,(R u16 Z726 16),(R u16 Z726 16)⟩,⟨Z1553,Z4606,Z1553,Z1553⟩,⟨Z2418,Z6178,Z2418,Z2418⟩,⟨Z3200,Z7238,Z3200,Z3200⟩⟩,⟨⟨Z989,(R Z4184 u14 14),Z989,Z989⟩,⟨Z1791,Z4730,Z1791,Z1791⟩,⟨Z2613,(R (R Z6517 u52 52) u116 116),Z2613,Z2613⟩,⟨Z3300,(R Z7495 u85 85),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3578,(R (R Z7727 u52 52) u116 116),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1318,Z4364,Z1318,Z1318⟩,⟨(R u108 Z2145 108),Z5294,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨Z2862,(R Z6930 u70 70),Z2862,Z2862⟩⟩,⟨⟨Z511,Z3787,Z7846,Z511⟩,⟨Z1489,Z4502,Z1489,Z1489⟩,⟨(R u37 Z2291 37),Z5851,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R (R Z3073 u44 44) u52 52),(R Z7090 u71 71),(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨(R u16 (R (R Z798 u8 8) u14 14) 16),Z4094,(R u16 (R (R Z798 u8 8) u14 14) 16),(R u16 (R (R Z798 u8 8) u14 14) 16)⟩,⟨(R u91 Z1591 91),Z4640,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2449,(R Z6241 u85 85),Z2449,Z2449⟩,⟨Z3234,(R Z7266 u104 104),Z3234,Z3234⟩⟩,⟨⟨Z1057,Z4218,Z1057,Z1057⟩,⟨(R u37 Z1880 37),(R Z5078 u14 14),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u37 Z2714 37),Z6562,(R u37 Z2714 37),(R u37 Z2714 37)⟩,⟨Z3316,(R (R Z7527 u52 52) u116 116),Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u68 Z175 68),Z3633,(R (R Z7755 u52 52) u116 116),(R u68 Z175 68)⟩,⟨Z1358,Z4402,Z1358,Z1358⟩,⟨Z2170,Z5452,Z2170,Z2170⟩,⟨(R u57 Z2925 57),(R (R Z6965 u70 70) u85 85),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R (R Z589 u4 4) u44 44),Z3839,(R (R Z589 u4 4) u44 44),(R (R Z589 u4 4) u44 44)⟩,⟨Z1518,Z4534,Z1518,Z1518⟩,⟨Z2335,(R Z6058 u70 70),Z2335,Z2335⟩,⟨(R u121 Z3138 121),(R Z7135 u71 71),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z898,(R Z4124 u14 14),Z898,Z898⟩,⟨(R u88 Z1647 88),Z4666,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u121 Z2519 121),Z6362,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3264,(R (R Z7316 u52 52) u116 116),Z3264,Z3264⟩⟩,⟨⟨Z1115,Z4250,Z1115,Z1115⟩,⟨(R u101 Z1903 101),(R Z5100 u14 14),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2766,(R Z6608 u104 104),Z2766,Z2766⟩,⟨Z3376,(R (R Z7563 u52 52) u116 116),Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3470,(R (R Z7607 u85 85) u104 104),(R u1 Z11 1)⟩,⟨(R u88 (R u72 Z1230 72) 88),Z4294,(R u88 (R u72 Z1230 72) 88),(R u88 (R u72 Z1230 72) 88)⟩,⟨Z2028,(R Z5154 u14 14),Z2028,Z2028⟩,⟨Z2804,Z6678,Z2804,Z2804⟩⟩,⟨⟨(R Z323 u8 8),Z3708,(R (R Z7791 u52 52) u116 116),(R Z323 u8 8)⟩,⟨(R u27 Z1396 27),Z4442,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2254 108),Z5634,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u57 Z2949 57),(R (R (R Z7005 u52 52) u70 70) u116 116),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z669,Z3882,Z669,Z669⟩,⟨Z1541,Z4582,Z1541,Z1541⟩,⟨Z2381,(R Z6134 u71 71),Z2381,Z2381⟩,⟨Z3184,Z7204,Z3184,Z3184⟩⟩,⟨⟨Z935,(R Z4164 u14 14),Z935,Z935⟩,⟨Z1759,Z4708,Z1759,Z1759⟩,⟨Z2584,(R Z6426 u85 85),Z2584,Z2584⟩,⟨Z3284,(R Z7375 u104 104),Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3539,Z7688,(R u65 Z31 65)⟩,⟨(R u88 (R u72 Z1247 72) 88),Z4332,(R u88 (R u72 Z1247 72) 88),(R u88 (R u72 Z1247 72) 88)⟩,⟨Z2124,(R Z5188 u14 14),Z2124,Z2124⟩,⟨Z2839,(R (R Z6895 u70 70) u71 71),Z2839,Z2839⟩⟩,⟨⟨(R Z485 u14 14),Z3749,(R Z7815 u104 104),(R Z485 u14 14)⟩,⟨(R u91 Z1429 91),Z4476,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u108 Z2270 108),Z5752,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u121 Z2981 121),(R (R (R Z7032 u52 52) u70 70) u116 116),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z739,Z4066,Z739,Z739⟩,⟨(R u27 Z1560 27),Z4614,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2430,(R Z6202 u104 104),Z2430,Z2430⟩,⟨Z3204,(R Z7249 u104 104),Z3204,Z3204⟩⟩,⟨⟨(R (R Z1013 u4 4) u52 52),Z4194,(R (R Z1013 u4 4) u52 52),(R (R Z1013 u4 4) u52 52)⟩,⟨Z1814,Z5010,Z1814,Z1814⟩,⟨Z2632,(R Z6538 u104 104),Z2632,Z2632⟩,⟨Z3304,(R Z7500 u85 85),Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3593,(R Z7733 u104 104),(R u65 Z71 65)⟩,⟨Z1331,Z4372,Z1331,Z1331⟩,⟨Z2152,Z5320,Z2152,Z2152⟩,⟨(R (R Z2884 u24 24) u52 52),(R Z6949 u70 70),(R (R Z2884 u24 24) u52 52),(R (R Z2884 u24 24) u52 52)⟩⟩,⟨⟨(R u27 Z531 27),Z3813,(R (R Z7851 u52 52) u116 116),(R u27 Z531 27)⟩,⟨(R Z1498 u85 85),Z4510,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u101 Z2304 101),Z5871,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u108 Z3090 108),(R (R (R Z7099 u71 71) u85 85) u104 104),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨Z830,Z4102,Z830,Z830⟩,⟨(R u91 Z1598 91),Z4648,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2456 u44 44),Z6270,(R Z2456 u44 44),(R Z2456 u44 44)⟩,⟨Z3241,(R Z7270 u104 104),Z3241,Z3241⟩⟩,⟨⟨Z1067,Z4226,Z1067,Z1067⟩,⟨(R u101 Z1890 101),(R Z5085 u14 14),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u101 Z2729 101),(R Z6571 u104 104),(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3322,(R (R Z7535 u52 52) u116 116),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z184 68) 72),Z3642,Z7760,(R u72 (R u68 Z184 68) 72)⟩,⟨(R u91 Z1378 91),Z4410,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2193 u44 44),Z5477,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2930 121),(R Z6982 u70 70),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z605 68),Z3858,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R Z1525 u14 14),Z4542,(R Z1525 u14 14),(R Z1525 u14 14)⟩,⟨(R (R Z2353 u14 14) u38 38),(R Z6080 u70 70),(R (R Z2353 u14 14) u38 38),(R (R Z2353 u14 14) u38 38)⟩,⟨(R u121 Z3149 121),(R (R (R (R Z7148 u52 52) u71 71) u104 104) u116 116),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z907,(R Z4132 u14 14),Z907,Z907⟩,⟨(R u37 (R u1 Z1666 1) 37),Z4672,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2537,(R Z6372 u104 104),Z2537,Z2537⟩,⟨Z3268,(R Z7327 u85 85),Z3268,Z3268⟩⟩,⟨⟨(R u88 Z1134 88),Z4258,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u101 Z1939 101),(R Z5110 u14 14),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R Z2776 u38 38),(R (R (R Z6616 u52 52) u104 104) u116 116),(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3384,(R Z7582 u85 85),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3495,(R (R Z7611 u85 85) u104 104),(R u65 Z19 65)⟩,⟨(R u88 (R u72 Z1235 72) 88),Z4304,(R u88 (R u72 Z1235 72) 88),(R u88 (R u72 Z1235 72) 88)⟩,⟨(R (R Z2035 u8 8) u38 38),(R Z5162 u14 14),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨Z2810,(R (R Z6691 u52 52) u116 116),Z2810,Z2810⟩⟩,⟨⟨(R u1 Z415 1),Z3716,(R Z7803 u104 104),(R u1 Z415 1)⟩,⟨(R u27 Z1400 27),Z4450,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2258 108),Z5689,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u57 Z2953 57),(R (R Z7011 u70 70) u104 104),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z707,Z3891,Z707,Z707⟩,⟨Z1545,Z4590,Z1545,Z1545⟩,⟨Z2389,(R Z6150 u71 71),Z2389,Z2389⟩,⟨Z3192,(R (R Z7211 u52 52) u116 116),Z3192,Z3192⟩⟩,⟨⟨(R u27 Z954 27),(R Z4172 u14 14),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1763,Z4716,Z1763,Z1763⟩,⟨(R Z2588 u116 116),(R (R (R Z6435 u52 52) u85 85) u116 116),(R Z2588 u116 116),(R Z2588 u116 116)⟩,⟨Z3292,(R (R Z7392 u52 52) u116 116),Z3292,Z3292⟩⟩⟩,⟨⟨⟨Z35,Z3566,Z7695,Z35⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4346,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2136,Z5193,Z2136,Z2136⟩,⟨Z2850,(R (R Z6909 u70 70) u104 104),Z2850,Z2850⟩⟩,⟨⟨Z499,Z3757,Z7835,Z499⟩,⟨Z1455,Z4486,Z1455,Z1455⟩,⟨(R u108 Z2275 108),Z5819,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R (R Z7049 u52 52) u71 71) u116 116),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R Z773 u80 80),Z4076,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u27 Z1570 27),Z4622,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2434,(R (R Z6217 u52 52) u116 116),Z2434,Z2434⟩,⟨Z3208,Z7254,Z3208,Z3208⟩⟩,⟨⟨(R u88 (R u68 Z1021 68) 88),Z4204,(R u88 (R u68 Z1021 68) 88),(R u88 (R u68 Z1021 68) 88)⟩,⟨Z1819,(R Z5060 u14 14),Z1819,Z1819⟩,⟨(R Z2644 u116 116),Z6550,(R Z2644 u116 116),(R Z2644 u116 116)⟩,⟨Z3308,Z7516,Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3603,Z7739,(R u1 Z101 1)⟩,⟨Z1350,Z4380,Z1350,Z1350⟩,⟨(R u108 Z2157 108),Z5371,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u88 Z2894 88),(R (R (R Z6955 u52 52) u70 70) u116 116),(R u88 Z2894 88),(R u88 Z2894 88)⟩⟩,⟨⟨(R u91 Z550 91),Z3824,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1502,Z4518,Z1502,Z1502⟩,⟨(R u101 Z2313 101),(R Z6034 u70 70),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3105,(R (R Z7105 u71 71) u85 85),Z3105,Z3105⟩⟩,⟨⟨(R u65 Z859 65),Z4110,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u16 Z1622 16),Z4656,(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨(R u108 Z2473 108),(R (R Z6278 u52 52) u116 116),(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3251,Z7280,Z3251,Z3251⟩⟩,⟨⟨Z1101,Z4234,Z1101,Z1101⟩,⟨(R u101 Z1894 101),(R Z5090 u14 14),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u101 Z2740 101),Z6584,(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3333,(R (R (R Z7542 u52 52) u104 104) u116 116),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3658,(R (R Z7764 u52 52) u116 116),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u91 Z1382 91),Z4418,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2198 108),Z5493,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u121 Z2934 121),(R Z6990 u70 70),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z618,Z3862,Z618,Z618⟩,⟨Z1529,Z4550,Z1529,Z1529⟩,⟨Z2368,(R (R (R Z6086 u52 52) u70 70) u116 116),Z2368,Z2368⟩,⟨Z3166,(R Z7160 u71 71),Z3166,Z3166⟩⟩,⟨⟨Z918,(R Z4140 u14 14),Z918,Z918⟩,⟨(R u101 (R u65 Z1692 65) 101),Z4680,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2551,Z6384,Z2551,Z2551⟩,⟨Z3272,(R (R Z7349 u52 52) u116 116),Z3272,Z3272⟩⟩,⟨⟨Z1148,Z4266,Z1148,Z1148⟩,⟨(R u37 Z1961 37),(R Z5116 u14 14),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2784,(R Z6622 u104 104),Z2784,Z2784⟩,⟨Z3390,(R Z7588 u85 85),Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3512,(R Z7621 u85 85),(R u65 Z23 65)⟩,⟨(R u88 (R u72 Z1239 72) 88),Z4312,(R u88 (R u72 Z1239 72) 88),(R u88 (R u72 Z1239 72) 88)⟩,⟨(R u57 Z2076 57),(R Z5172 u14 14),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨Z2816,(R (R Z6700 u52 52) u116 116),Z2816,Z2816⟩⟩,⟨⟨(R u65 Z443 65),Z3722,(R Z7807 u104 104),(R u65 Z443 65)⟩,⟨(R u27 Z1404 27),Z4458,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u108 Z2262 108),Z5735,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u121 Z2973 121),(R (R Z7015 u70 70) u104 104),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R (R Z721 u70 70) u80 80),(R Z4050 u14 14),(R (R Z721 u70 70) u80 80),(R (R Z721 u70 70) u80 80)⟩,⟨Z1549,Z4598,Z1549,Z1549⟩,⟨Z2404,(R Z6160 u71 71),Z2404,Z2404⟩,⟨Z3196,(R (R Z7219 u85 85) u104 104),Z3196,Z3196⟩⟩,⟨⟨(R u91 Z979 91),(R Z4178 u14 14),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1782,Z4722,Z1782,Z1782⟩,⟨Z2592,Z6496,Z2592,Z2592⟩,⟨Z3296,(R Z7490 u85 85),Z3296,Z3296⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3572,(R (R (R Z7708 u52 52) u104 104) u116 116),(R u1 Z43 1)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4356,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2140 u44 44),Z5216,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨Z2856,(R (R Z6919 u70 70) u85 85),Z2856,Z2856⟩⟩,⟨⟨Z507,Z3776,(R (R Z7839 u52 52) u116 116),Z507⟩,⟨Z1473,Z4494,Z1473,Z1473⟩,⟨(R u37 Z2284 37),Z5847,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7067 u71 71),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u16 Z783 16),Z4086,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u91 Z1584 91),Z4632,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u16 Z2439 16),Z6224,(R u16 Z2439 16),(R u16 Z2439 16)⟩,⟨Z3219,Z7260,Z3219,Z3219⟩⟩,⟨⟨Z1044,Z4210,Z1044,Z1044⟩,⟨(R u68 Z1848 68),(R Z5072 u14 14),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u37 Z2703 37),(R (R Z6555 u52 52) u116 116),(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3312,Z7522,Z3312,Z3312⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3616,(R (R (R Z7744 u52 52) u104 104) u116 116),(R u65 Z129 65)⟩,⟨Z1354,Z4394,Z1354,Z1354⟩,⟨Z2161,Z5432,Z2161,Z2161⟩,⟨(R u57 Z2916 57),(R (R Z6960 u70 70) u85 85),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u91 Z558 91),Z3830,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1509,Z4526,Z1509,Z1509⟩,⟨(R u101 Z2322 101),(R Z6048 u70 70),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u57 Z3118 57),(R Z7127 u71 71),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z892,Z4118,Z892,Z892⟩,⟨Z1636,Z4660,Z1636,Z1636⟩,⟨(R u57 Z2493 57),(R Z6349 u85 85),(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3259,(R (R Z7288 u52 52) u116 116),Z3259,Z3259⟩⟩,⟨⟨Z1105,Z4242,Z1105,Z1105⟩,⟨(R u101 Z1898 101),(R Z5094 u14 14),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2757,(R (R Z6588 u52 52) u116 116),Z2757,Z2757⟩,⟨Z3341,Z7555,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3670,(R (R (R Z7772 u52 52) u104 104) u116 116),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u91 Z1387 91),Z4426,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2205 108),Z5507,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u121 Z2941 121),(R Z6995 u70 70),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z643 u14 14),Z3868,(R Z643 u14 14),(R Z643 u14 14)⟩,⟨Z1533,Z4562,Z1533,Z1533⟩,⟨Z2372,(R Z6096 u70 70),Z2372,Z2372⟩,⟨Z3174,(R (R (R Z7167 u52 52) u71 71) u116 116),Z3174,Z3174⟩⟩,⟨⟨Z926,(R Z4148 u14 14),Z926,Z926⟩,⟨Z1712,Z4688,Z1712,Z1712⟩,⟨Z2561,(R (R Z6388 u52 52) u116 116),Z2561,Z2561⟩,⟨Z3276,Z7357,Z3276,Z3276⟩⟩,⟨⟨Z1168,Z4278,Z1168,Z1168⟩,⟨(R u37 Z1971 37),(R Z5132 u14 14),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2792,(R (R Z6658 u52 52) u116 116),Z2792,Z2792⟩,⟨Z3432,(R (R (R Z7593 u52 52) u85 85) u116 116),Z3432,Z3432⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38591 ok38591)

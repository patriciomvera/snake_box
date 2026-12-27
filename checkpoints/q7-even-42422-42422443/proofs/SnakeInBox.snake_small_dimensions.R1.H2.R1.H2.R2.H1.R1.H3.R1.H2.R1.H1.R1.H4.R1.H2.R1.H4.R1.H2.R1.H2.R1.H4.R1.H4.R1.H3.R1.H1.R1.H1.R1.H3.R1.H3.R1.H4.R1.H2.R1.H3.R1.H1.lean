import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1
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
private def s29992 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342663) (lf 57349) (lf 57349)) (node (lf 15772016803) (lf 9150368772665060474908) (lf 15772016803) (lf 15772016803)) (node (lf 1827023) (lf 806234502379896840) (lf 1827023) (lf 1827023)) (node (lf 9372026984762097385646) (lf 129757271130206) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 92919001325701) (lf 1116999920173121560) (lf 92919001325701) (lf 92919001325701)) (node (lf 1466515) (lf 900814494748737576) (lf 1466515) (lf 1466515)) (node (lf 6376087579) (lf 1466472) (lf 6376087579) (lf 6376087579)) (lf 2023639)) (node (node (lf 10671546515) (lf 1035935129162006586) (lf 10671546515) (lf 10671546515)) (node (lf 35738222026781) (lf 963880282963492908) (lf 35738222026781) (lf 35738222026781)) (node (lf 6510338141) (lf 120955406614536) (lf 6510338141) (lf 6510338141)) (lf 141304358887647)) (node (node (lf 1351843) (lf 8486258962213521129496) (lf 1351843) (lf 1351843)) (node (lf 8657575993) (lf 1144030867007455316) (lf 8657575993) (lf 8657575993)) (node (lf 13282196226605860044840) (lf 140747018862606) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3383707))) (node (node (node (lf 1335443) (lf 3359079) (lf 1335443) (lf 1335443)) (node (lf 59926403915789) (lf 8855301932278463594524) (lf 59926403915789) (lf 59926403915789)) (node (lf 1974497) (lf 806234502648332300) (lf 1974497) (lf 1974497)) (node (lf 17248952559) (lf 8707854084876131860516) (lf 17248952559) (lf 17248952559))) (node (node (lf 94568470126724) (lf 1026927928028200990) (lf 94568470126724) (lf 94568470126724)) (node (lf 1564857) (lf 8412580081105698816040) (lf 1564857) (lf 1564857)) (node (lf 68725718556701) (lf 990882084149420068) (lf 68725718556701) (lf 68725718556701)) (lf 17114833147)) (node (node (lf 85232590957989897477251082) (lf 117661167542358) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 106115557187765) (lf 9371954890327439704108) (lf 106115557187765) (lf 106115557187765)) (node (lf 1876069) (lf 8707854069482969071624) (lf 1876069) (lf 1876069)) (lf 70927023808609)) (node (node (lf 95119098552483) (lf 9150548914451132366872) (lf 95119098552483) (lf 95119098552483)) (node (lf 1459221260487139394) (lf 1135033563357347942) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 2056427) (lf 90170288537626) (lf 2056427) (lf 2056427)) (lf 3326223))) (node (node (node (lf 11074117765) (lf 3482023) (lf 11074117765) (lf 11074117765)) (node (lf 7449468943) (lf 8855446047466539712540) (lf 7449468943) (lf 7449468943)) (node (lf 14295916741) (lf 1112497969141694478) (lf 14295916741) (lf 14295916741)) (node (lf 1859795) (lf 1071965570348154950) (lf 1859795) (lf 1859795))) (node (node (lf 1269907) (lf 878300894926897196) (lf 1269907) (lf 1269907)) (node (lf 3825639465) (lf 8855401018067335692328) (lf 3825639465) (lf 3825639465)) (node (lf 1135030266232520916) (lf 1071964475467087940) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 114852675792889672658288700)) (node (node (lf 51131384569883) (lf 1035945575126450262) (lf 51131384569883) (lf 51131384569883)) (node (lf 139100905971885) (lf 8855464071760653877294) (lf 139100905971885) (lf 139100905971885)) (node (lf 1099008066820260004) (lf 6936714439023520940044) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 116061638501487749844697152)) (node (node (lf 8412526040113556504708) (lf 8412426952121298173980) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98531217821735768159698950) (lf 9150593984532266614870) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 132507057823917) (lf 122056797306916) (lf 132507057823917) (lf 132507057823917)) (lf 3391797))) (node (node (node (lf 10134610055) (lf 3539325) (lf 10134610055) (lf 10134610055)) (node (lf 7583670313) (lf 6346436652957855711262) (lf 7583670313) (lf 7583670313)) (node (lf 1108003719927611542) (lf 16577429564) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 16712114405)) (node (node (lf 14295670937) (lf 1135014320159031342) (lf 14295670937) (lf 14295670937)) (node (lf 16711622825) (lf 9298275998224501112872) (lf 16711622825) (lf 16711622825)) (node (lf 140202833862871) (lf 140749501890664) (lf 140202833862871) (lf 140202833862871)) (lf 139104664527037)) (node (node (lf 52228882882575) (lf 1080990367493259366) (lf 52228882882575) (lf 52228882882575)) (node (lf 8523341855) (lf 1144024269400817728) (lf 8523341855) (lf 8523341855)) (node (lf 1108012517094375590) (lf 1062926485121990668) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 141303956250817)) (node (node (lf 57728185999397) (lf 900814493943431196) (lf 57728185999397) (lf 57728185999397)) (node (lf 876635) (lf 9298276037806919712880) (lf 876635) (lf 876635)) (node (lf 110620845065368920025317422) (lf 13154189380) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3375425)))) (node (node (node (node (lf 155655) (lf 3260747) (lf 155655) (lf 155655)) (node (lf 128655344124076) (lf 7084360458003596869660) (lf 128655344124076) (lf 128655344124076)) (node (lf 16040714439) (lf 990866690986631176) (lf 16040714439) (lf 16040714439)) (node (lf 70926084202605) (lf 15972810856) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 13490266249) (lf 878300893853155356) (lf 13490266249) (lf 13490266249)) (node (lf 11363716797751741530148) (lf 8412490009113151242280) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 14832853147) (lf 15839158380) (lf 14832853147) (lf 14832853147)) (lf 8121032761)) (node (node (lf 14429642887) (lf 1144021520219095098) (lf 14429642887) (lf 14429642887)) (node (lf 68723570860077) (lf 1117002670294368300) (lf 68723570860077) (lf 68723570860077)) (node (lf 15101321437) (lf 130851011411976) (lf 15101321437) (lf 15101321437)) (lf 140203773386943)) (node (node (lf 1859747) (lf 9150359763266782461976) (lf 1859747) (lf 1859747)) (node (lf 1153027620231151800) (lf 1117010368754810966) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7315742819) (lf 7305757407988951777294) (lf 7315742819) (lf 7315742819)) (lf 3293449))) (node (node (node (lf 1089541) (lf 3309929) (lf 1089541) (lf 1089541)) (node (lf 15906218149) (lf 1026930676673052700) (lf 15906218149) (lf 15906218149)) (node (lf 14698586323) (lf 98415686778892) (lf 14698586323) (lf 14698586323)) (node (lf 111830139851395718072385586) (lf 882808888037507132) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 9961593105864873598986) (lf 878300894658461736) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 1564851) (lf 1026930677478359080) (lf 1564851) (lf 1564851)) (node (lf 12839492372788973043740) (lf 891816085010481203) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 17114816747)) (node (node (lf 120407194837147) (lf 131954818703472) (lf 120407194837147) (lf 120407194837147)) (node (lf 103916399665325) (lf 9372026947921477763116) (lf 103916399665325) (lf 103916399665325)) (node (lf 57731139018789) (lf 78074720927756) (lf 57731139018789) (lf 57731139018789)) (lf 70927023611969)) (node (node (lf 125906229436579) (lf 9371954879332323426328) (lf 125906229436579) (lf 125906229436579)) (node (lf 125908377215173) (lf 1144046260170244208) (lf 125908377215173) (lf 125908377215173)) (node (lf 68727060930605) (lf 120956614574106) (lf 68727060930605) (lf 68727060930605)) (lf 3359007))) (node (node (node (lf 13221798021) (lf 3252619) (lf 13221798021) (lf 13221798021)) (node (lf 16040583343) (lf 8855464061865049227292) (lf 16040583343) (lf 16040583343)) (node (lf 16443416773) (lf 1112519959374577678) (lf 16443416773) (lf 16443416773)) (node (lf 2007157) (lf 1153051255569743976) (lf 2007157) (lf 2007157))) (node (node (lf 14161240211) (lf 1008913530458210348) (lf 14161240211) (lf 14161240211)) (node (lf 4362543129) (lf 8855446054063609479208) (lf 4362543129) (lf 4362543129)) (node (lf 1135030266232471708) (lf 108858631045171) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 141304224768221)) (node (node (lf 12684861595) (lf 1026943873429831776) (lf 12684861595) (lf 12684861595)) (node (lf 9298023808194401697964) (lf 9298023803242437673012) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1099008066820014244) (lf 8707601870102859120652) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 141304359002305)) (node (node (lf 6912598055) (lf 6420223628153316507676) (lf 6912598055) (lf 6912598055)) (node (lf 127008023044231) (lf 8855473106447699329120) (lf 127008023044231) (lf 127008023044231)) (node (lf 1080994218402152620) (lf 140748495257636) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3359031))) (node (node (node (lf 13356032135) (lf 3441023) (lf 13356032135) (lf 13356032135)) (node (lf 1369155862459154472) (lf 7895981169550786134046) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 8120885333) (lf 16577495108) (lf 8120885333) (lf 8120885333)) (lf 16980549845)) (node (node (lf 954848893111255172) (lf 109964250480692) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 94905178124558541550665754) (lf 8264925065921484406828) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 140202699612375) (lf 1153057310265835630) (lf 140202699612375) (lf 140202699612375)) (lf 9445872513900345131196)) (node (node (lf 87421577519247) (lf 1117024662070427760) (lf 87421577519247) (lf 87421577519247)) (node (lf 17114341567) (lf 9298167925027583557696) (lf 17114341567) (lf 17114341567)) (node (lf 66527500755045) (lf 9445804899425009385484) (lf 66527500755045) (lf 66527500755045)) (lf 9482770506747171700928)) (node (node (lf 101716168319113) (lf 8855211860285916020764) (lf 101716168319113) (lf 101716168319113)) (node (lf 1925327) (lf 135798813253640) (lf 1925327) (lf 1925327)) (node (lf 140203907735783) (lf 120959567364166) (lf 140203907735783) (lf 140203907735783)) (lf 3547567)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277149) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 4094009381) (lf 7896044218846057807900) (lf 4094009381) (lf 4094009381)) (node (lf 16040714383) (lf 1071955126732570632) (lf 16040714383) (lf 16040714383)) (node (lf 8657969263) (lf 140753461313646) (lf 8657969263) (lf 8657969263))) (node (node (lf 122891) (lf 1008913529384468508) (lf 122891) (lf 122891)) (node (lf 12416622757) (lf 900815594260381736) (lf 12416622757) (lf 12416622757)) (node (lf 14698569883) (lf 16577839214) (lf 14698569883) (lf 14698569883)) (lf 1153058410315284664)) (node (node (lf 3825410057) (lf 1008913531800387648) (lf 3825410057) (lf 3825410057)) (node (lf 68723839311925) (lf 8412670155297269645356) (lf 68723839311925) (lf 68723839311925)) (node (lf 140752589668572) (lf 9445471630853560107016) (lf 140752589668572) (lf 140752589668572)) (lf 9445881518900173848766)) (node (node (lf 55528894308389) (lf 1008916277895102488) (lf 55528894308389) (lf 55528894308389)) (node (lf 140750441906360) (lf 1135030264822464608) (lf 140750441906360) (lf 140750441906360)) (node (lf 16040960235) (lf 9445615749340171108366) (lf 16040960235) (lf 16040960235)) (lf 3244301))) (node (node (node (lf 2483134469) (lf 3260781) (lf 2483134469) (lf 2483134469)) (node (lf 103915460010125) (lf 1135017067730141212) (lf 103915460010125) (lf 103915460010125)) (node (lf 14698569875) (lf 1153057303689166860) (lf 14698569875) (lf 14698569875)) (node (lf 2007251) (lf 891820485338775620) (lf 2007251) (lf 2007251))) (node (node (lf 13892837519) (lf 963877533915988008) (lf 13892837519) (lf 13892837519)) (node (lf 1564823) (lf 1135017068535447592) (lf 1564823) (lf 1564823)) (node (lf 123709890977949) (lf 1071960077420576828) (lf 123709890977949) (lf 123709890977949)) (lf 9372081034554964132026)) (node (node (lf 837756402579759250) (lf 963886881576763476) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 139100906021021) (lf 1026930677881012270) (lf 139100906021021) (lf 139100906021021)) (node (lf 130307497681093) (lf 107761535320076) (lf 130307497681093) (lf 130307497681093)) (lf 70926889525345)) (node (node (lf 125906229469349) (lf 9150666008041444212760) (lf 125906229469349) (lf 125906229469349)) (node (lf 954873085387358340) (lf 8265105231896812109908) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 13429788193594314407980) (lf 130852219371546) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3227941))) (node (node (node (lf 2617319431) (lf 3449251) (lf 2617319431) (lf 2617319431)) (node (lf 1071961176664227982) (lf 8855473069064303984668) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6376054855) (lf 738675004706947098) (lf 6376054855) (lf 6376054855)) (lf 8121131061)) (node (node (lf 12147990675) (lf 1116999921515298860) (lf 12147990675) (lf 12147990675)) (node (lf 12953526453) (lf 8486529186987256873000) (lf 12953526453) (lf 12953526453)) (node (lf 69825498701855) (lf 1071965574978715718) (lf 69825498701855) (lf 69825498701855)) (lf 139105067049149)) (node (node (lf 12684861581) (lf 1135030264486920288) (lf 12684861581) (lf 12684861581)) (node (lf 4362592315) (lf 9298023806540972556346) (lf 4362592315) (lf 4362592315)) (node (lf 108203214782563847118798886) (lf 8117450174931155845132) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 141304358904001)) (node (node (lf 15503515811) (lf 8412471988117571960860) (lf 15503515811) (lf 15503515811)) (node (lf 8486466154191170060422) (lf 9372026976508780085344) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1957999) (lf 122058407919676) (lf 1957999) (lf 1957999)) (lf 3522871))) (node (node (node (lf 1188963496369373188) (lf 3309953) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1466419) (lf 8486285987109820284958) (lf 1466419) (lf 1466419)) (node (lf 8120885273) (lf 16577511494) (lf 8120885273) (lf 8120885273)) (lf 16443416757)) (node (node (lf 954862087519273092) (lf 1080971125033140276) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 16845873339) (lf 7084387488397454164012) (lf 16845873339) (lf 16845873339)) (node (lf 140202699579551) (lf 78074452492296) (lf 140202699579551) (lf 140202699579551)) (lf 9445872510601273245884)) (node (node (lf 122608365592719) (lf 1135043458626453624) (lf 122608365592719) (lf 122608365592719)) (node (lf 12819226783) (lf 9150666030031676768320) (lf 12819226783) (lf 12819226783)) (node (lf 66527500754985) (lf 103363622961166) (lf 66527500754985) (lf 66527500754985)) (lf 9482761497348356702400)) (node (node (lf 101166412513416) (lf 6862972507520915324956) (lf 101166412513416) (lf 101166412513416)) (node (lf 128657491869890) (lf 806221308240166920) (lf 128657491869890) (lf 128657491869890)) (node (lf 132507191861423) (lf 130855172161606) (lf 132507191861423) (lf 132507191861423)) (lf 3260741)))) (node (node (node (node (lf 1597573) (lf 3277151) (lf 1597573) (lf 1597573)) (node (lf 7315365933) (lf 9150422815860589019164) (lf 7315365933) (lf 7315365933)) (node (lf 1974479) (lf 9395658764) (lf 1974479) (lf 1974479)) (node (lf 8657969257) (lf 8117450188125295378468) (lf 8657969257) (lf 8657969257))) (node (node (lf 1206988890263601156) (lf 1135014318951071772) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 16443154597) (lf 8855247895680004816936) (lf 16443154597) (lf 16443154597)) (node (lf 51133398294557) (lf 846766893926080548) (lf 51133398294557) (lf 51133398294557)) (lf 2056315)) (node (node (lf 1269787) (lf 1116999922857476160) (lf 1269787) (lf 1269787)) (node (lf 68723570810909) (lf 9371909854331165917228) (lf 68723570810909) (lf 68723570810909)) (node (lf 15369789603) (lf 882780300735184904) (lf 15369789603) (lf 15369789603)) (lf 70927023841393)) (node (node (lf 88255274378863047984037892) (lf 7896161310237346398232) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1630403) (lf 1117018065336205412) (lf 1630403) (lf 1630403)) (node (lf 16040943843) (lf 9445732842930482954254) (lf 16040943843) (lf 16040943843)) (lf 3162383))) (node (node (node (lf 1122437) (lf 3211631) (lf 1122437) (lf 1122437)) (node (lf 1062952877763625100) (lf 9298113862040845713436) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 6241820741) (lf 806234502782550030) (lf 6241820741) (lf 6241820741)) (node (lf 2023603) (lf 1062957271447568452) (lf 2023603) (lf 2023603))) (node (node (lf 1155209) (lf 1080971124227833896) (lf 1155209) (lf 1155209)) (node (lf 2023575) (lf 9150539916047970631720) (lf 2023575) (lf 2023575)) (node (lf 139103322218709) (lf 107764152860740) (lf 139103322218709) (lf 139103322218709)) (lf 70926889492541)) (node (node (lf 981886983952621714) (lf 1080980471888609364) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 106115557073053) (lf 1144024268192858158) (lf 106115557073053) (lf 106115557073053)) (node (lf 134706081079461) (lf 9396092940) (lf 134706081079461) (lf 134706081079461)) (lf 70926621089857)) (node (node (lf 6641602578041397330052) (lf 9372080980121890029592) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1630279) (lf 9150593983432754987092) (lf 1630279) (lf 1630279)) (node (lf 139104127639781) (lf 103365099356196) (lf 139104127639781) (lf 139104127639781)) (lf 3211569))) (node (node (node (lf 9597689991) (lf 3375485) (lf 9597689991) (lf 9597689991)) (node (lf 4362461225) (lf 9372026939125384740892) (lf 4362461225) (lf 4362461225)) (node (lf 122609976631447) (lf 12013830180) (lf 122609976631447) (lf 122609976631447)) (lf 7852564565)) (node (node (lf 12147990681) (lf 109964250431534) (lf 12147990681) (lf 12147990681)) (node (lf 12953526441) (lf 8855473075661373751336) (lf 12953526441) (lf 12953526441)) (node (lf 105785658228184424664186910) (lf 1071977669606621276) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (lf 141304224653533)) (node (node (lf 990895282651873420) (lf 1080989267981631588) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4228341807) (lf 1008916280579457088) (lf 4228341807) (lf 4228341807)) (node (lf 127008828350631) (lf 9445615748240659480588) (lf 127008828350631) (lf 127008828350631)) (lf 141304224751809)) (node (node (lf 8486285992611741450374) (lf 9297915703657241051164) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13490512009) (lf 8855473108646722584676) (lf 13490512009) (lf 13490512009)) (node (lf 69826438324327) (lf 140750105870396) (lf 69826438324327) (lf 69826438324327)) (lf 3522875))) (node (node (node (lf 10268778631) (lf 963877532842246168) (lf 10268778631) (lf 10268778631)) (node (lf 417811) (lf 1080973872335814686) (lf 417811) (lf 417811)) (node (lf 8120967193) (lf 16577691740) (lf 8120967193) (lf 8120967193)) (lf 974935)) (node (node (lf 10268893331) (lf 878307492936286266) (lf 10268893331) (lf 10268893331)) (node (lf 9224227824150620029082) (lf 8855301941074556616748) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9371954918371161129118) (lf 90169080578056) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 115457138711704186634747966)) (node (node (lf 999903581552459918) (lf 7822176175558769311768) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1581121) (lf 9372062987713613070400) (lf 1581121) (lf 1581121)) (node (lf 66528037642281) (lf 122055320911886) (lf 66528037642281) (lf 66528037642281)) (lf 3252619)) (node (node (lf 15772016813) (lf 8264925057125391384604) (lf 15772016813) (lf 15772016813)) (node (lf 7449862223) (lf 12013600776) (lf 7449862223) (lf 7449862223)) (node (lf 9372026984762366017742) (lf 129757136912476) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3211591))))) (node (node (node (node (node (lf 155653) (lf 3162443) (lf 155653) (lf 155653)) (node (lf 15772115119) (lf 9297942725255005323292) (lf 15772115119) (lf 15772115119)) (node (lf 1958095) (lf 846775145363636232) (lf 1958095) (lf 1958095)) (node (lf 9372022478413690945710) (lf 130856782774366) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 110511187370117) (lf 1135014318682636312) (lf 110511187370117) (lf 110511187370117)) (node (lf 1482805) (lf 7822194198753371848744) (lf 1482805) (lf 1482805)) (node (lf 14967087323) (lf 974952) (lf 14967087323) (lf 14967087323)) (lf 2039929)) (node (node (lf 14429642899) (lf 1080971125435793466) (lf 14429642899) (lf 14429642899)) (node (lf 68723839311931) (lf 1008916279237279788) (lf 68723839311931) (lf 68723839311931)) (node (lf 70925010329693) (lf 122054918258696) (lf 70925010329693) (lf 70925010329693)) (lf 141304358887615)) (node (node (lf 15235063971) (lf 8855193843688383250456) (lf 15235063971) (lf 15235063971)) (node (lf 11806492703664705601592) (lf 1008923977697722454) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 13282196226605860028456) (lf 7231862345302922264590) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3178761))) (node (node (node (lf 1597587) (lf 3408231) (lf 1597587) (lf 1597587)) (node (lf 59927477723149) (lf 9150449837458353291292) (lf 59927477723149) (lf 59927477723149)) (node (lf 131956429406408) (lf 846775145632071692) (lf 131956429406408) (lf 131956429406408)) (node (lf 17248952557) (lf 9445795905419894161444) (lf 17248952557) (lf 17248952557))) (node (node (lf 1171471) (lf 1080971123556745246) (lf 1171471) (lf 1171471)) (node (lf 1515687) (lf 8855301938875533361192) (lf 1515687) (lf 1515687)) (node (lf 12839492374438441861204) (lf 1062947929356861476) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 16980599019)) (node (node (lf 85232590957988797898440714) (lf 123158725681248) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 106115557187757) (lf 9298185928430976794668) (lf 106115557187757) (lf 106115557187757)) (node (lf 57731139264581) (lf 999873891047030792) (lf 57731139264581) (lf 57731139264581)) (lf 70927023808577)) (node (node (lf 99517145063587) (lf 8855446045267516456984) (lf 99517145063587) (lf 99517145063587)) (node (lf 1459212463387459588) (lf 1144040762612105318) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 1941613) (lf 103364428267546) (lf 1941613) (lf 1941613)) (lf 3162395))) (node (node (node (lf 13221601413) (lf 3359091) (lf 13221601413) (lf 13221601413)) (node (lf 11745419407) (lf 9150593952646429409308) (lf 11745419407) (lf 11745419407)) (node (lf 134705007206597) (lf 98415820996622) (lf 134705007206597) (lf 134705007206597)) (node (lf 1859763) (lf 1153030364848783430) (lf 1859763) (lf 1859763))) (node (node (lf 1728659) (lf 878304193461829676) (lf 1728659) (lf 1728659)) (node (lf 3825639449) (lf 9150548923247225389096) (lf 3825639449) (lf 3825639449)) (node (lf 1008927827197329564) (lf 1112519962998456388) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 114852675792889672121417788)) (node (node (lf 51131384569869) (lf 1080981571400237142) (lf 51131384569869) (lf 51131384569869)) (node (lf 139100905971869) (lf 9298276001523035996206) (lf 139100905971869) (lf 139100905971869)) (node (lf 1062975421309026468) (lf 7231862344203410636812) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 141304359002361)) (node (node (lf 8412526040113757855876) (lf 8855148809891132719132) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 127007486189767) (lf 9371954913417183887446) (lf 127007486189767) (lf 127007486189767)) (node (lf 139104396091565) (lf 11006705700) (lf 139104396091565) (lf 139104396091565)) (lf 3424565))) (node (node (node (lf 11208351879) (lf 3359103) (lf 11208351879) (lf 11208351879)) (node (lf 7583834157) (lf 8412471989217083588638) (lf 7583834157) (lf 7583834157)) (node (lf 1108007568553853078) (lf 13153894451) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 16712114389)) (node (node (lf 14295474309) (lf 1144021519413788718) (lf 14295474309) (lf 14295474309)) (node (lf 16711622809) (lf 9372062974519473537064) (lf 16711622809) (lf 16711622809)) (node (lf 123710025162911) (lf 1071986465699643500) (lf 123710025162911) (lf 123710025162911)) (lf 139104664395965)) (node (node (lf 52231030431759) (lf 1117019164512288870) (lf 52231030431759) (lf 52231030431759)) (node (lf 12953575611) (lf 8265096213702441074752) (lf 12953575611) (lf 12953575611)) (node (lf 1108016365720617126) (lf 1071933684510949388) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 141303956119745)) (node (node (lf 57727112224777) (lf 7822194192156302082076) (lf 57727112224777) (lf 57727112224777)) (node (lf 12175328519692063621130) (lf 9372063014101892137072) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 110621361578709332567638062) (lf 129755526299716) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 3408193)))) (node (node (node (node (lf 286727) (lf 3293515) (lf 286727) (lf 286727)) (node (lf 128655344107682) (lf 9297969746852769595420) (lf 128655344107682) (lf 128655344107682)) (node (lf 13893165199) (lf 98415418343432) (lf 13893165199) (lf 13893165199)) (node (lf 7584211053) (lf 17180917864) (lf 7584211053) (lf 7584211053))) (node (node (lf 110512261243017) (lf 878307490923020316) (lf 110512261243017) (lf 110512261243017)) (node (lf 11363716799950764785700) (lf 8855211866882985787432) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 14967070931) (lf 16577822828) (lf 14967070931) (lf 14967070931)) (lf 113643749955258445950943288)) (node (node (lf 7895918115861830975622) (lf 109964250579008) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 68723570860061) (lf 1135017068803883052) (lf 68723570860061) (lf 68723570860061)) (node (lf 141302345490653) (lf 140746616209416) (lf 141302345490653) (lf 141302345490653)) (lf 9445881521099734106334)) (node (node (lf 1351717) (lf 8264925054926368129048) (lf 1351717) (lf 1351717)) (node (lf 1153027620231151800) (lf 1144031966519083094) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 8255283307) (lf 8117450176030667472910) (lf 8255283307) (lf 8255283307)) (lf 3326217))) (node (node (node (lf 872488965) (lf 3178861) (lf 872488965) (lf 872488965)) (node (lf 12684992653) (lf 1035937875927810076) (lf 12684992653) (lf 12684992653)) (node (lf 14295916691) (lf 1062947927746248716) (lf 14295916691) (lf 14295916691)) (node (lf 2023669) (lf 8707746011679214305340) (lf 2023669) (lf 2023669))) (node (node (lf 10671480967) (lf 878304193193394216) (lf 10671480967) (lf 10671480967)) (node (lf 1466535) (lf 1035937876733116456) (lf 1466535) (lf 1466535)) (node (lf 12839492374438441811996) (lf 990895278289027123) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 17114816731)) (node (node (lf 120409073885339) (lf 136352865214584) (lf 120409073885339) (lf 120409073885339)) (node (lf 103916399665309) (lf 9372062976718496792620) (lf 103916399665309) (lf 103916399665309)) (node (lf 59930162274341) (lf 84671790792716) (lf 59930162274341) (lf 59930162274341)) (lf 70926889590897)) (node (node (lf 99517413531813) (lf 8486529178191163850776) (lf 99517413531813) (lf 99517413531813)) (node (lf 117111478853765) (lf 1135043458961997944) (lf 117111478853765) (lf 117111478853765)) (node (lf 68726792429613) (lf 122056126218266) (lf 68726792429613) (lf 68726792429613)) (lf 3440927))) (node (node (node (lf 1105927) (lf 3375481) (lf 1105927) (lf 1105927)) (node (lf 16040452239) (lf 9150611967044938924060) (lf 16040452239) (lf 16040452239)) (node (lf 1098999269653364932) (lf 10335182874) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 8389599349) (lf 9445804952201567518828) (lf 8389599349) (lf 8389599349))) (node (node (lf 10537345171) (lf 1026927928967725100) (lf 10537345171) (lf 10537345171)) (node (lf 8120705081) (lf 9150593959243499175976) (lf 8120705081) (lf 8120705081)) (node (lf 1826911) (lf 108863664488518) (lf 1826911) (lf 1826911)) (lf 141304224768189)) (node (node (lf 14832345243) (lf 1035951072684589152) (lf 14832345243) (lf 14832345243)) (node (lf 9298010295745849426076) (lf 1144024268595511348) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1892455) (lf 7231970430594467725324) (lf 1892455) (lf 1892455)) (lf 141304358969585)) (node (node (lf 11745435815) (lf 7084306414808068325404) (lf 11745435815) (lf 11745435815)) (node (lf 8486466157489772093634) (lf 9150621011627589025888) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1135039063399415980) (lf 107764756545596) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3408183))) (node (node (node (lf 7305658333200028598407) (lf 3473791) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1369155863667130412) (lf 8264916051025648255006) (lf 1369155863667130412) (lf 1369155863667130412)) (node (lf 5839167513) (lf 13288128563) (lf 5839167513) (lf 5839167513)) (lf 16980549813)) (node (node (lf 954862087519273106) (lf 1008913530995081268) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 11585104751532957909018) (lf 6862999537914772619308) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 122610245099679) (lf 76974940848136) (lf 122610245099679) (lf 122610245099679)) (lf 9445872513900345000124)) (node (node (lf 105014032031887) (lf 1135039060579942512) (lf 105014032031887) (lf 105014032031887)) (node (lf 12819325103) (lf 9371954901322555981888) (lf 12819325103) (lf 12819325103)) (node (lf 57731273498665) (lf 84671925010446) (lf 57731273498665) (lf 57731273498665)) (lf 9482770506747171569856)) (node (node (lf 828755251310133384) (lf 9150359765465805717532) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1794243) (lf 2023475) (lf 1794243) (lf 1794243)) (node (lf 132507192058031) (lf 122059079008326) (lf 132507192058031) (lf 132507192058031)) (lf 3178821)))) (node (node (node (node (lf 1106053) (lf 3293533) (lf 1106053) (lf 1106053)) (node (lf 3020201997) (lf 8264979100320919928860) (lf 3020201997) (lf 3020201997)) (node (lf 1695945) (lf 1153019920025387016) (lf 1695945) (lf 1695945)) (node (lf 70926084186217) (lf 7231970443788607258660) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 221195) (lf 1026927927893983260) (lf 221195) (lf 221195)) (node (lf 12685058213) (lf 8264925063722461151272) (lf 12685058213) (lf 12685058213)) (node (lf 16846119067) (lf 17180917811) (lf 16846119067) (lf 16846119067)) (lf 1153058410315284664)) (node (node (lf 10268893321) (lf 1026927930309902400) (lf 10268893321) (lf 10268893321)) (node (lf 68723839311917) (lf 9150539918246993887276) (lf 68723839311917) (lf 68723839311917)) (node (lf 6913040483) (lf 846751503716155400) (lf 6913040483) (lf 6913040483)) (lf 9408965512754617893054)) (node (node (lf 55528894341157) (lf 1080973871933161496) (lf 55528894341157) (lf 55528894341157)) (node (lf 565315) (lf 1144037464077221984) (lf 565315) (lf 565315)) (node (lf 15906726115) (lf 9445624756539425865742) (lf 15906726115) (lf 15906726115)) (lf 3260685))) (node (node (node (lf 4630618117) (lf 3309933) (lf 4630618117) (lf 4630618117)) (node (lf 130304812884133) (lf 1144024266984898588) (lf 130304812884133) (lf 130304812884133)) (node (lf 8043744303020015894674) (lf 9529876494) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2007219) (lf 990899677141106756) (lf 2007219) (lf 2007219))) (node (node (lf 927837191354310790) (lf 1008913530189774888) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 2023615) (lf 1144024267790204968) (lf 2023615) (lf 2023615)) (node (lf 139103053766869) (lf 891820490371940420) (lf 139103053766869) (lf 139103053766869)) (lf 2072701)) (node (node (lf 981871590655615122) (lf 1008922877850550356) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 106115557138605) (lf 1035937877135769646) (lf 106115557138605) (lf 106115557138605)) (node (lf 130307497681061) (lf 108861046964236) (lf 130307497681061) (lf 130307497681061)) (lf 70926889525313)) (node (node (lf 125905424130181) (lf 9298239960631389061144) (lf 125905424130181) (lf 125905424130181)) (node (lf 1026930679425286276) (lf 9150548947436481200212) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 13429788191944845590572) (lf 140747824168986) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3309861))) (node (node (node (lf 4764803079) (lf 3473785) (lf 4764803079) (lf 4764803079)) (node (lf 3154485289) (lf 9150620974244193681436) (lf 3154485289) (lf 3154485289)) (node (lf 5839052823) (lf 846761396367941658) (lf 5839052823) (lf 5839052823)) (lf 8389566565)) (node (node (lf 14295474323) (lf 1135014320024813612) (lf 14295474323) (lf 14295474323)) (node (lf 12416622761) (lf 8855464068462118993960) (lf 12416622761) (lf 12416622761)) (node (lf 69825364418591) (lf 120953259130931) (lf 69825364418591) (lf 69825364418591)) (lf 141304224719085)) (node (node (lf 14832345229) (lf 1144037459110920259) (lf 14832345229) (lf 14832345229)) (node (lf 4362592303) (lf 1144024268998164538) (lf 4362592303) (lf 4362592303)) (node (lf 108203214755541699262988326) (lf 882782499758440460) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 141304358772929)) (node (node (lf 11745419399) (lf 8486258964412544385052) (lf 11745419399) (lf 11745419399)) (node (lf 8486466157489704943750) (lf 9298276029010826690656) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 69826572574823) (lf 12617318460) (lf 69826572574823) (lf 69826572574823)) (lf 3359035))) (node (node (node (lf 1188972292462395396) (lf 878307490654584856) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 434227) (lf 963880282023968798) (lf 434227) (lf 434227)) (node (lf 8120967253) (lf 14764703795) (lf 8120967253) (lf 8120967253)) (lf 991351)) (node (node (lf 2080579607) (lf 1116999922052169780) (lf 2080579607) (lf 2080579607)) (node (lf 138001394393243) (lf 9297996777246626889772) (lf 138001394393243) (lf 138001394393243)) (node (lf 9371954918371161194702) (lf 84671522357256) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 2089087)) (node (node (lf 855771350710796430) (lf 1144050657881211000) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 17114325167) (lf 9298239982621621616704) (lf 17114325167) (lf 17114325167)) (node (lf 66528037642341) (lf 107761669537806) (lf 66528037642341) (lf 66528037642341)) (lf 3162371)) (node (node (lf 101166412497032) (lf 7084333436405832597532) (lf 101166412497032) (lf 101166412497032)) (node (lf 6375989319) (lf 806222407751811080) (lf 6375989319) (lf 6375989319)) (node (lf 140203773485231) (lf 140750776959046) (lf 140203773485231) (lf 140203773485231)) (lf 3293509)))) (node (node (node (node (lf 1204359) (lf 3318163) (lf 1204359) (lf 1204359)) (node (lf 7315234829) (lf 9297996768450533867548) (lf 7315234829) (lf 7315234829)) (node (lf 16175079625) (lf 12013633548) (lf 16175079625) (lf 16175079625)) (node (lf 13577380161132323242088) (lf 8707745998485074772004) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1206988891270258698) (lf 878294296917508126) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 9002857885867424759972) (lf 8412553059507934543912) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 68725987057749) (lf 882803944261713956) (lf 68725987057749) (lf 68725987057749)) (lf 8523849851)) (node (node (lf 32437673631771) (lf 1135014321366990912) (lf 32437673631771) (lf 32437673631771)) (node (lf 95507501207548606221221916) (lf 8855446056262632734764) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 15772475619) (lf 8117459179931387346952) (lf 15772475619) (lf 15772475619)) (lf 70927023841377)) (node (node (lf 88255274414891845003001860) (lf 8265096191712208519192) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1728707) (lf 1144039663100477540) (lf 1728707) (lf 1728707)) (node (lf 16846282987) (lf 1152999578523205646) (lf 16846282987) (lf 16846282987)) (lf 3211535))) (node (node (node (lf 11074084997) (lf 3285391) (lf 11074084997) (lf 11074084997)) (node (lf 1433647) (lf 8265105201110486532124) (lf 1433647) (lf 1433647)) (node (lf 7852433477) (lf 1112492471583473678) (lf 7852433477) (lf 7852433477)) (node (lf 2056419) (lf 1071964470836527172) (lf 2056419) (lf 2056419))) (node (node (lf 9530605704) (lf 1116999921246863400) (lf 9530605704) (lf 9530605704)) (node (lf 9076653869361316282518) (lf 8265105207707556298792) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 123709890928797) (lf 135802840219716) (lf 123709890928797) (lf 123709890928797)) (lf 70926889361469)) (node (node (lf 1286173) (lf 1117009268907638868) (lf 1286173) (lf 1286173)) (node (lf 139101174472877) (lf 8855446057362144362542) (lf 139101174472877) (lf 139101174472877)) (node (lf 130307497435301) (lf 129751768203276) (lf 130307497435301) (lf 130307497435301)) (lf 70926620958785)) (node (node (lf 8412526040113757855906) (lf 6420178592157042720796) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12027736550504854511682) (lf 9298185950421209350228) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 130307900350637) (lf 107763145932836) (lf 130307900350637) (lf 130307900350637)) (lf 3309873))) (node (node (node (lf 10134560903) (lf 3391869) (lf 10134560903) (lf 10134560903)) (node (lf 7583686697) (lf 9298275991627431346204) (lf 7583686697) (lf 7583686697)) (node (lf 122609976533143) (lf 16577232932) (lf 122609976533143) (lf 122609976533143)) (lf 7852564533)) (node (node (lf 14295474329) (lf 1035935128356700206) (lf 14295474329) (lf 14295474329)) (node (lf 12953526425) (lf 9150620980841263448104) (lf 12953526425) (lf 12953526425)) (node (lf 105785658228184424664121374) (lf 122057804021854) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 141304224653501)) (node (node (lf 1302559) (lf 1117018065000661092) (lf 1302559) (lf 1302559)) (node (lf 4228341791) (lf 1080973874617516096) (lf 4228341791) (lf 4228341791)) (node (lf 131407143297191) (lf 990868890815528972) (lf 131407143297191) (lf 131407143297191)) (lf 141304224686273)) (node (node (lf 1384489) (lf 9371702679952213475356) (lf 1384489) (lf 1384489)) (node (lf 13490495625) (lf 9150621013826612281444) (lf 13490495625) (lf 13490495625)) (node (lf 69826438324271) (lf 108864805060676) (lf 69826438324271) (lf 69826438324271)) (lf 3277117))) (node (node (node (lf 11342520455) (lf 1008913529116033048) (lf 11342520455) (lf 11342520455)) (node (lf 1482931) (lf 1144024267119116318) (lf 1482931) (lf 1482931)) (node (lf 1794139) (lf 14898937907) (lf 1794139) (lf 1794139)) (lf 2040055)) (node (node (lf 10671562903) (lf 109964250529850) (lf 10671562903) (lf 10671562903)) (node (lf 1548349) (lf 9150449846254446313516) (lf 1548349) (lf 1548349)) (node (lf 9371954918370892693662) (lf 103363220307976) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 115457138711704186634616894)) (node (node (lf 999903581552427150) (lf 7895963151853741735960) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 4362592317) (lf 9372081002112122585152) (lf 4362592317) (lf 4362592317)) (node (lf 13282196226605860044900) (lf 9530310670) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3318163)) (node (node (lf 12550774947) (lf 8412499009715336232988) (lf 12550774947) (lf 12550774947)) (node (lf 6375989263) (lf 9127780360) (lf 6375989263) (lf 6375989263)) (node (lf 9372026984762366017710) (lf 130856648556636) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3227975))))) (node (node (node (node (node (lf 286725) (lf 3195211) (lf 286725) (lf 286725)) (node (lf 102266259734690) (lf 9371729701549977747484) (lf 102266259734690) (lf 102266259734690)) (node (lf 1695887) (lf 882803942382665736) (lf 1695887) (lf 1695887)) (node (lf 1974385) (lf 140752387571806) (lf 1974385) (lf 1974385))) (node (node (lf 11342651529) (lf 878294296783290396) (lf 11342651529) (lf 11342651529)) (node (lf 93091568025198314593337380) (lf 7895981175048344272936) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14832853203) (lf 2023528) (lf 14832853203) (lf 14832853203)) (lf 8121131113)) (node (node (lf 10671546503) (lf 1116999922454822970) (lf 10671546503) (lf 10671546503)) (node (lf 33539064504365) (lf 1035937877001551916) (lf 33539064504365) (lf 33539064504365)) (node (lf 8657838175) (lf 9127657480) (lf 8657838175) (lf 8657838175)) (lf 141304358756543)) (node (node (lf 1368227) (lf 7822194189957278826520) (lf 1368227) (lf 1368227)) (node (lf 141300197744829) (lf 1035945575461994582) (lf 141300197744829) (lf 141300197744829)) (node (lf 1925227) (lf 8781388847497343172622) (lf 1925227) (lf 1925227)) (lf 3211529))) (node (node (node (lf 1597603) (lf 3457383) (lf 1597603) (lf 1597603)) (node (lf 12684992677) (lf 9298023790048298139676) (lf 12684992677) (lf 12684992677)) (node (lf 5839167571) (lf 882803942651101196) (lf 5839167571) (lf 5839167571)) (node (lf 140753663541484) (lf 7305793462074738245692) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 9961593097067773902854) (lf 1116999920575774750) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 1515671) (lf 963880282695057448) (lf 1515671) (lf 1515671)) (node (lf 12839366271999406669852) (lf 1071955128611618852) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 16980599003)) (node (node (lf 85232590957989897410068490) (lf 125357748936804) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 106115557187741) (lf 9150666019036560490540) (lf 106115557187741) (lf 106115557187741)) (node (lf 59930430971973) (lf 1152996279988322312) (lf 59930430971973) (lf 59930430971973)) (lf 70927023743073)) (node (node (lf 125905424130211) (lf 9150593950447406153752) (lf 125905424130211) (lf 125905424130211)) (node (lf 1459221259480481796) (lf 1117024662405972080) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 68727060930661) (lf 107762474844186) (lf 68727060930661) (lf 68727060930661)) (lf 3195163))) (node (node (node (lf 1351813) (lf 3391859) (lf 1351813) (lf 1351813)) (node (lf 16040452263) (lf 9298167905236374257692) (lf 16040452263) (lf 16040452263)) (node (lf 14832804037) (lf 1062947927880466446) (lf 14832804037) (lf 14832804037)) (node (lf 1728691) (lf 9445795924111591833670) (lf 1728691) (lf 1728691))) (node (node (lf 10403111059) (lf 878307491996762156) (lf 10403111059) (lf 10403111059)) (node (lf 8120639541) (lf 8412724196293774934056) (lf 8120639541) (lf 8120639541)) (node (lf 1135030266232520860) (lf 1153057307447263300) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 114852675792886373586534460)) (node (node (lf 1279072875734867994) (lf 1117010368419266646) (lf 1279072875734867994) (lf 1279072875734867994)) (node (lf 139100905906333) (lf 7084387492795500675124) (lf 139100905906333) (lf 139100905906333)) (node (lf 1099004218327990436) (lf 8117306059743079727116) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 141304359002353)) (node (node (lf 3154452519) (lf 9371657643955939688476) (lf 3154452519) (lf 3154452519)) (node (lf 127008023060679) (lf 8855473100950141190230) (lf 127008023060679) (lf 127008023060679)) (node (lf 139104127590573) (lf 129753378816036) (lf 139104127590573) (lf 139104127590573)) (lf 3473717))) (node (node (node (lf 13355835527) (lf 3383707) (lf 13355835527) (lf 13355835527)) (node (lf 7583834153) (lf 8855193846986918133790) (lf 7583834153) (lf 7583834153)) (node (lf 9076798001593970114710) (lf 13154803780) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 16712114357)) (node (node (lf 14295670941) (lf 878304193998700596) (lf 14295670941) (lf 14295670941)) (node (lf 1531963) (lf 9372080988917983051816) (lf 1531963) (lf 1531963)) (node (lf 140202833862863) (lf 1112519965682810988) (lf 140202833862863) (lf 140202833862863)) (lf 139104127525053)) (node (node (lf 10551816850382935736334) (lf 1135033563021803622) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12953575599) (lf 8855446067257749012544) (lf 12953575599) (lf 12953575599)) (node (lf 9076870067985174806694) (lf 1152998479011577868) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 141303419248833)) (node (node (lf 7046766601) (lf 8264916049926136627228) (lf 7046766601) (lf 7046766601)) (node (lf 1695939) (lf 9372081028500401651824) (lf 1695939) (lf 1695939)) (node (lf 132507192090855) (lf 130855037943876) (lf 132507192090855) (lf 132507192090855)) (lf 3440961)))) (node (node (node (node (lf 548871) (lf 3342667) (lf 548871) (lf 548871)) (node (lf 128655344124066) (lf 7084387479601361141788) (lf 128655344124066) (lf 128655344124066)) (node (lf 16040845519) (lf 135798813687816) (lf 16040845519) (lf 16040845519)) (node (lf 70926084202601) (lf 130857722298476) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 7379454317793297612932) (lf 109964250284060) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 103916265447589) (lf 9150359772062875484200) (lf 103916265447589) (lf 103916265447589)) (node (lf 16846151899) (lf 15972810803) (lf 16846151899) (lf 16846151899)) (lf 141303956283577)) (node (node (lf 1253401) (lf 954870336271843392) (lf 1253401) (lf 1253401)) (node (lf 35738221977645) (lf 1144024268058640428) (lf 35738221977645) (lf 35738221977645)) (node (lf 17248821471) (lf 6936714436824497684488) (lf 17248821471) (lf 17248821471)) (lf 9445881521099734106302)) (node (node (lf 29140078370853) (lf 9150368770466037219352) (lf 29140078370853) (lf 29140078370853)) (node (lf 140750441922748) (lf 1035951073020133472) (lf 140750441922748) (lf 140750441922748)) (node (lf 7449960547) (lf 882783599270068238) (lf 7449960547) (lf 7449960547)) (lf 3178765))) (node (node (node (lf 2483101701) (lf 3195245) (lf 2483101701) (lf 2483101701)) (node (lf 15906349229) (lf 1080973872201596956) (lf 15906349229) (lf 15906349229)) (node (lf 14698602707) (lf 1071955127001006092) (lf 14698602707) (lf 14698602707)) (node (lf 2056437) (lf 8781532987974186729532) (lf 2056437) (lf 2056437))) (node (node (lf 11745222791) (lf 878307491728326696) (lf 11745222791) (lf 11745222791)) (node (lf 1466519) (lf 1080973873006903336) (lf 1466519) (lf 1466519)) (node (lf 123709890978005) (lf 103361072824371) (lf 123709890978005) (lf 123709890978005)) (lf 17114816699)) (node (node (lf 102815008776339) (lf 138551888470140) (lf 102815008776339) (lf 102815008776339)) (node (lf 139100906021045) (lf 900825490267832366) (lf 139100906021045) (lf 139100906021045)) (node (lf 107598678076773038304280612) (lf 90169349013516) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 70926889590881)) (node (node (lf 95119098552453) (lf 8855464059666025971736) (lf 95119098552453) (lf 95119098552453)) (node (lf 125907571875973) (lf 1144050658216755320) (lf 125907571875973) (lf 125907571875973)) (node (lf 13429788193594314408036) (lf 10335617050) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3178789))) (node (node (node (lf 1006706695) (lf 3408249) (lf 1006706695) (lf 1006706695)) (node (lf 131403384938639) (lf 9298185919634883772444) (lf 131403384938639) (lf 131403384938639)) (node (lf 1761367) (lf 12013748250) (lf 1761367) (lf 1761367)) (lf 8121131109)) (node (node (lf 12147957907) (lf 1035935128222482476) (lf 12147957907) (lf 12147957907)) (node (lf 8120639529) (lf 9298167911833444024360) (lf 8120639529) (lf 8120639529)) (node (lf 69825498701911) (lf 108859637956678) (lf 69825498701911) (lf 69825498701911)) (lf 139105067180253)) (node (node (lf 103914386186381) (lf 1080987068958376032) (lf 103914386186381) (lf 103914386186381)) (node (lf 9298023808193998979228) (lf 8855446060660679245876) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 61029942616135) (lf 8707709956493916209164) (lf 61029942616135) (lf 61029942616135)) (lf 141304358969569)) (node (node (lf 11342766215) (lf 900812294920142876) (lf 11342766215) (lf 11342766215)) (node (lf 7896134315035445444742) (lf 9150666047623862812768) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1135037413930598572) (lf 108864268189756) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3424567))) (node (node (node (lf 1122313) (lf 3539327) (lf 1122313) (lf 1122313)) (node (lf 1369155863667130408) (lf 9297933719155262193694) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 8120967255) (lf 13289021510) (lf 8120967255) (lf 8120967255)) (lf 16443547861)) (node (node (lf 954862087250788484) (lf 1026927929504596020) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 12819341499) (lf 7084360466799689891884) (lf 12819341499) (lf 12819341499)) (node (lf 140202699612319) (lf 8117197971152999383048) (lf 140202699612319) (lf 140202699612319)) (lf 9445872513899808129212)) (node (node (lf 122606218076303) (lf 1144046255204073539) (lf 122606218076303) (lf 122606218076303)) (node (lf 12819325087) (lf 8855464081656258527296) (lf 12819325087) (lf 12819325087)) (node (lf 66528037642343) (lf 6936669404126758780942) (lf 66528037642343) (lf 66528037642343)) (lf 9482770506746634698944)) (node (node (lf 101166412513444) (lf 9297933718055750565916) (lf 101166412513444) (lf 101166412513444)) (node (lf 1925315) (lf 135802302988339) (lf 1925315) (lf 1925315)) (node (lf 140203907735759) (lf 13288407110) (lf 140203907735759) (lf 140203907735759)) (lf 3195205)))) (node (node (node (node (lf 1204357) (lf 3342685) (lf 1204357) (lf 1204357)) (node (lf 7315234853) (lf 8412553052910864777244) (lf 7315234853) (lf 7315234853)) (node (lf 16175079631) (lf 1153057303420731400) (lf 16175079631) (lf 16175079631)) (node (lf 7584194665) (lf 8707709969688055742500) (lf 7584194665) (lf 7584194665))) (node (node (lf 1155085) (lf 1080971123422527516) (lf 1155085) (lf 1155085)) (node (lf 134702859460773) (lf 8412499016312405999656) (lf 134702859460773) (lf 134702859460773)) (node (lf 9224371956933029675162) (lf 17181335680) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 136905708437688)) (node (node (lf 12416393353) (lf 1035935129564659776) (lf 12416393353) (lf 12416393353)) (node (lf 68723839311901) (lf 9298113870836938735660) (lf 68723839311901) (lf 68723839311901)) (node (lf 15504023779) (lf 7305793433487435923464) (lf 15504023779) (lf 15504023779)) (lf 2105473)) (node (node (lf 88253503491431971867082756) (lf 1117002668952191000) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 581699) (lf 1035953272043389028) (lf 581699) (lf 581699)) (node (lf 16846266603) (lf 8191345238716696985614) (lf 16846266603) (lf 16846266603)) (lf 3293453))) (node (node (node (lf 4630814725) (lf 3342701) (lf 4630814725) (lf 4630814725)) (node (lf 130303739076749) (lf 8265096193911231774748) (lf 130303739076749) (lf 130303739076749)) (node (lf 1744981) (lf 12013649934) (lf 1744981) (lf 1744981)) (node (lf 2056439) (lf 8707854102468317904964) (lf 2056439) (lf 2056439))) (node (node (lf 1171597) (lf 1026927928699289640) (lf 1171597) (lf 1171597)) (node (lf 1368215) (lf 7896161319033439420456) (lf 1368215) (lf 1368215)) (node (lf 121510733455517) (lf 1112497972765573188) (lf 121510733455517) (lf 121510733455517)) (lf 70926889607277)) (node (node (lf 981886983952629915) (lf 1026937276360065108) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 106115557138589) (lf 1080973873409556526) (lf 106115557138589) (lf 106115557138589)) (node (lf 125909316706469) (lf 120955675049996) (lf 125909316706469) (lf 125909316706469)) (lf 70926889394241)) (node (node (lf 125906229502117) (lf 9298275989428408090648) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412670170696942895236) (lf 8412724220483030745172) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 13429788193594314358828) (lf 6936714446720102334490) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3326245))) (node (node (node (lf 1543626759) (lf 3187075) (lf 1543626759) (lf 1543626759)) (node (lf 4362461229) (lf 9150666010240467468316) (lf 4362461229) (lf 4362461229)) (node (lf 52232641470535) (lf 98416626303002) (lf 52232641470535) (lf 52232641470535)) (lf 8389566549)) (node (node (lf 14295670931) (lf 1144021519279570988) (lf 14295670931) (lf 14295670931)) (node (lf 12416622745) (lf 9150611973642008690728) (lf 12416622745) (lf 12416622745)) (node (lf 105785658228184424664186958) (lf 120958292394076) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 141304224719069)) (node (node (lf 14832607389) (lf 1144037463741677664) (lf 14832607389) (lf 14832607389)) (node (lf 4362592287) (lf 8855446063959214129210) (lf 4362592287) (lf 4362592287)) (node (lf 108203214782563297027211302) (lf 8707745985290935238668) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 141304224751857)) (node (node (lf 15503581351) (lf 8855193845887406506012) (lf 15503581351) (lf 15503581351)) (node (lf 13490512069) (lf 9372063005305799114848) (lf 13490512069) (lf 13490512069)) (node (lf 62129856897071) (lf 129754989428796) (lf 62129856897071) (lf 62129856897071)) (lf 3440955))) (node (node (node (lf 1188972293469052934) (lf 109964250251288) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 483379) (lf 1008916278297755678) (lf 483379) (lf 483379)) (node (lf 6510256153) (lf 14765416540) (lf 6510256153) (lf 6510256153)) (lf 1040503)) (node (node (lf 5838675991) (lf 1135014320561684532) (lf 5838675991) (lf 5838675991)) (node (lf 12819325083) (lf 7822284272944942678060) (lf 12819325083) (lf 12819325083)) (node (lf 8265145767599913156766) (lf 7231817306008113594376) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 70927023726687)) (node (node (lf 999886538786652302) (lf 1144052856904466556) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 17114325151) (lf 9372026958916594040896) (lf 17114325151) (lf 17114325151)) (node (lf 62129454227497) (lf 108861181181966) (lf 62129454227497) (lf 62129454227497)) (lf 3195139)) (node (node (lf 11745468579) (lf 7822203199355556839452) (lf 11745468579) (lf 11745468579)) (node (lf 7449731143) (lf 693629112828510216) (lf 7449731143) (lf 7449731143)) (node (lf 140203773452463) (lf 122060555403356) (lf 140203773452463) (lf 140203773452463)) (lf 3342661)))) (node (node (node (node (lf 1335431) (lf 3514795) (lf 1335431) (lf 1335431)) (node (lf 33538124849165) (lf 900825489059872796) (lf 33538124849165) (lf 33538124849165)) (node (lf 1843401) (lf 9396215820) (lf 1843401) (lf 1843401)) (node (lf 141303419363565) (lf 8781532974780047196196) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 9887652997285959254020) (lf 878307491057238046) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 93696104730989123072213014) (lf 900825489865179176) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 53332555767837) (lf 1112496871106445348) (lf 53332555767837) (lf 53332555767837)) (lf 8389615675)) (node (node (lf 85231410240267290920763402) (lf 1144021520621748288) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 95509714830349899919622172) (lf 9150593961442522431532) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 15504007331) (lf 891787499989942280) (lf 15504007331) (lf 15504007331)) (lf 70927023841345)) (node (node (lf 88255274414894044026257412) (lf 9150539907251877609496) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1859779) (lf 1080990367828803686) (lf 1859779) (lf 1859779)) (node (lf 1958123) (lf 9445795893325266255886) (lf 1958123) (lf 1958123)) (lf 3244303))) (node (node (node (lf 13221568645) (lf 3309935) (lf 13221568645) (lf 13221568645)) (node (lf 3154436111) (lf 9371909845535072895004) (lf 3154436111) (lf 3154436111)) (node (lf 121510330785989) (lf 882803942785318926) (lf 121510330785989) (lf 121510330785989)) (node (lf 2056403) (lf 1153029265337155652) (lf 2056403) (lf 2056403))) (node (node (lf 1204243) (lf 1135014319756378152) (lf 1204243) (lf 1204243)) (node (lf 1515577) (lf 8412679160297501147176) (lf 1515577) (lf 1515577)) (node (lf 139103322218653) (lf 1062957276212330564) (lf 139103322218653) (lf 139103322218653)) (lf 68726792364093)) (node (node (lf 33537051025421) (lf 1135023667417153620) (lf 33537051025421) (lf 33537051025421)) (node (lf 139101174472861) (lf 9150593962542034059310) (lf 139101174472861) (lf 139101174472861)) (node (lf 134705543946405) (lf 130851279847436) (lf 134705543946405) (lf 134705543946405)) (lf 70926084087873)) (node (node (lf 8412490009117514285188) (lf 7895918118056491204636) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12027664488512300269574) (lf 9150666041026793046100) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 139104127639725) (lf 108862657576996) (lf 139104127639725) (lf 139104127639725)) (lf 3326257))) (node (node (node (lf 11208302727) (lf 3416479) (lf 11208302727) (lf 11208302727)) (node (lf 7583834159) (lf 9372062967922403770396) (lf 7583834159) (lf 7583834159)) (node (lf 1108007568553951430) (lf 12616958003) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 7852433461)) (node (node (lf 12147957893) (lf 1080971124630487086) (lf 12147957893) (lf 12147957893)) (node (lf 16711688377) (lf 9150666016837537234984) (lf 16711688377) (lf 16711688377)) (node (lf 123710025195735) (lf 129754385449064) (lf 123710025195735) (lf 123710025195735)) (lf 141304224522429)) (node (node (lf 52228882915351) (lf 1135032463510175844) (lf 52228882915351) (lf 52228882915351)) (node (lf 8523341883) (lf 1117002671636545600) (lf 8523341883) (lf 8523341883)) (node (lf 1108016365720846534) (lf 8707854071681992327180) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 141304224555201)) (node (node (lf 2751766537) (lf 6420241642551826022428) (lf 2751766537) (lf 2751766537)) (node (lf 110514207752328) (lf 9150666049822886068324) (lf 110514207752328) (lf 110514207752328)) (node (lf 69826438291503) (lf 120959433146436) (lf 69826438291503) (lf 69826438291503)) (lf 3309885))) (node (node (node (lf 92919001325703) (lf 1035935126880305176) (lf 92919001325703) (lf 92919001325703)) (node (lf 1532083) (lf 8855473070163815612446) (lf 1532083) (lf 1532083)) (node (lf 6376104027) (lf 16577708126) (lf 6376104027) (lf 6376104027)) (lf 2089207)) (node (node (lf 10268893319) (lf 1008913531397734458) (lf 10268893319) (lf 10268893319)) (node (lf 35738222026805) (lf 9298023798844391161900) (lf 35738222026805) (lf 35738222026805)) (node (lf 9371950412022486253726) (lf 107761266884616) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 141304358985967)) (node (node (lf 1335331) (lf 8264898033328603856920) (lf 1335331) (lf 1335331)) (node (lf 4362575929) (lf 1008922878186094676) (lf 4362575929) (lf 4362575929)) (node (lf 13282160193960349040680) (lf 129751902421006) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3326211)) (node (node (lf 15772000419) (lf 8486285986010308657180) (lf 15772000419) (lf 15772000419)) (node (lf 7449731087) (lf 16577003528) (lf 7449731087) (lf 7449731087)) (node (lf 8855513644349823500462) (lf 140752253354076) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3260743))))) (node (node (node (node (node (lf 548869) (lf 3244363) (lf 548869) (lf 548869)) (node (lf 128654538801314) (lf 6862999529118679597084) (lf 128654538801314) (lf 128654538801314)) (node (lf 14966972615) (lf 891787497708085256) (lf 14966972615) (lf 14966972615)) (node (lf 62129856946281) (lf 15838576744) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 13490135177) (lf 878296495806578716) (lf 13490135177) (lf 13490135177)) (node (lf 11363716799950966136882) (lf 8264916056523206393896) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 16846135515) (lf 15838576691) (lf 16846135515) (lf 16846135515)) (lf 8658034793)) (node (node (lf 14429708439) (lf 1135014320964337722) (lf 14429708439) (lf 14429708439)) (node (lf 68723570860085) (lf 1080973873275338796) (lf 68723570860085) (lf 68723570860085)) (node (lf 8657838173) (lf 129751499767816) (lf 8657838173) (lf 8657838173)) (lf 140204578824415)) (node (node (lf 15235080355) (lf 8264916047727113371672) (lf 15235080355) (lf 15235080355)) (node (lf 106115624304824) (lf 1080981571735781462) (lf 106115624304824) (lf 106115624304824)) (node (lf 7449976939) (lf 9445471634152094990350) (lf 7449976939) (lf 7449976939)) (lf 3227913))) (node (node (node (lf 873787397950718084) (lf 3178857) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 11611185293) (lf 9371810766343270563868) (lf 11611185293) (lf 11611185293)) (node (lf 14430150867) (lf 891811141905858572) (lf 14430150867) (lf 14430150867)) (node (lf 1007733) (lf 8117450201319434911804) (lf 1007733) (lf 1007733))) (node (node (lf 9961593105863866925062) (lf 878296496611885096) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 2023609) (lf 1008916278968844328) (lf 2023609) (lf 2023609)) (node (lf 12839492374438441861148) (lf 882808893070671932) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 16980598971)) (node (node (lf 102815008792731) (lf 126457260564582) (lf 102815008792731) (lf 102815008792731)) (node (lf 139101174472891) (lf 9298239971626505338924) (lf 139101174472891) (lf 139101174472891)) (node (lf 59930430971941) (lf 9445795890026731372552) (lf 59930430971941) (lf 59930430971941)) (lf 70927023743041)) (node (node (lf 99517413499043) (lf 9298167903037351002136) (lf 99517413499043) (lf 99517413499043)) (node (lf 11953940565910645915652) (lf 1135039060915486832) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 62129722662957) (lf 108861986488346) (lf 62129722662957) (lf 62129722662957)) (lf 3490077))) (node (node (node (lf 1613957) (lf 3473779) (lf 1613957) (lf 1613957)) (node (lf 12819226767) (lf 9371954881531346681884) (lf 12819226767) (lf 12819226767)) (node (lf 16443482325) (lf 1071955127135223822) (lf 16443482325) (lf 16443482325)) (node (lf 9224480056518695862450) (lf 1071986461069115496) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14161207443) (lf 109964250415148) (lf 14161207443) (lf 14161207443)) (node (lf 4362543145) (lf 8486511172588747358248) (lf 4362543145) (lf 4362543145)) (node (lf 1135028616763703452) (lf 990900775847247923) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 141304224768237)) (node (node (lf 10537361549) (lf 1135024766928781398) (lf 10537361549) (lf 10537361549)) (node (lf 7084401006900703232156) (lf 9297996781644673400884) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 9003074083391570215076) (lf 738667311682322444) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 141304359002337)) (node (node (lf 6912548903) (lf 6346436651858344083484) (lf 6912548903) (lf 6912548903)) (node (lf 127007083520135) (lf 9298185957018279116896) (lf 127007083520135) (lf 127007083520135)) (node (lf 1135039063399416036) (lf 130852890460196) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3522869))) (node (node (node (lf 13355901063) (lf 3408255) (lf 13355901063) (lf 13355901063)) (node (lf 1369129474180087848) (lf 7084324430306089467934) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 6510272597) (lf 13154312260) (lf 6510272597) (lf 6510272597)) (lf 16980549861)) (node (node (lf 810733705035399300) (lf 878307492533633076) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 11585104751533025091634) (lf 900815594528817196) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 140202833862815) (lf 1153051255569743923) (lf 140202833862815) (lf 140202833862815)) (lf 9445872513900345131228)) (node (node (lf 10551960982613777367054) (lf 1144040762276560998) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 12953575583) (lf 9150593972437638709312) (lf 12953575583) (lf 12953575583)) (node (lf 62129454243941) (lf 9445795892225754628108) (lf 62129454243941) (lf 62129454243941)) (lf 9482770506747171700960)) (node (node (lf 92919941079177) (lf 8412490002516081475612) (lf 92919941079177) (lf 92919941079177)) (node (lf 1794255) (lf 9372081032898448162936) (lf 1794255) (lf 1794255)) (node (lf 140203907735787) (lf 140750642741316) (lf 140203907735787) (lf 140203907735787)) (lf 3522881)))) (node (node (node (node (lf 286739) (lf 3178845) (lf 286739) (lf 286739)) (node (lf 1417261) (lf 7822257242551085383708) (lf 1417261) (lf 1417261)) (node (lf 14966972559) (lf 1062947927477813256) (lf 14966972559) (lf 14966972559)) (node (lf 7584211049) (lf 140753327095916) (lf 7584211049) (lf 7584211049))) (node (node (lf 106507) (lf 954870333855924252) (lf 106507) (lf 106507)) (node (lf 12685090997) (lf 9371720700947792756776) (lf 12685090997) (lf 12685090997)) (node (lf 14967070875) (lf 15973376110) (lf 14967070875) (lf 14967070875)) (lf 140754200477940)) (node (node (lf 1677910025) (lf 963877535526600768) (lf 1677910025) (lf 1677910025)) (node (lf 35738221977629) (lf 8265096202707324796972) (lf 35738221977629) (lf 35738221977629)) (node (lf 17248821469) (lf 8117306057544056471560) (lf 17248821469) (lf 17248821469)) (lf 9445881521099733975230)) (node (node (lf 55528357437477) (lf 963880281621315608) (lf 55528357437477) (lf 55528357437477)) (node (lf 140750441922744) (lf 1117015866312949856) (lf 140750441922744) (lf 140750441922744)) (node (lf 8255299691) (lf 8781532962685419290638) (lf 8255299691) (lf 8255299691)) (lf 3195149))) (node (node (node (lf 4630585349) (lf 3244397) (lf 4630585349) (lf 4630585349)) (node (lf 15906218125) (lf 1117002669220626460) (lf 15906218125) (lf 15906218125)) (node (lf 14430134419) (lf 1153019920293822476) (lf 14430134419) (lf 14430134419)) (node (lf 2007267) (lf 9445615774628938547260) (lf 2007267) (lf 2007267))) (node (node (lf 11745353871) (lf 109964250382376) (lf 11745353871) (lf 11745353871)) (node (lf 1564839) (lf 1117002670025932840) (lf 1564839) (lf 1564839)) (node (lf 139103322218715) (lf 103366106349628) (lf 139103322218715) (lf 139103322218715)) (lf 16846119099)) (node (node (lf 120409073901723) (lf 139651400097918) (lf 120409073901723) (lf 120409073901723)) (node (lf 139100906021037) (lf 8265006131814288850990) (lf 139100906021037) (lf 139100906021037)) (node (lf 107598678058756990325784612) (lf 103363488743436) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 70926889590849)) (node (node (lf 125905692598437) (lf 8855473066865280729112) (lf 125905692598437) (lf 125905692598437)) (node (lf 1026937276696404162) (lf 1144052857240010876) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 13429734148749317144620) (lf 129752707727386) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3195173))) (node (node (node (lf 1543577607) (lf 3424633) (lf 1543577607) (lf 1543577607)) (node (lf 131404458745999) (lf 9371972895929856196636) (lf 131404458745999) (lf 131404458745999)) (node (lf 6376054867) (lf 16577151002) (lf 6376054867) (lf 6376054867)) (lf 8121131093)) (node (node (lf 14295441555) (lf 1080971124496269356) (lf 14295441555) (lf 14295441555)) (node (lf 8120639513) (lf 9371954888128416448552) (lf 8120639513) (lf 8120639513)) (node (lf 53332690001951) (lf 1062958375723958342) (lf 53332690001951) (lf 53332690001951)) (lf 139105067180221)) (node (node (lf 121508719730843) (lf 1117015865977405536) (lf 121508719730843) (lf 121508719730843)) (node (lf 1564735) (lf 9372026952319524274228) (lf 1564735) (lf 1564735)) (node (lf 61029942616103) (lf 7305793435686459179020) (lf 61029942616103) (lf 61029942616103)) (lf 141304358969537)) (node (node (lf 15503532199) (lf 8264898035527627112476) (lf 15503532199) (lf 15503532199)) (node (lf 8486430125394151096454) (lf 9298240000213807661152) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1135039063399366828) (lf 120958896275516) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3473719))) (node (node (node (lf 9740061028098481635332) (lf 3178881) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1369155863667114024) (lf 9371720695450234617886) (lf 1369155863667114024) (lf 1369155863667114024)) (node (lf 6510272537) (lf 13288529990) (lf 6510272537) (lf 6510272537)) (lf 16443547829)) (node (node (lf 954862087519223940) (lf 1035935128759353396) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 12685107355) (lf 9297969755648862617644) (lf 12685107355) (lf 12685107355)) (node (lf 122609976598687) (lf 9445363544462503018504) (lf 122609976598687) (lf 122609976598687)) (lf 9335178535360133824700)) (node (node (lf 122606218043535) (lf 1144046259834699888) (lf 122606218043535) (lf 122606218043535)) (node (lf 17114325179) (lf 8855473088855513284672) (lf 17114325179) (lf 17114325179)) (node (lf 62129454243881) (lf 90169483231246) (lf 62129454243881) (lf 62129454243881)) (lf 9482770504547611443392)) (node (node (lf 92919873962120) (lf 9371720694350722990108) (lf 92919873962120) (lf 92919873962120)) (node (lf 1925339) (lf 135804450734131) (lf 1925339) (lf 1925339)) (node (lf 140203907735727) (lf 129755660517446) (lf 140203907735727) (lf 140203907735727)) (lf 3227973)))) (node (node (node (node (lf 1335429) (lf 3162463) (lf 1335429) (lf 1335429)) (node (lf 4094009357) (lf 8855274910680699322396) (lf 4094009357) (lf 4094009357)) (node (lf 1843407) (lf 806222408020246540) (lf 1843407) (lf 1843407)) (node (lf 8657969261) (lf 7305793448880598712356) (lf 8657969261) (lf 8657969261))) (node (node (lf 1206980094170578948) (lf 1116999920441557020) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 16443220149) (lf 8412526037910170271784) (lf 16443220149) (lf 16443220149)) (node (lf 1810525) (lf 17181892736) (lf 1810525) (lf 1810525)) (lf 140754200477880)) (node (node (lf 101165338640520) (lf 1080971125838446656) (lf 101165338640520) (lf 101165338640520)) (node (lf 68723570810925) (lf 8265105209906579554348) (lf 68723570810925) (lf 68723570810925)) (node (lf 15772459235) (lf 8191237149027105013768) (lf 15772459235) (lf 15772459235)) (lf 70927023841401)) (node (node (lf 88255274414894044227608610) (lf 1144024266716463128) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1614019) (lf 1080989268317175908) (lf 1614019) (lf 1614019)) (node (lf 1941739) (lf 8781650056275731136526) (lf 1941739) (lf 1941739)) (lf 3326221))) (node (node (node (lf 9463472261) (lf 3162479) (lf 9463472261) (lf 9463472261)) (node (lf 130304812884109) (lf 8412670146501176623132) (lf 130304812884109) (lf 130304812884109)) (node (lf 5704933445) (lf 16577052686) (lf 5704933445) (lf 5704933445)) (node (lf 2023651) (lf 999906876395864132) (lf 2023651) (lf 2023651))) (node (node (lf 1171593) (lf 1035935127954047016) (lf 1171593) (lf 1171593)) (node (lf 2023591) (lf 8265096200508301541416) (lf 2023591) (lf 2023591)) (node (lf 139103053766813) (lf 999906881429028932) (lf 139103053766813) (lf 139103053766813)) (lf 70926889492573)) (node (node (lf 981886983818403986) (lf 1035944475614822484) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 139101174472885) (lf 1117002670428586030) (lf 139101174472885) (lf 139101174472885)) (node (lf 134706081079493) (lf 122055186694156) (lf 134706081079493) (lf 134706081079493)) (lf 70926621089889)) (node (node (lf 125906229436549) (lf 9372062965723380514840) (lf 125906229436549) (lf 125906229436549)) (node (lf 1026937276495052932) (lf 8855446078252865290324) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 139104396091627) (lf 8781496940485470027802) (lf 139104396091627) (lf 139104396091627)) (lf 3178801))) (node (node (node (lf 4764852231) (lf 3219847) (lf 4764852231) (lf 4764852231)) (node (lf 7583686701) (lf 9298239962830412316700) (lf 7583686701) (lf 7583686701)) (node (lf 122609976631495) (lf 11006271524) (lf 122609976631495) (lf 122609976631495)) (lf 8389566517)) (node (node (lf 10537345157) (lf 878307492130979886) (lf 10537345157) (lf 10537345157)) (node (lf 16711622837) (lf 9371972902526925963304) (lf 16711622837) (lf 16711622837)) (node (lf 105784551419033653416149022) (lf 135804450832476) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 141304224719037)) (node (node (lf 121508719730829) (lf 1035953271707844708) (lf 121508719730829) (lf 121508719730829)) (node (lf 8523358271) (lf 963880284305670208) (lf 8523358271) (lf 8523358271)) (node (lf 131407143526599) (lf 8781532961585907662860) (lf 131407143526599) (lf 131407143526599)) (lf 141304224751841)) (node (node (lf 15503515783) (lf 9150341751067296202780) (lf 15503515783) (lf 15503515783)) (node (lf 110514274869385) (lf 9372081019704308629600) (lf 110514274869385) (lf 110514274869385)) (node (lf 69826572574767) (lf 130854501072956) (lf 69826572574767) (lf 69826572574767)) (lf 3506491))) (node (node (node (lf 1188972293469052932) (lf 954870333587488792) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 417827) (lf 1026930676807270430) (lf 417827) (lf 417827)) (node (lf 8120868889) (lf 14764925020) (lf 8120868889) (lf 8120868889)) (lf 974951)) (node (node (lf 5838725143) (lf 1144021519816441908) (lf 5838725143) (lf 5838725143)) (node (lf 16845856923) (lf 8265006130714777223212) (lf 16845856923) (lf 16845856923)) (node (lf 9371954918371161194654) (lf 693629116385280008) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 115457138711704186634747998)) (node (node (lf 999903581552459926) (lf 6862891440528599253016) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 9371810785588751483038) (lf 9298276011418640646208) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 66527500738601) (lf 120955809267726) (lf 66527500738601) (lf 66527500738601)) (lf 3227907)) (node (node (lf 12550791341) (lf 7895990175650529263644) (lf 12550791341) (lf 12550791341)) (node (lf 5302181903) (lf 9127223304) (lf 5302181903) (lf 5302181903)) (node (lf 140203773255855) (lf 14764802140) (lf 140203773255855) (lf 140203773255855)) (lf 3162439)))) (node (node (node (node (lf 1597575) (lf 3457381) (lf 1597575) (lf 1597575)) (node (lf 59927477723173) (lf 8265006121918684200988) (lf 59927477723173) (lf 59927477723173)) (node (lf 1974473) (lf 16577036300) (lf 1974473) (lf 1974473)) (node (lf 16175194349) (lf 8707755005684329529380) (lf 16175194349) (lf 16175194349))) (node (node (lf 11611119757) (lf 109964250300446) (lf 11611119757) (lf 11611119757)) (node (lf 1515699) (lf 8265006128515753967656) (lf 1515699) (lf 1515699)) (node (lf 68725987057693) (lf 891802890870874148) (lf 68725987057693) (lf 68725987057693)) (lf 8523833403)) (node (node (lf 85232590831888008332066826) (lf 116561655914580) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 95509714816837451367415836) (lf 9298167914032467279916) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 8634112179769926238370) (lf 990866691792273416) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 70927023808625)) (node (node (lf 88255274414894044227608580) (lf 8265105198911463276568) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1613893) (lf 1117019164847833190) (lf 1613893) (lf 1613893)) (node (lf 1925347) (lf 9445804900524521013262) (lf 1925347) (lf 1925347)) (lf 3293455))) (node (node (node (lf 1155205) (lf 3457393) (lf 1155205) (lf 1155205)) (node (lf 4228243471) (lf 8412724189696705167388) (lf 4228243471) (lf 4228243471)) (node (lf 14832804051) (lf 891811142040076302) (lf 14832804051) (lf 14832804051)) (node (lf 2056371) (lf 9445795923012080205892) (lf 2056371) (lf 2056371))) (node (node (lf 1237139) (lf 1144021519011135528) (lf 1237139) (lf 1237139)) (node (lf 4362543157) (lf 8486466136592473571368) (lf 4362543157) (lf 4362543157)) (node (lf 139103053717661) (lf 1112518863486812228) (lf 139103053717661) (lf 139103053717661)) (lf 114852675792889672658419772)) (node (node (lf 51129237069837) (lf 1008923977362178134) (lf 51129237069837) (lf 51129237069837)) (node (lf 103915996946589) (lf 9298167915131978907694) (lf 103915996946589) (lf 103915996946589)) (node (lf 1099008066820260036) (lf 140746884644876) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 116061638510497148659695712)) (node (node (lf 8412526037914533249156) (lf 8264852999531353325596) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12027736546106338197510) (lf 8855446079352376918102) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 139104396091621) (lf 120957285662756) (lf 139104396091621) (lf 139104396091621)) (lf 3375413))) (node (node (node (lf 13355786375) (lf 3441021) (lf 13355786375) (lf 13355786375)) (node (lf 4362444841) (lf 9372080982320913285148) (lf 4362444841) (lf 4362444841)) (node (lf 1108007568553951382) (lf 12617932860) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 16980582645)) (node (node (lf 14295441541) (lf 1116999921649516590) (lf 14295441541) (lf 14295441541)) (node (lf 12416524441) (lf 9372026945722454507560) (lf 12416524441) (lf 12416524441)) (node (lf 140202833862875) (lf 130853897093224) (lf 140202833862875) (lf 140202833862875)) (lf 139104664527069)) (node (node (lf 52228882915343) (lf 1144039662764933220) (lf 52228882915343) (lf 52228882915343)) (node (lf 8523341871) (lf 1135017070146060352) (lf 8523341871) (lf 8523341871)) (node (lf 1108016365720846502) (lf 999876090070286348) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 141303956250849)) (node (node (lf 7046766629) (lf 6862963500321660567580) (lf 7046766629) (lf 7046766629)) (node (lf 876623) (lf 9150666050922397696102) (lf 876623) (lf 876623)) (node (lf 110621361578709332567834702) (lf 122058944790596) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (lf 3350935))) (node (node (node (lf 110511187370119) (lf 1080971123154092056) (lf 110511187370119) (lf 110511187370119)) (node (lf 1466531) (lf 7084324435803647606824) (lf 1466531) (lf 1466531)) (node (lf 6241869851) (lf 852019) (lf 6241869851) (lf 6241869851)) (lf 2023655)) (node (node (lf 14429659287) (lf 1026927929907249210) (lf 14429659287) (lf 14429659287)) (node (lf 35738222026797) (lf 9371810775139363586092) (lf 35738222026797) (lf 35738222026797)) (node (lf 1843297) (lf 108860778528776) (lf 1843297) (lf 1843297)) (lf 141304358985951)) (node (node (lf 11208532131) (lf 8412471985918548705304) (lf 11208532131) (lf 11208532131)) (node (lf 8657575997) (lf 1080980472224153684) (lf 8657575997) (lf 8657575997)) (node (lf 13282196222757368004648) (lf 130851414065166) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3547567)) (node (node (lf 15772115117) (lf 8855220867485170778140) (lf 15772115117) (lf 15772115117)) (node (lf 1695943) (lf 738665109102297096) (lf 1695943) (lf 1695943)) (node (lf 9372026984762365821102) (lf 14899019870) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 3293511))))))
set_option maxRecDepth 524288 in
private def p29992 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x92c2ce8faa9ef71d944f4482d905a215c7bd4fcf887e3f367d986469f9714842d74fc9806614943bc4fc7872e0eda7b5c421083a2d6a03bc16d1ed501d603b800100e93f1621c8f249f870ac41c34fc1809a3e827dbc3971f6e13027dfc443087a3eb27dec4451f730e5c7dc4fbb86ea1c3a7dcc047076d3ede221843d1f5d3ed60c081be9f670e742cf83f09f6316842cf86469eef092c7bb4faf9f5a0fc2791c6811e453eb62cd85990c8d3eae106801d01653ea616883869f4f06fc14882ba9f4b054c7be4fa3891a166c1f84e7b9cf620b27d0c1e500e504d624781349f3f06241064f9d8c5e18ec3774f9b8c423e6638085fe9efb01047be4f97873a191a7cac59d1f213e4e01080e69f23089c7724f8f830208127c6c18103713e2e16d83869f130bf40ca4f878a06129a7c2c015026d3e0e1cb83db1e893e0621a84a89ee701040c08f729eff20c418e87db90761f6a3cbc7df0f2d3df611380a09ef71ee41354f798b3a3d561068f5504113dde2ce85fe9eeb16741f84f73844e06e27b8c4830a1613e27b7c24b0b3a3b92378c0c10de13db62ce820c9ed7030424781329ed3027c57e4f67805602627b2c6810cfa13f27b1c6810cfa13ca7b0c17106e602ca7afc181004d3d7615586430abd3d6e41483a48f47025c3c6878f10aa215c3d18785023e00240394f59805601ca7abc0e9066a03b27aac18104711b5e0c0820c8d971b2c36b86469ea7077c75b4f51830206f27a7cf4901313d3635e8223028616c4734809a902720cc4094f4b850209fc0134f499cd216c27a3c1dd03293ad601581e51d691eee40d87ba9e8b011c22283b09e87071c0d64833903620ca27dc2df022d13de27d83e709ed17b61f483ef09e9179e2f685e707e13d06081845e9de319f41b78ef08e1f19f43874f3f8d3619d438c85d70df11e663cc88550f05203640683e29e071e44039878790921e1a764c67b1d911a5e33d869690c73c0c4314f3d8f363cee42b882c8d270b8c3494f3986d21d441c742e984ea046c1744f3784ea0ba279ac2a5054205ca799c7e11e63219443146918cf60b843484f2f8902057c08f4f2d85620e3a795cf1f01311fb642b87ec9e531fdc4154f279cda1e32792c3931e4300cc79080969e47109c2304f2187463c7e3cb87df0fe93c763fd88490f391f0e42887c28fa721943e94f1b827e33ca78cc2d303e13c5e0e785609e2b05e41434f138cf61a42788c67b0d253c3e33385bf0dcd3c361b3838e9e1719ec17086929e130dcc2fe4f0785b23b161b483888f8f0a7476287aa8eff1dfc3e3428784e60a1a782c67d0d421c2a779c67f1de53c0e432884a909f21444274f018cce1baa77fc6a10dd105e63e0884c82eb05d415881789dfb18ec3734efb8cd61baa3f3c77f0fcd3be61b4838e9def145429f48259082209277ac67b0cc23bcc1518690908719ec33282d70d211e063c088430c513bce28a85608f8321743e04ef18d5a1c3a3e4c7810f920a72410c865104120fe420883e9ddf1a843234eed84fa19f43568646853709ec14d4eeb86b21a74173c27505cd3ba6350870c9dcf165c772c181040d26164c4847313091bc624481328ddb1bc431686ec9dc71a0407f842708bd3b8633d866113393b7e31d85409dbb19ec76e4ab98cd21bba2a4c67b1571150e33f81d10a3a157a1c8c5430c5e15221c6c39105420e3276ec2e10cc61a5276dcb6b17a21ce45ea4ed996e22f8438e8be29daf03040994ed58cda14fa769c2df03e13b46757852510531fcc2be877b8ef620a2767cead1d5e3b3641787ef90921fba765c2af07113b2616e86969d8f010c1d94ec590a21f321e7c399079d3b0e33d82e10d2d26864d082b10e213b06316863d08953afe07f81169d7b1c0428685ff07de13ca4d0c67d08be18f438541f3839e158a0f7c1ef054607ca4cec2e10d29266e4cd899d1342119c4d24ac385c61a5a55cc2e30d29267e4cf8ac31596119c55c499f933e2aec2348ab6933f11b42398ab4933726644cf846913352666236847313313aee0ea85150abd3ae6330868e9d6f00c41098eb581323ace1348eb18f1e215c3dc4eaf8726149401783a48ef302643c887790fde0e92756c5250b5d3aae168838a9d531e4c753c83b10213a961c9852b006a0e92751c4290c8d3a8633386469d3f00b40f180729d3b165c1f84e9b8b220fc274cc1890c8d3a5e11785c89d2b00d41c983a5033a3a4e3f987b390361eca748c48b0c8d3a3e30f85910b913a3602b8e8b8482029a744c48f07e1399e0188e670133023c04c4e87806a0774742c05300e51a4e32f8692814f02440534e83806a077c29481989d030b6c1c74e7f90ba21123fbc8550fed39f63d78e7b90ae1e1273cc60b0b5d39de14e87bf10ca1f2273ac025002e0eca739c057014d2c162a68b049cc70dd43508e629ce31e34737c8550f3139b642a87a29cd71e9442b879a9cd320cc40d87949ccf06643c887b190921ec2732c49b0caa1b02731c67d09ce1d1c3874e618196035c0134e5f8cfe073c15d4e5d86de1ab417c41b3882202ca0d2c1a50366009a72dc2db022d396633e85f517bf07542b24adb9cb22f7c2ba8ada9cb3159c2b58adc9caf159c5d24e55839e157a729c5670a2614b2728c09f0471393e15f827303260c341424e4d81fe117a0d6c5130aa106860d081ad004d) (ReplayFast.packedGroup 6 0x14ec7ff50c3a14639fa83dd07b1ce543061df90bf9e3a39ca85ec02b042607747b387950f221ecc3c387ef1eb201d41d1800b021a10d4078c195050603ae078801501d542ee11481bca173121c2448feca16f3d9c85ad0051eb142ce1078098a16314c429b83a92022131c857c5b907e142b62488646a157092c77350a98b8e400636f86cd2022400432350a7a14638ba852c2131d0e428e8028f66a143057c052509f8b2e172283ac22920e942763c7809ca1371b4c32350998db2171a84bc04d00e542563c6809ca127012429d8fc6a1231dc43b786a10e25423e3078eb4a11b14542af46298a5a207c314508b904a0a72781cf0301394226213845ea0930ff4824508783ca01cc81783a2a0eb012483a508588fe048a82cc47d20b1420e3cb8096a1030ef483fc3a30fee1faa83ec529074941ee11d8ee6a0f30dac7f650778a6e17343348fc6a0eb14ec0c08fc701ca0702839c7f90f1e025a838c6690dd541be3fb8782a0db00bc3f79040a0d700fc07750698b5e20bc3f783a485f31abc17c5067857641960808105004d418e73780a48b671acc2d950618d6e185c2da505f85063f5a82ec5270af93a262068e88a0b719b42a050598a02129282bc05f004d3f2e7e583b2a0ab1adc30b85b0a0a714840cc5051805a0774039504f9d0e413681783a4a09703a433781b505aa0a6a824c04d1d15411e21c83a6a08b11f440650438066410621c83a2a07f05fc013503d88fe048281dc4410c8d40e63ec886ca06f14d429e86468783152c1e05035907a17827e7c47d10053f262a683be9f8b20f43ff4fab80660e8a7cdc04d01493e4e10d8f669eef01340534f5b881601940594f4380ae3cbe22883bc9e4b09047394f2182be211400480a49d7b3e4c7b645e38b0e09042f14e5780ae0ef24d0c04d0f1a39bc053499980be0e647af487188223eaa432c27d1f9d21761c98f5a90b7023c7904857811e3f1242ac3931f9121460478f249093103475e477987261de2381c4110e05211e2068f9a908b024c79748418cee3d0a41bc67d1341207623c8998835b19dc0d645538cee154a2aac6770aa9154633b855087470e4c1d143a787260e9a1d0c39307410e961c983a485d709d4175468b8ce61a2a37dc6750df51bde33a86f68df319d437c43c1872a0f02092c09302490476049811c8247024c0914121812604821ddc39507750efe1ca83be8fd315a472b411f8126047a054c09101510a2e139828a850b09cc142428984e60a22052c09101490ef61ca83bc812f023c04b409b811e026a04ec08f01391f7e2088f768fb31fa43ec47cb90a21f2a3bec7df0ef91ed63ef87b48f431f7c3d0480390ae200a008c85700211ebe42b87ae8f4f20743d3481f9082207a40dc85d1089205e42e885a8f5321943d4480b903621c23eec81b0fb91dde42487768ff721243fd47cd90aa1f323b9c8550ee5202642a8836900f215440b4629908e18a21f1c80907c5201640383e2900720141f147cf90160f8a3e6c80307c50a763e7829c8f971f3414e47758f960a72008c77500211df63be80108eef1ddc00847738ee60042739c3f7012239ca7aec03d07651a4e33d86929e7f1d84764435f86be3cfa78bc67f1e2d3d062178f409dd319f47744f078ea23c1a561c67b15853ae633d8eb8933b19ec4ce4ebb8cfe3aea0f9c67f03e50f4e1cc83d287970e641e5470b8cfa1c2a389c67d0e251c3633e870c88670e6c21946958cf61a52347c67b0d1d1c4633e87108ac319fc2b04bdf8cfe2f7a2b2c67f0ac9157633f855c9c9f196c7274e558cfe39522afc67f0abd158e33f856287a30e641e843cd87320f3228fc39d0a3d0ebe1cb83ae876b0e5c1da43b3872e0eca726c6811c991176340845c88cb1a04232445f8d02117a231c68108c50ede1cb83b68c7318e47ae50338eaa3c2a773c2291dcd3b1e1cb8ec6907710d42614819907620620fdc02103f604da818c6870b0540be3f68784876f0124221853d076d40b620483f0a023121c8084f5f80763d7a815c519004d20f640d883ca0531bd42f15027808a06f23bcc033044214ac3bc50258d4e082a811c05b00ba0aea2bdc54d0af540861d28ecd0b5d407e23580709e8b0e5c7a2478b8fbe1e2a80ec687171d406e35e84a69cff014c7ac41c3853a18a473f87ca8377070c00b81baa033199c377501785b6039a80ac4290929404e0b482baa0231214323500f80661de23e8c29d0fd21f423d2c8570f49403616c83869f3f167c7cf500b8a0e129a1d8c397076140266978dcf027e368a803c1e500e940163c2878f90ae1e3a801c1af03dd40061cd83f09fff0e5c02483b29c5f00ac7ec4e279c4e1adc7174e5d84fa39727fec911123a1c8448c4811902220ec3f84ffb8906130a7fcc6ab0e1d3fde35e85b09feb00ac0f280991d6209ba3d1c02b0f452b865708acd0e422b927f9c24705751c0e381824f0bfd3f3e26284c30d4e19a47e742f984fa0db417c4ff1849606ca7f7cfef028605046954fef9a6a04f46d44fed84fa0be27f5c24b0b3a081a230c68108c13fa63238fad073a0fc27f3c6b90d7a37f27f2c5a10c8d3f8e1138fe18302082a7efc59d04111ef63ef87bc9fbb0a440dc4fdb884e191a7ecc1e51d09211642286289ed33da45124fd7807e051c7eac0c101dd3f4e059801b02713f4600e81bc9f57)) (q (ReplayFast.packedGroup 6 0x48d60c081c0a4673ed411c522d86d248b2816c399205948c628981c2a45f019420583cca45b0b6c1c5522b81fe1182914c2b10542045a913c4170799489602280ed244700840df522187ee395a90fc24104d13e6e0af8f9aa43b087404e521b8dca1b8c29f521982aa03aa90bc4b9242b19a4373521389ce0dd438851eb855e0e3a8b2c46122ca117a831c0df019e009a70ac45f103935361f5805d1a9a009c01e83909a9b05fc1f5803b00ba009a57ed03715e701247e34af1a3d62abc2b68aaa95df0134831807295db38546a64aeb95d62bf457782fd15e52bae5758af1060e2bb2575c30306222baa908c1e5133d483e72e85fe96af2d645ae846d16ad03f607e80f9004d48360178070a41700cc04c520998720134600506b84f60a048355207848a092415d520583be2b4a901c53f0452151270ac21b1c293d7e1f58f5e9aa714ac2938d529e4339b473783fb1e41480630e919aa13b1484881499ba1d6266c3cd8003213947fe75791fda05e3a12881c033220547ee0818026a3f309fc0c49010a3ef155c1e94e15842e084c70a4d4da3e635341088d489a8f351c2958d60932b0dc41b68f6c9323198c34a498f931e47dc4c8846d132947de238846f171d263e5c1898f08f22e228fac29f0d2947ce10d8215043235028f8c21b23d147be1f7861d0b8d44f6328913ca3db15c452851eb8af215bc5cf51e980663cac1d151e787de0f9c8f2c67f0cfa17e28f1c3ef0142005c1055087827a026a735c067079d2ee602280e6976700bc8434bb18a4a149c64d499ba1d621167358844903b266c40e8bb108de11ac5dc4bb1976611d45e0481d88ee20742388bb0a06b011407580e904f640d28f0d0230119477e8ef91e1172e15dc5d251e18aea15e45cc51df955a2abc2b98aa8a3bb1e3404c4cf7a1d633da8edc4030c42108a8ecc21b0c1616c28ebc15b09e9129675484a4a3ab015c1df51d387de04bc1064f499e9202728e8c22f239f165c1054811902212a28e6c439051f0e8c40884a4822b045414780e6a397008410551c980a60ef28e3c13f238b00cc04b51c381820bbc09b51c1908606e28dfc7110e160a843168f12a37b17ac0ea855ea377072c0f646a58d461a941f851b99dc23b741da51b78ede1db432f899ca2d300c42939168a01f0e4c80751b586c63fb28d9c69b0df146c632a82c906220a1a8d7cddd235b1adc6f151ab9c0e382c35b8df6a35319ac3538fed05420dac773829aa34f1c741ab8382a34b18b431884e108be0ac438751a38bd21c428d0c3550705467e2f3870ca33b46745578aab0ad22aa28ced19d0aee15c45ca519d973e15ac5cc519b8b22172a8ccc6a10e1d3e1e23e8f86a2c302440af848122c202928cbc483081a0fc28cac0312327088404c51918a4e399a8b9c39522e5463e2a6918d8afa462e3bd87fea3130dd438951878d6613028c2c3e90bda13cc1ba870ca26b16442e34ed7a26a3b5a8c1c48322dd46061f785c8a2ff08ec739517d87de130a8bdc03f02a6028281dc4492075418e8318782a2f304fc23f84a4a2ef3a9c25150dd8b9e172435190dca2eb1ddc3c847b58f6a20d28b9cfc90b0e451a8b8c6d9098145be20784f4a2db3cec2d7516b805645a62d78e690131459e13480a90f6f39bc3db43d18732146428a802707a20f3c2038f40a2830e648a04e939d260e928b2c407079d40861c985250c2a40828b1c48f02f541060179040a2c31e84406504b8086412a8a1c66f2285433e2ce90cea2b3078c8ac5035817e0aea3e7d0350f9d457e1d287f30fea1ecc3c581998332457600580729d0f00bc743515b8c2a3b3a8abc21522ad45660168527221239f673e8198a27700d489d51578b0e453489551559d2606628a9c02701a207028a2c78b00e53a1e8a28e86a2a31454323512f891a44ba8a7c48d091644c28a6c8330f9d452e01a852b074d452602b83f70149451e3fd8804a28b1e1429587ed0749412e0608fd7209602828a1c1b5053545062048faea27f09040544e8b87fa3a2a89ec2c50d1544ee83e8e931d0544e626284c30cd21a8c323477d8efa1fd41d251378d5a0dbc386513586da04da899c493092244c629885370c8d44be2d083f0a25b11445c3512b8a5639e226bc45109ad39e62c38e78a253120c74e5127a1c60272892c43f21bd42ee0c090ba9fe7090c7f9512382de05c415d5121885e118288fc259150d44760a580c1026d446e24184c0a233030c22b8432a22f06a40135115854205da889c481023d404e030806305753f261fa8fc882d705ac8095111a1be0fc2887c01d037d431e1cc90c6a21b01a415d4e71814a39c404b510b8b223a22884c1e31d09441e16a8116a20b00cc2929103a1c6025a880c59d1d1143fe103820b03960dac12850fd807e028287dc2350082028287cc22f014143de3cc8072a1eb084c04c50f38b0a0832878c1890a3d43868708e72a1df11441dd50ed88a215345c2485b8872216a875c3fb02be02a2874c0c101ce068c01350e781ce19c407443bb87ea15341dd50db8066084c86d50e58132438e78f83a4a1c31e6c3c78098a1bf165486ec5930c8d436e795907ca1b3039c07486710535435e0c48544a1ab0efc869c23b0a9617f2868c77b0b05433e125820ca19b0e5c1f850cb89260bdc09b50c9808e0eca850c3fb2141431e2c8902ca18b) (ReplayFast.packedGroup 6 0x24413c8277033a0e6410b809917ea1e320cec393012209e413b8c071f423322064c6f120f6326463d80c904520672064d07b18f6028c64f917503023b9c2cb827117d6312c24480c9218e079c92e51758de231aa64fc6f120f6326463d819d98fe067464f4bf58ee601345fa848925d11bc6378907b802231ca656c39907e132ae244902c8eef024413c82770eee1e7405346f1993231ec0198393012209e413b805707ee1dcc3bb91750f1a1e7409d80991ce6029410e823b02b61bc47738c50819300ec2cb89990302497c06481bd05ee49aa0cec5290339327e6288c9f09123eaa0cec033043a067404c4ca99dce328264cc011195631ec6298489195232b40198393012209e413b80570eee436c3ce907b193132a67d58ca88efb0e4c048827904ee1df263dd32f0726024463d932b18d531ee1ff8399002231cc8e2878d1e4231ea997c13d18b94cb6203839922514ca636c84c4a53f14a40cd4c7ba25231ea8e3c597208f1b942e6477d80ae1df242dc60b0bc11cfe87a8213033b1e543d9819c8153165c2e54011a0861fd43cb91c5028604ec3f58e6d0e7e39bc0088c8d07fa0904054815b10b53eae1cc92e899cf0bbc8e5813090df024413c8277009a41243bb879c90b7312c94f8c5c8e7f04fc9964011802231fa24cc521208d00461c9885b00223eaa1dfc66f0a7d004620180330726024413c827700ae0fdc99487730eee00443f5886f0f3a1fe41d183a51ce60efc24e84a1093208ec2a585670ad220142c285fd0c06187c31086f30e7e339a7d5cf27238e3eaa7d0c04d0ee61e0c7d04fab80660e4c048827904ee10e47d587eb0ee601345fb51c798d6312c06090db1332315a793c13f238e3c9c996c27904ea4212995c05722eb09e413b803322ea4712784cf090bf14ca61ca827904ee00cc292877ca64f00e41cc80c1250e009a992c5151ca94a7e060929ea4f3011493c419d84ee09cc018819c90773eac41d91c4a647188c2e553218086028298fc14b0de13d761eb8f5ca63b0f6c7ae4f4784ee09cc7a3531b8c2a16ba906c053241944ae10a912aa55f165c176820890cb100428488649d1b015c1fb92af1d194c661718f12a62f0ffc1e65315880e0fc280fd01f07794c4e21c9058a3e310d48f85311887247c2987c0cd004d4c3625783f0a0db41b43c8530b84362152984c3f11f2f0e6c7cb530783ca45147575305a2f6054c01f80c109123f5c07484c70cd60b54113829aa607051c03b53018cc61a3a97fd0d50f054bf61cb8f749f5f0e5c21e84ad1f5d4bee2908e78a5f300ac717900524a94bde273870ea5eb014c79752f383ca3a12978c78d0fee3cba977c13f22194bb62cb8206a5d7011c92752e987fe3a72973c03d07ae0ec217cc12f05f145568aa83a48273030409c5145a28a1fd2972c09100ae45ca971c42708b940e62c386070b5d18061ae869f05ce40e437c45fb8c020fa42fd4179a5a605e489e52e1818204c281fc39900d240fa797c3f31e5d17de2f985f707e14b7e34e86c0a013194c34e85a50d7d3fbe7f79008a5bb07242ea81ac8c9b19342bb92db859a1a2a96cc31703260a1296bc64b0af21a2a96ac657050d4b4e3288284a5a319ac14d52cf8eb20b7478852cd8cbe1a3a79bc69d1e6d4b2e1b98710a5931c7437dc69b0df54b1e76181bea32700cc8c98f1f22954b161b99198a4e311fc9388f2701354b0e33282d70d294b0616b8665053543561fb90d4a57f0d04263431f813a0c7c3edc7db0f254af636d85ca80df1e1c03752bb8dca172a95cc399073648aa95bc7431e213b1616e874f1d894ad61f791c2a567198c2a452b183aa0942957cf1d1f914ab619c838c89af11f426b428d80760a340f481b89c5709a4163826a846338ac10b8d5482af055c11852ab806243d2954c15509894a9e3718646a54b057c57750f7a1ee412294dc48308024a6a951c2bb1fe60bb410252a183ba084c137529f85de04c28e1c14923854a760328026a537142427c5299a09209043db4f9b87f63e6a3dbc7b704d108c60208230a52f00fc11580a0846308c4050431d86fe0c7294ac2df03d54a4e2ce8602a523015c7e4528f85ca3f8a946c3ed004d4a2e25c80eea5131ca45ae4fd180263f42943c01d0a860f3a884c02d22114a161fa9258a50715742b1863b1f3e3ecc157848f1fd94a061ff83d924ff017c1e7527d8a2a1572742c0531d0a41bc7e4527b9d66026a18ec6bb063949e614981b8a4ef08947725275829201da0bfc1e702fe06e2939c0bf022603b2938c13f023d49be754809aa4db08cc2cb925aa4d714e42998646a4d30b14144526787fe0f722a9c1c70a26154a932c33b0dd9498e20880650aae0f3a930c2ef0411395e1fb8e56a4bf08a47f0525d84a20a841b581ed0452082a314c5870b1e18a286ac0571cde1fdc86a80a6a3af0f541d74e578fee39bc02b8e57014a11348eb525b83020bbc105525980a60efa92bc6b30b59495610d8098a4a7145c8978646907704ec41d5251820e117a927c3d50761420e2538815a1062052926c50d0c46108a252c4a50139492e09f8856a49307947ac52478fde0e82922c6db0b9d45c6241850b22e14436252809a8def1a6c37b406780ce4432921c37f1ba949060b68138a47f03ec27a523d827a3c8291dc0431f8d48e6010801701d948de58e8477161d))) (q (q (ReplayFast.packedGroup 6 0x43923fdc5870c0e3b3a3cec79d0ff63d0a5f6c0330872050c5f65383887247a29a8d3510fd54e063c787ed10753eee1cc902d0bfe465c2438fbaa6ff143c8ed537d80ca0f329bdc0330982131421a813b17d94de6244814f0989471e14991c6a03f014c80f51e38296478a7f2c20d1f3e3f9288dc509223503c600580f0a6ef3974438537587de10cc7d6535da6ba117a314c62926bd4dce09e8dd49d5b161c3038eaca6e3006c00980eca6df0e740c18026a6db0bbc11c4a498aee29229b5c1d50ac54da6333854690c7218c37c4eb39d66495270fc2131c3d18a62c68628a6cf0b4415d53658a42403a9b1c27d04fe3db29b0c439102241029afc3f90fb947f60178eaf03ca47f2409c8130b694d7621380e8a6b70a440754827904e15f29acc2190d7a16d29abc2191d594d561258f5aa6a739747bc53518fee4bd29a7c6b309914d36336844aa697161c1fa87cca2bb00bc752852b042a07743fa91550f1645729a4c52915a54d1e3b2838c8e230da438853458ee6191a9a1c55b07a54d063f69040a67f054c261533d88ee160275fc19d01de03a416a8ebea677060c28f4f7f86fe3dfa99cc5870b613d4602082271ea14cde2fa83d2a66b03bc01081c0a667206c4118840a56b4ad45fa5293882219f433f824b25254cc62c3860b25d14cbe19f81bea6570d9c19c8386a60b14ac2928dc2818b031401352e9806a14ac10a9068a5cb09ec13f81bea5bb0a0413d80ec83d309ec13f86330c8614fc0df41e783d2079c15d4a93829204da12ac25f04aa2a4a96cc0fb05754b5e0c092d69f931fdc7e4412d804e02fc7f94113822602fc0854101820204b296bc22524f14b4e0aa84c2a59308947b74fdd807607a47ee5235844a48d295fc29324314ac61278f5a98a3102c62852738e021f7a7fbc2191fed49c60ce80269eff086430b86b91efe16c27ebcfd7028e12248bd92bf26093e167c285b4a2af0e4c8ab5269802e3db28e4c1812391478e24484c6a3930bbc11282049f0b4724137414d84560bbc0a691e31f0a02828e4cf3b0f71471e060814917711f7604987dc8273123c09c511d8a5608542d75117a2720fc27a3c367070d04b61b6812d02ed3c9e2f0880910553c7e244911c9d27016401d8f4a99cf016403283dc994306dc88b4c9384f609fc0e04c5d9d52027262bc47f027e129a629c3ef0b95314633f8681189701941e94c33884e112a5f6c09d1e3e0e8a5f5c3f523911f7624087cc8fb70a0413e813684e336fc09f8da0802309c40088c32893314848544271893209c239fc5970b8d126624c822918ad1266138820f00663d1c04c4271802209c4619431f8a12120c954431b813a1f6c18d431d830241e213cc54d250909c639f82710a4200cc9388c5c84e30c7439f840504ea09cc019909f0c460c7c04b87950fba09c410b831b06fe324a138c033012e1e34736827904e209d45f685970b9a1b3436f8f9707e211ec244812318a50c7e39f831d213e188c1c68405265e312c62e8c930912085c1bf88c51d390c7639f803318e62fac04b87910fde126401980970f2a1f7413a8c5d042e0c7c18e86b31926188c2e74beb8286317239fc40518a23284290873f18ae14cc29c827117d640443be8e9d05e20e6c9354ca19d2605242cb9261015e339a628d1c724e649a46508f27246a3142934d27324d1328691a8ca0a55f03040a48045052603ba939c21325563d1e3ca87b31e8e02dc5fb5271842e4392936c493215949a69368c56a0f3082c83c8206a4bf07045f485cca4bb05b498f4ce78b2e339a18fc27504e600cc10b8143063d48d602282932469496e02281c0a49b006401281b8a3ef19bc14d51d58c5a18ec2a251a98d02041c15d51758db646628b4c5c90a8a199c2e54e9398963c9c639427784ee09cc74951618b2e082c3be90d69d273a4c0cd502987f240a28aac03522a943d61fa92e487a318dc1e850f187f64582874c04521d1421e09f9270a0fb08848b4504ba09648ea2f1c60b0bc53d360478f4c9e8f00b47a34179858a05e283dc65325b13e8639592d69e870fdc7a14f618446421a08ac03902293d0617091ba99a700d483e4cc7805a41f2424c621109132a611692ae993f159c96e4c99807249ca646c2c525a505fe01d817e98f70d5c9644c0987ee47522a9c56b0aa5301e328926897ff10049264bf5844a496a5f7c40923ed2fa619691a8908315ac420486f881e3d823bec59724bd1dde02183b08ee7167c87846f181fe3c8a0cec6811e8103263308690818f0fa42e5401181920044019839304e2165c11680c70de21b942e685cb0a421cfc3be819d0732187c1ff8c8d1d3a21bc242848717d249ac5ff46f18726024413c827719a63e8460440c7819208b42cb80a304e2031c37285cb0b9a1bc430f877300763b9c92f89990a7214cc17882ed04a20adc0bf926b20220cac21584c68ee7031c064822d0b2e1b942e685210e7e315a378cc6b018e165c064822d0dca173429080330ef9031e064822d0b2e0044051827117de334c3788cc700be1dcc650803b1dce060492f8999051a0bb406392b12501031e2cb925f05e20604773822d0812481c08180c723ee49ac323829503811dce294873f80661cfa378c01100660e4c048827904ee015c1fb87730eee1e3411d90f51951032606486f120f6326463d80330726) (ReplayFast.packedGroup 6 0x45a2825c1472095178e1fe85e2a5fb100c97e541f8a6651fa76bc2dd283d19760608ed685131974144435d86ba0b9a88cc48b2231044e02d81129867198c6194fa1859a3e827f0c1071fc14486081912090cb120c43250b1872e42c23d1c0930f45454e0229152a2730fbc89c5487805e4bcaa42c6a907e1520e3cd878f255501be0ee802b2556399c3c8800b00dd520637e85f8a183015c380840d0bfe17e411d854b21814d2e1ca934a9d1310342c8861f23ca06043be82292336172433386a724ce3e5c744547f8306155ca07547d818640da73ec02d1cfa425a8a6c587229a39e2a3dc6410a8151e673c8f3d9e7a3c92a3bc5f91e123fe29a0d04926821e6a97dc83325f63ffaa3acec120e147662c391d8a8e7183c1208f52a8e33ae49808fb8a8df1114975513f87fa44fa7f0c4e32111387e10d8e1e9c7f08947f04e3d9c7a38e430c8e3e9c7b185c30a8e3ca8db1a1c30c8ba4a8d7210c07354698d0e184c5d25467806202627e2d2911f8a0fd6303854d0b0e0fd42f054659daa19b4320844aa8c70c94105532fa65e06f2a30c5ef28bf0dcc386545d8cce3bf42a34e218426086c71046458c8a1182a2dc47713255166a298ed928af514ca2b5455a8b23b64a299454a8b31c7c393871916ed515e3998be6a8a71ce43919452a8ab1c7c38b8b72a8a71cbc5f254518e2e1c845b4544f855a191422f4d498e3e1c9c57d4d479a8e14942948d488f6f1edc0534fd7888a3f5aa26c06d0175512e244814b09855126115932085e7124c17954479eba0f5c02f83d1285d511621a91e2a88748ec99085c5098d5106117919aa87f0f642115315891e0e6498a543d827643f601f90f8846f08dc87e5427a2f6054ca13543b9cde3a2a969c50925a550e60098069211a0ecaa1bc5970b3e1502a1ac5870c163fdaa05c16d09f14546245848d07de1034380861d240217242fc86d322a13efe7df940aa8671b6c90054318a1a476aa17cf5d20b64b9a954c50909061b94954533789d24cdaa16c4ed0bfd50ae8a790cca853218435f5427a76e1312a12c09f13b1508e015809ca843074428e8560825b0604096541f8ec23c4a041c0ff078a045c890856100fe020ca0ec1d1004d0a261618288a8371a3c34b862f0546157a999c6770a264ccaa0cc41f0b95505e32286330895505629d931ca827504ca0a8b670e4e2f52a0ac7250e7a2de2a09c7390e6e1c7c5b55411808a0a4c0e0540f8b26147aa06d1311eb9502e1cb9196a21f00ec887808c85cf1a7c17344e589ca137c1f840c5807606f416981e7204603128aac1dd22a9502609f8096a80f198c789540580ca102c1e7540385560a7c0f893fe9f3310347cc540184fe09ec02281bea7ff09fc13d8041046a06e294ec27f05020e6494e53fd8b22465a9fdc23b04824fd29fcc5c1239d4e4e2cb9392a6c708ec9b153f784fe09f486753f584fe09f47b68ce2a7e71c4c3b353f1810201f401353ef825205629f6c20f239d4fae11691cf84fe09f48e753e984fa050c09e8c751e3e31329eec29f055a09ec14093dca7cf089c9f2c2ab055209fc13e82050416167412851d184fe09f48e853e3888a41aa8b1c3e109511f6e15482ad04fa0a0409891630fb54f8611d8f6ca7b7011c013505784fe0a041cc9056a0d7054c8354a2580b24f02506ca25060e28320a7c14f27b54f7e32b92dea7bb045c07353db89121f6a9ecc0e905aa03ba9bec2f91eb549c6032840b07324df494392708b6714842d984c09527148421a83b485e703041798a92a7af1acc7a7422384464e429ead089098d4f4e28d855e94a3056452853d1a0d23ab40008fc99f9220aa9e7c1f324fa150c0de518782da02ca8b7c48f02da45ba2d6c3b700923f1c29085350b5a40448c353cda25e40da92bc52124ad4f2e2cb90cc9033103c89447fd8ffa206426a518d8a5215340f1918c827305b409c53c7805a4f1a9e4c0c1152545ce02983f522e54f1e0f18e84a78b451c97a52858a9a181c0f18527231b46349424bc18d0e11445e053c38ef616029e0c397007a3d2a90ec03124394efe460819111954ef631e86e8a77703fc2314837972620dc5c153b9864604da8b4c39d07da45a29dbc6cd0dbe16f49844ce599c6339415d53b59912322c15d52398a8a19bc3369238a6f31b949bc52a789c6117a368c6d1254d4eb69d68d76a76710fc06180e8a62f0a4c98b4af195e22e945ce857115594c5e0229316a76319b422586410a894dce9b98daea75f458c09b5387867e03b241dd3870a121e343f5883aa66b37540a18df8a62f0e941d18521086a4cd284ec05f07b24c5a629c5cf18a642742625267a04a41e2656d267195a0f729c3c4010a124e1a9d6c1431ae14eae35d8f869787114428286f51785310661f8c410c8d4ea61f784c6a13b04ec84e4ffb8a123fea9d3cdf9027e36ba9d2c48f23853c6e78d8d00a7474d043c253a1a0de49629cfc3690bfd4e7613d827f03714e6e73985d518113e9e02292e5003a01847d3539988a238129b3c27b26cd4e5e19280e6a72b1fdc3c6539384fa09fc10651b7a12246dc4ce862d0e2541a62c385250c0e41a29c8c6b927094d469a89040a71f210c0df43e387c64e3675384a8a39308ec8e4538b8c7a1b9a606c32d0415302e6068c0b05754e26010801701dd4e1e2418e56a70b182499c50e58a42)) (q (ReplayFast.packedGroup 6 0x48eca659143041e0a0c106817d003a02cc6b68db5028236fc6fd8b411aed36d66d0852b1d2935b68ab8db71ada36d45a0c60b048214ac5a051578126373c6dc8dd71ae211fc1fe9156a98f04ec7f793a91eaa4264990d1430b952f1e09d8aa906ce531455580e105aa4b84a668fef099245f4a634bbb9bf237540a08dae976b2ed424e849f17752ed65da84a1178d48ee91d91432641533e14c80cd01ba09ec987936f07d60fb495c94b2a997372ca658ddca99b0b5405c8116a99705046d254c9a3be52daa63c6d725a1531616a8365070d530e18489e4a68701a42049342a9833e3c8fb54bf827a3692a5ec185040952ee4f18a0f061228e2a5ccd391b5a04f46e94e27a972389c6ea54b98d761ae471a5375a6ea17faa5bcdd31b5a05046fb51ed94a640fc2af4a538ab6164420493af0bfd274e52991ed13a615b44ea51ed8af247b2529c9d714aa15bc5294a3b86ce28ea515c4f7137a37424e6c9cd0ae228aaa5ac07f022d52ce21986b10c8d4ebe33e836926cd2f76066936f261e0e642b04a3b826205ca1e3c51514760f1c2b047e98fd22e7c2b98b9c97b3021c72d4adb8a422f6456d4acf8e2e2b3a5edc9cd0aee28ba5cacb99172a15b45cb4131a75e04c251dc1d114752f662bb857311712b6e45d89690aea256a568cad115b62f745ec8bda95570d8c554c2d5070d28f6250849f126528ee0eb930e938b2ab42b58b9c937f26fc4e2856f1729271655489bf8ace15d455549bd937a26fc51d84d3148d26fe26884cf147926f64df89bd099a2712118c2310432086c6a554b193ca27b424d89e2994332848fb530f81ba4c3aa57c6b70d0e2eaa2f9c3ef09fa17b42f983730a1a1c3262bc5070d6e315a8bfd17f1dc940b61e583cd0a2a075c323908d0926166c816533f888a4cfa41dc483107552b62cb82290efa06042e485cb0a7214cc93386a71f2e191c24883f0a893122456c50e3805e438c7b354278d1e3ae432f85c68d8706ac36154258d521c2a9d1c61f08454e660e58250a71b40dc57e86470ce2070274dc4111d35067e9cc8df2832f165c1044005833e00140cb4d138d5e41e2687d38d1a26343a9c6c1df03ba347a952c52b0a4e38ca7d2cfa51bc13b7e3168edea51f190431d8494a4a70b7434a5109a71a20c2878c39f260a3e947034fd78c8218bc2254f8981f6139c0bb4bd98ade2b5256cc3991f112b465688bd915a615a456c4bd98aee15c45ec4ad18af215b42b98ad09f4b2b346e285291bc53e261ff83f0959b14942938dba8793067401383c90212118a536c1911b8508de0a8823694cf0abc15081ea801f494c536800f1bfa1eb6117917a801f3f5c05191091c0a29b45668dc9005a077401f822f21f204ec0a88147071a37646d9817504223e6c0af8f2114ce1e6c3d687a5222640f40078f88959b325464b94a921f6379c05a813b028e0e4c6c08db3009a3e6c0af90f10f3616143d2928f207929b68848e051c1e3e946fe8acd1b9202d46c082271efa05440a38dd90dda36cc0ba82190d7a057c5364acd959a3f5e05a8d80959b383c0ee818b221238147d2806d009a2b34a128de6959b383c6fe91091c0a4c242888dd90dda140435e81ef15993e9605a8d8107f63e946e481dd274600b46f38fd7254a36ca9d1cfa522ba3722884cc95192e10048848de70172342c9d18dfd09061424a139448a74744246f380b91a164e8c05a8d81005e425ca4fc1e51c15512670780b51b020134a12ce0b260f00bc98353cd88fe1af49b05109a212494e05c8d0aa213527c6fe83970802325464b806d279a382c0f2910924761104224912f0c8e167c0c48fb3091e36cc9848dd90dd641e40a08227045e07bc70786bd2849442670583d51be6527c6fe840107524424929848b1c160f546f992fd1c2202d47468d80a21314840f285370a7a383c6e48615042a4a14708859d22b244240be9448a4a714840f28397192a325c8888e0f0c2a494c1f8848d15fa191c6e48519042a4424a24c7850f123cec3dd85b504d21af411d8dd90456081a929cc95192e494a888c39722214f361cb8401192a325c3bb8ec7088211249e69111a29e44429e6d49f1d8e1ddc2208449072e100464a8c97279a383c70581e500da37f46e481ef0a820854540863b0dce512455854ab905e39e2a54d0c5046a14ec849841f294f110422490dca303453c8c054498d7a525a984c151289141ce36685b70dbe4c22604c02b20e63022a52c591081a4332a51c047072e10041ed931d076219b48a78441222152862ff85f903aa1582a4fc4831f7a11141cb840125a6446c86686670d4a16e4374549d808e44c41d950b187ce42c21aec7d306b9526e3549460a9331004211549784563762a4ac597063906ce12781b2a927425c3c287ed198d52460a38f7c8d8b107c8ce46c385a64b42313c6c30c4e1b12a47c27b05a60aeaa46c1ab2581522e3a59460a8a7140c6e74f158e4e2f5a58cc31706122d1258bc405084529be3288f15227929ae391872715b929a65348b1714d6134c5904a69963229a42668a6e9633133c2688b18968f0bfc189830d168d3b66a2a8ed928a62dd28f9d1f31ba9511e01e9446a7874f0c3ff43d7807a0f5c02f808c9a1b3434a44c1dd1a2707946e14d0d9a26077c68654558de65152a28c72328a14f7e18393dea8ff0b248d05169872e) (ReplayFast.packedGroup 6 0x1e41498bd9076a01bc0d381a91a86354c6aa41a9834e01bc03c82931a8d061e03781a9030e02e469a4187830e01e4149806f0352069c19982d5039a02d442c8d4519da0c240ee8a88839b533405d418797b203741da8079052601bc0d481a706660cd40508d5d1aa214ac6a2406f839a2f640d481a700f20ccc19a832105aa033442c806f13c20d749d3406f97b203741da80790526073496181a9034e0ccc19a833713c20b341748079052e0a4c06680dd012a0cd419082d5021a09ec66b8dc303464a9403792e105d6347c1b3818685d301e419b83350666069c5ec92c3039a0a4c06e83b513c20b340d488551bb90b3616682e9078710848ef42e99bc200cc04c87910fde370c878914b09422c8a0e6d2c317b201e4199832105aa0ba406e80cd05260f0c04281cc87870cd43f482131b850ba60d481a700f20ccc19a8321019a0a4c174835da5c24f2451d83ef015e0822174c27104424e9a08bcbb5022d07360f581cd05d10b36a58835d059a2c7a1aec4a1093e2c3a184ce211aba08546a242eba7920bcc85642e9830a4a3410542cd893a2c520dbc3eb004d06a603c833301c20cdc19a93a90642472c0d48079066a0cdc0db85091c9a10b49ea41b783520b540db82b30a1e0e3a0dbc1a901c201e419a8337036e0da43a985091ff2131a0dbc079052e01e419b833501c2441c9d4833306420b5413d81b701ba061c1b28208830f0e7413d93672046061c01341b7a02252ca0d4c079066a0cdc07084c8834f01e419b83330b9e0b5431181a6834736b40d18df6834f0e3c1b28ca8834704fc69c415d87da173208bca4d146e126c51f407985aa01e4157838681170d6c174408189a20d8437d407d86164b7a03cd2c301b2033420b807905aa07b4769808100fa022c0d18083911a009a03cc07901b2105c0418117083e1fa208bc083083e0b5433791f7036e450c08b807901b2105c07083b1139a3bdc84692010719020e03c80d9082e531407082d5010619bc0ae91f68107105ca6680d900f2274ca628aab05aa020c14d862f0abe15845298f788107105c06c807923be274c08b80cd15520acca6293af1556038416a94b50532037416a827b299e4dbc01294210a86020c1e19374822f0384a62841701b201e433582d525a2045c0ae81a701ba068c769807d01162f743b241a781c2531420b80d900f219ac16a92d1022e05745ec91de82bb03740d481b113a63bcc28a855f14a63bdc1cc8bdd078e0ec208bc75b071901e616a815d0cd601e43ac8f1280f3057416680dd05aa4b4433594cd01b2033420b8aa906ce0d3ca6293af1556069c1c687150eb60bac26589bd022e021c03c86591c9a4ae49b7863d261e0ffc94091ed250e4dfc37742eb85aa045c06e80e1010e021417583b12932357c71b847310a10bae50982eb148d0b363ae838c834f105c06c8aab298a057416a92d11f1e1b0c1c6875b059905761ae8aab275e531455494cd061205740668e5b034e08e41c686230ecd069e07082b3034e533c02f8299034e0384159827b0cea08347f283ef086519d61b3922b277610b427c83e90dad196626593bb13790d7616a830915520acc9d78aab01c24b040d3811700f2533a0aec2d50612450c06c841715520d9c1a794c5275e2aac0709347071a1c543b1835d02ba27d44dd8a05140227ec4ff86590df2272496d884b1e621bec8d984cb09a617442e989f713fa3934320855e82bb0b54070834f22860d7434f8a151382293c51b8a4b0cea05744e881ab14ce022c514469f85aa03841a7914306ba194c34f8a55142e270c52c815d0df227520aec69d04ea057234fc2d501c20d3c8a1835d0d3e1be412d89da907f01b408b46f983560214533469f8b4a175c1af861b90d620fc30d435d9436297c5018a39149a295c52d869f0cb2175c37c8869109e4b6c4ec8117011628c2184caab298a105ca6680d9275e27e41ae886301c252ec4438219042e095c1298309268e132451789c7093627640428ed2938f065c6ae430994ae0c2450b488793f203845558417299a03649d794c506ba52ec43182d5110e27c423989e5268e27a412d89c710b3021408b435d81c228d44ee89ed13c627bc4ef89eb0d3a1c5c6ec835d10b2399480489ce93bb065c7c791f2910f4b0416a888713ba29144e381a3261e01f40f84a4584b627a43b0838c93f3036420b94c5155627e251acf8f258127e616a94c113f6279c12989d1010a07c24f8ca1914b60c244f549cf9ef62792431c9f114060c244ee46758c9e195452d42eb8d3e291c4fc8a35148629044e7864f0bae218c2bc92da859b280452a825b13ad05760e28675059a4b6c42587d31e621f24175815d0df528be50994c3148927364e68a2e8fd32f6c514441795520d9c555813b25c2105a3b2c7e91729105e5e3838d0eba1d9409d94c51556038416a94c7082e0fb45a080a10026005c9874b4181c22f1c1c6875d0276105c9d483ed05aa2aa48a18d6d168207f49874b41871a1d8c3b294b500f2299ca64441785aa2aaca628bc7071a1d943ae87631552105c10491430b8e48a45ec808523be381a20bcaab298a082416a80e115564ebca628bc7071a1d943ae94c715520d9c2878d6d082e17fc5a04d6d85aa450c0708aab275e2f1c1c687650eba1d8c55482b3034e06aca6494b5299d2d0616a80e10276)))) (q (q (q (ReplayFast.packedGroup 6 0x1fa633193188f7b0d0c77d41738e920cdc1c4416581e60592084c10923f50416082812706da0aec03181728ecb03a4076829302b11be61ff943e85d3148417446c58972112a32cc58707fa2032300c27d0502123c92041e985560a7c0f881e887eb5154a2c8b7a878718cc8fa40dd81ba083c8e783f501ba083c155829f04fe09f410d82130786328a1fac0dd041e0aac14f827f04fa180432c83f518420f0e9f2820b07860fb474981f087eb037410783f48cb34fb406e460181ba083c8e780dd041e18041fa8c2a8c03085406e43f5816a4f921e1c6430c6609fc13d81b90376012429f43b58ad629b20a7c9a11ecd0376640829f05560ed40a780b703e2107c31186331e26037431c93f923390ed61da83f518560374671814f0786333c66e85cf016e303a2e7c02b25e50f0e0a780dd0c720f0a1fac14f01ba18e41fa929d041200a46328c8f20d232021fac3b51836053c06e8c8f190231b497c93d117f2289463243c3883e50121dac0b5029d0c7e38b891c84130f54a02414f87860aac15480dd04a21814319829f055a196464083b5063e1be40a782090c023392104c14f01ba196464083b525020c7c15582a904a23a349c98cce829f181406e83c30cb232041da9281063e1be415582a904a21b1405c85a30c0a190c31983f51d5a053c29f8cb30b9e1534104414f8b0e053a1fac82b106a2024a1d879707ea000404c8c268d8b168c15582a904a209fc13e8765017200ec9ce820d0b0a1b123b2c5a30c8618cc2a08ca503be149c54a46f985560aa4128827f04fa09049f29393041a4fd42c280b90d8b30b483e8ca5007608940f48cb107b63d347a28cd8863f19641da928119020f0c15582a901ba09446238c3f2726311418f93d1187a4f04025869f9f9239e21dac2ab0552037412883b50d3e4e4c622469f876a320415582a901ba0944302829f055a1a7c0f2804d0cea4e4c672469f876a196464082ab055203741288633053e304460782410c03188c789841f0c010ed632c8c8107860aac15480dd04a2181434f86c50df230441da8bf10b0e16bc41588351cde1e5c745800101311be613f827d03ca01349838675198230b497c8f6719a21e541ff83d510660f3c10680130b0a3f2a362cc4717e60c7c60b86b19ece39a473c469f990203741e182ab055209449f380dd0c0a06a434f86b10a4e329490486748d63037434f85a30c66190c2a081a904fe09f454a8241041a30442c2915b1982107c763469f8b4618cc3218541188e2fcc61c8587250a456c61f84171879196606e863884130374302827f04fa19646168ca5198208242958795106643cc2d7465984820ff42c385e110721e3c79d8209184244ac61243c3853e0aac0f6827d0efa0f0a300cb3315ce2cdc2e0856916610f0e14f82ab03da0f0c0d793e48787181406e81db053e0aac0f8863925020f0c98e869f0cb2180475693d1106a30fc3de921e8d3f4c7415582a9053e0ab46728cc10a4a403c05c8c2c8787337c62183c3199519d612083fd0f6d196661e83c31965180662283c3199d173e01d92e48787015c1fb82410f6d0e161628a6e81bb03748e883c301ba190c31982ab053e09fc13e838519ba18840f88f130b9e15047b685eb0d89173e13d8f72870b0a7c15583c303e203742e886430c660aa413e827b0c423c4c6408421016a107c1c793e7035215048ce8ec70bd22ec45508a9715360bf41c2441787aa3b1a1e3ce871b850f0e05c80dc829f16bc290931c81bb181406e8c1b053e0aac0f681db04fe09f47b6835d044a08ec93d93e918bd0376302861f0c42053c644827f04f60f0c01d81b9037e148413f827d1eda089411d8c9501ba317a1e1c61f029e322431986430a824c741e383c318410f1e3028c1b190209fc13e93e11ea50f0e6e188551935082692a94670066326a0a7c6210c3e4fdc302814f185633741048c4527f63ad20a7c29f055607c415482ad029e0f0c6058bf118264d8c7a980dd1802300c112835c878709fc13e83c718860f0c60b43c784fe09f41e38c291f261e543c688331cde105c2d743c7809a09fc13e81e527c21edc13483df22da1ee20a7c31f029e0ed629082ab05520a7c1568c0b0a4e149460083b51809053e13f827d078e30a47c987950f1a20cc737814f082f0f7c9f08f76863f148462185270a4a30e41da8c3c829f39bc2d886b3078e338482a86b919aa32bc0a78c551f360c7c66d43c78a42149ca00827f04fa30841e1d3e11d690ed602492e4870b2b545628ad70e4218021aed3f727c9082630f8c0e8353522415582a9053e0ab460581df1801037635c837f105a16d2066c79505d220cc21a934f0b6901fe2788375020e1c3c31e846480f314dc888406f9cb601e4149807904120e14037866f05aa09ec07080dd066a033403f90230c6e06a219ac397073a1512066c06f019a0374013851901c219bc04381a886130c8471f42e980663cac1d3420980f20a4c037866f00f20ccc19082d5039a50dc10442cd8d623e5a0e6c365071d06a61d88544834f028405d418786d21d3c1c741178d563a42037c0e100f20ccc19a80dd0142061c5ec8079052601bc0d38333066a0cdc16a88590352045c0e68843059a0f0c6b042cd822e21641e18d651b861adc10a8b22839b045c3b183c31ac2370c10a8b0b162212844f341a981ba) (ReplayFast.packedGroup 6 0x36b401b89db19e616bc6d7821b13bd16be4ed8cf3138600dc107885d1b4216bc6d289dd1a56085c6d189ed0f3606044ed8cf3051a1df4773836b047600ec6278c4d1ce6369c1cc9281213a075408482ba93db00cc3c787ed238a04ec98b49dd93b6277242ec037042634ac10a8daf042221724edc9db1b4a01b401b820f189e31344f68d2b2616084c10b8daf1b42368c4fbc77d05e20604773923524f20a4c290926b0396440c0618ed302762ee24f6c9db1b4a01b401b820f13da368c10c82111b5e36842cb877d030241e435386af0b9632b48bd8da91d8210e448f841907e127b601b89ed1b42085411b8dae93db276c6d281571b5210e45d9804d13d9276e01b89db1b5e086c10c8d2b2612368a4edc037041e16bc6d08213042234ac42ec2371b4516be2cb877d030214ec024925e806f16bc6d28dad006e36bc292885d1ad6276c67990e3016a34aa4edc85d138702dc6b5485d806e36bc2d78da51b5a14948078d2b10ba00bc4ee485d8b5e36946d680371b5e14948078d2b074a1fd43c580b91f8233ca01bc5af1b4a21746b580371b4e270c6d884030c3e16444f489db1a5527a601989e893b7276c4e18db1045e3a3a4e1c85d1ad600dc6d38e8d1b5900de42e8d6b0b5e36946d6839907fe270c4fb8db113ce33cc1ec927f213a4a1c0ce80371a56436c4cc8da0806f00dc1e449f790ba35ac4ed85af1b4a36b474789f719e6079401790970f0a1e3c7b3822f1a5527de2c8861f07fe276c2d78da5189e31341ec927f0aae02e469591e9087242a46d449c39b5a270c30f859113ee33cc1ec8bff1b66509ca3649f793860e6442e8d6b0b5e36946d681e5005e425c3c287ed20824ff46d449c390ba35ac6d68db113ce33cc1ec8dad10ba35ac6d889e719e60ffc5ff8db30d0e49fca0d89db0b5e36946d68b9913862c224f3c60f03ca4a624e1c5290452368242ec5af1b4a36b405a8d2b10ba08a46d0852921c6279a42ec59713b636b42e485cd0c0a187c6d8885d1dce1df40c0823b17d2070475a803b19e521762d78da50066276c6d68da103be14a442e8a890a9615344e181ee93b7276c69589ed13b634ac4ee85210b5e36946d687b983ca00bc3dc49e3809a4c1a4edc5af26ca36924e1d2811b4d1ee682690968b5f313c62683970f72276c1ea83ff13c636c42d7931d007a49fc973909d0aae270c33684270c8e44bc0c083c88b5f276c1ea8cf3219227dc69587b91b5e3e4c3c887870f2a20cc6d686151d6a08ec0f289e31b62276c1ea8c4f189a14842d7858525fa27e46d08e6700163d624fcc0490a6a14f436b83b10d5e3a8a4f1c9db07aa36b43dc8daf0c2a27dc695858713c633cc7c9907d0f2a4bec6d049e38f7236bc2c389db07fe0f546d68615016e4c7493f8d6b0a42152c12083fd1e4e39e24edc9f71a561ee46d78dad1b4e4be467980b7263a35ac29089db28f236c24edc9f71a5636b43dc8daf1b4e4be4679861507b600f41d892fd0852276c6d489e31b661884a188dab08ba44b24f1c3db007a0ec4214843513ee34ac6268c4f263a14843dc8daf13c641846d58835091a1e5c81b94671b41276e4fb8d2b1b5a1ee46d78da725f233cc1ed803d07624c7497e84290b3a0e5c8cb937f095a3ae46d5845d1b6614145e047b993ee34ac6d687b9016e33cc4ed90a71b4d276e1cb87b913b63a6c20283d5245e4e8c21684dd08be041c9aa49db8f7202dc4fb8d2b19e636b46d885cf1b4e0f5486281ef080a183c0f289db079e2ab454084210c46170c5538db315621cb4a0d8aae8f7336b46b589f91b621ee46d090c507aa3a346d347b987fa09046d6860f13ee34ac0ef803125321edc1348cf300161ee498e87af20a527e66b58c4f189a100c30f859113f233cc98e83db007a505429083b11b4227ec4fe8da724fe4274213940d1b5a077c20189f71a560e5c89783c902fa399a4fec40321a927ee4fb8d2b0f1a4aaa4fcd44d13ef36b46278c4d13fa369c4fb83db19e6014c05a8d6b1d1a36c420189f91b5e187c2c890d50f063a7ca548da093f336b47468db107ee014c0f286150f6e08ec7ca859d1b4245642938e9f02fa1e143c482071e761ebc3dd822b0b6a0014501826e93ef27b405c8cf313ee3b1c3bb89fb13f1280e1888da293ef36b44fb81e513b927de05c89f694030a8412849f79d8e27f46d38dad19e6014c4fb86150c1e36bc6d890c50b22100c6d080b51d3e4bfc6b549fd808636b41ea924f1d8e02d46b580b919e607944fc89fb13ee18546d790c503de08bc54049fb809a36b40f286050c4219d46d849f999e636b40f28db326021a1c5579003161127de58390031559156e034855b079d27d630f85fe93e308bc97649d9882227624f7c47d20b20c5425149ed816a35aa4f5c38d06fe3daa4f4d0d523b9279e05b8cf293cb013487b49e388fa418435b850322ee20c24f0c60b2531277e05c8d2a93bb02e467949db8096019433a8d6a93b312ec25a84bf1f6d274e1108f66939f110c7d749c7a1a21fca4e1d31d0a2a50ba4e0c60720f926ee02989a1a5fe01ca446d40d08824b9a147c033027e11fc1474887808e3f1c88c807890d7078c6e2412d808a04b2434c27306aa39dc406438b86c61d74193838a90c70dcc35091991dd21bac9fe86e890b30b74789484f86e2419a416c37125b1203632b83110509)) (q (ReplayFast.packedGroup 6 0x702509c31f118a00a411b8d2893bb4094323431f873235d41ce8a1313ba0c7c6bf4a1387d60e5c1cd83e5186e30d49db8d771426243450ac6690895284e1cb84391ae5277611683971ae60c6c69489dd1ade436c6bd4a058d8e1b4c7cb49dd9ae20e5c6b983ed123603e430e85c70a4206d4473831922050c6e07c831b1ade08bc6b8821111890c6e1cc8d75003208d49008d7b279e0c6c6bf431f8aba35ec18dc54d122903e66b88d81140a1aec6bb838d06fe03e418d83191116054c6b88d810632083c35c8d7d072e35cc6948033013a1e443f7831f045235ba18fc3971ae6334c6bd431b81f2083c6b88d8106fe0e3450286b91afa0e5c6b983ed004a239c18d88f9061608bc6948033013a1e543dd8229041a35bc960823b12321cac4ee431b9ae236041bf838d11ce03e41078a050d7635dc35c8d7d072e35cc1f5839d07360b941178d2900660c6c09d84c7088e210c776831e81f335c46c0837f071a281435d8d770d7235f40ae88c501f245ec694431f863e2462502cd811ae20e341bf891a94071b3c3708f96940300bc8af49fd830a090c97649fb83ba00b44f249f9855e0a840f849f780661b9495d85c713db083c87249e189d649424efc1c90bba06b24eec37f042209aa4e1c5910c3e509a4e0c5871381219610d8e79105620d473787971d16000492a47a5842a07744f04641a4ce172a215c14721f90d3634e808a84e310041f841a7839628040f841138052083c69d81a71baa08446e2811304e2378a089c0410142051c05a8d7d0302381c1a68fe320f21abc97e8ad902250d366448c8b0b3a167c2d08e0d1d1a37bc81d924e84e302e4683802f016a35f40c080411c0e079484b87850f061fb473783a5209214847068f5103823e541228f18834f00a469d820f016a09c401f8151034d09c601480b91a7500a6014821b042e37541098dc5246a03e610d8029042e37541098dc500b63224645820f01f2378c02490371c0e09c4683834d1bde0ffc1ea924f084e10a421583cb25fa2b6481f93d2869b00ac9798e2f1c1a1e0c7b7859d1cde45fc6be427187b602dc1d88d7d084e10a484e92fd022737bc7468e0c81f309c40198521043600a410b8dd50426371402d81811912322c1078641027603e421a866d074e3e5c32387f50a2e1e2c71f8bf51dca0bb49d3804525ae0a4c0ed81131fba0b64683834d1cfe12cc56c8dee8227072c6448c8b109e4ed40f88109022503e6107821b0052085c6ea82131b8a03e4957803681f3190409d818102324e9c0228293257e03bc07c82ed040a0d941a340f9a5ae03e46448c8b032e13ea320c0330a4247143c687910fde0e9c21a8641087237e2320d2af006e0a4c96b80451cda32246458155257e3fec07782df1c02006c01180bd1e42444c6be815b080a04b40594271873e00a431886410a7d079e04a80ba832f4b5c05f81e680b716841788e3e807730dc6288c708053083c8e785970052085c109803b00b63b943be853b0a7214cc11d8de105ca372c6348bf505e200dc9358f9700d2377c0cb83e7202210c42168ddd04e235cc8558de51d761e9467e802b25e6312c6ed47a580b23d7a138c13f21d6057c3cd87a52079065e6ef80371bc22b641f88ddb080a100c6b981751bca3aec0af860f0a9a106453e40698802122c1f8405ba39e316c6dc8dbb0a6214dc02d8d6f00d24bf430f919b08f6453c80886b30d9e1b6c6e08dbf226237242488503006e09c42538f21101d01a602d8d6f1b86165c6e381971d763a346de83ff07aa0f3c943806904160bb412841979ade371c1208dc3072e316c8e7859725da065c930801d0a860bc401b913110ca2b641f88dbd080215346e0817502be29c2432c3e7085a0f4c17bce8d1b79016e8e78dc318b6165c05b840519f24334015914f00b6371c9798dbd0412150c75d92ec80b7187c125919b0fbe32a48ba403b841e473c2cb8029042e00ec3be853900b62fd417b8c611ba649ac7cb849107e22b6420284031b9a35c47468dd680b71df42cb85330a7206042908033074a1fac3fb9103027600dc09f886500b61b6c9914865a39e165c6e78c611ba6499c80885cb10ca2b6430f8dd11b9a43bc6eb405b8a42440c01b813f0efa165c772836b0a6614e40c0813b073e473c178804525ae0a4c0e589c3243631e44fb926b1f2e079c14680c3109e03f4084805b0215270e1a6834b85b2073201dc0290a42083c1098217220604ec2cb8db90076199c337866d26460d341a5836310bb0e3c062c2db01d500ee6e1852100660e943f9877b22060e7c2cb91610a8a0bbc28a827125761814311861f1b92371c01d8cf903ca40c201dd2811b7a1a1c2bd4029841e165c2e6885d0426083c10b803b018a1b6c6e486e10d9e1acc6df8c5b239e165c4ee803704e211fc4ef820b05ca270c23f8003005200cc8428dbb1cda3f1c4078f8093bf316c00b81890c8e141c84180331b7611047e349dd85de082c0c482ea93b711fc4e1c507210521761078213042e00ec91a80c48be317c45118a270e42287a2f8c5f114ba1ca452145f18e461cec52340c58b2e36e42e6818124b6165c2e4877d0d4e188c77d403b8b2e473c2e690470b921b3436f8db918c23e5c77281810efa499c17a84891d3a17c467d803b018a07022f8c5f11bae374c2e783ff1b9916be0a88f7c806f) (ReplayFast.packedGroup 6 0x2d8415d877f10c2075408242bb85f60c1c5a983631f1507560338b610cc22e6c3318b810cbe2ebc38a87610ec62ea45c985a50936189a082cac3069d019e1a78ac30e2a197c5d7866516960c4415f8649050e1f043f18067234229ea033c6490cbe2ebc3328b4b06220afc143877f10c21c541a782e30cc22e6c3318b810c6618c433d80fb020a189c9ef85a516a62ea41b6875f1726119c5c58e4d245613bc03383cf1cbe075454d8ab2820b0d3c07d871505c619845cd86631702197c5d786330cf624bc24d84a1172628cc3af8ba920122d4c1b6810505760614730434f8cca2d2c3318b810cbe2ebc31889970ca21c5424f834f16c1127e32889970cc62e043b1849e869f0c448d887c10fc611aca3f834f171519464cb8ec916c21a5c1708ab3054a19945a586631702197c5d791b10f7e20843308b9b0c6211ac5c584610772154c5d18651069f0d3c53d46518cca2d2c3318b810cbe2ebc8d887c10fc60c44317947f0e6609645d491bd16710d3e1a7849f88ea2e4a1a7c107254d0a162e29018819f2eb40678b4b17260a145c9847301c22e02067cbad16c22e4c24f865105960a1c3e087e316c211e44cb849f0e760b2c1c1834f06a60d4459c8b5304fa033c16f8ab303ee097c586449f861e127c519469d897e2ae224fc47908e6265c06d8b80864b0d04361428588f2265a06fc38d05ba1d841c38ba906ca096c59c407d8e2a0bec3b187610eb22e4c5d48baf0cae01f458685a90fb2037c59c8a33064a2d4c34e86bf10be1f0c142818b031a3d04559407d8cae0bec19c832314662d4c24f8a6f00f91f6632b82fb0b52037c519832516a63bac34e87d92851037e32b849f0c4e217c3e1907b050a2e6c0c68ee11565033e497847308f211b45c0899717161bc434080ff084e037c0678067057650748b24aa188422e4a54dc25916712a5e1688333070d2a563308ed694fb18846f385251c1529c624184c48faf03d43e447a79e6e05160a287a70fad299ea42919e94bf404c05942c385864b52388c71106d21d4452e8a5f06460ce474085ef24d23af2388c3690ea23a0452f833914ba1c3453386a90d561d4413887108d831b04537c85f0f864b52533c0230032039a52fc7510719297616883330711075633f81d50575296e2fc81d50bfd29668978fcc94af50842b0839d004d294e21f84471fd1293e31185c8949b38d49528e18948f06bc7724a45807a0ec251fc1a71dcd271e4e383a6947700cc92a4a39890e1a942634a3788921b9a518c05b24d528be5e68bcf0e5e2d923b5c5e90ed50ba621a82e8801b39bc2c387cd001a3a2a514d27d1709289e2cb822d257527b621e9011222d23fe340867f07952286817900691272f545eb872f16d520b62ab933a8f7b404421e8fad21990c7e15282a102f50c6e9c380e886131b6c1169200843f453ca5240f9872e35cc10f8521146e03e411580f906360fb4012801928c6028207ccd71063e34a4184821f01f20e5c5178390863f03e46be8219043e14841cb900f1ae50c2618f80f91afa0c6c1cb8d73004a3a943f98833225635fc3de8309070d1ef61b183651ed90c2610f839701f20e740c585470cde19b418d801900460b6c076421f81f235f418d801900461ef41848d6f105a35c44f6821f11960e1c7c5823905a2027c073482d872e35cc07c8d7d061235bc75287f310661ef418d83eb004a00640118c37186a085489588cb1afe0ce419983231eda224c09b88ff048a00dc08d88a11e6a20b40734309944e08941844a278032009418d8a1313da0e1a509c2d105b206fa4f6c31b07da00941b189dd86ca08323dec0f91afa0e5c5148d7286130c6c1f6802500320c240e040f9872e35cc3de8d2900660fb41ce83e5186e30d407c83a50fea1e5c4f689dd0b92171c854820f1406284a4eec9ed07da0e74012839b186e30d451385cb0cce2772513c3971ae61ef4694803301f20e943fa8797216527b607c87bd1a520e646ba839d0c3e35ec6bf855d0052153446685c112ad03e61cb8d730a4228c44f6862302ba03e46bd8233144d27b618d8c37186a280c4f64a318a420c6c1f68c37186a17242e3833b13d9289e2948d6e94274eb404e47bd845e08dc18d8c37186a1ef44f6ca0507191ef650980f886370e5c6b983991aea0c6c6b780350f7a27b469480b9209e33c24f6c7bd072e35cc18d8d6f006a28c23dec3971ae60c6c6b785291af50c6e3de831b044e34a41cb8d73006627b218dc31b0f7a14841cb8d73144e28de6948a35806628c61d287f50f2e00a404c4a27944e02e46784a27944e35f41cb8d730032028409d815122f6051c6b88d77279a00da517cd7d072e35cc1cc8d75073a35ec29f8ed50cde49340ed8a2f19e200bc8ff4a2f8032008c04280ec944f284c6c0837f046e35c2509c3ed186e30d450293228f7b0c6c509831b0f7a34a45138d7d044e0e5c6b988cb145314946bd4a278f7a34a40128019041e02840e08a131afa083c1f68025043235c4512c32b04151ef63de8a13986a30dc50b8d7114260dfc6c04a17940608cc0ae4a13986e30d4502822902b91ef61cb8d731afa4c2c6bd431b9216107c18d431f844e35ba18dc31b1afa245c30a8d7a86370fb41f5802500320f9461b8c35063e23140148d290142284c6b8831b042228146b794ad041616fc83986a70f7a))) (q (q (ReplayFast.packedGroup 6 0x3c4b189650e5a249c43ec41b129517361ce83990b9a158415186968eb322f438e88be8b9b210c33d849b01ba05741cb8025003223bc2e685c30b7e3c2c32f8a03037a233445b8759031a2c8c48a45cd82ba003c4b285cd12ce1c7476489148b9b05744b2849b07da21f448a8a950e22173243ec00f07360e6439a894b15864c0443e893708d62504518c4e108b9126e00786190935285e4b1857312ad126e0ae839d073225842b082a3142e126a465cb0f146225a20aec15d07da509c4654a7d8ace15ac45c48cb82ba126e007849b0c3225a224dc687001d069e33e86a11f2d05760d3849b11960574785841f126928fe48c85691225232e0d3800f0b86232c3418a3f083624d2406c2bf1019232e46582330b86126c0d3800f0c3e2c541bf8a7d1d8624d253eca7d1d8625c253ec41b001e3b0c4a789190e363c1c4b94a3f8ad22524396895c9197126c0f781a71196022449aca7d1249232e761849b834e009400c88cb0b8628fc2b5857112b6210c98081bf0ad624d4492895d07d60e5c20d89490982077c24d8e18947f107c45748cb834e03741cb8025003205740de88cb147e22d42b488bb0cf6210c7888a0311520b740c988ad16470c347094a3f8ad615c44ad8f1105ba097c48948cb919615ac45341a78b82069c58685bf001e107c2108a3f117a22ec39688b2947f15c449548d7893622420d3c61f019216fc2e080dd001e0fb41cb802507360e6459881a7162a235c591821304160bc44f8926b1c2e153470e49f1872e0e6465a854d1985235e05c80b5147e07ba15dc2bb11ad069e0128217164602e44f880b5034d2cc646988d1118e1cb420d88c896470e5c1cc8d4f0a9a355a58ac397073238942a68e2c961b0e741cb802500324704573c6610a8929f62b4892a946315c445c4a1787da3c4478986610b8d26ee4b289630e5e245247bc90b12561cbc496425784ae25ac4b4872f122d20ee41d894f12a21cac4a6483b907625ac39b897090771cc43968968894f23ac39488f686970d2c393873912e50f1e1e387270e6625d21e3c96f0e3a25aa1a5c91d0e3e246212bc25712361cac48c42578e721ccc4b8419f8e72253a07ccc5d094d003e1cb8de701f2003c12b8cef005e35940cf8d67186230bc5868a7d07da0e6c1f2839925e635a430f8e8f100a172c8b486a124d5095e0cf82571c160f1c1a58e0e878f29f43e1841f118d0d2e07c90db01ba067c5868a7d07360d2c0ae8a171406173c30f8ce88697436c0198521074a1fd43c58fd9182a28c468842579c1603e40198b0d14fa0fb412b85c90b9614841d287f50f2e1e2c9058fd90f8630546098a0284af03e40cf8b0d14fa349c1e381e50b9e26ec7258f6f1b39067e0078d3f043629f44638b0d083e2b9c46740f9873237cc07c8a7d083a1084463892904c6095c130890b11b20d2c45740f981f22cc459140f9872e379c58a83eb073202dc9c080f90ff220ec0cf922096630e5c6f38b151bfa410c28087eb1c0a0fac1f280b71cae03e2591c92314fa2324044841f116609844a64b2192562c7e2368920963b21d423c892a962b003c69f4b138f1a39bc3fb939a96233c747bb4b0f8ada15bc45d4a7d801e34fc53e8b0d041e2b9e5738d0b293e430a573c3971bce482c3c680330c0a0fb41f280b701f243841208b0e94fb003c69f8b0d041e0e5c53e8de70066482c3c8878715ce02dc685805323d224a4038841d08ea2532573c3971bce482c3c68e6f07da0f9457380f8961f43547084a7d872e379c586820f0066482c3c687911cde1e1c3f791e9074a29f420f80b70842342c491805308ea01c253ec39701f23c94708861f14fa383a586c3991be515960e7856495af0cc410549bb805e0e6472283ed07ca26ec4f28e4a878f0e5c1c8839903de0f1c5868ad711692c360f281df1a210f1e6928e43078e392256bd30515ad2c0e473830711f12c064ac88b50af2256a460c8c1118a0c1447348c185fe0bf44604ae7a1aa3c947084ad78a52388a56ac1e513c9241e48d88f505fa241a50bcc151a4e285c6884ab3926624ec555c39b073211e42368877245624c2554c6670a7d2a6e44588f90616246a537c40f1f4528ce0f1949294370a947964a0d941a0bf41888a1a93eb2c0c580846d1611271624490c6887b120c1cb8443087a29624cbc631277926162c8840313e9238626080e5098902a629985390a76480c054486188be4c54230485f809a2eca42cc55d1027100c402ca5b1de617e23f1c4cf09a22e2a3acc75910b11dfe246926a8ebf1d7c3bf8b210e3e2c723ecceb915e11f0e10b8dd88eff1c9439b8b2a8ebf2c94594872116351bde10f83b28d870e7481546658ac2158c28d8709081a17fa18dc0ed06364b02328c9c5172d12a63bb8ec7086a148440984a88c9310441258a5e8003182c10d867504820004759424984921674106820705da08e2313c08509f513be350865f0e861ba218fc2a1054602bc18f82510996174437b428d83020894146449f8d4e1bba1a7c6610a7d0b064c2847508f22c4a15dc8e10e5e237a145c7451dd10756247840f28150416923880481bf10a4225407d81e60d543e44067869e2b0c3328b4b020a2acc160806716c201f406f410580ce2d843328b4b0cbe2ebc1a782bb0c920414145818b010a07ba082c65f175e19945a5834f00ce) (ReplayFast.packedGroup 6 0x1ca445f457792de1ca44a644a78cf60d241ce839b0da20a7c78841ab867e197c4448349097a06ac290818f02ba003c1cb84a70c7e326c37483450319129e32f867b073a0e5c1cd86d11f2e13bc35384a70322384c17e88fd0e52242219fc1ab067e23d449685771d8622f22bbc34902ba0e5c0c88e1b1b86003c1f58613260225ac20d84c0867f06ac0c783491112057400783970e6a0cfc2d58de30d72108447583970aed16ae399839711e20c442bbc19102aa384a19fc18f001e1ccc5f8818f001e1cd476188b3083622ba0d5c18f069222240ae800f03560e741cb84bd067e4da41a1c9490e76256a19fc39d073619ec46989490e7a1ca44ac8bd712bd06ae0c7800f035625743998735166e25620d5c39702ba0e420c7c15d072e06ac1c8834911122774489818f0686246c25e84bf1222243419f88ad2066293219fc9dd12260d0c48d815d072e063c6f180dd03560d24444839d073615dc1a2833f0da2063464e457793ba22241a48343123612fc48684bd122229341cb81ab13ba0d0c48d8889069212f4488857711ce0644709815d0cbe1ba435388f91ca223022bbc9dd02ba003c33592c10dd22464350872112390d0e0c789dd001e23b44ee815d072e378c00786b903560d2444483431d8622b21a1c155072e384c960819111cd063e0d58349111227740ae800f072e245c1a1891b04ae169470d8ec3115a06440c788e717ba23121a1c3ed073a00941cd84bd12221c9439b891d1232197c2778eed112d06ae4448025148e00640d5932f05f62774489815d072e378c19f88e70cb624547618918867f0d0c19f891b0b5623120d5c9dd148e244c0ae800f072e2b5c48d86531bc61ae42d588c51662246448a81ab115a15dc71449159226062c1ce802500320e6447381bf191a3c5c3e28915103e15a4289852e96632b5c523834907d6009400c8b310982198c4218691037d2cc61a488890032008c25d884316612b5e52383491112277425e84bf122224344ee8025003211cc48c8f0b271d29362398918948f05741ce8397148e2aa44ee815d001e246c1cb8de30d720e74714853f0cc21a1c48c4a47869222244ee815d07d60e741cb8a47068a2fcc76a8c030981291e44489dd07da2934523832b1c7d291e48d800f07da009400c81b90192246412b8717123a2f7c5234a4d87da0cc471f434991120d241f689dd149a2b5c48d4a4d93ba0574007839718020e4448991ad14993006600800f0d662774602c8ed04ad300e20d890a98030e5c0ae839d069e003c0ae83971c4e009400c8ec3265d289619f8a2497e7277448b815d072e38f21a4c349001e05741cb91ae97e33b0c45c4a3187360e645184b37884225221a4c3ed0692222456bc15d0dda0d140128ad686930d2459b4be98cde151a5efc3ed004a5184356820a966f003c59b895113ba2f66210825686932f641a44bdd867e4b025ecc75915860e5c1cd8bd917b7198c2254bd98032008c18d48d3873a0e5c469475982ba0e741cb834f004a006442192c68693009400c83490eb2210c0e04759804a006406491c0869322240ae839d072e1d641a488d38cc2151a3acc3ed004a2894960434997b2257446989dd02ba003c1f68397004a23d432d830d1c9e064c3e28e1b1c26207c2d3834912d6081c17885eb29162594289852f0ad63b0c3ac4bd9911205741f680250dda197c37386a7112f0d1410548918cbe1a84373488997b222244488843112d2f6600c80230506039c4488ac3112d22464ee888b001e1cec39c8891084222525ebc0dd0da213ba5e3c00f07d600640118899098e1cbc44b87e928d52f062358942976b25a44b7871712d52ec6390896897470cdc7554b8b86ca4e7a4eec01900460e345c592ad06660c8c4ee9017071d27761f6802513b92e2e1f6802517160e3416882db07da009400c8023272e082a5cdc42116952e6633480ee972f039c16d8f38972b139c7784a95873a0e6454a4b0192b216ac4b54adb95b62c0214ac39d072e009400c83910a7e0a540dc4b8b839a081a5c2c00f07da0094103820b039a17bc19382dd16952e06193820a96a70fb4012822d04152d2e5a58b5312aa1c5c4a84b538e421cb44ba4b4b92e225cc38d894e86430c841054b4185520e3a476c9190e5a108448845eb873a0e642f58bde831b4efc0c6818f11d92ce659c89750e52254259cc7350e3a255259bc7350e7625c22e6c5cd12e21cec4a84b338032008c0764b31958603b2591c37f1c512c56234893e8d8b19a43624b0f92e61c744b84b0d86ea3ba2501c00f0b9a1cbc38e921312e52506007891b12321c5c396891d2426244249bc37f1b95237e501838c919b0b740c348bb81922c3243ec72d122117363978735129d05760ae849b872e37820aec39d0732057424d85cd119a170c45d893710fa15dc4938f17115d22ee1ce839912c623442ae8f170bd622ec12988de90fb126c46685bf0b8603740ae83ed073a009400c83e5073224dc2bb887d0cfa1a848008a031df607044a08a958bd215724a0c8b7011207ba43ec0dd001e2a543918721128221f41ce83990cfe158450182a31d952a561ce839912ce3c5c45f4941873a0e6448a8f17115924de2df80dd001e0e741cc89570cfe15742b085e914060a8c157895f07121c8c48948cd8b9a126c0ae839d0732233430f855c919b)) (q (ReplayFast.packedGroup 6 0x22f40df83b481eb003c39a813701ee03d459c814528c218b4348829681eb03dc08d81370356063c0c8841b0bd624bc51894610c5a1a6435693190d2222bc48f892510ea248447d8927058e071c32a80f50cf2109413a8351246106460c7800f0e660e741cc83c7127225645188e590caa250c4b08ec30cf2109453e85131172210c4788273032220343df87c50f02207c35a852c831f003c3998661263206b41e3893910fe28c45e040f7823604dc00780f7053606ac761818f078e106c497418f801e1ccc1f683e5073228c45ca9213031e1a6420e82bb1dea06b42fe42bb8ba224a4457891f124a248447d85e90caa109413a9333124d0a6e0078735053503de09b800f0e6a03dc14dcb39028a3b0c14bc297129206b60d688ba852f148445980250032210c54a81bf11d60ed44a541ab872e0e6c33181ab178e112a07bc421026e003c39983c711ba228c51889430cf203dc14b89590192096445c4297801e1ccc76188b910860b1c0e288f1032221a20d6c5c1069d06ae1cb839b09762f6a09bc00f0b9a0de45ec411b801e1cbc1bc8019004604ec18a833f04ae17342d58137035a039c87380e9052e24141a8811b114a0dd427391a30355046e1cb839b02361e9c24b844a835b04ec007833f0b9a16ac09b837904ae0c543978399035a22941a5835501c21bc4479829b128a09cc15f92d5120a19e407b87bf0d5a3bc43e487a928c2132c0b3823d05750d2e18a813b0032008c077893b052e1284482835102361e9a19fc13b0032008c19f87e9108603ba19fc13b0032008ca3541ab937606ac33b813b001e17342d5813706f2095c18a872f073a0e6c24b84471dda241413a83510536038444082c90f4e046c4528a031fc217bc4a282bb01ea07243e587d51dd50a6e18a813b0032008c47980e7057e4b543df87d3069a22940d6c3751f1106ae33b800f0b5617341bc82570e5e0e5c1cd844b1d8219c48d2946111e6251415d8273057e4b541a981c90f7e1f2407b88a5031f0dd497b415d9672247448d871b1221022e2bb891d0e4a245a03fc08b00fe063c09d8019004603bc3f480e6828b05144b5873d12a1051639987351299022e421807f93ba003c03f81ab0ca501fe14d818f027605144ee815d001e0e741cb8399123223e43398275067e095c48d8a9b1bc62a5432586b50d6e1cb44dd8911011622744a0837500fe139c2e885ef121e1c3c15d862d039214fc4898a3f0a2606b47188e371046115440d433f93ba14bc48c429b93ba003c1a58919123a1c5c48d829b111227741a5829b1232003c48e871712360cfc0c7813b0032008c945429b801e27741a58919123a1c5c14d891a8697003c4ee834b031e05141cb85ab094e1c8c484896f0602037432d86d10d0e38a2368c39d072e0e6c368921b0cfe32ec4af856912cd196e14d8888894f003c2d589dd067e063c0a2887d0cb6129c3ac465b831e04ec00c80230cb521f60c7813b02ba0064011865b0dd905160c7813b13ba057400780190046051419f88c510fa16aa462c00f13ba051419f818f0276057400c80231232247438b891b10fb1a9c30988c4867f0cfc7fe414593ba003c1ce839b1dda051446985cd123221f448d48d3831e04ec0ae80190046184c5cc41458d5a063c09d815d0032008c09b8e5d028a0cb4462d21701dd05164ee8bd9001d022e47c811b028a022a14bc39d0736397414b8eec826f0fac0118137172a04ca2d5cb0f0e5e1c8c4ba41ab835614be462829b82ba184c0c789dd001e0a6c25386ec853709ec33581a7004604ec1f5813707da009400c85ab123a1c8448884b901d214bc16a813b05363df41cb88d3297e34c2469c3971b9523160c7813b13ba003c00c8023073203bc07386690de2222425c88c50e761ce419f894d0cfa1a8406e8f96918b243c23689109113063c3acc13b0032008c07783498cd20e5c1cd844a8357063c09d89dd001e00640118919069206ac32dc4b901de003c4ee891902ba16ac309c66b0d4e0cb437445ab872e24dc253c3ed004a14ba0d5c397073628540ae86ed031e0fb401281ab0d4e129c297c3410415129e09d8019004603ba0d5c15d031e04ec00c802303561b9a1a4c13b0032008c19f894f0cfa1a842d580dd1f2e0d0e33481ab8cd603ba0c7c15d072e003c3ac89dd031e0e7429f8667094d063e30987590356063c1a4888913ba003c1ce8397004a00641cc81bf03823c5c297872f068626ec4ae85691bc10d0e39d839d07323c5c1cb84bd068a0d0c4a58569164514be30981ab004a00640e0818f1112003c1cb852f068a24da297c39d073206ac00c8613004a06fc78b875912c6256c28988f30cb6062c0c789dd001e095c2e68971101a1f1420d881f126a14ba309c7590c25225e1ce8397077d0d3e1ce8397069d15de2bb873d0e4e25523acc75903570d2444481ab112e055496048978356184e0c783491112057400788970c2612f43358eff067d225e1f680251449184e00789dd094f095c309818e8357063c4ee800f0356129c329c2570c2710842e644a78356063c1a48889001e12f4253819f8b56067c4a645ab8e7a1cec4b444a7801e063c0d58889069212f419f867d073a0e5c1cd80dd0da224da19fc33f12aa1c8c4a7433f8e761ca44b941ab831e0d24444815d001e0cfc25e865f0356129c27786911166) (ReplayFast.packedGroup 6 0x24b404082fb06260c4418188c711d223eca4688af04b207dc46c40818e52003c3aa892d010221b43f38867102e1a6c732891f234e0b249598874810331ec04084cb099a227c2328920810701bc1f2808304c20da43a48e81084603743ea81a684c3020c0378923125e072c3ad800f0e424b3c49541cb80de0f942114083925a03dc037808307ca1d442114083925a03dc03789230a5a2c841f28761084501be2108261071624ac0e5808305960b3c162890b10ea23a4070806f123e03fc2348920810724ac494892f0e3e003c2d2808312161d7416c892d0c961a6c345884b109a3cc440b835f11b20d941c382fb0d7e16a44638a9706460e12041c92b125224bc38f800f0b4a0de43b4864f109620843e982c301060b9c474408385a623ec35382fb125e0fb40128019003e0f94011830f061a020c46384bd03ee0a142ff88d9124a15944ef892685cf24a4192861a85a70bf417f88e9064a231a161c35704ba098c46c88c703ee0b9c47d41cb884224a4130838b1256169421287150e8e1d4c496890b0c960b2c345884d0f82072c16982df11d221d418882c28b4b0e741cc856d1e2e249a0e5c421125209841c5892b084a1d4c48585a5010a3b4c0e585d68c37098c46345a5871624ac210892904c210943a9890b05961d1c38a861b123e24b4325892907da0e741cb83991e2e249c2b6868b1096214c410881f0b4a24943368ed50a8a06bc2e545a587320e7478b89270b4a327c72988d9031646ea30dc87508ee24aa2ebc25d11b11096007873912160b6477c438b871624bc3a680f710ee24b21c5c26105c20e2c49687571e210e2e2108261028a24a449385d30d6603dc38c84250ec6249448585a50ace0d5c30d91b284c3108449488af04c224ac1c5892d01ee1d8c37d438b84c224ac210892907da00943ab800f10ee24bc393890b05ba07341c5820c84c322bc2108929004a00642bc8261124a1b1449685d7001e1ce438f890b125e0da45d188e9037e29b22ebc9290e2a1d1c326892f0bae212c33889268d8b249421089290af20fb435980f70b4a171c36287530df7099448546c5925224bc2eb85d5124e174c723426184c21084494800f01ee1ce438f892d121624bc333831f86d2069c14f838e84c3108449488af07d60e6c01183990e2a1b14485875d0ea624b44978fa110963cc41af88d906ca143422e892104c2231c37d889f015e0c7c0ba838726564ee237dc36109a61bea362c8af08420994494464f8d16193c362891e90ef197c439c1a710d30a7c95b484184f619ac323483b827a00da411c30d118515de48784671219127e24f820a833f067c48889190e6e245a045c08b0aee2442406c21902251fa62978ab3257211cc58a47d58cd2197c29747c5921e133448e47a98cf222fa3d3c2a705660e1a3c0c7810e4a1c7c4a74781976225323acc65f034d1b161cb839b0d891b463a4922c8d6b1c7c39b89548baf0e741cc85d50ab90f1e2eb83c712dd175e2eb85dd12c119e633c84d111351ab615b82ab140919e626584cd08ca22c2338c8210ba6210232dc397073619c422545ab836a16aa32ac3ed2642171a14ac3390529194e0199126852b0fb42e582948bd7232c45b89610af2258a1b1c363120d17561f68019003e0f9401183990b9b296c52b85f88b570e741cb8be886c70d8c58145a78b4e25a42d389610ad225622d3ca170ace15b44ad4565873a0e642b2455b854a0ad40f8452f956614bc23b8475129d14be43d833f110112862978879094221da297c52f094211bc499452f927e11d449844a78a5e129c49f8479128914be43d888108da21e2296c3eb07360f941cc845d0a27118408384f888cb0e6c1cc810708c912ee03683dc894f11c4237894e894311ac233887a88ab0dac3be40f581ea03dc48d442587da0e741cb834d0cc206bc2e5853e88372c042d485a712b90c5e4b583ed072e172c4678391112e062c478831702f10e1607b8715125623ec474830707090f1e2ea8966876b174c46d436386220c0c47243519a6a1af4697434f92b215bc4ab434d873a0e5c573434b87de461208dc3690235022e27f808a867f11cc5554069873601a20b9c36902e505961aa8164822f19f408b42cd86262c620c8c72703210b1e24192d2857f00cc1d240818e36020215dc40327450a6e1ed8a44852f10b44f042778812156a07bc6b301ed09d62048fba84af0fdc86041ad854647aa0d5c0631f4d06463029456831b146491c415d806a09da0a2c39d07323c5a07bc18d001e03dc0a2883b169605741f68025071a2e1489b820a831b057400780f7028a2d2c1b4883b0032008c9568a5d172d051620e80f71256003c210872b125103de0a2841d01ed061e0c688b51152064c45340f781ee24bc466815c828b057416e800f01ee06440c3814483233cfc0aec0f50322057407a841d1215064600780f51809063e0af803682bb24445618873260211d4486414592de1cc44aa4137835e0e4208dc3ed07d60acc1b182cc81ef03dc00786f302362e6c5da411b8e3e1c644b840f79d921bcc07a800f1236057438c8c03122d03d6007837901ea1bcc0ae8421078d03d6007837901ea23dc07a800f0b9a0de420d825681eb03d400780f7035a046a07bc0f5001e03dc08dc145083a24b207bc0f512ea2a544b288431d8623d44ae80250032))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14b419d83651f16129a07ac2310b46098408d806f11a205e404088d50ba6107416188c901ea0cfa130c2310b4601bc1ce839704c2151c336841d033d0986118811b00de0984468924d083a2324190833e84c301bc054807f07d610743b3877106d20d3419c84c504c211a21a6c0a900fe01bc20e87670ee20da41cc8f8b071215dc18f4349a01a1dc219ac06f07da0fac1cb8334864b067c07ac0a900fe0e5c1cd866901ea112a161c0a907da0e5c1f291e5198508c618b81cb8152126a08dc06f041e046c1618317039608c420f841a850b085410c8e12846302a41cb8e388397046c10782c3015201fc1f6839d072e009400c839b039632f465f86cb1baa084470d81c1204a0a120e5c20f01520fb41cb80250032086410a8325038219ac0e5823122f6127a192c0a900fe0e741cb839b1936384c64e86ca862f152c037841f0b4d0b0e054807f07da293a0e5c20f07da00946064179873a0e5c00c8633273a151a08dc31302360d241a6820f015201fc38a8397064a0b0c71c83910396062c18b85a911ea08640bc43258236083c192411b869a083c054807f07da0e5c08d85cb19720d3e65d8a04869b083c054807f069a188c0d8c0a900fe0fb41ce839707360f9446585cb22d2199c36d81b1069e47942ea8a050e923bb41af8ca6869f02a403f86ad00de27c4502829f0b490d36107806f07da0fac1cb8325066b022465642c38cde06c419a40f7878e23741e383b511c503d63648f9681530c340548313011603dc07a87711dba0d320d3c90f04ca22c20c3c34f14fa25842ba88b6815301bc1f680a901160c4c2e380f701ea0fac1ce8397004a00641cd8cad0586107405c92c30eda06fc1a684350cc63bb422581a7098a05548f991e9030d0d3618982c325860fb41f5839700de32b40438b328587022c07b80f5058601ba0d3c0f701160d8a054c08b01ee03d4054834d00de069c161c41d0ee1069e05483970722046e04580f70c4603d2054c06f011603dc07a841d083e1dc433080a90a7d03de189808b061a01bc16183970032008c1cc832101ee069c07340f787da022c161849d0cda171c186832106ae03dc08d876706d200942b283ed28c60e647c583890aef3c8c253456580320ce404f900d2465127604582c3061a0d5c07b811b0ece0da433e83eb072e0e6c1cc844b098a055406d84251f2e1bfc22e84a682370c34161808b07d60e5c1cd866305ba046c22584c502aa0e1a1abc2c301160d5c4b8866324a50d5e045830d12a20e6c1cc849d128e48ac1ab449d861a022c236895086af11e4441432187d60394262865a8587022c1ab836905860c843a98e81146203dc4a3897108e2220a190c2c30a5e0d5c1b483ed004a00640118f8b08d2127419080ee893b0fb41ab83691f1611a4012946288d300640118a97067203ba232ceed04190b0e1ab808b0e9e0b741b482c2864b0e5c192438b871624f444c849d12a10e2e51e88d7111d0d5e1868356863f006401180ed063e3ea21abc35700dd0e261528fc2869f0d3c45a435785fa14b4250431f8032008c7ab42fd872e0e640d3c08707b9022e045800f80de10740078669033f0e6c1cc87e9156614bc4a7846724562512007c08b00de107420f800f0596069c1cd8399055a11841f683eb072e067a007c00f01160b3e037841d07da0fac1cb87490a5a067e6568087094d003e045806f083a107c007819f059e0c7c17e808b00de107c20e800f033e0b3c33486e30da214ba17ec08b00de107420f800f033e0bf41f680250dda49945c04349873a0e5c554408ba59e197c439808b0627107c037408b8626003c186808a86270c4c32f867b073a0e6c8fa86ca86270e243ab83e50eaa0bf4277865f07d614b4279838b133a0d5c1898dd108ca1f143d4834904ca25ba232c94d1222099445943498cf21f14266826512850c4e234865f133a0d24296831308ca15941808265115515962bb891088cb245c180890286af197c1c48757133a0e2c1a482fd09de14b429f846906ae0364250435785fa0fb4012835704150e2e32f83890d92175a0c3c025003206fc919818706be35021c4c2fd09de003c186846485fb0bf4186c41d00dd0bf618686a1035221a41c541a98352003c186867d00de107c0cf836911be09f414f8b53071106a618686a10cfa0a141ce839b07ca1d143a487430db21b4c36d86ad140a108c77680190352021c1a492dc83530064011801f0732295c14f81f10bd632bc1af85c525ca06a445588ad05fa22a2186c5650d8e1b4c18685d7a3ea0e2a186c5650c460b2c36d830d0bae109450245d78f4e0b2a2d2c08903e11596007856500de107c1674565801e1196037841f08c914fe1ce83970a7d11a613e86a707151196967808a884b0a7c1c3438b8cf6197c7cb438586760e321afc8c111f2208c472435780320d1404f9232864b0e4444b924c86272214445826511290c3615982a91409046e154811a8397072c4b842ff853e2d02173c24105a700cc87042cf8f0225cc35a896e8597067c3b7800e85870e3c07a4285873a0e6c4204085810a4a52130c39707364d320e5c9690b522342041d14b1d9a4472040c667034d01be0e580dd010601bc04082610e961d6407a426180de098449140819216248c497808104c324ac58e8923073211cc48f86f1163d0206394800f0eaa) (ReplayFast.packedGroup 6 0x15c3aa42e98b8e0ba426041ab8e0606aa3aac79d21411d4e28089ee8e0f1c1c37e85108ea31a843a386ea8e9f08d4368474b979a10745d24651937e19423a4d13306c51d162288aba81a3060c02281ab26de06fc24d80d101aa196a2b9c9d513a215cc4eb4709a912267a37fc59d07ca060418f46fb853e0aac0f8939c874b00bc8a283a48de30abc7798f088da314ec747469b8186009a223c1830d350bce179903b255d0a360608026832f45c40bfc4472249042e1498045030216741128e3f051a49dc0bf82ed240e1284811819701fa042408546cb8302016c91a947d004d187611986d08bd718742f5465786d64e648134015802a488a2cac5950cad1a2608d8a568d0b10b422e41c38d121a140e1440d881a13f41f7860283c3078434485828acb083c2ce824b0d961592371c521057d1b4630e92448d9750842fe41b386ea06ca364c48706c51b169bb87de8d831af48b18f4c8d7f41bc5f546b582864eaa356c59d1f311a9638485fe8d37166428f468b890610347b18fbe8cf300bc51946718b2e4aec189466f881a0f942ce831e8cc70604189432580ae0c9232ec2271b85193e292864e8cb74d6c81a4657891a0d8a32ac40f230d194e1298b2e8c9f10e41d0464d88220f92325c489071519062cb822d208d186e24483e48bef10342418f63073a166c0a98a5322f917ae2c890988bcf120c1f245d78b3a0e722eac43f088e3ec22e9c483081e0d8a2d5c40d07ca0e6475145a9881a479c7b145a789f246a427945938b2e08b4177907705d515de2cb8e968acb092c1034547881a0e62007c00f14dd14fe00790ae8a5f003c51c452d801e2962272c00f14cd129e007930c84e3003c13844a1801e213a084c00f0211127e0078862893b003c9f840fd801e03f224dc00f261d11a60078ca088cb003c74d43c9801e0f22225c00f221510f600788188837003c272412d801e04b21f8c00f0bed0fb6007906287d7003c89443e5801e3dd21e3c00f22010ede0078f4a876b003c352439d801e465a1cdc00f22a50e66007912e872f003c874438b801e3a721b9c00f0bcd069600781a486c7003c1f8435f801e39820d0c00f0341009e007802686af04fc01b434f84761eda1a6d0d50fd50cfe00793fc867314a410e8652866b20441d0432982361582192c8452141095e2ce825686431af4254431f9a26082a161c52703be0b0a18bc00f076e10441d983b10a6a27644e789ec8627165c320430d8286372a183d12314bd0bf67a2844502a63ef48589442859f470c6e542cb805600bc69842c58286406a161c5b5000a0c4413742958d8e426a143c47f006d098600780c127b508c62cb820c83f70dcc2fa8ee883af057c1fd813f1ce1072e2c990cd1fad06a6014920a834f124c8a0419f8cda3f6a0bdd09d25024c7414d93251dc60f5a099c15322f6122400780c1007e04cc32e817b03f641920c3c00f226e44047784179801e44dc9fe8ef0828b195c36041378e2a3c4208dc00f03a2075c01340f7801e3fe4a42870e8153103c21e408ba3be3bcc578408782ee297a040c00f080214241f88fb31ec644e203fc76b0ee101be2768ff8804b0ffc1ea83cd28720f2a011cffb080210f200fc20d0652081a00cc2071dca435a007c06f083a0cd4007806f015201fc1ce839707360e6420f801908ba14b42308701054a157434a8de10cc2061a00cc06f072e0e6420f800f010e19ec0548019003e008c25080250cc61a5414f82a31f2e295c0408de4804b1744045800f00de02a403f83ed07d60e741cb80250736021c65684a1016e198c34a82a305420b7412884650ed9021e17e806e810302a403f83ed07ca5202007c00f0102021c054807f061a188c3b84081815201fc167808700de02a403f83ed026e1d442e585c7010203dc0bc85ea81ef04dc1f68087015201fc3a885c7033e0da433e85a3073a006400f8023073205142ae8a570dfa0aac7cb80f7034e046a040c13707da021c054807f0ea2171c1b487530cfa0fac1ce8397073232e404081450aba1bf47cb80f7098238cc1c581a7852a3e2c18f4081810e02a403f81370ea2067c1b48081073a0e6c4b288ef034e0bec1838f8b12023bb407b831e834f02044b180a900fe1c5404381370ea2067c477913d109a1f0416289650c960a1a0cfc2d107da172c1998654826f01bc054807f083e04da043c31300de0e741cb841d0462021c0cf8ed50a5d067e118806f01122b6c0e5418b8c2a3fd2040c081034e01bc20e8321033d02060d3827b015201fc1cb808103160d3a0d3c081034e0c340d441a780de107c0d3808100de0fb41ce83970032008c2e38231010e03b4336920284630e5c1cc83dd00dd06c60158f02834f020403783ed2831020605483970102378a0c5c06f083e0c5c03781b1119605e60449002823701bc05483970032008c077841d083e378c054807f07d60e5c1cd80f72652112a07bc3ed0cd203d633685c6810301bc20f85a3046202044b4811b119e16ac07a88cb01ed04de20e876681ef23c4054807f0e2a44f442687c1072e0e440c58c0681eb0e5c09b408180de0e5c1cc808101120f72040c2310a9601bc05483ed072e0f9413080f5010217e40bc80f7083a0b0c6608324810302a403f839707360e640408749055a32cc305846119821c0465b8451034d05e6037841d0596)) (q (ReplayFast.packedGroup 6 0x7944f2946f0595178669483fd012234e42e882411d1a34cc02f83ff25020f641e692871f0634c401c85e11a761f3e99683c88bc30e4c2a58d390c1e17442c385e125d21f3c41c8d2d08f63ecc79d8e5525ae2342480cd5906fe352a47ec88517a923ee7fd843f010123e60ef8529138d20a629481df10520e9a47bc48308020e2a47ac29b07b64c749718a2891cb095447248f3806a334c1d184391ab507260e487ca91e31d7401b48ef901a08546dc48d19a724d5c6974407a8224c9493c419f880e067a45fc171048e3d6a187c4f909ee122c24688d0850b0a146e58acd1b76377435e8a8900aa22fc04f830f13a123b62d181ef07222b346dd821504562a22475c1ef115523a62d78dd291cb23945744055842a0152130c44904c2062493648e7891e0d8a472d11f15ed238e99b83f08aa7102c2a948df82ae10242ce83e50302089c655831e91bb08b432089fd2119236e3be8ee707160dac85c40f183ba4144078807491b316f457c479984521df477390bb0f3227f41b5948e91af01147738799052204b246ac8cf1bad234e022828c8a8f270467c43058a8e0c143da4471974a11c44c944c7827611147de9257098d23467918afc8f6b2bf481b84490f6a40ea467c141006d232e3178efc918f1a1c5ea488791fe14dc46341cb8b2a221c0e5903a919306241034305888244620cdc19b060a4212463d0df0e9121ae4358e06918b078c82e48c3a12614eca5348c18b2e4c5245fc1df0a4e3e1232cc47f0cb1101e20383988d83050c10b809b0f2a1e4c4198ea70d810b167a683e1058922f635e87950f2620cc75391631fed1b060a1935915261b0245dc2170436375245cc427098122de10d8001013122d6766935891674d0c0ce903e80031e54000878c91631dfc29f48af9d624aaa446c2411f8916ce8cc8572889f0e6444643e38b663f1a0e1c39308720f8a0b1c59d241e3de20b0c4d502c6058422781c290fb21f485d47678ece4fca456c7430fbd0336066920a9157522455640018f7620f473780009153092c9a987de914f085410d8d42914b48f43c68f609147063c052489f82023f92041c58701050b0e30a82c2913b0fcc9e2482d855a0aac03583b6901f0a4c41647618ec205044079312913710e483f8f429133050c98941c7879639ac0e347678ee20da43b348958c2a2252161c219058511c62388b86905b067441680ee8d97012436542c5828649bc16248978c6251ea44ac5272409224e8c790ee911f11f428086bd094520b677180e681e3043407847b59f5a20b22a9c1ff03ee4df41b143618436077c8c841c7833a4d7202ad3590f6a0012000c21b0c16161c12083fd10ca000474585e31e4a44fc71585e1038e154c02a83612115222e94383c88ddf1bbc55c853d1f8d22263908aa3259e2b72196c66b06591f4e3e98f1516d12216a12870b0d560d8a441c50517a121165518a6b15bd0b0616088448e472c943918af88ae7504c2b988830e761ca45f148838ae6504c5ba872116e10cb6353832d0dd522065ad8ba50e462ea2243c3ef090e121493585c68b97165c11485ca90ff2e945d48717174d21f6773845588aa4e62352d3012125093e208824f0d4921ee1f394768cc708a4331466f878e19ba040c483010110c613e843090433ae44104823880e208a18ec3ef06391c9639887248fa71ccc3e945798cfa15e20cfc681033d0c7e1f7831e8b4b0b642d24649a7ee19220b9c2d102e521e6024938c801b02440064765808a1d9243bc0dd20e521d69b5928290b3145442c4665855e1992324d2930c9101f6164807c8cb3024432c4873a1e23e922f9c3e90be521a6318846090cf18bc31d86ea90c70a9c15b81f090a72dfca2d8ba4902f033c40b8653971e2d6439180ce84ab09543298a9e909f035400a4433860628720dbc1b7086510c635784310c8d2136067884b28a24a22425cb9317221c5c5c74845a46e261a420cddf031e35ca411c45b247d20465e68811179d097e5b28b1b04be2b223bfc48b0efd20864218ec303751fa639887e8903f0c9c3be475995c21c6c3968ae28193210c0648f8c8e7b207c39e8a550e76288239ec73d0eb1207e5218a410e72287a348c8430d2206ea40ccbd1179e1c745b248178e424a2218ec6af0639204638b8bd08fd31cdc39e8b768bff10242ff92b08fcf1f9c51089d504b227fa3f3c7e704ba096c4e547e7939209944f947d5945e1f545e9873916d11f5639987310e562d9a392c73d0e4a2dea3e9c7190e622daa3e2ca0d140e282c1818a088f832b845678aca8f7b0dd407b47a9912651445e9871d16cd15a65b8856916dd1e660c08229038117fe1ba83710bfd15e63348eee8ae7504c76d8bcd0e462d921fac57307ea15e452443f594aa15d452542cd8f322bac1668b49060a2d420c8d45507ea3b640c8872b16f11e661bc8b4715d50bf69f182fc866b10e419a40a7809a0fec84b8799014d1e76294821114011e061ba91988edf410481790508ed70a5c7f84769a38633ea3b1c13f08fe1e8a3b0c1411e41110e22187bc8ebb00e414643d784ee3b8c1eb81ed054a117a3adc143243a3aa482c44a5a3aa1bc43878804864b11fc09f84a480f712242324003864a3c840019094808301049ff940300f60eda3acc73714451d5e3cc8f9a8ce308bc87c80170ce1109615484248eab) (ReplayFast.packedGroup 6 0x44c32c80368ddf23a4a1a8e068cf341243cd8f3b0bc6028c29985e113f63714a1a93091b710426021841707fe0f549278025250e1104084807908bd198e200852c8bc701b429cc0a3017514ce03680a303cd053e014814e882b0f5422b8414884f055447d439987fe0f54012924f11fe4a1c1d98109084e19b41cc449b813639a481c4469a4da2b6222ad0bf2521105681b8ffe87333ec4430436b88022432128c4010731074e200942a8373205482c40d5808a165c114877d1dce060443e836b08aa14cc29c890504a24b5c0dc82b5056e0a8c0e9849b08d20a3406180d50862198c20a8e1483870ff404885870d7a070a2d8d4350d7a4422135c2410b0e182c2f185b11c5609ac8d38f3318f519d62cb839911ce1632316c58710b503c601680f0806b00d4414460780921bba2edc39511390c5e02383168bb30fec45141198232235226bc3f309ad069e31e81a68b272b0c48f458d84525252227c3ef10f5075e31981d6874f23fc8164317a7d6164a068c63701a1069e31a81a6860f103c18342e780920c5a006c3fd00190a3e0198865043614941738cc9199a22da110c3b50dcd075e31586310c5a112457e41cb8a0e1ea20bdc81d224203b20b0cf050e161aac260415f923a347a082c16102be04140bd81d7039636fc6dd934119f1075e0bd85d103ae153c11083ff07b2017c94394731bfe37842808439051e23c2110c03128e637fc6f0889b1bd9075e6df8dc11b7614040198439051e226c01b8dbd07fe0f6402f932682f717642c6803102f60884a398c85190237fc682804d03ae00dc2cb8047089e37b41ff83d50e920eca110c5d90b1a0e9c0bdc5d102f651cc1108dec8b1b17446df8c591b86370423e85010b1a33e4026802b03ae00dc02385db1b7a0ffc1ea8025249e0ecc21388868bb70ff42ed458d9b82370c2e883db02f64c7414d858d1b7917662ec803128e620da2ecc5d11b7e370c3038dc51b82161c23e8675122636f2082c1610bc234b469c8d3708fa14042ec8ceb0b1e34c421c81048bb300b448c458f9a6e34e42e883db02f64c7414d8d330b1b49f448a457b98e631dc45b8df889b721946fc41cb8a9e51cc6f093411a0905860af81610396136c2a79473074637822a7cdf721b6377226dcdbf1b760e8e019843907461fd4263c7970351072e0b081cb0175113e1dc89fb098d0e9e4918d008397100498e852103962194a398c851902381c8a793ca83974c74290840118b631646e182f7089e246a0b0c15f0bc234b469c81611a6210e401a83a30fd61fdc9488d33039619e467541cb9a7234c401a891682c334e469682410c1e05844fd8cea82c334e460d8c1f08020f6c98e852102c22ffc8a78d3f0d0e15ec0e58d3282c334e469d94471f8a34ca0aec54d2785041601a839307fa02440ef860f0a5205741d38105105223e43f5858d0b1e19dc2a785d9100e058426d49178c1e4a042a58828882b10541b1491387fe0f549438025008e0ec421389128bb719d448b92910bb62c42468c45111a114de29b84491f71247668d8fc51a41245e1fe929108a21ff233ac3fd01220e548a39290877f27ec6dd4221a9063c920afc4970bc2088448e83bf1246057a1dfcdc31bc2084c0d482e70f1a23dc2cb8ded1cde37fc56c8917227d057e48e8221124a057c86d80390ba231a410981df0c1e3a3433a8ddb009642741df9280924b08842e88cf905ee1f3e01c87ce923b3e0ca378923098f34147468cfe8443181c26382208c0f21cc48d80310c0e20de6418c7f116e381a303c873123600c486d8c6718c622dc6f144c79f7a51bc29084c70c0e381c48e8dec8c0f4f1c4e08dee898f370c6e28dbd0b0e181c948854d21ea1fe4604847b1e76131a110cfbd1f0651bc2908d0519f2341c67f8221106d057e1208213124a0ffc0af8d1924161e3447b838b1cde348c2448cf682bf084c12083fd21b6077c307916711ee0e2c68b848902be33d2492c213124a34641738d1c924b436c7468d14924700ac48c492182b64c7c0c7491f90864c04075491d8b0e08844e98b1322d5246e4328dc4923352244f249178912063a48ad2e321d9244e084845e8433183c2c382191d9d24462418509267d243e0168e8491170f6484e888b25012436247838a921722145d4490987fe0f547ff8049004a493c29a842708be241e15a855f1cd524169618ee11f19240e59a8a9104ca2cb21dfc3d9077d10be1ff909d2502017c1ec88ff077f150c01383c9085e142424185430c7209c49e9851b05460abc0e7913906be47820dec1811f1a0efc0de48d1970e10545c147cf87fe427494083d9250e1f3a449c50914e115ee2bd918b252120de02b869e8f4b33f46f187a51b75020e30580828ca733e40418d06819f2d5c06787290ca519762288505106d17862f08d351bee35dc05c8d011d1a37a44f381e513f627946df802f0b5e37746e784170a7620322f0c5e11206197444989030bc245eca37820f11a235cc678802f20d208bc6be48d1841e279c67e88d1045e341a468c60f0b0e4ba41138cf89127240c2f088930cbb35ec682917b13f61972449c9030bc245ec44988d1120a35d4a438cf09127054c8bd84451f7a3fec29089051aea33c46bc860f03ca224a482c20f1d1a279c67f490381721782468cddb1d1a35ca2f0cd391a5217846758e8d1a66))) (q (q (ReplayFast.packedGroup 6 0x2444098800104ae042c0518e03026651bc01b87551be104c60008257191e042c6f281310002095c0858e0307f645ec49080b91a1200bc57781dd044e371a0e1c153007e070c05c93dc84af175c0858257008609ac1b890f884d70bdc12b810b1e8a3ef42228153080651bc20e841f0a5e4cfc8be84c904d61b7414742f784ae042c0518133006e02e4a3782f684af042c3d682571bc2028c0858133006e126412b8dff1c0e1d548ae8ded11be370a24cc257021602e468242578216028c12b815302661eb401b80a303ca12646ef884107f62bbc0168f7d1b7512660f2804d005e4c1c84b87571c01095e08582570932340c67f8f4310021e844909148893302e4085425784ae187c4e283710ce1095e05c8cfd1a06028c6838525004a237c0ba818f072207bc12b8cf8821714e4000810b093200040858d3d1c12000401480a321b621546e380d51c1912667c18de48217042c29c42f799fe1d54681410b9f06042a0c6c48906c5042e0858025031a0cfc30f8037014605d417b8de11bbe21043aa8ddb07b24dfc53c86191bcd0bde30f8591080600dc17b8029035227dc4f4878d1bd648f46e642f78c3e100c2c891e5213a4a04a27855700521264807418d821634e419f810b0c3e009401b80a302ea34dc0c782f707b2063217bd37f14f2186469f418d85ee34da085c4030bce06340128037021631a46f18de11bbe22946e582411b7646541b0878d001639bc2ec410b831a009401b80290352403c3c68873093a14946428c811bfe3c8408594b8893b00e401b8e010eaa3c846f7813b26e6203c84e418d804a100c01b80a31a7634c469c85250b3a0f941ce848502ea34dc0c7818d05ef1d54699418d80720f6484e82f714ee39340c0818c88ab10641c5442f88060f921ebc3d702b11056201859106c6187c8f282fd251e14dc11b841529421d44a2044158b22100c30f91e505fa14441b192eb08821254363944087fb129c2e341a7a63a0f6c0d382bb0806187c2c8841b1009069e201861f213a069c37c43d78c3e164474783450b8d0efe201861f0b220bcc252823323350e9e33385150a890dc62c8840306c6187c25b809f23350bde84e83c925010bce40286f123310b4e14d83db07ae4272147c8050e1e113c1578ef28263054c47d41158182052408a87db05de04c4970863703123e7c1b883be850f2bb411c82c084d700fc03684031e8a11147de946f02a645ec20f841d20d6132475f852f20064cfc8be848523ce201481b84ef0e110696975841705ee06920a3c22703023df41f28147063d0696a3781a482a3054494b425783be298a120c59d1c7e09f4085400d808e415c00641d7852e09c20dfc45d27764eca0c1c0c1008e0bcc14991c70a6a060c24e81be838f188412b41c38a1217da0d3c4dd07c906962018043082e0f5447f924f112e19b482d9141251e14540a383a71c9a071a0afc3b50c0d00360069446820b166c2cc903b1f8d010635b868717560ed478740258806186a006c29b08820f6c98e803d0806427402f88ff060a39340ce81a50119001e0eb840307aa4bac0d388ff08821ed2000c0a3000e178404a81050ba2035405180070bc2025408280410ba200340008241005200940af81c305a60a3c6f741c39bc6376c4468de082bf011421740259bba00cc2bd400197ee2fec6838cfd000206a2006c00d263a3e0c29084da801b341c12088650a42057a003c007048201042e880a3001a08dc06a8597045e10ac8e880b919f200dc67d8211004a33f43b08d0304a241e40be913b1a0900960208bfd0ba2042467f84551a09003600380b9001a10e400380411a0e182c3298f7d0b5e04ec0a38cfb050e070a006c007008202e412083fd01222fe45fe8d0719fa182c9848cfb101a50d435e882b1cde2024316854b001a00dc467847f09524d2c1ea8cfe801b4c2401f81470182412c8658e8b2076012c3618772800f028c08285d101aa028c082804107fa02440068393000e00dc23f924b1a76161c3e687eb0c9e34e2003c181008a030495a828d0096001c69d8ceb1a5e2664a1a8f3d1a6500360518105008209ac01b800d19d634c460f8c1b263a0a6c29a858f04a240ea006c47f04821744014813f0136266c3c68e6f001a3c946448c8b1bc638046f78251082a0092135c0a3020a0604022804101824ad4146804b000e34ec6758d311a5e266498e880d1a66148434f8d38800f125c1fe809100523a2c3cd879f0f1e3cec3dd883d013602640a19335000e09ac2c38fce8943128420e842116fd12865db841f16f90efe811875c85ef190c82d42eb880216542cb887500d2074c9a2415f9ffe3ef498e83d502bd06ee02392b5044a4b5c91a805b0df6156c4318535206e13ec81d80c30ec9053e060814923860bbc6a6811525c2128410641318182052417787db05d60ae4159813081ab165c11480d5030243fc20092790ce9039620088e6808301041fe80a304824d040a785e08083039402085331a6217440518237037643ec0a380d50b1a08d62008594837701041df40e5808241243cd8f3b0a6634c405185e100da378c3d294350b5e372a020c5e30cb201b44fd82f70082431429d909321f608d420f80e51186218c0dd42f78ba2316c62c8dc302120bda32cc67920921e6c79d87a10bc6028c29985e10dde2b544f39491000e) (ReplayFast.packedGroup 6 0x383c206841b0a0e490c1158a86814f028c01a80050082003497e806b026601342ce84030216029c1fb814503ca18540a78527042a41443db8e7d0f0a1e0c11d817d1e764354103906126b21884a4b414f826618540f2810b000a00342ce8041014600d497e806b014e05140f7814f1b92141c0ba841f08422a9a0bac8eb083a2b220a7c0050c42071c4758dc1083a1404564414587ee01346878dbf005a149c10a86151fb239f43db87850f1205f411d8f3b0f5e1eec10382c30456373a053c04d080637a46de81e50c2a149c82882150f0a1e2479d87bb0ef6029c13488c50c42434a035c59d008620b41138f9503023f8c7be82450d5e04ac18e832b1ee607042ad88630a6a14f481b806b086210a421681b682670014020800d0b3a100c0858d011a0e33fc1fb80570c2a0fec67c81ef0a4e08540ef87b7047604cc310841f0842342c2838aa6826717f486a854b104d029601490a6813f4be46f4408b8226429c6f74041806a100c08583d50082003420b87771c0e051c0d2930920b623bca1883c71f3a52dc1c68dd31c1646ac1bf8f68808300d41ea840311fe0014085800d082e1ddc3368041112e3b7c82d81ef034a190c2cc85190a2a50c498a914107963ae437384dd09d24c24337838d013e27345dd80a5109a09aa020c03507aa00343bb8417080623fc05185350b3a4bf49f3822703023f8c21486af10f1003629c8005806a00f41ed859d25fa001430f9415001a0a7c1559057078607b40458c80801b100c30f91e5282a0a6c21483db263a5274a5186ab05a62012002c0b9021600d414d931d0cda00342ce8175000a37dc02080290a42100c2a08dc31c0e37b428a92ab0f2a1e344198e6f20c239cc705823b0c4217f2020cd39000b05d4085803505364c7433692fd001a11ec2ce84350a420f6c01e84031dbe150428c8515000a05140208029029e18143108eb91e1e06bc0ef92ab1ea61e543c6823b0ef61fdc10686030b0648840c3846d026506be6e294af1b91053e01485190c8618dc23d859d0806108c40290d509fe106c3c6910d251e4aac0a1814f1b71010601a931d0a421674085829b0cda00340ba85410a2a00140a2805707ee0f6c2018d3b1a5a185410a81df035e188402041af88060d3c2fe4145880636f46998def1c3e00c430a92551ea61e5411d88330bfa188405340059a6a37e46df80290c2a077c8ca907d0f2a162c41987bb0f661dec2da82c3000a07842c18687028905d601a829b263a19b497e800d0a6a05d469c8c85190237b401482410b5649b4a5c8dff000600da0bac10b006a0a6c98e866d25fa10a4006853504ae0f6c05181af01ba188475c842102ea0a9c15986350cfa325c1c78f0f039505d629a81810cda09042d5903b24da1bb41c692e302ea1aac357831f1fde05640da87c5145506be0c0859d0806479421186f1100a1c1c20d80f71dda191c3a6820b055606bc045425798f231d469a8de9048249b42d580291fde00dc0018df4814f37bc8308df2814b2eac5d085711561010675c8d3b008234fa01ac035014a33f4201810b04ae09dc0a38dbb005a077430f8577045e466c33383e518ca31a42ce81ef074e00649d885f90476029c6ef915109d2106c4e1899e84af00d412b8de084ef029429c4257821600d46f180a519fa100c12b8d310c2a07940a3839103de23b41424257814a00d467e8131809a04c2052c035017234c401a8403014a31941478dbb07ca187c2ce92ab0f1a095c86a8dda84af319463483d9213a09dc37c842d09ba393424c845e814b00d46f080b9006a378c30a810b1bba16740518d310052095c6dd8acd255641f47a983610f2a1e341ef823b001605f44198e6f041a081c05290610472379c17788471081095e01a8d310052378c30a810b1bba167412b87950f26202c75382c50c42379c28391af0d0e315c3a0803717ea24da162c035021637746f18d310052095c3c681810b3a100c86a8ddb00be0f6458382251b96050c1628a2d117a11d41af899284af31a404d81430482372a01ac403006a187c1f2847b05ee08bc2bb919b0a421acc1a68257287a0cd21a6c0350c3e0bdc2bb822f2336199c35985210172100c1f2847b0b3a042c00c834d08720fec19a83a1074e04ec3f885f901423a9c00984a309fe140415d83dd11c6217c681434d8f72340217bc0a301760bdc01a861f0b3a100c08580a306e212741d18d2d1a660d34479449d88060f942ce861f23ca0f6484e82770df210b426e8e4d08be513c24cc2a5056207b401c91e086e308a49f2828e85ef00d40858d35021631d4201828f0a9e36fa147c59d0c3e479412094ac806b00d414782f706e20fec682804d0ede370a1fdc403028d0dc6201810b1a0237e48ae8dbf028f16bc0a342f788060a3c1f280350b3a042c17b843906e207bc1c8887307421fcc419885f1a0e33e410a889520c218846854371844e3f8c7be812b0b5e0c7217bcd0113c637e2147c539006b02e401a426b9fce376201ac03504ae0e8c69c4257821637da01ac59d0806042c12b843904d6149432786150fe61fac3fa88330f661fdc3cb9359035234bc1478d2d07220854741803520c205f42a58d3f0a3e4a0431094a11a661c047a18d36851f307c120426b9a76044c9c142579a6a4c2c6fc4133a5de00da098cf9303ca42d2085c10b0262)) (q (ReplayFast.packedGroup 6 0x4554117831701430604050419b8f5a08fa0a6c237045e02840c0839904220c5a084c0b90795028618f8455062500fe05c83cb045e00fc05080b923a20f0c83a948903de09ac18b860f045e08dc2e893c7029a0e841fb8108829b0844545841f1501020e24b84e8805b00b429481e3198e28041d287f30fd6002c00487b31cda066a02ac417029a105c02a839905d60b14274943510623a9c8258435088211244478fb101ca0dc202ac41709d202e41e583c30c16138c18b8151010607742958399086a417c02a44e3a922105e01b80b9079609ac20b83c30432136a20bc4e9012602e41e5847f04d645cc1a192eb082e10d429084e3062e16bc1cc81410b61138e10a84e28a27228475744e9812a1782271c14f2955136e0a8839889af014c1d244d58cd20882254c41f08422e3a253d2c31d862b0c75c841f221d12965c3841d177d117622e84630c620a9434a44a38b22507c854449d8c3e44d224cc68716b91256307918c891b053c41744538a4a3abc30a88b4811b0fb4046443182b617b2206c6b3036d05962719226800300040b2403b800200ea204c00127590fee0008c4087ef000461d43e9800234a20b3c00102cd0f9e0008d7c87bf00046c143cb800233c21e1c0011ae50f060008d96877b00046cf43a7800235fa1d0c0011b110e660008d70872300046c843818002363a1b8c0011af10d3e0008d94869b00046cc4343800235d219ac0011b250cae0008d9a864300046c6431d8002361218bc0011add0bde0008d8685e700046c542f180023122175c001186d0ba60008c46858b000461a4015853200520b5d29327ee05ac324428f829e1e42142c01b0026039a13bc24b0b3a0fcc2288501082211f43fb880709ae13540ad86f30166180c02583c0836f086c0db426b800235ea063c6d9018d095e0008d80818f0fa41f380c7041e0ba2122c4510ffa3cba120cd01016e08fe0008d7683ef07dc1b1423d8e6a2e4a115c63b0b3e41e210ec59704523b943be81810cad07de1a581e109e507b631e848d03c2144c27941e1891a1aa41b141d38c46165c11692bc839733ac69982791a71063e2c3818e838f3ec44648646836f026c73491d8828b011c0a2949c836b1bf4a5041af843a04f4a1141a58b82108a0cccee71b75063e3049028830f12042ed4175805247a20afc60b1e91053e0ee802d0f0e1ec40cc4133808a235c030879882634bf4098813300f9051622083b080fb167403e41339cea062482d407d840e3db411c82f105de405202fc07d00bd04c697e859d07620ebc00b8edf112e081c7b6936d09290466863849109260304204861f0b224794022941f24d649b41a185c68123167430f91d1045e47948a8809082171dfc74740df86ae377206ac1df19f1028e1c990448123187c7478f012335017e3f091a080af100c30f8591008101360fb8ef11309010e33480de8083201437880f6807b11fc0a09360806b18c49c5400d8842141480e400595923b0c5e64003841e4c5c45d4001800200146488c8f0006003401e8d3d1c1200d468481e50a6e042411b8df107ee52a46e3802d15de10ac175818f1c0500d60008005006a00f60008005007a342402680291ece1e443c392491c1100f60858001000a37ec0068003191e324498e829b282a148429884351b8e382401481df2556399c3c68597001639bc0e98e030eb6176418b8dd6801b00040028003021637ec0518de5001a342402690410fea1e2c82880d51b8d000e000800500063822006c001000a003401ac0b91a79000e00080051c1a042c6fd8003006a00f4684804d0c2a07940208df107ee4c246eb880d0d7a1edc11d80571b8e3e441f4804280af185429390511cf64d62021c22702be2c2c20f8b268083010c7068c8f1bf60f541cc9309006e375c08c847f101a0c8201ec0b9000500d6001810b000200146fd8de5087202e442f8d08800700040028e0d1a7a000c0988d08800700040028e0d1a7a00346f28615021637ec6478c91007a4c741ed829b0d82375c01a8df10082000c1b184011c064b8c28088d08007015c1fb8001000a4c7414d866d086a14840148c8f1922042c6fd80a308f610a408a8037027e000c04d910d1c061e543c682510ef61fdc81b83bd1b8e11b40ef8582808319b42208fb0806b00040028c8f1922017c3659446801b042c0008005074637ea002c403006a001402085910c3e0244006874f1b863414640802d03ba013403589a11bd9029e81d92ea812301042c884030c3e4794002803501220034021874f219a07bc117857723a2466c8c090770a6201ac1da82f32942191c3a18747085210b4908409180821644201861f23ca001401a8bf9001a43340358cff045e15dc8c087491a061d5401b406b8b22100c021861f23ca0f5420b84230dee1d2420a4041814e381c0998035001a010405180050b3a4bf4053814500d60fdc1ca804d08f6100c0008091190631fc6e19489042a41443c287890f06200c3dd8e6f0fee43542c48e7324b248843028621047e08f4229826f1c1615441c0908a828b029c0208dec8267029c0028d0480d701ac97e40a7801a00d497e859d00820014201810b014604cc026806b03de029c6fc8def1b8a21ac1fb8113005a414457787890f06056c3dd8e6f0fee435473992f524b248843028621047638042a5844d04de) (ReplayFast.packedGroup 6 0x211c42485fb0b32448419440f381e6059a124c87711b109164cb88b8846f00bc84041c98cee0722111c6bf1cfd08762bc8770836f03743b8418f8cbe1b9a0bec5610bf505ae19585d102d60afc6698521043a0bda0b5c33506561fac3fb90ef11ee0d320b1c40507de17cc0f084fc82431014310824b2592058a02bcc510a623aec483855f0c723d6c157874902ed0136232861f00ae113c7479421009a433a06ac4050c3e16448f280d51f8e0edc130846481ab119400b824b23a63fc2054c40510ee1302051c62124e5026e3ef848f09da1b12047c53f15a101fe58b80228063314c107920b26f61e441f787ef0dc6171a011c03f0175007e682807f013633f40118d03003e34241ea8cff21de1fe43c783cb006202d467580a31a02023c36c841f2556172c67c409b8062007c68483cb016a33ac0518d01011e1b64014807f083e10745fe8bf921b64dec2438cf8811f0f2c03f841f083a008c681801f1a12101468588850dea1844441407f80fe008c681801f1a12026c68586f5011e197467f407f8136108403f409b8062007c68483cb080a188c05a842319d6143c0518d00811f00c400f8d090796101405a808f19d6188c05184230a1e3402047c0231a06007c6848d0b0dea34141e59405080a1a1c282807f0842506c47e407f803e342468586110046340c37a83cb080a242a018c01f1a12008c0478d068047007c68483cb016a33ac01480a31a02174c2c2802319fa00cc03f8d070c163d3c359803080ff0f2c00f8d09016a33ac051843d1a01008e00f8d09079602d467580a31a02120c20280230716341a011c01f1a120f2c05a8ceb014634045fe8bf90152008c88d813b081900c6241850926f5007e1e5859d0496007c68188470062187c23289850896093c0378ff10d8a00741168fea806316741e5801f1a060e7468080b519d600a412f809b0f263a9c3ca88330496211c6858d070d6e41541f0900a803f0f2c12580b519d6007c0be801d030233e403f81b3130a00c203fc3cb016a33ac00f818119f200747f88189002e05f401084cb17fa2fe406a8177006203ec152824b0b3a101430f8465130a1ef42fe81d31cba0e2486c8fdf27de12d42589001063601fa06ac01f079600747f881850312005c01084cb049610145fe8bf902d6035423289850f7a04a493686d3033619b49ec40d5879602d4675801f030233e40be80319a0e0d84682401f879602d467584cb049616741068feb00623fc44ca8101004e007c8e992fd08ca33f40c78d06803f056c10682e5079602d467584cb006e05dc24080fb008a011c67c8cfd03521e3473681211e3604f467d822d003e48646838435232500c62ce83cb0496083405a8ceb080a019403180ab00620bd4176836f19f61b144c286031076107c7798d07049234147ff80d480630f2c0328cff0b3a092c10680b519d600a4018802505de340467d8143013609dc3c64031879610141f283cb00ca33fc025859d049608347f580b519d61abc7f692c9045a33e4683803125e249520c7d30b1a0903568828cfc8147174424b83cb080a03540518d03031e342c44286f50a06341468594710a22231a06ac3a319f9028e1e5840517fa2fe40518d0b048a341c2ca80d5083e051206ac3cb080a028c68582451a0e16543088d0b0a0e2ff45fc81451a163414343841d0e96001435280d481470f2c12f802901361e343fb85d1092e025420280a30a1a341c682862317fe183c1ea8cff0a9a0eec22681d322de21d4528418f8146341c0c78cfd03521e4c75381d3113233ea0c7c0a31a0e188c1e584cb0ba210142808d051226183c67f8451094a1a149e540a3836e028a047c3cb016a33ac04780a31a01023e0478cfd079602d4675860b1a06161c2e88bfd17f2063c685850f1a0a270467c890919fe43bc3fc8f3b088a16b20c7c08f19fa0f2c30580b519d6340c2d185d1080a1c5437a88851a0a18944e0896d19f2088c484854d19fd023e1e580b519d600a4047860b1a060fe42c383930066028c51d8f4f1a021e543c686b3106620f43ee87cd225600dc23d8cf9046e342c35c818f239233ea11bc50f26f5028e68183f90b0e023c11b8cfd098e028a11bcd03005211f41fc8587011e174411b8803229a1fe4290804707660f5468290ef19fd08de1ca891319fd06de1e5825f011e00a40db809b0f2a1e344198e790a4208dc67f83a319fa0f546828fff0a8d08de35e8cfb079608dc9a5425f827601dc1ab42458b0e0f2c1228077027249d409d82e51efe33ea122c6b706ae06da11bc47f24ea00da111c3f90b0e023c2ef88391e76200c111847b09021da401b422f880a2212108d0050351078ea1983bf1d1d066e8f78464829b1014200850106e104261f982448123103c2ca406b816a00fe01f84030b220d8c035839d012101ae084806b0f5a0d3a084c06b02120dc2048c5950121042624b803f080616542c88363012308dc048406b80d600fa050d48904be2a1c1318a9e80d7164420183630c3e479405084cb08560b141e194a905fa02e418b806b082a08fc0f783cb03ba14041a186850e890286050819a807f00fc1d340a18a0210ac05c83cb005e08dc1cc88cf08fa473201fc42b021208bc05c814d007e188c11b80a1071a07bca448a7f07320dfc12b403f846e08bc2bb8521007e0534084831302fa)))) (q (q (q (ReplayFast.packedGroup 6 0x523a041c0b500450106011804100ba120c326405d80460174208824b0106187c1498a27130a1ef43624083804601740d487910fde02dc00f8e011d5e37fa02ec023016a34da020cdf50046010405a8d34808301046fc930b1bed0156454802280830254014803f003e438c29083d7007e007c01490e30a423a3c63a90bd1b7e08cc744403f816e008e02a808304d60154020803f07d201740638283083a00c496686e500460ee41cf83dd0112104c04780250172440c29083f5096e0e2a047c055008200fc1f4805d018e0a0c01183b9073e0f7420e80310dca0e3496686cd0112104c0b58573110a517c77484830cca023a063c05d00aa008c1dc8041007e0fa4063826b02120e9c0b5854d0c1a2e740f9855d24fa18bc34791de82130154020803f07d201742018591057606344fb80b9220614841fe40b9808200fc1f4883b07310176210805d08020fac020405d828e017408484190171042601183b908c61a1497188e1193102e602a802307720104311861f02d60e9c4428bc306e1017601183b900ba1a04342841910ee010202ec0410c464b342e1803f07d2107c01489f480ab01541e18f83028d015602e8055078602e40a340bb8a02042205cc041080616448f2802307724c741ed881305761c1c162814480ab017413583c300aa02e405d806d07b60904211814d074e008c2a68b8c8177008c020803f01760fa205cc0230772010401f83e924fa4c7405d4055808e008c1dc805524fa01e620e83b280ab008c02383b900aa0f6c14d80790996114497188f5170e15bc2b68aa523722e2203cc04100aa01e417882e929460f0203cc3db004615343078b9c80bb09ac01180410c3e188c03c838105e602e41c8854d0d0e141c21080410c3e0174311813f1795017601183b900ba158a03cc0410c3e008c01f83e900f20f6c05dc01f0b9e0e9a03cc0410c4651c4023861f00460ee486283b324fa170402086230c3e00fc1f48079077a0c743438213161101e601180410c4600fc1f4854d160a2e7c343821305ed008e1358041007e02ec03c80231f060f0a03cc14700f2010401185910c3e00fc1f4834307b24dfc4e189f7071a0e6412b837f0931008e01183c3010708fc12f80408047010403c80830045051e0118040810701040d380410c3e4c74298829b08820f6c15d94150b2214dc169851110261bf41fd4079874e020c03c824100da02e203cc34307fe1744020805500f200e444540b98ba20152041c041007e0d0ca2680410ba21f3c00f404187ce02e4041946f0686010405c80831f06007c97c826a822b086c3584083822a08fa020c115047e0fa405c804728de3e0c7de8f45088a054c8bd882d003e051c041841d083e104c0df917d0992400c1d3933f0a5e47940208805090a1d0c57e8708817302e4135417586be0fb42614157a3c600da05cc115047e0f0c0ab83e701720cd20abc3c3022a007c1f38eaf0fea1e5c7c983e90bc20e9c0ab8227068d051e04181c3074d04560a383c307ce09ac0ba801f022a0fa422984da828f04541f480b907ce09ac08a83e9003e0154201861526120e644068147062e149c246935882eb05d408ac11507ce086c9c183c2822b0f9c0f3849705364c7421a84490a42060c35b8507005241844188ea7022a12aa0c1c257263a14841ed8497058a0bac014834f04d650c41d3849b138210241ab8183062d0d3e1b8850106e211f4014829b089210d424b910d022b102408a8356869b141c192434991fe0f341e7944f0aae110a113c403044e009437f41578172007c0ab8347a2ba0c5a19ad30b07d1074607b8190818f143c31180c7084505d605c83e880bb017414d83c2811b197c34a405d886a01741ed80b907d205d41e1405d839e074402e80390119096612c8aac82d700fc1f4816b0779085e10b908e80ab02ec01f83a700aa0f9a195cfeb065e433a194c48523f23fcc7f24321886a06e218dcab9069106d694781b5202904be1b6812f02ed04c61258130833f0f440cf43138c2e3d3a0ebc41f24c6501491791bd0bca075c7ad4309854a0ac415a84e50b4d0bf620f8aa085df12a43a542ed8c460a0a15fc3b51d410a4e30f82838a1e1b640184277880a0d8a136c59700d1098e23892e310a50986791911a8413187c3ef824b061208b4654806f1fd600747f841678a1a107421087d90ca1024603c803b04c2230405b806b0122059c10483d50c7205120b3c01f04c63d6c11d827702ce00a41ab908f10ae37920b3c1e50996307469e8c191a62183c21c904117661fcc3fa8051009e1eec3c5826d200e0d5408887c702cd09de0f282cb006e11fc24b87631a7a34c4307843920822ecc3f987eb001600243dd87b31cda0494134826d023e0b94107837902763fbc1a3828305264a7c696426383ca00dc23f8065092e056c0b28263083e09dc3b18d31087241045d987eb001239b408f81d31fdd09de01b81e50ec634f469f85070d0e183c0024263a45e13ac7d54165883a0592130c26100d634ca130c261003e31bc63584cb01e60dac01b4261816e01e612f802306860f0c84e8457250218e420083d911fe01e47ae425f807e0e8c1f441dfa0da06a209fc3211d86129ca0d83df03be2b1a079c02b28121e443c3878d1cda04fc0f290071eb21d8c088810f00120144842835b0f8e03ca127c7010c42) (ReplayFast.packedGroup 6 0x35479181ef028e218c20e813f00f200dc99d84310ec5046e011931d008e0ecc1ea80b50292007a05ec023008e0ecc20f83d51f723ef405a804d263a007c202811b256602f208dc023008e0ecc20f83d51f723ef405a804d263a007c202812b017b008c0a48ad10cfe4dac2b194210c720a8c15780630236297c14680bd109e056c01b815d1a6634b44878d3c82bb00a484380d4829337b469c8e7f0052428a095c023008e0ecc20f841d07aa3ee405a804d263a007c33d8991054a0a7c1518f230ac604ac3b98078825705240de812b12f505260a4846f15822af455f85671bda38241118d3882932aec5628ac9158e159c095cded08a237fa082c46b1575039e6ff92f31c0503566fd85cf1bd10276014809d0f221e1c73f8deb037237a205dcff3004502866fb85091bfd027e0ae827880f3008c202807880fb11d42378ab480f307b481d404d810601e404f931d009a18848ed83d5014202ec073810502563ee400f8fbd004603545689421049601f4326412b8046041407380a100f201348ed83d50c42020c04f931d003e0124579884f01aa2b4433f8689023615842cc81aa81ab035469c41058176028403c804d23b60f5404f931d03de156c4fc886309f601245798105088e04ac0a3859b2075051e15581c68257008c0f7844723b6188420282770bfa17e4214824d0b4a071c10e41058046476c31084051e2e073c31d85990ee209dc25981b5238e0c6a073c02300f201348ed83d50c4210142b240d59ece1e343fb8dff25ea37b205dc02300f201348ed83d50c42020c04f931d003e101474784650b2217ac0cd86db041e11ec0a9824b0fbe17f43799421219e397406a804b291242dc6998d35017634da068c5011a690286011804d0c420284456819a8143008c04f8079009a476c1ea845d258619ec3108083263a007c2028fbd008e3ee42248edd2566264414f82a305420b740828277036a0304936849301ce03440948149025608e434e82cd1ba234348f980a1150a133c530413192f2051c4be404d8046027c202804d26021a5c1d782a1083e093a026c023013e04c40be804d0046101409883b51f7a28dc7dc417d804610141da8079013e01941ea91d706920aec90a4131804601e404f813102fa0f54a0291d7245e2c5c2f490891436095a0bec023026201e404f84052192107c0e181ad049e0d941b4817d1715073e0e785a482633ef424e8023013e020c98e825f07aa3ffc098425f803e382c69f8df325f2383a0bbc2b9056605da12ac1ef1da6523c5dc424f81ee1f7a0e3c29f03e24b9204fc09f00f3011c03c409f9f72008c86483d5080a0eac0dd809f0d16120c1568645076e02ac27a41bb804610143108701049e02b405784f909ee0fbc89085cc813f008c05a8023263a027c50d8e5b071a43241d581bb255a0c8c19980e70042433a0ddc02321921124220800f0046107c2d4835d0496071a04fc023219211249808405013e083c74782210376095420f81c284ab008c107821304363dbc71141bb9a7e008c2028449013e083c747822103764c040e182571a6a17bc2838254813f06ec98e90c907aa4c0421a801f013e34fc69c8d350d0e141c0f28aca813f007c04f8e0b014a37ca04fc3c7013e00dc015834c813f37dc04f81e50c321a1c6fc861f15b906ee98e83c721920eac224844103de097c0dd815884bf008c98e855b09f6218c4fc81ef21920f54007840527ba041432382772676073ca478285083e097c05785f5061d097e011942d016504be7f58022820f008c057810709d604bc10642578f52095c39687210e762dea12bc2570e521cd45f3425796ee1c6c5bc42418046474c059423f805234c20fbc023080a142424181f6830f34d49a88d308127024c0c3422781a2008a0bec59902f9021e043802283f30a9488a41e98e261aa436441e7857e06420eac87f03aa2ebc38f8baa83ab1c643958bac83871f543f481c30e6a1cb45b841c38fd22dcc39d8be083831f4c40c416980460a94158816914bd06fe015830d013906f60df81bd130215d44d541bf935e260c2b589ac837b159c2b7897e834f1f1418a831906162d120c1cddf1bba03e6280847d01f105ae2828df480cf2eb4033868e82c71acca2240f9805603e20afc53b03dd054e85580228147028c011414d9a5a34f469c8d31092a34ca0a3c46712f505160f28d38827f008c247827702da103c8b784fd02c6143489b8fd281a7497401140c7818e10e406940c7886a031c0119303087234d2069c435018e21546fb40c78a12512a05cc02300ca123c32a842104e2526c0ea40b78996125c47b808f8082020c02cc0590046174c2c280b7003e109c6448c811836086c8ad405980460e7c04485d30b42103c24185091ec601640fc823903fa02dc022801f03d223ec059928d02e2030c069852d223602e432f86d5070a023c312870d0ae6383c9858e0a8113008c284840f090601940308ce7162e02ac312929b09ea1c14145826080b3008c1cf85d30b3e042420784830a123d8c09f8181008a031c0de81c100b2018c0308088827f008c1cf88730ba6161405b801f146a00bc5768d3b204234e2063c181008a324c063410995523b5488d40c7873623ea05cc0230ba6161488d82c71ff61acc6eb8d2f1baa04ec019821b02bd023e0418d3d1a76086469c408993f2)) (q (ReplayFast.packedGroup 6 0x14242418823107e0b8c007817504fe097c0e380a311ee060447d81fd15da036c88d91191f621b540b98af715f611cc57a417391ee001402c890081470824016842504d605cc05182d9070e3d1c1b4929a82e70e34285848311c20b440b9819684d70e3416e8ec5032f3d1c13540a3805a071c1c687a7032e00b41c481f1038e028c0228fb50a2e0422051c38d0a161e9c57682390baa0b02016c02d05260e340518d3c8527082469a802d000a0a4c0ac8fef1a5e00dc698843300790a4e20f8d3d0137026c217402d805a34d20f8c2db107d00b617281f11a7634bc01b877d1a5a00146988209005a34e20f8cfef000a34bc01b8d3108fe10e42d841ef844a0604203406d80da07c20f5c06d03d500e603681ee803f00e400f424987de09220e8c71503a10a3602685a682830134184402d828200b213ac12b08d1069e13a811482130014084410787de041a090c153024101fe35981a6807f00fc03f41ed809a07b2024c049120d0a2e0268674850b07947684169855a05a2115c743112106260c4822a808712cc0214283813a1ab213cc0831a7109de0538a5a84e30124943426b809a3dc20ecc06303b1098e05385fc84c3013427941e1809a078212fc04d1ec5095604e8fde849f003c5f74135811604d2126c04d1ec9092e007804907a5091e002812b1969090e0d68a1b01a904be09783230355085669d82151a59090603294bd028d08be28d91388447003c02383d3052e2b6210fc597045a172210ec5970395082601f801e800f183c00341f3805e3d9c8f4878d0f221fdc3c3901e837b06f42174023845e008a0ebc1d70045073e1948022839709dc011409b8136008a0e3c5d3004506f6104802283770cac01141218242008a054c0a9004504ce0998022837322fc01141b58aa6008a0d9c8dd004506ae8678022834b06cc011419f8bfe008a03dc07b0045066e362802282fb4b240114171860e008a0b7cff1004505b652f802282bf1804011415d962e008a0a4d405004504e609c8022825b04b40114147a246008a098d22f004504ae62880228237339c01141159eb6008a082c86f004503569518022817b3dbc01140b5a306008a03bc077004502ce381802281631f7c01140af90e2008a056c0b3004502ae056802280c7018c011406180c2008a053c4110045027e1218022813b092c0114099848e008a045c16d004501f60b8802280f305bc01140718156008a032c0af0045015e0588022809b103c01140498816008a023c4050045003e0328022800f07948c78278800b008c01f801f000e013405a804707aa0eb41d4841d083e34e40a28d33001e34ec30a804903964bd469e8d37037634fc75c8687000a2b745de855b09f611d44d84049807e007c02685210ffe20043bd878b0b0601d423b84790941003e0118d33003e051469c8c1b183e14ec0af8d2d001e4f1c69e821f0d0a1192023c023016a00fc00f80070092306c60f804d00e2015c0329405245e155c0ce8079008e029c01381811dbd01e60118057245e019404c804880af008c05a803f003e001c0388d371a720134699805325ea200402b878b0c2a3a7c69d853b1a5901c601180b5007e007c0038d39028a012460d8c1f009a087ca188d3b1d7234fca34868708422e3c557850703de0b9c69a4057804602d401f801f000e34e40a28049009a14843ff88010ef61e2c2c180750d061a1c0868d3f0c4250c41314049804600fc00f8007016a01342908d3d1a7205143078057009234ca02bc023016a00fc00f8007008e0ec460d804d00ca48bc0cf92708093463c0e5400f933e19842a4813100fa041455b4007804600ac02685210052003c0248c5107aa50142a5851500ae322470381e51e8a029c9758df91dbe10d47b387950f221dec3c3857d0afe01d430784791c1a0c94003803680af013429d948900da057c0248029004601341ea922f280a01942028a810b76069413b84dd052e3fc402b4049812a013429080490a7652240a480291ece429c03887908093003c0458e06801f003c7c987910f0e00a402685212912027473f804900e3053c6de40498046168c02683d5280a155c82d92ea801f008c04e8049005200ac04a800f18a24a7403c946f060a001c9758df703460c846ff400f8046027402685350a7a01247c987910f0e1e343fb8795106600a40158095013e32146408ded00a64bd40388dff021a0f1c007903b0c8e122c03480c30b0a1d9428483e2813f008c7c987910f0e1e543bd88330b4600a40158095009a14842028615214e3ad47fa81e5263616d42c1823b0e5e01cc2c28df3009609dc0908181048102760268521022a00a470490a700f237c204cc76b08c901e601183d5245e00ac02685210c2a02643ca8eb5106608ec98d8f5b0b0a0a5c13b404d804602d4026931d003e3ef40238fb9076610d41ea841d00f2008c0a2802b03ca37b46fb8e090052014c7b3878d0f221e4c3fb87871d4e4bd45f580711bfe1134237916f22f200da03cc023008e0ecc20f841d07aa3ee405a804d263a007c05e81f30ab63c8c08d80791a6634f4307854d013e2f242368bc480f3008c98e801f1f7202f402383b307aa01342ad86270236218c4fc81ef086a3ef401580d500f2027409d8357072e0304031825480f34c7400f804d1f7a011c1d983d502363ee405e81f30ab6) (ReplayFast.packedGroup 6 0x382c287944b05da00dc70388730a5604843148e088077082401490e323d210dc21d81a90f221e1c3ca877b012a00b401980472616436c0f280a5200e148c0398111021e11d423b805100763fd475a804b0b020bbc1a98677258600443e4829d0eea206c3df88250d320a242aa85d10bba462417e8b4e80230044643403b8412029401d90db261600a48718521003e011c302860f016a02cc7088dfd1be6128c6e440b3841206a43c88787200e0434052803b21b600a4871852123d210d404a802d003e0bb46fd8dbf1bd21644a0f849d1d1e011411980b30da622cc32d827502b102d6104802921c647a421a8095000a383c7068df910e6143ca258120815734fc2878d34814710e41048067800e00a403340898412020c0ae8605008e001c01481a90f2a1e343c887bb0fee1e1c0258dff25ea37b408a8149047646f428e83c9011209a2025c1e51d6a3d6411d804b0159024e1fc81f2811b023453984cd14e9023626987e317050206003821b00cf47a400340538c3e02c2003c0670102014c69d808d1a7a34cc00280471a72053400385210b2e08a482388da80a700b469b80671a6600140c380811a7a019c69993311a5a161c2d1802d1a6e0fcc0298451012608dc01b8435008a512c8f18f1f02960304287861301dd02060338d33010234ec8fe8d38811b00b469b800500ce061c699408180ce34cc016861f0b2234dc1f9805302a60274696826320a2152c9d04067811a34f469c8081005a34dc02380a30c46221469f86f50d0e107c03340a39a72023469e860f028a020410e800f005a34dc02380a3015a026404f80ab1d76092c0a4842d08be1074152806d14ca2b2426880d103d22b7a055cd39028a307c00f8047043e52b469680392691028e10e82970496150c032808f8b2e4bb4106822d0369023669c81450102054c0de8d2d0f3a34ba040c00f1a7602040b7859d1a721854142854b0445020669e8d391a76161c007802d1a6e0e4c3fd8eaf042a1fac0c0935f11a600da016c081028a34e4047808d1a5a14a401680a309ae06f4048408d811e08d4046858d011e020469c8c1f005e007c11980ab1a7a4bcc04892a91a6902ae085842e811f020469c8145011a001469d808f1d5e144c30a852522ba125c22987f31a5a34bc3bd858308f211dc91a94650941028e47b8d3480ab05f402a408f8996023c69a408d81024e940164081810200a41b581df23d2031c0698df8811706a43c88787261638bc6f740818052438c29091e9016e007c21c8c791bee436c9858dbf026637e200fc0050102007c0af80b718c902260229488803f0a7c319869501ba020400f8089053e18fc154827f04fa022c1c386dd03561d9a045c0dd003e0224154827f04fa06ac8484089853e037431f863305521c3c789838f0ae6325200fc0dd0102143c1548509053e0ab41c786331e2609ec1408047192a074425e84b9003d02060448083010204ec0028c1b10a23192044c00518ea10e46324081800a505c14f82ad04f60a0400fc0eb01de20fc00f407f85c620fa03ccde30c16379203bce7f1bb50166481805904b22d6a02cc25b04ba2a7201ec41f083a15ca016c209005a04e4016803d0406039201ec02d02be123c045824d009a0bd40b6821d00b20b7c03b80d9015a004c08a8005039607fc7c6803c80b300b417a805903fe039202cc02d01160134056801302be123c126816d054605a408a80c1000a0f1c09f8f2301da523c148803d95da05d2016c20900b200b472e80051fde34d469780371a620b2c23f803d239a1acc35d835109fe34fc69d82350c4646d43b6402d800a01640ac8fef005a01e44bb8d35006e34c4165847f08724734507846f08f228446198a1880f30164002802d00f205647f78d351a5e00dc6988439007a283c070807e80f30e240f84059838e001424b84cb1a62165c047402d805a120c28481c704be016403c8061054a0ab415882b508b611640818171051a07b41f8945f0402198c04080270daa038c88d4059805a120c284825f038e02d402c80892236224c07185d500e20eda044c4830a12098404684ee80b300b428480590146207404484bf183623ea046c1c70906142413086a9085e1b641a540898a1220740e3848304c21aa412f859d0baa06dc1a5407980f200b4044808d1322446a044c02d090601340e3859d11ee01e4284825f000a082405182e50156022406580bb015a090411c81fd0906142412f81c70baa446c36a8fb1008a1a6a065cc25184630ac6168219185102ae12881c70b3a23dc2418509000a091423081b90e1a02aa03cc059005a120c284825f038e001410480a3053e0a8447b859d04a2175488d80790e1a1ba432f80ab8c4a15cc6ac8dd91ad2359c10c8d6480f3071c241850904be0a7c2ea911b11ee01e436a866308ae0a1c022829102f501e6241804d1f6623dc14f850904be001416b82e10d1a198c084843f08ae4894576823902e901660168509041201e441f862700b101e603c80ff0169016601681c70b3a23dc28481730412001405182e5053e0b5417188fb0196036c06b911b0d66065c0138071015602d4102844d041e48cc29080591aae35546a7860b0b6a3ca45f54197838e23dc2848201030207f44728aed032e07746964197951a11cc5414175897652245404173805a071c2ce802d0412))) (q (q (ReplayFast.packedGroup 6 0x5401b800302760824041802f007e025c023878d004e003c0aa803302260e4c9af8585011a08ec8478e068063082403c80270ef24c2c0448095003238240078047001a370a013c209005e000c09d8019010600fc04b803301161e346f687f725ea082200ac14b0005003604e859d02fa0232001c003013e0604011800d0106007c00280470412006447d804500aa02842878421011e01ec2978061004e0674098821b14761e443c387ef1d5e024c04c8015006203ac95f8843071a1ba40e880411c0900c6086920d1bd900561048047003e027c47d807b01260264006800300460154022818100c2009c0ce813114761e443f78eaf0f0e030c05f88d3010e02842878421011e2214315862f025a196c086803103e20b8c906801503ce390a049c0450302018401380c311a602a40568299012603aa03dc0a10842143c00f88fb0006008c0028047086a12e425681cb0baa0a9c159867b071e074410d807a8143000c011800d23e20282054c0450302234c01380ad02ee227a050c05502ba181404f8045003e23ec00181810046003404180470412006403084c322fa512c0138087043628ec06687950a4214943dd9235011a08ec04c826903b600541138c8520210156002820900aa12ea046c08d01590156041841f083a027c022801f11f6000c0c08023001a011c00c800f0256234c013808700aa02fc061819d049608bc84681ef0abe0d8c10d862f0c7606248f481b5086a3d540e784c90132284c37491b7044d000e04f818100460034041801f008e0064001800f025623ec02288d3004e021c061819d0262092c20e841f045e01541b1908d03de157c18f9373036a21447aa84350132196c0188226800700646f78209001a00bc00c80030f0a3f647034003813e00340118209005e00643c787ed0006482a04fc023001a082400c809f21e2438a04fc0290045024e0fc80a0811f00940584087856a0adc15182af013e021a03cc083007d00963de8ef1015d008e0418092801b0824041803f00f21c540418005008e082400c823f1bc63d9c3ca878d1066009401b8023001a37942c393850d66224c6ef88850a0a1bd44a9935e801b020c002823f04123d9c3c687f700f21c5404e859d038e377c97a8ddb034e37842c9841f0019008e3fb8019000a378c38a82090a1210846ef92f51bb6008c04e859d034d008e0028ddf0c2e1c546f280230b0e1bd44b6935e804b020c002823f041200646f18f670f2a20cc03c8489004a37949c882ce80f308240158083000a011c00c823f1bc6379c287808f0912063401284c50b0a01e49eb408f8106001411f801f006e023c47d8dde811f082400c80051bc63d9c3c887870f1a39b43ca87bb18ce318c02384811bc2079480386151eb209a4137810f0222012c004805106a61f2c0ad81250fca047c180838280c3006c009806127b220fc074408d86c60be47aa4089816a00ca040c37702d9006600c861f01ba188c04084210112120c0fb814104be3c8c05440898032108404080890d024b8c34280a881130064311808d0d2e187c02388850842082404080050976023c044898f014303ec41f408f8d2e38144c7883f1436033a046c0190c3e011c3118885041201ac0498081000a12ec01582a508c6165c0c681f90112039c6f540898842023417e87e314f5020600c86230c3e107c0a4941b026209c404080050b2e23dc10e81b3011e041ca24831f071a170c12b80891bcd024e01f8208811f006430f8179259608c2040c421003101ee8f48cc48033289c00c405d8a86023a018c0fd0c4d0066041801f0062006402e8509038e120c88d825f02fd01760028ddf006634da018c05d0062132c287838d008e00642cb9427031a07440c883750336008a02ec0310a1e00140238019092e37646f38e0b00d602ac3258037027a0ce42e58dc88063006402380050106082401f80311b9600a42cb85cb0e7e06346dd8521006e0a3c0d7403f800a001c698401980f61b7c36c8047000a00fc1c6801900ba00f408d849f015a2c3419f878080bb1b6496640198db2024c1f794270032171436c80930906381425b84b3091201ec104838d007e020c00f80050dbe12ec09590110ee615641e2855702c2017401c806d05420b7c32d405d80ba4844a5c40198126120c1f786d9071a001436f85c9284e020400c4093839616f4023853f213d020684f85b9010212bc0e540818dbe1b6424f909f0b7215cc04186d90dbe127c04086df0db21b343e18c31043a47e4244907881031b6470281cb00ca12142598a691c9a0b0203dc4af043901764de80650fcd010669f8de71c22024c6f94033812a00cc0168208806700cc700804100524d943204041808e01040198e0100ba00dc6e8813d11b6370419c8dfe80bb00a463e848900f606349bc937b1c06374436c8e05071a18441bf8248806700cc012805c806700a40198e0320d237fa020c4970066142401480b71c0202040208e0320d20282040c5090a1e381405b8e010c2e00a40198095008e06342c282090102058c7a740b78a1202dc701807b00b902de284850f1c0a184405b89eb1ba102de2108a26816b06a43ca88330052182c99c86b30b0e47a421a878d07264d7c0ab40b3a5ea37a201dc20903521e340148095005a0e4c00291e9086a10ec21b90e3007637dc6ff8c7f1906) (ReplayFast.packedGroup 6 0xf202cc01900ae1714036807d00661b3c00f85b9009a14fc24586e10c8e146438a8eb90115015e00c86e10e2a1a3c001822d00321b84036807d006601541518083003e001438a805700b210842db841f017209c41058327066201fc2f840598b9243749e984570495015ea44822d00da01f40198055054600642b180a100ae2b444228ad31516370c19b81931531015e036807d00660154151856300321b84367801f0b6e01a49a24033800a1c5433f862b0c6e19ec019803d0a8a4674642405580321c54788801900aa0cbc1a281350e2a0e1400f804d00fa01b402c822d015202ec040820d028e16140ec80710842015c2f8407180e202d404c405980aa007c026801d030a051c0fa80ac80ab01f40368715011e007404b80af0c4a024c01e805504020162049c04d0e2a024a05ac00300321c5446540af826e006204bc08f00321b3c370801f04da3a62047c01f00fa01b400c8715011e286c05486cf0dc208742cb848b0c8e3c44045803d012d02a600c87151e221c5450d804d007a02a438a8a1b0c4a15ca054c00300321c5421082210c5e012404fc0a11155023e04f808f00ab020c0728054813f000c047801f009a01f403680190e2a0fbc351818f01aa090c05d8fb300c607640568625013315740b28572811f165c00c86e10d9e007c026871500d2191c788808b001e023c049cf0d039a02b2047c0190e2a3c4400f807d007a05242ac80d48117000c00c86cf00fa01b438a80a12912022c787851f26d64bb2045c00301ca020c00c85c915ba216456f88450e420cf456489d502ce068a03ec0190e2a1a8489b945f1f3e000c33e80190e2a3c1477482a9020a004c00d86a100fa0d041a2808b006a02362bc80ee81171b842de80690c8d01f638a80191dd20abc78281050cfa0ac415482a1003a035203bc2111cfd01b601c820880af000c041800500321acc01f802905960c4c9d340198e2a015c01981ad071a006416c8a1b05fe082404f81ea80af082402b8083000a00640ed803f00523d9c3c8878700ee01b4104806f81060182036c0030412015c041801903b600fc01490c31bd1015e02380190e2a003c7618057004e069407b807d03ae070a013c885020a023a012c2af054201b200cc2090006006401380570e2a0094288841d0842137c0f0842f28be0162012c019004e015c38a81c3008e0094128946100de023c89b8105003a08c4312406f8e2a011c01280830c3e0f1c02a405784ae10840c84027804e015c20e80190116082438a838d25ae522202bc02700de00640ea40278e2a0da4023802700ae0e3203fc03f005a037a03ec41d09c204c2037c027083e108438a838d003201bc04c884a80df011c38a836900af023c0b7801d025d009e0138421004e015c00c841d03a9015e02b871509ce1ef2013c7151e1a0b6c00c807d00fe024c046871506ce015c05487310e361cb45f1806f004d02a603284791686096c5f0408d86ce015c38a841f013201bc046409981321c6c3968bac81332eac3908bae812701940498b91167e107c12d8bce812701940498b3d04b60bba049c7170e56024c17e881081271cac33987151e1a0b4416d807f057a0d9c02b8065071a0bec037808d169a2cec1398253038a2c6c1918b5501ee0d6496a84f10f7e1f5c5df408d8e2a139203fc06500fe269c4c589a504a61c5c395898713521c444d1407f86ce015c032871500fe26d439b8721136626e403784e480ff1cc438d872d136226344db871104a6262203ec71506ce006403f808a804f072c2ce808e80331c540238209108601f400c8a1b05ba07340f8940726e202b200cc715003201f40468093004d023677880af237d01f600c8093008e1c5403e87bd004d01f616e8f0c8033024c38a808d003201f4013c0a9004d01f603e871500ff01bc21780470e2a023a00cc7150412011c03f8019011e020c104859d013a0f1c057816f1cba0074103822d00a9006638a8093011a009c20f801880ff011c1508099280e02b400d801300fd023650d82dd119a02347868f1309ee06e4434401981260062054c41f0031027e0c0822501a900960128884804f027c013409380061c5421080470d2e3b24049409788b604c2049c511054202d40548097012502d6047859d083502ae0d2806f015902a6013841d01262e9c38e8ba88143082404180050c3218446e18e3b1ac64294720407f8562210c03f80ec813f181439281c08033027c5af801916c1027e04f8b910e522eba04fc71d0479025e39982650e4e2b92049c41d1ed62d7c38c8b60811f03dc0f0870c811b0b741c7408b8eb21f02044c0031429021e00180870e2a14446e88ddf0d7610e45b4947516c5021e283800302d501ee00194531ba1019e0018005126e0dfc6e780618872019a02ac003000a00b401f82cb006e37748d780df13b5012e002802d1bc901066a4872280670a9c159838e806300a401f4027804e070439a872917c900be56f8ac90e522222013c1c116ea1c6c5b940198e362d6200ac8a71aaa084c70d400d8436062a001c003029600dc0068005010608fc104803f0032378c7b387910f0e1e3473682cb000604ec0238de103ca18540258ff50362056c00481550f4604746e583e106063d3a006c209000604ec0238019004e003c0188083007e440c00a8e0d001a43c200ac0310032)) (q (ReplayFast.packedGroup 6 0x7c0148f670f221e1c3ca87b30f76379c31181e51fea099c3b1860f047600dc6f28115085e16442488129052e04641278dbb052a09d407a80f0801f001400780a503be3782007c00500060ee404a8ddd004206a49ca800e8017000c0058011012a028c6fc4011800a378a005c0050106001c6aa4001800208240058151007d002e0098029041200140058f670f22379c00080111b76053c0e988728023002c0028de10006004c0058005005208246ee8f670f221e1c6318c6700020bec0f290071eb204341648051238e00dc02f8762801f000c0598df48017000c104802924161e443f7800f0016004c014920b0f221e1c3ca877b0056000417d87fb03ca423c803860f002247a403983530592013c1c187e503924cf2007c01300060824014920b0f221fbc000800f1d5e331c8718521208237f46fc8dbf0c3a37ea007c003001741046fb4001841200040018013000a379c0378dfc8003000c1bc8209000a0054041803f059600a40078001002e37740df87950f66378400180051bba050c6f2802903ca4bcc10b81b1012208ec0058199032a0c440c14017810600fc0d487910fde4104004c013007500060098209010600fc00080610075000600180150412020c01f8029000a37740df878d0f221e4c73688070f0e3a9c6f08003000a37740a18c6318ce10bc23d85d100520dec1be81e5036201d4004804f00a21f443e5886d0f5600046ef80f30039000600981430ea603e4280846b060646cc26c81230001003e00b8083007e00a400280151ece1e5441987bb0f6600640a1801b1bc650d46f28de10c2a4be41618f4d1d6a376c6dd85850476003c08a8121017a1b5c1418127020206843f3401d878e00da00dc083007e077c00cc003010600fc0148f670f221fbc0028df91bba3abc6fb40178006001400a86230c42005c6fc8ddd1bf608646fb4017802a001440680171bc63794a1a88350f2e3d9c03c4017901a2fb40418006802b082400180051b96373c04181df1a5d004e0098023012a00540338208802b1c540098017003600541c68005010d00560018017003a1e4c75387910f0e1e543d980230412006438a8013008e0ed48388efb012a1acc35a8f87005204ec00a80f11b71005e00180171bed00860018005005a377200dc01b0c0a184410480130046025404d804a803b008c1048005012a3d9c0d4823e8037008c104801b115e4a8200dc01b002e370a00dc00300321c54009828b0dd9005e00180190e2a004c4338047041207941c683b50c323c04375865f0036005c20f803d16da2a8c2b48e551e2e07ec217800f0155006e00180130e2a006402383b520e23bec10480230056001404a86b3126e0dfc0168dd100f6373c86d847d210600546dc401780261c541048619071a079454e8b5b0006004c38a8019008e1bb41da820900721bac32f838d0c3e170c2108017102d0056001813b1fde01147ea4013802a48d400940158006005400980190e2a199c02d86e6802b004c00c881f002a004c11987150036011406480190b7e005c019803d003a00a413c401d8c32220200dc0130466005400b80190dc21c54348821d07de1724210841f102d005e104801f008e006438a867d1e0a3ba4013802511623f4200ac003002608cc00c87150da2187c21785911d1e007c8f3877f03c62084288819f0b65004e00b801500a6000c38a80050032517400982090072522400d834510e6274200dc019002a006c00180170026005400c871504aa02c435383310842063c2f84017802a027400b401b86760c9c12a4017803200540538715002e0dcc055801d0375005e00180190e2a012401a801f016a15e435086e70cd600841158013002a029c00d801700321cf40758e63010a018c056402180321c5419e836910b9006e3f38017868a0cc412a4013800a005400c842f008600bc00a8017006200642e286e10b220cbc1a08715070a007c009801b130a09dc03280030276020c00c871525c203ac0428693007a477c0d1401b885e04ec05380190e2a02ac96285f5022e4e24a0740138276006c00980ee802f000c017801900620d0409d801f002a1c5401a80b5037602c40108017011900be001801900620d0438a813b002a029c30f84d5005d00c60018015014e006438a804d0c3e010426a866b00610136001801f002a006438a8049006a02d412a80b1065a15e40184049837a0052020c003014e006438a861f044100ce0208aff16561ce45944031827600be9c481ba802b0824a44802f00320054036807d0066012401880550106001401f804d0dea371c6f281a90f221fbc6638e0880ab2b7c2e18a8e809b020c01f80051b82377c03b8eb71bd608ec02e81488063020c0184049805e00cc00187150c0a14440ae402f80da01f420f841d291200bc30c86111c1100be0178018802b000c0418005008e01f403680190e2a517405a862500921074110865f007a0cec0d6875f0abe00545688dc322ba084c6b0404980061c5405a8019006a01b4019804d0262012422f404d8e2a189404f40338006013405a8715000a0064a2e803500da01f40198055054618942af8057014252244398ad280af001400c871502924b34044803d067a0cdc062404d80da01f4019801f009a006438a86cf0dc2015c2e2853f0b72122c32385190a2a01640a4868f1702) (q (ReplayFast.packedGroup 2 0x2401f931100090006004800100f1000e041800700120004001400980160024035803e800300040064003800637da002c0051bc1001e0028003000e3542004c003000a003c0048ddc801f077c005800f0002001412380291bb63d9c3ca87bb0022056c08a823b04ce07946f04011800a37840098001000a) (ReplayFast.packedGroup 0 0x82404180010006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29992 : (runProg 6 (evenMask 217) (s29992,get4 s29992 0) p29992).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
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
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1075 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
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
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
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
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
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
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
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
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [24, 58] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [24, 58] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [24, 58] 0 1 (by decide))
  have Z5930 := (m.poolC false [45] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [58] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 45] [58] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6517 := (m.poolC false [29, 51] [24] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 51] [58] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6705 := (m.poolC false [53, 63] [24] 0 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h24 h36 h38 h44 h72 h74 h80 h85 h102 h104 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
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
  have good : Claims4 f s29992 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3651,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u85 Z1081 85),Z5112,(R u85 Z1081 85),(R u85 Z1081 85)⟩,⟨(R u104 (R u101 Z1986 101) 104),Z5974,(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨Z2857,(R (R Z7480 u16 16) u80 80),Z2857,Z2857⟩⟩,⟨⟨Z181,Z4112,Z181,Z181⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5317 u36 36),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u37 Z2291 37),(R (R (R Z6334 u16 16) u80 80) u116 116),(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u91 Z550 91),Z4496,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1503,(R Z5465 u36 36),Z1503,Z1503⟩,⟨(R u44 Z2436 44),(R (R Z6787 u16 16) u80 80),(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3245⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4947,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u24 Z1624 24),(R Z5760 u36 36),(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨(R Z2672 u36 36),(R (R Z7081 u16 16) u80 80),(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3341⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3784,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1114,Z5144,Z1114,Z1114⟩,⟨(R u104 (R u72 Z2057 72) 104),Z6046,(R u104 (R u72 Z2057 72) 104),(R u104 (R u72 Z2057 72) 104)⟩,⟨(R u104 Z2893 104),Z7554,(R u104 Z2893 104),(R u104 Z2893 104)⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),Z4232,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨(R u91 Z1379 91),Z5367,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2348,Z6377,Z2348,Z2348⟩,(R u121 Z3132 121)⟩,⟨⟨Z642,(R Z4560 u36 36),Z642,Z642⟩,⟨Z1527,Z5493,Z1527,Z1527⟩,⟨Z2541,Z6871,Z2541,Z2541⟩,Z3270⟩,⟨⟨Z910,Z5033,Z910,Z910⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5781 u36 36),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u101 (R u85 Z2746 85) 101),(R (R Z7293 u16 16) u80 80),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3830,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u24 Z1158 24),Z5174,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u74 Z2152 74),Z6136,(R u74 Z2152 74),(R u74 Z2152 74)⟩,⟨(R u121 Z2942 121),(R Z7792 u116 116),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4320,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u27 Z1396 27),Z5393,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2376 u102 102),Z6562,(R Z2376 u102 102),(R Z2376 u102 102)⟩,Z3181⟩,⟨⟨Z681,Z4632,Z681,Z681⟩,⟨Z1544,Z5573,Z1544,Z1544⟩,⟨(R Z2589 u116 116),Z6948,(R Z2589 u116 116),(R Z2589 u116 116)⟩,Z3290⟩,⟨⟨Z934,Z5067,Z934,Z934⟩,⟨Z1791,Z5820,Z1791,Z1791⟩,⟨Z2792,(R (R Z7406 u16 16) u80 80),Z2792,Z2792⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3879,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u24 Z1214 24),Z5193,(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨(R Z2220 u108 108),(R (R Z6308 u16 16) u80 80),(R Z2220 u108 108),(R Z2220 u108 108)⟩,(R u121 Z2974 121)⟩,⟨⟨(R u74 Z501 74),Z4416,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u91 Z1429 91),Z5415,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2414,(R Z6698 u116 116),Z2414,Z2414⟩,Z3202⟩,⟨⟨Z742,Z4696,Z742,Z742⟩,⟨(R u27 Z1572 27),(R Z5716 u36 36),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2644 u116 116),(R Z7031 u116 116),(R Z2644 u116 116),(R Z2644 u116 116)⟩,Z3308⟩,⟨⟨Z1004,(R Z5092 u36 36),Z1004,Z1004⟩,⟨(R u37 Z1885 37),Z5869,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2829,(R (R (R Z7449 u16 16) u80 80) u116 116),Z2829,Z2829⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3666,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z5116,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u101 Z1996 101),Z6005,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2861,(R (R (R Z7484 u16 16) u80 80) u116 116),Z2861,Z2861⟩⟩,⟨⟨(R u72 Z186 72),Z4140,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R Z1331 u10 10),Z5321,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R u101 Z2311 101),(R (R Z6338 u16 16) u80 80),(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u44 Z3072 44)⟩,⟨⟨(R u91 Z558 91),Z4512,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1509,(R Z5470 u36 36),Z1509,Z1509⟩,⟨(R u104 Z2463 104),(R (R Z6791 u16 16) u80 80),(R u104 Z2463 104),(R u104 Z2463 104)⟩,Z3257⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4963,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R Z1654 u88 88),(R Z5765 u36 36),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u37 Z2706 37),Z7119,(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3357⟩⟩,⟨⟨⟨Z35,Z3799,Z35,Z35⟩,⟨(R u85 Z1128 85),(R Z5151 u36 36),(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u121 Z2096 121),(R Z6086 u116 116),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 Z2929 57),(R Z7693 u116 116),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z324 u8 8),Z4264,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u91 Z1383 91),(R Z5376 u36 36),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2354 u38 38),Z6497,(R Z2354 u38 38),(R Z2354 u38 38)⟩,(R u121 Z3142 121)⟩,⟨⟨Z648,(R Z4576 u36 36),Z648,Z648⟩,⟨Z1531,Z5505,Z1531,Z1531⟩,⟨Z2557,(R (R Z6886 u16 16) u80 80),Z2557,Z2557⟩,Z3274⟩,⟨⟨Z918,Z5041,Z918,Z918⟩,⟨Z1752,(R Z5785 u36 36),Z1752,Z1752⟩,⟨Z2768,(R (R Z7301 u16 16) u80 80),Z2768,Z2768⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3854,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u85 Z1189 85),Z5179,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u74 Z2163 74),Z6164,(R u74 Z2163 74),(R u74 Z2163 74)⟩,⟨Z2946,(R Z7850 u116 116),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z450 65),Z4344,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u27 Z1400 27),Z5399,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R Z2381 u102 102),(R Z6585 u116 116),(R Z2381 u102 102),(R Z2381 u102 102)⟩,Z3187⟩,⟨⟨(R u74 Z703 74),Z4652,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1548,Z5606,Z1548,Z1548⟩,⟨(R Z2593 u116 116),Z6956,(R Z2593 u116 116),(R Z2593 u116 116)⟩,Z3294⟩,⟨⟨(R u27 Z954 27),Z5074,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1811,Z5843,Z1811,Z1811⟩,⟨(R Z2802 u102 102),(R (R Z7410 u16 16) u80 80),(R Z2802 u102 102),(R Z2802 u102 102)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3883,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u24 (R Z1224 u8 8) 24),Z5214,(R u24 (R Z1224 u8 8) 24),(R u24 (R Z1224 u8 8) 24)⟩,⟨(R u44 Z2226 44),(R (R Z6312 u16 16) u80 80),(R u44 Z2226 44),(R u44 Z2226 44)⟩,(R u121 Z2978 121)⟩,⟨⟨(R u74 Z507 74),(R Z4432 u36 36),(R u74 Z507 74),(R u74 Z507 74)⟩,⟨Z1470,Z5424,Z1470,Z1470⟩,⟨Z2420,Z6712,Z2420,Z2420⟩,Z3206⟩,⟨⟨Z761,Z4712,Z761,Z761⟩,⟨(R u91 Z1586 91),Z5736,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2649,Z7036,Z2649,Z2649⟩,Z3312⟩,⟨⟨Z1029,Z5098,Z1029,Z1029⟩,⟨(R u101 Z1896 101),Z5874,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2837,(R (R Z7455 u16 16) u80 80),Z2837,Z2837⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3746,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u24 Z1106 24),Z5130,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R u101 Z2000 101),Z6022,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u24 Z2868 24),(R (R Z7488 u16 16) u80 80),(R u24 Z2868 24),(R u24 Z2868 24)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z4164,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u74 Z1347 74),(R Z5330 u36 36),(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u101 Z2320 101),(R (R Z6344 u16 16) u80 80),(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R Z3100 u116 116)⟩,⟨⟨(R u44 Z585 44),Z4528,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1513,Z5475,Z1513,Z1513⟩,⟨(R (R Z2484 u80 80) u108 108),Z6805,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,Z3262⟩,⟨⟨Z898,(R Z5014 u36 36),Z898,Z898⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z5772 u36 36),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u101 Z2729 101),Z7136,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3814,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1138,(R Z5155 u36 36),Z1138,Z1138⟩,⟨(R u121 Z2109 121),Z6100,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2933 121),(R Z7737 u116 116),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u72 Z335 72),Z4284,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R u91 Z1388 91),(R Z5380 u36 36),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2359,Z6526,Z2359,Z2359⟩,Z3155⟩,⟨⟨(R Z665 u69 69),Z4592,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1536,(R Z5545 u36 36),Z1536,Z1536⟩,⟨Z2573,(R (R Z6936 u16 16) u80 80),Z2573,Z2573⟩,Z3278⟩,⟨⟨Z924,Z5051,Z924,Z924⟩,⟨(R Z1760 u102 102),Z5789,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R Z2777 u38 38),(R (R Z7305 u16 16) u80 80),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3861,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1199 u88 88),Z5183,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u44 Z2175 44),Z6237,(R u44 Z2175 44),(R u44 Z2175 44)⟩,(R u57 Z2950 57)⟩,⟨⟨(R u74 Z491 74),Z4360,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u91 Z1421 91),Z5403,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2392,Z6594,Z2392,Z2392⟩,Z3194⟩,⟨⟨(R u74 Z714 74),Z4668,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u27 Z1554 27),Z5661,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2616,Z6995,Z2616,Z2616⟩,Z3299⟩,⟨⟨(R u91 Z977 91),Z5082,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1815,Z5849,Z1815,Z1815⟩,⟨Z2806,(R (R Z7439 u16 16) u80 80),Z2806,Z2806⟩,Z3579⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3891,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1254,Z5230,Z1254,Z1254⟩,⟨(R u44 Z2233 44),(R (R Z6316 u16 16) u80 80),(R u44 Z2233 44),(R u44 Z2233 44)⟩,(R u121 Z2982 121)⟩,⟨⟨(R u74 Z511 74),Z4456,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R u85 Z1482 85),Z5443,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2427,(R (R Z6733 u16 16) u80 80),Z2427,Z2427⟩,Z3210⟩,⟨⟨Z770,Z4724,Z770,Z770⟩,⟨(R u91 Z1596 91),Z5747,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2656,(R (R Z7071 u16 16) u80 80),Z2656,Z2656⟩,Z3316⟩,⟨⟨(R (R Z1040 u88 88) u116 116),Z5103,(R (R Z1040 u88 88) u116 116),(R (R Z1040 u88 88) u116 116)⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u102 102),Z5954,(R (R u101 (R Z1904 u69 69) 101) u102 102),(R (R u101 (R Z1904 u69 69) 101) u102 102)⟩,⟨Z2842,(R (R Z7459 u16 16) u80 80),Z2842,Z2842⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3754,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u24 Z1110 24),Z5135,(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨(R u104 (R u72 Z2047 72) 104),(R (R Z6041 u16 16) u80 80),(R u104 (R u72 Z2047 72) 104),(R u104 (R u72 Z2047 72) 104)⟩,⟨(R u24 Z2877 24),Z7525,(R u24 Z2877 24),(R u24 Z2877 24)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z4184,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u74 Z1353 74),Z5348,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2336,Z6357,Z2336,Z2336⟩,Z3105⟩,⟨⟨Z618,Z4544,Z618,Z618⟩,⟨Z1519,Z5487,Z1519,Z1519⟩,⟨(R u121 Z2523 121),(R Z6844 u116 116),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3266⟩,⟨⟨Z906,Z5021,Z906,Z906⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5776 u36 36),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u101 Z2738 101),Z7166,(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3382⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3820,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R Z1147 u88 88),Z5163,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u44 Z2128 44),Z6114,(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨(R u121 Z2938 121),(R Z7763 u116 116),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u104 (R u72 Z392 72) 104),Z4300,(R u104 (R u72 Z392 72) 104),(R u104 (R u72 Z392 72) 104)⟩,⟨(R u91 Z1392 91),Z5387,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2367,(R Z6554 u116 116),Z2367,Z2367⟩,Z3173⟩,⟨⟨(R Z670 u69 69),Z4608,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1540,(R Z5550 u36 36),Z1540,Z1540⟩,⟨Z2585,(R (R (R Z6942 u16 16) u80 80) u116 116),Z2585,Z2585⟩,Z3282⟩,⟨⟨Z930,Z5056,Z930,Z930⟩,⟨Z1765,Z5799,Z1765,Z1765⟩,⟨Z2784,(R (R Z7400 u16 16) u80 80),Z2784,Z2784⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3873,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 Z1206 24),Z5189,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2209,(R (R Z6294 u16 16) u80 80),Z2209,Z2209⟩,(R u57 Z2954 57)⟩,⟨⟨(R u74 Z497 74),(R Z4384 u36 36),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u91 Z1425 91),Z5408,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2405,Z6666,Z2405,Z2405⟩,Z3198⟩,⟨⟨(R Z721 u80 80),Z4680,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u27 Z1564 27),(R Z5710 u36 36),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2636,Z7000,Z2636,Z2636⟩,Z3303⟩,⟨⟨Z985,Z5086,Z985,Z985⟩,⟨(R u104 Z1851 104),Z5853,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2817,(R (R Z7443 u16 16) u80 80),Z2817,Z2817⟩,Z3596⟩⟩,⟨⟨⟨(R u72 Z172 72),Z4092,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5273 u36 36),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u44 Z2242 44),(R (R Z6328 u16 16) u80 80),(R u44 Z2242 44),(R u44 Z2242 44)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R u91 Z541 91),Z4472,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1496,Z5460,Z1496,Z1496⟩,⟨Z2432,(R (R Z6779 u16 16) u80 80),Z2432,Z2432⟩,Z3233⟩,⟨⟨(R Z774 u80 80),Z4943,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1606,Z5751,Z1606,Z1606⟩,⟨Z2665,(R (R Z7077 u16 16) u80 80),Z2665,Z2665⟩,Z3322⟩,⟨⟨(R u85 Z1072 85),Z5108,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R u37 Z1972 37),(R (R Z5970 u16 16) u80 80),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2853,(R (R Z7476 u16 16) u80 80),Z2853,Z2853⟩,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3661,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u85 Z1083 85),Z5113,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R u104 (R u101 Z1987 101) 104),Z5986,(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,⟨Z2858,(R (R Z7481 u16 16) u80 80),Z2858,Z2858⟩⟩,⟨⟨Z182,Z4116,Z182,Z182⟩,⟨Z1307,Z5318,Z1307,Z1307⟩,⟨(R u101 Z2304 101),(R (R (R Z6335 u16 16) u80 80) u116 116),(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3052⟩,⟨⟨(R u91 Z554 91),Z4500,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1504,(R Z5466 u36 36),Z1504,Z1504⟩,⟨Z2438,(R (R Z6788 u16 16) u80 80),Z2438,Z2438⟩,Z3246⟩,⟨⟨(R u65 Z866 65),Z4948,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R Z1629 u16 16),(R Z5761 u36 36),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R Z2673 u36 36),Z7085,(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3786,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1115,Z5145,Z1115,Z1115⟩,⟨(R u104 (R Z2058 u102 102) 104),Z6058,(R u104 (R Z2058 u102 102) 104),(R u104 (R Z2058 u102 102) 104)⟩,⟨(R u104 Z2899 104),Z7565,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨Z300,Z4240,Z300,Z300⟩,⟨(R u91 Z1380 91),Z5369,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2350 u38 38),Z6390,(R Z2350 u38 38),(R Z2350 u38 38)⟩,(R u121 Z3136 121)⟩,⟨⟨Z643,(R Z4564 u36 36),Z643,Z643⟩,⟨Z1528,Z5497,Z1528,Z1528⟩,⟨Z2544,(R Z6874 u116 116),Z2544,Z2544⟩,Z3271⟩,⟨⟨Z911,Z5038,Z911,Z911⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5782 u36 36),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2753,(R (R Z7296 u16 16) u80 80),Z2753,Z2753⟩,Z3441⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3833,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u85 Z1186 85),Z5175,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z2160,(R Z6154 u116 116),Z2160,Z2160⟩,⟨(R u121 Z2943 121),(R Z7793 u116 116),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4324,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u27 Z1397 27),Z5394,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2377 u102 102),Z6564,(R Z2377 u102 102),(R Z2377 u102 102)⟩,Z3182⟩,⟨⟨Z691,Z4636,Z691,Z691⟩,⟨Z1545,Z5584,Z1545,Z1545⟩,⟨(R Z2590 u116 116),Z6949,(R Z2590 u116 116),(R Z2590 u116 116)⟩,Z3291⟩,⟨⟨Z935,Z5069,Z935,Z935⟩,⟨Z1797,Z5822,Z1797,Z1797⟩,⟨Z2794,(R (R (R Z7407 u16 16) u80 80) u116 116),Z2794,Z2794⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3880,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 Z1216 24),Z5202,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R Z2221 u108 108),(R (R Z6309 u16 16) u80 80),(R Z2221 u108 108),(R Z2221 u108 108)⟩,(R u121 Z2975 121)⟩,⟨⟨(R u74 Z503 74),Z4420,(R u74 Z503 74),(R u74 Z503 74)⟩,⟨(R u91 Z1430 91),Z5416,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2415,Z6702,Z2415,Z2415⟩,Z3203⟩,⟨⟨Z744,Z4700,Z744,Z744⟩,⟨(R u91 Z1580 91),Z5718,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2645 u116 116),(R Z7032 u116 116),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3309⟩,⟨⟨Z1005,Z5093,Z1005,Z1005⟩,⟨(R (R u37 Z1888 37) u38 38),Z5870,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2830,(R (R Z7450 u16 16) u80 80),Z2830,Z2830⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3668,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z5125,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u101 Z1997 101),(R Z6014 u116 116),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u24 Z2863 24),(R (R (R Z7485 u16 16) u80 80) u116 116),(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨Z187,Z4148,Z187,Z187⟩,⟨(R Z1332 u10 10),Z5323,(R Z1332 u10 10),(R Z1332 u10 10)⟩,⟨(R u101 Z2313 101),(R (R Z6340 u16 16) u80 80),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3074⟩,⟨⟨Z560,(R Z4516 u36 36),Z560,Z560⟩,⟨Z1510,(R Z5471 u36 36),Z1510,Z1510⟩,⟨Z2464,(R (R Z6792 u16 16) u80 80),Z2464,Z2464⟩,Z3258⟩,⟨⟨Z883,Z4972,Z883,Z883⟩,⟨(R Z1655 u80 80),(R Z5767 u36 36),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u37 Z2708 37),Z7131,(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3810,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u85 Z1129 85),(R Z5152 u36 36),(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u121 Z2100 121),Z6090,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2930 121),Z7694,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u72 Z331 72),Z4268,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u91 Z1384 91),(R Z5377 u36 36),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2355 u38 38),Z6509,(R Z2355 u38 38),(R Z2355 u38 38)⟩,(R u121 Z3143 121)⟩,⟨⟨Z654,(R Z4580 u36 36),Z654,Z654⟩,⟨Z1532,Z5507,Z1532,Z1532⟩,⟨Z2560,(R (R Z6917 u16 16) u80 80),Z2560,Z2560⟩,Z3275⟩,⟨⟨Z920,Z5042,Z920,Z920⟩,⟨Z1753,(R Z5786 u36 36),Z1753,Z1753⟩,⟨Z2771,(R (R Z7302 u16 16) u80 80),Z2771,Z2771⟩,Z3463⟩⟩,⟨⟨⟨Z88,Z3858,Z88,Z88⟩,⟨(R u85 Z1190 85),Z5180,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R Z2164 u108 108),(R (R Z6233 u16 16) u80 80),(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u57 Z2947 57),Z7852,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u74 Z486 74),Z4348,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u27 Z1401 27),Z5400,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2382,(R Z6586 u116 116),Z2382,Z2382⟩,Z3188⟩,⟨⟨(R u74 Z704 74),Z4656,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1551,(R Z5616 u36 36),Z1551,Z1551⟩,⟨Z2594,Z6982,Z2594,Z2594⟩,Z3295⟩,⟨⟨(R u91 Z967 91),Z5077,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1812,Z5844,Z1812,Z1812⟩,⟨(R Z2803 u102 102),(R (R Z7434 u16 16) u80 80),(R Z2803 u102 102),(R Z2803 u102 102)⟩,Z3574⟩⟩,⟨⟨⟨Z139,Z3884,Z139,Z139⟩,⟨(R u24 (R Z1225 u8 8) 24),Z5215,(R u24 (R Z1225 u8 8) 24),(R u24 (R Z1225 u8 8) 24)⟩,⟨(R u44 Z2227 44),(R (R Z6313 u16 16) u80 80),(R u44 Z2227 44),(R u44 Z2227 44)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u74 Z508 74),Z4444,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R Z1473 u21 21),Z5431,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2421,(R (R Z6716 u16 16) u80 80),Z2421,Z2421⟩,Z3207⟩,⟨⟨Z764,Z4716,Z764,Z764⟩,⟨(R u91 Z1590 91),Z5737,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2651,(R (R Z7053 u16 16) u80 80),Z2651,Z2651⟩,Z3313⟩,⟨⟨(R Z1036 u88 88),Z5099,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u101 Z1898 101),(R (R Z5894 u16 16) u80 80),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2839,(R (R Z7456 u16 16) u80 80),Z2839,Z2839⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3747,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u24 Z1107 24),Z5131,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u104 (R u72 Z2044 72) 104),Z6026,(R u104 (R u72 Z2044 72) 104),(R u104 (R u72 Z2044 72) 104)⟩,⟨Z2870,Z7512,Z2870,Z2870⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z4168,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u74 Z1350 74),Z5333,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u101 Z2322 101),(R (R Z6345 u16 16) u80 80),(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R Z3101 u108 108)⟩,⟨⟨(R u74 Z593 74),Z4532,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z1515,Z5478,Z1515,Z1515⟩,⟨(R u57 Z2490 57),(R Z6835 u116 116),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3263⟩,⟨⟨Z901,(R Z5017 u36 36),Z901,Z901⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5773 u36 36),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u101 Z2732 101),Z7144,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3376⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3816,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1139,(R Z5156 u36 36),Z1139,Z1139⟩,⟨Z2112,(R (R Z6109 u16 16) u80 80),Z2112,Z2112⟩,⟨(R u121 Z2934 121),(R Z7755 u116 116),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z352 u69 69),Z4288,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u91 Z1389 91),(R Z5381 u36 36),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2361,Z6534,Z2361,Z2361⟩,Z3158⟩,⟨⟨(R Z666 u69 69),Z4596,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1537,(R Z5546 u36 36),Z1537,Z1537⟩,⟨Z2574,(R (R Z6937 u16 16) u80 80),Z2574,Z2574⟩,Z3279⟩,⟨⟨Z925,Z5052,Z925,Z925⟩,⟨(R Z1761 u102 102),Z5793,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R Z2778 u38 38),(R (R Z7306 u16 16) u80 80),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3862,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u24 Z1202 24),Z5184,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u44 Z2179 44),Z6249,(R u44 Z2179 44),(R u44 Z2179 44)⟩,(R u57 Z2951 57)⟩,⟨⟨(R u74 Z492 74),Z4364,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u91 Z1422 91),Z5404,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2401,(R Z6657 u116 116),Z2401,Z2401⟩,Z3195⟩,⟨⟨(R u74 Z715 74),Z4671,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u27 Z1558 27),(R Z5671 u36 36),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2618,(R Z6997 u116 116),Z2618,Z2618⟩,Z3300⟩,⟨⟨(R u91 Z979 91),Z5083,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1817,Z5850,Z1817,Z1817⟩,⟨Z2811,(R (R (R Z7440 u16 16) u80 80) u116 116),Z2811,Z2811⟩,Z3589⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z4080,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5269 u36 36),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u44 Z2235 44),(R (R Z6325 u16 16) u80 80),(R u44 Z2235 44),(R u44 Z2235 44)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u27 Z518 27),Z4460,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1483,Z5452,Z1483,Z1483⟩,⟨Z2429,(R (R Z6764 u16 16) u80 80),Z2429,Z2429⟩,Z3211⟩,⟨⟨(R Z771 u80 80),Z4728,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u91 Z1597 91),Z5748,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2658,(R (R Z7072 u16 16) u80 80),Z2658,Z2658⟩,Z3317⟩,⟨⟨(R (R Z1041 u88 88) u116 116),Z5104,(R (R Z1041 u88 88) u116 116),(R (R Z1041 u88 88) u116 116)⟩,⟨(R u37 Z1969 37),Z5958,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2847,(R (R Z7460 u16 16) u80 80),Z2847,Z2847⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3756,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u24 Z1111 24),Z5136,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u104 Z2054 104),(R (R Z6042 u16 16) u80 80),(R u104 Z2054 104),(R u104 Z2054 104)⟩,⟨(R Z2880 u40 40),Z7528,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z4192,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1355,Z5357,Z1355,Z1355⟩,⟨Z2341,Z6362,Z2341,Z2341⟩,(R u57 Z3106 57)⟩,⟨⟨Z621,Z4548,Z621,Z621⟩,⟨Z1521,Z5490,Z1521,Z1521⟩,⟨(R u121 Z2525 121),Z6850,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3267⟩,⟨⟨Z907,Z5022,Z907,Z907⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5778 u36 36),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u101 Z2740 101),(R Z7169 u116 116),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3823,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1148,Z5165,Z1148,Z1148⟩,⟨(R u44 Z2131 44),Z6128,(R u44 Z2131 44),(R u44 Z2131 44)⟩,⟨(R u121 Z2939 121),(R Z7764 u116 116),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z4304,(R (R (R u72 Z400 72) u80 80) u88 88),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨(R u91 Z1393 91),Z5390,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2368,(R Z6556 u116 116),Z2368,Z2368⟩,Z3174⟩,⟨⟨Z671,Z4612,Z671,Z671⟩,⟨Z1541,Z5568,Z1541,Z1541⟩,⟨Z2586,(R (R Z6943 u16 16) u80 80),Z2586,Z2586⟩,Z3283⟩,⟨⟨Z931,Z5059,Z931,Z931⟩,⟨(R Z1786 u36 36),Z5805,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2786,(R (R Z7401 u16 16) u80 80),Z2786,Z2786⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3874,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 Z1208 24),Z5190,(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z2214,(R (R Z6296 u16 16) u80 80),Z2214,Z2214⟩,(R u57 Z2955 57)⟩,⟨⟨(R u74 Z498 74),Z4404,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u91 Z1426 91),Z5409,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2406,(R Z6674 u116 116),Z2406,Z2406⟩,Z3199⟩,⟨⟨Z724,Z4684,Z724,Z724⟩,⟨(R u27 Z1565 27),(R Z5713 u36 36),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2639,(R Z7023 u116 116),Z2639,Z2639⟩,Z3305⟩,⟨⟨Z989,Z5087,Z989,Z989⟩,⟨(R u104 Z1857 104),Z5854,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2821,(R (R Z7444 u16 16) u80 80),Z2821,Z2821⟩,Z3602⟩⟩,⟨⟨⟨(R u72 Z173 72),Z4096,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5276 u36 36),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2276,(R (R Z6329 u16 16) u80 80),Z2276,Z2276⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u91 Z544 91),(R Z4476 u36 36),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1500,Z5461,Z1500,Z1500⟩,⟨Z2433,(R (R Z6782 u16 16) u80 80),Z2433,Z2433⟩,Z3234⟩,⟨⟨(R Z775 u80 80),Z4944,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u24 Z1608 24),Z5752,(R u24 Z1608 24),(R u24 Z1608 24)⟩,⟨(R Z2668 u36 36),(R (R (R Z7078 u16 16) u80 80) u116 116),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3326⟩,⟨⟨(R u85 Z1073 85),Z5109,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u37 Z1973 37),(R (R Z5971 u16 16) u80 80),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2854,(R (R Z7477 u16 16) u80 80),Z2854,Z2854⟩,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3663,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5114,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u104 (R u101 Z1988 101) 104),Z5990,(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,⟨Z2859,(R (R Z7482 u16 16) u80 80),Z2859,Z2859⟩⟩,⟨⟨(R u72 Z184 72),Z4128,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z1329,Z5319,Z1329,Z1329⟩,⟨(R u101 Z2307 101),(R (R (R Z6336 u16 16) u80 80) u116 116),(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u44 Z3066 44)⟩,⟨⟨(R u91 Z555 91),Z4504,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1505,(R Z5468 u36 36),Z1505,Z1505⟩,⟨(R u44 Z2441 44),(R (R (R Z6789 u16 16) u80 80) u116 116),(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3247⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4957,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1636,(R Z5763 u36 36),Z1636,Z1636⟩,⟨Z2700,Z7093,Z2700,Z2700⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3789,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u85 Z1126 85),Z5146,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u57 Z2067 57),Z6062,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R (R Z2907 u88 88) u116 116),Z7688,(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨(R Z322 u8 8),Z4244,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u91 Z1381 91),(R Z5374 u36 36),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2351 u38 38),Z6394,(R Z2351 u38 38),(R Z2351 u38 38)⟩,(R u121 Z3137 121)⟩,⟨⟨Z644,(R Z4568 u36 36),Z644,Z644⟩,⟨Z1529,Z5503,Z1529,Z1529⟩,⟨Z2553,(R Z6880 u116 116),Z2553,Z2553⟩,Z3272⟩,⟨⟨Z913,Z5039,Z913,Z913⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5783 u36 36),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2764,(R (R Z7297 u16 16) u80 80),Z2764,Z2764⟩,Z3443⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3835,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u85 Z1187 85),Z5176,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u74 Z2161 74),Z6158,(R u74 Z2161 74),(R u74 Z2161 74)⟩,⟨(R u121 Z2944 121),Z7795,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z443 65),Z4328,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u27 Z1398 27),Z5397,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2379 u102 102),Z6568,(R Z2379 u102 102),(R Z2379 u102 102)⟩,Z3184⟩,⟨⟨(R (R Z694 u10 10) u16 16),Z4640,(R (R Z694 u10 10) u16 16),(R (R Z694 u10 10) u16 16)⟩,⟨Z1546,Z5587,Z1546,Z1546⟩,⟨(R Z2591 u116 116),Z6953,(R Z2591 u116 116),(R Z2591 u116 116)⟩,Z3292⟩,⟨⟨(R u27 Z941 27),Z5072,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1799,Z5828,Z1799,Z1799⟩,⟨Z2797,(R (R Z7408 u16 16) u80 80),Z2797,Z2797⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3881,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 Z1219 24),Z5204,(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z2222,(R (R Z6310 u16 16) u80 80),Z2222,Z2222⟩,(R u121 Z2976 121)⟩,⟨⟨(R u74 Z504 74),Z4424,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1447,Z5417,Z1447,Z1447⟩,⟨Z2416,Z6704,Z2416,Z2416⟩,Z3204⟩,⟨⟨(R Z745 u16 16),Z4704,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u91 Z1584 91),Z5734,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2646,(R Z7033 u116 116),Z2646,Z2646⟩,Z3310⟩,⟨⟨(R u24 Z1008 24),Z5095,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u101 Z1894 101),Z5871,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2833,(R (R Z7451 u16 16) u80 80),Z2833,Z2833⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3670,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z5127,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u101 Z1998 101),(R Z6016 u116 116),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2864,(R (R Z7486 u16 16) u80 80),Z2864,Z2864⟩⟩,⟨⟨Z191,(R Z4152 u36 36),Z191,Z191⟩,⟨Z1344,Z5324,Z1344,Z1344⟩,⟨(R u101 Z2316 101),(R (R Z6341 u16 16) u80 80),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3091⟩,⟨⟨Z565,Z4520,Z565,Z565⟩,⟨Z1511,(R Z5472 u36 36),Z1511,Z1511⟩,⟨(R u104 Z2469 104),Z6795,(R u104 Z2469 104),(R u104 Z2469 104)⟩,Z3259⟩,⟨⟨Z894,Z4976,Z894,Z894⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5769 u36 36),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u37 Z2712 37),(R Z7133 u116 116),(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3372⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3811,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u85 Z1130 85),(R Z5153 u36 36),(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u121 Z2102 121),Z6094,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2931 121),Z7695,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u72 Z332 72),Z4272,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u91 Z1385 91),(R Z5378 u36 36),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2356,(R Z6517 u116 116),Z2356,Z2356⟩,(R u121 Z3144 121)⟩,⟨⟨Z656,(R Z4584 u36 36),Z656,Z656⟩,⟨Z1533,(R Z5532 u36 36),Z1533,Z1533⟩,⟨Z2563,(R (R Z6932 u16 16) u80 80),Z2563,Z2563⟩,Z3276⟩,⟨⟨Z921,Z5043,Z921,Z921⟩,⟨Z1754,(R Z5787 u36 36),Z1754,Z1754⟩,⟨(R Z2774 u38 38),(R (R (R Z7303 u16 16) u80 80) u116 116),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3859,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1193,Z5181,Z1193,Z1193⟩,⟨Z2170,(R (R Z6234 u16 16) u80 80),Z2170,Z2170⟩,(R u57 Z2948 57)⟩,⟨⟨(R u74 Z488 74),Z4352,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u27 Z1403 27),Z5401,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2388,(R Z6587 u116 116),Z2388,Z2388⟩,Z3192⟩,⟨⟨Z705,Z4660,Z705,Z705⟩,⟨Z1552,Z5634,Z1552,Z1552⟩,⟨Z2600,Z6989,Z2600,Z2600⟩,Z3296⟩,⟨⟨(R u91 Z970 91),(R Z5078 u36 36),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1813,Z5847,Z1813,Z1813⟩,⟨(R Z2804 u102 102),(R (R Z7435 u16 16) u80 80),(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z3575⟩⟩,⟨⟨⟨Z141,Z3886,Z141,Z141⟩,⟨(R u24 (R Z1226 u8 8) 24),Z5220,(R u24 (R Z1226 u8 8) 24),(R u24 (R Z1226 u8 8) 24)⟩,⟨(R u44 Z2229 44),(R (R Z6314 u16 16) u80 80),(R u44 Z2229 44),(R u44 Z2229 44)⟩,(R u121 Z2980 121)⟩,⟨⟨(R u74 Z509 74),Z4448,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R u85 Z1475 85),Z5432,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2424,Z6725,Z2424,Z2424⟩,Z3208⟩,⟨⟨Z765,Z4719,Z765,Z765⟩,⟨(R u91 Z1591 91),Z5739,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2652,Z7057,Z2652,Z2652⟩,Z3314⟩,⟨⟨(R (R Z1037 u88 88) u116 116),Z5100,(R (R Z1037 u88 88) u116 116),(R (R Z1037 u88 88) u116 116)⟩,⟨(R u101 Z1899 101),Z5910,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2840,(R (R (R Z7457 u16 16) u80 80) u116 116),Z2840,Z2840⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3749,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u24 Z1108 24),Z5132,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u104 Z2045 104),Z6028,(R u104 Z2045 104),(R u104 Z2045 104)⟩,⟨(R u24 Z2872 24),Z7519,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨Z247,Z4176,Z247,Z247⟩,⟨Z1351,Z5334,Z1351,Z1351⟩,⟨Z2325,(R (R Z6346 u16 16) u80 80),Z2325,Z2325⟩,(R (R Z3102 u108 108) u116 116)⟩,⟨⟨(R u74 Z605 74),Z4536,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1516,Z5479,Z1516,Z1516⟩,⟨(R u121 Z2516 121),Z6839,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3264⟩,⟨⟨Z904,(R Z5018 u36 36),Z904,Z904⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5774 u36 36),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u101 Z2734 101),Z7158,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3378⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3817,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1140,Z5158,Z1140,Z1140⟩,⟨Z2117,(R (R Z6110 u16 16) u80 80),Z2117,Z2117⟩,⟨(R u121 Z2935 121),Z7756,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u104 (R u72 Z383 72) 104),Z4292,(R u104 (R u72 Z383 72) 104),(R u104 (R u72 Z383 72) 104)⟩,⟨(R u91 Z1390 91),Z5382,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2362,Z6536,Z2362,Z2362⟩,Z3160⟩,⟨⟨(R Z668 u69 69),Z4600,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1538,(R Z5547 u36 36),Z1538,Z1538⟩,⟨Z2577,(R (R Z6940 u16 16) u80 80),Z2577,Z2577⟩,Z3280⟩,⟨⟨Z927,Z5054,Z927,Z927⟩,⟨Z1762,Z5796,Z1762,Z1762⟩,⟨(R Z2779 u38 38),Z7309,(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3866,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u24 Z1203 24),Z5187,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2181,(R Z6278 u116 116),Z2181,Z2181⟩,(R u57 Z2952 57)⟩,⟨⟨(R u74 Z495 74),Z4368,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R u91 Z1423 91),Z5405,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2403,(R Z6658 u116 116),Z2403,Z2403⟩,Z3196⟩,⟨⟨(R u74 Z716 74),Z4672,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u27 Z1559 27),Z5689,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2620,Z6998,Z2620,Z2620⟩,Z3301⟩,⟨⟨(R u91 Z980 91),Z5084,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u104 Z1845 104),Z5851,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2813,(R (R Z7441 u16 16) u80 80),Z2813,Z2813⟩,Z3593⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),(R Z4084 u36 36),(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5270 u36 36),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u44 Z2236 44),(R (R Z6326 u16 16) u80 80),(R u44 Z2236 44),(R u44 Z2236 44)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u27 Z522 27),Z4464,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u85 Z1487 85),Z5455,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2430,Z6769,Z2430,Z2430⟩,Z3219⟩,⟨⟨(R Z772 u80 80),Z4732,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u91 Z1598 91),Z5749,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2660,(R (R Z7073 u16 16) u80 80),Z2660,Z2660⟩,Z3319⟩,⟨⟨(R u85 Z1069 85),Z5106,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R u37 Z1970 37),Z5965,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2850,(R (R Z7474 u16 16) u80 80),Z2850,Z2850⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3763,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1112,(R Z5138 u36 36),Z1112,Z1112⟩,⟨(R u104 (R u72 Z2055 72) 104),(R (R Z6043 u16 16) u80 80),(R u104 (R u72 Z2055 72) 104),(R u104 (R u72 Z2055 72) 104)⟩,⟨Z2887,Z7529,Z2887,Z2887⟩⟩,⟨⟨(R Z272 u38 38),Z4212,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u27 Z1377 27),(R Z5363 u36 36),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2342,Z6364,Z2342,Z2342⟩,(R u57 Z3112 57)⟩,⟨⟨Z639,Z4552,Z639,Z639⟩,⟨Z1524,Z5491,Z1524,Z1524⟩,⟨(R u121 Z2529 121),(R Z6852 u116 116),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3268⟩,⟨⟨Z908,Z5026,Z908,Z908⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5779 u36 36),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u101 (R u85 Z2742 85) 101),Z7171,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3824,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u24 Z1154 24),Z5171,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2148,Z6130,Z2148,Z2148⟩,⟨(R u121 Z2940 121),(R Z7765 u116 116),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z406,Z4308,Z406,Z406⟩,⟨Z1394,Z5391,Z1394,Z1394⟩,⟨Z2371,Z6558,Z2371,Z2371⟩,Z3178⟩,⟨⟨Z679,Z4616,Z679,Z679⟩,⟨Z1542,Z5569,Z1542,Z1542⟩,⟨Z2587,(R (R Z6944 u16 16) u80 80),Z2587,Z2587⟩,Z3284⟩,⟨⟨Z932,Z5065,Z932,Z932⟩,⟨(R Z1787 u36 36),Z5811,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2788,(R (R Z7402 u16 16) u80 80),Z2788,Z2788⟩,Z3551⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3875,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 Z1210 24),Z5191,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R Z2217 u108 108),(R (R Z6305 u16 16) u80 80),(R Z2217 u108 108),(R Z2217 u108 108)⟩,(R u57 Z2956 57)⟩,⟨⟨(R u74 Z499 74),Z4408,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u91 Z1427 91),Z5412,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2409,(R Z6690 u116 116),Z2409,Z2409⟩,Z3200⟩,⟨⟨Z737,Z4688,Z737,Z737⟩,⟨(R u27 Z1566 27),(R Z5714 u36 36),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2641 u116 116),Z7024,(R Z2641 u116 116),(R Z2641 u116 116)⟩,Z3306⟩,⟨⟨(R u24 Z1001 24),Z5088,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R (R Z1868 u108 108) u116 116),Z5857,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨Z2824,(R (R Z7447 u16 16) u80 80),Z2824,Z2824⟩,Z3603⟩⟩,⟨⟨⟨Z175,Z4104,Z175,Z175⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5303,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u37 Z2278 37),(R (R Z6332 u16 16) u80 80),(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u91 Z546 91),Z4488,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1501,Z5462,Z1501,Z1501⟩,⟨Z2434,(R (R Z6783 u16 16) u80 80),Z2434,Z2434⟩,Z3239⟩,⟨⟨Z830,Z4945,Z830,Z830⟩,⟨(R u24 Z1617 24),(R Z5754 u36 36),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R Z2670 u36 36),(R (R Z7079 u16 16) u80 80),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3327⟩,⟨⟨(R u85 Z1075 85),Z5110,(R u85 Z1075 85),(R u85 Z1075 85)⟩,⟨(R u37 Z1974 37),(R (R Z5972 u16 16) u80 80),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2855,(R (R Z7478 u16 16) u80 80),Z2855,Z2855⟩,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3665,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z5115,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u101 Z1995 101),Z5993,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2860,(R (R (R Z7483 u16 16) u80 80) u116 116),Z2860,Z2860⟩⟩,⟨⟨(R u72 Z185 72),Z4132,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R Z1330 u10 10),Z5320,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u101 Z2310 101),(R (R Z6337 u16 16) u80 80),(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u44 Z3069 44)⟩,⟨⟨(R u91 Z557 91),Z4508,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1507,(R Z5469 u36 36),Z1507,Z1507⟩,⟨(R u44 Z2447 44),(R (R Z6790 u16 16) u80 80),(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3251⟩,⟨⟨(R u65 Z872 65),Z4959,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5764 u36 36),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u37 Z2703 37),Z7094,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3353⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3793,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u85 Z1127 85),Z5147,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u121 Z2093 121),Z6066,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2915 57),Z7691,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R Z323 u8 8),Z4256,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u91 Z1382 91),(R Z5375 u36 36),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2353 u38 38),Z6494,(R Z2353 u38 38),(R Z2353 u38 38)⟩,(R u121 Z3138 121)⟩,⟨⟨Z647,(R Z4572 u36 36),Z647,Z647⟩,⟨Z1530,Z5504,Z1530,Z1530⟩,⟨Z2554,Z6882,Z2554,Z2554⟩,Z3273⟩,⟨⟨Z914,Z5040,Z914,Z914⟩,⟨(R Z1737 u38 38),(R Z5784 u36 36),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2766,(R (R Z7298 u16 16) u80 80),Z2766,Z2766⟩,Z3456⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3839,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u85 Z1188 85),Z5177,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u74 Z2162 74),Z6162,(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨(R u121 Z2945 121),(R Z7849 u116 116),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4332 u36 36),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u27 Z1399 27),Z5398,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2380 u102 102),Z6577,(R Z2380 u102 102),(R Z2380 u102 102)⟩,Z3186⟩,⟨⟨(R u74 Z702 74),Z4644,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1547,Z5596,Z1547,Z1547⟩,⟨Z2592,(R Z6955 u116 116),Z2592,Z2592⟩,Z3293⟩,⟨⟨(R u27 Z945 27),Z5073,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1801,Z5841,Z1801,Z1801⟩,⟨(R Z2800 u102 102),(R (R Z7409 u16 16) u80 80),(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3882,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u24 (R Z1222 u8 8) 24),Z5211,(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,⟨(R u44 Z2224 44),(R (R Z6311 u16 16) u80 80),(R u44 Z2224 44),(R u44 Z2224 44)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u74 Z506 74),Z4428,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R Z1469 u21 21),(R Z5421 u36 36),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2418,Z6705,Z2418,Z2418⟩,Z3205⟩,⟨⟨(R Z749 u16 16),Z4708,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u91 Z1585 91),Z5735,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2648,Z7035,Z2648,Z2648⟩,Z3311⟩,⟨⟨Z1018,Z5096,Z1018,Z1018⟩,⟨(R u101 Z1895 101),Z5872,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2834,(R (R Z7452 u16 16) u80 80),Z2834,Z2834⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3742,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1095,Z5129,Z1095,Z1095⟩,⟨(R u101 Z1999 101),Z6018,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u24 Z2866 24),(R (R Z7487 u16 16) u80 80),(R u24 Z2866 24),(R u24 Z2866 24)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z4156,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u74 Z1345 74),Z5326,(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R u101 Z2317 101),(R (R Z6342 u16 16) u80 80),(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R (R Z3099 u108 108) u116 116)⟩,⟨⟨(R u44 Z574 44),Z4524,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1512,Z5474,Z1512,Z1512⟩,⟨(R u104 Z2475 104),Z6800,(R u104 Z2475 104),(R u104 Z2475 104)⟩,Z3260⟩,⟨⟨Z896,(R Z5013 u36 36),Z896,Z896⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5771 u36 36),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u37 Z2714 37),Z7135,(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3373⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3813,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u85 Z1131 85),(R Z5154 u36 36),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u121 Z2106 121),Z6098,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2932 121),Z7696,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u72 Z334 72),(R Z4276 u36 36),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u91 Z1387 91),(R Z5379 u36 36),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2358,(R Z6518 u116 116),Z2358,Z2358⟩,(R u121 Z3150 121)⟩,⟨⟨Z660,(R Z4588 u36 36),Z660,Z660⟩,⟨Z1535,Z5535,Z1535,Z1535⟩,⟨Z2565,(R (R Z6935 u16 16) u80 80),Z2565,Z2565⟩,Z3277⟩,⟨⟨Z922,Z5047,Z922,Z922⟩,⟨(R Z1759 u102 102),(R Z5788 u36 36),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R Z2776 u38 38),(R (R Z7304 u16 16) u80 80),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3860,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1194,Z5182,Z1194,Z1194⟩,⟨(R u44 Z2171 44),(R (R Z6236 u16 16) u80 80),(R u44 Z2171 44),(R u44 Z2171 44)⟩,(R u57 Z2949 57)⟩,⟨⟨(R u74 Z489 74),Z4356,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u27 Z1404 27),Z5402,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2389,Z6590,Z2389,Z2389⟩,Z3193⟩,⟨⟨Z707,Z4664,Z707,Z707⟩,⟨Z1553,Z5649,Z1553,Z1553⟩,⟨Z2601,Z6992,Z2601,Z2601⟩,Z3297⟩,⟨⟨(R u91 Z971 91),Z5081,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1814,Z5848,Z1814,Z1814⟩,⟨(R Z2805 u102 102),(R (R Z7438 u16 16) u80 80),(R Z2805 u102 102),(R Z2805 u102 102)⟩,Z3577⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3887,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u24 (R Z1227 u8 8) 24),Z5221,(R u24 (R Z1227 u8 8) 24),(R u24 (R Z1227 u8 8) 24)⟩,⟨(R u44 Z2230 44),(R (R Z6315 u16 16) u80 80),(R u44 Z2230 44),(R u44 Z2230 44)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u74 Z510 74),Z4452,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R u85 Z1481 85),Z5441,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2426,Z6730,Z2426,Z2426⟩,Z3209⟩,⟨⟨Z768,Z4720,Z768,Z768⟩,⟨(R u91 Z1592 91),Z5743,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2654,(R (R Z7068 u16 16) u80 80),Z2654,Z2654⟩,Z3315⟩,⟨⟨(R (R Z1038 u88 88) u116 116),Z5101,(R (R Z1038 u88 88) u116 116),(R (R Z1038 u88 88) u116 116)⟩,⟨(R u101 Z1901 101),Z5930,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2841,(R (R Z7458 u16 16) u80 80),Z2841,Z2841⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3750,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u24 Z1109 24),Z5134,(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨(R u104 (R u72 Z2046 72) 104),Z6030,(R u104 (R u72 Z2046 72) 104),(R u104 (R u72 Z2046 72) 104)⟩,⟨(R u24 Z2874 24),Z7522,(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z4180,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u74 Z1352 74),Z5346,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2329,(R (R Z6348 u16 16) u80 80),Z2329,Z2329⟩,(R (R Z3103 u108 108) u116 116)⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4540,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1518,Z5481,Z1518,Z1518⟩,⟨(R u121 Z2519 121),Z6843,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3265⟩,⟨⟨Z905,(R Z5020 u36 36),Z905,Z905⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z5775 u36 36),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u101 (R u85 Z2736 85) 101),Z7165,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3818,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1141,Z5159,Z1141,Z1141⟩,⟨(R u44 Z2119 44),(R (R Z6112 u16 16) u80 80),(R u44 Z2119 44),(R u44 Z2119 44)⟩,⟨(R u121 Z2936 121),(R Z7759 u116 116),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u104 (R u72 Z386 72) 104),Z4296,(R u104 (R u72 Z386 72) 104),(R u104 (R u72 Z386 72) 104)⟩,⟨(R u91 Z1391 91),Z5383,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2365,Z6550,Z2365,Z2365⟩,Z3172⟩,⟨⟨(R Z669 u69 69),Z4604,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1539,(R Z5548 u36 36),Z1539,Z1539⟩,⟨Z2584,(R (R Z6941 u16 16) u80 80),Z2584,Z2584⟩,Z3281⟩,⟨⟨Z929,Z5055,Z929,Z929⟩,⟨(R Z1763 u102 102),Z5798,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2781,Z7351,Z2781,Z2781⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3868,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u24 Z1205 24),Z5188,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2207,(R (R Z6293 u16 16) u80 80),Z2207,Z2207⟩,(R u57 Z2953 57)⟩,⟨⟨(R u74 Z496 74),Z4380,(R u74 Z496 74),(R u74 Z496 74)⟩,⟨(R u91 Z1424 91),Z5407,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2404,(R Z6660 u116 116),Z2404,Z2404⟩,Z3197⟩,⟨⟨Z717,Z4676,Z717,Z717⟩,⟨(R u27 Z1560 27),(R Z5709 u36 36),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2632,Z6999,Z2632,Z2632⟩,Z3302⟩,⟨⟨(R u91 Z982 91),Z5085,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1848,Z5852,Z1848,Z1848⟩,⟨Z2815,(R (R Z7442 u16 16) u80 80),Z2815,Z2815⟩,Z3595⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z4088,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5271 u36 36),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u44 Z2239 44),(R (R Z6327 u16 16) u80 80),(R u44 Z2239 44),(R u44 Z2239 44)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u27 Z531 27),Z4468,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u85 Z1493 85),Z5457,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2431,(R Z6775 u116 116),Z2431,Z2431⟩,Z3232⟩,⟨⟨(R Z773 u80 80),Z4909,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1603,Z5750,Z1603,Z1603⟩,⟨Z2662,(R (R Z7076 u16 16) u80 80),Z2662,Z2662⟩,Z3321⟩,⟨⟨(R u85 Z1070 85),Z5107,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u37 Z1971 37),(R (R Z5969 u16 16) u80 80),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2852,(R (R (R Z7475 u16 16) u80 80) u116 116),Z2852,Z2852⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3780,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1113,Z5141,Z1113,Z1113⟩,⟨(R u104 (R u72 Z2056 72) 104),(R (R Z6044 u16 16) u80 80),(R u104 (R u72 Z2056 72) 104),(R u104 (R u72 Z2056 72) 104)⟩,⟨(R u104 Z2888 104),Z7536,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R u72 Z287 72),(R Z4216 u36 36),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u91 Z1378 91),Z5366,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2345,Z6365,Z2345,Z2345⟩,(R u57 Z3118 57)⟩,⟨⟨Z640,(R Z4556 u36 36),Z640,Z640⟩,⟨Z1525,Z5492,Z1525,Z1525⟩,⟨Z2537,(R Z6870 u116 116),Z2537,Z2537⟩,Z3269⟩,⟨⟨Z909,Z5029,Z909,Z909⟩,⟨Z1712,(R Z5780 u36 36),Z1712,Z1712⟩,⟨(R u101 (R u85 Z2745 85) 101),Z7172,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩,Z3388⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3829,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u24 Z1156 24),Z5172,(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨(R u74 Z2150 74),Z6134,(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨(R u121 Z2941 121),Z7767,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4312,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u27 Z1395 27),Z5392,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2374,Z6560,Z2374,Z2374⟩,Z3180⟩,⟨⟨Z680,Z4624,Z680,Z680⟩,⟨Z1543,Z5570,Z1543,Z1543⟩,⟨(R Z2588 u116 116),(R (R Z6945 u16 16) u80 80),(R Z2588 u116 116),(R Z2588 u116 116)⟩,Z3285⟩,⟨⟨Z933,Z5066,Z933,Z933⟩,⟨(R Z1788 u36 36),Z5819,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2790,(R (R Z7405 u16 16) u80 80),Z2790,Z2790⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3876,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 Z1212 24),Z5192,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R Z2219 u108 108),(R (R Z6306 u16 16) u80 80),(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R u121 Z2973 121)⟩,⟨⟨(R u74 Z500 74),Z4412,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R u91 Z1428 91),Z5414,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2411,(R Z6694 u116 116),Z2411,Z2411⟩,Z3201⟩,⟨⟨Z739,Z4692,Z739,Z739⟩,⟨(R u27 Z1571 27),(R Z5715 u36 36),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2642 u116 116),(R Z7027 u116 116),(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3307⟩,⟨⟨(R u24 Z1002 24),Z5090,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u37 Z1880 37),Z5863,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2827,(R (R Z7448 u16 16) u80 80),Z2827,Z2827⟩,Z3613⟩⟩,⟨⟨⟨Z176,Z4108,Z176,Z176⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5316,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u37 Z2285 37),(R (R (R Z6333 u16 16) u80 80) u116 116),(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u91 Z548 91),Z4492,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1502,Z5463,Z1502,Z1502⟩,⟨Z2435,(R (R Z6784 u16 16) u80 80),Z2435,Z2435⟩,Z3240⟩,⟨⟨(R u65 Z859 65),Z4946,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u24 Z1621 24),(R Z5757 u36 36),(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨(R Z2671 u36 36),(R (R Z7080 u16 16) u80 80),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3339⟩,⟨⟨(R u85 Z1077 85),Z5111,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R u104 (R u101 Z1985 101) 104),Z5973,(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,⟨Z2856,(R (R (R Z7479 u16 16) u80 80) u116 116),Z2856,Z2856⟩,Z3649⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29992 ok29992)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H4_R1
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
private def s34067 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3441009) (lf 57349) (lf 57349)) (node (lf 89464347826477860678582308) (lf 9298275998224501112872) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 141300197695665) (lf 96761587064880) (lf 141300197695665) (lf 141300197695665)) (node (lf 2056437) (lf 1071953475719954480) (lf 2056437) (lf 2056437))) (node (node (lf 1215997190170861574) (lf 123155906297886) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 4228243471) (lf 8265105214304626065460) (lf 4228243471) (lf 4228243471)) (node (lf 1108007568553951382) (lf 720650711733633032) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 141304224719037)) (node (node (lf 50031738707987) (lf 123159530176596) (lf 50031738707987) (lf 50031738707987)) (node (lf 9002857885867424759972) (lf 9371954913417183887446) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8657838113) (lf 846773490995822604) (lf 8657838113) (lf 8657838113)) (lf 3416479)) (node (node (lf 10625756967207516209176) (lf 6641602571436743295004) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 68723570810909) (lf 135801497583628) (lf 68723570810909) (lf 68723570810909)) (node (lf 132506789404841) (lf 7305757414586021543962) (lf 132506789404841) (lf 132506789404841)) (lf 3522875))) (node (node (node (lf 1335443) (lf 3211649) (lf 1335443) (lf 1335443)) (node (lf 128105521160329) (lf 9298023798844391161900) (lf 128105521160329) (lf 128105521160329)) (node (lf 11953940565910645915652) (lf 122057803939908) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 8121131061) (lf 999907975236206660) (lf 8121131061) (lf 8121131061))) (node (node (lf 10403111059) (lf 102266124582956) (lf 10403111059) (lf 10403111059)) (node (lf 1071961176664227982) (lf 9298167925027583557696) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1549304248956256280) (lf 999873890375729160) (lf 1549304248956256280) (lf 1549304248956256280)) (lf 140203773386943)) (node (node (lf 1946378253) (lf 136354743648356) (lf 1946378253) (lf 1946378253)) (node (lf 1368215) (lf 9150621013826612281444) (lf 1368215) (lf 1368215)) (node (lf 7047258181) (lf 130849266237452) (lf 7047258181) (lf 7047258181)) (lf 3211535)) (node (node (lf 303139) (lf 8412670146501176623132) (lf 303139) (lf 303139)) (node (lf 7084401006900703232156) (lf 140749501890572) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 8389435437) (lf 8191093047033168429088) (lf 8389435437) (lf 8389435437)) (lf 3342661))) (node (node (node (lf 4764803079) (lf 1135039055815114819) (lf 4764803079) (lf 4764803079)) (node (lf 3288702989) (lf 9298167914032467279916) (lf 3288702989) (lf 3288702989)) (node (lf 15638012041) (lf 1153057307581481030) (lf 15638012041) (lf 15638012041)) (lf 2040055)) (node (node (lf 954862087519273106) (lf 125356003328046) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 11216124835161333661736) (lf 1080981571735781462) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 1567305452923551772) (lf 891790796242665484) (lf 1567305452923551772) (lf 1567305452923551772)) (lf 70927023611969)) (node (node (lf 52231030448159) (lf 8855193843688383250456) (lf 52231030448159) (lf 52231030448159)) (node (lf 12416524441) (lf 806229004821676040) (lf 12416524441) (lf 12416524441)) (node (lf 61029942616135) (lf 6493974567954688507918) (lf 61029942616135) (lf 61029942616135)) (lf 3277089)) (node (node (lf 99517413499043) (lf 1035937876062027806) (lf 99517413499043) (lf 99517413499043)) (node (lf 12953575599) (lf 1153019920428040206) (lf 12953575599) (lf 12953575599)) (node (lf 132507192058031) (lf 1071944679626932256) (lf 132507192058031) (lf 132507192058031)) (lf 3195229))) (node (node (node (lf 9740061028098481635332) (lf 95667980976156) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 3020201997) (lf 1135017068938100782) (lf 3020201997) (lf 3020201997)) (node (lf 14430150867) (lf 1044909887320064008) (lf 14430150867) (lf 14430150867)) (lf 8523849851)) (node (node (lf 1253401) (lf 117660629778496) (lf 1253401) (lf 1253401)) (node (lf 434227) (lf 1135039060915486832) (lf 434227) (lf 434227)) (node (lf 140202833862815) (lf 792721498568917004) (lf 140202833862815) (lf 140202833862815)) (lf 141304358969585)) (node (node (lf 122606218076303) (lf 9371900836136794882072) (lf 122606218076303) (lf 122606218076303)) (node (lf 35738222026805) (lf 1044933528968298504) (lf 35738222026805) (lf 35738222026805)) (node (lf 62129454243941) (lf 9445777878926756741134) (lf 62129454243941) (lf 62129454243941)) (lf 3440943)) (node (node (lf 11745419427) (lf 9150539916047970631720) (lf 11745419427) (lf 11745419427)) (node (lf 96718788228421268288241712) (lf 1044933530578911264) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7584161841) (lf 9445525689442251440164) (lf 7584161841) (lf 7584161841)) (lf 3211625)))) (node (node (node (node (lf 155655) (lf 3424627) (lf 155655) (lf 155655)) (node (lf 97318121824393) (lf 8412499018511429255212) (lf 97318121824393) (lf 97318121824393)) (node (lf 9445602264933595545776) (lf 891811144321777712) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 2056439) (lf 9445624775231123537968) (lf 2056439) (lf 2056439))) (node (node (lf 9961593105864873598982) (lf 95668786282536) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 97318524477583) (lf 8265006138411358617658) (lf 97318524477583) (lf 97318524477583)) (node (lf 6510272597) (lf 9445471630853560107016) (lf 6510272597) (lf 6510272597)) (lf 140754468896956)) (node (node (lf 10404369013426366930962) (lf 123159664394326) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 93696104730989123072213014) (lf 9150612004428334268512) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 17248821409) (lf 1044931877552914444) (lf 17248821409) (lf 17248821409)) (lf 3211529)) (node (node (lf 123705863954585) (lf 8855211860285916020764) (lf 123705863954585) (lf 123705863954585)) (node (lf 106115557187741) (lf 16576446476) (lf 106115557187741) (lf 106115557187741)) (node (lf 136905372803273) (lf 999883785980379162) (lf 136905372803273) (lf 136905372803273)) (lf 3309885))) (node (node (node (lf 2483101701) (lf 10469531676) (lf 2483101701) (lf 2483101701)) (node (lf 8560118005452542083208) (lf 1035937877001551916) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 12027736546106338197510) (lf 127551335628868) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16980582645) (lf 1044957166320730180) (lf 16980582645) (lf 16980582645))) (node (node (lf 12147990675) (lf 117659287601196) (lf 12147990675) (lf 12147990675)) (node (lf 35737416622121) (lf 9150666030031676768320) (lf 35737416622121) (lf 35737416622121)) (node (lf 745499) (lf 8191246156226359771144) (lf 745499) (lf 745499)) (lf 9445881518900173848766)) (node (node (lf 4093911069) (lf 136355548954736) (lf 4093911069) (lf 4093911069)) (node (lf 4362543157) (lf 9372063007504822370404) (lf 4362543157) (lf 4362543157)) (node (lf 7852564517) (lf 1071965570347876364) (lf 7852564517) (lf 7852564517)) (lf 3326223)) (node (node (lf 15235063971) (lf 9150593952646429409308) (lf 15235063971) (lf 15235063971)) (node (lf 9298023808193998979228) (lf 1112477078420455438) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 200119438573612) (lf 792721499911225376) (lf 200119438573612) (lf 200119438573612)) (lf 3260743))) (node (node (node (lf 10134560903) (lf 85772107743256) (lf 10134560903) (lf 10134560903)) (node (lf 368677) (lf 9150611975841031946284) (lf 368677) (lf 368677)) (node (lf 181425459019842) (lf 1071984266676387944) (lf 181425459019842) (lf 181425459019842)) (lf 2039929)) (node (node (lf 2080579607) (lf 139649654702126) (lf 2080579607) (lf 2080579607)) (node (lf 132503030849705) (lf 1035951073020133472) (lf 132503030849705) (lf 132503030849705)) (node (lf 1826911) (lf 1152999578522468364) (lf 1826911) (lf 1826911)) (lf 70926889525345)) (node (node (lf 88521357615255) (lf 9150359763266782461976) (lf 88521357615255) (lf 88521357615255)) (node (lf 1531963) (lf 806241099449761800) (lf 1531963) (lf 1531963)) (node (lf 128108608643271) (lf 6936768483318561112078) (lf 128108608643271) (lf 128108608643271)) (lf 3195173)) (node (node (lf 8412526040113757855906) (lf 9150359772062875484200) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12819325087) (lf 1112497969947000858) (lf 12819325087) (lf 12819325087)) (node (lf 131957436235950) (lf 8781541979780278698016) (lf 131957436235950) (lf 131957436235950)) (lf 3342685))) (node (node (node (lf 110512261111941) (lf 117658213859356) (lf 110512261111941) (lf 110512261111941)) (node (lf 12617908397) (lf 8486529190285791756334) (lf 12617908397) (lf 12617908397)) (node (lf 696403) (lf 6493893499862860808200) (lf 696403) (lf 696403)) (lf 16980598971)) (node (node (lf 3825410057) (lf 136352327729216) (lf 3825410057) (lf 3825410057)) (node (lf 1482931) (lf 1144052857240010876) (lf 1482931) (lf 1482931)) (node (lf 139653010940062) (lf 999887084514967564) (lf 139653010940062) (lf 139653010940062)) (lf 141304224751809)) (node (node (lf 7010483411371519295630) (lf 9371909843336049639448) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 33539064504365) (lf 1153057303420731400) (lf 33539064504365) (lf 33539064504365)) (node (lf 62129454243881) (lf 8560009910810986151962) (lf 62129454243881) (lf 62129454243881)) (lf 3309873)) (node (node (lf 15503515783) (lf 8855446054063609479208) (lf 15503515783) (lf 15503515783)) (node (lf 106115691421873) (lf 806241101328810020) (lf 106115691421873) (lf 106115691421873)) (node (lf 16175194345) (lf 1044925280483311652) (lf 16175194345) (lf 16175194345)) (lf 3244397)))) (node (node (node (node (lf 548883) (lf 3449251) (lf 548883) (lf 548883)) (node (lf 97318121808009) (lf 8264952087519248678956) (lf 97318121808009) (lf 97318121808009)) (node (lf 9445602263833815416992) (lf 1071955129416925232) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 2056419) (lf 8781695110963702595632) (lf 2056419) (lf 2056419))) (node (node (lf 11678236815) (lf 116559507521576) (lf 11678236815) (lf 11678236815)) (node (lf 131403519221903) (lf 9298167921729048674362) (lf 131403519221903) (lf 131403519221903)) (node (lf 6510272537) (lf 8560081958509419560968) (lf 6510272537) (lf 6510272537)) (lf 115457138711704186634747966)) (node (node (lf 102265185861787) (lf 139652339056726) (lf 102265185861787) (lf 102265185861787)) (node (lf 1515671) (lf 9298194964217533874272) (lf 1515671) (lf 1515671)) (node (lf 15504023779) (lf 891816085010481164) (lf 15504023779) (lf 15504023779)) (lf 3326217)) (node (node (lf 123708011454617) (lf 900818891990007836) (lf 123708011454617) (lf 123708011454617)) (node (lf 106115557138605) (lf 122053777408012) (lf 106115557138605) (lf 106115557138605)) (node (lf 9150666052579048063176) (lf 8560181047596826542106) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3440961))) (node (node (node (lf 4630814725) (lf 16643981379) (lf 4630814725) (lf 4630814725)) (node (lf 1342104577880981538) (lf 8265105209906579554348) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 127008023044231) (lf 140749501890628) (lf 127008023044231) (lf 127008023044231)) (node (lf 16980549861) (lf 1153049056546455620) (lf 16980549861) (lf 16980549861))) (node (node (lf 14295474329) (lf 131952938975276) (lf 14295474329) (lf 14295474329)) (node (lf 62125695672361) (lf 9372062987713613070400) (lf 62125695672361) (lf 62125695672361)) (node (lf 8389402715) (lf 9445777875628221857800) (lf 8389402715) (lf 8389402715)) (lf 70927023841393)) (node (node (lf 12684861595) (lf 139654620758136) (lf 12684861595) (lf 12684861595)) (node (lf 3825541145) (lf 9372063014101892137072) (lf 3825541145) (lf 3825541145)) (node (lf 134705812644005) (lf 1153043558988234764) (lf 134705812644005) (lf 134705812644005)) (lf 3277083)) (node (node (lf 55528357437477) (lf 9298185919634883772444) (lf 55528357437477) (lf 55528357437477)) (node (lf 8523358271) (lf 78069889392654) (lf 8523358271) (lf 8523358271)) (node (lf 62129856897071) (lf 8781442900588476366880) (lf 62129856897071) (lf 62129856897071)) (lf 3195211))) (node (node (node (lf 11208351879) (lf 13423018008) (lf 11208351879) (lf 11208351879)) (node (lf 33538393350181) (lf 9150666019036560490540) (lf 33538393350181) (lf 33538393350181)) (node (lf 7449862223) (lf 693629111150673928) (lf 7449862223) (lf 7449862223)) (lf 113643749955258445950943288)) (node (node (lf 10268893319) (lf 125356405981236) (lf 10268893319) (lf 10268893319)) (node (lf 132504104607917) (lf 1035953272043389028) (lf 132504104607917) (lf 132504104607917)) (node (lf 69825498701855) (lf 846761396367736844) (lf 69825498701855) (lf 69825498701855)) (lf 70926621089857)) (node (node (lf 88521357582479) (lf 963880281621315608) (lf 88521357582479) (lf 88521357582479)) (node (lf 105016045559963) (lf 74771354509320) (lf 105016045559963) (lf 105016045559963)) (node (lf 131407143526599) (lf 846754799835119630) (lf 131407143526599) (lf 131407143526599)) (lf 3375401)) (node (node (lf 8412526040113757855876) (lf 8412580081105698816040) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 17114325151) (lf 1112519960179884058) (lf 17114325151) (lf 17114325151)) (node (lf 1974385) (lf 8781695102167609573408) (lf 1974385) (lf 1974385)) (lf 3277151))) (node (node (node (lf 7379454317793297612932) (lf 136349911810076) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 3288719399) (lf 7084387492795500675124) (lf 3288719399) (lf 3288719399)) (node (lf 1761367) (lf 8559928836122088685576) (lf 1761367) (lf 1761367)) (lf 1024123)) (node (node (lf 10805780617) (lf 14362935382) (lf 10805780617) (lf 10805780617)) (node (lf 93091568025198314593337380) (lf 8855446078252865290324) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 794719) (lf 792723697592205324) (lf 794719) (lf 794719)) (lf 9482770506747171700928)) (node (node (lf 8191210140627843072142) (lf 8486529178191163850776) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 68723570860061) (lf 135800021008396) (lf 68723570860061) (lf 68723570860061)) (node (lf 66527500738601) (lf 8560027925209495666714) (lf 66527500738601) (lf 66527500738601)) (lf 3424565)) (node (node (lf 26940786663433) (lf 8486529186987256873000) (lf 26940786663433) (lf 26940786663433)) (node (lf 141300197744801) (lf 98417297096740) (lf 141300197744801) (lf 141300197744801)) (node (lf 16175194289) (lf 9445777891021384646692) (lf 16175194289) (lf 16175194289)) (lf 3162479)))) (node (node (node (node (lf 1204357) (lf 3359103) (lf 1204357) (lf 1204357)) (node (lf 128104447385737) (lf 7084387488397454164012) (lf 128104447385737) (lf 128104447385737)) (node (lf 811075) (lf 135802303053884) (lf 811075) (lf 811075)) (node (lf 1859763) (lf 1071960072789721148) (lf 1859763) (lf 1859763))) (node (node (lf 10109185075051814371347) (lf 131952670539816) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 1071961176731410598) (lf 8265105220901695832128) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 8120868889) (lf 7305757404690416893960) (lf 8120868889) (lf 8120868889)) (lf 141304358887647)) (node (node (lf 18143888236557) (lf 138553498501216) (lf 18143888236557) (lf 18143888236557)) (node (lf 1466519) (lf 9298276029010826690656) (lf 1466519) (lf 1466519)) (node (lf 7047258211) (lf 1153024867290284044) (lf 7047258211) (lf 7047258211)) (lf 3260685)) (node (node (lf 1008911880453079192) (lf 8265006121918684200988) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 103915996946589) (lf 127551335628812) (lf 103915996946589) (lf 103915996946589)) (node (lf 9150666052579047833768) (lf 9445804907121590779930) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3195205))) (node (node (node (lf 1105927) (lf 1080987063388209219) (lf 1105927) (lf 1105927)) (node (lf 163831125229602) (lf 9371909854331165917228) (lf 163831125229602) (lf 163831125229602)) (node (lf 126458200121478) (lf 1044943973187911750) (lf 126458200121478) (lf 126458200121478)) (node (lf 9298276040562678857908) (lf 9445804931310846591046) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 12147990661) (lf 105564793733166) (lf 12147990661) (lf 12147990661)) (node (lf 91882494649641645491191848) (lf 1117009269243183188) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 6510256157) (lf 738668406630367244) (lf 6510256157) (lf 6510256157)) (lf 70927023808609)) (node (node (lf 18144022454287) (lf 7895963151853741735960) (lf 18144022454287) (lf 18144022454287)) (node (lf 16711622837) (lf 135798812934152) (lf 16711622837) (lf 16711622837)) (node (lf 1099005867797004452) (lf 6493947546356924235790) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3490079)) (node (node (lf 88255274414894044026257412) (lf 7895981169550786134046) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4228243487) (lf 891811142040076302) (lf 4228243487) (lf 4228243487)) (node (lf 13503584177088541540398) (lf 8781496943784004911136) (lf 13503584177088541540398) (lf 13503584177088541540398)) (lf 3342667))) (node (node (node (lf 1122313) (lf 136349643374616) (lf 1122313) (lf 1122313)) (node (lf 4094042157) (lf 9372080991117006307372) (lf 4094042157) (lf 4094042157)) (node (lf 1974473) (lf 846751500762972168) (lf 1974473) (lf 1974473)) (lf 9445854497302812360888)) (node (node (lf 10671546503) (lf 123157785346106) (lf 10671546503) (lf 10671546503)) (node (lf 1080961229026328744) (lf 1080990367828803686) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 105785658228184424664121374) (lf 1044919782924828684) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 116061638501487749844697152)) (node (node (lf 122608365609119) (lf 1135017067461705752) (lf 122608365609119) (lf 122608365609119)) (node (lf 9224227824150620029082) (lf 891811141637423112) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9076843046387410583718) (lf 1071934784022282254) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3260715)) (node (node (lf 11342766243) (lf 1080973873006903336) (lf 11342766243) (lf 11342766243)) (node (lf 70922862567473) (lf 135800424005664) (lf 70922862567473) (lf 70922862567473)) (node (lf 70926084202601) (lf 792723698934480932) (lf 70926084202601) (lf 70926084202601)) (lf 3391845))) (node (node (node (lf 147337511018500) (lf 102265185058846) (lf 147337511018500) (lf 147337511018500)) (node (lf 61026184060967) (lf 8265006135112823734324) (lf 61026184060967) (lf 61026184060967)) (node (lf 122609976631495) (lf 7305604282303086018568) (lf 122609976631495) (lf 122609976631495)) (lf 8658067517)) (node (node (lf 828750302635278472) (lf 16644636792) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12416622757) (lf 9298185950421209350228) (lf 12416622757) (lf 12416622757)) (node (lf 6510338081) (lf 999889283538255884) (lf 6510338081) (lf 6510338081)) (lf 9482761497348356702400)) (node (node (lf 35736342749213) (lf 9372026936926361485336) (lf 35736342749213) (lf 35736342749213)) (node (lf 35738221912093) (lf 135800423710732) (lf 35738221912093) (lf 35738221912093)) (node (lf 13282196222757368004648) (lf 8191147086930162090010) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3473719)) (node (node (lf 31338833158153) (lf 9371972902526925963304) (lf 31338833158153) (lf 31338833158153)) (node (lf 106115557105825) (lf 1071955128611618852) (lf 106115557105825) (lf 106115557105825)) (node (lf 17248952497) (lf 8781496952580097933360) (lf 17248952497) (lf 17248952497)) (lf 3285391))))) (node (node (node (node (node (lf 155653) (lf 3482023) (lf 155653) (lf 155653)) (node (lf 97318121824421) (lf 9372080988917983051816) (lf 97318121824421) (lf 97318121824421)) (node (lf 141300197695649) (lf 98418102403120) (lf 141300197695649) (lf 141300197695649)) (node (lf 2007267) (lf 1153018270220582960) (lf 2007267) (lf 2007267))) (node (node (lf 1216014782356905990) (lf 131951999451166) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 7449468943) (lf 8412724202890844700724) (lf 7449468943) (lf 7449468943)) (node (lf 1108003719927611542) (lf 6493992579054663139336) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 140754468946164)) (node (node (lf 10404224882845128286226) (lf 131955623329876) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 516153) (lf 9372026971011221946454) (lf 516153) (lf 516153)) (node (lf 17248821471) (lf 96761587040268) (lf 17248821471) (lf 17248821471)) (lf 3547567)) (node (node (lf 88521357631641) (lf 6862963500321660567580) (lf 88521357631641) (lf 88521357631641)) (node (lf 68723570745373) (lf 103366105989132) (lf 68723570745373) (lf 68723570745373)) (node (lf 136904835915977) (lf 8560136011600552755226) (lf 136904835915977) (lf 136904835915977)) (lf 3178813))) (node (node (node (lf 89070240841860) (lf 3277185) (lf 89070240841860) (lf 89070240841860)) (node (lf 6789194545579406164104) (lf 9371810775139363586092) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1630279) (lf 135804584968260) (lf 1630279) (lf 1630279)) (node (lf 8389566565) (lf 1044943972181000260) (lf 8389566565) (lf 8389566565))) (node (node (lf 10537345171) (lf 105564659515436) (lf 10537345171) (lf 10537345171)) (node (lf 1450033) (lf 9371954901322555981888) (lf 1450033) (lf 1450033)) (node (lf 778331) (lf 1044909887320522760) (lf 778331) (lf 778331)) (lf 9445881521099734106334)) (node (node (lf 4093878299) (lf 139653278580836) (lf 4093878299) (lf 4093878299)) (node (lf 2023591) (lf 9150666049822886068324) (lf 2023591) (lf 2023591)) (node (lf 7047258149) (lf 140746078846988) (lf 7047258149) (lf 7047258149)) (lf 3244303)) (node (node (lf 6644080675) (lf 8265105201110486532124) (lf 6644080675) (lf 6644080675)) (node (lf 9298023808194401697964) (lf 140754065293324) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 200119438671972) (lf 8560027928508030550048) (lf 200119438671972) (lf 200119438671972)) (lf 3162439))) (node (node (node (lf 1543626759) (lf 1144046255204073539) (lf 1543626759) (lf 1543626759)) (node (lf 401453) (lf 9371954890327439704108) (lf 401453) (lf 401453)) (node (lf 127556839325832) (lf 1044957171353976926) (lf 127556839325832) (lf 127556839325832)) (lf 2089207)) (node (node (lf 954862087250788484) (lf 126455514972206) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 97318524526761) (lf 1117010368754810966) (lf 97318524526761) (lf 97318524526761)) (node (lf 1567320846489042972) (lf 999877188910170124) (lf 1567320846489042972) (lf 1567320846489042972)) (lf 70926889590897)) (node (node (lf 52228882915343) (lf 7822194189957278826520) (lf 52228882915343) (lf 52228882915343)) (node (lf 16711622825) (lf 693629117391912968) (lf 16711622825) (lf 16711622825)) (node (lf 108203214782563847118798886) (lf 720654010268516366) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3293473)) (node (node (lf 125905692565667) (lf 8412724190796216795166) (lf 125905692565667) (lf 125905692565667)) (node (lf 12953575583) (lf 98416626008090) (lf 12953575583) (lf 12953575583)) (node (lf 140203907735727) (lf 1153009474127560736) (lf 140203907735727) (lf 140203907735727)) (lf 3244381))) (node (node (node (lf 1188972293469052934) (lf 102265050841116) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 4094009357) (lf 8265096203806836424750) (lf 4094009357) (lf 4094009357)) (node (lf 14295916691) (lf 1071931485486940168) (lf 14295916691) (lf 14295916691)) (lf 8389615675)) (node (node (lf 18143619768329) (lf 123158187999296) (lf 18143619768329) (lf 18143619768329)) (node (lf 483379) (lf 1144046260170244208) (lf 483379) (lf 483379)) (node (lf 140202699579551) (lf 846764694902669324) (lf 140202699579551) (lf 140202699579551)) (lf 141304358969537)) (node (node (lf 122608365592731) (lf 8265105198911463276568) (lf 122608365592731) (lf 122608365592731)) (node (lf 35738222026797) (lf 1112516660436992008) (lf 35738222026797) (lf 35738222026797)) (node (lf 66527500755045) (lf 6051252716781923729434) (lf 66527500755045) (lf 66527500755045)) (lf 3178801)) (node (node (lf 15503515811) (lf 8265105207707556298792) (lf 15503515811) (lf 15503515811)) (node (lf 96718788228421268288241696) (lf 1112519960582537248) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 8657969201) (lf 846766894463025188) (lf 8657969201) (lf 8657969201)) (lf 3309929)))) (node (node (node (node (lf 286727) (lf 3539315) (lf 286727) (lf 286727)) (node (lf 128104984289447) (lf 9297942734051098345516) (lf 128104984289447) (lf 128104984289447)) (node (lf 9445602264933595545760) (lf 1112497971423395888) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 2023651) (lf 8560289146082511536176) (lf 2023651) (lf 2023651))) (node (node (lf 95668115988614) (lf 98967321215016) (lf 95668115988614) (lf 95668115988614)) (node (lf 131403519221927) (lf 1080973874214862906) (lf 131403519221927) (lf 131403519221927)) (node (lf 8120885333) (lf 6936768480020026228744) (lf 8120885333) (lf 8120885333)) (lf 2089087)) (node (node (lf 102815008792731) (lf 131955757547606) (lf 102815008792731) (lf 102815008792731)) (node (lf 1515699) (lf 9298185957018279116896) (lf 1515699) (lf 1515699)) (node (lf 140752589668512) (lf 1071953475719790604) (lf 140752589668512) (lf 140752589668512)) (lf 3227913)) (node (node (lf 123708011454623) (lf 9297933718055750565916) (lf 123708011454623) (lf 123708011454623)) (node (lf 103916399599773) (lf 108863664209932) (lf 103916399599773) (lf 103916399599773)) (node (lf 136905372803241) (lf 1044919782925172762) (lf 136905372803241) (lf 136905372803241)) (lf 3350935))) (node (node (node (lf 4630585349) (lf 14362001475) (lf 4630585349) (lf 4630585349)) (node (lf 8560118009301034123400) (lf 8265096202707324796972) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 12027736550504384708614) (lf 135805256138820) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16712114405) (lf 1071978764487606340) (lf 16712114405) (lf 16712114405))) (node (node (lf 14295474323) (lf 123156845821996) (lf 14295474323) (lf 14295474323)) (node (lf 62125695688745) (lf 9298239982621621616704) (lf 62125695688745) (lf 62125695688745)) (node (lf 6376087635) (lf 8781541966586139164680) (lf 6376087635) (lf 6376087635)) (lf 9408965512754617893054)) (node (node (lf 4093878285) (lf 138554572243056) (lf 4093878285) (lf 4093878285)) (node (lf 8120639541) (lf 9372081021903331885156) (lf 8120639541) (lf 8120639541)) (node (lf 6778560549) (lf 1153030364848504844) (lf 6778560549) (lf 6778560549)) (lf 3391763)) (node (node (lf 1017911383462019235) (lf 9298167905236374257692) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 4362592315) (lf 806234502782550030) (lf 4362592315) (lf 4362592315)) (node (lf 1639378441600794668) (lf 7305703374689027883040) (lf 1639378441600794668) (lf 1639378441600794668)) (lf 3293511))) (node (node (node (lf 11208302727) (lf 92369177608216) (lf 11208302727) (lf 11208302727)) (node (lf 4094009357) (lf 9298185928430976794668) (lf 4094009357) (lf 4094009357)) (node (lf 6375989319) (lf 1153049059969204328) (lf 6375989319) (lf 6375989319)) (lf 8121131113)) (node (node (lf 5838675991) (lf 105565196386356) (lf 5838675991) (lf 5838675991)) (node (lf 132504104607919) (lf 1080987069293920352) (lf 132504104607919) (lf 132504104607919)) (node (lf 53332690034719) (lf 720660604922314764) (lf 53332690034719) (lf 53332690034719)) (lf 70926889525313)) (node (node (lf 88521357615247) (lf 9297933715856727310360) (lf 88521357615247) (lf 88521357615247)) (node (lf 4094124059) (lf 1112485874110955528) (lf 4094124059) (lf 4094124059)) (node (lf 131407277777095) (lf 792711604306575374) (lf 131407277777095) (lf 131407277777095)) (lf 3227941)) (node (node (lf 8412490009117514285188) (lf 9371720700947792756776) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 17114325179) (lf 999897533902471194) (lf 17114325179) (lf 17114325179)) (node (lf 139654084812974) (lf 9445624766435030515744) (lf 139654084812974) (lf 139654084812974)) (lf 3162463))) (node (node (node (lf 756688309476966532) (lf 123155772080156) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 12617883812) (lf 9150611976940543574062) (lf 12617883812) (lf 12617883812)) (node (lf 696389) (lf 6936615357632695353352) (lf 696389) (lf 696389)) (lf 17114816699)) (node (node (lf 10805780631) (lf 138551351017536) (lf 10805780631) (lf 10805780631)) (node (lf 1532083) (lf 8265105231896812109908) (lf 1532083) (lf 1532083)) (node (lf 1144037465621446814) (lf 1044923081459761164) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 141304224686273)) (node (node (lf 8191075032088930599054) (lf 8855446045267516456984) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 33539064504349) (lf 98415820259340) (lf 33539064504349) (lf 33539064504349)) (node (lf 66527500754985) (lf 6493992588950267789338) (lf 66527500754985) (lf 66527500754985)) (lf 3326257)) (node (node (lf 8486285992611741450374) (lf 9150593959243499175976) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 106115691421857) (lf 792723702357032996) (lf 106115691421857) (lf 106115691421857)) (node (lf 132507192074417) (lf 1071946878650187812) (lf 132507192074417) (lf 132507192074417)) (lf 3260781)))) (node (node (node (node (lf 548899) (lf 3187075) (lf 548899) (lf 548899)) (node (lf 128104984289445) (lf 9150395803058917769260) (lf 128104984289445) (lf 128104984289445)) (node (lf 565315) (lf 1153019922709741616) (lf 565315) (lf 565315)) (node (lf 2056403) (lf 891816085010546748) (lf 2056403) (lf 2056403))) (node (node (lf 95668115988614) (lf 123156577386536) (lf 95668115988614) (lf 95668115988614)) (node (lf 131403384938639) (lf 1008916280579457088) (lf 131403384938639) (lf 131403384938639)) (node (lf 8120885273) (lf 8781442887394336833544) (lf 8120885273) (lf 8120885273)) (lf 115457138711704186634616894)) (node (node (lf 102265051635858) (lf 125359358771296) (lf 102265051635858) (lf 102265051635858)) (node (lf 2023609) (lf 9150666047623862812768) (lf 2023609) (lf 2023609)) (node (lf 15504007331) (lf 999902477677985804) (lf 15504007331) (lf 15504007331)) (lf 3178765)) (node (node (lf 864779649745649816) (lf 7084387479601361141788) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 106115557073053) (lf 135804584968204) (lf 106115557073053) (lf 106115557073053)) (node (lf 9150666052579048063144) (lf 8781541976481743814682) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3522881))) (node (node (node (lf 1122437) (lf 1008892084880957468) (lf 1122437) (lf 1122437)) (node (lf 163830319906850) (lf 8412679162496524402732) (lf 163830319906850) (lf 163830319906850)) (node (lf 126458200129735) (lf 140754065293380) (lf 126458200129735) (lf 126458200129735)) (node (lf 16980549845) (lf 1153052355081388100) (lf 16980549845) (lf 16980549845))) (node (node (lf 12147957893) (lf 136350985551916) (lf 12147957893) (lf 12147957893)) (node (lf 62126769446957) (lf 963886881912307796) (lf 62126769446957) (lf 62126769446957)) (node (lf 8389353557) (lf 9445804897225986129928) (lf 8389353557) (lf 8389353557)) (lf 70927023841377)) (node (node (lf 12684894365) (lf 139654889193596) (lf 12684894365) (lf 12684894365)) (node (lf 12953526453) (lf 9372081028500401651824) (lf 12953526453) (lf 12953526453)) (node (lf 134155989721314) (lf 1071984262045827084) (lf 134155989721314) (lf 134155989721314)) (lf 3293467)) (node (node (lf 55528894308389) (lf 9298275991627431346204) (lf 55528894308389) (lf 55528894308389)) (node (lf 4228341807) (lf 98415820701710) (lf 4228341807) (lf 4228341807)) (node (lf 69826572574767) (lf 9445525687243228184608) (lf 69826572574767) (lf 69826572574767)) (lf 3244363))) (node (node (node (lf 13355835527) (lf 117657945423896) (lf 13355835527) (lf 13355835527)) (node (lf 26941055082509) (lf 9372026947921477763116) (lf 26941055082509) (lf 26941055082509)) (node (lf 6375989263) (lf 720650709317550088) (lf 6375989263) (lf 6375989263)) (lf 136905641238713)) (node (node (lf 14429659287) (lf 131953475846196) (lf 14429659287) (lf 14429659287)) (node (lf 132504104607913) (lf 1080989268317175908) (lf 132504104607913) (lf 132504104607913)) (node (lf 69825364418591) (lf 84666958954508) (lf 69825364418591) (lf 69825364418591)) (lf 70926620958785)) (node (node (lf 122606352326807) (lf 1008916277895102488) (lf 122606352326807) (lf 122606352326807)) (node (lf 138001394393243) (lf 98415418048520) (lf 138001394393243) (lf 138001394393243)) (node (lf 131407143297191) (lf 891790796243107854) (lf 131407143297191) (lf 131407143297191)) (lf 3162411)) (node (node (lf 3154452519) (lf 1008916278968844328) (lf 3154452519) (lf 3154452519)) (node (lf 1581121) (lf 87965494042656) (lf 1581121) (lf 1581121)) (node (lf 7584211049) (lf 9445777888822361391136) (lf 7584211049) (lf 7584211049)) (lf 3318163))) (node (node (node (lf 900812294652502150) (lf 138548935098396) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 4228259887) (lf 900822192135553076) (lf 4228259887) (lf 4228259887)) (node (lf 6376054867) (lf 8781289765007005958152) (lf 6376054867) (lf 6376054867)) (lf 8389615677)) (node (node (lf 12416458905) (lf 15034024032) (lf 12416458905) (lf 12416458905)) (node (lf 11363716799950966136882) (lf 9150593983432754987092) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 8657838175) (lf 846766893925957644) (lf 8657838175) (lf 8657838175)) (lf 9482770506747171569856)) (node (node (lf 8191210140077751713934) (lf 8855464059666025971736) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 35738221977645) (lf 87964353036300) (lf 35738221977645) (lf 35738221977645)) (node (lf 66528037642281) (lf 6936768489915630878746) (lf 66528037642281) (lf 66528037642281)) (lf 3359031)) (node (node (lf 57727649128487) (lf 8855464068462118993960) (lf 57727649128487) (lf 57727649128487)) (node (lf 106115557171377) (lf 90167939989540) (lf 106115557171377) (lf 106115557171377)) (node (lf 17248952553) (lf 846773491532791856) (lf 17248952553) (lf 17248952553)) (lf 3211631)))) (node (node (node (node (lf 1335429) (lf 3383707) (lf 1335429) (lf 1335429)) (node (lf 101716705222793) (lf 9297996777246626889772) (lf 101716705222793) (lf 101716705222793)) (node (lf 1459221260487139394) (lf 108856349327411) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 1728691) (lf 1153024867290349628) (lf 1728691) (lf 1728691))) (node (node (lf 1237139) (lf 136350717116456) (lf 1237139) (lf 1237139)) (node (lf 1071953480082833550) (lf 8412724209487914467392) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 8120967193) (lf 8560136001704948105224) (lf 8120967193) (lf 8120967193)) (lf 141304358887615)) (node (node (lf 33537319477275) (lf 139653010145376) (lf 33537319477275) (lf 33537319477275)) (node (lf 1564839) (lf 9372063005305799114848) (lf 1564839) (lf 1564839)) (node (lf 6778806341) (lf 108856349327372) (lf 6778806341) (lf 6778806341)) (lf 3293453)) (node (node (lf 1008911880453062808) (lf 963880281889751068) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 139100905971885) (lf 135805256138764) (lf 139100905971885) (lf 139100905971885)) (node (lf 9150666052578913616040) (lf 6493992592248802672672) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3227973))) (node (node (node (lf 1006706695) (lf 1135030259721961539) (lf 1006706695) (lf 1006706695)) (node (lf 1417261) (lf 8412724198492798189612) (lf 1417261) (lf 1417261)) (node (lf 15638012103) (lf 1071965574978715718) (lf 15638012103) (lf 15638012103)) (node (lf 991351) (lf 8781695136252470034526) (lf 991351) (lf 991351))) (node (node (lf 14295670941) (lf 13423198254) (lf 14295670941) (lf 14295670941)) (node (lf 11216124826914795126824) (lf 1135023667752697940) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 8389402653) (lf 792711602964119564) (lf 8389402653) (lf 8389402653)) (lf 70927023808577)) (node (node (lf 52229017165851) (lf 8264898033328603856920) (lf 52229017165851) (lf 52229017165851)) (node (lf 12953526441) (lf 806222407751811080) (lf 12953526441) (lf 12953526441)) (node (lf 134155788370084) (lf 6936669404126758780942) (lf 134155788370084) (lf 134155788370084)) (lf 3178785)) (node (node (lf 95119098552483) (lf 8264916051025648255006) (lf 95119098552483) (lf 95119098552483)) (node (lf 8523341871) (lf 999897533097164814) (lf 8523341871) (lf 8523341871)) (node (lf 13503521126143398363182) (lf 891800691847757856) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 3211609))) (node (node (node (lf 9740061028098481635332) (lf 86871887822876) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 3288702989) (lf 900825490267832366) (lf 3288702989) (lf 3288702989)) (node (lf 1974497) (lf 74771354189832) (lf 1974497) (lf 1974497)) (lf 1153058410315284664)) (node (node (lf 14429708439) (lf 125356808634426) (lf 14429708439) (lf 14429708439)) (node (lf 1080969475564880044) (lf 1117019164847833190) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 105785658228184424395685918) (lf 1071941381091704844) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 141304359002361)) (node (node (lf 87421577519247) (lf 7896161310237346398232) (lf 87421577519247) (lf 87421577519247)) (node (lf 1126003273486450842) (lf 1112497968739041288) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 9076870068535266164902) (lf 1152999578522910734) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3309867)) (node (node (lf 11745435815) (lf 1117002670025932840) (lf 11745435815) (lf 11745435815)) (node (lf 70922862567457) (lf 891811143248035872) (lf 70922862567457) (lf 70922862567457)) (node (lf 62129856913457) (lf 7305703376888051138596) (lf 62129856913457) (lf 62129856913457)) (lf 3408231))) (node (node (node (lf 147337511141389) (lf 105563719991326) (lf 147337511141389) (lf 147337511141389)) (node (lf 61027123601455) (lf 9298023803242437673012) (lf 61027123601455) (lf 61027123601455)) (node (lf 118211661586583) (lf 8191047997842755108872) (lf 118211661586583) (lf 118211661586583)) (lf 1024117)) (node (node (lf 1269787) (lf 16913072252) (lf 1269787) (lf 1269787)) (node (lf 12685058213) (lf 8486511197877514797142) (lf 12685058213) (lf 12685058213)) (node (lf 1056865) (lf 1044925280483049484) (lf 1056865) (lf 1056865)) (lf 3162371)) (node (node (lf 10625756950164884652056) (lf 9372062965723380514840) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 68723839311917) (lf 98417296834572) (lf 68723839311917) (lf 68723839311917)) (node (lf 13282196226605860044840) (lf 8560081968405024210970) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3522871)) (node (node (lf 57727112224777) (lf 8855473075661373751336) (lf 57727112224777) (lf 57727112224777)) (node (lf 141300197728433) (lf 1153019921904435236) (lf 141300197728433) (lf 141300197728433)) (node (lf 1153054011731804336) (lf 891809487940780080) (lf 1153054011731804336) (lf 1153054011731804336)) (lf 3309935))))) (node (node (node (node (node (lf 286725) (lf 3539313) (lf 286725) (lf 286725)) (node (lf 92919941079177) (lf 900815594528817196) (lf 92919941079177) (lf 92919941079177)) (node (lf 141300197630113) (lf 96765009756208) (lf 141300197630113) (lf 141300197630113)) (node (lf 2007251) (lf 8191246178216592326704) (lf 2007251) (lf 2007251))) (node (node (lf 1216014783430647814) (lf 139648580960286) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 61026049777679) (lf 9150593965840568942644) (lf 61026049777679) (lf 61026049777679)) (node (lf 1108007568553853078) (lf 738665110243147784) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 140754468946108)) (node (node (lf 10404368998033204142098) (lf 136353669906516) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 466983) (lf 8486529217773582450784) (lf 466983) (lf 466983)) (node (lf 15101321377) (lf 891809487940616204) (lf 15101321377) (lf 15101321377)) (lf 3383707)) (node (node (lf 123705863954589) (lf 7084324429206577840156) (lf 123705863954589) (lf 123705863954589)) (node (lf 95509714830349899919622172) (lf 135802302988300) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 136904835899593) (lf 8781496940485470027802) (lf 136904835899593) (lf 136904835899593)) (lf 3195197))) (node (node (node (lf 1089541) (lf 3309953) (lf 1089541) (lf 1089541)) (node (lf 8560118009301034123428) (lf 954873083708735532) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 12027736550504854511682) (lf 127550328700979) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 8389566517) (lf 1071965570347876420) (lf 8389566517) (lf 8389566517))) (node (node (lf 12147957907) (lf 13423181868) (lf 12147957907) (lf 12147957907)) (node (lf 26941189365801) (lf 9298185939426093072448) (lf 26941189365801) (lf 26941189365801)) (node (lf 745555) (lf 1071931485487398920) (lf 745555) (lf 745555)) (lf 9445881521099734106302)) (node (node (lf 33537319477261) (lf 131956831289446) (lf 33537319477261) (lf 33537319477261)) (node (lf 2023575) (lf 9298240002412830916708) (lf 2023575) (lf 2023575)) (node (lf 57731139018789) (lf 999907975236206604) (lf 57731139018789) (lf 57731139018789)) (lf 3260687)) (node (node (lf 319523) (lf 8412724189696705167388) (lf 319523) (lf 319523)) (node (lf 9298023808194401697948) (lf 693632411363393550) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 200118633267244) (lf 9445471644047699640352) (lf 200118633267244) (lf 200118633267244)) (lf 3211591))) (node (node (node (lf 4764852231) (lf 1135043453861691459) (lf 4764852231) (lf 4764852231)) (node (lf 4094009381) (lf 8486529189186280128556) (lf 4094009381) (lf 4094009381)) (node (lf 745551) (lf 1112516666208354398) (lf 745551) (lf 745551)) (lf 2023655)) (node (node (lf 954862087519223940) (lf 131953073193006) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 132503030849709) (lf 1144031966519083094) (lf 132503030849709) (lf 132503030849709)) (node (lf 1567320846086340636) (lf 1044913185854963724) (lf 1567320846086340636) (lf 1567320846086340636)) (lf 70926889590881)) (node (node (lf 86441664369572614550798358) (lf 8264916047727113371672) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 16711622809) (lf 806232303356608520) (lf 16711622809) (lf 16711622809)) (node (lf 108203214755541699262988326) (lf 738668408778031118) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3326241)) (node (node (lf 125905424130181) (lf 8264916056523206393896) (lf 125905424130181) (lf 125905424130181)) (node (lf 17114341567) (lf 135800021352474) (lf 17114341567) (lf 17114341567)) (node (lf 140203773452463) (lf 8191246169420499304480) (lf 140203773452463) (lf 140203773452463)) (lf 3277149))) (node (node (node (lf 1188972293469052932) (lf 105563585773596) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 103915728511141) (lf 8855392014166615818286) (lf 103915728511141) (lf 103915728511141)) (node (lf 14430134419) (lf 1152996279987568648) (lf 14430134419) (lf 14430134419)) (lf 8523833403)) (node (node (lf 1677910025) (lf 125357211287616) (lf 1677910025) (lf 1677910025)) (node (lf 417827) (lf 1135043458961997944) (lf 417827) (lf 417827)) (node (lf 139653010940118) (lf 87965493886988) (lf 139653010940118) (lf 139653010940118)) (lf 141304224751857)) (node (node (lf 122606218043535) (lf 8855401009271242670104) (lf 122606218043535) (lf 122606218043535)) (node (lf 35738222026781) (lf 1071955126732570632) (lf 35738222026781) (lf 35738222026781)) (node (lf 57731273498665) (lf 6936696432321592819738) (lf 57731273498665) (lf 57731273498665)) (lf 3211569)) (node (node (lf 11745419399) (lf 9150548923247225389096) (lf 11745419399) (lf 11745419399)) (node (lf 96718788228421268288176160) (lf 1153057305031344160) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 13577380161132323209264) (lf 891802890871013412) (lf 13577380161132323209264) (lf 13577380161132323209264)) (lf 3178861)))) (node (node (node (node (lf 548871) (lf 3252619) (lf 548871) (lf 548871)) (node (lf 128104447402121) (lf 6862999537914772619308) (lf 128104447402121) (lf 128104447402121)) (node (lf 9445602264933595480224) (lf 1112511165563125808) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 2023635) (lf 8781650074967428808752) (lf 2023635) (lf 2023635))) (node (node (lf 10604372102) (lf 105564391079976) (lf 10604372102) (lf 10604372102)) (node (lf 105015240155279) (lf 1135017069743407162) (lf 105015240155279) (lf 105015240155279)) (node (lf 5839167513) (lf 792708305771692040) (lf 5839167513) (lf 5839167513)) (lf 70927023726687)) (node (node (lf 837756402579759250) (lf 136353804124246) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1564857) (lf 8855473106447699329120) (lf 1564857) (lf 1564857)) (node (lf 6913040483) (lf 1153018270220419084) (lf 6913040483) (lf 6913040483)) (lf 3260681)) (node (node (lf 123705863938201) (lf 6862999529118679597084) (lf 123705863938201) (lf 123705863938201)) (node (lf 139100906021037) (lf 135802974158860) (lf 139100906021037) (lf 139100906021037)) (node (lf 132506789159081) (lf 1071941381092048922) (lf 132506789159081) (lf 132506789159081)) (lf 3375425))) (node (node (node (lf 2483134469) (lf 15033172035) (lf 2483134469) (lf 2483134469)) (node (lf 8560118009301034107016) (lf 8412670155297269645356) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 98531217821735768159698950) (lf 130853897093188) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16712114389) (lf 1153043558988234820) (lf 16712114389) (lf 16712114389))) (node (node (lf 10537345157) (lf 125355869110316) (lf 10537345157) (lf 10537345157)) (node (lf 62126769446959) (lf 9372026958916594040896) (lf 62126769446959) (lf 62126769446959)) (node (lf 8255168603) (lf 9445624753240890982408) (lf 8255168603) (lf 8255168603)) (lf 2105473)) (node (node (lf 10805813403) (lf 139654083887216) (lf 10805813403) (lf 10805813403)) (node (lf 4362543145) (lf 9150666050922397696102) (lf 4362543145) (lf 4362543145)) (node (lf 107598678058756990325784612) (lf 1044957166320730124) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3162395)) (node (node (lf 1351717) (lf 9371954881531346681884) (lf 1351717) (lf 1351717)) (node (lf 4362592303) (lf 806241099852414990) (lf 4362592303) (lf 4362592303)) (node (lf 1957999) (lf 8191147090228696973344) (lf 1957999) (lf 1957999)) (lf 3342663))) (node (node (node (lf 13355786375) (lf 98966247473176) (lf 13355786375) (lf 13355786375)) (node (lf 499757) (lf 9371972904725949218860) (lf 499757) (lf 499757)) (node (lf 7449731143) (lf 1153052358504087662) (lf 7449731143) (lf 7449731143)) (lf 8658034793)) (node (node (lf 2080563219) (lf 13423247412) (lf 2080563219) (lf 2080563219)) (node (lf 106114751766697) (lf 1117015866312949856) (lf 106114751766697) (lf 106114751766697)) (node (lf 69825498701911) (lf 738675003700232204) (lf 69825498701911) (lf 69825498701911)) (lf 70926889394241)) (node (node (lf 105014166282395) (lf 8265006119719660945432) (lf 105014166282395) (lf 105014166282395)) (node (lf 8254890043) (lf 846751500763291656) (lf 8254890043) (lf 8254890043)) (node (lf 131407277777063) (lf 8560081961807954444302) (lf 131407277777063) (lf 131407277777063)) (lf 3309861)) (node (node (lf 8412526037914533249156) (lf 8412499016312405999656) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12819226783) (lf 1112511164086730778) (lf 12819226783) (lf 12819226783)) (node (lf 1144046262788341934) (lf 8560289137286418513952) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 3211615))) (node (node (node (lf 900803497552822404) (lf 125354795368476) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 103365905588388) (lf 9371972905825460846638) (lf 103365905588388) (lf 103365905588388)) (node (lf 958549) (lf 639585918440816648) (lf 958549) (lf 958549)) (lf 139654890217658)) (node (node (lf 10268893321) (lf 139650862661696) (lf 10268893321) (lf 10268893321)) (node (lf 1466531) (lf 9150548947436481200212) (lf 1466531) (lf 1466531)) (node (lf 139652943757470) (lf 1071944679626637324) (lf 139652943757470) (lf 139652943757470)) (lf 141304224555201)) (node (node (lf 8191210140627843104918) (lf 9150593950447406153752) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 68723570860085) (lf 135799215603724) (lf 68723570860085) (lf 68723570860085)) (node (lf 66528037642341) (lf 738675005847797786) (lf 66528037642341) (lf 66528037642341)) (lf 3375413)) (node (node (lf 1384489) (lf 9298167911833444024360) (lf 1384489) (lf 1384489)) (node (lf 106115691323553) (lf 846775147242684452) (lf 106115691323553) (lf 106115691323553)) (node (lf 17248952559) (lf 1153011673150816292) (lf 17248952559) (lf 17248952559)) (lf 3309933)))) (node (node (node (node (lf 9518817198302440767492) (lf 3219847) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 101716168319113) (lf 9297969755648862617644) (lf 101716168319113) (lf 101716168319113)) (node (lf 581699) (lf 1153057306105086000) (lf 581699) (lf 581699)) (node (lf 2056371) (lf 999902477678051388) (lf 2056371) (lf 2056371))) (node (node (lf 1204243) (lf 125355600674856) (lf 1204243) (lf 1204243)) (node (lf 131404458745999) (lf 1080973874617516096) (lf 131404458745999) (lf 131404458745999)) (node (lf 8120967253) (lf 9445525674049088651272) (lf 8120967253) (lf 8120967253)) (lf 141304358985967)) (node (node (lf 102265185853586) (lf 131956428636256) (lf 102265185853586) (lf 102265185853586)) (node (lf 1564851) (lf 9298240000213807661152) (lf 1564851) (lf 1564851)) (node (lf 126459139874978) (lf 1044938474622779404) (lf 126459139874978) (lf 126459139874978)) (lf 3195149)) (node (node (lf 1008894837821505688) (lf 900822190524940316) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 139101174472877) (lf 127550328561676) (lf 139101174472877) (lf 139101174472877)) (node (lf 8855486620552901755048) (lf 8560289133987883630618) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3547567))) (node (node (node (lf 11074084997) (lf 1080959575597277230) (lf 11074084997) (lf 11074084997)) (node (lf 163831125229612) (lf 8855401020266358947884) (lf 163831125229612) (lf 163831125229612)) (node (lf 117661167575174) (lf 999907980940656710) (lf 117661167575174) (lf 117661167575174)) (node (lf 16443547861) (lf 8560289158177139441734) (lf 16443547861) (lf 16443547861))) (node (node (lf 14295441541) (lf 138550008840236) (lf 14295441541) (lf 14295441541)) (node (lf 62126769446953) (lf 1026937276695609428) (lf 62126769446953) (lf 62126769446953)) (node (lf 8389353501) (lf 693632409685573644) (lf 8389353501) (lf 8389353501)) (lf 70927023841345)) (node (node (lf 103364831715482) (lf 8264843990133075312664) (lf 103364831715482) (lf 103364831715482)) (node (lf 12416622761) (lf 9372081032898448162936) (lf 12416622761) (lf 12416622761)) (node (lf 1099005867797004452) (lf 1153049056546455564) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3326235)) (node (node (lf 88253503491431971867082756) (lf 9372062967922403770396) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4228341791) (lf 78073312083982) (lf 4228341791) (lf 4228341791)) (node (lf 69826438291503) (lf 846764695439769632) (lf 69826438291503) (lf 69826438291503)) (lf 3260747))) (node (node (node (lf 13355901063) (lf 123155503644696) (lf 13355901063) (lf 13355901063)) (node (lf 3288703013) (lf 9298276000423524368428) (lf 3288703013) (lf 3288703013)) (node (lf 7449731087) (lf 738665108095467528) (lf 7449731087) (lf 7449731087)) (lf 141303956185273)) (node (node (lf 10671546515) (lf 105565599039546) (lf 10671546515) (lf 10671546515)) (node (lf 864788446912544936) (lf 1117018065336205412) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 105785658228184424664186958) (lf 891797393312530444) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 70926084087873)) (node (node (lf 105014166282383) (lf 1080973871933161496) (lf 105014166282383) (lf 105014166282383)) (node (lf 855787295844221082) (lf 74774777200648) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 9076870068535266394310) (lf 999877188910612494) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3195179)) (node (node (lf 6912548903) (lf 1026930677478359080) (lf 6912548903) (lf 6912548903)) (node (lf 35738356162593) (lf 98417028661280) (lf 35738356162593) (lf 35738356162593)) (node (lf 8657969263) (lf 9445804910420125663264) (lf 8657969263) (lf 8657969263)) (lf 3342687))) (node (node (node (lf 900812294652502148) (lf 94568603549726) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 3288719375) (lf 8264979113515059462196) (lf 3288719375) (lf 3288719375)) (node (lf 5839151175) (lf 6493947543058389352456) (lf 5839151175) (lf 5839151175)) (lf 1056893)) (node (node (lf 12416393353) (lf 15436677222) (lf 12416393353) (lf 12416393353)) (node (lf 103916265447589) (lf 9298167936022699835476) (lf 103916265447589) (lf 103916265447589)) (node (lf 6510338081) (lf 90164517175308) (lf 6510338081) (lf 6510338081)) (lf 9482770506746634698944)) (node (node (lf 1318945) (lf 8855473066865280729112) (lf 1318945) (lf 1318945)) (node (lf 35738221977629) (lf 98417028366348) (lf 35738221977629) (lf 35738221977629)) (node (lf 13282196226605860044900) (lf 792718201376342042) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3408183)) (node (node (lf 26940786647049) (lf 9150611973642008690728) (lf 26940786647049) (lf 26940786647049)) (node (lf 106115557171361) (lf 135800692441124) (lf 106115557171361) (lf 106115557171361)) (node (lf 141303419314353) (lf 7305757426680649449520) (lf 141303419314353) (lf 141303419314353)) (lf 3244399)))) (node (node (node (node (lf 1204359) (lf 3408255) (lf 1204359) (lf 1204359)) (node (lf 128105521225897) (lf 8412580083304722071596) (lf 128105521225897) (lf 128105521225897)) (node (lf 1459212463387459588) (lf 108863664209988) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 9224480056518695862450) (lf 8560181066288524214332) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1269907) (lf 95669054717996) (lf 1269907) (lf 1269907)) (node (lf 1071961176731410574) (lf 8855446067257749012544) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 1549291054145634328) (lf 8781496930589865377800) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 141304358756543)) (node (node (lf 2214830107) (lf 126459138850916) (lf 2214830107) (lf 2214830107)) (node (lf 1564823) (lf 9372081019704308629600) (lf 1564823) (lf 1564823)) (node (lf 6778806309) (lf 122052099473420) (lf 6778806309) (lf 6778806309)) (lf 3326221)) (node (node (lf 1335331) (lf 1035937875927810076) (lf 1335331) (lf 1335331)) (node (lf 139100905971869) (lf 130853897093132) (lf 139100905971869) (lf 139100905971869)) (node (lf 8389533797) (lf 6936714450018637217824) (lf 8389533797) (lf 8389533797)) (lf 3260741))) (node (node (node (lf 1543577607) (lf 1144037459110920259) (lf 1543577607) (lf 1543577607)) (node (lf 3288703013) (lf 8855446056262632734764) (lf 3288703013) (lf 3288703013)) (node (lf 13490512009) (lf 1112519963132674118) (lf 13490512009) (lf 13490512009)) (lf 1040503)) (node (node (lf 810733705035399300) (lf 116559910174766) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 11216124835161333678124) (lf 1008923977697722454) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 8389304349) (lf 846754799297871884) (lf 8389304349) (lf 8389304349)) (lf 70927023743073)) (node (node (lf 52229017165847) (lf 8412471985918548705304) (lf 52229017165847) (lf 52229017165847)) (node (lf 12953526425) (lf 1112467182413004808) (lf 12953526425) (lf 12953526425)) (node (lf 134155989721252) (lf 693632412504244238) (lf 134155989721252) (lf 134155989721252)) (lf 3211553)) (node (node (lf 99517145063587) (lf 9371720695450234617886) (lf 99517145063587) (lf 99517145063587)) (node (lf 8523341855) (lf 1044933529370951694) (lf 8523341855) (lf 8523341855)) (node (lf 13503584177088541343790) (lf 999887084515262496) (lf 13503584177088541343790) (lf 13503584177088541343790)) (lf 3277145))) (node (node (node (lf 1188963496369373188) (lf 92369446043676) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 33538124849165) (lf 8412580084404233699374) (lf 33538124849165) (lf 33538124849165)) (node (lf 16175079625) (lf 891787497707765768) (lf 16175079625) (lf 16175079625)) (lf 1121531563521933496)) (node (node (lf 14429642887) (lf 13423345728) (lf 14429642887) (lf 14429642887)) (node (lf 1080969475564880040) (lf 1135033563357347942) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 140202833862871) (lf 1153006175592333324) (lf 140202833862871) (lf 140202833862871)) (lf 141304359002353)) (node (node (lf 122606218076311) (lf 8265096191712208519192) (lf 122606218076311) (lf 122606218076311)) (node (lf 1126004372998078618) (lf 999897532694511624) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9076870067985174806694) (lf 8560181040999756775438) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3326251)) (node (node (lf 11342766215) (lf 7896161319033439420456) (lf 11342766215) (lf 11342766215)) (node (lf 35737953509409) (lf 1112497970349654048) (lf 35737953509409) (lf 35737953509409)) (node (lf 70926084202545) (lf 8191147092427720228900) (lf 70926084202545) (lf 70926084202545)) (lf 3424615))) (node (node (node (lf 1206988891270258692) (lf 13423067166) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 61026184060943) (lf 963880283500363828) (lf 61026184060943) (lf 61026184060943)) (node (lf 122609976533143) (lf 8781343808202534502408) (lf 122609976533143) (lf 122609976533143)) (lf 1024061)) (node (node (lf 32437673631771) (lf 17047289982) (lf 32437673631771) (lf 32437673631771)) (node (lf 16443220149) (lf 8855446079352376918102) (lf 16443220149) (lf 16443220149)) (node (lf 794657) (lf 1071946878649925644) (lf 794657) (lf 794657)) (lf 3252619)) (node (node (lf 10625756967207516225564) (lf 9372080980121890029592) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 68723839311901) (lf 135800692178956) (lf 68723839311901) (lf 68723839311901)) (node (lf 13282196226605860028456) (lf 9445525683944693301274) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3391803)) (node (node (lf 57727649128457) (lf 9150620980841263448104) (lf 57727649128457) (lf 57727649128457)) (node (lf 141300197728417) (lf 846775148047990832) (lf 141300197728417) (lf 141300197728417)) (node (lf 111830139851395718072385586) (lf 999895880608284720) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 3342703))))) (node (node (node (node (node (lf 548869) (lf 3391859) (lf 548869) (lf 548869)) (node (lf 128104447402149) (lf 7822203208151649861676) (lf 128104447402149) (lf 128104447402149)) (node (lf 7121298999747529801888) (lf 135801497747504) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 2007219) (lf 8560181059691454447664) (lf 2007219) (lf 2007219))) (node (node (lf 1216014783430770703) (lf 94569274638376) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 91277957943850287122137102) (lf 9298167918430513791028) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 9076798001593970114710) (lf 8191093033839028895752) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 139105000128700)) (node (node (lf 10404369013426501156891) (lf 138552693194836) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 516135) (lf 8855464099248444571744) (lf 516135) (lf 516135)) (node (lf 141302345490593) (lf 999895880608120844) (lf 141302345490593) (lf 141302345490593)) (lf 3178761)) (node (node (lf 106113677910169) (lf 8264916049926136627228) (lf 106113677910169) (lf 106113677910169)) (node (lf 106115557187757) (lf 12013043724) (lf 106115557187757) (lf 106115557187757)) (node (lf 128108474212521) (lf 891797393312874522) (lf 128108474212521) (lf 128108474212521)) (lf 3277117))) (node (node (node (lf 872488965) (lf 10201096216) (lf 872488965) (lf 872488965)) (node (lf 8560081976655523119240) (lf 963880282963492908) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 12027664488512300269574) (lf 127555362160708) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7852564533) (lf 1153030364848504900) (lf 7852564533) (lf 7852564533))) (node (node (lf 14295441555) (lf 116559775957036) (lf 14295441555) (lf 14295441555)) (node (lf 62125695688749) (lf 9150620994035402981440) (lf 62125695688749) (lf 62125695688749)) (node (lf 1007707) (lf 1152996279988027400) (lf 1007707) (lf 1007707)) (lf 9445881521099733975230)) (node (node (lf 2214830093) (lf 136354877866086) (lf 2214830093) (lf 2214830093)) (node (lf 9076653869361316282518) (lf 9298276031209849946212) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 7852564549) (lf 1044943972181000204) (lf 7852564549) (lf 7852564549)) (lf 3293455)) (node (node (lf 11208532131) (lf 8855446047466539712540) (lf 11208532131) (lf 11208532131)) (node (lf 9298023808194401632412) (lf 806232303759261710) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 200119438671916) (lf 6936768493214165762080) (lf 200119438671916) (lf 200119438671916)) (lf 3227975))) (node (node (node (lf 9597689991) (lf 1144050653250650179) (lf 9597689991) (lf 9597689991)) (node (lf 3020201997) (lf 8855464070661142249516) (lf 3020201997) (lf 3020201997)) (node (lf 745539) (lf 1071978769118249054) (lf 745539) (lf 745539)) (lf 2023639)) (node (node (lf 954862087519273092) (lf 138550143057966) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 106114751783081) (lf 1026943873765376096) (lf 106114751783081) (lf 106114751783081)) (node (lf 1567320846488993820) (lf 1071934784021839884) (lf 1567320846488993820) (lf 1567320846488993820)) (lf 70926889590849)) (node (node (lf 86441664369572614550765582) (lf 8855211858086892765208) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 9150449853405299277976) (lf 806234502379896840) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 131407277777123) (lf 8560027918612425900046) (lf 131407277777123) (lf 131407277777123)) (lf 3178789)) (node (node (lf 6641602578041397330052) (lf 8412490009113151242280) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12819325103) (lf 891811142845382682) (lf 12819325103) (lf 12819325103)) (node (lf 139654084813030) (lf 8560181050895361425440) (lf 139654084813030) (lf 139654084813030)) (lf 3293533))) (node (node (node (lf 110512261111943) (lf 116558702215196) (lf 110512261111943) (lf 110512261111943)) (node (lf 11812577444) (lf 8855446057362144362542) (lf 11812577444) (lf 11812577444)) (node (lf 1744981) (lf 6051171642093026263048) (lf 1744981) (lf 1744981)) (lf 17114833147)) (node (node (lf 2214797321) (lf 131954281152576) (lf 2214797321) (lf 2214797321)) (node (lf 417811) (lf 1144050658216755320) (lf 417811) (lf 417811)) (node (lf 123160269340830) (lf 891800691847462924) (lf 123160269340830) (lf 123160269340830)) (lf 141304224751841)) (node (node (lf 122608365592719) (lf 9150548914451132366872) (lf 122608365592719) (lf 122608365592719)) (node (lf 68723839311931) (lf 1153019920025387016) (lf 68723839311931) (lf 68723839311931)) (node (lf 66528037642343) (lf 720660607338283034) (lf 66528037642343) (lf 66528037642343)) (lf 3244337)) (node (node (lf 15503581351) (lf 8412724196293774934056) (lf 15503581351) (lf 15503581351)) (node (lf 96718788228420168508112928) (lf 792723697793630244) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 141303419363561) (lf 999889283538518052) (lf 141303419363561) (lf 141303419363561)) (lf 3195245)))) (node (node (node (node (lf 286739) (lf 3408249) (lf 286739) (lf 286739)) (node (lf 101716705222821) (lf 7084360466799689891884) (lf 101716705222821) (lf 101716705222821)) (node (lf 9445602264933327044768) (lf 1044933531652653104) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 2023603) (lf 9445732861622180626480) (lf 2023603) (lf 2023603))) (node (node (lf 11678113926) (lf 13423149096) (lf 11678113926) (lf 11678113926)) (node (lf 131404458762415) (lf 9150593969139103825978) (lf 131404458762415) (lf 131404458762415)) (node (lf 8120967255) (lf 8191147077034557440008) (lf 8120967255) (lf 8120967255)) (lf 115457138711704186634747998)) (node (node (lf 86871888846994) (lf 138552827412566) (lf 86871888846994) (lf 86871888846994)) (node (lf 1515687) (lf 9150621011627589025888) (lf 1515687) (lf 1515687)) (node (lf 6778806307) (lf 103358656905228) (lf 6778806307) (lf 6778806307)) (lf 3293449)) (node (node (lf 123708011454621) (lf 7084360458003596869660) (lf 123708011454621) (lf 123708011454621)) (node (lf 139100906021021) (lf 122057803939852) (lf 139100906021021) (lf 139100906021021)) (node (lf 136904835670185) (lf 1153006175592677402) (lf 136904835670185) (lf 136904835670185)) (lf 3408193))) (node (node (node (lf 4630618117) (lf 16107044931) (lf 4630618117) (lf 4630618117)) (node (lf 3959808045) (lf 9150539918246993887276) (lf 3959808045) (lf 3959808045)) (node (lf 127008023060679) (lf 135805658841156) (lf 127008023060679) (lf 127008023060679)) (node (lf 16712114357) (lf 1071984262045827140) (lf 16712114357) (lf 16712114357))) (node (node (lf 12147990681) (lf 126455380754476) (lf 12147990681) (lf 12147990681)) (node (lf 35737416605737) (lf 9298276011418640646208) (lf 35737416605737) (lf 35737416605737)) (node (lf 6376087579) (lf 8781650052977196253192) (lf 6376087579) (lf 6376087579)) (lf 70927023841401)) (node (node (lf 103914654638235) (lf 138555109113976) (lf 103914654638235) (lf 103914654638235)) (node (lf 4362543129) (lf 9298276037806919712880) (lf 4362543129) (lf 4362543129)) (node (lf 128108474425509) (lf 1071978764487606284) (lf 128108474425509) (lf 128108474425509)) (lf 3195163)) (node (node (lf 55528088969251) (lf 8855464061865049227292) (lf 55528088969251) (lf 55528088969251)) (node (lf 4362592287) (lf 846775145766289422) (lf 4362592287) (lf 4362592287)) (node (lf 69826572574823) (lf 8560081971703559094304) (lf 69826572574823) (lf 69826572574823)) (lf 3162443))) (node (node (node (lf 10134610055) (lf 105563317338136) (lf 10134610055) (lf 10134610055)) (node (lf 368653) (lf 9150620983040286703660) (lf 368653) (lf 368653)) (node (lf 5302181903) (lf 639585914816921608) (lf 5302181903) (lf 5302181903)) (lf 8121032761)) (node (node (lf 10671562903) (lf 123157382692916) (lf 10671562903) (lf 10671562903)) (node (lf 132503030833321) (lf 1135030264822464608) (lf 132503030833321) (lf 132503030833321)) (node (lf 53332690001951) (lf 792718200033984524) (lf 53332690001951) (lf 53332690001951)) (lf 70926621089889)) (node (node (lf 122606352326811) (lf 954873082366558232) (lf 122606352326811) (lf 122606352326811)) (node (lf 94905178124558541550665754) (lf 846751504722788360) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 128108608413863) (lf 9445525677347623534606) (lf 128108608413863) (lf 128108608413863)) (lf 3326245)) (node (node (lf 8412526040113556504708) (lf 8265006128515753967656) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 17114325167) (lf 1071955127940530202) (lf 17114325167) (lf 17114325167)) (node (lf 139654017630382) (lf 8781650066171335786528) (lf 139654017630382) (lf 139654017630382)) (lf 3244383))) (node (node (node (lf 900812293645844612) (lf 131951865233436) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1433647) (lf 9298239972726016966702) (lf 1433647) (lf 1433647)) (node (lf 16376307922) (lf 8190993954647226564616) (lf 16376307922) (lf 16376307922)) (lf 2072701)) (node (node (lf 88520954929289) (lf 14228717652) (lf 88520954929289) (lf 88520954929289)) (node (lf 1466515) (lf 8412724220483030745172) (lf 1466515) (lf 1466515)) (node (lf 1843297) (lf 1153009474127265804) (lf 1843297) (lf 1843297)) (lf 9482770506747171700960)) (node (node (lf 8191210140627843104910) (lf 9371954879332323426328) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 33539064438813) (lf 98416625664012) (lf 33539064438813) (lf 33539064438813)) (node (lf 62129454227497) (lf 7305649328194964455450) (lf 62129454227497) (lf 62129454227497)) (lf 3391797)) (node (node (lf 22542605918217) (lf 9371954888128416448552) (lf 22542605918217) (lf 22542605918217)) (node (lf 141300197744817) (lf 90164517298212) (lf 141300197744817) (lf 141300197744817)) (node (lf 141303419363505) (lf 8560289139485441769508) (lf 141303419363505) (lf 141303419363505)) (lf 3342701)))) (node (node (node (node (lf 1106053) (lf 3416479) (lf 1106053) (lf 1106053)) (node (lf 128105521160357) (lf 9371756731943835041836) (lf 128105521160357) (lf 128105521160357)) (node (lf 680003) (lf 103366106054716) (lf 680003) (lf 680003)) (node (lf 1859795) (lf 1044938474622844988) (lf 1859795) (lf 1859795))) (node (node (lf 1812127763) (lf 126455112319016) (lf 1812127763) (lf 1812127763)) (node (lf 855780697969049742) (lf 1144024269400817728) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 6510256153) (lf 846751501300236296) (lf 6510256153) (lf 6510256153)) (lf 141304358985951)) (node (node (lf 1286173) (lf 136354475212896) (lf 1286173) (lf 1286173)) (node (lf 1466535) (lf 9372026976508780085344) (lf 1466535) (lf 1466535)) (node (lf 1876069) (lf 1071960072789655564) (lf 1876069) (lf 1876069)) (lf 3244301)) (node (node (lf 1008911880453079196) (lf 8486340029205837201436) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 139101174472861) (lf 127555362160652) (lf 139101174472861) (lf 139101174472861)) (node (lf 9150634525732254580904) (lf 8781650062872800903194) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3178821))) (node (node (node (lf 1351813) (lf 138551887888451) (lf 1351813) (lf 1351813)) (node (lf 163831125213218) (lf 9298122878036193493036) (lf 163831125213218) (lf 163831125213218)) (node (lf 126457260597382) (lf 1044943972181000243) (lf 126457260597382) (lf 126457260597382)) (node (lf 16443416757) (lf 8781695123058330501190) (lf 16443416757) (lf 16443416757))) (node (node (lf 14295670937) (lf 139649520484396) (lf 14295670937) (lf 14295670937)) (node (lf 11215908654132681343016) (lf 1080980472224153684) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 8389402709) (lf 720654007852449804) (lf 8389402709) (lf 8389402709)) (lf 70927023808625)) (node (node (lf 1302559) (lf 7822176175558769311768) (lf 1302559) (lf 1302559)) (node (lf 12416622745) (lf 98415417589768) (lf 12416622745) (lf 12416622745)) (node (lf 127558718603428) (lf 1153052355081388044) (lf 127558718603428) (lf 127558718603428)) (lf 3440927)) (node (node (lf 88255274378863047984037892) (lf 9372080982320913285148) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8523341883) (lf 135799216046094) (lf 8523341883) (lf 8523341883)) (node (lf 13503584177088541540430) (lf 8560136014899087638560) (lf 13503584177088541540430) (lf 13503584177088541540430)) (lf 3293515))) (node (node (node (lf 13356032135) (lf 131951596797976) (lf 13356032135) (lf 13356032135)) (node (lf 33538393350157) (lf 9372062976718496792620) (lf 33538393350157) (lf 33538393350157)) (node (lf 1843401) (lf 792708304429219848) (lf 1843401) (lf 1843401)) (lf 1153058410315284712)) (node (node (lf 14429642899) (lf 13423296570) (lf 14429642899) (lf 14429642899)) (node (lf 8855301943827497320616) (lf 1135032463845720164) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 105784551419033653416149022) (lf 999883785980035084) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 116061638510497148659695712)) (node (node (lf 122606352326799) (lf 1117002668952191000) (lf 122606352326799) (lf 122606352326799)) (node (lf 1126004373065261234) (lf 135798813392904) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 9076870068535266394278) (lf 1044913185855406094) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3244331)) (node (node (lf 6912598055) (lf 1035937876733116456) (lf 6912598055) (lf 6912598055)) (node (lf 35738221944865) (lf 87968916733984) (lf 35738221944865) (lf 35738221944865)) (node (lf 7584210993) (lf 6936768495413189017636) (lf 7584210993) (lf 7584210993)) (lf 3514795))) (node (node (node (lf 147336437276676) (lf 95668115193886) (lf 147336437276676) (lf 147336437276676)) (node (lf 7449485359) (lf 9297996781644673400884) (lf 7449485359) (lf 7449485359)) (node (lf 6376054855) (lf 693629113969360904) (lf 6376054855) (lf 6376054855)) (lf 8658067517)) (node (node (lf 101715631349897) (lf 16107765872) (lf 101715631349897) (lf 101715631349897)) (node (lf 12685090997) (lf 8855464092651374805076) (lf 12685090997) (lf 12685090997)) (node (lf 8657838175) (lf 891802890870751244) (lf 8657838175) (lf 8657838175)) (lf 9482770504547611443392)) (node (node (lf 18144022470681) (lf 9150666008041444212760) (lf 18144022470681) (lf 18144022470681)) (node (lf 68723839311925) (lf 87968916439052) (lf 68723839311925) (lf 68723839311925)) (node (lf 13282160193960349040680) (lf 7305703371390492999706) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3424567)) (node (node (lf 57727649128485) (lf 9298185926231953539112) (lf 57727649128485) (lf 57727649128485)) (node (lf 141300197728441) (lf 1044933530847346724) (lf 141300197728441) (lf 141300197728441)) (node (lf 16175145137) (lf 8560136023695180660784) (lf 16175145137) (lf 16175145137)) (lf 3260783)))) (node (node (node (node (lf 1335431) (lf 3441023) (lf 1335431) (lf 1335431)) (node (lf 128104984289417) (lf 9150449846254446313516) (lf 128104984289417) (lf 128104984289417)) (node (lf 1459221259480481796) (lf 135802974158916) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 2007157) (lf 8781695117560772362300) (lf 2007157) (lf 2007157))) (node (node (lf 1728659) (lf 98967589650476) (lf 1728659) (lf 1728659)) (node (lf 8781505959783715618958) (lf 9150593972437638709312) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1549304248956272664) (lf 891787497708224520) (lf 1549304248956272664) (lf 1549304248956272664)) (lf 140204578824415)) (node (node (lf 33537051025421) (lf 131956697071716) (lf 33537051025421) (lf 33537051025421)) (node (lf 2023615) (lf 8855473108646722584676) (lf 2023615) (lf 2023615)) (node (lf 7852597349) (lf 127550328700940) (lf 7852597349) (lf 7852597349)) (lf 3162383)) (node (node (lf 2617548835) (lf 1135017067730141212) (lf 2617548835) (lf 2617548835)) (node (lf 139100905906333) (lf 135805658841100) (lf 139100905906333) (lf 139100905906333)) (node (lf 8389533741) (lf 738678304382681120) (lf 8389533741) (lf 8389533741)) (lf 3293509))) (node (node (node (lf 2617319431) (lf 1080989262411497539) (lf 2617319431) (lf 2617319431)) (node (lf 4094042157) (lf 9150593961442522431532) (lf 4094042157) (lf 4094042157)) (node (lf 128106595147913) (lf 1153030368271532102) (lf 128106595147913) (lf 128106595147913)) (lf 974951)) (node (node (lf 954848893111255172) (lf 123156980039726) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 11216124835161333678120) (lf 1035945575461994582) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 1567320846489043028) (lf 78069889089548) (lf 1567320846489043028) (lf 1567320846489043028)) (lf 70927023743041)) (node (node (lf 52229017165839) (lf 8486258962213521129496) (lf 52229017165839) (lf 52229017165839)) (node (lf 16711688377) (lf 693629112828510216) (lf 16711688377) (lf 16711688377)) (node (lf 1892455) (lf 6051252710184853962766) (lf 1892455) (lf 1892455)) (lf 3244321)) (node (node (lf 125905424130211) (lf 1026930676807270430) (lf 125905424130211) (lf 125905424130211)) (node (lf 12953575611) (lf 1071955127135223822) (lf 12953575611) (lf 12953575611)) (node (lf 110621361578709332299202606) (lf 1044923081460056096) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 3178845))) (node (node (node (lf 1188972292462395396) (lf 94568469331996) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 4094009381) (lf 1080973873409556526) (lf 4094009381) (lf 4094009381)) (node (lf 16107962568) (lf 999873890375270408) (lf 16107962568) (lf 16107962568)) (lf 1153058410315186360)) (node (node (lf 7895918115861830975622) (lf 116561118134336) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1080969475564863656) (lf 1117024662405972080) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 123710025162911) (lf 738678302235164684) (lf 123710025162911) (lf 123710025162911)) (lf 141304359002305)) (node (node (lf 105014032031887) (lf 9150539907251877609496) (lf 105014032031887) (lf 105014032031887)) (node (lf 1548349) (lf 1112511162878771208) (lf 1548349) (lf 1548349)) (node (lf 1908841) (lf 8560289127390813863950) (lf 1908841) (lf 1908841)) (lf 3408175)) (node (node (lf 15503532199) (lf 8265096200508301541416) (lf 15503532199) (lf 15503532199)) (node (lf 70922862469153) (lf 1112511164489383968) (lf 70922862469153) (lf 70922862469153)) (node (lf 8657969257) (lf 8781442902787499622436) (lf 8657969257) (lf 8657969257)) (lf 3457383))) (node (node (node (lf 1171471) (lf 117658348077086) (lf 1171471) (lf 1171471)) (node (lf 3154436111) (lf 1135017069340753972) (lf 3154436111) (lf 3154436111)) (node (lf 1108007568553951430) (lf 6493974564656153624584) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 141304224768189)) (node (node (lf 32437673615379) (lf 117661971955796) (lf 32437673615379) (lf 32437673615379)) (node (lf 16443154597) (lf 9150593984532266614870) (lf 16443154597) (lf 16443154597)) (node (lf 8657838113) (lf 1153011673150554124) (lf 8657838113) (lf 8657838113)) (lf 3318163)) (node (node (lf 10625756967207516225560) (lf 6420241642551826022428) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 33538661785629) (lf 98418102239244) (lf 33538661785629) (lf 33538661785629)) (node (lf 128108608659657) (lf 846761396904886298) (lf 128108608659657) (lf 128108608659657)) (lf 3506491)) (node (node (lf 57728185999369) (lf 9150666016837537234984) (lf 57728185999369) (lf 57728185999369)) (node (lf 106115288670369) (lf 1112492473865175088) (lf 106115288670369) (lf 106115288670369)) (node (lf 2023669) (lf 1044931877553078320) (lf 2023669) (lf 2023669)) (lf 3408241))))))
set_option maxRecDepth 524288 in
private def p34067 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3e6618884069f2f0f5c15e47dd90221f723b5c78b0ed51f5e00b87d69f2b118430e4f93842a03d40354f918caa0c9a7c7c1fd1cd9201e40385fc9f1311147c44f8b9f1604227c6c01f03951f5e00f81c68e731f5c39c4f8b801e08da7c4c385020e392c3c14f878ff21c327c2c1e707e13e0e01785210df93e0627e84c09eff239c22e88dc9efb039c0314f7b827613e47a7c0e702f51c2e37a8f4f0b950196406870b00c7019400080629ef311ac7724f77863a101a758c0cf1d613dd638c8f4d03013dce0ed82989ee31e6439e435785d60d5a396c72d10261cea7b7c345064d1d163c587449dc7191c7714f6d82ae3cb27a3c3d702f91d667a3834b0eb21cc40834f6b87e20c9c32a86f89ed309a44c24f678486169a7b2c4fb097d3a7e74f82249e5b141c79646a18d4213a27b1c03501ee085403a4f618c0618443434f5f8bda08b27aec6290d0d3d6e33483569eb309d415e4785902a1e127abc33d080d3d5627984c29ea71d4c3f24f5181e201b27a7c26f07a60af2241c0f3064e186c24147878fd60e143fc87868e3b1e2c38e46958bce1a542e54f4d8ff21d027a5c8150f813d2632384829e8f0d2c11a4f458252130a7a1c04701193d0601380789e7f191c32184ec9e7b191c32184e49e770c5c30c85569e73152c2f585c88fc71f8c20f4f3780ee1c4c38a8813102a1cb438481050012017a79ac6530c393cce013805e8e631fe43984f318bde172a797c11f04c601ec38988130e5a0d2c0834f2d8d3213a2795c67f0d021872794c1f71d293bb62f3854b0b8d1fb63f287ed10261f4c396871b1dd93c9e78d80789e4b19f4131812b1e47169c723807a9e43169c78fcf130f8d0fc61f88403064d3c7617782ed00453c6e72385a69e3307d40da4f17804e07f474947698fa61da278ac15102aa0c9a789c7d30fd93c461a080f89e1f035c24047738c860f2c3b946a78c861a9a786c09d00450d5617583549e1706843a54f0981063c1e02e871f8e3e204c3834f0582423382781c311061a05ca780c03b1dff01e477ec715102a1c2402e4efb8e3a1e2c3dcc7b908910d561e483548cb7190432d4ef9872202f277bc05f1deb2034385465f8c82197a779c7210fcf20543f34e698c8239a2778cecf05e53bbe1a28e68869f0b8c1a7481b86220c340b448198f1a206c40c4eed80ee000c0824eeb8e421e6640a87989dd31e8c3f24ee79c961c4a772c4131dbf00bc76f80769dc711842414ee1882601e476fc41d1dbb1c743c587a09db70c840b44ecd8f4e20343914ea5889e011403d8e5101051dc640887708edf0f3414b47018e021dbc1794e5b82de0bca3a8c3cf0b91080610083091cb61d4239bc3091d4a1cda179c2e105e51a8e32186670d45203e187829682df3b34407416b82d60c740b74ed982f63b5e38a8ed5902a1cf2401c6310a661e4e30886828e071c0c3c947df90061f7a769c6410c5e0ce432c4ed18a221562767c78f1d9b205c3b747738cd61a9a382c7050ee60c22765c1e70b82156a764c615064d3b1e2a6832686030ba41804ec5849e33c24a4c24f0b4d0a7633386a485370a6c18d829c9287252424a89428d13069c0f546858d1218043424ec38c8e034c23084809d830bac1aa4ebd8c823af275fc6330d0d27961848e5b0f1914f632089e48a6f19140f185130aad104629b86030a791036208830d08193af61a1862d0cb93aee5518b170da22c6a75cc30d063608a275bcaa9165e1ad45984a339466123c51d4eb58c6a14ca759c0f902b20c9a758c33d030e03e2757c40107de0c9a3f1c79f0aee1bfe37f87e29d5b3a1c755ce890fd31fa43cdc80d0f353aa619f865e9d4f12843ddc799102a1eea3b0c28706121d84752c8110eed3a8e32083430cbd3a8629085df16453a7e19d834103313a762be87e7102a1f824b3c6010c2611ba116c6990b95089e113830f0459258e1a1865c92bf258c4af8967091225b274dc3450cbd27961a2865c93c33a6c4f289eb0912278274dce9b13c6122c4ef4e9b891e12544ee496392b6258c245895c92b7123c24a895a92c325ec4b4848b12c13a6631586569d2f036c27183d10902184c3534e95805a094c749c0791d230aec747c715102a1d92746c08d011e01bc03680db079a0d040e24e8b8bc23a1a3a9c8130ea53a2620985210056107a37ec0790e2e1bf43cd841e9d0f14842d24e85916622b42b688b09d071c64740c7f90f8939fe209852b0062107a73ec02903f6017a3adc6ff0eb539ee0188413083e06e473cc79f0e9b1f4c3a64755902a1d5273bc0451ceb09f40424e73810a392672487549ce307b43a5c02d0e9601e2737c67d0b5139b6020805e9cd709dc1194e698c52196a733c03103ee14940db4e65803e006c731c21f00dd39861a182229cbf0cf420747a390261e8a72ec5d70b49396e40d87729cb308440374e578ea6204c3894e55808a0212729c21900dd28a62a08a289ca31c4c727c8130e3d393607783269c97204c3964e49902a1c82723c7ed0fa61c6a3a5c1b703bf1c5c056c80d0e95028e05180ad0045071632281df064d06fe0df81c500452cb60f3855c93fb27fc596856f13f927fe2b0856513fd39162b08ade9c87077c2ab4b059c862c142b38b069c8715b42b18b0c9c83034c240420b843a082c1934e3f80aa10e271ec32906c20f822a1c50d0a85) (ReplayFast.packedGroup 6 0x42a60058428a14f011c0c1815502a24296104806a90271c6c389875b1c9e204a851c00b0109395e72b8e6aa1432044390871500f5427e1e98198a13b1c4c03e509b8082172429f8428a1331be437b90978cce1aaa84ac3cb0cd61aaa849c5db1e2d3fd628885568fbf11547fa43098fbe0c22848ce570465423e046804f064d42362308480a0831154820508b83fa017c7f4841ca1131ee439a8104a10f406c3df508589520422841c4a30981393607b8e4ca0ab128c82a50818e3a01da83fc42720fb41ec20e50778a4a41da83dc7a30f2d41e6292841ea0ef107c2a087970f4610a22bdc4d70aeb1f443d441b18af606c42ba5075805641ce3cd9028a0e3002c040506f8d323bb2836c52b034216a47a98232a0d7013403650698f361072833c69909c9419606a80d90045418e398872501054186044905f9c9208ca82ec6750bc616aa82dc1a10465416630b853aa0af152c219505589e21302829c6750bc6169a828c2751ffa1c840424ffd8eaa09d47fe8778a09f1c1c3d18426a09b09d47398eb2a0971dd43f25049882614ac7ea5043a08608ca823c7bf09814116198806aa0871d743dc5041807639d281fc12100f540f613582de8a2b06a428a503b880a066281cc7d90fb540de2b7805ea06b04b480550338c263d223bdc5fd03f21dea818c283046540be389807aa05b128c3dc502b805e40a6235841ca04f069c0115025825a3faa811c4050bde0b727c1c12d1f05408634c86f4a03f03bc1044feb806e3faa80ec7fb0b75406e72584a9020a00443ba50198a8210a280bc429202b16ec809c7fb0f55403e01a900ea02300ec02e500f842201aa806c349046d402e04e810e9fbf0fb47ef5009804e01da803c291011d4016017841ca007082c16e500188ee208a7ffc54b0b913ff600982329ff700ec0414ff984b63d022a3c0eb01e60c9a28ac52f0a8e14527fbc29101213fd601d8ff3850602127f8c03b01093fbe02980929f07027405f41eb8a9a07aa7adc275010d3ace13a82349d1b13a4722c66b07960d5a71ec27d1ca927fe004808292b709f42de48258a9610da104c20904360c9a411c045084d205e029808c902b00ec3898e4f0109204e042800b0465204613a8e54901b09d40424201804e08023f1c4130fc5202e0678eb29013011c74645cf8c12173a241c0d30905201e2098f828dfb104c37e46518936256a2a1c63f0a85151631f8544883b104c20e44218826108220dc4130835107e209841e8c7718ec32846938c7a1a4a347c63d0d1d1a4631e8690885b10542164425882a1092215c415085510a620a84288ff3158c4ff47f18ac63912178c2e105e1109e20a84268f630eac71e479585d63d6a3c0c7950f011e2e40887b08e572044395475d8f161d723a7c78b0e9d1cd63c587348e531e2c3944779902a1de23a4c8150e911f6640b88068133205c04c47d3902e1f623bec8170ef91f2e3e988248f131f4c3c447bd8ff2208a3dbc7f90f791e9e40687a68eeb204c3ba4015902600523dac8130fe11ece40987ca8bfb202c2fe47b1901217f2224c7b508911ebe3d984488ef31ec422447778f6e11223bac7af08910c263bc83088e571ddc18446fb8eea0c2204cc72b0131005637d80149cab113c72a4eef8c823bba787c4651e1d0a76321829c9d9719147654ed18c8a3b4274bc6431d2d3a6e3208e9a9d33190474c4ea98c823aa24b1c64112c50d76175835c86b70bac1ad46ab8c861aaa352c6430d491976320865c8cb3190432c46578c82195a354c6430d5115663228558965b1914596455d8c8a15722aac6450aa9390e3228e428aaf19142ab455b8c8a156a0d5c2ed035539063238e4088ff191c23f44878c8e121a240c6470901121632384849e77183c79d4fed8b7a13643fbc7f70fa31fe43e84feb864e03cc17c80bc9fd31e643844fe181e23eac10d82091e2a3f840c94fe788ee112421387b1102a1e927f2c289064d1fee3e987fa9fc71a342de4fe19e2a0fb41638327009e022a7efc3ff0661032e02284150e121c843d2805d00be020c042842701960ee40e982008dfb00bc130852b0df93f76384872100ba020c070813703290cc602483309fb7093c03c4fd987da0a3c16e433180960c9a100cf3300ba0cc41004fd7849e01f27eac41f1fa71fa42d24fd19a1e148468a4fcf891a0172388c78b0e2101d610f807380e6005c03a4fcd8cfa130a7e5c0411e653f2607384fd03013e260208fa48eb31d641568f888eb311143ac41d1842e0c9a0e4c1d1003607227e3c0510526023a7e2c15b064d3f0e09a885e9f0f0884193477b86121e543bd4f5d8dea3d7437b472f902a1cba3a0cf870e813b5601080c28f833b543e04fc18b361664288855c9f7f09a40e84fb182c23ec26b2cd6519c604746684d65824e04846b24fbd83fa018a7ddc7090e2b205438a4fb987be19d44754fb79efe238a7c7c0271f1d3ed633a8e1a9f4f3e9c03b47c58f8a1fe43ce4fb3892e13127d8c10f1f5f00740464f378cfa169a747c02703fa01e474782c09407009c79b4a01940227b435c8a029f5b3a3c15e4fab808e00cc0354fa98d360a542e54f9987863e640b8435985d60f241ac4fa78e2a20543848fa581ce01727d1c1290256048c6654fa18cfa23aa2e7c6110ab2173a7cfc8ed11c61ae44744f9d89fe130a7cdc2eb06b1)) (q (ReplayFast.packedGroup 6 0x2bae290852317e1257e7278e548ca3257c3288aeb092212345794aeb95da125c57f4651893219442498aeaa46315fc76851a3806e030405f82e9234548be1988070a45b48b49178ad30ae22b7a917c56f0ae62b52916c9d913b615b44ea51ff88ee341a6b8cd711bd13cc634c8f309ae311ac67d8d711b46049c77251cb82c23d0a76fc25b0bae169a6f7c13709cd35c667d84131bde35c40908ede9bdf472c81a814b029e351c2298deea39733ec01791cb0e263f6a8e5d1cb1bde128c2098774a39733ec01791cb20e61c5a8e5ccfb23fe472a915c12109520412914ce83098147fe08b91fd19f5472e8fe91ff024e35c48e58da2a44f01142145225879a0a62838c24304ea0af43b287630eaa393c8389168a29309f48a452238232096c03d40d981b2033c036522180960a5a90fc1170179487601791d4a4373a0426352198d1a136290bc7b30f2d48561a082289e373c6c03e5213829e139a908c7c509891f3e22584770f9d483e07983ff03354836235920b883a1f14260520982960232903c14b1e853fc6013803b1fe2020c799805d0772032415281d30401481607a920385ee02f2900c041084d47fe09091fd805e01da8fdc1e70aad47e60118f1d03c20c9a348c34501f10eee1dd8690a3ef005c00f81cea3eb0a548f9c155012147c613b8234a3df10fc0268824a3db1bdc37a862912c546e6016852323713e6e1df8f9aa3d7014c04751e9875e0f8a1acc10b06b1479e8f389db13ae158c4ea51e7a3ce15c42b58ad0a3cf2b6c2b28ad4a3cb199c3534f5589463d528f1c02d217d47860008076a37f10548df45778aee1bfc3d551df87a21aaa8eec7750fca169a8edc1a503ae08ca8a9d153201542de2f590b6a3b3013c75751d7804e47560938076a3a71d5438a824f00f200148068112a3a3048425484c0a39f112474084bea39b04b48e5c14f201547263208592a38f055c04651c5a0aa128c8a651c384de02428e0c40505bd1d3e3a787eea37f45d480c409981321bea8dec1a1036d46ee01391b98b4a46de7238078a36b12a43bc4ff782ae3fda8d9c15709d146c67278762a35f09d472787531cea002c8b44fd5882614842f08fd4a35b090c01d8eb304ea1d6c3938080a35700ac814504d8486113c82651a98f3210728d3c7290f7146967279154a347026c19351a1a2720b0c0678faaa33f40743bb519d8016017a8cdd0d109ad466613b918ca32f1784756519588d645828c9c6691f35464607080c2a2e71dd48b9518f88ee135a8c6c7b90e6a1d748b14e799cf206da745c2431d15462e015846b23133e043e2841ca30f07b416c5185889a1de28c1c71100bd46067f2917f82ca02328b1d163020945f6121917ba09616928bcc0310a5610828bbc045089e020a8bac7a70f5d45ce3df8f80a2e33e043df87c31c961e6c0828003083945be3949102a21b039c886516d89ae11c421a516b84fa021a8b4c2430465459e13a8232a2cb08640e65161a2c21072404c04d086e202421a5163801e08ca73ac4551ce945863e29082a2bf19d427f84c68c770cac31d515d850639528adc321053145662ab8438a2af19ac1e586a4a2ab04dc7fd51538792044a8a8c7b70f5127964f283e0a29f0a0c830514d9d0211228a5d08322061ca43e451498272115404385bb0ff61c9a8a3c489084d451609c8ffaa21b00ec8864f8188d63e028a1c1e30a2606aa8a0c52b1cb944e60238fe5041244e289fc137201544f60ad815f041244ee193913981ea3eaa89bc0db09091eee20e87bb09393e1e1068f86a08f12a488d84f51c96411a89ac4af226711443ba5127808e449c89647cf823212bc09d84d70f9a1f3c39787a7020a00242134fe5811a3f940475131824e444a897c293052a0c9a896c047201d44ae246817aa25305940b38326a24f023404780f501da3f961e68fe4a24b00d40238e58a24711947a4508389ea420a890d11f1f11413e7c48041089611dc827511f8e121c54804478183da166a2fec7810bf94476186816ca23704ec2578104a233013c0288326a033113480c4fc582be3f1288bce450229445672284ec8e5b12a409c81050e5a05ea831c4a90272418c0825113882a3b7a888c0f50661443e00f81cca21b04fc27c9103221705ec7a68724a2131c1c7279102a20f03b4193510580ae0c9a881c453027e020a880c045089e04e408c8e518106394403b50ff81ce404287ed0e700ed43ee1278806a1f313cc25f50f78a96165287ac25300f1432631790c8a1cb439472a50f388ee43a255fc541157d43c6019806ca1df0cec1124edf88d63b7a31bc0bd0c6e02fa876c1571e8543ae19a8300a1d311342a08424a1cf3b7420f50e58e421c5403c50e381e2403a870c64d0bb215f286fc42921bb09bc29f85c8a1b71e9c3e150d988ee109a86bc2472063068481850d58482434e77d8f40818f009c06350d18ef21f32867c617090141de2269076a19b114c7f850cb83da017a864c3390cb542c68588fcaa18f10a47668e54818f11ac20e87a10e3a3fe2060c0c700320302862c25303ea430e7a08fbb1e6543061208078a17f091c03c50bd829a3faa85dc02703f641e47f48f32a1733eec03c50b79fee0a447e3815502a23c5410583ff05b942d60a59034a1670f1c3ca50b19f763d02857c247215b3d04855c7131c9e1f7a478c47711e1) (ReplayFast.packedGroup 6 0xd472c535d822e444a9adc3450cb53f3e01790c09c373f3c2134d199c3634629acc451233d4d5e2359054a6ab00e46b24ff19dc21e5c3d08e4f0e223fc270dd3531c353f7601d8fdca6a711ac9a8c24f1dc102960528022a0eb41d438b534f8076440a9a6c0391f494d2e25184c2a693049c7bc534784b6201a971d2e30e2d4d163d093438e223e22884c03b22123e929a0c1fd23063a2299fc62d0cad437e86f8706a30f09bc8c34f8f804e3e3c7dd90c0a67b1054251844b0ee94cee27086a6a67301046b2533780821c4c99ac7a31ac94cce229916c9cf339e420f52bb827e114c27a84a325754cc604e8114a65f114c0415183a3061e82996c45310194cae2fb845e885b11dc022841508aa128c27887b908921de439487d10f4a135421685b501094ca602291bea267128c89953278ba61692992c047200d4c06129807ca167011c7a1930125710bc61c690b282df0bc40b7863aa1b302740864fa380ae409a6b2c44b21b1189e31382f28a873e8c6b241d783ae16c42a1532381b605ca0efc1df23794c8617d81cea63f0f1c14b46258c4a0bca402c58b1d450bc631082f08dd31ba419f8e688e071c0c4024665819e05a22d9c6290cad0eee2d986bf0cca0eea98ec24919fd4c6e331834e8d270f3c35446618d6a19843495319874a0f1c1ae5317878e172a98ac15302b24292989c62b0a794c463a98234a5971154965530f805e42fc76e9178a54f0f3c8f24ee789524a9c773807aa61b1994349511f804e00ec88f805ea61310ec412462f8c5e4c22982d30502094c2e3ad8232a6130ce432e5307867218bc18050df889e437a982c4450105428612090a0a6071e6c3d75301879a01b403780d901ea076c19352ff8c9a13ec48b52fd8c5a14f297dc69d02b213a2766cecd20311fde2df87f709a94be647c92f79d363a8c03952bba576135a3eac7290fa94bd61c9840ca31f128c8c752f3824e01ea196c2bb065a0af2978c1a11cd543d601690f4a5df081c2a78688a5db07d412982c0a5d7014c21b5269807a49a2974c03d00b54b9e0298022a363410413e91b0a51f20348d8d1b105750426254834b0212003c94752e587ae04a47e452b787b24ada971cef51ef94b860298817086a04dc23884d68e031bec3138700a5bf118406152dd8342091c2dd92c304654b2e9658084a5b7013403752d9808a406296bc0e103014b5608b807aa5a70a448f552d184760b52967c0f100e54b3631b846f017d3e3600b8f8ca5971c9c3fd85bca593007c29b8436a58f11342145015889a40542144aa7954e1b0458752c58b764b0e3ae87fca58310f495fc04d086d4af622e89168aab14442aa52bb8faa1ca40414107895204e408352b9808e023a7f9c7071c9e3fca748ce9100f54ade33c8384a56b04cc0cd4733888e0044084834b0e661d6c11b41098696048c084473b827205f439e873b0e5e393c0438081088a002408252b382523d1a958c2fb038d4abe0298824a55b04c47d852ab82660ff41d452a9813603b406152a782420412952ce8300f53fb6046808f026e09bc7f652a3830a205a950c67d1e354a7e0ea8544a53b00dc17d81cd00420bb40d38fea8a8b14342a2529b872a1a12411c44f1045437e0228e4f0f46437c0425299849a0d2c94bc4490eee1cc43ad8f8aa2df4004022916f0f594a5602084770af6109a949c4a9023a0412948c12909ea128c7e6528f9c961d4c0838231238704dc8e1516d89461ecc72784f5220604fc01c916c90471e8c72780451046020c6f7c4711bdd476e8ed8542a17700ec85d4429808210a2946c1f500bd4a2e744852125094486013812722414a2620e87c5097d4a1e0468199009e01441f852858f3e3c4c2d15283824e462a940c46101b6120293fc14b102d49f6093927b8986420684087c8929f039c4a7527982423de293bc157102d49d63e192738f36106a938c3f3041e0b7a937c127245348a403d510580aa4412936c161022949ae2fb859aa4d300fc38252678042006c0614ed5806e3b540e74a2b947e1264515526586ae044a931c0530869102e19e840aa4c30c7418680f8a4bf21c4433848b10d1443e00b910e9dff00ec0138efea4bb00dc061925b8042073292cd10f00d5495e227882280cb019438b525583da018a12ec25d00f92ace23b8ab2a46f18cc3414d4789c229c61e886a8943328646a285211a8d286629585231aad02d605a80a700452836240865093b70de41bf836f14e1260e4c1836b13020d844c2436b93060d941b58a0e93af48dc4ed856713ad260e4c18a0d06ea2862929d23b049e093468051ffa3fe3412928c24d143749445108a1506c2286a928d25114320db4507525186ce0ddc5064a25956e2aec2cf8a24a49f0ff40cb524d80560172925c02f00f13c1e01d8f07010949260fb89f2a48f14ac2918d1ea48b148420f4f9b86b23e6c0cc52439dba01f2920c03b008a317287ec02f21f948fe06b80229baf098c1308dd6958703540114abd8a5633ea4abc03b0101254e55e8ac312a6123c4ab4ac3892612445664abd957a254424d8ac2a47b01142278088951b0e041b58a8ca477096c12a825919e548e612d8ee08c77188431d52378ae615a456d4ee1805e3b8291ac6450c86171a919c03b00bd422e02a84369dd700dc05e4aff813602f2579c02b21152bb620d8eeb1ca9))) (q (q (ReplayFast.packedGroup 6 0xbe406054838696218aa40c6131e9213b2a3fc26f2809514e12c84a928a551f6323864309d551ee7e391f505d20ccc847547984b219f42d5547784ee51d60d09042a8e70bdc1a354718a4a08f45614f879f0e3934039546f895e1de43f94f358cea3d9a2c9c32703a23cd42c9546d8cfa048c261546b9e1e10e29ccc03501ee4e62a34c1db0449519e1e08408a8cb107ca31c7e90b5151863d19338a8bf118472080bca8bb0084775545b889a1dd28cec02b1cfe14ac12a81f50f4239e4388919ca8b30474a2bc4a92315515612c94538cfa4f92a22c5e309fe5112084c1230211514678881cca437486c3ce544f827612bc26c544d8aa610e2a25c09d02d951263cc91aaa88f00ac7c4544587be19d436c54438f421c447be42718fb209c2a14c1ed0399497607394288303119c92e411b823606023c3c3d90f0d51060e68021018950fe1eb8277047e0af28c8c17b012a4642a1ec6870de14076226901ca877128c9af5439a87239fa9f4d3e90f3d50e69f8879ea7f317849fc540d81ea503299ac001266940762a0901ca86f0e640e6501d8a42175c20f8fd30fc61e7c152901ca86b000c7259292a83b1784a0e54338f3e3c4c745518988d612a408e9188a2b70c748ad54318f3e3c4c2d5542f8ea645a2a16c52b1cf150ae30b85329b4714ac2908da2a85311ac3dd54278ea608caa12c755046502860508022a8470ba417681cca8430bbc17480c2a83f000c949541d84de4fe2a0dc003208d506617482ed0c0e186429981cca82f00cc076809b017d50562a093d484e70854102832684e309c413986faa8270d2411c53ff8a3640e27c9c131022505960b28f9327fd50460058d64a81f033c193540d85f23baa7cbc2591f2d502e1e483a4a8130004a03c7a32031037e076809b01bd297e13b8a5ea80b39fc3cf94038eb65006124905aa7f3148412193f9000a3f4a8b8c46b095204748b852998952048c94c53ffa70205b29fec79f27f73c4c9f553f99d163d4c8b453f788ce106a9f9c3c70531059601a804702ca4fca7c9c035008e3e4c7e253f58042071a9f9cf93064d3d1e08d8f46a7e314ac9f4c2551e264fa49f553ef84b23cda7d7cfaf02294fb67878022a7d7090c2d253e98eb61d348de82ab20b5130625484c0a7cf46f43a785a8a7cb175c8ee478784b2178c33b87870b4d4a4617d83a28983047426046898f7e4a420e8c20703a115362a68688a7b309dc12193d8a7c73c4c2d453e1827612bc26b53dfa52219f479053dd8fce1d929edc09d02623baa8cdc4a309ea466a9ecd05b1ea645029ebc52b04aa1692912c817244a47aa9eac2770b754f4e1e18406a7a304a427a92910f823d1a9e7c4ff07b605f29e6c047006a3c729e5c04700a6110a9e4c28d01220f0c16d53c785d20bb40e74b2d965a10ec2ab491d923a247c2b38920a78b4cc409a53c39d0601f28bfc04f22fd4f06254812109854efe321864702ae13b29dec2fb02664eee1fc83a8a77301447f253b7851a02429dac053102e05447f253b38c8a191c02984389b7304ac6dc53b188c211ba76ec07d1dba1072045c28d02aa022a9d7c4a9094631ea9d6c3ff043a0b7a9d5c0f11f552b0e0d08e78901320248f5828d0512205c023803327023eac78e80f522724e1c3228438901347ac1468817264a011c10f821b101201a421b84351e76036c0e248098436087c8f5828d0512205c99280471e3a20249c384390c8a14dc5615083824e420a9d4c44d24014e9e2578774a74b07248fb82c9011d4e8e020901885eb083c17a5181808e46029d0c2ef05d6044a6b1c1211ac54e7e2358ee0a73b04dc34584d8a73705840465399842a01aa9cbc35d078e023a89fc131227d4e5604e8131006e0bec06253939f463faa9c8c64d09414e3e0ab8090a71b150480a42f585ea07229c5c3a3025e0d72847cf15211d4e26028808ea70f191c06d8326a70b0e8c08583a8a39319148e453838266151c0c94fe388a23f8a561c047041201a4561538181da3eaa9bfc21105b143f609390fc88f7035c23d4e79806239e2994c44d26514a8613192a0a0c70474831506d849241b2396c11d0e593ff61218ffc9dcf0484773529588964a524edc44f22dd0dae4ed836aa37309848dc504d808a413283bc03120ed411e08e9046a6fb00ac7d2495b8bae256a241c6470905398e2208e6285c300a4170416f865605ba083c11d020d4bee28392fa8e67004c3995001889e40029bdc243232d375e12d8dd6a40b00cc9025079806241e2986c02920f13ace1218eb2a553110473241d78ac2075a330c03325510ec61d88660a44f113c91343b7876e4c3294fc565253d1a460698690a6f3053c7964fd39fa6107a373c6e71ddd3c3e3238f0ea6ef1fcc2de537585f607229b9c93111da1b1c499537187f20b7a72cc04d087a39629b7d0c90b254db60678170a6d70f7c15e53698bae16ea9b3c21900e54d963f285a8a6c7128c26b52cd843206aa90cc4f324313c6601b8f1888f7034c23d92cca10b00cc0788f8285c70b9c17190848ea31d442e352b1806e4ac278cc2fb1f46151c77542e185ca0b8478c53618bc21692926c0412499450612a9140821b04bc1a8814d0219407e9b0806d203e01ba9b0c04b009239341048072a6bf13e423b844b09ad3d46026843d1d9b00cc7a84e77808a113c7668e769cb3) (ReplayFast.packedGroup 6 0x2c80c4cfb8492093c67a4b858a465612508ca11138a06cc51d40d381a612125bec26304c2378a519d32526a62df41088a33173a2e7c67d4a3396fa44b407a80ed04224494019880926a64c949c092b91e860a24146958d0ab6506467d93870bfe182c3208b8d0a6614842e9854126ea2c7c5908b8508ba0b141268a32a70355245be51bd8e9a44ee12491bc99f7011c7d5938101ea3f92259c4b308352df6992935316fa011c67e947f011d2df64049325008e00cc73192b90512156c208828d04de4d4ca028b7d16f633dc67d913b0a8214842e982c9163d564e3f987f50f321e9c20f800120311f8e2e987e2ab232dc45b7832696071a34581558f806a071aac6c047172e2e6c7f2558b8c1606aaac4c79b0841561e3468cfeab0b29144e3856b14911f3e27c87ce9ac7049c6b1551f8296547aac1c68d123544ee9c0913aab031fec2db557f819e05b2abec115021e04bc1ab557b8c2e155aabcc4df090155de08a810f07120e2c16f45978c8219142ff860b0b2d3b263048ec895b30ddc4c549d982660bec1d049d793ae2b7c56c856b13b114e631a846f0c2e14e2abac561244d55ce1cc80c2a72313ec9c85571808a41daab7c20f04060c9a4ffc13913fe4a4aab6c56f223d55ae026843d086907968fc81e5064d55a61258d18aacf0c3c18682a0aacb02740968112aac711147c5556182660fe40cd555f8cf23d52aaec477160313dc3468b00aab70efc16e4fa78076049c7d3555988a63c22aa7d2352a9d555e75883a8aaab027409680bcaaa73fa48d553ff80d63f7c16f51db8f421c447d24673a7fe476a1a6c673069a0e12921d243083d4446019806f222201caaa8d0c90cb618ac0e6554f864e54ec16e83c50b9555367248234a9831e8ca60553b851654eaaa5c0470066398a8c0d18106220c3489c554988824492aa3c131201555163268ea0aa87140c22f55418c8a19042cc54cb805e532aa9fc3fb05bd071e17482ed038d545e1fd9516aa7b03b482252db887a4b6a2cfc8f70b3e23eaa9dc28f064d54e62ff8532a393013c1e191c8aa6f082c16c553383f646f28e4d1c92a6554d61f982dcaa6752840e650738e2e00bc83954a185d25282a98c711202154be01b82fb26ea4ac401081a91d6a0312a96c1a1046d54ae9d495298f461c4aa93ced700ed1536028854c823f047c081c34b046e003c081552581c24b7aa91c68b1f3e1aec3608916a87b17fc3048643287954860a58114aa3f04bc0c9551d8bfe182c320853b0b21258e84c91ed12c61804355551b8a42174c7e95519a2665242a8bc2130bea0b7aa8ac4050bf20b6a9c6c5d3271951be2ea946ea9e304b4a78546f88a251bc7f146778cee538aa89c4af20850bd613282f4a6234c448d555118a5651926f8c52b0a4237c2a87c52b0a4235c2552cb0b164e1b4c552550d8a96415c84585c70ea2120430986a697a32f3c5e88326aa17114c3ba55098cea538aa83c4dd0b8d165e29d85968037007c00d806caa0b112474084c4aa07184c34152cb8d1a4b2aa18d431083d2d8e5b18b61064d5406306846e8eaf41a43ab54ff8baa168aa7ec5d30b453c2601d8f088b9b190c2e654fb85ee0c9aa2ec2fb28b953e6010801b018953de2ea94f2a1ef10ec87b54f58baa24aaa79c675125541d683a8f40a9e302747f552cf88824b3aa2ed45d256153be2ea92a0a9ab1414a6a54ed8a0a117aa75c26f1e7153a622094e781e201d2a72c52b286239faa71c5d50b4d53862ea8fd2a9bf0b7416c83f904d552e61fc94b8a9bb190432186f6a9b70d24a6cc13726614dd613293749d0f00bc74351b7849e3d02100c45500761c4c38b8e4f1dea020c042820100b93a1e8db8e86a9af19bca6b93130df1535e33784bd09761be497e8aeea9ab054c0cc80d309cd534e2fc94c6a9a3174c75653bd84ca4ef2a67c68b0de953363cf87970f423c4c3ba871d0b5212d403e54178bea152ca0b908b0a22082aa65c45529930a0c40954178bea505aa63c50908bd204e4098078a98b110422f54c38f2a391437a54c18b2a14fc91354bf822e04dc0cb54bd887e4b6aa5dc02f2975490e0959242a97711ac0958edca973099416f52a182564a82a5bd035013a05247f554b58242447aa30c2652561505e2a588250b32422c02b8655064e1446147869b0b990ee62cd85990a2214ea142c13704de255a100c0c907720a141005311a8c21e5a84ec34b023e4c4484e461d805e41d47ed452f8a6214bc30e5191824e3e7633a8f9ca237446c09d9190a16700cc85953dba766014c0198f1d21654b7e17d93daa53b011c7294e1b8082386a0c0c5170301198678792df09010c06099929c81bf037c23f860508c2505c3308133060152ce0fa806521e916e694f83b10b7144ae244912aa96304640bd534b89ea4d2aa57c34b262152b62e98e86a48b00bc922544b8136512aa55c6751e3552a622593a6a94f06a4011536b8bc64daaa52c1e70ab5446e08c911aa9470fdc37b54a186660c9aa4fc5251cf1527613388a49ca700d47295359895e4d62a4dc053086e52668f581e72449525e89a8796a42311ac908549588d612a4091867d242348448d5549392ce3afaa48c797235552368d584a92919523e04f846e8b2718742988592a91b516c3cb548b826e205aa44c471026e4d8aa43c08d003a02f41998192a90b)) (q (ReplayFast.packedGroup 6 0x581609b903495db113c23584132c0a2bb48ba9000ac0f139c696560588d6128c576caed1a5a473466c4aed84de14845765221806a488403556039d6a18d430b846eac0335d46fe81431a9550dea1b81caabff491c67a47938c621e4c29d55ed80320074037458b81e2162a402d5d10531162e22c8f5100e6076c1648b35100a162c2f4829f21da3d0c0a8848512a53ade4c6898304e5201622c8f51166a2014af68311090a43b475b8072abdb191c03995ed006a01b402483312bfb186c7a44eb783b62cd41648296900b11640398eb70bda20144a94eb7966a116403982c91ee52cd61e083cd03312cce5998b351d6d57eeafc9372966b2ccc59a55f9abf63adc59995f8abf71adc35f86b1155d390630b8e40966b1b2c59a4b338da21aec59955f98d6e1abc5554b338d8e2ccaafbc3190c361202a33c07303260b1c19d9466abeb346c0228cbeaa2700bca894abd8a422af2a89d51300f957ce130825b1bb157c6290852319e957be0238296abdb0b24a344f5b8e423d6a9afc1db07e1485e23b84f12056485c9b1514ba106049c8a587c900021c748ea45759aca15d49af55eb84b609d440953c5a78a0442af4ce490471579e7278e74abcb1c4c99742018e26393c8208200abc74e6c0b0913d00a24fcc04855e18bae4fbaaefc62d0cb954061fd86f4a9e7058427454778bc653ca810c5072041252633a8948a3b746ac015803b23b54dae12d92f30e363c4c8295265848609d482993dd26d541c61ef90708a27009c03e41e383c6144c2ac502780f64f8c38d4b1b847a51da2bdc45308ee15ec92b498f813a50344c68983006a0cc44c780ed204e0c9a4c7c09d12ce4b7c932498d8bfe54024c1c61b0c0e11ba1b5c98306d62c6c4c68363131d2c6e1b9836913252ac6aef8ab1153e1afc58d425184a2286a558c6bd0daa2ac2aefc6d10d9e1adc5515321806e4c82aeec4f1171d034606780d10119576e35788eaabb3548c48d55d79fd241e2aeac24f2995574e33a8f26aba3023c1e6808ca65f048403b488d80764cba156c899111a0ab44444f8b84824bca3aec7350eba3e2aa90c2eb05de5482ae7c6070c360ba4177846f018957360028e6aab97181c30d803308de5082ae0c2eb05de5702ae4c7a3244d51c60fb9470ab8f0bb417480370399571612094caa5cf0bb417792e697ef2fdc86b8c48a84303c4a1055c385d60ba41fc826507412376934878c91af235c466836111b957060a78114ab7f07d47e555b796d604e4adb55bd8ee2207a5dfc277177d311e13b8c46ab771aac377478b88d21e2a5dfc275177d56e6724940091970bac17488cb11aa0db447555b7826e0bac177811516dd56d617582ef026e04e408a8bc2ab1f0844ac74fe1809a3f82ad9c32906c23bc43d855b181ce2132ad7c8d9119e0d844714337817e0cdc06255ad8cba19429f6c05327d956ae0fd8062a7db498c96493ecab0f561c67c4f93800e01f21a9c09d06a63e4a457c129115d56a62e98f24ab4f3cacad155a5a2661c4aad1c6f90dea195434e8326ab43119c9ca529184ca4a4233bc2630ced567e28b85a2ab3b1c6474084fd098d566e1a493c4a7ef145c9fb5407aa3652b400094070fc956660168c84ab2f027409a505b848a416aacac03704ca084c17d9594ab031a34ac087aaab2b031401092b0ab1b0cf407c5589a8921e920e3c1c704262e5aac2c0291f49552e1268232aa931ef43f55517849601f2a89d5890e2d4eae2ea94aaa7030934671532582c2139a96ec2652a2d4a561a48114a37f1ea43e884d4a3430584087518187a60b7a89ec161266144e62ea86750d1a2b843518ae2a25b02747c94f9d895204747ce51278082449622691bea153105425190a7a2ea4ce260cce8920f64e8a5fad07b1d1128ce33a94fe8aef15042e981fb0a4615dc96348af8cfa131a404c50319dd1f3e251929482cb17543468978811705940459325146630ba045c08b008e438c3e747f5889a16ec3f987f50eaa1e9c85482328f9f059451993b3183e11345ec860b0bfe022c10892b92a9609bc5c48c2b0a664dd412785410ba6306489285bb024a1fcc7eb8755000a08ca0b2c1650116011c87141658116084401a81650abe5064893416581160844519954b184e4ae47a18289051a0592045ca33264a022c617808b14664ecc60f92b92a9609bc5fa8c2b1712150422685d325b9022e5199325115e30b404588af14664c944048e2481bf1d3c2d2408b915e28cc992808b1a424c945198dc1230238ac06f87cf1b1922be45780471fc300cc78e44db889a1a3427b847709b522be04588af101228cc68d808b115e037c0458809146636ec6f28d87005a046495c826f048e416c3ad871b1fad037e95c8f43051244f2045d18100662024023808b27563f84104821b214e037a12ec02d04b937a627c9548915f00cc5198047115e339495c8f431cc60a2414681372272347c89e917f19a644b468e48af806620245198047264a4ae47a18e6304de0a241468137227246842ad913d22fe37a44578de71b7a3624016824702324e02457c541115e091c6cf912d1ad937a622684151bd2362ca898e28aa9311dc57d55138342091ca8950cf8a6e06ac8678438a8ff2c6c74d896ea25b12bc896538180fa449638d87130eb61e8c89252c5a58a416a896c47726be15d487451258466) (q (ReplayFast.packedGroup 6 0x2ec4af41cf806603c413780c3017a259c0c78133025a48dc1ad8a37042208640e7829b1da21d4475b4a37a4a25014679495f86620f041e6819292ab0ba419a8f14901f040c22b80f11d9a00ccae7880f00e6007405f83cd017a263419a8330901f040c22b850901e23b34019819328ce007477c43a9856a221a1d0c8b1116a167445642c787420ea4334835c84bb03c409981928443040c22b85090442097422d85051ea2203c04582c712aa257c6138c2b1c621754717828f0066407a4afc477089610542ef8d5b24ae128c8ba49559c52177c71642c78a124bdc28280f1058e2b7c2498954901f142428292f70b160b1c23b8e29101e38b22c5c58b1bfe177c701480f8c9a2b7a2c5c5e30bc238c2110c25d0206115c22d85050a123d44a7382211a46347468185e308ee0b1a110c25d0206115c2828f510b16300c6038dfd01e23b3423b8073008e012c024821904420c9c24295f307820f340c990350266580413689b88b17040c22b85050a1209bc2c58e2d0bc603c403981ed04323a546f3458b84ba128c225847704b6040c22b845b0a0a14247a88ecd0072011c16385e320a2356a163cecd00921214560425d8206115c22d85091ea209bc68d8e2704ba03c4a7380731bf607b410c85e31d2a379212ece2725ee388c0b9c64d0bbe2b7a081cf5104de162c22f844102063a7c0b98c1f058e203c8098e131bca04ac12e860da8061c6a163cf511d3e05cc2c5845f0882388c08190ed240e3d0c0458e211b0e37ec278812104b617844d38a3d03060b1c407826c82e73a7c081858b08be11047a8817321da481c7a18151090a011cae8808b21da03c40198fab101e18341638f1d03b609b45be908f06760d0c19a819b0ca2259c75f8f9b14361be470a8fb508ee28da163c08b008e4d549cc93fe82e73a7c081858b08be1104163895f0e262edc40781731aa23514523c12b04b9257e74f82c70b16117c2208d57176e040c13787b515da35644af8d4b04b6178459a8a472027203c0b94a47882228645838a4709f609b41fe8d5a966b03c40cd8b35082228645838a4709e213ec1368d551ab60e7c8104b3597662cd480993fe92bf09bc3a98bb72802351410894b902e50b1e137895f058d40960168078858f1c4c74f81030b16117c22082c7101f03c40198133166a1834ab0819b2b9e0fd49ff946920890b1e13780f1006618340b98b7d204a0b1c4c19420858f00cc07882c7101d40960cc819b026e045c096923d00fa1c84001802d0e5e48ac6b6480f81e2203c0ed822506764b540cd480f81e22cd4019880f208905ce0788b3526aa05cc8529013842a48820b9c0f1166a00cc8718211003a012c02483311fbe0a8481282f90332030c1a3817312ce3afc810933e9e5b11ac91c4e9fa6a6040a128cf490c2e1562081c58b08be11047a881031a3e346c12890ed1e86022c68e91371a0613c423b85e115f9094668f826f197e113c1288a0d1a423a7c68185e120261e943d487ad0fce1f44394923d026e427c33786750cfa348c6878f2d07fa347437a84f1094611dc34584d4a13f347c68185e11ecd404e5068d212002489c92b8d1d0a7e11c46f785c720ce1c9c3458d230f9619d432684fb0dad3a7e1378a0d1a4200d45c38b89042252e4687867d05160a3c726806b049a3f7c0cc8137247a1c8439187e70f4e16a4aba85a6941b4b6436cd01315d90946137841119ea1b6491e813701e2094236cc26f2b71094668f819904a240ec1ff8d230cbe0ae632684fb0bbe2c4a128cd1f19ea148c68181f70bc227cc0ed8e9e8207162c22f84411ea209bc2358103141a57bc2088abd08361e7c3cb87690dfe393c3d180f104a20ae465d90011bde341a15cc6d9200237bc15c46d9998a32e4b0386d89bdf48f46f792568573330c67c8d2d247a07dc12a85e1026e427c15c425184de162c22f84411ea2040c50695ef08222af4235841b0f2e56b407889670f3a3a0487692071f56076c112833b066a066c08b81331f364d5c1368d131d7e33e41288d06ab5b11ac57b8aef09e256b48768d070bc234b2ad6c7a31c9e581c91e9257026e11c427395ad2c16341ab03ccbb0bc23312af7cf510b16117c22081032c0e0c3c18695ef2731582e29085e115ed581e2c5845f08824d547a8810301e24ffaad6c7a31c9e331491e9001026e581a9ffc60d21494d5601a8f1d00ce5062852cb35006a41140ed908f052d28361378d2727f2341236cc973160e07dc2bec49b0af9040e235826f0116040c6938cc10a42106c3cf8f130ff61b6469485d308aa28cca7e85bd1a5619bc34584050de91b665c58b8d04de0a2c1478e4d280a33dc01a821129724ffc688823b1cdd040e045846b04de28345b68cc516d6148420d879f0f2e1fec3ad87cb0f462bb4663828b051e3934a028cb9006a1b6465a84a902052bb62e98541089a16ea36cc08b166a2bb481d819919920f4c33a864d09f6177c36c4aed81162dac5b68149029e42949aa8cc28207392c0458b6b16da104c137945b198e0a2c1478e4d2c16501409b8cb9006a0844a5c93ff197a08ec0918102941b2bb425480f11419469e25484f1028615ea506c60d234e0c6430d830b0c0e260c7a495ac8c1b0c943068641131a3cf450651a784de469cb05c19900660b1e7ef82c700d5469e2278413026e469c91e56098af6) (ReplayFast.packedGroup 6 0x157c2ac91e6897312f425c84bb15f112f657784bd1615133e033812b0246333a266c4d3099e2214266887e899f133c26889109917092c84e49b7878605b24d6c08b088526ae35c89b6935326a44d586af13592ffe02b944c97fb33640918d148397069c0e5480f88aa203a595d0c71c2d2ca655e8d1e89a7246c48484d311012c9e32086430ddd2b4633c8fb495931ae43628b2a944f15ac49249278ad2249a4fec19101f123d61268d0e8fe31abc4f745678fe22b54568856715a51fc63f888f4938b27142b88a3e91b72ca459386b31611206640c89fd1646236c59049c184be19f46f0477d84c61d7e33e902683bb0efc1ab40b380a20232052c0b3014907660ee81d889971df43af4195a6ae436c6b240679be6065456084a300ce322c20991ab0f36132c6a484530f5d132e0338c8b032a2b048d587970f464ce46fa84a3005611ac278920b242e369c02992091ae604846804195a42e369c6808df3239a49e46b940679a0237cc017846b083a1e6c03392171b4e37cc20990ed1a9247347a88d731bea12a422787ae80cf019c90b8da701e2065403940679582485c6d38bff17fa019c01a8219042a08146fb81950996036478a82731a9205346b984af1382531c51385ed1bea4ca46fc44cb832a019c10c84cb138334646fb86850cea4bdc3268ae489973d0c6a4819500ce08646fb82051582485c6d38509298e17b46fc8a271bea156c2a093291592132c4e04a279a02439c6f9406780ce485c6d381951d99019e0268df500ce0124560848508ee09b46eb8a269f4f009c7d352d5894615ea7d9c4a91f664f02941c4fb0cea4f027aac6751ea949d629281fb1cf1490e09b888ca42f37cc9a48d00a32b04fcaac516d889e4b52873cac11ea2439c6d34195887a0652873c02f024e46520cacdf51be62b0423b844b08ae340427884a308d6485c01787bb241604dc0708177022e06546d350c7a6a63452854c02b21ce3d0284bc045089e431a839c477237e40027bad1d7024e3dd2827c13f144907660ec802288c714ac2314f53882644ca767c02f24853b1640b808d009e1212733c02900b5396e800907b1cfd383e1418a0c950f12a489347b18f6236fa1b0ca8706c22a82704c0292a65380e0d085a91ea608da6f8c46b24ea131a6f0c0312a2136ce2549210963f12a4a3a49fb889642a24f8c6170c0611ba491d1ed05b9236e2b489f49033206446d89f30ac627ea46dc5710ad62c7a40cc5730ace15b44f847b18a42148c6cf43bb91b6230449187b110320eea6bececf0c4d10c67878023086203742424d4f80b203e264acec1078e556a0d9c1b31ae130563a38e669827128c229803b20a12c7601593408ebb1d743f747418eba1f22396c11d0e5a04e4001817b0e8243fa1c1cd0d1c0641cc1c14a7ba662551c74643839a1a0e0c8fe8e0287070e0c70781271b6604848e68d7c94ef07ec88f4a3988a6049c8b64383894628e46d98e0308d60e0c64a92831a190e0e1c18e09182630549e48d4f2296343251cc4f1070638242518e031ea23254686802718263054235920b024204ac6be8d19013a043478c86fd1bc128c6930957e8d13128c8b586888707343422583831b66285464a8e0313b6353c7a18137242d2856013904e8707380c889902b02421e5c6be87a3216a0e0a507c2492061118e1309512870740046a743818832068c00a437f88c6044a1bed2330e121e64986437586ea0df41c1837f14f50df61ba8a210702283a1bac37906fa0dd450a49bd85263f123eec7dd100126ee6f88e3087cf0ba419a832687cb0f3c84b430387ce0c0c1f2463b8d7e2c72310c6211cb618ea4dcc2491d890dee1bd8a311376134c521437b86f626e426689bc86f7133c2688a3886e70d8c1bd837314ed516e127824919e55126187832101f1375e91d8dd71a0115360fa81fd1ae1081e103854ca1ef17a487b5435882a52a29edc43d27b549c61329270965b079c59653b5a7664ed28c2c4152309256e22a895aa5e308f49785153813a454aa10c03328414a76220929ca24718b49d840d781ae448a065c44f01953fb62288fec9e3304cc78c47f788a21fda828c24320a145d68ba93a2a06f3bd43cd9037083d500e6a3869301214ffe27e9228a79310f48594f81827213f423584a91f02482ca1a87bea6ab02748a9898ea3c3112c90b516da2da4aec38991e0a5ab011434c90c78b96171c137853f218d4a360ab84e6a47b10ec995510388a6393c3ba800d220548867e391f5211d487673b8e16a40f140c56051d988a24da28b5c41528b543ae0029166a1af47346bf50a5809a394a84fc0292519407e803804f052217ac9e49536a027401c7e391d89f57412c72e4f9b84aa06da77cc6751d6f13ec48c4e9f8ea20a5a74ad04128921c8247dc67511f538561ef8d189a27176c13e8f28966b11ac093959d24392cce38d875b21ad2b0670a93531a252a5e13085d52ba528de33a85df1255289622a916a92bf009c1278f00901f093ca6441bd837a43aa259c52108261f9c3cc8779096653f21adc441044317cca6341038cea19f468c401b80364d4c110401b8206115c00d80f1101e01cc09982c304d1073eafc8b33152d006e110810308ae116c2848f5101e23b34019801b00e60074023804b0092073c19a835b017e04cc342846b14490d6e17480f1131a))))) (q (q (q (ReplayFast.packedGroup 6 0xf662c084bb03660b148f583d917164d4c60e43d98b0206cc16284bb011e00e418586070bf2196416782d107b23cec461808b0ba21864226854109a214d48f3845d20321eac3fd85b70a8215ac2918577164219345b3456b97f6193455344d18b0206cc16284bb011e005c16794188367186430385330616181c2c085f90cb212ec1ec8f3b01160c5c17493a5045206cc2688c4b170a2fea0d9ca491392284c5278565036513462c084bb01160c5c18582e9274a08a418a861507b217e4352856b149a285c4e584d1036515ae2c084bb01160c5c18582e9274a08a430385f90cb20f6479d88c30ba21a3435786b90ad635a42c691e708ba27122c6c2eb05d235c45cb8c430052284478d913d0a0a24422b5c6070c2a1a0c52544bb918616041ec86190c2a181c18a830b159217dc2fc8f3b0d4a196496084bb2b1e14d45358563148a293452485b50d7628241658a1c8977160456483d90bee3cec96088c30ba215ac5348563097619bc2d587e50ea616341418ba68b1b2ef45fb8b96897716042fb8a691592181c30c85350ac6230c2fc83d91e764b04535856b059e0b441858659062a185435283170b1a117425d8a5c8b1b2a942c68d4894d7312c61f9407186129a62c082cf159217dc5d74a5d85062ef24e6c283178115ae2c082cf05a20b1456483d90bee3cec18a86150bf21a945d786190c0e14d42b5856395d6158c6b8456b8616181c32c89cd14ba29ac5368a690d7615ac6254b4584de205640a8f4096831aec47e4ac98b0217dc5648c2726a62e5a564c8c30ba22b247568b87215a2eca564cb5311b74d4c59b48c9896245aa461c3d9173a4d4c616462189ea4d8a2c0cbad062a0f6418b8299244a024409b88c3119212a40908bad062a0f6418b82992572160446d862116c9236e2c083d90ba2009c7fc8f270e363b9c33a875b001e39ac61d8c4d1f1e17cc62448c9975a0c541ec831705324ae42c08b37173a2e2c226841509524f948ba86751681230e1ec8bad0b020c5418b82992572489404888db011e005c30c855d0ba218541758ac9173a2e2c5b78277227a230c3558b8f0a8223243468b41972e17cc5d04ac9862e48941758ac916ca2d045a28b59227a3e2c20a95a516b92b2618b9225062a0a64185831905d63fe438d87131e261da49f58517159209dc5e8913d18764cf46234ac985da0ba444e82bb2852099a46dc317062a0c2c18c815702962f2c5e78b412b222f1c22884a3082a4352310cb59082a11348cc456395d6158a2c0c58116fd163656488da8b032eb41ec8317062a160414c92b88b0316042e891bb169116065d68c0f0b024a743104581981e145c2c095c70c4116065a483d9175a07b42c0858d25d642c46044c0f981e14846014c118aca48ca5dfcf411c8e39725d6c45907b20c5418b829f175a22ea5dcc26711392eb65df8c1105062eb25d3cbb3280e2ee25b0c27d08aa4a3a2c0c5811e7527461cf819a8a1b14343ed87d30a59232e02295e68c432fa42958c0286570cac3104897a7d63bcc40645638a56309a1ecc5e90be20f645bf8c0f0ac601e438b879b248a300a2b1c02f18050f665b085ed0be2158c2f485d107b2225c0f688cb13a209d415d87650e2a1d546d349d197824dac5d348978bd22d845d7889691972e845b58b752b6e41c244bc5d10bd2158c44b8d7117562dec5758dd6912f17442f485630bda2d8430386190a6a0c2c2f8831507b2103c4658897177a309c2958dd6912f07dc44b48cb8c0e186429a8ba1172e57c45ba81f707be27421ecc3d903da2ebc4658b9703ee2dea465c8cb0e2e1e6c6b981f71cfe309a6b9cd71100e2fc2465d0c1204a00bc5f843d98c2a181c18a830b05d20bbc01980f1017a045c09986830812232c6b98ba107b22e0a6b9c2751d212ebe01a941896c317b42b185e90ba22d845d78d73166e2cec6ebd3eb0fca1fbc3a9871d1b4f43ac8604d739ae6369c5b54d739ae62e5c6d3cff927f61c6a6b9c1fd04ea4fac9ee82ba975f35cc5d78d69862e0c54185831916c614845a94baf975e2e5c7fc871b1e2635a26b9cbbd0a422eca6b4cbaf20a6312a5d7c521170e09d478b4b618be217a46078b7f175e3d0438b879b1d12300a2b1c5e90ba2158c2f88c0f16fe46e45f493cd175e3ab46014b4783fa430a2b1c2a30bd20c5c185856316c208aca0c8b4696c3158c0238f1c8ac7181c2f486190a660a8c18b830b05d2158c01a822504ce221c456889f15d606ca2b1c0170c0e17a430c85330ac62d8244bcaeb04ce271a2b1c30b062e0a8c2f4822b0c0e186429985ed0cb2023c2e0856303fa35a459b45639136225c2b1889496c30c2c18b82a30bd208ac2e88b61172e309c7a0871b1e264f5cae38d70968f2d1c13388869ad30c2c18b83190bd20c545b185d11d0e2d4a5a3c54d062e0c54185831916c607dc5a34d638cea2b925d7c5f11691232e5e08baf07b30f644654101820208da6a4ca9b0d8e2c22513ca2712513436121824f1a0526d64da89b1023a092466646e3878a1b8c2074d019caa339a57cc6751a1926e612189b8936b09846b1487f957a57fa25cc4b910fd26c61248cde9223244466c81271ad1268619193b8922304740908cea910b315c68481fb19e121fe4d889a1096e2692376c6ed0819134e121806689a3272c2b88a4c897b1b1435989b48977) (ReplayFast.packedGroup 6 0x76c4684ba78a4250c25d0c19d28512e765898b150d8e2a725cbc919122e1b1c4714b8f87fa408257dc54115f51b6636c90f283d3156c76581e9011d2e2e2998818970b191c322843297073fa47de4a598082359422585412b0105c6188830d02e1288606783d10389287e52c8a210d5e287a52cc6bb0d6a2952511ca5914461b1c52b4b7faae602fa5bdc333067607325b7c2490b492a96319846e8eff128c33a90f88e7308f455243b583ea00a438f4145876a0d3c0a287390efd2d9e2518451239d2d961ae83a496c7128ca854b59aade0b723efc25b1cba1f943f78e4f0e3a39d400090c089771f7c39387fb0e46009c01d828308aa12ec81b85ba9693013421f80709643093c4d84b1d97524ecc5ee40d981b205c2575c5db03fa46c256bd5d102d92b2601d8b1c958709d49fc4aa780ae154c21b4aa584ee4b123fac54104ee1fd2536c67d235611ac90d4a6ba58639aa38fc03b24661c7c73a4a69849a3cda1bec1fb06f929761308f40949f174c8dc4a4d82da0f442e54a4599964d4c6b34a1d802e10d2509c04121be017a4e6c4132a31271e12095cd2181257601781210952482a4a7c67d24f524761a0880a840f0a4410385eb0426401c04882dd002e007c8e4485d90ba21bc15a886491cb0cfc32c48db85f600dca2048d1879a503a32dc62d26b5186e08583548c33037491f458d871e464a2c0c00500f915ae10f94bc8ac702fc06182fb02690836106804b00923e1a106c06d00de0834726453b880a40821ddc1c7170e073c0e38b53004e0b4c0d986150c0e0eec60b868704c619f4095807d0e261c64740853b184257045e184a925063ecc6188f01080a40845d98c2d24ee45ac60e453b838e0eec60b812b039e2d4c013826300fa1c64740867d094613c426143bb85a60fe40e381cf16a6009c1dd8c210a0a558409980e12b86065c2b581571e022eca1ddc1c705d60bbc1dd8bc3025e044a1ddc1210946073c0e38b53004e13c41dd866f24f50eee16983f905d60ba409983a4862b11343dc42c38d6e25920e3d353038e2dd40e78b370c0e0c2c30d83190586115c07c846f01ce11ac27e895c85874d4c0e78b37038e2dd4303830b0c360c6407c846f0b19071e16186190c0e4d4c0e38533172e148418a8037278d0c565cb86070c3214cc0e78b3705a606cc18b830b04522dec9b881fb0b02271a0e3c2d326a60b0c17481c70ebe0c520e3c2d326a6157c16186190c0e14ec01b81c685870b4c30c8607058614ec13285170476073c9a98b37170600ac32d42c3858608ec468856307764d4c5bd8b9703f62b0a468c2c3039e0b4c46d93530056099411d8b83172e148432dc67d28c90b0e16982c30426571a1ddc1cf11b50b0e16982c326a60c565bd852b062a10eca69865a862b073c9a98b370056107c3cb87a30c0e0c5c18a830b0c360c645c58f4926722e3cae085052b2211bc254846b22d62bbc1dd84fb20ce2e82460c4550f71196e30a86070d062e8433a8ad68587073c1619353166e2dec5ba8b8b00564d1473f43bba6a62e72161c23b05a606cc91e865b03da0b0c16691eb1ffe0eec5ce8bf90a563c2a1ddc3bb0a562decaea8baa877706cc30a831505d60ba448f88d1118223942ea83bb139a140c355465b836610ec30383b904d643dc169923d087606cc3038317062a0c2c32d83fb0a060b74afb926305411d7e10981c8848f091ca65460f8506501229ac283005a091c40941cf839e2e1c0e781b3129e0b4c30c86070616093c307853b17e214d450981a1087a158c613865d1ce248b2307c1cf05a6093c17682e92b1e084401a81cd04ca145c60b812b0ebd14d60d9894f05a6073c30c8607062e0c2c29d8a130ac6309c32e85591239073e303861b08de50840d9894f05a6181c30a8317062a0c2c30785351cb2563c1088a1d04ca1104343845f00e6140c205865b05ba3f042cc85c503664d4c0e78ba08a6b0b4c4a786190c0e14ec509856303660c5c185865d148a14d421e93530ab22dec83c881900621e7c0f691bc8a6b181c185865d0c320c5c29a8fe10ab129165cb8be11ae2049c2358462942706cc303830b0882087c22f926b0a06196a508c67d1be1253eae5894f1426284461a4a13929e284c5088b8a943b0b4c1088bae9427284c4a7831905a6022c18a817126a62ecc60e813f142f10f443e4a13929e2f6c508c04d087a57dc21a494f929e2f549a98b74929f0b4c04582eb05de253c6108bbb171e00bc8808bcb26ba044a4a7ca11142604fc4a74a1385a6022c5b54a1193b60b4c0459353176514d60d986190c0e275c2b382110a69282633a902693970bac177926c9393150496249c581ce21624a7cb8f2bba4b52461c8390ef10b4e1698be9006e2dfc6018f79022e573a2dac44129d91636235894e85a70b4c5bf44d18a120e0a169c6fd180506ce169824f03650b4e16981b304862dfa169c1b3049217e430a86070d0617dc0d9823b05d60ba42c685b505a60e8c12784d08b6b186430382e90a6607222c6c1b3049e2dea2c0c58104c2098c5f6458196f6097c5c1456b84c24d4c5f844d1849a2e0a25dc02b0fbe1c8439187991dea304420f43d9804e3c9a167c53f258906ce2c085f7097616040d982c5059e023c00b941906160c5c18c83150b0212ec04583d916c62e5c01385f91896230c2b194e1184d)) (q (ReplayFast.packedGroup 6 0x47924f7d1ab1fd2427a4f6c9ed0d6a27baa07c00b213d4cb601d932ca52b1c5c77a92329bf319e46fc83db026e4a541c253ffa39a2eb2501c47120ad08f609084a9140508c60d0823d04614eee01d8e7c95af2b5c046518980624622310c7191d023d3438987b3024e04fc2298621210539460048e50a5ab00cc78652b78066450c78642b7a5aa0ada310d12b0c412bfe17b822492470d2c95b43ef851e1a6c1f7892281d700dc17d813301d62bfa1f6c28f07da0b6a95bc23f02464adca578782a7174e2c9dd50859d06415269dc12b024234ea726cf0303311e2e236878a931f0764112414da10a04b481a814d131d07ae019953c80eb087c73280751fb2550407780f71c9a54ec0f54df7827e37da7d9c1211f65428609290a085cf052c17346a182b21a829fdc3df09fe05f29fbd32f23aa29129f3c1fb29694f9609b93d7889611dc2789362a12f049c9ff4e9f8d16425a513ce9f0b91249e5138573124d45860159160a34700dc06195972345426e137909a8adb226444a856d11354f4e34c850309d1460e0159183083d4f3e0908baca79b065c5d4819aa793065c0cd8ba905b5024e0f28092a78f0994a9753c385f604cc77553c1a39a362a402c805011d435e095812121ae2b029dcd2df00cd173e34f85ce8a3f19ec28f85a2a74b11c4909535d8d3e425a9a2c4a928d9496e00c925a88d311b423487d894a30fe412e4493892629429a0d1ed23814cee6b691cd1bcd4c1e0968cdaa60b4734628522ba40a0cc2509c1ed142542de2f582910b9a42da275d22b026e13aa977d1cd19994b5e8e68d6aa5ab07b415a92d700e14b16095955ea53b1f9c7b3437d80560df28ccc54123314a3e2918c84974b17d48e042e385c62e928d1d485234549ce2909192a4db068483c5115a55a44f40b09114a237084c88d526b8cfa168a91fc1a1049208da39cc53f0e7148b670a838307b6019a90dc6b51259485e06b8114a3cf35140458dd89e8b19f47a2411b87ae046a8b4c27722d1472695683569c2b0f5c70a51bd84ca54fa8ccc045233146e614782d905ba0fa41354145802a03340a248c99e4e232438951b1824229120f5c33103d5271e38a8755138d46661418bc6a32711ac20d5079a0f2527c3cb85692b9145d62a18fc2820300c408049c9850627228a8c7e72b3d446e9ba93f72b29037e00980df036d44668c28720a1f30ddc26150f38bce45b276dc3cd1db60a7a876c7332531439e10e95348b9b19142e650e5a252024a86fc6750dad436e013802b19c93f36254857e81ff04ac7e6409981fe0262861c4a9148942b62e283e485cf04b486c42e585ca0b9c00a509d8286114c0908e509f2b18d47ca4101834239fc3cf87970eb61dd40808014a0e31ad435d892ea0c70114227906300064402768c34b14890e561ca8268923f0f3c0f24571923e15c449449d7a45a3b444eb4fe7882a128c7f3504b8a7e5722782c1271e0a291281bc04109464492812c54d1c1607f40fd8ddca033174c70b50178bc23a3a509c027142531360938c4c9eef0c447bb4e1f8bc2175c70f4ff5895241427f0c313063e10227e0c133260d3ed671a8e3b1c16357c696825b1f1f09f401790e49637128c58d4f87861e0cd47434663a2f21fa49eb434f8cc60eac1a74f81873e1a1272fc313063e101a0c8c1911cbd3c2e188832104553c1e02c84429e0319f46874ef38cfa338a5fbc11917ed28861a08a208a7717bc29d4315882a0c524fec33d13f91b8e19f86e29d9b015c9774ecb8232446a100c02704013af6a6e95a29d2703cca4341099c96042208fc24f023d3a1eaa08fc09ce304747c0434d849a0d32724c641287937e609493ce9bef050c5224df589be05b22c4c589267d0e2e1c58e449be70f4499d4dd7a0963d9a6d3c6290cce1a0a3dcc7450f7135ce270877291eb093c47a4d69a67e3a6c0614d67a39a35d25f0c3d1053919665f0828304ee352a303c30b0c0e1962065c0271e821c540654d49a786130a665c1211afd313609f8e509897113c4064c49a4ae11c488a4c478056554c7c44c43895245aa61fc0271e0d30ee8da8d8e986b07f438f4c27a192030a608d50f1fa5303e017841d0f421c74a8b4c098c6214ca4aec46b12b92fde007800b1c96393c5fb4c0384924f9a56cd151093926064c08ad913092fee0978111829e04425fcc0c1291e02f25fbc13926092fb6235951297d300ec5794a57894613cc9444a53895249ea521c4a3251128fe5298a5714861adc51f4be19c0209d46ac4bdda6a6355a52bc6bd0d9e295a529ca5114a61ae451e43a9875222c2443c8b1110e0aac44e45378a6e3fd40e64bdb8c5e3af40614bd188a6128c8284bcfa67254c43d64bcb8bae096c5b0827d00023a4a5e3c44d202d2ea61a08ba897830eec0e38bd4945f0f4c2e882b50559250e4a18497093628ba5dec24319c1028602480a08aff49cc3d745558afe15525ddc3c307820242382cef10605032606483af0e091f7606d95788b6315842d8458d82160f242c642cd86760b3420445b18b62075c3ee85e48ee3441421c4093a232024a312c7710c490e4619983910811206e40d93d2952b171c0f385ca95172a54570836715152ebe209948c901b096c13a95eb000a00041198e491019288ea8788ac89a709342694a1f943e288a5d6d35318ed2eae23592889753) (q (ReplayFast.packedGroup 6 0x5641ae491f8c86247aa0fd5d72b554976015925c9ea73d4c6965297a15e376282fd05f0109451609c910b22892b6699c847715b143a6a008cf89bef1a5c37a488d9bee22322c0c77520861c4c2c04741823a12a412687408e63526421c41e7a2b6014c9d98299061e079c21c8f0f03c916de62c90bf18a1092e09084a9049513ae20a84a908921cc48c287f30f4a150489290e90b6e0024238868b09d51cbe38a872f283e47527c9c24f203646343898f928e6719bc75e424b84960d2c3999296a86f559c0f2543386922762830c28304920684821800d20c1433ea24880a8513014c8f588170512056c8675431a36a1e927cfc4151f3d50be85f8e1ca643335485f8d109b07098c6c14f45a9f24c823a0c7411e89440e2519102a1db42fc70c474186961d0285fc24d21d92cce0168b33217d4c5e17d9316a0e341c4aa34f978bae578413e87ef0ed63e5aa14c67d0a56518c8bc443f887e4afc02692b6877f0efc1e19330a71704cc9c5542389464612a10c7750e263f5aa0cc03504e601aaa0ac7e916dd5036a669178a71703c49c549458d1a2512330c66108714fd612d804300f14fa65ff8f0f1f45010e38d80430e253eb612b8fad00f5446671e84a92231496674d90c91d463a6492c4b238c9a148c59153d18a464172462c6851629196632c88c4960711dc58153b192ce48da9c5c2fb0c314dce34283530d054d8e1fe8066a66b5374ad3530187ea0fac1934e5182423b9c0018e50a53f141c94f52c3882a113c94c4ffd80623ff2550c67d082a12a48da87750f4a1efc55052b58cde2e3a952c66f0de94a7e1fe921aa4fb053c097c12f032d49261a48eb297db14845f6521b81e24ad28a7c46b1351451e09b8ea49ceb00b49804425884a16bc26a49c784fa115412089c710261c8473a51379ea61e5a665c12b19953dbe7b795baa0f741ec96c510980564422856c00103292ac61308ab11dcd429e2e992a0a14b128c12784f51b05010e3b487fb1c9e010a60fd3b3183d41f612a825b19e941c68a9936d25bd3ff629593e922f107ae19281ea81b3454c06c4f9f8896429a44bc8970fca002ca174e75800239d27cdc46b20fa40027cac721000e1de27adc4a308a63d6a548c4131522413a7adc13f1ffa3d6a7c3c46b22f21f1425f4f6f8df20f143774f6ba66a1efa7acc04516ff112c7f3446588ce2dfa089c465022536062f08d809e8f014c912949928d63e8a775c1f70a463e6a76ed26329123fba763d153296d3a5e89b8ec49c071be485686f69b731f1c7898a689b473c3ca2f80c49b0704ac95280fe9b03148c9244b9d827e4f425a4c0e71dfd12fe25184f10cfa12fa5a0c4a3212d2cc62eb882f22652c9e013927c8fab1f549b14ad18b920f347634ab1801e1d2a556c453101900660108018954738a42918de6877b04e47a34309887e42920eac035043203c45a4404384b6175c13e84550fbe2f2c73a895b1c7a289419685bb03aa4a7c02183bd06112a869a2914709892a7e0f6943695272894548c72911812a3e1eb825914d21fbc3b58f58945f03c49e1499f8a4211aca19841a8c77267c31d8aa0943704c44d34945928a4bc2462c29b1189251696185bc8cf319e44a24a01948e3a0c96249438dae122c26a48a19286228235ccab114361ae436986c116611ae650d8ab1155a1ae455442ad855a2a3c5178a00951f239c15488c48d5f2b7c57186af15c10b5e15082d6951b026c9e14a89826603c4a2e4a858bb650524ebc55f13ad29fe19c8f868feb090c3fa4487824e36e200cc019090d072674c81c8933f1b2c4cf4a798c8e3e524d0c317134114462f7851094eb2c9c7b54563806e158a382c3290e091fd62eb87f494e71ab45684a2b8492380a064c32f0191268619089a08f63368c3d84a2788aa453a14bc323063e0a5c2e64a01855622e2496c92d0256048c66a40a98152496a4a2c12b24f524c65668b41152524b668881211b01186692d8eea890f119430c84869243349c9a98e2291ab090469148a19456251244fc89f1aaa36f409c8d88913f37dc6a1813b1a79222658989211629221e51388870d961b44497488791d21b0c47541c99da63a8c0e446c98d922802153cf9f2a4657643698930854b221c1538899054a2312431cb17162a1ad454e466b87f20e8c1e5866b07f24e2a153c2b1054e22221b4ca8f06d22a121b6c8b5113e0db4450436f91ce486c495436580324fd21b1c36306ca0de41b788d486cb22841b288a286c7218c42f836310c924863578b168d77248435d86d10d7e24c235dc9290d7624b2513c92b12521b1c4734991954e289a34dc6f50df21a6c7b7437193222a34539837114fd280636786d5155d27ae5ce89eb16321b4455049eb8d961b243618a9e933f1ac43648aa29323267c4ca836d132126ce9b990712bb623a23f8ca010fe227aa4d5ce97087126a60178edc897b26a425e89ab13650ddea91937286c30ddc1b08a9086ef29d41bb836d151129d653a836714f1248647388e90d6e23b22b6c56d0ae315c42b9856f12412ff65fe812b0242360a883c0372846073401081a7017a503488343cd87a20f342e553558d32141c37b4ebb8c664ec250dcab11d762c4c35d8a9c86e70f4c1b98a1aa62f027401b93550189289e9c39105086927b6722931706ad015e02b8a26939f27b44e74fe987a2) (ReplayFast.packedGroup 6 0x6c626485050822378c9a9802d0a0a473422a81b11b160984254812100fa1c6c3898f1322d6406ca848e23026e38c47a88405194606640708efe83631414264845520c21fbc79e81b107f204cc4e89561032e038474d81372abe3b4c65341b1805a435c53b8f5103621eae8538e12836300b496c85410f4a1eac38a86ff148e01f40d88d188fdf00b48e684c90ba20984291932723761fbc38e807d0242435ca5893cea0c314148e684c908aa10142fc94dd29aa4bec1048a77026655849e4819701c208ec09b8eff18ee12a48304a77805a435c53b90a7192d378e22a8d7126a64cec2e984a9265237947a88c8500f23c94592c1331bc52c8e33a8b230a4616cc5924209803608227f3cf1f14653a7626a91850f99304637b83e50df12ca60139580958f14242028eb923811f8649485b3125516ae3898a5c82a70a8c5e081528afb14942bf41539fce16ac0a9857d158e15f422a8c110fc217dc21d94d31652104c23591ab0a5615fc3cf84a31e2628cc6984b298b5a347489c8d228fc334b468f8b290fc1304662d852b107d2b1e2af84110abe115492385d3107e07ec74e8ac704923042563cd1d1a4613c428485f9160d20fe62d8c5f0fc3104c23595948afb11548e68505247a15f468f8b2929be33622bec41108aa491c2e98ac7007600a40fd8e9d2a3617e441f8b072b3a1c243f0857d00c1546e6918cdd29bf104c2358fcc9d3b174c3268e9c958f316c209957082a7054ca998ac71a3627346924ac793f63474a8c91aa82a711548e68505158e53242fb81531a363354209951a82a73cf420a959d0f4a37bc92b826f08e2139c0a981590416537aacec79908aa55c48da91ab19a537be39087a51bdd55c662d8c512a3711ac2958fcca993347c6938c61175e3362563c5050abe104422194d3299257c427d8ac68b573f9c22a94e91ea2546cace9571094616ac68d95a38a46104c235857e8b5713c4251857b0b56294609b8a50aa373d4407894e91fce11548e685052ac2546c02285ab20ef336468a8bfd154116ae02292d920ee1e943f385230ba616aa74ece9d14655326a648d2a9ea746ac7a98796ab3f273468d559d9a3e248472d8d2caae33494ab88d1cab2f317c6328c5b094619d420991ceab2b128c2bf5593829e49f488bd21309d2035c88b5217a426485c2744fe79fce315497795931ae217dcaca8cf7087648f4a6994ed09de33d467f8cf9082611acac25595a2d61e5c8d58cf4ab274bbc22a8cf5082611acac7c5210afd4bbe25484a325dd561633a8b669fcf1154a748f511ae233dc02293291fce12a4977d2ef19f1560620a845509523bec9974e7388aa39caabcd30322f155d6013880eaae719f47d9805c8bb309ac8e04087826e021a0d8c5d90c9a06c2ab3d3531b3d558e6468b5116aa4fd27eed55b1c1637fc72d8e0680f3009c9a98fdd0e2a01e45be83f92ac2065c07081372abf009c7844ed38bb22c8a5f9ced3267e03025f7cbf317de4fd46ec471f8a9a1c7aaadc2610a464c9c60887e51bf61e8c96c5559a6a636fa043c45505060684af480869823174c0188c109fe711547f9535b8bee084c01a8e5925521104731936708be012c2818e872aa2194c9ad4ff380763fca739c2831ce6283a965cd031a3a4b2c6915553838e2e1aa9fc5f908bd54f6afd92511a3154d609f9534aa6f0a0c04455358272335a7f9cff326f954ce62e8c5b1cb6317aa98c7070f2e5614a97ce7f18b5485e8ab92169dd7174c6304b6183ee176c12a8eeb00022d828a4d14919a5548e6828cf727b2346a775c1f704fa176c12a8eea8c1f183c67b4e419c82390aa8dcd2719ee346c688803104be546a513ccfb144e34724e4c4550ba609244e442cf88aa346c67a8d1f19f64b0414185d3059d289e0d0813f144d54663cf875b141d198e2eb866297c32f8427352cb84fa4b2aa85c4af1f3d3bae5b082bb00163bac3b254f984fa4fe25f0cbe109c9538673b8cbea82b174c29094151cfd532e29095929d733ae44b154c998ca15dc67f54bda7662e32a5bd2c925a952d60d58022a79310148e094dd279152c65e289d0a95f04c49e35291878e4a42874c26f21d152a69398d2c8413082416e549f9eaa3462775c7491dd516ae78085ab1a1d523e9398d08a91b1f1493945ab84be16aa24ec46b093952269398d26a62f04c498b49d18546073c01989d0a62b090c667522b9c4a01146ac49d187f2097409980f102b248ac98a453b8bde0fe429d935513a2521e340853ca90b04e4a5853418bde47024e8d34107f214ec28389d0a4570074915474f8e9e2dba9a0c5ef080a1a6428393408df711a437d4a8984ca2a22409d2f3102600148484e0d8efe3832a17c28319694ffe09093fe912f09d444b93eaa81f119c8d14d91a85e36429ead40f036d188e254919e8a1b1f9c3aa87fb034b4fac7b3862322d24f540d2850ca8eb0fd49c145459dc6139a286c50d0a89399e01c8e66a8db10bc2724e93885e419a3fbc54b20ae422c240463f811a005c749463d8a7e1fda2dfc63d0c7e16faa35c161102d400e1058ba48bd717ac80154418ea65102a34d35318bd4d963ba9364a8cf4d4c62c545f8242048c62c544da6a63182a20c7e516dd236e08b88daa2b7456c56b5363a6c640822f3c6990bce171a8f9c28d23e550f61a5824d2ac5495677a925486bb)))) (q (q (ReplayFast.packedGroup 6 0x9f411c8e9527f2318211cc1c504fa347c62d85db03fa2bac61a90410476001439087270eaa1da415f83d3047e08e4a198d0e838b17742d683c5038a3cec96043c5ab9614142d683c5029e484c12384e901ae4bec34b957c878b0f1428280f108aa53e45cd8d27008a41dc517921b07d62a3400e9418878b347c73b8d1a83ab054c22a8bc103aa12cc40483c50a0a48f2404c455078a473422a880908aa15fc2548cd918a214842e9927300563f4c3cf824d1e263344a7e866f277920262828b8919a642fc68783f9026655849e38197241e080c405457f88d6104c2bf87750a421e5c8d5944c8967115425983c508aa084c28285f7297218f499085b7082a11543f191ab175e1e64a178dee8fc7343c94c8cd28c7b053c88b44b38c7a340c6848d050966315a31ec505088611542d694d308be091c2e894c92332346c66a841308d614847e644b3ab124b620eacbc102a612cc0e2c1d5009a00d42d68e59087a55ac96092db273253b423e81c525f617ea259c1530966177610c92ce896711542ee8d031a12341496c84b30f4917762828455239a03c4871956100724c84707907689d7174c2754539850630fa29ac4a309e2360a25dc5d304c63cda1dac12d032d0df628485f92791091e0a7921682a7091c06f8152848f051406f8cdf19ca33a4251846b08261154abc420d887a0134a5b414581be05140a9cb332acd051626480df08aa337c67284130062054c629803b23561e7c3cb875b1c9e0a0c0d0905b047202243ba84a9094e05120a9c0df19be339423581530882198c295917919c21e7c2fb8f1308be28cc404415381be054cab38a4f2ab106c69a98c8082a7037c66f8ceb19ca11ac018841d0f2e1e8c96c8ce702a60df4629415399d633942928031258214fc6728ceb00664b6c0f687e281bf054c0d8820d138e037c22a824709760ed42098e951636317a25dd3d906b609f422a8d1d1a4617744a2424784fa115467c8cf5094613c474a8c5506b633fcac385dd048e55ac31e92c0848f41cc67b420d82a606c406f855f08aa083425d8535048e14e22bec413005a0984295940c8a7342bc64645359bb2320c5f58be708d63fc48d544bb81be083425d824706b60e0c27d8dfd09461a3440a89431bf912ee5718dd8841b341c681820d139a315a106c35b0706175446540df841a037c4e38be881bf083406f84bb04a6344c87a87131c9e38f49cf8f511c4512ee25d846b200a1e5c7278a25026e3d4481a8d6e89771ef46f340df81be11ac33180df08d633e46b884a308261154ac740df99ea347c68e84a301bd08361068535192212ec29c84a314ee11ac20984550af914e670590bb191d12ee6b884bb190514d61138d07110a34246788d0318ae11ac278852523561e7c37f85350a1243841c1453593ce14e44ef420d841a14d41238ae29653382c96c8e0495c700bc6ee8f9b165120567a88dfa8a6b37647a88fdc841b11546838d0919e2340c25195a28363054c0d8820d0a6a2b8cae2827d08aa2fbc0168253102a558a5f7cc85004e2fba571cae308d63a543318c5495c70ed467a453584fa110400d88ba841b06c40a98455178208345718c910a6a351a648d29719192b8e22a83c59a06315c20991ab0f2e473466784a90ee9083628284411e7a00cc078820d02b213a41e28198919733c46818af908d645e429592848363054c57188cb17d206c4ae2825304fa11546898815194506c60d88c8527fe3de25f4cbe927b20ed25f4ccf508d62fa21dac3b518b52fa667a8d7117d23152465cc91239a3d446b78253273e43d468987131196388a6b7cd711cee379493c8d6e992309f46488f512a464f64a708d1e992335c47a88a0d19ed2b8e0a98ae31922376c8e68e5124f231d485d8d7a9ca332346ff93e71ae9376e6ec8d479ef2048496b4c919a1233c4681837d18ad2b8e5718c911ea200b422a955b1c0e37fc20a902b0a560984a664c919bb235c4017846b083a1e5c3d192d916533d446ed4ae39a1233c46818e7f0f2e1e8c96c8f511a0929de8578c909287115423b8e9c8f57250c3bf463d88e218f206fc5db03ee115412a85231f56001c06f471f84fa090440a45aba1564cba0d8c0270e3d054e1518bc102a606c42d593530f551fae284903a8f5753a43d587eb215e17dc2d6842d193e48f421d85091d72329c81a868d0baa351c57147ab88aa29da2d5c1b10bee115426485050b6a48f49a991cd165200b42d58c9f1b0e098477f8e51152e038409b903b1c4d16ae2fb85b50a0a1eac75c88230b553ae60168ca7279e09849d54b29a67632145948de48f5717dc2828f3d247a16d422a840525f65354105900305ba08ec1379593102a37bc63b84a9230906c60d887aa9bc704dc81a8d8e958f361c1258e128fd742bc65047bd89e2128c7a88de5234e15ecb028d6c8f57378c9a987ab1c5210b47118f51215e328a3d5ced309e21eac56384f104c2148c2e9932723761fac65387bd0c9a1a3486f4ac7882211542d68509080a17e45638eb904760b741378815251e174c58347ab89e2128c0168f510f564ca471385230ba6193434686751466552436b47ab9ea203c427884a30a1240ecab081370af61eaa769c2610a46174c2d291bb0fca32843d18f5125b238826f1c4551ae24d4c6f384a3265237947a88a77990a33ec3f7c2831029) (ReplayFast.packedGroup 6 0x444475792dd05ba23441e381152642276c7388cd686f3021c72c82110d460b3c73887a706f252bc8638e0f1a211e9e16786a309fa11ac45787c70f861d6c3cd841d000a0a0caa5437999b20de466a46a3810e037c2d68c531cb2339c0228b7f19d24d6c3514757915e093498587c6847f14ac5194087847e0b3c22a807f02a613f423587a718aa1d5c62c84bb18a204c404e912d021e0d240434757859e08fc3d3846b18aa00c4122875720611e9e2fb82a3038e16b4220821f006615ac039954100de0384888804b1d0e192403f846b02a613f43d380311d4e40a23d3ce71199a10b41df903c8eef335c2818cdc8837481c68c423f859e106c11f8c54883711ac20d8d710c1f54648bc441b957a1044019846b0b5a106c3cb87a325b2183c21e92c125b62ad44f88e428daf543c50842cf81be11542d682cf0dae316c6728e5926b6346c8b78d1c8daf0b3c62d8d1f1cb2383c68d46a381be339c7078cea859f01fc0a982cf0bee316c01984411cc6117c01c8cf519f6289c50785030ea6348c3f29508859f316c68f8cf513920b3a11fcc611dd6148c11f44bb823a04e484384c0885b04c48a9437980fe4ca450684a9285d092e2a0899c847f510450742018a0632820eac037180e35d4033809d01d604349c94145a102415206fc1d52baa075410080df08d6104c0a28455047e128c27891330eee473c3cb87fb0cde19d433e92732356319462c8c6118ae14242f983fd299e256a11fcc5f1d2a341a06fc20103aa05d403f80df082611ac11f85f7042652e412584f122662d9c3cb867d2356519a125c1d526a60804209814508aa51a401d91ab0f2e393c3ba84a919ae40d409b9536847f01fc0ba81d526a6080406f814508aa15fc2518d2d295214842e9879f1e2628cc2d18d310cfa12ec560420183aa05d403f80df028a00d412585dd082611542d6820106f2128c89987af0f2e1e9c93990011a4e08fc703437986f208fc03f85ad1f6a2ca43d287992489092e0ea817500fe037c209814508aa16b472c935304960de425191330f5e1e5c3d3900129110de66928d2d20f652a20eac379085a075436b4379885a0de40ea814508aa347462d8d03094613c401d90410bae4b2c39085090be6230a216c37902ea01fc06f81d5028a115410985f729721a8c2168027106e1a1441c84a309e2360ca7b8d1890732b04a778e2c885b051465086770a1210b491e8c9e906f10145d282dd04762d12351c17500fe037c1bc82130bee52e40ea81451a3a316c68789fb0cfa346c21d94d31a461a14a7a437983aa05141bc86a30daf55d433446a388aa347462d8d031a3e128c8208f95186919a64e38c8c86f305d403f80df06f20fe413284bb02664ef417d89d9098719a434186330c623d1225dc26509750de61bc81d5028a130c27886a32aea19de6538c97258a3c7c33b46a3894614242fc89151b064062261ce292b522b021bcc17500fe037c0a284550b5a347468f84a309e2174c1bc82650976348c0e486750d1a193436b88210ef22114351884689770a8c1dd813306f90de62e981451a3a13c425184551e02343c1bc8d230d0a1a3432686d710421de441d883708ba21021bcc4a30a1210142fc8a9d107244cc3f287bf0b4e0de4261423988824d9a0eac17500fe037c2ee817500fe037c01a81450b5a0754100c43d009a55ac96092db1c8201b20eac4bb02ea01fc06f81450fde0804251823903a91fbe68d8d1f29c2340a25dc17500fe037c2d684bb0497084472c803506b6110412544bb82ea01fc06f821115121fbc0ba807f01be39640a284551196128c278894301fe1f1c3df814d1e264cf425d8d909287384c9948e1691972b047108e2925b23ba425d47ef82ea01fc06f8e59028a347468d95f516fd092e73192a90bee3d8c02595511d0d080622a880d1bf907566ff93291bf50716291802903f6300a0a2c17500fe07144e3807f02ea07149a981d502ea01fc0a281c50496157c0d687ef180a30046468201004e4cbc6b347ef82ea01fc0e28505028a075426484550bee084ca5c923d21ae23d431e87ef08aa327c64b8c77008a2a820eac17500fe07520d2c5d7034923062e68ad0820309240804815826241c2180c0eb0601202e0168a969013097ca14437586ea26023efc03524b11c9e225918e83d70c640f545ab9d362fca286c44d150912ce18789a0878b04a46fc42bf825a3b1a125c24b191a009c8e685ab1ae9092e0d691cd0496328c6128c291b16009c100932e84974734282824b057e0d768e6826507f24ef409989d90cd20d740cb42bf88aa23d43f7424b88aa31dc9e785d30506093c85f8c9704ca04cc9e3897f059226220eac1c5138e075211fc02f0fbe096c2908f8f186e30e49fa42398fbe2f2c2eb8f250a2e07b49c5921d1c2507560a985dd038a4d4c8e68f5103aa37fc6ba8dfb09524ca20eac0f11ea2473428284552ac207546c5824b1655075622a85d323322b1a0e2c15308aa16b40ea82a304fa07142828239047e10ec5c282bf082611ac74a8b370bae0a6c76683c513e2473462885b70952467c6eb853f0cea422c2198c65260211e42f99334878b299453185f309f6319215fc23f0846157c0d6845518b641042eb87210a1a1c9a11fc23f1d2a31748e6911918a108fe68d8c5b082a410439491cd19a612a44604239838a)) (q (ReplayFast.packedGroup 6 0x17dc7329111014210b41358088837306e47d38c8c837306e401b809d09fa049c7d3853916ae093c979871b0e261c643c491031e9a3a046508201026e058c0ae817b1d4a038464f92df1f46325c19388af05f2503a100c09d2a8e211464b8503078a329a0dcc1b909fa049c2088fa719463214947826123c61df48138713192e19d40988ca7134a440c10041b983720a842f8809d024e3e9c6428c9f005a09848f1844f008a3a9438d87130e32313409b87891c9e3d34650810f26623954098834904de12c433e83c5070a329c1e985030d321a547ae42a18be210ec67d8b85013a13f409392f30e361c5c38c875b0f123bd47a682a10a723214a0b81a1046e329c1a483c5225a325a150c8250072005c82b854b01ce009c02d817b03da56d42cc827da82e1a448918c26837300147d38ca482a7109c3d487b7093d041e09c872f0e7a521206fc1271c9600b409c810717ee05f4ad981b8810b04c4135404394ba3eec9dd40058b5a021403f829b0086054c01b82a104fa001406f8455138e314c5de85d719ca104c23582b105f60d4452284a922fa410c28b8521033a4594675435181be021402182a100fe00144e38ce5177a314c1a8815285632ef41348ef30562281a1a8c5d716f209f422a8897235e145c29087e50ec633acaf08f67057a0864671866f07a604c417d83a506a2441a150c0df008602141508ce08563259c75f8a0a8507104c8b9404380860a0c2eb827d010a11542d6807f09fa11ac25d84b50562571414d9265112e33743bb852114ce17cc66c42b185060ac40428595262e09f42d6807f0cb116563918282896b128c54842b180860a0c002845509fa11ac25d82b118a22cfc5a1859485630014141871f008611ac27e808500fe09f420985ad013a04c41a982b1021e04dc14d8a9310c222fc45e84b50a0648dc46342b1800a1c7c021846b0cc601fc06f8815000a31541588c868b2b00bc9fa42838b2a010c04285bf09fa11ac141860f19e10a0e22a84bb199e4c5c03388af0f7e393c14190a30ead16fe9a480428b2b010c00280852baa315a21fcac12142388215bc13f28750ac609384fd027e413c8a582b10e4a3d3489542b188aa04fc3ea904e84af049c1eb82571f5a4bcc38d87190ed23d3415b40438562001404285ad00fe13f4021843f0b7e175c2ca87ef258210f402692c90a7e4b548a445958bae09f422a85ad00fe0864220829b24ca225c69185170be6165441a8a670a7e467c28184a31a3916fe4e382b0887f19a462d404385620014042880f087e41f40218cf516c2347a21fc085000a0ac4407844104fa11542eb907d008633d421f87e50ec63974a8482bb0a2e348c0f685f30e72165221fc4551c9e392c71e89ff1a3610fc66940438bae09f422a92f30e361c4c3fd8e4f0b7e4da471e80430a7e4b0460d480f98b6321401695628e4709f404285ad00fe0a6c134824311391c7e7cb8c59169a2d3c12d804325e5196614d89b917710f062e98924856302141508d02800b0ac474a80048563001406f82b1010a00ac4078ce085633fcc002c0df000a0f04672400581ce0f0404285ad00fe340c27e827d20821c8439187551dea43fc0318005053622fc45d8e6b08ba0ac432c43c1810a037c22a83c10e3e36a23d7c5f32a8514e60e38b5289634d4c64b43c181ce115429c437981ce13f47ba42d79c8e4c9a042c08505431154141880f049e0014000905e846b362c8808e2281130b6416f83c1286d021e07394d91081021641f808705461154aa9808901ce13f48ed87af19a60a8410982d708760a0c1bc803b010a1c843aa87af19a6343c47a8129046a536c42042d7810e01fc15085f7107e084c04491db08aa039c27e87af19a601642d68d1b0962099409892b12a8e4b7c8a981a705ad12c622a87af19a6343c0948841026e4cc41a488f5050655348ae42a1810e01fc04491db08aa039c27e87af19a6037c41f803b00b216b468f85d30d464984a2482a1050612c404294af24aa1c8a258d1db01ce13f43d78cd31a1e3c04094910d1082347409b9331108a1e5422d8a6e8113037c043807f107e016422a85ad19ca104c8d5846b0f3e1e5c7898775226612a46748a45108e339c25882130bee02241328037013a4b7caa38fa324c20b5e75882d68113037c22a8ce50826021c8d587970eea12a45228e4f0f3e1d6c01d8ce30506093404494db046912c66728ceb0ba61484a7e8a33096233bc2fc8503160e580c578484781be11546728413010e46ac3cb8775095229143d087110f46436c90088c301c24b7c4238ce2918740440434847813a46ac3cb8e4f092229b408b9155021d211674693309083442c7fd483f80fe021c0a991db007639cc67a47af823a4512351c85710a2117442a437984ca4e541a99375256227c453c801f08690b3e27e84bb18a23164457824d0eae1f1c3df800b0eb6393c0448235026e0d249e24087810e1ebc109837908aa1a8c27e82cf08d612ec628828310763164132813122364ac43cf819d0eb6504c896483b915e1d5c3e1800520d11ebe1bc84550d4613f4167846b097631447758c610afe1484939883f0f3e3c4c519926b0b46319462c84b50bf21e9e2818a1a86f3021c72c8211006a1a8c15182cf038e037c22a85ad06f217dc9ad84411cc64d9caf6845f2a82012c02480f50a16) (q (ReplayFast.packedGroup 6 0x40049138b9319ae14fc04e81310a22481419888151e1a33e40ce824920f22dba1edce59087a55ac026950f08222ad4761806c879b17c423584fd0a16117c21e834d24e61e5c3ce87a31d020d444579001079a2b021a8cd250efe34aa1a6cd2d13b624820ebc2cf040217c4019825103ae086e2f8843d2ad62e1496d845f08fa137410d953b0b95075e23584fd06a21a140eb92730f3a3a044578a371a31075e23584fd1a2a24845ca8b991a6a04a433e88af07b637c43e387bf0a4e146c78987890f46495c913834d107629a423a903903ad0d467388351079a34ac33a85df0c9a1f821e6d2730f2e1e8c3cf874d244e14fc1e681170b5612d410893c6896b1484208881903da5514216ccff006244ea1e6d2730f3a3a042908e7108d6457c66e9317026233fc98e841124da26ba1a8cd3519b219d489693170692543c5158d70859f11ac8ed84fd000a318c1678c5f08a6128c216857f167210eca0b9596859f476c59c846b09fa0b3c6308e7124e631443ce83cd1d023154457835128cd0b3e8ed800518c617c4167843b0a96415c2e384dd24790b3e8ed800518c617c423584fd18ba39c42278c51079a31541098515078a519c16788af04de1efc82585c8879b45e44e0824903421e7ca33875b201a44b20e7cf1f22bd021e04380811a05021e04381cf01020f32258c5df162616cc58a449fa21645da1e6c0051a4217c45c484fd0066080424f82511a3a04fc4ed8d1b1cb210f496d84112bfe086c4df83cd1321127e68f8d230bbe193411a87df15be119622b8b12846b33d4208823484a31a6428184e908be2a54833843d0b8e036c12842359a3e348c057c5df1645021e040955318b6039c0438d1d08a64d3c25187210ef2001c8ca408798b6039c01d8b8909fa1cb466980871a3e08d41a88d0f1e0204a42329261093e140c057449f9a1e347c691868508163a6c32683db155d119635185df1a46140c42a4351a5be551ca579449123908d668f8cf52bfe00a473e81fb06a1021e27e8c5b01ce1cb466980051a4217c45c48235042614541e28d0f1e0204a40438d1b0a9610eca0b84330b321a143488958810f0014690844f26ba27b404343c586a60bec96f93952a8e09949ba8eb10c6a29e49c286830a06419a11ac4fd18b6039c3968cd3013a00ec0028d21171233d40149531046a40443a98d1b0e121c3421d94170f0a3d3467d8d23034208dc1e28349225a343a216d24118ba11dc95d43518e121d2489d42b1958209ce4ed8d10846b113c0738f891e121c1c09b87a32a8e312499840af90aa21ac48c8845015e163475895ae84030a8410040df8a2e5302040d3490101020e34c85032a01020604183510102073c06f82b10272046427e90630952041c6fd80e1087a01348f7803300e237fc0f682351bb2343413942b18be20ac41088e590272046427e906309521cbc6c1873d1c2605f41329180856317c41008411056200cc09c811909fa418c25481071bca388c6c180e104c2148c7098ee7245222b404a8464856310f4026845f09de041c07090f0846b148c55840df8102073c1a880831aea037c1278e591b0e113c10885f100fe049c03d8ea510260a84389889f04de362c3d182d904ca489c41182b1026a140c2d587f881bf35b48f18261005a17c409384fd0c42362406f8201082208d42918913204e140c33a8d8e81bf098421e91ef08be362c28185231412363a040c08308aa020410f8c8c8103020c040845502720464216408186a2020c22a84690102037a234c21f20c6327a040c43b0101037e09c8119043e3214651802d04c2478c27e84a90e5e49ec947871b0e261cf406f4081827204644128cfb007201ec3898e4f29d6020222acfa718ed10b627e84a9020e038412782739dce09cc914441b8232039c01395272909037e33a867b0e9a037a1a8c083000a3634002821f194a0ade00284fd20c6041c71280e1087a01348784273812a119c2b1421f81ce13f408341b99b062b02050ced900f5020e0dc80a1043e0adc6038033039e027427e8127262e019c1278d8325e61114251871b0e261c646fe87891c9e3d341e283830a061a6483384e901b604dc0b1917702f6020c1398dfb01c200e421e8070856f073c1088e590be20a84a57824f013a13f4979871b0e261c643c48e4f0f463d3431083510a2e106c15b8845122a224c09b856f22ee388a20dce29158238847928e55244e177c2d84351849e4bcc31081270efa0ac47098ac1228e211215bc5030fbe15b470b83c51c610ac697987130f66049c3be90271c2629cc15b841a854317c410884411ca64d9c025804901ea553a10fc0a10372073c10f8dd92be6049c15084111bfe148c3be8067026221b2150c12709fa478c38c8e811e9a1c4c727871b0f123004602809d000a157c8f78dfb22ee04dcaa380671b063c943be83c5115e129c2f2851d08d21ffa10fc201082217c427e8127043e04c467d885f10de21b42ce8873071a44b210fc2010be22df4979871304d610441d088ab115a1a148818503154508062f88441043e165c8dc9110814306e400280a11c023964712824f089e0274002812725e645bc752871b0e3238ac09b87891e9a551c4228e190a060f1471940a18372073c002807f1c0237ac6178127011238bc208852310da1df40988e18811300cc04e8441043e) (ReplayFast.packedGroup 6 0x8bc43a429f99b64d246c64107910221ec28183df1a6e041c6cc416982ba03b40b5811701c204fc03880810546001403f8edb02d20f0c27e8137093e09d445f88b907be0cca0b5c13f00e20204002816b052e13f40bc42978272047442d417999b6049c9b5886b0a0636620b5c13f00e20204151800500fe3b6c0b483c309fa09d445f88b90a060f7c69b8c4b0665028609380a082bb0014038813f052e01fc0b58081054601fc14d827510ed04fe09f92df00e20efc040413f826202740388081054601fc152926128920a7c09f810f02ba3ac478882ad09fa116c26e413f80fe01c404082a3054a4984a24829f02624db413a800510ee218409f81791a5e0de465742a581da02740989205006601fc9d0807101020a8c21f898d0536454c98b8331064e099c0ec806f08b20a9221fc07101024e541dfc2a300fe09d432c43338a06137cab58e38852f04e409f8d9681b311ac7fe407181020a8c03f807101b20a5c20686990a060ccc40d84e886670a8c20685030d3217b472f83bf20ce3d5c203830f06660cfc3778ebb0546468c91d826d11410a5e040807101b20a5c1edc5ed0a06117c2c6834d8bda1a64281906709d23d7406d9032852f385412b42738546090c7b44257854615b210fc5ed0a06163422f4125826a150c43240d9810201c40928ac107ae03648ed83791a39049606c808101ce01c427c813f22124d3c39087250e2a3d340bf83d71ff2343a06cc21f00e20204151923b04da03640928c5f19421bf46434125854601fc09f88751f32228c1eb84bb18b1036604082a300e209b491d825704e62b041eb8297024a01ec38d87190f123d3427e867d01b24acc1c281372b350a5e67c89c11a3909ce25d8b9d04e5095e019808100e248ec960956b23de10f412b8ac109fa04a436b8d1d15461df212bc47123de10c40ce8b9d14724ccc68a8d0f182a33ca10fc0710102087c12b829725e61884560859719410a5e62f8b9d18b1095e127825918b1087e01b8071010209d427e8f5b158219f454785e1043e095c59a843e84af13f41a6846b1075087e02691ef087a095c69640d985460f5c33e8129130a262c376898680e3020403880d9052e049c27e82a304b60f6c10f859d0c1e11a422a460f89fa44c48ed895d18f116762f48694843f4dac12d84fd269219a410f8ca3194e17842f6850312290f6e04e8131021e217c09b82672a4a028214bc0d9024e01c4040825b00f6188414b83db1b12476c63d43db89fa106c4ae8ca0852f0364040812704b601ec310807109fa04c4435850b0bda21bc2ce8fa719410366040807107b60a5c06c458d8bda1a642818e930b8d0a5e27e82a300fe09d4932860f0bda1a6428188bf0b1a13a206cc07f09fa05aca9a82971102142c2f688830bc2036421d887c87b70a8c03f809d02621c2c1ed912d021e0d2409b91ad209a3172385c131013a44b40878349026e46b462d8ac318c1183e63291db1a45154662d8c131a390ac6435845d10dd03661588d1e80e3020403880d90aa2049c7bc812704b601ec38d875b0e26183c2dfcc4b1b0d1546040855101b1167659a859d21f91546098812705464c5c4dc847b84ce217a06cc071010201fc06c8551052e11ec2f48e7119aa49948b68cdc88f701fc23d855199a6346cafa84a9089e414223dce710b610a5e2df953522e20d3206cc03301020a8c03f809d02624e84902847b0bd20364087915302ba0a5c0f288c081b311ec03f8441026200cc06c954688f70204151931713721044133887f11590d3668e89db1a3501c604092c12ad601348f7843d170a2a9c2a8847b0e1a0d3423c8127006613f4151825b00f61c64740870b0272041c77384c101c2025423380710ac62bfc061470b824e096c03d871b0ed24dac9a48d8b1b1e17842f686990a061c2c5e18f2a8e3f17b4128434daad611c421e870d147201fc23d91ef010205ac1a68139142d1c3623d80810e3e1c32391c11d1f3a1f049fd471f89fa10f4264956b11e6137c43e813924ca1dda386c07f08f605aca9a8a168e0f45c468f447b813a04c49d0920508f51a5621d854b20ae541c22f43db813a17a421d8aa707b63ffa334cb4918ed183e5fb916688f700cc960956b0c8a154c23d9153064d0d361a68d888b7f335c4ed8cd48b63334c5618cd88b2f19f459a4595a68a1f041de458d952a1dba0eec38703b915b61348243114514464d98d73172d137613a88be8977188497944b58a023eda1edc76f263e04521e6c25b16910d3666b93471b290b3e3cb87a11c9e1c747e788111a490ac663091091a59054e2ef8ba681bf11dc0a940898a46021e1248e088103020400280891a160224043808109fa476c2358c571ce2333c06f948f0f3a3a044578067262e39c41588cce81bf476c62b8e71199e11ac27e84410bd247bc68282b1262e086403381290cfa22bc6f880df0f7d0ac66788e7f13821e7c033875b225a0d244dc952c83af14840188249034241e47e940898102021c0e382cf000a01fc0eb80331ce2336c0448d2f13b634a42b5820c81132e7c23584fd011234cc939879f0f3a1d6c74088af1a2e44b498b8349247e33f2044d35b0111075e0438081038e075c1678201006611ac27e8e71079a0f6c1a692730f3a3a0445782b124e61e7c7898797082612d45b18d24896b1e8c290803300fe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x181482c40cb88762a9c2a585e921ee39842c84049a6a60124065841300e231540eb8c5d248254cc227952f0a0a1e5c3d1842708e2484c0808c5083af01240658c5500e211ac0eb82811ffa315a0ebc0490196315423591790f3e3c4c2958c610822075c62b822704aa41746c085ed18c9075e024827d01974d4c0388f510196075c2828057052e09fa1dec6751ec909fe55e91930f2e1e8c20882a304fe26e4133844f008a109c51d846b091e28b499f8a4883af032c0eb8441054626e4a4e41d780e23d440eb433380361722065c07106660a5c038833300ae3d4455e841123261e7c3cb8f130f46032c2f8801b0b9214fc9138cf71a4e02bc695433380e23d441dd833103ae01d62f88074866333c46828e5b1a0d075e55e91930f2e0b646928cf903ae34b216cc41316c50ade03f816880934d4c02442978bd216d2145cf5100e1015e1ad871e809301fc024828b18ae2b0c63085e900ae01c462e9241089e2dfc8288c5f09524c12145c0711ea203c40a6825d04d20a2c11c824300e209fc2d891a7052e141438f87df0d0a040c4a58a550936290214bcac31a590a2e6828ccf2586019a12ec0f1006e04cc07582fb2786573c0608bf9003a2634319941907d6502c12e404980e217c4024827d042652e41408c5d2482113c5bf85b7239a51a2140c5f108761674a69950c84fb01c42f8841318c21484939879f0f2e3c4c5b182a528d2319428294ed0d3204fc221404985460eec2f894e90422438c7ec827d1fbe0124104427f9586349a065c4131a1214845b182a50196341a03ac44100e909f632285ff0c1619045c58b9a810704cc901407180e20014041825199da4d4c6e0422f965e4af457241eb8bda45b20bcc0271ff207f494a416ba5062912083c24f1d9e019a065c71f0705026615d87650ece1d5477a90eb2465020e038807f0106026467280cb1b7e05a40b540cb80e2026467280831b5209040658c8100762d1a065c071013233940418da904ea05ac2f0843d258223dc2e088ba8133020c03880990196041c23590050f421c747e791b718fd05a62f480578a96015c984410780e2314c6708ceb007646ac13a8bd10f2e33a4727859d1a01032e038846b02f208bc01d8af302d102669a9808300e233842358ac319d611042f491ef19ce01145bf8ce921e633bc33a85e315c24ec455b40838196020c0388b21020e33945e98bd71902367c01d802714ba068438d87130e2e42443ad8e4f0f463bd4137828104fe08dc9dd8dbf1e7236ec4af8415089e48048bb80e901ca005423a8098820f020c0388b2101960a8c9a98071000a314c66f90db034214aca168de1138249d473d8fd303f219d42f286251001032e03882a31782080404180cb00e217c42088d9f03d609446de87b1020e3d6414741eb9b7e02bc6e141079b7e10f49608ad32286177c6e182510066041a065c071052e01c43d88b2126a6337c0d08e7903ae07b4673803325b5020e0f581ad00e20014041855f04fa032c5b98b7719ca339c629828b0826113c86d91ab1de6338c3cf8797049a1d6c3d1877528ca10a425384a5053f149c33940cb85464d4c5e98bd71b760a7c0658c80851707ac0418515042601c413e82a3178233946738c530826113c8d593110f2e33a43ba83c5218509f610982a3178217c42a5930908761664219801d002e2e1413e408383d60a2c03885f1056e339414f8c811dfe3d0407087130e324b7c7278e81148a22347d992831b7a19bc0418dc2856f0994038829726a649cc2908c530f4200ec86d91830e2207b402e82fb26ea4ac407081a91d6a499a145c071052e0a2c672829f1b6a3204095867d004e3d0488f8f1b0e3615bc9f142a58cea177c2d141eb80e20a8c5e0820100e239642f8828f008a0a5c0f582a505174d4c9c0828a854b36d433e8b7f1b7a1c7c3ef86851b8619342ef8b2e85174d4c93985211de6518a0f5c21105462f04132927105be0b641f4828b26ea4ac40f581a92a720c9a14fc24f19c90a5eaac8cea851f339c9a98dba845f32049a38c7e82f32b0c670416b9b52312c6dd4169a1f636a209fd46d0b8d04e616d82df051e55ba083d56b08624b02040c43b2a1901c6040800500e2041c09c813f048205a42a1807b0e323d3427e8005077a19f459a8d8c82d3361427e895d1c3104fe0028cdb1a2e13f42ca4139820e01c404080050272121c0028139048201ec38d87190eb63d3409f83d702d204dc27e817c82d34924998413f800a4d2470c41399a2e13f433e8259025204fc09c84c6827f04a41eb87c70f921e243a2838529b64aca09cc46b1a41041e0838071027e00140ae808102d213f409c816b08362574652416b89fa001463e936b01ce44346cc88550a06365a09cc4fd000a336c631813901ce4434391817910a905a627e8005010201c409f8107006605a40ae816b052e08bc6c991131b190a5e0028cdb1a5204e44ed88810e4605e669785031a6d05ae083803302d201c409f800502ba020409b816b02f208be4ae82b682f3364c12d8ea482d700cc0b4800519b634a4254844f008a41420b4c43d20d5057608e812719b5041e0ae813f00e2020403f816924c2199427e800502d6041c66d83cd18f905ae14b817882d3057409f807101020014076816b02d20a7c27e81078272045c070810707a60e241c9873b10f2) (ReplayFast.packedGroup 6 0x9c021822909e2379c01b811127d22b047ed8547057e1c6c38981991b121d6c7258137023d08a6021807105460eec48a80791bce044456090d72ada1df203cc027007601c422984a3213a360c1148b2500f108a615183bb006e04449f482bf1afd07261f78071080a1ab491a807f1942080c22984a3039218bc1148411190a4a3c54d8a83050a325c15cca471d0603fa142c2a302ea0d7cab087050c3e14f2114c40505460eec0888285192e530c1b041c9880a48d415183bb0dee1be41428411251e2c1c5848573160a279c2a9921504520724726428585460eec0888795192e559411ad0bf18ed080e2788ca083ef01c42f884ef0a1207dc6518e291c6200ec01384a30cea42746c1927b1b16385c08b809d07f20d4c2d5810d0d4e1aea0fbc0710a1213bc2f881f708ae177c47b41f780e20a8c1dd8c331c5a329c25180431b0637b40888d1881972ab4650409980e2012406580990406141468d8d0303ee17a40f58d230bc608b627d891483ef012403880cb0132080c2828d1b1a06347c0fb8c5b088607f40f58d2309f619344e98ea3159907de68f850500ae348c27d86750c9a08b468f8cf52bfe10440fb89e71d462c22116c7df1632097434242039a3a13c468d90010f521f443938137234e334c81a80708133032c03f8169009201c406582030516316c68f823509f6348c2f6822d04de340c0fe85e11a1a026211acc5b1a06347c0fe85e10a0a2e245c382351a4609fe33a864d027108d628285ed0d3227a41168f0b26be47b2101c0490196340c1458550827324642d98916819701245c48b8700e217c40658c5b007604e468d8415089e2dfc68e94ed088647343f181438a0a1a841fc956129aa03cca9d85ea8273012403885f1170e0a0468f81390a0a087c69182350bbe13ec33a827d118904e602480710502347c0658c5b0be22e245c3807f1a3a13c409c8cf5046a57fc20881fb0a1210141f789e723da0724669814313863c0c9918bff04510726096900b279a066c51085c88273347422980710be22e245c380370222343c85f8cd327d20afa088c3f904ca03ac09c40cb809201c42f88b8700fe01d468f80cb1a3657d45bf8d1d0a0a015c69182350fbe0ae2065c43d1cb2534c11a4049a6a6012406581c90221075e4118796839301c428281c9104652420e4c0710a0a11ac8d591cd0f2e1e7466a8e4f1d0212a41de8d2b0d3213a41428f5e82230444065804923561e5c1678e4f265904460658071022214140e481d719e2341473f87970f3a11ac10141d7839201c408885050196012402c85f108be110c8d587970f321e8c14f81d7089e09fa0ebcd2b03ae33da14fc4050bce160c9aa427fa13637ba0e4c0710222141406580490392341423591ab0f2e1e74101c7a31d02495c2389213199e12a41de81eb0705072603881110a0a0eec065827d0c7a072434281031d6e34ac68c92c319b90726202834c8223032c024811103920cc20ebc675049237820e4d1ab0f2e1e8c3cf875b0be20724692844f085214fc87485c88393075c8d541118222072468293111a0d07262f4855f005600ec2098071000a084ca5c91ab0f3e1e5c3ad87a305ca0b646928b911582113c92b84290eea093433e8475094e0a7ca32411180b2110c0888d0523fe34245fa92568223016403894d3078a3a24290879f0f2e3c4c16c827e81970444024802b00b201c40e482a3159246746b8843b0196145c080841f0fee11ac977879d1d0241bc1de8cfe83930444024803b00b201c4101850503920a0421d80cb20de1e4c1c18af9079b13ec56741c980562af4208841f0f421c440e48abd0a0a17c422f813f043e1a7c23583cd1a6a13ec33a8aef246e2c2a1e6c3cd09f6177c58343cd8056107c3cf874d19fe07ec21642038222012402c807104060a0421d80cb02021fda101c111009200ac02c8071157a104420f879d1d0211ac1018227110a341c278877f09a2279a101c02b083e1e5c209820316c634b2101c5f10056107c3cb841304062d8c67c80af1a61080e038846b0056107c3d08711007614241018cf903f60184070956110122b02101c1d7083d07266788e7d1a11054e28484050dea4e740cb41118222167421d90570fee118423588ee822301240388111159211ac8d5879f0f2e1e743ad8e4f1d02304c69691cd19b212a41de8d350bda12a413a8eb312ae0d2c07e8d15256a1312088c04900e20eec101850502223424744846b0f3a3a040a9823b079a0e0c0e492fe879b14142f693790d320efc66784a9098a00dc08b84cf07fa0bec9aa91ed06ca031497e945c82a7342401583cd07062be40a943cd9a12148401585ed28ca0efe337867d26c5044628285f108be04fc10f869f04fa27b40888e890a420efc3cf8f13049a0a9468c41119a6a2cac27d8a6d022e04445fe43bf80561484081946484fb14142f88f3d07f20994a6a81388407104c1018d091a0e3a2425184532605080e03883bb005600ec02c8413078a3a24290827d0f3e1e5c3d0823b1e261c441df85f107da142420293412a2a53740f6820f040647b42e280610ee203849c38198878b34b422984a30afd09f62098e890a421e7c3cb8f1304fa0efe5b1827f854a34c213ec52100e217c40158509080a09f4a32866f0cfa1bd437c8ac10c5e0994335427d9d12075e16c87968203)) (q (ReplayFast.packedGroup 6 0xb6469791cd19b612a41de8d3703c605ce1fe813305f6072437c4153887a117a057c049000a34840348071247a117c699843d24e6318c3cb879d0f663a040a981731a6e19d427d80ae82e74bec20286f90dea18bc34b91cd19b605cc0f1d4951a2d05ce202813316c9054e02480051a4201c469780fd08a613c42519357022e054a034c04900e200140f180690a0a142422e81eb045901a60f1804900e200142828509045a01a40fb846b005e40ac02480050f3a1e84740871d218238341c14069809200149a98e2b1c4a05cc0348ca482e70014024807126a638cc13a94e725ee05cc7174275800a01249a98e2b08820a14717422d809200146978f591a51078e038850500e2078c22e8509009201c40028f5101fa07ae9a988fb1c65078e0f1800500e20124282850908ae07ac0fbce0128ee38ca0f5c28b000a012407e846b0b3e3b820f1c071000a0124282850909de115c7a880fd26a638ac7198ca5094619d401d802724f642746c181171b1a3864ab2903507f2062428890c9039303043169123143a2fe207ecd2118c634bc69b846b005603f20a1c4a902464842088c46b148503f633a8a5681971d4c72782751d6603f44ab40998c0a540a03cc4fb14a501de12a93d080eb093c793406980764ce43d287ad0e2a1c443948f411e66433411d91868093012404c807900ee01a403880750bda17a408885e90bda141465180cb194d04e633a813880eb012404c807900ee01c4034850500ea050c0e481f70e323a0415b8071045a47342df928303c6389a0e4cc8d194e096c2f184fb0cea28f47928b15192e0e7c1c689a717f64f3a0a1c07126f241bc0a1803b004e07dc38b87191dea3a0480881eb1b0e3eccab9866f171e384a03ac099009201e403b807100d214140e48075022307dc38c8e81052e01c40bc8110852f01c4116c3832506359a0fbcd0d1e810726024809900f201dc03481c91a1a01c49bc81d50e323a0438b8ef51dfe07dc6ba83bf1f6507de013803b00e24de477f81791b163eccab9866f171e385a0eac027265e3fe46ba41c980e24de46518c8d279e096c2f0807b0e363c4c3b482751ece0af433783d32041050e6468c4b193d01de0388069037214142f880790132012403b82810392093c0a141c980e21c6474081c91c4e47349418d8683931c4c3d187151bde437491341438a0a3cf415183bb1e82327c22791cd0286075203bc07100d206e42f8850500f2026402480750076009c0e4823b04c201dc38b8ef51e6607b49b888f480ef0a8c1dd84c900ee4cbc86b827d2675072603a803b00e23d0477f87170e32038477a8e8102224734ab081c90bbe08b20e4c0271b1e55cc68c4075994601d465341b98be2141422f8405053e14ec1ed407980f201c4034829700ae141404c80491ea206e42c58d0d03921c6c789894903c7312c1c141c9889e105403891cd039240fc2df41c9870635d4254914d250506e67118e27019713ec13f407980e201a428285f108be10f414b83330a7e3cf402b8099009201e420a844f244e1e947a58111019613ec8e68c3a822338c494193c081971de425491cd13a2363c3428a73015f177c58a40799c46389c03ac4fb039101a604c804900f201a403a83030bd20b3c172407580e201a415183bb00ea17a403c8099009202bc6508e21082a113c0658e2d03c6044427d81b88223308c15183bb022233ec86941e389523624096809d206a04dc7fd91d30e41032e22785e9142620da057c45303ee01c464f803b004e128c278909d1b06361c709812d07f2093c7a08eff0e2603847279243032501a603480790132012405780cb194237f40bc8e288197032c7118dff19464004a948ff88197032c01d8027008605e46ec8dfb094613c484e8bcf1b0635d407093b8815f01a403c804900e203c40f18dfd1c5217841988e2d015e13ec33a83c4866314242f6891510ae126c24b84911252240c891890a83c701c425184f10662078c1f591a7200215ec3d281371e9640d47aa8d8b022e0a1432685ab257a4be21f5c1e30cea13c47118285078b193497c845d02710cc622980710a1217b4198868b20e637ec71185e112290cc62f6801b0b950c0e6fe8c4b1c410b96229880d1bf50b3e22981f7894613c423b8045084e1ea43e88e9f09a901a603c8099009217c403481f7057f110c22f406980e217c403480af1c4638a48d384a309e258246c540af850a38b427d864d0bbe0afc71687df1d3202bc6f3428589e2078c32685df050a0afe2328172850b01c43ef8e99015e1ef20f1c4f1094601c471391a71bc615ea034c2a3077617c428494d3080a0fbc00d94dd0412408c077806905460eec2f88509080a40ec1f7801b041217240f1906484531d4453a41d5846a325a03cc099009201c403f8079023f0a040b44079851601e408f8ca31c52304c6ff411f80f20a2c0658071007605e40138043077637f484e8dd9094613c46ba8d83023d032e0658c8c823f04b40ea4079851601c42f881f7246a047c1148ca31c5238c401d8027094613c484e86750cf201e46c589191c2e0984ab2838d115508a6142822909e213ec7164285994e080c0e4c6750c9a12c208fc28b03ee01c42f882a302ea00143568405023e38a425184f11b06245447183030e06179208fc5f1051607dc1f78071080a48d415183bb0392) (q (ReplayFast.packedGroup 6 0x1d8233cc005176d19ce0028cb68cd700146394287800a0a1a0a3c005028d19a60028c688ccb00145da4659800a2eca31ec0051a7918c60028cb48c5b001469c4625800a3532310c0051979187e0028cc08c1f0014635460b800a2cf22f3c0051a8917960028c668b7f00146a045bd800a350a2dbc005198d16c60028cc48b3f00146274597800a33222cac005197516460028b6c8b1b001465f4589800a330a2c1c0051aa115fe0028d5a8af700146ac4571800a31b22b6c0051a9515560028d5e8aa700146374551800a355229dc0051aa514560028d5c8a230014638450d800a358226ec0051aad136e0028cb889a3001469f44c5800a2cea25dc005176112de0028b6a85ff0bfc92d44b191360abc459449f91be23a424588e08473475c38c8f4d0471126e00e80170179121e03e933d0e2511d61488f3088d3058453d433184b60cc2232c5f729890ee62fc80532ba2205c259843b24c6036c24093871d5e082c30286130caa0b7c37883b904ca1a1a230c7cd0fe6136c8e182ce88ab11dc8df8d6488a71174562444f848229ac286443f8876526a219c5f30caa166a216c5a70fd21072214cfe722bd053e15181750d0a10349168fb9029d109e20984151b75106e0b18a7a87df3aac19943ed9a42150468f43eb8a0654fa1e6c4a9229a3e721e2c67d049a29a48ee87e50026509a1dfcf1f2a1102fe05f80c1013653ea199c52129f90cc603d8e471dbd0c0e9e7807a85cb36fc1ef8e3085b3128c90c42d784c639ba167c5d51fc50adea4f8ac0853f174c52c42978ae21554493428b8a2e28ca142c02d048d09d6095894e848f098429182d700f903be20980ee847313f47a7422d889a42fa10dc53f23b1082623b89a283ef175c15e83b10b7907ae9728f712355078e17d81d784ee175c78987690eb6397415d8e6b0a2e2e820c9c5d71e4905e60058ef6815b07d40148ef5015a4f520b9c5d72bc24f74a1f40c98482009c22884a321aa43040098e568093032402441598066086a040c43b170a505c2ce85e90101054e653936b1901053e7d08d1881fb048423140cb824e46c2057ca2d147612dc525407fa87a42fa038c63126e501a6209902c80931e348f4404380861072022cc8d190a1044651822700ee36042f68ca680871f148af403b8cfe37da002c04500920014021806926a6329403f8e011ff21c64740825b007619bc03890c51dfe37ac0708fb3006e36347c192df292501fe0228069000a01240219353194a19bc013804900e2001403f8e2b239a363499787170e323bd47408fb3202101fe024800500e2009c22984f10946360c93d8e19022e0fe44af8fdb01c21c4c8d2819280d301140348049000a0a2c712817300d20014024828b1c4a01c46168c2f008603c40eb8e2b0a0a274434285f9080a40eca6a8159041101a69a980458086012403880051a4201140348f511a523d64697850500fe053a034c0450ba201240028d21008619bc0388c6300d246ac3cf8f1300fe3d9c685407f9a4217e42fb8d370b66200c699864d09f61484584404580920014038807f1a1602bc694844f008a3d6469791cd1fea336a057c005009201fc6858d21008619bc0388f5118c646ac3cb82d91a5e473466d84a90196484203fc049000a3484209807100fe34a42278f591a5e14148e680af19b6318c25480efa60646aa03fc005009201c4690846b008619bc7a88c63007600ac8d5879f0f3a1e8478987b70e2201a491e8d330a4201fc07095610d0a345c2028143260e066a03fc061272207b469b91c1047616a2034c5050a1203f2021c069008601fc0778049000a05e4712815302e5075e0248071000a13c425191a70af658146c641798ba20124038800502a638047a88ca51ff205e438d8e2f1e2617cc79a8e3282a7001402485f91df238ca077d35300ff010c034804900e2001469080ef1a5211ac03f8d0b1eb234bc8e68cdb0952053c63191ab15921e746998e810be60ef469b414f9a1603c40a78d3306b608e469b8cfd0cea00c412a9510829f342c2e8855f0a4249cc2fd879f253e3c4ca3c8d1680ff17e42fb807e81df01240028d21008601a403880ef1a163d446318ac91a6610ec2f98d370cea0f32077c049000a48f42fc807f9a6634dc326846b0cea13ec57a8b190b122b3a021c069000a012403f804302a64d4c9158e2501de3294013814e82e7312c700414f800a01240388b7f1c5647346c688232bc903be034815326a60014024807108be110471780ef1c02178449589150cea19f42788e331c324a7c71540ef809201a4021815326a600140388e25089e01fc9158c2d185e2dfc71580ef1b1a274487640ef829e091c81d840525f603bc1044153808601a402480051a4234a40578c63262246ac0eb8d2e815f0124002845f088234cc93987970f4640044118d2e808701a4024800502a602bc9a98ca5008638040bc8e2f0876009c86087191d021c5c77a87131c9e096c0028049007601c477f9233213e03846f581e31c5647346c692832ae638cc0b98e1883c713c486682ab1595010e002804900e2054c652923d1c5e010c6f593bd1c3219f413189191dfe126c2488497125e243c89189068393074418040af80e201a40a98049000a348423580af1a16318c01d8ac9005646ac4f78d330f2e1e743d08cfd08763a04388901101c2) (ReplayFast.packedGroup 6 0xa205fc05508f211f42a4854f08e210ec00c85b7096e16448d5879f1e26021c2cb85f30a0602c433994d307e2165499a95e10c4102c601584fd02e1021e8d5879d1d0200ac23584fb077a1eec25480e70c6201868e6867280ab10ec00c85b7005212dc2c8956b086a167c00e8055005601842cb85d50cea01c42c4846b235613ec216879f0f3a4a2411d8f131d0212a4a7f84c70c62145c08b810f1f1a058c0e84061aad6167c030858900e300644e685b680c355ac2cf802b087610d402a8039005212dc2c8850309ca1a740e891050caa10cc28b841f0f421c4402e80e112a500662c6811100c2140c2c484ef010e19cc05b861f00e216c421d801880e30444030846b0a06162425184ef010e19cc01492730f3a02c4740863126ae045c0694061822200a425b8591045200dc03090c900e202643428e690c521b9c187830d042e11bc05f80c3073e0d92038c0610b1a165c33a80870ce608a42f4846b03a600a425b8ae11576178c32d859512b20a84073859e80c30444277858d0b2e19d40438673045200a42f4850b08d6074c143806115762b842f186b70b2a2ba410984e10b36145c2988df108de045c08e809f021e18c2030c2290222021c28584ef0b1a165c33a86730b3a187c2f4846b03a6026418e859f0056039c8d5804125121e8425487110c6201840388780863b16342cb82290bd211ac0e98029096e0864100859b0b2a14c42f1846f156d0a1e2c6846b03a60c74143863315710c760e98d630b2d0a1e2c6846b03a61a0c4b38ab88453074c2c685970cea044427780870ce616c4290864d1be2045c08e85ab0c622b540388ae483a7115c088c58d010e19cc01481110b3e074c2d884fd24e611ac3ce8e81115e130431093170c61074e088859f0bd25312088c0870ce60444623861e822300ac043867303a616c4744879d0f6e3a0427e846b01ce22bc25093910c4219242cb85ed26f616541fd86f90dee19bc34c811083a700ac043867308761c8427f8170810f074c2f4858d0452165c33a80870c3e10ec8f7859f08be00ac2778505022304442c440878b1a0a1c2828086850f08a42cb867503a6163414384410b3e11ac8d580b709f600ac3cb858925121e8c22284a9063a4802143c1d30bd2117a114c1d30b1a17a425b835b0b3e0a1c114861f016e16249bc90210c620ff4a4a8620845314242f4843b0a962a9c8458228850f074c14386df069a3bb430f434d850e0ff4310866f03a60d6c2cf858d016e050c2c493790c610a1e33782870b2a00a40e9858d06b6167c01585090d5a17a412181690c3e1c84a32851713f616249bc93550c62163c254814320ce48443108ebb11b50a1e0e9835b0b3e1424014840525ba48f41a6861f13f616220e9c5b103a616542f0858d0a424ff4939423f8b62165c2c6852124e61e7c78982a483a716c42f8823f03a6165c2c6864d0bbe14842358ea1267e2bda0e9c1b90b121634a4681d2847f16c428b858d24e61e7c3ce8f131d020a942cb81d3037216220e9c46b005212dc9ab84bf022e1884132837c832b0a6c52f404d8c0a50aa014c58d09b601340ca86730052187c27e80b70b1200c4814879f0e9a1d6c235879d1d0213040e985b70f421c447899415047e16c42cb850308ca511c2cf41d3854600c42d6852b13820684124913b046e5004a3281d307664c6c2658286832b06542db804d09b600c4014861f016e40a4a0a85890f2e16c428287a308ca167c5d793a9063b4e94318419589b600a430f804d006202dc2c481b90b2e19d41249510810f02dc2c4404d8b2a036426d4029809a167c043867301ce136c026859f0b1a00a4a0f85b082ef04c4060402989b6013404386730b1a167c27e843b005205c68d5846b01ce1e843dd871108e24df401c8434810f021c21d858d09b601342cf802902e2165c33a8177265614142358a570b1105de33a859504aa178ca724171810e10ec2c684db29a603642ca4087809a167c26d858d0b624c343cf874d0a4a021a008c01122650136026843d257e05c495b863082e33d4433984db23121632069d00b01a6188404e8037016e187c7d184a3099212dc2c881770ce605c4094918b0b3e55ac8a9938682ef02740a490bc81a7027401b80b70c3e3e8c27884a3099212dc2c892df05f6368cab5859f00562eac337900b1d62033c1d283c929e24db205bc46b09e2128c23b80b701ba107406980010ce635942ba87a902ee1edc24e40dda67a1e5a069d3110b3e11ac27880b708ee112c251841d0062136c069825d0c62048c31040d3a06a053409b84db09ae00c48d487cc816f128c856920a80330064391859e8163047482380032415006633984c923de187c2af850b0d5a0064069846b156611dc22584ef01c202c405b87bb133629f400081290656037a069d1ef0c3e11dc00c8033094625440368039032a05dc2ba40198066132425b8591090a0064069847f06220c7419080dd245e185c96680228e4711ac015931101ce187c50187ba8e43165c2f6845e839f073ca84470d8646562a385c02d1fad1c1612181d68bdf17bc14890070122404c027815f16b11c0e53484a90eb91bb6008844702091b5e12d807b0e361d6c119819d1e264fac7488517153d00160028d3a8d4300148f342e3800a0b8a34fc00517b91a5e0028b1c8d2b001450c467f800a)))) (q (q (ReplayFast.packedGroup 6 0x3ec0c98c9681f7004c65285ed0ae23f1c5ab8b5301f606c48fa81532441064e6dc80971942004c65285ed194e4b1462d415387ea04cc2a382f72a3e030424d8967011e48dc98c40fb802632942f88c8d0bda03ec6534097802632942b88097194e3db42f68475063a1a6428181b118ee13a462d8d0d043e419c2e381371dce327c238853f0e5e00243d2842a812f2d4c5ab85710026329404b8c9722fe3f1c33a81530be20a447fb8167012206c4193816107e6439c63b82db19463e7411d85df1e41054e64681530ae245fc0098ca51f8e025c64b8b5716a6055c8fa93012705054e07d81b0812f025c63b834b049a0d7c0098ca50ae219f4084812303a61e0c3df8385268a0f4c36a83db194d025e0098ca50ae2058418e8ca701223ec489e8291022e0d243c38c8c8027316c04b80130326323204bc013191a15c404b81531942316c12d81f3040606c410d8713216a0c0a10dc013191a15c43da933d193e47ac975826f0435080e12d84f5066107ce0098c8d04b6328425184510ae213bc10181b125e61c4c3d9933d25c2327a0a9cc5b002632342eb85ad0ae2054c0f98c7709520cb40d8938f24ee46cc1378c9f0d1611348c29376865b12a40098c8d0b5a15c4911871322d6526c64f415380263234282850302a5025e22b809681f74dac62d4097992e004c6468571012e328407d8c77065a052c0d884f518b6096c198d2f3105a5692196cca1065a15c207dc57101f604dc196c817011a327c01c8b7e81f703ec25184510026323462d825b279e406c389807d0006001c8444097802616b42b881f318ee025c62d41f3a27a0584a7983cb012202cc14c40978ae245fc5ab8b53012e06c40ab80b3260204cc0cb4097824212a40098c8d04b6175c5aa8b510ae2488c198871b0e2619c4789876922d6397464f91eb102e10ec137813719463a4419682bd1dce425c28c81f307aa025c37d423f8a820f02009c571047e004c199846918ed0cce2b883330952004c62d8121047e17e422f84b316ae2d4c8bf8eaf02ce093c1a685d3194610ec1058c9f05ba1054226826f0b010d36009833318b615c411f824f024212cc5ab8b5322fe3abc2fc8167064e074c64b9271190a00b41428f1b0e66328a199c5710b5a004c11f82d918ee329c2ea8c5b0cea048418442d9a27a455ca79423f8ae2004c0b3917f0b5a14142818333227a51ac0b0915709da3d2430991c884073284228857109de1424653868d0baa128c7f68053193e105423b823e80273284228857118b6128c009834d193e4614101850908c2329a101cca10946316c2288013069a327c8b587bf230a1f341018ca70cee0b647aa83f9297d080e65084a318b61144009834d193e46143e687a50bf2327c65084a308a215c474b84770406109457e434d8ae247ac40b927f04de04dc63b93cf1f25004e65084a318b611442b881b1024e13d4009834d193e014c8f5923d04de328c12785d3050a3fb41e28c850d1a325c1328ca70bf228f21a6c013194206c427a8c5b024e128c22885710b5a4614344916b0f9a325c3df91912696329c33785f907f61bd43459095289e136463b81371f5d004e0d88ca109460ccc0098c9f230a1a243e68c97227e50ea009cca108a206c42b884ef23d6205c137813708ae316c931824f094611c4970919b0f9a004ca12433398b606c41998503194e31dc08c8571069a1efc1b2844d193e205c26f845724c50d962b88c77095245ac80d948b193d059e0b393b6869b31dc2549190866731dc62d81b119420464277845102761cbc39e87cd27c244aca0d8144836306c4629431d82c24f4a184c24f1e450a6e06e902a850f150413b844f00162f1a05fc6a502ce02fa141c1171f62032a11fd0d109a908a69798e832695084e12d85d7004e23247fc420d8be20b720e9c34b0e0507465d18b93171a2e6c14f8b38832b345462c8d171a22306468741638af61a5499384dc8223112c22a410fa2b6023a069d1df0d5602fe1e78090816f014c39840878fe223944e74071825213f4536406197063a22014c53b0b0618f42b6841500510156254828280531134a2940198b1a01c42ca80550c3e00642db80290b6249cc80e94090f2d00a6030859f0052021c2ee8672810f021c2f985970cea01842cf844100e2165400c85b707be0a6c1218277140a298494d8a5a810f01842cf8441003216dc03885950bae0652030c0550c3e02dc2c480190b6e01048d58baf0f4218c4388937d00c101c600c85b700aa187c226802900e2021c281858d08d602fc2d8935b0b3e010401591ab175e41fc3ce863108e23a04909867309fa22bc96e8620817f163403885f9003216dc02a861f089a00a42e985411832501ca6585bb0b3e08ec137937e810f0154043861e80e3015430f8071010f162405b858c80e3165c33a80190b6e175402a861f005201c42cf823f042617dc2c6802b235611ac216879f0f2e08ec78987a30b464b1c28b853f26de1d7a038c01900524d6c11f40558b1a00642db802900aa16c4290846b24e61e7c3ce8f131d020a9419994ad0b2e19bc33e823b0c420bec955867309fa1304318820d02624b7caab900a80bf44dc939405580aa11c421d84b70b22034c2cf802b00e246ac2c487a1017e021c38884370b2e00e42f980b100be19cc0f692fb0b32195488240d38612) (ReplayFast.packedGroup 6 0x19d43269445253a2082142c21f003606c42818c65003231447ce84a90f7e45ac62e843b03e5087e127801b0362004c093914e827f044422f93cb0886023c046813f0b8a26aa088c5030bda087c15f405f8e6a0c5202ac0550506044414292d30666317c6308c6300be004a042c08509350a16009828506050e160008b7e8607015418141df849e00b429181df0e150c0e1998c5e85c72c442d98b0e850b04449a98c6118ba092e06e92728223004c9a98110840f17dc22f93b325a6205c93183b90fba184c069411185060a8c29c805518be128c0888c63216e0a4496990070362024462e8039026e15d2088c013022211ac02a8c5f040e19f462c92dd18aa44dc8bc4207802611ac02a8c5f09e2104c5b34111850601541998c5f18ca128c279820718c61a342ea8fed0072014c0888c5c840f0ccc632867500aa317c2518b390506004c20982a30a724b4c80f8c5d0476112c9b285170a56081c62a41e98256073e278894e80ab0a0c19981e9039e51ac02a41cf80362ce459b81cf18ca17e4009917f09663abc0f4827d18c6059c19381190952092c137940518aa55bc9388c9518b204d4a41424b811e47ac16e803918ba08748928c60839f12cc0b3917f16722cdc193824b0bee073a125cc6104fa07a4631801b0362004c290846b0851073e00981e904fa318c00d81b108d6073c126824918b249c462a41e9849607a4141424b84960a0e199801884970a447af828283d312cc0b385f1052202440b08119026e173400d81b1023a13fc7ce87410f8e1efc3e48f131c961c7494980031fae2cdc62c90e524e2439c62a8c610a460a9202ac1e9070a092c00d81b1002611ac9a98c6304fa11340e78055049a31449568c588497092c281828386663192125c16722fe006c0d884b30546117c79e80130a72110c9a9820b18c6319413e844d1d5e015475e82df05ba3144178913c83d317dc0f482e308ba17e42fb85d1070a092c63183031965092e1258c6118ca1504326867515b616cc56e424b8ba2006c141824f060632c42a082851452092c6448f8104ca040c56e430380360a0c181438586663172171c5f9003606c416c811905c631746558cad049e0efc7ce42e3803606c42fc82d9023210541718c6306ca3192171c01b036217e416c8119095213f4171801286cb11341e6435d82c253cc72293c486b73d1c62e42878bb60a1a1a6c14b012202cc9f982e684fb006400d827d03610b8e01793cf241909f608b811d1f6231420dcc47710a5055e8d58d22828f510c8d5407799a6015e27e925c805336a47bc8ce08037006c0ab80290ada4734316846b003204847724029a39a00a40ab863d1e5a0062014c50502ae05d426484a9003204840148ff9004e1c4c38b87191c963bd43cd8e8105c646ac941857f00ae13742f987af087614ec020916b2ae601742bd85831f661a641fe92a480af3fe438b879b2356199477a825b0bc207f47de8f171d1e08f479980e901ca0eb40a3803f0e6d00a60ab801904b6048400d81b90ae23d4413e84dd0bc201dc2f3825d0b0600a433e857b00ae15fc3ef868509f61934117407782ae00b41238e750af61c6c02b8f1300ee15fa13ec157003216d41ad85dd0ba215fc2f38675005a3c6a0dcc1570032096c090914e80e71134275401b82ae00640dc833326a6141479e82a3239a2744002863d0b06006c350802d04f9006e078801b05460eec87182111fbe01cc22c82dc86674d4c00941b982ae00640ab9353004e06e4264858321ae09f48e6863c84fb545c3898e4b0e361d6c03f41b982ae00649a981570032009c28283f924fa18f4254812104fa14ec19985e704c201f4389871922d63a042bd9283037215fa13ec157003214141fc927d0c7a0484013923d09ba09f42bd82850bce0cce282835c84fb055c00c850507f249f431e812105460eec0dc827d0afe33ec2ef94aa865b00bc013801282af45fc282927706660cb40ab84e909ce40cc05f433382ae141ca3e833324ee02cc8bf95fd250e4bec2a34349aa563fe2199c50725190cc619d83e724a10cb68e3805100a6005c00e8157277e0cb428291f509ce120c0cc947b01850cb628291c7009e014c0ab85448613185c04f94b4860719d4184423589e2483210dcd3126a638b20f9c053102e498cae880db1be9064e235801282332eb46284045933e004e0c98013194a15c45ab8b53008a06c407dd1f524423f1c04bc3f50266151c0a985090335011662d824f03e631dc62d811902ea025c65084af032603ec0098ca50ae2011414892d3200e024464f804f136e105422582db28420994acc404598b6025c65081f318ee04ec27a811902ea12bc0098ca50ae232349118b4101421fb4773871308ce038404a94350ac6327c022820380a64c220f9c193002632942b88b5716a6316c10181f3036247d4910814b1f8e51d2101c24f032603ec04b8ca1002632942b88b5716a60a4425992d301223f1464f83f324e2439c16e8c85194607b401681a10a4606dc99e874683e7316c1278193012e32840098ca50ae22d0497984670e361c4c789933d193e014c98493950089064e64b80971942316c09582630326327c2258203036207cc11a4203812e429465041f3a16a15c20c9c0971942004c652857100a64b4c9848c8d194617849ef81d30362482463b40fb8ba2)) (q (ReplayFast.packedGroup 6 0x464064914105c24bb40fa82bb04f6199407581b50016016c0738ff90e361da42eb92ed03ea1c5c77a802700b60cbc12d82bb04f61d3417081191e4e19d479283e30f22039439540eb804e0ca409680eb0e0104b61948d7d07c5032600985d70032096c0038ff90e363c4c2d2875b0192143c8b44105824e08e2064c0130bae006412d80071ff21c6c78985a50e2e1e6c0138f270cf603243e98104823309e40f882ba820b09dc84991ab0a59032600680130bae00640038ff904b61c6c78985a50ff61da40138f27103a1f6c13b80c881d7038c97440c98bae07dc15e82bb089a16e2006c013001a00640648006801b004c22884a30032001c07589cd08a2128c27881050e361c4c38c87cb0f6644cc740800d023215fc33a85d50d1a1eaa08cc9cd0946009c27882750b063e7c29d85f902321a7c2e9882e8233132421d94d300aa049c11c90832b42227a006c1050e2644cc20b800d08321c6474087171dea1c6c78984a31f3e14ec25d8665004e179c130950902c615fc21d94d300aa049c0738239210608a402d8141027a11b433881ef0ef50416251802709e209d42c18f9f0a76196426491d70b7a0fe407785e704c201f4090863d013a0d4c08686ab020a15fca6985f90a1210ec37a86f7290e5582082c451094619d42ea868d038a477426e85f7108503be09983f904ca0bec4ec93bd06fa130a075c0ef0ad902560fd930d1efa16f2034d121000d01569a985bc804b04dc11c401380324d4c2bd40078506009402a8013049e001c034813104d2064c4534093aba247e40474069802602740038069066e0314174809280d3009402a801300d201fc0d88127049e0252049c013000e01a4049815f02b6009402a807f0362049c04e824f1f8a014404791f9012b00dc23d4093813a023404890d9002e013c17583c7066e024a03fc34d2a42052c096863f244101a60098025049e053c02a86470c12190c9d98b5f16962d6c99e87e50e26414c7c58b69036214240a582e7025a065c0ee837a80270094127814f279e004c9d98b5f16b64cf4817405f82661424435401380be00949e7809500d2053c9d7824f00260cb4209807d28421c6c3898f130eb6392c075807f023103ae0a780551582019c2258e8b1932080c64d4095804a093c009832d01d601f202fc14f004a4f3c0038055025e04cc02f8095006e0bec6d180c50182007417780f32ba2023404792211ee60c0409b818903ce145c0828cab09e20822082c26f08a204142098012820b053c9d78025279e093c02a918d1f5631d204ac133004a093c02a847a80bf00949e7814f00be321c38581e30e35017e0a78c7b16ba04bc09993af004a4f3c0038055006e0bec06280c1003a025407995d1011a023c910813703ce32bc082805f1951078e0a78055191e009401693f1002504be0d880252692004a022c14b025d00960a78c5f004a317413e8012804b009402a8c5700a64c240228c60804b004c02a8c57029e317c01280d904fa0d6c62a402580aa315c012803718aa50e400941cfa91a4d5a0e4c4a3046903ae209814f00aa1c6c3898f132266323caf08ac080d3053c6578c9d18c6128c095832d039d001e0098285000e119c0a78069195e318c017825b168206c4075908500f903ae3358c6300aa0d349e7406981d6053c0348c5f08a2053c62f841308ce4712034c0eb000e175c2338663029e00bc12d8069254201f46438ac10e3600dc0f140eb850a053c02a80eb18be154c09393cf069a06c2075c4510946001c2eb84670cc6104c15f860b098a00642f2802f04b64a8409393cf1f56183c0d8809d0a2e1484075810d0392144215fc4510946001c2eb84670cc6104c15f8c55006e0bcc0d88129023a316462892df05f60344121827722f6410c28b819d28a10bce59b8b39022e0a14209846700aa0d34628945f274e1efc3bf8c650a120ff40cb819b02aa029c13e8f1918b90afe08b8127279e06c4173920902965484028804f012218fc1e3898d064d001e1428467029e015464786691696315c1698c9308a2001c009857d00d2320c08b8127025600dc0d8809d00ce052c08680eb0c7e024a003c14f00aa323c2288c57279e015462b814f191e4714003814480d3128c2288413005e01a489995050e3a1e5c03e85a108410a16142846726a2004a142c01300aa315c142899f18c10a160a78c5f003209f41018c5c84fb03741c29028843f11c429f842a829f006c0d884fd043e09f402a8c5700320afc1798c65029e0f7c2f1867506060c547d8886f050a17a4631431580aa087c62b85e3003606c41ef8019062a239c7dc85e9071e318c89e8284862b19d402a821f18ae0e4c1cb824311690c0e43588e3072e2462179c2bf043e00648bf801b036213f402a8c570a0617cc3d789150876004c2eb846b18c624047719066857f087c00d81b109fa09f402a8c57099231842f082bf18ca140c48a886b0606246433d867d18b20ccc47183dd062a245c31786e1119e246c17995bd07610cce1c9824311550c5610f8c610c92006c0d8827d057e319428184fd00aa044462b85e1122a0c0c1e986f3043e318c02a8c5700321fd462e881709c602da181c86b0032006c26486e50dd61b7448b88e329e6246c327864b07ae04d41c7839d11b2233c1db95bd05e50afe02a821f18ae31842f0801b0362) (q (ReplayFast.packedGroup 6 0x1722075c03d017e0332074c45d01d24af4244890481d3122c247890081cb122449c40e390ae213c15a884a819b578c00040bf800200f40b080bf2a8e134a05fc001019202fc18e803d00364ab42068269245a228a064d46b000102fe00080bf052a058406480d7022a4ab41ab861322fe3d22064c001007a058400d932509da115c89e8fb10716015445240bf800205840484081a55a000202ac24f177900f6000804b009e01440298017003a022c0b08f3f1396006c0b3809103ca0a4404085f70416015401e95771d0e29fc88a826b0d22448c8d140818002058404882910096007408a804f00a64f2c1f5915729020004025804f00a60584048829101023d2430b93cb0c0a14cc00e91a1022a059c1ab8389071e529416c86a50cae116c2b395fb012b34d49a98e30810300040b0932509da140c05f40558002058479f804b00a2013c4e58167064e014c01e901f041617dc16f833f1d0d012e9cd8000807b00040b08f3f1396006c00e804f0bee059c105957708ae0d7200cc25b177d003621e80068003000400c400583ea051a000c005007a00342f88007004e00049a982a3077605d409684a309e209d42c183f901de179c4fd853b0502137434a81fb038a077c071850929ae558201ec005000205d49a9812d1ea214ec225841509e2128c99e84490f7e1f4407f872714a2160a000c005054601549a985bd0cb2199425d8001000e00348eb91210b5a1c6c38b853b0eb63bd4040803d09b9000609380051cb214ec20a809500961544251844b16fe0004a10404b8cb2084427e86790096403c07680f5019a069c0d48327019209941f4937505aa302494840c989ba13f42c1867d0e82032431e857f0a06106a066c0371e1a518431e87410b05012e26e8e590a76084400f804b28c2160c33e80c90afe1c7c28185f90af6156c2a085d31619032635685df0c9a1f7c342822e812b396429d8659025e394c150803926b62dfc2a84055800a4d4c2de86590bce049c016826100fa1c5c77a879b00aa001c00691210a76020404a84dc80ab179c016812704c201f438d874d1e261c4c32c800500aa14ec20a80c9025e08042bd91332a1203ac2a840c9800a179c0168261024e01f438d8f130e9a015429d84dd0d2a058c15284870afe1c7c2a840558066179c32c856b258255ac96d869502c607b40db8159033a10c2002c055049e00140648007019a41d42de40cd80aa0014064800d000e4d4c096856d0bce3fe40fa87130f464ce429d811f0d2a0332064c0c90066093c07280f126a604b433c86590bce14ec25184f10572160c0998119024218f404e810d01d248140ec9044823300b424340e9826603c4019809d206a5554086920502920f9c82240e58b7a16fc06c84d081933d442de86fd09a1001602a824f000a4e7c2de4005803600dc02a824f000a04cc17d8da304ba001c006832d20ea04b433284bb0ada13c47fc871b0e2e27ec7898ef50a76414c08f857f09ba17b428485e126c23ef457e8f1700ea147c28c80e501d211cc3388270800b006c02a824f027a3d440a685dd0232032400284a917da04b42c1853b09e209d47b59344827b01541278007065a04f4235812d0a6a160a09ec13d02563b842c1413d80fa1c5c38c879b1d0246ac82a812c8233006c7a8814d0bba03240028bed0c7901569a4824f25e61c6c3898f130ff61d6c08c936b00aa157c09780eb0aa24cf429d81690af64bc422881a4825f10ec22080690a7501569b5805525e61c647408f4d0e26392c38d8f1309fa049c26e85e126c2169c9f786950a3219c42c1803705f6075c2bd85ed025e119c5a084c10aa21e9c31e412f8af617b417d80370976199427e93950c7a4744765878b0aa2207c28186990d1e2c5a08cd3490ad903ae3d7857e81c719d42bf40cd84c2009c8f1874b02f21c5a044c5230e9e022201ec24f004e3e947be800b007e00f40ff823704660ecc33f40c98aaa137414d851480b718a432e4055a6d615fa009c7091ef9003600c800d26a61992006c00d00324d4c2a8801926a6006c00985bc802b093ca5540138026001c00a80550032009c8ea87191d021c5c77a812700b603249a990a70abe179c25d858304720de47be8fa5075e07b40ff80eb295e4a0c31e405b803203249a9856c80ab003400c80e30036015400c869f0032003402d80e30192001c00c9353019a15fc281845f0876448429d40e3a6a6154202dc019049e004c2ea8675000e0f6400c401580260064405801526a6006200ac00d000e0064013812d23aa1c6c78984bb002a0b5c28e84bb025a009c8ea87191d021c5c77a812709fa08e47be8fa506f209d445783af03de07e401e84a70df500560038019001a0324096837900320984013812d23aa1c6c789805b0e9a0054183830503de067c1f08ef10369005600c812d024e00541d78238819b03341c185f70a1903362fc85f30c49016e33d85290b51005601391d50e323d3438b8ef50e361d34093826101c6046402d81f907c21e443c7872b09fa05ec06680150ce2129c93d4015a3aa1c4c1c0812704c200543c5926e802b098422384a5002a068c0d787d90cf6409a096c551003616f208cc00b01d607e419481b481d723741f040e3865e038c4f240c98026006400380271ff2096c2eb8f251e4e1c6c38b86751e261da43a68ef50b4a) (ReplayFast.packedGroup 6 0x1e9208fcd2902723492034c001003e021401e813d010e022c057817501f210042fc8141068a42642778f1105be08ec74b800700d2053c0b1815b094649bc415848b106101a600080af011601a2057c001010a007c2fc803d027a050425982a31782047c904814b0a12101404880df02b1021e0008085003e00f409e81410966022c0038087023e05340a791210002022c00382a32aa634bc5c98d1d18323abc1938071015e087432a947315810536000803d003e0214043811f0116001c0a681631a5205969888d2082c700040458007142a4d4c712414d8002022c003803d003e021c08f80e7029a209c0adc45109463bec8eb414d800200f400f8087023e022c00380e71d2e06e409cc0010116567c003411f82d20a3c000808b13f6001a06fcc1129ba3e42043c00102961faa042c001003e17e401e813d028212cc045900725a60a4404885cd026e021c75785ef0bd6047c16d921507ce0212043c0010116001c15181c71782307461084f90f9d007e000803d027a050404580070546021c2f892d305223a5c048814b003e0c2c30a81c71782307407c86a7184230c4073850101bd007e000803d010e0a44048814b027217c42e692d3027a05042598327203e082c873850b003e09aa09cc001200e17c40b14087810e17dc0a0803d0d5205940c9819f0bfe182434181a30272000474b85f70116001c0a6815a8273000428584b30ab6311409c8196834700040a58091059619044d9419f800204f4259808703660504193803d03263a5c0b285f70d52022c003819f029a42d40adc4f70a160694346815b0346371c326947e834b27ec6e441a389ee1a34580883d091a56120a6c4f702ea142c13f817509ee0534ac18e36829b000474b808b000e55740a6419f8002021c2fb84b30326156c0b2803d0116001c0cf850b032e04e471a91211a5904e632685010271067e04383ff0bee00f40b281410d52116c000814b008a06643428e9b06ed065e2858dc51b9e373433a84fb0c9a150417141938002021c2fb803d027a12cc0c941658002021c2fb803d027a12cc0b28193832e12040c941978002185c2ab845925d5064e000817b88b2498a0b2c001007a086c04385f70966156c74b817b0326065c0ba8164832f000474b8d2b0002086c0cb814b1a6a024413786d8832f086c23b850b1ba613c457d41938002021c01e821b02f63a5c2fb81410d52022c0038193032e05e481b8dd2832f000485a8dca8327086c0ba850b099a049c012417b8002022c0038e3926721e9485a87151baa475c69b41659a5634d467784770a822afc22e8de882b71a3423b84532ab9053671d8d331ba2285471b40af9c524d4c6964087800200f40a086a9015e05ec10d808b000e021c93f812d2672056c3d294231c65021e000808b015e00f404381410d5205ec10d8007029a10ec0b2812c82f7000401e813d011605e428580f9068a0cf435c416999d24d4c6de414f9c424d4c69240df8082112c23b80df12ca1adc4b440af800200f40a780af02821aa4043817b216a000404580070a160944073850102d225bc35b86bf12da0cfc4a6417b800200f42ea81790a1648f448a88571d2e12444854179a16a00020b4c17501ce1404285896a829f00f4043821b015e053421d812d0002022c003814f02cb056c6e191211a45056e000808b2622001a0a7c00102960ffc22b8198829b000401e821b08be142c0a5927f1d8a23c4096ce2726a634aa057c001007a050435480af027a12cc193812d18664d4c5d1412d800204f4259803d02821aa405783271d9204b40a6920902960074abe414d8c8e1a5c5ef8be30baa2c0a096c12d027b0004027815b011904b6000803d02821aa405784b31d920c9c00086410c8e050401e86a90116001c0738501025a04f46119353172504f600093b30c8e1a3461e8041089611dc16180de825b25e44b0897b0d8648dc4be40af8002022c00382a306320c2c0e383bb178230b407c8c211862039c0b240878002050401e86a90966022c00382a3010e0c6418581c72bee0eec5e0860701f23084618814d027a30b2043c087000200f40468159216a142a043c001010e053c0a5815b028200f4259808b0a16117c22193b3064e55bc00092710d0a00f40a5850b08be022c22193b302b2050435484b3013a0be401b8d692346031429b8f0d1d62042c16f95fb0386086c68c881906c213e46e940878002053c0a5815b007a12cc0458169010e142c22f8411088604b40bc84b9026209ac68c824d015d05e69b980990c0612048ac41698002052c01e81638a16056600093cb08bd021e0008163013a053c0a5815b028200f435484b30116142c280845f0822110c9d98289064e008c0b4810b026202e4342826b010e3a8c75482de810f09ac35c8639111228fc19d808728b605642b9836882d316ac35c83f30816528406041638002052c01e815f0a1610443d884fb160d057e2ef85d51ba105666b8824528b5053e000815b011612cc01e814b211a0536000850b13e2117c2ab8443279610e20a4c46b1a3d051e0a38dbf19d6303c6db41478472347c8b08d2c82830004146815f012104f6073868d12c104be0138d48819b00f4066412d9376543c2918dec823f0004148820c803f00042598291200e17c408c82dd002e007c22f923116f5046600082910be2))))) (q (q (q (ReplayFast.packedGroup 6 0x466000923d08be010c04282a30776006c2598f0f085e120401186050c26185c069853303563d74ab786570d72206469a41138002010c18982a3077612cc04b4071808602140384099815e34d2042c001200e0a8c1dd85f123ea42dc969801b096604640cb85590c22021435340899a6633641168d2680d3347469783ef1a59010e00080890226022c02182a32aa6070c79e806922fe059c10584b31d5e0b74137815d08ea3af419386550dee199c09d866f05be08ec00f8007013213f45228ce519ce2ebc676413b800212cc96e86871ec218142ae85928133000400f808b000e026409d8d1b19a633d420a844d163d04ee000801f0116001c0158bab2a2212a466640999a4233f4015951080d300040e1917f05460224aa981670226010c79e815d00d201c433a8eb717c202647a440718002007c045800719ba34ac69b8baf1a4501a600084b3064e0a442f590e70816068a021c1130386022415195530a0601a40ae801f0086348468d8d2319ca05ec66940438002070c8bf81670112140c08982a32aa601a40dc84ef0276007c0458007005611ac8d5879f0f3a3c4c74081d3148a1ddc66d80712a12010c66892711369074e25484c1038b0ef467741b980020a8caa984b3003e022c00383272b2252f45c48baf173d068e000808f0966007c189821d21ce0b7409a94a1093501a6000816722fe12cc00f82910b9a401c2f5806921ca52841f981350935065e0dc800082bb000400f843b03e648f2044c001003e065c40b8137038e000404481c322fe065c9d980530546044caa98fe5038a05740458007034653441f781130cea040c938931c8347000408981c3038a05742e9808922fe065c9d980530546554c7f291eb102e022c0038d2319ca068c073864d17520d0c4bb40898002070c8bf81972766014c15181132aa63f9440b8137038a0574259801f0116001c2818eaf038e174c0e9808919ea49c46728d0f09fa1d0466941d38002022c00394d107de08ec33782df06861be20e3cceb0e0e33620cbc0010386022c0cb844307d5065e08981c3038a057400f8197082a11340e38ceb19b20f3469a41c78002065c2598113038607142ad823f02b9065e0008113038607140ae801f0116335469581971a4d06c60d88cd4838b0004259808b0522044496990070b9e02440ac8df30b950576000801f0116001c66d8ced095205748c58d208387000409d801f0116001c66b8ce9023a12a48c58d1c8277000400f84c90276205c0b2805315ae036c931843b09664b4c71f85570c061974151955323d64ecc46889f108ae19420dcc2910b9504ee0e181b919ce04ec0d841c3800206e4257808b1f3e001a0dcc001003e335404580072622334a0dbc001003e022c0038cd519b64e3466c41b199ce45c468d41af8002007c14890070122013c52641a98002104c00f808b000e336c6998d29095e3a242259302834b000400f808b000e06940d48cd5053e336a0d4d435226a34a20d2cd2d19b250d46934113800217e400f808b000e044c66e8cef28b2348a089c0010bee044c8f582c90ba2007c04580070cea06940d18cd9122236cc68f41a5800217c400f808b000e336c676815d1b6634820d1c0010cea007c045800707de33946698f9d09fe02243a087c719ea343c9ba8f130515044e0c985f10bee007c0898ceb1a663364693817b882a0d92089c001032619d40bd816722fe17c40d985d1003e022c00381a316e2335466d85772746150466687a5202a55bc3f3826f02264b44a7141a3800e065c6768f9d0f861e6c7448d20832f12a433a8007224e0fbc68d4193800217c42fb85f9003e022c0038cdd1a6e34d45438d2a82f700042f885f70bf2007c0458007032e067c0bd81930346337469b84af224d068e000844b082a007c0458007053e336c1e68cec82f700040d984b3003e014c40b95d102ca4e1c0bd419f800217c42fc808b000e086c697867507de34720cbcd2d19d634cc69a8cd91222114409d90871ea9064e66a8ce71a5204ec08e845120361efc7aa8d2a82ef33e467e8d7119fe0a7c67b4169824609340e94165862244720b1c6af02c62ba435b8ae482c71ac43618ae682b727ac364815b0d9a1b14554415b8d922aac3698b2e829b18ec43140df8bea037a097cd1f1a3a04bc69140af815e348a089c2d102250506ab782f90c3104e617b8176825f346c14f8d20823f0fb468d4113800212cc16594a10fae023a043c0010116001c10d84a3010e4d4c057cd2b183234da043ce27224e38ca042c50902b101a6000808b13fa3c4416e403d80d200f449f856f12e101a64ba89410aca25ca01ec5610ad224f200fc001003e00f409e808500d2014c043843b015e57dc79d8438815f0004034813d007a007c042808708764ecc2fc814109663abc057845712c502be000806900a647ac09e803d003e021404380af087212cc9d98eaf02820c9c596861113e217e416f84570002034c2fc8c111eba1bd419c8345073e030207cc4f1094604ba057c001027a007c25993b31d5e00f4043843b23d617e40a084810c26034c22b89631eba1bd416f839f05e2044a043c0010966498c97595f70902081cabd40698002021c042801f0bf200f409e808b000e02bc0ba8f1101f2100416e826f00d2047c09c8d1d280a01c467c91bd158104e60b293392846) (ReplayFast.packedGroup 6 0x4e242ad40898002007c044409f813e24ea054c4970922277204fc0e5126d026600f92528127024c000408b8002007c0e6910f034e2012044c1cb1f1a2012043c00100a2076c047408599d634b469384fd01ce2b62041c01f00ce04a46704071864a0c7c0b64043803e099a012c71f0221007e012801f00020a8c1dd84b3013e006c0219353017203cc847401f80020a8c01283bb0966027c00d808500864d4c05c908f0116001c013801f013202a404b808916fa332c221807d29a61c640418e8100e20adc96280868173000400f808b000e308c5e2950b183d022600080250bee027c15183bb09660c4c04493ac8153000404c8025013e0a8c1dd84b327664ed404b80a904d617dc9d640a98002009400d809f013202a415183bb276a0ffc021935319f64ecc259808b000e009c00f809719961a141358ec100fa1c64740885f25460adc9288fc101762282054c001004a0a8c1dd93b507fe4ecc042809f003612cc2fc850912c6025c2ec40998002010c0129353010a027c15183bb003612cc0458007004e007c01b80ef199623d403e87130f4602a48478311041e0be405c80990a6e17e428494d302b2198422140b980020a8c1dd84b3013e006c02193530116001c013801f199601f438987a30152423c1ff83470e361fec2fb86530caa0b745fc826f0226020c99c80b882270004951923c8173389c1678e248107000404580070086009c41c808281530004045800718464ce460f4099806e0ffc10783471d3216ac0548d68804b010c9a98001003e010c065808b000e009c0128a45095202e420a809901220a4408c8dc08133000401282a31782044c00f812d1b82026423a8164825b0004012808b000e007c02180cb148a12a405c8415004e046622694208173000400f8a451b7647ac40b826f026e02e2012c001003e010c08980cb0116001c08c812d004a205a096c0010116001c02191d70e323d342fc84b3003e30746c384a91ef608e41bc84fd029e04dc1e98b2722fe0234281866f1d7a056208cc0010116001c890804282270004021801f0116001c08980cb023204bc09691211b8504be00080430116001c0138fd70002022c0038043004e007c38987170e321e8c77a8e81025e46447ce915f088a386c6c3412f8086007c0b541198002007c02181130196022c003802725a6205c0ae81370232370c0af801482330004021808b0472001a089d3530085026600084b3052202142f880910b9a44a404c40df9c961bb49d340b98002022c0038043004e093c7eb871b0e261d6c7259162813317c40d7408380864d4c71540719c523d547184069a6223392027c001297a2e4c9888b8880870004021809f00e217dc2fc80850036007c0458007009e348c69b8cdd1a6234d420994971d11013e0278043010a09bc04f80710bee006c00f80831a3e33642098068810719d400080830132010c027808504de027c03885d10116001c089813301bd020e00080990546010c1dd8083276a013c042826f013e01c42e8808b000e19d405c811302324a2c69041198002022c00383ef059e33ec3f9915105e9044e75685a71a421f943da82ce8173000433a82a300860eec04193b5013e01c402782c50596006c04285f90d52007c04580071d8202e41b5833901be1a1450f40df849a02e668783ef1a2d0266021809f00e2006c0cf40838002013c021808504de027c03885f70bf2006c0458007025e06dc209809900d23a243cf87970ff606946928aed1a5d01a6699946f1a59013e0008043013e01c42fb85f9010a0a8c1dd801b0966022c003808f23d6007400b804f01be046408980b900d2423cab7817704be020c0ca4119800247ac2fb85f90086027c04282a30776006c259808b07fe02e4847411385aa08ec034c00123d6000404580070086027c03885f9010a006c2fb812f0056064c33a80690352295ca68814881bf000404891eb011e010c00d809f010a01c42fc86a90bee0a8c1dd84b30116001c0c481870172423c1a293cb11fa064c49884f70d6601a205cc1d1173d027e8f980008113025c13540718002010c04282a3077612cc038908f064a06e2038c043010a006c1ff809f00e2142484c865502b101c6000808b000e010c00d8113013e014c05783ff010a007c34286a901720b7c1358ec1011201c4afd90c9221e161446b40af9a1e2b049888d1081130004021868500a6022c042801f000e4f2c0ca8a8b0112177c05740b98002014c0458043010a001c10e83432796058c04c409f8226027c000801f1d82037c046808f00860ffc042801b0276061405c803704d60b7c1a18963023104ee000801f1d82037c047804307fe021415183bb003600dc13582df06fa16ac19a81198d0a1a4ca9e40df80864eb401b826a813f000400f81131d82023418983110086021415183bb003612cc06f850903120614a0184570d0a19b408c93ad04d63fac0a0809f0a5d046600083130086021400d84b3003e022c9f6819506e2022419c895513ad037e000808d011e044c02183ff06260c4404282a30776006c259808b08be046409d8a7101be110a09dc00100860214047811307fe0c4415183bb003612cc09d80df0d0a01c427d814c827700044d6845e82330004021808505460eec00d84b3247a046421c85570c0618447b089f101a61bd42a386570ca1)) (q (ReplayFast.packedGroup 6 0xa041388161006e0be40a393951e220b520aec01f0416032411a821d05020694138813d02c2057402c80ff0412014c0af8037013a0be4a5381472b1a3c441a2869b1c06302421c82d5211a4e520a3c01f0416032411a821d0502069413882f9013a00dc0b0800300b203fc09b92df017a030c03f811708ce26a40a381cf0249057e13c801f0416032411a821d05020694138813d02c2057402c80ff00a6097c01b809d05f235a40af958d0d7247940ad415f803e082c0648235043a0a040d2827105f2027401b92df017a059c03f810b02bd06960b0801f0192057402c80ff0416014c12f821d046a0a0415081651462036c14980d51322158c21c84572bbe17140d2827902f61ae20d2ce030dde0a541cb82db28b9058600f80c90412082c029825f046a0a0413f812d006e03ec16e854700ce3b040b3807f02be0fc49288f611812524c76a415f80ce1a141b6415d82ba087207fc21d01fe05762e0813f88b2099a07fc0530096006c09f845703e5032600f805304be087414080ff0192057207fc01f00a6097c10e828101fe057601b81e681ff007c11781a7061e014c12f821d051e02dc1058235000600ac02c82810036433c0668517083e1e8438e815d01fe27c44b38a7882bb019c0b38193026a3b041b140ff800600ac17d92b1018208ec08b807d05c1033601b8089039a0bec0b3401f803e000c08980cd26220492066c01f003603bc00180cd017e03fa066c01f003603bc00180cd01ff0a6ca2b819e803f007c07f801b039600040fb81211ef2000a07fc01f000600ac988800302ba00040e4812103e1007e0af91210006007c07f415f80064d240b0401f803e045c10180ca81ff4c440ef401594e21a4c048400f800639fc6b840038372006c0e9800302be082c09b8237000e04140ee4003837203fc0ff813b034a12a4001916b035d000e07f8e4b0372006c0e98137027606949498003001e04740e1828104ea09e40ee8225000e0934135801484eb06e407f87531ebe09bc141823283ff07fc00381b90036074c11281dc837303fc3d987a3037213c413a815f26721c9c003813703fd09d60dc84f103ba0b8c0e981c30002069409084a301fe392c140820b046e04dc00386ed004e44cc13a81af01f6019a171c1b903ba0b8c0038225a24204140af8211826e082a0b5c43b042103fe0ee87bf0e26070c14080ff0372006c0e991d7000e089411b824d034a057c0b58f9d04f200942818073035d03fe0ee87bf0e2603fc0e991d7000e0b8e0ff8237026e057c20a84770896466a07fc4a309e203fc03381c30502000407d8133034a06bc090928308a209e41fe8509243620cc196942085c302a408c81dd29a2501c003823702250a6e0ba829b023a067a126c4410499028627e91d701421c5c09b8ef51cce023216fc3a7074a0bec02142dd84ca006c9f482f9040102ae9718ff8813702ac0114029803a026c150401f803e00a203fc01f09a5015600f80548003000400f807e808b0114000415382a600020f9c1f30001043e00f810f0001034e0698000816f007c05b800085b7007c1ca413f827e000216cc01f087e000216bc01f100a000204bc097000103ee07d800085ab007c7df42d3a72e0002168ce9700010b3e00f84ce83ab007c0ea4107803e041a165d4bd00010b2600f931483cf007c0f38000858b007c4c742c3803e43ba15fc01f2932000215ccedd00010ade60f8000854b007c7f042a3a4420002150cad700010a7e00f922c8537007c7824299803e409214ac01f1eed0a4e00f8f0a8323007c0c84291803e397a147c01f1ee50a3600f89b88517007c1c8428997760002142c01f0dc50a0e00f8d0c8503007c169427fa4120002059c0b30001019e00f806684f7007c7ab4279803e0e0a138c9bd000109b64aa800084d7007c2c54269a64a0002068c0d10001099e975800084cb4b9c0004261aa42000212fd5d1000109768bf800084a344a4000424da1660002122d263000108fe8978000846f4f6c0004235a7660002117c01f244a0002116d08f000108ae7e2800084534f2c00042279fde0002112d1cb0001088e95c8000843b47ac0004211a55e0002107c01f25e904260848000841b47d4000420b902e0002104cfc70001081e7d4800084073ec400042019e2a00020ffcf43000107e600f85fa83ef007c6bc405180a200020f8c01f1aed07be00f8dae83c7007c70541df803e36b20eec01f1a05076600f8e1083af007c6bd41d3803e36a20e8c01f1701072e00f8c0c8387007c60341b9803e37f20dbc01f1b6106be00f8e008353007c14c41a5803e35d20d1c01f1ad5067e00f8cce832f0a540004195852600020c9c01f080d061600f840c82f7007c2074177803e10220b5c01f1bfd059e00f826882c7007c1364161803e36aa0afc01f1bf5057600f8c0a82ab007c1124151803e08aa0a7c01f0445011e0238000829b007c113414b803e37720a4c01f1bbd050600f8d9a81230244000408d811a0002047c08f000104ee0b08000825f052c000412d82a20002094c1550001049600f8d068233007c6854113803e3412077c01f19c102a600f8d0880a7014c000409f93c218ac29e809f015203bc4ef40e981d2242447f849512190446099924e81df12344f140e5803e103470a81248177000424d80bd2896023205cc001294a) (q (ReplayFast.packedGroup 6 0x46ac254846b0f2e1e743d18e81030205ac2f48ce700820ef467785030d32171c10f84e48303187406291ab0f3a3a04235801b148a12a401281c482b307b40708180818b020405c401782b2005c06281171306063422b8900831b063477284f109fa308400d8bd4831b577427e801b16e905664c188ef002f005c02380331e39005e062898303660c2c176831905d20bbc00b80370046030c6a78133031a117c0ac816703bd005e4c1830b06320ba417781931a9e030c00b808d026e11ac5c3810517a9064e062813300360c2c18b814d050211ac5c38c2117e2305c2788a0103ea224c2848c30818b260c18b830b05d20314ae780c1002e00dc01980e1011a05340c3820508d60a040d9890303262242062c98306160c6417482ef018203146a78032840b0a045c394b317e105ce14484030459022e29082151a4e01041028ceb1a66543c28b802b001e05cc7e8803705f60224382808a842b543c28b822f010e0222102c00f0a4234cca878413003634b422884a328aa034c7e841ff810e0162069c01b00aa034c0ff804703b200d412f828f03f907fe9cf815d1ea634ca069c055039641d40e5802b00aa003c00d81390406175c102846b03fe10b428483fd0cde1bd406989671205081600d8139039601542e885f3273e07fa101cd2f262234a20ffc02b235611ac3ce842d1d0219d41a89311043507f6078806a81ef00d407b41fb856e308c20a81f388961de482187a5282103de07b81d2835f0d2c33e81af0eb242fa0f8c28f00dd078e07a81d383a601aa02ac24f00a9047602380f50125044e2549171023a04dc8c580470119015614181e300aa006c1218281001e074408941e38506090c14081d1001e011c046813722e20b240258113824a09f408941df8fae161c8fb41bb868a353a0dbcdd502d6372a06ac31101aa033c832806b03760b1208ac12f040e48d4130811507e2530a03fc3130412011c01980f5011a01ac03f8167066a06dc30d8374838304f4104832683270ad446f4185801a091205cc0eb0171046e1a28339018502e600d81350a86061408d804703260764046826f026e07044c98995038602e4012829f19de338c0778923148902e600681c30362071c05c899707da1504676917119b5070602383550119046e00d85430382039c0f1800f03be343c669811b0e7a3d2c9a241e389fa070600d8ce3148a33947798142830b006c2a1813503820a540c2819303ce140c0f180e709fa24d20f1c01b03c507ae0f8803703d507c606080bd17f218d417f81eb82ce026442f41938036011c019825f04f6064c19d806a8383006c0e08047011a07ac09b8d0f19c645c466841eb803604d42a1834b0036067c52283d704e5070600d81e3001e006c09a8543038213f40ef899907ae343a0f3c33d1a9d078e7688ce283bf07ac8c584a919a1070628180e48227075c006811281171c3c8654089806e033404481c101150776187830d0351072e01a81cb038601ba0ecc047011d075e0238033011a023c0a8c06f1752001a0a7c5d704ee090c15e405980b205420a6c059029d01b602c814c800f01b4003406f80de001a035c06b000d03de07b800681db03b400340f581ea001a0e9c215000d073610280068397086400341c38882001a078c0f1000d00ce0198006806b00d40034047808e001a0dcc1170dad025e189809681cb05d407240e988ba03a20dbc30d066106be0918702834f09940f341a585ca000a0d1c8d500050186030800e8053027401441a181b63df20b6c4f10f9d058670f806682bf3ef4007415da32e003a0a4c0db1cd9051e36d8da6827f0d9c1a7413982d60b62096d37b001d01b6023806c80df011c037406b808e01aa08cc2351881041e11a8bc882035014124852b034239e40189049055603fe007800704de088a06dc1fd001d03260298438816f334c08e8ce4809b3b9467d403d867605ea007c01f00a6000c0158059009a032407f800f01b6012c080843b029a104405b842f020e206431786912246030401e811701ce05040db824701dd041e07f801f01b6003c029804b020210ec105813703de071c4888238820307cc22f40db801e03fc064804d003e014c12f821d0416016405b80db02da0b6406d84810202185c3098605250211c409b814d23f6041c40c862f0d22197419f81390182019c343835902c64942083c003082607bc0ec81e308a2466a05bc01f019202da007c01f00a609fc00d80c9009a000c209810705b2076400781e3292e075a083c04d0006157c08c950f020d04662af801f00a609fc00d80c9009a000c20981fb053249cc0a494970345041e02680030abe104402c814d01fe007c105812d00a6006c064821d0056275420f879f0dfe041c08c86490af214fc21c84810c0a184c32b865d23be142420186f4823327dc4f9855f103227d48fd86c308ae18447b78278820f000c01580ff0abe032402c804d029a10444f9841f0f3e1bfc4ea801f00a6082c096801b04be087411a828107ca27e422b89e70d7a09e408388191f0a3042083c55f00060a04324805b0af20c3c2d78097020e046207fc01f027e032415f801e81930134021801f009a014c984800308220a345114083810604ac033404d803e014c026930905b101360d2813d00b2007c06480ff02ba115c1228481009a42341058235043a) (ReplayFast.packedGroup 6 0x1a409590db02d636ec02080f92ae636f405f8a448167031c034407f87a60244023825f011a07640b3807f05ae0a3c0f080470066025c0528f0d01460d541b5407f87a60244059812b008e023409b825f002e09640808bd9035e01fa080c0910166059c09581d904de09648fe871b0eb645d401980471e1a0674119407f948a070409e8047041200cc786807f03c63d840d540b3802e2de467281d70386003405c8ceb19ce092c6744091812236d4671802f04823f540808d9d039636da048c0791b69016618d830d00b1005602a8014811704846c5403d81b6223a00ac015028e1ab4144828b007a0144045929b0122041c1c39565016619043218b89178a048425e40b387ea0a2400b822d010e02cc0c3804301820c0401b863517f1041e1458177054a0b3419e8001024607aa048c39302cd022e144818f0316064424d808c802b00f4045809108b6014400185e300a2006c00b86ad1256221c1b78a730c8203ec00a4091828e00f4045801b002e1ab40838643002a03ec0b3408b807a005c356808b0c8239a4186830f02a61a12045c03d0d5a022c00d819308b60a9a045c6ad0036064c35d403d828e00f40b3407988d6022a01ec03d028e0244040815b031a01e400783df096901e603490db148a19d40658078831b178c007417b830237020adc25d002e1ab402381d9011a097c0c6817b0c8613840eb845902b6069c14e417b8d5a06340ec825d002e05ec4d981a7806606cc02181e3047d05ee356818d006605ec1bb81a72bf5063601980170c8206340dfc1c303ad069e023825f03b211740f8417b80661ab41cf839b02f6069c00b81b308ae075a0d9c5ff0c121a0a0d3c0170d5a1ae40fc81c31e7a075a0bdc6291dde2fe2048c0910d5a142c15381070c523bbc8648e69073e0e3418880c109360a841bf846e8237011c019802303c20b5a048c0290d5a142c00a8773032605ec89682df00860e6401b81a70d4e259c06180d12afe353c048811b0b86056a0d3c3d1032e02420bdc04703b2097c0bd4193a54e3fa40484107820e23b447586b311c5041e08389330d9a246a083c6b50d82246201ec6ad028e083c01e8107067a0a2414580c103262fe405e863505fe010a0c9c147006e010a0c6c65f068a0d0c035417b8d5a142c00a92a70d4e170c300845f02f6056a091cccb19a6048c687417b8386195a0a3c14702f622da0a3c147116211644524147831a228c36886cb1166051c45a418d831a0a1445988a50d9e115c455418d802e1ab400d8051000605ec45b86430ee6005410682a323ca22d453983f50746228c19a83390d8e12c20bdc17b09f622aa0bdc17b11621174452417b8d621adc35f88b511661ba4451414f84b6405a0a1c0e700d104fe16b810f027307847864115808e10440df803500d5043612089b0819f033c6a7406980d23392083c28902f502a600b825f270e023201ec2890079026e01981fc812f00cc035405188d60144007809b012e02a40868f8722f2019c3ce8e810efe4d5c13c81170a1203f61fe80d381e2066a054c01b0249025e04d8051001e011c13f846b0036025c0fb80fd0295025e04d8051001e011c046813704fe11ac08691e1012e118a04dc05501520144007803501ee026a054c051001e072c07b804704fe006c00b81d1024a02a415181cf01a60b3a028c10702ea11ac028808b008e0764137825f039600d407b801701e201ac043822d27f22e6a083c17508d60144045803501ee096c04dc02f008e09fc12f846b0036005c078806b010e10744d4822d02422f3406e810680a311ac0ba805101360434045c01d04b6022a086c047011a09fc09b8115021a35c493987970f664f5c04b4115839e35c4086c1c3000d026e028846b22f21e7474093570f2e1ecc12a810d02ea022c023808d27ca025e00b8047006603c4003825f00d6070c006808702aa025c496405188d6006c00b80510a5609548bc879f1e26417410d8509022a011c0ec803301e2001c03581c3001a07b40438155058650b4168831306864f340ce809b0ca1045612a8175011504360ba827f008e022e770801c80a311ac00d923919f1001e01980f1000d013e00b898d012e08b2022c2bb1e6609bc01c808e803b06040078069003a01142d6802b00aa175c0458fd2808b0074022804f1a66014c12f821d28e2069c01b8cfc809f014c13f82350056013c0e4812d002e03ec5fe404f825a34b2022c01d009e4c448d582031e0e1e7c789810d008a086a027cd29235611ac783879d1d020d44022c5ed298d00760158017003a0b2c02284a309e246ac2358bab0f3a19bc740804f00a234a410682090bd20a8c18883510a1229d2028c16b0876088433a8d36809f2734022c01d0272349200ec01700a2083410485e9009e0a8c188931123561e7c789810d0436142453a81730cde007466b8143012e2b0200ec509041209fc022801d02290436121905280a3108c101931123562ebc3cf8cd71e2609fc09795e1003a01440488ac1021a06a2034c18119d204fc0348ce6827f06345b9818119d22ddc209800f02d610ec676826708a209dc29f80550bae47648cf93590fe61ff425684ab0fce1d543b58f671cba47c40a785270a3617f409f41818c3a060400d818d825a33aa0c0c61d0036060467680c5148a2ebc09c8ce68303006c30e80c5148a)))) (q (q (ReplayFast.packedGroup 6 0xc41e9800500aa0bec01b8017000205d402381d90396078c037803f04be023400681370102071c04181a9021e0a3c08d81e10a0601ac92d80d70146029c04f93130a0603a401d829700b64c62041c047011a097c0ec8005002e00040ba85ed004a08fc014957f01aa045404b8bdb1d090206023825f010100c600282fb006e005c00081750062011c0ec81e304be01bc006803f00fe02060e0800a80ff049c023808d04be00dc0f181cb03b2005c03f850304ba00941288093051e078406b806b0146029c4358867091221a203fc127008e023412f805502ea00a4150957f021e035406185ed08ce26a40018b4111621784714403f808e02340e58323131a00fc16b406f808e023412f81cb03b200dc00b815100de2634147803fa72a009403840318002009e8eb87171dea009c0828137269a0232009d24b0e2e1e6c77a8027249a42c420e81592151001600a8001053e01740098279002e01fc6918cff08d6001401881d7001a00fc20e8d2b0102037410d407f802a09e40008013269237b4129807f01ce07d4050407f802a09e4000805d00264d246f6817503b201d413781a504d63ca203ac017037d017600a8ba3023244c46194013802a000414f82fb006e004c040813125be4e5410d8da300aa119c4c6805d1682005402a821b013a348c09e811d02ba09f469a843b1a55017600a821b002e091402e8d231a564c440eb401380020a7c0098049007e01769a48015002e30cc713912103ad012600a803704f205d401f93491c4e032c27e912103b2072c137826b03720ac201fc01500fd004e00a8001053e0bec01b805d030a0914009843b007e01240968d2280bb0054000829f00ba099c006801300ea01fe691811319b901d617d80370091017611a8017085e075c00a8001053e0bec01b8013009202c4691404980921c6c00a827926921c147194013800205ac01f80db0026005438a879902ae01260ba802727ed00fe00a80948023224c15a89148017011c09c82d6801300540d14001801600fc0048049002a0144619801b043600046c7812100ba1e8c3d98065008e001c046800d0021019600a801b043613c461980011b1e0484013933910d60514713846704160624060884921921264438405d8e261efc82a84672012011c078809b011a0304043826c809300540058051001230cc01f8017022e04cc00095691a3201243898a470a2637b4023809b01ee02340438200809300540288d8f1a3255a40844011826e4f5c713400980160f4c0048011008e02340c181330083026c023825f03b20a3c00d8007001a0b4404d80870066011c0468509002e17b4724820101ee0d0c1848651154a1be2008c00b001214241e980d28013002c284803f00a2000c1e9804900ba04a40048011008207b406d82b5055e022c284819b01e601440018017003617cc11094dd055a22c42a382a303c2010c84c85850199018e2788e28808314240cd80e1004e018c02a90b88023002c28483d30012066c070803f2012010403240098016006c02883d30a12012401f805d026e045c0998003048201d401384a3001207a46bf40098016006c02883d30a12012401f805d026e045c09980030482402438980750e323a0438b8ef5004e3b9c004801100fe55cc70c407f8016014401f811720121c5c77a8003026609042f6816711620ad47994075800636240d78ac080bb012401380030222066404682410246038401c8efd00f9012609783b4808300fc0058051000620a4013801b07a607b406d82af10ba01f42f685f30e2638bc8998e28807f005400580510006005c00d8d2317123474284803f00a609fc66984f1008234840b58d1f0bc205a407d8d0e8083002c1058137043a09bc251805100061144020882d2369010622887cd0fe6135c9b484710a7e032201fc0150016014469185091a3600fc00a8b890002334c00d8d1d1a4613c499c816d0f4a04dc7a58111268a343a01fc0150016014468d8d230a12006c68e84a317120f4c02381d901e2026c01f808d05a2066c0ed826d09e211dc3e6811702662a047a590f91a1d00fe02393e50119002e0418069002a020c03f83d3048202446e18f410e361c4c78987fb0f461ecc005803f008236ec99c87af1b79010600a8dc3048a099c29f816b0a9e370476f866f008236f4278845123b209bc15c40418be6005c281847d1d7900fe0488083001636fc06d803f00da223a005c07f0482020c0488f410e2e1c6c3ad874d17a62f5c013807506be01046cf81f5218a52cc056800b065e06d4313876d24d20eac1d682308083024403f824101063d0438b8ef50e363c4c0138075007e36fc21d8dbb00823f2c02e81ed056a0aa4070803705f64fac0dc85170c3100fe00a809100fe09040418f410e2e3bd45e98bd700ea0d7c06d815f1e660384197803f25be2914024823c810701fc041801701662f640eb80c7848207640e1800d1b7e109c6dd80c7050e3702063c0151b8609bc0128dbd094607ca059c08301233cb403f4083802e2de40eb8ce503b201fc0e1941d19d501fe077800f000611ac9878141039643ec0f7407580ea019c007800301de020c131807f0282072c5f681ee80ff019c33e80ff20da000a03ac07f00d2090486d80911e821c6c38b87191e263bd474080b30cfa57846e080c71b7e178403a40c78cfa) (ReplayFast.packedGroup 6 0x1c44235861d0056014400080390292068467340398c3a01440008084801f000400f803900f2003c10480390002014c168804f00d22e2468d8d1d0a12037427884770129013e000800f0072014c16882090be6007c7fc87130f46016c91a804f01ba0322027c2090be648d410380c301ba013c32a80cc80b700046dd93391b79014e10485f3003602fc28186991e7a3d7c12e806921b62914137819700ce322c32a94a31b6900e600784fd004e00745c480390a0602e47af825d01320fdc0564039803a009c031401d89fa039c01c400f8be6003c000801f00b6018c028801d0406014c27e80e70bae027c09e81e70d45018e0008d1d13f6346a02dc001003e3fe412d8713273e016c7128b311c41016e0138001003e3fe438987a3267238ac6de85d70426142448a400f8036140c007805784d2014c000801f1ff21c4c12d801b004e4e7c0bd8a45188636ea029c00100d200646698d1b016e34842548415089a1ee40534019800200ac8d581130f424d0c66a400f88e2003c00a847100ad00560078001004e031468d8d2100ee10549d4844d2861003e00d8001003e06040bd8069069236ea000c00f0032014c0b5801500d23fe412d87170f36016c00093530121016e8d58dc0802b014c21d801b04420052029c0810032014c0348f2d1b7d014e040801900b6014c00d805104fe38a40318d1f1b16128c6c1812100be385a040c01900b6036c071801d00d2006c2848d1d09e2224c04c833b03fd016e02680e300b30074008404d80b60144030401582d60064029842301a20054028827f041601bc00881d500da04dc22887130242037a00ac069012200547fc84132b49006600c873d0e2a3fe439f8ef50f3201348d581a11a3d013600c873d0e2a3fe43a187fb0f3210ec0b58267019e087429f80b10f5e09bc69091d91a39006627e80e70422020a000c5d70876099c2a782450be63fe400c83d90e36145c3378769009a01640f6826f0866089c05583d10786000437a4039a3561e743d08f4d0e22020c9be81370072023200bc017010100060008f7e81c700040a740e1802e054206ec01702e5005600a81b681a7005c0eb40d1802a086a067c01502ad0336000849e8193000412b40c3802e0a8a060c017123d02f600b88d08177005c0f240b3802a09e2057c01704a102b600b823e8157005c9c340a780023f22052c01704010286000817c813f000447340998002238a04ac0011531024600a8dc2811f0054713408b802a30ca041c00102fd01be00a8e3280db00546c74067802e0c9a030c0151c61016e00a8dd280b3000415e404d80020b02022c0151b95010e00a8da48077005467f4031802a37b2010c01517c9004600a8d22800b005469a4001800205d40088031000a0f5c0018033008e00ec010802300524d2405c403b8006074413194ba804300840188033002200dc04b8043007602f2021c031004200dc04b81d903c200040ba8011000a011c046825f0066005c09a810b027a08ac1f381d30186058c4b38ebf06e500f601080bb007718dc0de4037806603b408e40058022019c0028031008e023401981d9000205d401b85ed02ce04fc0ba80b90276049c1208fc2806f00c400b801107a6001472481d7001a019c01b803b004a090c56082d102ce22c42f088a908ee387201dc01107a600147248067006200dc0b0803d02c600ea01ec031008e097c01981d90022005c000817507a6078c040828f026a150c42e403b813222c201bc5f31c9201d2018c011000a000400783d7007600f40438175006200dc03681ff00b20c4c19a83412346259c02a8ebf2c060e8201bc1ed001e02ac01b403d8022059a01dc00102ea0014008800f07ae00c401e8167007500de05c8d0f015e13f4015843b02e100c600785d10be600dc7fc87170f36010c12080db0061010e8d58e16806f343c0a180611a2900c60078ff90e361c5c3b48ef50089004600080110062003c021806d0a9a00dc2e88411112a21fc8eb81270e361c5c3b48ef5008a21fc67d846b009900de0188011008601b401b4043808600542af8001006200441af8005010e053432a82f70682016c19595b080b700c40088087029a0d044e280008087004401880050be600de01b800e807b003c15782b3113100ee1d4800e806f015402183a88063004400280310be601d40e186452a3900c6023808d04be00cc0ec8011000a00040ba8037006204c401d806b007a028a01dc047011a097c0ec8087051e00ec0aa403783b2005c17b803700b6025c043815480b7011c046825f03b2029401ed57f03c2009416b40318062011c12f803303b2004400b83d317f203d401b8043058d00de01980471e1a1c340404031806617fc17e8031013a04c409e811d017900c617e80050d021804023801107a60b4c02183a28023005417d81ad06be00040ba8031006e050c00888cd10a203440dd8d4f11f20d0401e816e802300540008175006200dc0a1800f05f606b41af800507a600442af85f300b603440dd8d4f042e01bc0b7888b056a234a037c00f11360ad4494405b802a157c42680e302de163c42c4011800205d4018803702860014114808f04be023409b801125be071c06d884b03fe0a3c01dc02502c90046114808d006e3c1c11a808f001e0004002801702ea2ea406781dd0bda13f422b8010806f)) (q (ReplayFast.packedGroup 5 0x32c0068cfb000600440038021818e034a003c009003e13f4003807a802f01542358ee10011004600a8005001a191c18983230c86055400880710a061392008c0010135003600e80550022005c0068bc5095207ec0028009056e140c0128073185d003600a80190026003c00080090022000c00b85e100aa00d4070800d0042032c0f18023064207340ca81e1017601ac04480d7014602d4989925e8047003c00c8013000a005400080a905ae02bc03380bd0bda00a406a8097128e28d45ed84928043000400a80f7014a073404d40178026005400f801d000a000400480110006015401a8c2b1b160384254800d1e5e388c70b82fb082a07cc03f8e290036031a008c00900aa01440088911229d00464038009800200cc0078001003e0074004804b00360044010800d038606c40e38017023e10540018d2119a617842268622802f00240108017001e0024025801b01de044c0cf4021800a004c00080150a063cf40704017801e000400f80130012012c00d81c3283a071a008c001000a140c2f6845f03860092004c009003a000400a8013024a34745c9801101c2070c9fc8d2c802300040194009803e002425180111a36105422590d127ad00460008b89001a034a004c00f0026000400f801900a200cc014802303c2002400681c3002200dc04b827d0362349c09e81cf07ce487a008c2cb04962e6a004c0130002005423580e10c8e0b2c4c68ab2800f3b5c0504005800a002400380b301b200ea002c001003a072c004800701664fe40024009800e00249a48001000e01440598021008601d4a38804c8013004c0008033000e014405981e300120084120846b002e032c4d440098026000401981e3016601740698017001a01240724007802200540008013011602cc0038031039600d403080e1001a023c004809101ee030c143806e8013007c01384fd01421cf438a800925e5001e00f8027016600b4129807d0e323d340038091005713f40504007803e00040598253005a009c03e87130f66006c06893d7000e00340474027801e049c090809104fe01b200fc1370029007613780128033003c12f4015801e0232009c00103b1003e02380018002007c0078013002a3fe438b8ef50032023cadf80308033187400a40138002007c00a825b001e004c081868502ce22d2009c001003e00547fc87130f46003c17d80190026024409980648027000400f801504b6003c0288013008900660138015801e016400e8010801f00ac00781810c3a031400c400f8056140c00d800f004a005423880568057003c000801f005600e40718ff91c464cdc714403980c600ae00791ab0f42) (q (ReplayFast.packedGroup 3 0xc08b8001001a003c0198f0d0e1a003400b800f0002004400c801500663c3404e80370126025c901803c8007006c0088001001233ec001800717b2008200dc01b0012005400891fd0e323a04003846b26ae544c2958da080370044004801f003647f438c8f4d0056043200dc05500120054017807d0e323a0423593572a2614ac0a54017827a003200ac0eb001900460bc800d800a0054000800d038608843d7807100e90036000800500220144284800d022e03f4091400d80020014006801100a2006c00e8de709e2017c04d80f1010e005a00ec01d0012004402880030c1a39d200bc2c3008100460048001002e) (ReplayFast.packedGroup 1 0xc8017001a004c0008011000a000c01a809d03c602ec06085ff0c121904005803f0d0e17b414886f08007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34067 : (runProg 6 (evenMask 217) (s34067,get4 s34067 0) p34067).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H4_R1.H2 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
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
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 50] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 50, 61] [] 0 0 (by decide))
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
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 12] [58] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [58] 0 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 46] [58] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [58] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 51] [58] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h8 h21 h36 h38 h44 h46 h54 h72 h74 h85 h102 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u103 := (R u102 (R u101 Z1889 101) 102)
  have u97 := (R u102 (R u101 Z1890 101) 102)
  have u109 := (R u102 (R u101 Z1891 101) 102)
  have u117 := (R u102 (R u101 Z1892 101) 102)
  have u69 := (R u102 (R u101 Z1893 101) 102)
  have u98 := (R u104 (R u102 (R u101 Z1932 101) 102) 104)
  have u110 := (R u104 (R u102 (R u101 Z1933 101) 102) 104)
  have u118 := (R u104 (R u102 (R u101 Z1934 101) 102) 104)
  have u70 := (R u104 (R u102 (R u101 Z1935 101) 102) 104)
  have u40 := (R u104 Z2011 104)
  have u53 := (R u54 (R u37 (R u21 Z2710 21) 37) 54)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s34067 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3828,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1011,Z5415,Z1011,Z1011⟩,⟨Z1650,(R Z6453 u98 98),Z1650,Z1650⟩,⟨(R u121 Z2931 121),(R Z7650 u98 98),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),(R (R Z4777 u8 8) u72 72),(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R u21 Z1162 21),Z5625,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R Z2219 u108 108),(R Z6783 u98 98),(R Z2219 u108 108),(R Z2219 u108 108)⟩,Z3197⟩,⟨⟨Z637,(R (R Z4869 u8 8) u72 72),Z637,Z637⟩,⟨Z1355,Z5822,Z1355,Z1355⟩,⟨(R u44 Z2454 44),(R Z6971 u70 70),(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3331⟩,⟨⟨(R Z803 u8 8),Z5089,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1519,(R Z6056 u70 70),Z1519,Z1519⟩,⟨Z2680,Z7344,Z2680,Z2680⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3888,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1035,Z5462,Z1035,Z1035⟩,⟨(R Z1737 u38 38),(R Z6550 u98 98),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u57 Z2950 57),(R Z7736 u98 98),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z4801 u8 8) u72 72),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1200 u85 85),Z5736,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u44 (R Z2249 u36 36) 44),(R Z6843 u98 98),(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,Z3257⟩,⟨⟨(R u46 Z680 46),(R (R Z4891 u8 8) u72 72),(R u46 Z680 46),(R u46 Z680 46)⟩,⟨(R u91 Z1390 91),Z5854,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u54 Z2553 54),(R (R Z6999 u70 70) u98 98),(R u54 Z2553 54),(R u54 Z2553 54)⟩,Z3384⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z5159,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1547,(R Z6098 u70 70),Z1547,Z1547⟩,⟨(R u54 Z2771 54),Z7406,(R u54 Z2771 54),(R u54 Z2771 54)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4715,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u21 Z1098 21),Z5492,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u104 Z1863 104),Z6600,(R u104 Z1863 104),(R u104 Z1863 104)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u74 Z508 74),(R (R Z4820 u8 8) u72 72),(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R Z1227 u8 8),(R Z5764 u36 36),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u46 (R Z2351 u38 38) 46),(R Z6892 u70 70),(R u46 (R Z2351 u38 38) 46),(R u46 (R Z2351 u38 38) 46)⟩,Z3274⟩,⟨⟨Z734,Z4948,Z734,Z734⟩,⟨(R u91 Z1428 91),Z5966,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2600,Z7070,Z2600,Z2600⟩,Z3472⟩,⟨⟨Z914,(R Z5272 u36 36),Z914,Z914⟩,⟨(R u91 Z1584 91),Z6166,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2839,(R Z7451 u98 98),Z2839,Z2839⟩,Z3743⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z4754 u8 8) u72 72),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u54 Z1114 54),(R Z5549 u36 36),(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨(R u121 Z2093 121),(R Z6727 u70 70),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u57 Z3106 57)⟩,⟨⟨Z565,(R (R Z4851 u8 8) u72 72),Z565,Z565⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5784 u36 36),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2418,(R Z6934 u70 70),Z2418,Z2418⟩,Z3295⟩,⟨⟨Z765,Z5028,Z765,Z765⟩,⟨Z1501,Z6014,Z1501,Z1501⟩,⟨Z2648,Z7169,Z2648,Z2648⟩,Z3539⟩,⟨⟨(R u91 Z973 91),Z5387,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1628,Z6334,Z1628,Z1628⟩,⟨(R u54 Z2872 54),Z7511,(R u54 Z2872 54),(R u54 Z2872 54)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3837,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1021,Z5425,Z1021,Z1021⟩,⟨Z1654,Z6458,Z1654,Z1654⟩,⟨(R u121 Z2935 121),Z7659,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z326 u5 5),(R (R Z4785 u8 8) u72 72),(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z1180,Z5656,Z1180,Z1180⟩,⟨(R u44 Z2224 44),Z6805,(R u44 Z2224 44),(R u44 Z2224 44)⟩,(R (R Z3210 u110 110) u118 118)⟩,⟨⟨(R Z643 u5 5),(R (R Z4876 u8 8) u72 72),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u27 Z1377 27),Z5840,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u104 Z2481 104),(R Z6978 u70 70),(R u104 Z2481 104),(R u104 Z2481 104)⟩,Z3352⟩,⟨⟨Z810,Z5098,Z810,Z810⟩,⟨Z1529,(R (R Z6064 u70 70) u98 98),Z1529,Z1529⟩,⟨Z2690,(R Z7357 u98 98),Z2690,Z2690⟩,Z3603⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z3979 u8 8) u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1039,(R Z5468 u36 36),Z1039,Z1039⟩,⟨(R Z1788 u36 36),(R Z6555 u98 98),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u121 Z2973 121),(R Z7759 u98 98),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u74 Z491 74),(R (R Z4805 u8 8) u72 72),(R u74 Z491 74),(R u74 Z491 74)⟩,⟨Z1206,Z5747,Z1206,Z1206⟩,⟨(R u46 (R u37 Z2285 37) 46),Z6851,(R u46 (R u37 Z2285 37) 46),(R u46 (R u37 Z2285 37) 46)⟩,Z3262⟩,⟨⟨(R u46 Z687 46),(R (R Z4898 u8 8) u72 72),(R u46 Z687 46),(R u46 Z687 46)⟩,⟨(R u27 Z1395 27),Z5861,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u54 Z2559 54),(R Z7007 u70 70),(R u54 Z2559 54),(R u54 Z2559 54)⟩,Z3390⟩,⟨⟨(R u65 Z866 65),Z5175,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1552,Z6112,Z1552,Z1552⟩,⟨(R u54 (R (R Z2778 u38 38) u53 53) 54),(R Z7424 u98 98),(R u54 (R (R Z2778 u38 38) u53 53) 54),(R u54 (R (R Z2778 u38 38) u53 53) 54)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4733 u8 8) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u54 (R u21 Z1102 21) 54),Z5496,(R u54 (R u21 Z1102 21) 54),(R u54 (R u21 Z1102 21) 54)⟩,⟨(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u53 53),Z6694,(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u53 53),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u53 53)⟩,Z3052⟩,⟨⟨(R u27 Z518 27),(R (R Z4825 u8 8) u72 72),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1234,(R Z5769 u36 36),Z1234,Z1234⟩,⟨Z2382,(R Z6900 u70 70),Z2382,Z2382⟩,Z3278⟩,⟨⟨Z751,Z4963,Z751,Z751⟩,⟨Z1447,Z5982,Z1447,Z1447⟩,⟨Z2623,Z7107,Z2623,Z2623⟩,Z3489⟩,⟨⟨Z931,Z5324,Z931,Z931⟩,⟨(R u91 Z1591 91),Z6260,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R (R Z2855 u103 103) u117 117),Z7459,(R (R Z2855 u103 103) u117 117),(R (R Z2855 u103 103) u117 117)⟩,Z3749⟩⟩,⟨⟨⟨Z183,(R (R Z4760 u8 8) u72 72),Z183,Z183⟩,⟨(R (R (R Z1145 u70 70) u85 85) u118 118),Z5572,(R (R (R Z1145 u70 70) u85 85) u118 118),(R (R (R Z1145 u70 70) u85 85) u118 118)⟩,⟨(R u46 (R u44 Z2118 44) 46),Z6736,(R u46 (R u44 Z2118 44) 46),(R u46 (R u44 Z2118 44) 46)⟩,(R u121 Z3138 121)⟩,⟨⟨(R u44 Z585 44),(R (R Z4856 u8 8) u72 72),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5788 u36 36),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R (R Z2432 u103 103) u109 109),(R Z6941 u70 70),(R (R Z2432 u103 103) u109 109),(R (R Z2432 u103 103) u109 109)⟩,Z3303⟩,⟨⟨Z771,Z5035,Z771,Z771⟩,⟨Z1505,Z6028,Z1505,Z1505⟩,⟨Z2654,Z7303,Z2654,Z2654⟩,Z3550⟩,⟨⟨(R u91 Z982 91),Z5399,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1634,Z6354,Z1634,Z1634⟩,⟨(R u104 Z2891 104),(R Z7527 u98 98),(R u104 Z2891 104),(R u104 Z2891 104)⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3861,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1027,Z5436,Z1027,Z1027⟩,⟨Z1658,Z6486,Z1658,Z1658⟩,⟨(R u121 Z2939 121),Z7683,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R (R (R Z350 u69 69) u72 72) u103 103),(R (R Z4790 u8 8) u72 72),(R (R (R Z350 u69 69) u72 72) u103 103),(R (R (R Z350 u69 69) u72 72) u103 103)⟩,⟨Z1184,Z5691,Z1184,Z1184⟩,⟨(R u44 Z2230 44),Z6825,(R u44 Z2230 44),(R u44 Z2230 44)⟩,Z3233⟩,⟨⟨(R (R Z668 u69 69) u109 109),(R (R Z4882 u8 8) u72 72),(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,⟨(R u91 Z1381 91),Z5845,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u121 Z2516 121),(R Z6983 u70 70),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3359⟩,⟨⟨Z822,(R Z5117 u36 36),Z822,Z822⟩,⟨Z1537,(R Z6083 u70 70),Z1537,Z1537⟩,⟨Z2694,Z7366,Z2694,Z2694⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4039 u8 8) u72 72),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z5481,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨Z1811,(R Z6566 u98 98),Z1811,Z1811⟩,⟨(R u121 Z2977 121),(R Z7765 u98 98),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u74 Z498 74),(R (R Z4809 u8 8) u72 72),(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1214,Z5751,Z1214,Z1214⟩,⟨(R u46 Z2332 46),Z6880,(R u46 Z2332 46),(R u46 Z2332 46)⟩,Z3266⟩,⟨⟨(R u74 Z703 74),(R (R Z4902 u8 8) u72 72),(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u27 Z1402 27),Z5870,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2582,(R Z7030 u70 70),Z2582,Z2582⟩,Z3446⟩,⟨⟨Z896,Z5181,Z896,Z896⟩,⟨(R u27 Z1560 27),(R Z6129 u98 98),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2813,Z7432,Z2813,Z2813⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z4741 u8 8) u36 36) u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1106,Z5503,Z1106,Z1106⟩,⟨(R u37 Z1972 37),(R Z6715 u70 70),(R u37 Z1972 37),(R u37 Z1972 37)⟩,Z3074⟩,⟨⟨(R u91 Z546 91),(R (R Z4832 u8 8) u72 72),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1242,(R Z5774 u36 36),Z1242,Z1242⟩,⟨Z2392,(R Z6921 u70 70),Z2392,Z2392⟩,Z3282⟩,⟨⟨Z755,(R Z5013 u36 36),Z755,Z755⟩,⟨Z1476,(R Z5989 u98 98),Z1476,Z1476⟩,⟨Z2632,(R Z7118 u98 98),Z2632,Z2632⟩,Z3508⟩,⟨⟨Z935,Z5367,Z935,Z935⟩,⟨(R u91 Z1598 91),Z6288,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2859,Z7484,Z2859,Z2859⟩,Z3754⟩⟩,⟨⟨⟨Z191,(R (R Z4765 u8 8) u72 72),Z191,Z191⟩,⟨(R u21 Z1149 21),Z5587,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨Z2170,Z6744,Z2170,Z2170⟩,(R u54 (R u46 Z3166 46) 54)⟩,⟨⟨(R u74 Z602 74),(R (R (R Z4860 u8 8) u36 36) u72 72),(R u74 Z602 74),(R u74 Z602 74)⟩,⟨Z1329,Z5798,Z1329,Z1329⟩,⟨(R u46 (R u44 Z2436 44) 46),(R Z6947 u70 70),(R u46 (R u44 Z2436 44) 46),(R u46 (R u44 Z2436 44) 46)⟩,Z3312⟩,⟨⟨Z775,Z5042,Z775,Z775⟩,⟨Z1510,(R Z6040 u70 70),Z1510,Z1510⟩,⟨Z2662,Z7316,Z2662,Z2662⟩,Z3566⟩,⟨⟨Z995,Z5403,Z995,Z995⟩,⟨Z1642,(R Z6362 u98 98),Z1642,Z1642⟩,⟨(R u104 Z2895 104),Z7563,(R u104 Z2895 104),(R u104 Z2895 104)⟩,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3880,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1031,Z5443,Z1031,Z1031⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z6496 u98 98),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u121 Z2943 121),(R Z7695 u98 98),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z429 u10 10),(R (R Z4795 u8 8) u72 72),(R Z429 u10 10),(R Z429 u10 10)⟩,⟨(R Z1196 u85 85),Z5725,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u44 Z2239 44),Z6830,(R u44 Z2239 44),(R u44 Z2239 44)⟩,Z3245⟩,⟨⟨Z673,(R (R Z4887 u8 8) u72 72),Z673,Z673⟩,⟨(R u91 Z1385 91),Z5850,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u54 Z2542 54),(R Z6991 u70 70),(R u54 Z2542 54),(R u54 Z2542 54)⟩,Z3376⟩,⟨⟨(R Z828 u72 72),Z5141,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1543,(R Z6087 u70 70),Z1543,Z1543⟩,⟨Z2698,Z7397,Z2698,Z2698⟩,Z3633⟩⟩,⟨⟨⟨Z88,Z4659,Z88,Z88⟩,⟨(R (R u21 (R Z1068 u5 5) 21) u53 53),Z5487,(R (R u21 (R Z1068 u5 5) 21) u53 53),(R (R u21 (R Z1068 u5 5) 21) u53 53)⟩,⟨(R (R Z1817 u97 97) u103 103),Z6587,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨Z2998,Z7796,Z2998,Z2998⟩⟩,⟨⟨(R u74 Z502 74),(R (R Z4815 u8 8) u72 72),(R u74 Z502 74),(R u74 Z502 74)⟩,⟨Z1223,(R Z5758 u36 36),Z1223,Z1223⟩,⟨(R u46 Z2342 46),(R Z6887 u70 70),(R u46 Z2342 46),(R u46 Z2342 46)⟩,Z3270⟩,⟨⟨Z726,Z4944,Z726,Z726⟩,⟨(R u91 Z1424 91),(R Z5956 u70 70),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2591 u98 98),Z7056,(R Z2591 u98 98),(R Z2591 u98 98)⟩,Z3465⟩,⟨⟨Z908,Z5214,Z908,Z908⟩,⟨(R u27 Z1570 27),Z6134,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R Z2828 u53 53),Z7442,(R Z2828 u53 53),(R Z2828 u53 53)⟩,Z3670⟩⟩,⟨⟨⟨Z141,(R (R Z4748 u8 8) u72 72),Z141,Z141⟩,⟨(R u54 Z1110 54),Z5508,(R u54 Z1110 54),(R u54 Z1110 54)⟩,⟨(R u104 (R u102 Z2049 102) 104),(R Z6720 u70 70),(R u104 (R u102 Z2049 102) 104),(R u104 (R u102 Z2049 102) 104)⟩,Z3100⟩,⟨⟨(R u91 Z555 91),(R (R Z4842 u8 8) u72 72),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R Z1250 u72 72),(R Z5779 u36 36),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z2406,(R Z6928 u70 70),Z2406,Z2406⟩,Z3290⟩,⟨⟨Z760,(R Z5019 u36 36),Z760,Z760⟩,⟨Z1496,Z5994,Z1496,Z1496⟩,⟨Z2644,(R Z7135 u98 98),Z2644,Z2644⟩,Z3522⟩,⟨⟨(R u91 Z964 91),(R Z5378 u36 36),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1621,(R Z6312 u98 98),Z1621,Z1621⟩,⟨Z2864,(R Z7502 u98 98),Z2864,Z2864⟩,Z3776⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),(R (R Z4772 u8 8) u72 72),(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨Z1155,Z5601,Z1155,Z1155⟩,⟨Z2207,Z6770,Z2207,Z2207⟩,(R u46 Z3174 46)⟩,⟨⟨(R Z616 u108 108),(R (R (R Z4865 u8 8) u36 36) u72 72),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u74 Z1347 74),Z5805,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u44 Z2442 44),(R Z6954 u70 70),(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3316⟩,⟨⟨Z780,Z5053,Z780,Z780⟩,⟨Z1514,(R Z6044 u70 70),Z1514,Z1514⟩,⟨(R Z2671 u36 36),Z7338,(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3577⟩,⟨⟨Z1003,Z5407,Z1003,Z1003⟩,⟨Z1646,Z6394,Z1646,Z1646⟩,⟨(R u104 Z2905 104),Z7641,(R u104 Z2905 104),(R u104 Z2905 104)⟩,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3830,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1016,Z5417,Z1016,Z1016⟩,⟨Z1651,(R Z6454 u98 98),Z1651,Z1651⟩,⟨(R u121 Z2932 121),(R Z7651 u98 98),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),(R (R Z4780 u8 8) u72 72),(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u21 Z1164 21),Z5632,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R Z2220 u108 108),Z6794,(R Z2220 u108 108),(R Z2220 u108 108)⟩,(R (R Z3205 u110 110) u118 118)⟩,⟨⟨(R Z639 u5 5),(R (R Z4872 u8 8) u72 72),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u27 Z1363 27),Z5834,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u104 Z2469 104),(R (R Z6972 u70 70) u98 98),(R u104 Z2469 104),(R u104 Z2469 104)⟩,Z3339⟩,⟨⟨Z804,Z5090,Z804,Z804⟩,⟨Z1520,(R Z6058 u70 70),Z1520,Z1520⟩,⟨Z2681,Z7349,Z2681,Z2681⟩,Z3598⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3890,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z1036,Z5463,Z1036,Z1036⟩,⟨Z1765,(R Z6552 u98 98),Z1765,Z1765⟩,⟨(R u57 Z2951 57),(R Z7737 u98 98),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u74 Z486 74),(R (R Z4802 u8 8) u72 72),(R u74 Z486 74),(R u74 Z486 74)⟩,⟨Z1201,Z5737,Z1201,Z1201⟩,⟨(R u46 (R u37 Z2278 37) 46),(R Z6844 u98 98),(R u46 (R u37 Z2278 37) 46),(R u46 (R u37 Z2278 37) 46)⟩,Z3258⟩,⟨⟨(R u46 Z681 46),(R (R Z4893 u8 8) u72 72),(R u46 Z681 46),(R u46 Z681 46)⟩,⟨(R u91 Z1391 91),Z5857,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u54 Z2554 54),(R (R Z7000 u70 70) u98 98),(R u54 Z2554 54),(R u54 Z2554 54)⟩,Z3385⟩,⟨⟨(R u1 Z840 1),Z5165,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1548,(R Z6100 u70 70),Z1548,Z1548⟩,⟨(R u54 (R (R Z2774 u38 38) u53 53) 54),Z7407,(R u54 (R (R Z2774 u38 38) u53 53) 54),(R u54 (R (R Z2774 u38 38) u53 53) 54)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4719,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u54 (R u21 Z1099 21) 54),Z5493,(R u54 (R u21 Z1099 21) 54),(R u54 (R u21 Z1099 21) 54)⟩,⟨(R (R Z1868 u98 98) u108 108),Z6674,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u74 Z509 74),(R (R Z4821 u8 8) u72 72),(R u74 Z509 74),(R u74 Z509 74)⟩,⟨Z1228,(R Z5765 u36 36),Z1228,Z1228⟩,⟨(R u46 (R Z2353 u38 38) 46),(R Z6896 u70 70),(R u46 (R Z2353 u38 38) 46),(R u46 (R Z2353 u38 38) 46)⟩,Z3275⟩,⟨⟨Z739,Z4957,Z739,Z739⟩,⟨(R u91 Z1429 91),Z5967,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2616,(R Z7072 u98 98),Z2616,Z2616⟩,Z3473⟩,⟨⟨Z916,Z5292,Z916,Z916⟩,⟨(R u91 Z1585 91),(R Z6254 u98 98),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2841,(R Z7452 u98 98),Z2841,Z2841⟩,Z3745⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),(R (R Z4756 u8 8) u72 72),(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R u54 Z1115 54),Z5552,(R u54 Z1115 54),(R u54 Z1115 54)⟩,⟨(R u121 Z2100 121),(R Z6729 u70 70),(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u57 Z3112 57)⟩,⟨⟨Z570,(R (R Z4852 u8 8) u72 72),Z570,Z570⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5785 u36 36),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2427,(R Z6935 u70 70),Z2427,Z2427⟩,Z3297⟩,⟨⟨Z766,Z5029,Z766,Z766⟩,⟨Z1502,Z6016,Z1502,Z1502⟩,⟨Z2649,Z7293,Z2649,Z2649⟩,Z3545⟩,⟨⟨(R u91 Z977 91),Z5390,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1629,Z6344,Z1629,Z1629⟩,⟨(R u54 Z2874 54),(R Z7512 u98 98),(R u54 Z2874 54),(R u54 Z2874 54)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3841,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1022,Z5429,Z1022,Z1022⟩,⟨Z1655,Z6460,Z1655,Z1655⟩,⟨(R u121 Z2936 121),Z7678,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R (R Z347 u69 69) u72 72),(R (R Z4786 u8 8) u72 72),(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨Z1181,(R Z5668 u36 36),Z1181,Z1181⟩,⟨(R u44 Z2226 44),Z6818,(R u44 Z2226 44),(R u44 Z2226 44)⟩,Z3211⟩,⟨⟨Z647,(R (R Z4879 u8 8) u72 72),Z647,Z647⟩,⟨(R u91 Z1378 91),Z5841,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R (R Z2484 u108 108) u110 110),(R Z6980 u70 70),(R (R Z2484 u108 108) u110 110),(R (R Z2484 u108 108) u110 110)⟩,Z3353⟩,⟨⟨Z813,Z5100,Z813,Z813⟩,⟨Z1534,(R Z6066 u70 70),Z1534,Z1534⟩,⟨Z2691,(R Z7358 u98 98),Z2691,Z2691⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4019 u8 8) u72 72),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1040,Z5474,Z1040,Z1040⟩,⟨(R Z1789 u36 36),(R Z6556 u98 98),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u121 Z2974 121),(R Z7761 u98 98),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u74 Z492 74),(R (R Z4806 u8 8) u72 72),(R u74 Z492 74),(R u74 Z492 74)⟩,⟨Z1208,Z5748,Z1208,Z1208⟩,⟨(R u37 Z2287 37),Z6854,(R u37 Z2287 37),(R u37 Z2287 37)⟩,Z3263⟩,⟨⟨(R u46 Z691 46),(R (R Z4899 u8 8) u72 72),(R u46 Z691 46),(R u46 Z691 46)⟩,⟨(R u27 Z1398 27),Z5862,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u54 Z2560 54),(R Z7008 u70 70),(R u54 Z2560 54),(R u54 Z2560 54)⟩,Z3403⟩,⟨⟨(R Z878 u85 85),Z5176,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u27 Z1554 27),Z6114,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u54 (R Z2779 u38 38) 54),Z7425,(R u54 (R Z2779 u38 38) 54),(R u54 (R Z2779 u38 38) 54)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4735 u8 8) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u21 Z1103 21),Z5497,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u37 Z1969 37),Z6698,(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u44 Z3066 44)⟩,⟨⟨(R u27 Z522 27),(R (R Z4827 u8 8) u72 72),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1236,(R Z5770 u36 36),Z1236,Z1236⟩,⟨Z2386,(R Z6917 u70 70),Z2386,Z2386⟩,Z3279⟩,⟨⟨Z752,Z4964,Z752,Z752⟩,⟨(R u21 Z1455 21),Z5984,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2626,(R Z7108 u98 98),Z2626,Z2626⟩,Z3491⟩,⟨⟨Z932,Z5326,Z932,Z932⟩,⟨(R u91 Z1592 91),Z6274,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R (R Z2856 u103 103) u117 117),Z7460,(R (R Z2856 u103 103) u117 117),(R (R Z2856 u103 103) u117 117)⟩,Z3750⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R Z4761 u8 8) u72 72),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R (R (R Z1146 u70 70) u85 85) u118 118),Z5574,(R (R (R Z1146 u70 70) u85 85) u118 118),(R (R (R Z1146 u70 70) u85 85) u118 118)⟩,⟨(R u46 (R u44 Z2128 44) 46),Z6737,(R u46 (R u44 Z2128 44) 46),(R u46 (R u44 Z2128 44) 46)⟩,(R u121 Z3144 121)⟩,⟨⟨(R u74 Z592 74),(R (R Z4857 u8 8) u72 72),(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5789,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2433 u103 103),(R Z6942 u70 70),(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3305⟩,⟨⟨Z772,Z5038,Z772,Z772⟩,⟨Z1506,(R Z6030 u70 70),Z1506,Z1506⟩,⟨Z2656,Z7308,Z2656,Z2656⟩,Z3551⟩,⟨⟨Z985,Z5400,Z985,Z985⟩,⟨Z1635,Z6355,Z1635,Z1635⟩,⟨Z2892,(R Z7529 u98 98),Z2892,Z2892⟩,Z3814⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3866,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1028,Z5440,Z1028,Z1028⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6490,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u121 Z2940 121),(R Z7688 u98 98),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R (R Z352 u69 69) u103 103),(R (R Z4792 u8 8) u72 72),(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨Z1193,(R Z5710 u36 36),Z1193,Z1193⟩,⟨(R u44 Z2233 44),Z6827,(R u44 Z2233 44),(R u44 Z2233 44)⟩,Z3234⟩,⟨⟨(R (R Z669 u69 69) u109 109),(R (R Z4883 u8 8) u72 72),(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,⟨(R u91 Z1382 91),Z5847,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u121 Z2529 121),(R Z6987 u70 70),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3372⟩,⟨⟨(R Z824 u72 72),Z5127,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1540,(R Z6084 u70 70),Z1540,Z1540⟩,⟨Z2695,Z7368,Z2695,Z2695⟩,Z3619⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4163,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R (R u21 (R Z1065 u5 5) 21) u53 53),Z5482,(R (R u21 (R Z1065 u5 5) 21) u53 53),(R (R u21 (R Z1065 u5 5) 21) u53 53)⟩,⟨(R (R Z1812 u97 97) u103 103),(R Z6568 u98 98),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R u121 Z2978 121),(R Z7768 u98 98),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u74 Z499 74),(R (R Z4810 u8 8) u72 72),(R u74 Z499 74),(R u74 Z499 74)⟩,⟨Z1216,(R Z5753 u36 36),Z1216,Z1216⟩,⟨(R u46 Z2335 46),Z6883,(R u46 Z2335 46),(R u46 Z2335 46)⟩,Z3267⟩,⟨⟨(R u74 Z709 74),(R (R Z4903 u8 8) u72 72),(R u74 Z709 74),(R u74 Z709 74)⟩,⟨(R u91 Z1421 91),Z5871,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R (R Z2588 u98 98) u118 118),(R Z7032 u70 70),(R (R Z2588 u98 98) u118 118),(R (R Z2588 u98 98) u118 118)⟩,Z3447⟩,⟨⟨Z898,Z5190,Z898,Z898⟩,⟨(R u27 Z1564 27),(R Z6130 u98 98),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2815,Z7433,Z2815,Z2815⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4743 u8 8) u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1107,Z5505,Z1107,Z1107⟩,⟨(R u37 Z1973 37),(R Z6716 u70 70),(R u37 Z1973 37),(R u37 Z1973 37)⟩,Z3093⟩,⟨⟨(R u91 Z548 91),(R (R Z4834 u8 8) u72 72),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1245,(R Z5775 u36 36),Z1245,Z1245⟩,⟨Z2401,(R (R Z6922 u70 70) u98 98),Z2401,Z2401⟩,Z3283⟩,⟨⟨Z757,(R Z5014 u36 36),Z757,Z757⟩,⟨Z1483,(R Z5990 u98 98),Z1483,Z1483⟩,⟨Z2639,(R Z7128 u98 98),Z2639,Z2639⟩,Z3517⟩,⟨⟨(R u27 Z941 27),(R Z5375 u36 36),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1606,(R Z6309 u98 98),Z1606,Z1606⟩,⟨(R u54 Z2860 54),Z7485,(R u54 Z2860 54),(R u54 Z2860 54)⟩,Z3756⟩⟩,⟨⟨⟨(R Z192 u72 72),(R (R Z4766 u8 8) u72 72),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u21 Z1150 21),(R Z5588 u36 36),(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R u44 Z2171 44),Z6746,(R u44 Z2171 44),(R u44 Z2171 44)⟩,(R u54 Z3167 54)⟩,⟨⟨(R u74 Z603 74),(R (R (R Z4861 u8 8) u36 36) u72 72),(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R Z1330 u10 10),Z5799,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u46 Z2438 46),(R Z6948 u70 70),(R u46 Z2438 46),(R u46 Z2438 46)⟩,Z3313⟩,⟨⟨Z776,Z5043,Z776,Z776⟩,⟨Z1511,(R Z6041 u70 70),Z1511,Z1511⟩,⟨Z2665,Z7332,Z2665,Z2665⟩,Z3572⟩,⟨⟨Z996,Z5404,Z996,Z996⟩,⟨Z1643,(R Z6363 u98 98),Z1643,Z1643⟩,⟨(R u104 Z2902 104),(R Z7633 u98 98),(R u104 Z2902 104),(R u104 Z2902 104)⟩,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3881,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1032,Z5452,Z1032,Z1032⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z6533 u98 98),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u121 Z2944 121),(R Z7696 u98 98),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R (R Z4796 u8 8) u72 72),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R Z1197 u85 85),Z5732,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u44 Z2242 44),Z6835,(R u44 Z2242 44),(R u44 Z2242 44)⟩,Z3246⟩,⟨⟨Z674,(R (R Z4888 u8 8) u72 72),Z674,Z674⟩,⟨(R u91 Z1387 91),Z5851,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u54 Z2547 54),(R (R Z6992 u70 70) u98 98),(R u54 Z2547 54),(R u54 Z2547 54)⟩,Z3378⟩,⟨⟨(R Z829 u72 72),(R Z5149 u36 36),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1544,(R Z6088 u70 70),Z1544,Z1544⟩,⟨Z2699,Z7399,Z2699,Z2699⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4667,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1095,Z5488,Z1095,Z1095⟩,⟨(R u104 Z1850 104),Z6594,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7844,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u74 Z504 74),(R (R (R Z4816 u8 8) u36 36) u72 72),(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R Z1224 u8 8),(R Z5759 u36 36),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u46 Z2345 46),(R Z6889 u70 70),(R u46 Z2345 46),(R u46 Z2345 46)⟩,Z3271⟩,⟨⟨Z728,Z4945,Z728,Z728⟩,⟨(R u91 Z1425 91),Z5958,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R (R Z2592 u98 98) u118 118),Z7057,(R (R Z2592 u98 98) u118 118),(R (R Z2592 u98 98) u118 118)⟩,Z3469⟩,⟨⟨Z910,Z5215,Z910,Z910⟩,⟨(R u27 Z1571 27),Z6150,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2829 u53 53),(R Z7444 u98 98),(R Z2829 u53 53),(R Z2829 u53 53)⟩,Z3726⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z4751 u8 8) u72 72),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u54 Z1111 54),(R Z5532 u36 36),(R u54 Z1111 54),(R u54 Z1111 54)⟩,⟨(R u104 (R u102 Z2051 102) 104),(R (R Z6721 u70 70) u98 98),(R u104 (R u102 Z2051 102) 104),(R u104 (R u102 Z2051 102) 104)⟩,(R Z3101 u108 108)⟩,⟨⟨(R u91 Z557 91),(R (R Z4843 u8 8) u72 72),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1251 u72 72),(R Z5780 u36 36),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2407,(R Z6930 u70 70),Z2407,Z2407⟩,Z3291⟩,⟨⟨Z761,Z5021,Z761,Z761⟩,⟨(R Z1498 u85 85),Z5996,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2645,(R Z7136 u98 98),Z2645,Z2645⟩,Z3524⟩,⟨⟨(R u91 Z967 91),(R Z5379 u36 36),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1622,Z6314,Z1622,Z1622⟩,⟨Z2866,Z7503,Z2866,Z2866⟩,Z3786⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),(R (R Z4773 u8 8) u72 72),(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨Z1157,Z5606,Z1157,Z1157⟩,⟨Z2211,Z6774,Z2211,Z2211⟩,(R u54 (R u46 Z3175 46) 54)⟩,⟨⟨Z618,(R (R (R Z4866 u8 8) u36 36) u72 72),Z618,Z618⟩,⟨(R u74 Z1350 74),Z5818,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u46 (R u44 Z2447 44) 46),(R Z6955 u70 70),(R u46 (R u44 Z2447 44) 46),(R u46 (R u44 Z2447 44) 46)⟩,Z3317⟩,⟨⟨(R Z799 u8 8),Z5055,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1515,(R Z6046 u70 70),Z1515,Z1515⟩,⟨(R Z2672 u36 36),Z7339,(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3579⟩,⟨⟨Z1005,Z5408,Z1005,Z1005⟩,⟨Z1647,Z6398,Z1647,Z1647⟩,⟨(R Z2907 u118 118),(R Z7643 u98 98),(R Z2907 u118 118),(R Z2907 u118 118)⟩,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3832,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1018,(R Z5421 u36 36),Z1018,Z1018⟩,⟨Z1652,(R Z6455 u98 98),Z1652,Z1652⟩,⟨(R u121 Z2933 121),Z7655,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),(R (R Z4783 u8 8) u72 72),(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨Z1167,Z5635,Z1167,Z1167⟩,⟨(R Z2221 u108 108),(R Z6796 u98 98),(R Z2221 u108 108),(R Z2221 u108 108)⟩,(R (R Z3208 u110 110) u118 118)⟩,⟨⟨(R Z640 u5 5),(R (R Z4873 u8 8) u72 72),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u27 Z1364 27),Z5838,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u104 Z2470 104),(R Z6973 u70 70),(R u104 Z2470 104),(R u104 Z2470 104)⟩,Z3341⟩,⟨⟨Z807,Z5091,Z807,Z807⟩,⟨Z1524,(R Z6060 u70 70),Z1524,Z1524⟩,⟨Z2687,Z7351,Z2687,Z2687⟩,Z3599⟩⟩,⟨⟨⟨Z35,Z3891,Z35,Z35⟩,⟨Z1037,(R Z5464 u36 36),Z1037,Z1037⟩,⟨(R Z1786 u36 36),(R Z6553 u98 98),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u57 Z2953 57),(R Z7739 u98 98),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u74 Z488 74),(R (R (R Z4803 u8 8) u36 36) u72 72),(R u74 Z488 74),(R u74 Z488 74)⟩,⟨Z1202,Z5741,Z1202,Z1202⟩,⟨(R u46 (R u37 Z2281 37) 46),(R Z6846 u98 98),(R u46 (R u37 Z2281 37) 46),(R u46 (R u37 Z2281 37) 46)⟩,Z3259⟩,⟨⟨Z685,(R (R Z4894 u8 8) u72 72),Z685,Z685⟩,⟨(R u91 Z1392 91),Z5858,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2557,(R Z7004 u70 70),Z2557,Z2557⟩,Z3386⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z5172,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1549,Z6105,Z1549,Z1549⟩,⟨(R u54 (R (R Z2776 u38 38) u53 53) 54),Z7410,(R u54 (R (R Z2776 u38 38) u53 53) 54),(R u54 (R (R Z2776 u38 38) u53 53) 54)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4723,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u21 Z1100 21),Z5494,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u37 Z1879 37),Z6676,(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u74 Z510 74),(R (R Z4822 u8 8) u72 72),(R u74 Z510 74),(R u74 Z510 74)⟩,⟨Z1231,(R Z5767 u36 36),Z1231,Z1231⟩,⟨(R u46 (R Z2354 u38 38) 46),(R Z6897 u70 70),(R u46 (R Z2354 u38 38) 46),(R u46 (R Z2354 u38 38) 46)⟩,Z3276⟩,⟨⟨Z747,Z4959,Z747,Z747⟩,⟨(R u91 Z1430 91),Z5970,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2618,(R Z7085 u98 98),Z2618,Z2618⟩,Z3475⟩,⟨⟨Z925,Z5320,Z925,Z925⟩,⟨(R u91 Z1586 91),(R Z6256 u98 98),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2850,Z7456,Z2850,Z2850⟩,Z3746⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R (R Z4757 u8 8) u72 72),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1132,Z5555,Z1132,Z1132⟩,⟨(R u121 Z2106 121),(R Z6730 u70 70),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u57 Z3118 57)⟩,⟨⟨(R u44 Z574 44),(R (R Z4853 u8 8) u72 72),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5786 u36 36),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R (R Z2429 u103 103) u109 109),(R (R Z6936 u70 70) u98 98),(R (R Z2429 u103 103) u109 109),(R (R Z2429 u103 103) u109 109)⟩,Z3301⟩,⟨⟨Z768,Z5032,Z768,Z768⟩,⟨Z1503,Z6022,Z1503,Z1503⟩,⟨Z2651,Z7296,Z2651,Z2651⟩,Z3546⟩,⟨⟨(R u91 Z979 91),Z5394,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1630,Z6348,Z1630,Z1630⟩,⟨(R Z2884 u40 40),(R Z7522 u98 98),(R Z2884 u40 40),(R Z2884 u40 40)⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3854,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1025,Z5431,Z1025,Z1025⟩,⟨Z1656,Z6476,Z1656,Z1656⟩,⟨(R u121 Z2937 121),Z7680,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R (R (R Z348 u69 69) u72 72) u103 103),(R (R Z4788 u8 8) u72 72),(R (R (R Z348 u69 69) u72 72) u103 103),(R (R (R Z348 u69 69) u72 72) u103 103)⟩,⟨Z1182,(R Z5670 u36 36),Z1182,Z1182⟩,⟨(R u44 Z2227 44),(R Z6819 u98 98),(R u44 Z2227 44),(R u44 Z2227 44)⟩,Z3219⟩,⟨⟨(R Z665 u69 69),(R (R Z4880 u8 8) u72 72),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1379 91),Z5843,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u57 Z2490 57),(R Z6981 u70 70),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3355⟩,⟨⟨Z816,Z5115,Z816,Z816⟩,⟨Z1535,(R Z6068 u70 70),Z1535,Z1535⟩,⟨Z2692,(R Z7360 u98 98),Z2692,Z2692⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4023 u8 8) u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1041,Z5475,Z1041,Z1041⟩,⟨Z1791,(R Z6562 u98 98),Z1791,Z1791⟩,⟨(R u121 Z2975 121),(R Z7762 u98 98),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u74 Z496 74),(R (R Z4807 u8 8) u72 72),(R u74 Z496 74),(R u74 Z496 74)⟩,⟨Z1210,Z5749,Z1210,Z1210⟩,⟨(R u37 Z2290 37),Z6855,(R u37 Z2290 37),(R u37 Z2290 37)⟩,Z3264⟩,⟨⟨(R u74 Z698 74),(R (R Z4900 u8 8) u72 72),(R u74 Z698 74),(R u74 Z698 74)⟩,⟨(R u27 Z1399 27),Z5863,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2565,(R Z7027 u70 70),Z2565,Z2565⟩,Z3441⟩,⟨⟨Z883,Z5177,Z883,Z883⟩,⟨(R u27 Z1558 27),Z6122,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2806,Z7429,Z2806,Z2806⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4738 u8 8) u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u54 (R u21 Z1104 21) 54),Z5498,(R u54 (R u21 Z1104 21) 54),(R u54 (R u21 Z1104 21) 54)⟩,⟨(R u37 Z1970 37),Z6710,(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u44 Z3069 44)⟩,⟨⟨(R u27 Z524 27),(R (R (R Z4828 u8 8) u36 36) u72 72),(R u27 Z524 27),(R u27 Z524 27)⟩,⟨Z1238,(R Z5771 u36 36),Z1238,Z1238⟩,⟨Z2388,(R Z6918 u70 70),Z2388,Z2388⟩,Z3280⟩,⟨⟨Z753,Z5005,Z753,Z753⟩,⟨(R u21 Z1456 21),Z5985,(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨Z2627,Z7114,Z2627,Z2627⟩,Z3495⟩,⟨⟨Z933,Z5334,Z933,Z933⟩,⟨(R u91 Z1596 91),Z6276,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2857 u103 103),Z7479,(R Z2857 u103 103),(R Z2857 u103 103)⟩,Z3752⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z4762 u8 8) u72 72),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R (R Z1147 u70 70) u118 118),Z5576,(R (R Z1147 u70 70) u118 118),(R (R Z1147 u70 70) u118 118)⟩,⟨(R u46 (R u44 Z2129 44) 46),(R Z6738 u98 98),(R u46 (R u44 Z2129 44) 46),(R u46 (R u44 Z2129 44) 46)⟩,(R (R Z3155 u109 109) u117 117)⟩,⟨⟨(R u74 Z593 74),(R (R Z4858 u8 8) u72 72),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5793,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R (R Z2434 u103 103) u109 109),(R Z6944 u70 70),(R (R Z2434 u103 103) u109 109),(R (R Z2434 u103 103) u109 109)⟩,Z3306⟩,⟨⟨Z773,Z5039,Z773,Z773⟩,⟨Z1507,(R Z6032 u70 70),Z1507,Z1507⟩,⟨Z2658,(R Z7310 u98 98),Z2658,Z2658⟩,Z3563⟩,⟨⟨Z989,Z5401,Z989,Z989⟩,⟨Z1640,Z6358,Z1640,Z1640⟩,⟨(R u104 Z2893 104),(R Z7530 u98 98),(R u104 Z2893 104),(R u104 Z2893 104)⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3868,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1029,Z5441,Z1029,Z1029⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6492,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u121 Z2941 121),(R Z7692 u98 98),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z406,(R (R Z4793 u8 8) u72 72),Z406,Z406⟩,⟨Z1194,(R Z5713 u36 36),Z1194,Z1194⟩,⟨(R u44 Z2235 44),Z6828,(R u44 Z2235 44),(R u44 Z2235 44)⟩,Z3239⟩,⟨⟨(R (R Z670 u69 69) u109 109),(R (R Z4885 u8 8) u72 72),(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,⟨(R u91 Z1383 91),Z5848,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R (R Z2537 u97 97) u117 117),(R Z6988 u70 70),(R (R Z2537 u97 97) u117 117),(R (R Z2537 u97 97) u117 117)⟩,Z3373⟩,⟨⟨(R Z825 u72 72),(R Z5128 u36 36),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1541,(R Z6085 u70 70),Z1541,Z1541⟩,⟨Z2696,Z7388,Z2696,Z2696⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4407,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R u21 (R Z1066 u5 5) 21) u53 53),Z5484,(R (R u21 (R Z1066 u5 5) 21) u53 53),(R (R u21 (R Z1066 u5 5) 21) u53 53)⟩,⟨(R (R Z1813 u97 97) u103 103),Z6582,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R u121 Z2980 121),Z7787,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u74 Z500 74),(R (R Z4811 u8 8) u72 72),(R u74 Z500 74),(R u74 Z500 74)⟩,⟨Z1219,(R Z5755 u36 36),Z1219,Z1219⟩,⟨(R u46 Z2339 46),(R Z6885 u70 70),(R u46 Z2339 46),(R u46 Z2339 46)⟩,Z3268⟩,⟨⟨(R (R Z721 u70 70) u110 110),Z4914,(R (R Z721 u70 70) u110 110),(R (R Z721 u70 70) u110 110)⟩,⟨(R u91 Z1422 91),Z5872,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2589 u118 118),(R Z7033 u70 70),(R Z2589 u118 118),(R Z2589 u118 118)⟩,Z3449⟩,⟨⟨Z904,Z5191,Z904,Z904⟩,⟨(R u27 Z1565 27),(R Z6131 u98 98),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2824,(R Z7434 u98 98),Z2824,Z2824⟩,Z3666⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4744 u8 8) u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u54 Z1108 54),Z5506,(R u54 Z1108 54),(R u54 Z1108 54)⟩,⟨(R u37 Z1974 37),(R Z6717 u70 70),(R u37 Z1974 37),(R u37 Z1974 37)⟩,Z3096⟩,⟨⟨(R u91 Z550 91),(R (R Z4838 u8 8) u72 72),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R Z1248 u72 72),(R Z5776 u36 36),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2403,(R Z6923 u70 70),Z2403,Z2403⟩,Z3284⟩,⟨⟨Z758,(R Z5017 u36 36),Z758,Z758⟩,⟨(R Z1494 u85 85),(R Z5991 u98 98),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2641,(R Z7132 u98 98),Z2641,Z2641⟩,Z3519⟩,⟨⟨(R u27 Z945 27),(R Z5376 u36 36),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1614,(R Z6310 u98 98),Z1614,Z1614⟩,⟨(R u54 Z2861 54),Z7488,(R u54 Z2861 54),(R u54 Z2861 54)⟩,Z3757⟩⟩,⟨⟨⟨(R Z193 u72 72),(R (R Z4769 u8 8) u72 72),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u21 Z1151 21),Z5591,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u44 Z2172 44),Z6767,(R u44 Z2172 44),(R u44 Z2172 44)⟩,(R u54 (R u46 Z3172 46) 54)⟩,⟨⟨(R u74 Z605 74),(R (R (R Z4863 u8 8) u36 36) u72 72),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1344,Z5800,Z1344,Z1344⟩,⟨(R u46 Z2439 46),(R (R Z6949 u70 70) u98 98),(R u46 Z2439 46),(R u46 Z2439 46)⟩,Z3314⟩,⟨⟨Z777,Z5047,Z777,Z777⟩,⟨Z1512,(R Z6042 u70 70),Z1512,Z1512⟩,⟨(R Z2668 u36 36),(R Z7333 u98 98),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3574⟩,⟨⟨Z1001,Z5405,Z1001,Z1001⟩,⟨Z1644,(R Z6364 u98 98),Z1644,Z1644⟩,⟨Z2903,Z7634,Z2903,Z2903⟩,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3882,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1033,Z5458,Z1033,Z1033⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z6534 u98 98),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u121 Z2945 121),Z7701,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R (R Z4799 u8 8) u72 72),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R Z1198 u85 85),Z5734,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u44 (R Z2245 u36 36) 44),Z6837,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,Z3247⟩,⟨⟨(R u46 Z675 46),(R (R Z4889 u8 8) u72 72),(R u46 Z675 46),(R u46 Z675 46)⟩,⟨(R u91 Z1388 91),Z5852,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u54 Z2548 54),(R (R Z6996 u70 70) u98 98),(R u54 Z2548 54),(R u54 Z2548 54)⟩,Z3380⟩,⟨⟨Z830,(R Z5152 u36 36),Z830,Z830⟩,⟨Z1545,(R Z6094 u70 70),Z1545,Z1545⟩,⟨(R u54 Z2764 54),Z7400,(R u54 Z2764 54),(R u54 Z2764 54)⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4671,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u21 Z1096 21),Z5490,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R u104 Z1851 104),Z6596,(R u104 Z1851 104),(R u104 Z1851 104)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u74 Z506 74),(R (R Z4817 u8 8) u72 72),(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R Z1225 u8 8),(R Z5761 u36 36),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u46 Z2348 46),(R Z6890 u70 70),(R u46 Z2348 46),(R u46 Z2348 46)⟩,Z3272⟩,⟨⟨Z731,Z4946,Z731,Z731⟩,⟨(R u91 Z1426 91),Z5960,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R (R Z2593 u98 98) u118 118),(R Z7058 u98 98),(R (R Z2593 u98 98) u118 118),(R (R Z2593 u98 98) u118 118)⟩,Z3470⟩,⟨⟨Z911,Z5221,Z911,Z911⟩,⟨(R u27 Z1572 27),Z6154,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2830 u53 53),(R Z7448 u98 98),(R Z2830 u53 53),(R Z2830 u53 53)⟩,Z3729⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R (R Z4752 u8 8) u72 72),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1112,Z5536,Z1112,Z1112⟩,⟨(R u104 Z2054 104),(R Z6722 u70 70),(R u104 Z2054 104),(R u104 Z2054 104)⟩,(R Z3102 u108 108)⟩,⟨⟨(R u91 Z558 91),(R (R (R Z4849 u8 8) u36 36) u72 72),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R Z1252 u72 72),(R Z5781 u36 36),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2414,(R Z6931 u70 70),Z2414,Z2414⟩,Z3292⟩,⟨⟨Z763,Z5022,Z763,Z763⟩,⟨(R Z1499 u85 85),Z6010,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2646,Z7141,Z2646,Z2646⟩,Z3525⟩,⟨⟨(R u91 Z970 91),Z5382,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1623,Z6316,Z1623,Z1623⟩,⟨Z2868,Z7507,Z2868,Z2868⟩,Z3787⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u38 38),(R (R (R Z4774 u8 8) u36 36) u72 72),(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨Z1158,(R Z5609 u36 36),Z1158,Z1158⟩,⟨Z2214,Z6777,Z2214,Z2214⟩,(R u54 (R u46 Z3178 46) 54)⟩,⟨⟨Z621,(R (R (R Z4867 u8 8) u36 36) u72 72),Z621,Z621⟩,⟨(R u74 Z1352 74),Z5819,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u46 (R u44 Z2448 44) 46),(R Z6957 u70 70),(R u46 (R u44 Z2448 44) 46),(R u46 (R u44 Z2448 44) 46)⟩,Z3322⟩,⟨⟨(R Z801 u8 8),Z5056,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1516,(R Z6048 u70 70),Z1516,Z1516⟩,⟨(R Z2673 u36 36),Z7342,(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3591⟩,⟨⟨Z1008,Z5409,Z1008,Z1008⟩,⟨Z1648,Z6450,Z1648,Z1648⟩,⟨(R u57 Z2929 57),(R Z7647 u98 98),(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3835,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1019,Z5422,Z1019,Z1019⟩,⟨Z1653,(R Z6456 u98 98),Z1653,Z1653⟩,⟨(R u121 Z2934 121),Z7656,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),(R (R Z4784 u8 8) u72 72),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨Z1173,Z5636,Z1173,Z1173⟩,⟨Z2222,Z6801,Z2222,Z2222⟩,(R (R Z3209 u110 110) u118 118)⟩,⟨⟨(R Z642 u5 5),(R (R Z4874 u8 8) u72 72),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u27 Z1371 27),Z5839,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2471,(R Z6977 u70 70),Z2471,Z2471⟩,Z3351⟩,⟨⟨Z809,Z5095,Z809,Z809⟩,⟨Z1528,(R (R Z6062 u70 70) u98 98),Z1528,Z1528⟩,⟨Z2689,(R Z7353 u98 98),Z2689,Z2689⟩,Z3602⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z3975 u8 8) u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1038,(R Z5465 u36 36),Z1038,Z1038⟩,⟨(R Z1787 u36 36),(R Z6554 u98 98),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u57 Z2955 57),(R Z7740 u98 98),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u74 Z489 74),(R (R Z4804 u8 8) u72 72),(R u74 Z489 74),(R u74 Z489 74)⟩,⟨Z1205,Z5744,Z1205,Z1205⟩,⟨(R u46 (R u37 Z2284 37) 46),(R Z6847 u98 98),(R u46 (R u37 Z2284 37) 46),(R u46 (R u37 Z2284 37) 46)⟩,Z3260⟩,⟨⟨(R u46 Z686 46),(R (R Z4895 u8 8) u72 72),(R u46 Z686 46),(R u46 Z686 46)⟩,⟨(R u91 Z1393 91),Z5860,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u54 Z2558 54),(R Z7005 u70 70),(R u54 Z2558 54),(R u54 Z2558 54)⟩,Z3388⟩,⟨⟨(R u65 Z859 65),Z5174,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1550,Z6110,Z1550,Z1550⟩,⟨(R u54 (R (R Z2777 u38 38) u53 53) 54),Z7423,(R u54 (R (R Z2777 u38 38) u53 53) 54),(R u54 (R (R Z2777 u38 38) u53 53) 54)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4727,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u21 Z1101 21),Z5495,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u37 Z1882 37),Z6682,(R u37 Z1882 37),(R u37 Z1882 37)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u74 Z511 74),(R (R Z4824 u8 8) u72 72),(R u74 Z511 74),(R u74 Z511 74)⟩,⟨Z1232,(R Z5768 u36 36),Z1232,Z1232⟩,⟨(R u46 (R Z2355 u38 38) 46),(R Z6899 u70 70),(R u46 (R Z2355 u38 38) 46),(R u46 (R Z2355 u38 38) 46)⟩,Z3277⟩,⟨⟨Z749,Z4962,Z749,Z749⟩,⟨Z1446,Z5974,Z1446,Z1446⟩,⟨Z2621,Z7091,Z2621,Z2621⟩,Z3488⟩,⟨⟨Z930,Z5321,Z930,Z930⟩,⟨(R u91 Z1590 91),Z6258,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R (R Z2853 u103 103) u117 117),Z7457,(R (R Z2853 u103 103) u117 117),(R (R Z2853 u103 103) u117 117)⟩,Z3747⟩⟩,⟨⟨⟨Z177,(R (R Z4759 u8 8) u72 72),Z177,Z177⟩,⟨(R (R (R Z1144 u70 70) u85 85) u118 118),Z5568,(R (R (R Z1144 u70 70) u85 85) u118 118),(R (R (R Z1144 u70 70) u85 85) u118 118)⟩,⟨Z2117,Z6734,Z2117,Z2117⟩,(R u121 Z3132 121)⟩,⟨⟨(R u44 Z583 44),(R (R Z4855 u8 8) u72 72),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5787 u36 36),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R (R Z2430 u103 103) u109 109),(R Z6937 u70 70),(R (R Z2430 u103 103) u109 109),(R (R Z2430 u103 103) u109 109)⟩,Z3302⟩,⟨⟨Z770,Z5033,Z770,Z770⟩,⟨Z1504,Z6026,Z1504,Z1504⟩,⟨Z2652,(R Z7297 u98 98),Z2652,Z2652⟩,Z3547⟩,⟨⟨(R u91 Z980 91),Z5397,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1632,Z6353,Z1632,Z1632⟩,⟨Z2890,(R Z7526 u98 98),Z2890,Z2890⟩,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3859,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1026,Z5432,Z1026,Z1026⟩,⟨Z1657,Z6478,Z1657,Z1657⟩,⟨(R u121 Z2938 121),Z7681,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R (R (R Z349 u69 69) u72 72) u103 103),(R (R (R Z4789 u8 8) u36 36) u72 72),(R (R (R Z349 u69 69) u72 72) u103 103),(R (R (R Z349 u69 69) u72 72) u103 103)⟩,⟨Z1183,Z5690,Z1183,Z1183⟩,⟨(R u44 Z2229 44),Z6824,(R u44 Z2229 44),(R u44 Z2229 44)⟩,Z3232⟩,⟨⟨(R (R Z666 u69 69) u109 109),(R (R Z4881 u8 8) u72 72),(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,⟨(R u91 Z1380 91),Z5844,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u57 Z2497 57),(R (R Z6982 u70 70) u98 98),(R u57 Z2497 57),(R u57 Z2497 57)⟩,Z3357⟩,⟨⟨Z819,Z5116,Z819,Z819⟩,⟨Z1536,(R Z6082 u70 70),Z1536,Z1536⟩,⟨Z2693,(R Z7361 u98 98),Z2693,Z2693⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4035 u8 8) u72 72),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u21 Z1044 21),Z5478,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1799,(R Z6564 u98 98),Z1799,Z1799⟩,⟨(R u121 Z2976 121),(R Z7764 u98 98),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u74 Z497 74),(R (R Z4808 u8 8) u72 72),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1212,Z5750,Z1212,Z1212⟩,⟨(R u37 Z2291 37),Z6876,(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3265⟩,⟨⟨Z700,(R (R Z4901 u8 8) u72 72),Z700,Z700⟩,⟨(R u27 Z1400 27),Z5869,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2571,(R Z7029 u70 70),Z2571,Z2571⟩,Z3443⟩,⟨⟨Z887,Z5179,Z887,Z887⟩,⟨(R u27 Z1559 27),Z6126,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2811,Z7430,Z2811,Z2811⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4740 u8 8) u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u54 (R u21 Z1105 21) 54),Z5500,(R u54 (R u21 Z1105 21) 54),(R u54 (R u21 Z1105 21) 54)⟩,⟨(R u37 Z1971 37),(R Z6713 u70 70),(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u44 Z3072 44)⟩,⟨⟨(R u91 Z544 91),(R (R Z4831 u8 8) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1240,(R Z5772 u36 36),Z1240,Z1240⟩,⟨Z2389,(R Z6920 u70 70),Z2389,Z2389⟩,Z3281⟩,⟨⟨Z754,(R Z5012 u36 36),Z754,Z754⟩,⟨Z1470,Z5987,Z1470,Z1470⟩,⟨Z2630,Z7117,Z2630,Z2630⟩,Z3496⟩,⟨⟨Z934,Z5366,Z934,Z934⟩,⟨(R u91 Z1597 91),Z6286,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R (R Z2858 u103 103) u117 117),Z7481,(R (R Z2858 u103 103) u117 117),(R (R Z2858 u103 103) u117 117)⟩,Z3753⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R Z4764 u8 8) u72 72),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1148,Z5582,Z1148,Z1148⟩,⟨(R (R (R Z2164 u98 98) u108 108) u110 110),Z6743,(R (R (R Z2164 u98 98) u108 108) u110 110),(R (R (R Z2164 u98 98) u108 108) u110 110)⟩,Z3158⟩,⟨⟨Z596,(R (R (R Z4859 u8 8) u36 36) u72 72),Z596,Z596⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5796,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2435,(R Z6945 u70 70),Z2435,Z2435⟩,Z3311⟩,⟨⟨Z774,Z5041,Z774,Z774⟩,⟨Z1508,(R Z6038 u70 70),Z1508,Z1508⟩,⟨Z2660,Z7311,Z2660,Z2660⟩,Z3564⟩,⟨⟨Z992,Z5402,Z992,Z992⟩,⟨Z1641,(R Z6361 u98 98),Z1641,Z1641⟩,⟨Z2894,Z7557,Z2894,Z2894⟩,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3875,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1030,Z5442,Z1030,Z1030⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z6494 u98 98),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u121 Z2942 121),(R Z7693 u98 98),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u1 Z417 1),(R (R Z4794 u8 8) u72 72),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R Z1195 u85 85),(R Z5716 u36 36),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u44 Z2236 44),(R Z6829 u98 98),(R u44 Z2236 44),(R u44 Z2236 44)⟩,Z3240⟩,⟨⟨Z671,(R (R Z4886 u8 8) u72 72),Z671,Z671⟩,⟨(R u91 Z1384 91),Z5849,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2541,(R Z6990 u70 70),Z2541,Z2541⟩,Z3375⟩,⟨⟨(R Z827 u72 72),Z5133,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1542,(R Z6086 u70 70),Z1542,Z1542⟩,⟨Z2697,Z7390,Z2697,Z2697⟩,Z3632⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R Z4583 u36 36),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R (R u21 (R Z1067 u5 5) 21) u53 53),Z5486,(R (R u21 (R Z1067 u5 5) 21) u53 53),(R (R u21 (R Z1067 u5 5) 21) u53 53)⟩,⟨(R (R Z1814 u97 97) u103 103),Z6585,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R u121 Z2982 121),Z7792,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u74 Z501 74),(R (R Z4812 u8 8) u72 72),(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R Z1222 u8 8),(R Z5757 u36 36),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u46 Z2341 46),(R Z6886 u70 70),(R u46 Z2341 46),(R u46 Z2341 46)⟩,Z3269⟩,⟨⟨Z724,Z4943,Z724,Z724⟩,⟨(R u91 Z1423 91),(R Z5954 u70 70),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R (R Z2590 u98 98) u118 118),(R Z7036 u70 70),(R (R Z2590 u98 98) u118 118),(R (R Z2590 u98 98) u118 118)⟩,Z3463⟩,⟨⟨Z906,Z5192,Z906,Z906⟩,⟨(R u27 Z1566 27),(R Z6132 u98 98),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2827 u53 53),Z7440,(R Z2827 u53 53),(R Z2827 u53 53)⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4747 u8 8) u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1109,Z5507,Z1109,Z1109⟩,⟨(R u104 (R u102 Z2048 102) 104),(R Z6719 u70 70),(R u104 (R u102 Z2048 102) 104),(R u104 (R u102 Z2048 102) 104)⟩,(R Z3099 u108 108)⟩,⟨⟨(R u91 Z554 91),(R (R (R Z4839 u8 8) u36 36) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1249,(R Z5777 u36 36),Z1249,Z1249⟩,⟨Z2404,(R Z6927 u70 70),Z2404,Z2404⟩,Z3285⟩,⟨⟨Z759,(R Z5018 u36 36),Z759,Z759⟩,⟨(R Z1495 u85 85),(R Z5992 u98 98),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2642,(R Z7133 u98 98),Z2642,Z2642⟩,Z3521⟩,⟨⟨(R u27 Z954 27),(R Z5377 u36 36),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1620,(R Z6311 u98 98),Z1620,Z1620⟩,⟨(R u54 Z2863 54),Z7501,(R u54 Z2863 54),(R u54 Z2863 54)⟩,Z3763⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R (R Z4770 u8 8) u72 72),(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u21 Z1152 21),Z5596,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u44 Z2175 44),(R Z6769 u98 98),(R u44 Z2175 44),(R u44 Z2175 44)⟩,(R u54 Z3173 54)⟩,⟨⟨Z608,(R (R (R Z4864 u8 8) u36 36) u72 72),Z608,Z608⟩,⟨(R u74 Z1345 74),Z5803,(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R u44 Z2441 44),(R Z6950 u70 70),(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3315⟩,⟨⟨Z778,Z5051,Z778,Z778⟩,⟨Z1513,(R Z6043 u70 70),Z1513,Z1513⟩,⟨(R Z2670 u36 36),Z7334,(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3575⟩,⟨⟨Z1002,Z5406,Z1002,Z1002⟩,⟨Z1645,Z6386,Z1645,Z1645⟩,⟨(R u104 Z2904 104),Z7639,(R u104 Z2904 104),(R u104 Z2904 104)⟩,Z3822⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3883,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1034,Z5461,Z1034,Z1034⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z6536 u98 98),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2946,Z7728,Z2946,Z2946⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R (R Z4800 u8 8) u72 72),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1199,Z5735,Z1199,Z1199⟩,⟨(R u44 (R Z2248 u36 36) 44),(R Z6839 u98 98),(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,Z3251⟩,⟨⟨Z679,(R (R Z4890 u8 8) u72 72),Z679,Z679⟩,⟨(R u91 Z1389 91),Z5853,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u54 Z2552 54),(R (R Z6997 u70 70) u98 98),(R u54 Z2552 54),(R u54 Z2552 54)⟩,Z3382⟩,⟨⟨(R u1 Z833 1),(R Z5155 u36 36),(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1546,(R Z6096 u70 70),Z1546,Z1546⟩,⟨(R u54 Z2768 54),(R Z7401 u98 98),(R u54 Z2768 54),(R u54 Z2768 54)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4679,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u21 Z1097 21),Z5491,(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨Z1854,Z6598,Z1854,Z1854⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u74 Z507 74),(R (R Z4819 u8 8) u72 72),(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R Z1226 u8 8),(R Z5763 u36 36),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R u46 (R Z2350 u38 38) 46),(R (R Z6891 u70 70) u98 98),(R u46 (R Z2350 u38 38) 46),(R u46 (R Z2350 u38 38) 46)⟩,Z3273⟩,⟨⟨Z733,Z4947,Z733,Z733⟩,⟨(R u91 Z1427 91),Z5965,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2594,Z7068,Z2594,Z2594⟩,Z3471⟩,⟨⟨Z913,(R Z5271 u36 36),Z913,Z913⟩,⟨(R u91 Z1580 91),Z6162,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2831,(R Z7449 u98 98),Z2831,Z2831⟩,Z3742⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R (R Z4753 u8 8) u72 72),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u54 Z1113 54),(R Z5547 u36 36),(R u54 Z1113 54),(R u54 Z1113 54)⟩,⟨(R u104 (R (R Z2062 u72 72) u103 103) 104),(R Z6726 u70 70),(R u104 (R (R Z2062 u72 72) u103 103) 104),(R u104 (R (R Z2062 u72 72) u103 103) 104)⟩,(R Z3103 u108 108)⟩,⟨⟨Z560,(R (R Z4850 u8 8) u72 72),Z560,Z560⟩,⟨(R Z1253 u72 72),(R Z5783 u36 36),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2415,(R Z6932 u70 70),Z2415,Z2415⟩,Z3294⟩,⟨⟨Z764,Z5026,Z764,Z764⟩,⟨Z1500,Z6012,Z1500,Z1500⟩,⟨Z2647,Z7163,Z2647,Z2647⟩,Z3538⟩,⟨⟨(R u91 Z971 91),Z5383,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1626,Z6332,Z1626,Z1626⟩,⟨(R u54 Z2870 54),Z7510,(R u54 Z2870 54),(R u54 Z2870 54)⟩,Z3789⟩⟩,⟨⟨⟨Z300,(R (R Z4776 u8 8) u72 72),Z300,Z300⟩,⟨(R u21 Z1160 21),(R Z5615 u36 36),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R Z2217 u108 108),Z6781,(R Z2217 u108 108),(R Z2217 u108 108)⟩,Z3188⟩,⟨⟨Z630,(R (R Z4868 u8 8) u72 72),Z630,Z630⟩,⟨(R u74 Z1353 74),Z5820,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u46 Z2451 46),(R Z6958 u70 70),(R u46 Z2451 46),(R u46 Z2451 46)⟩,Z3326⟩,⟨⟨(R Z802 u8 8),Z5088,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1517,(R Z6054 u70 70),Z1517,Z1517⟩,⟨Z2676,(R Z7343 u98 98),Z2676,Z2676⟩,Z3595⟩,⟨⟨Z1009,Z5412,Z1009,Z1009⟩,⟨Z1649,Z6452,Z1649,Z1649⟩,⟨(R u121 Z2930 121),(R Z7648 u98 98),(R u121 Z2930 121),(R u121 Z2930 121)⟩,Z3827⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34067 ok34067)

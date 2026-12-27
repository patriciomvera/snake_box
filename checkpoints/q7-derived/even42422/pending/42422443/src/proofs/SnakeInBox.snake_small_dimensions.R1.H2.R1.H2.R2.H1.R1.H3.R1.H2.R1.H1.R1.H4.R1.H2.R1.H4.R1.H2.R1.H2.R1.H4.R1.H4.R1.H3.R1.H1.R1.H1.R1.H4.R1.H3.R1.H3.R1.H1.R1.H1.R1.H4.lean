import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s24696 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1026927928028200990) (lf 57349) (lf 57349)) (node (lf 31339370061833) (lf 1144052859924365436) (lf 31339370061833) (lf 31339370061833)) (node (lf 44535120453641) (lf 8707655914397899292686) (lf 44535120453641) (lf 44535120453641)) (lf 9224480056518695862450)) (node (node (lf 1206980094170578948) (lf 1135032463510175844) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 106114751783057) (lf 1112492472791433248) (lf 106114751783057) (lf 106114751783057)) (node (lf 122609976631447) (lf 8707863089876363362336) (lf 122609976631447) (lf 122609976631447)) (lf 2089087)) (node (node (lf 10671546515) (lf 9371846792941266337816) (lf 10671546515) (lf 10671546515)) (node (lf 16711688377) (lf 1112518865231642718) (lf 16711688377) (lf 16711688377)) (node (lf 8657707041) (lf 1062958370958999622) (lf 8657707041) (lf 8657707041)) (lf 3211569)) (node (node (lf 1302559) (lf 7379535385880762466334) (lf 1302559) (lf 1302559)) (node (lf 8523341883) (lf 8781713103371979554824) (lf 8523341883) (lf 8523341883)) (lf 1958123) (lf 3506535))) (node (node (node (lf 1597603) (lf 954870334929666092) (lf 1597603) (lf 1597603)) (node (lf 1417261) (lf 98415418146824) (lf 1417261) (lf 1417261)) (node (lf 1486246157188874250) (lf 6936696432321592819738) (lf 1486246157188874250) (lf 1486246157188874250)) (lf 16980549813)) (node (node (lf 9961448981879698046982) (lf 900805697045331996) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1466419) (lf 1466448) (lf 1466419) (lf 1466419)) (node (lf 1794139) (lf 129754989428796) (lf 1794139) (lf 1794139)) (lf 70927023808577)) (node (node (lf 10268893321) (lf 9150341751067296202780) (lf 10268893321) (lf 10268893321)) (node (lf 12819325083) (lf 639585922467348488) (lf 12819325083) (lf 12819325083)) (lf 16443547845) (lf 3522875)) (node (node (lf 105014032031887) (lf 1080969475228434476) (lf 105014032031887) (lf 105014032031887)) (node (lf 70922862567473) (lf 720652911562194956) (lf 70922862567473) (lf 70922862567473)) (lf 9298240007368016167116) (lf 3375481))) (node (node (node (lf 4764852231) (lf 131954483036212) (lf 4764852231) (lf 4764852231)) (node (lf 1433647) (lf 1112492471449255948) (lf 1433647) (lf 1433647)) (node (lf 14966972615) (lf 8781532969282489057306) (lf 14966972615) (lf 14966972615)) (lf 2040053)) (node (node (lf 97316510998665) (lf 131952939237420) (lf 97316510998665) (lf 97316510998665)) (node (lf 16443220149) (lf 2023552) (lf 16443220149) (lf 16443220149)) (node (lf 8389353557) (lf 15972810832) (lf 8389353557) (lf 8389353557)) (lf 3326217)) (node (node (lf 85232590831888008332066826) (lf 9297969746852769595420) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 68723570745373) (lf 108860778528776) (lf 68723570745373) (lf 68723570745373)) (lf 16711999717) (lf 3408201)) (node (node (lf 106113677910173) (lf 9371846808334429126708) (lf 106113677910173) (lf 106113677910173)) (node (lf 581699) (lf 882782501369053196) (lf 581699) (lf 581699)) (lf 132507192058031) (lf 107213927612460))) (node (node (node (lf 9740205152083657170948) (lf 1135014321366990912) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 16040452263) (lf 1112519959374577678) (lf 16040452263) (lf 16040452263)) (node (lf 7852433477) (lf 130852622024736) (lf 7852433477) (lf 7852433477)) (lf 16846250171)) (node (node (lf 14295474329) (lf 5829873772398985314328) (lf 14295474329) (lf 14295474329)) (node (lf 1515577) (lf 108859637760070) (lf 1515577) (lf 1515577)) (node (lf 140202699514015) (lf 999895882890199088) (lf 140202699514015) (lf 140202699514015)) (lf 3473689)) (node (node (lf 4093878299) (lf 1080990364875931676) (lf 4093878299) (lf 4093878299)) (node (lf 139101174472885) (lf 8191237149027105013768) (lf 139101174472885) (lf 139101174472885)) (lf 1080990369708572840) (lf 3473751)) (node (node (lf 1859747) (lf 1117024661869101120) (lf 1859747) (lf 1859747)) (node (lf 8412670170696942895236) (lf 8707556835206096961550) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 958547) (lf 878307490654584856)))) (node (node (node (node (lf 548871) (lf 1135014319085289502) (lf 548871) (lf 548871)) (node (lf 11342766217) (lf 693629112828510216) (lf 11342766217) (lf 11342766217)) (node (lf 1477224663142137864) (lf 882783600880680974) (lf 1477224663142137864) (lf 1477224663142137864)) (lf 8121131093)) (node (node (lf 95118293082253) (lf 1144040762276560998) (lf 95118293082253) (lf 95118293082253)) (node (lf 106114751766673) (lf 135800424103968) (lf 106114751766673) (lf 106114751766673)) (node (lf 14430150809) (lf 1071944680835235872) (lf 14430150809) (lf 14430150809)) (lf 140204578824383)) (node (node (lf 14429642887) (lf 6641539521041959993372) (lf 14429642887) (lf 14429642887)) (node (lf 9150449853405299277976) (lf 76974940848136) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 15504023779) (lf 1062971565098647632) (lf 15504023779) (lf 15504023779)) (lf 3391797)) (node (node (lf 52228882882575) (lf 9297996769550045495326) (lf 52228882882575) (lf 52228882882575)) (node (lf 12953575599) (lf 7305550241306580729868) (lf 12953575599) (lf 12953575599)) (lf 59930565189677) (lf 3195245))) (node (node (node (lf 4630618117) (lf 954870335063883822) (lf 4630618117) (lf 4630618117)) (node (lf 59927477723149) (lf 1062947927477813256) (lf 59927477723149) (lf 59927477723149)) (node (lf 1925325) (lf 96767358402586) (lf 1925325) (lf 1925325)) (lf 991351)) (node (node (lf 783713206245908614) (lf 1116978479159509020) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 417811) (lf 14899142750) (lf 417811) (lf 417811)) (node (lf 745499) (lf 13153992772) (lf 745499) (lf 745499)) (lf 8658067521)) (node (node (lf 12416458905) (lf 8412490002516081475612) (lf 12416458905) (lf 12416458905)) (node (lf 35738222026805) (lf 7305604282303086018568) (lf 35738222026805) (lf 35738222026805)) (lf 61029808365639) (lf 3350935)) (node (node (lf 122608365592719) (lf 9371909854331165917228) (lf 122608365592719) (lf 122608365592719)) (node (lf 106115691421857) (lf 720652914783420428) (lf 106115691421857) (lf 106115691421857)) (lf 9298226494919463764140) (lf 3473785))) (node (node (node (lf 13355786375) (lf 878307492936286266) (lf 13355786375) (lf 13355786375)) (node (lf 61026049777679) (lf 999897532962947084) (lf 61026049777679) (lf 61026049777679)) (node (lf 14966972559) (lf 1062934181703188506) (lf 14966972559) (lf 14966972559)) (lf 8523849851)) (node (node (lf 792713258540826760) (lf 1116994971833925690) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 93696104730989123072213014) (lf 999895880608145456) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1024029) (lf 14899216478) (lf 1024029) (lf 1024029)) (lf 3260685)) (node (node (lf 120407194837147) (lf 1080966175619760156) (lf 120407194837147) (lf 120407194837147)) (node (lf 95509714830349899516968988) (lf 130851011411976) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 16175128745) (lf 3195211)) (node (node (lf 88521223381137) (lf 1135039059573309492) (lf 88521223381137) (lf 88521223381137)) (node (lf 1630403) (lf 8781541968785162420236) (lf 1630403) (lf 1630403)) (lf 9372026984762366017742) (lf 109964250185800))) (node (node (node (lf 110511187435657) (lf 1117002671837872200) (lf 110511187435657) (lf 110511187435657)) (node (lf 131403384938639) (lf 792718200235491354) (lf 131403384938639) (lf 131403384938639)) (node (lf 16443416773) (lf 8191147090228696973344) (lf 16443416773) (lf 16443416773)) (lf 8389615725)) (node (node (lf 810733705035399300) (lf 8486204919017992585240) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 4362543145) (lf 122057803939920) (lf 4362543145) (lf 4362543145)) (node (lf 1144036915530023070) (lf 891820483728162884) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3195163)) (node (node (lf 4093878285) (lf 1135039057962696732) (lf 4093878285) (lf 4093878285)) (node (lf 103915996946589) (lf 891787498379329544) (lf 103915996946589) (lf 103915996946589)) (lf 1925227) (lf 3277149)) (node (node (lf 6912598055) (lf 9371909869724328706120) (lf 6912598055) (lf 6912598055)) (node (lf 12027736550504451858498) (lf 720654011073822734) (lf 12027736550504451858498) (lf 12027736550504451858498)) (lf 1007667) (lf 1144021517937393688)))) (node (node (node (node (lf 1204357) (lf 963877533915988008) (lf 1204357) (lf 1204357)) (node (lf 828759099802173576) (lf 12013600776) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1646791) (lf 891790800135438350) (lf 1646791) (lf 1646791)) (lf 7852564565)) (node (node (lf 918820095555379332) (lf 139654084452478) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 132504104607913) (lf 12616958003) (lf 132504104607913) (lf 132504104607913)) (node (lf 16711852233) (lf 11811815472) (lf 16711852233) (lf 16711852233)) (lf 1148555360443678910)) (node (node (lf 31338296188937) (lf 9150296715071022415900) (lf 31338296188937) (lf 31338296188937)) (node (lf 11585104751533025091634) (lf 8190984947447971807240) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 59930162520133) (lf 129750962896976) (lf 59930162520133) (lf 59930162520133)) (lf 3408183)) (node (node (lf 105014166282395) (lf 8486313014205142695976) (lf 105014166282395) (lf 105014166282395)) (node (lf 12819325087) (lf 84671790792716) (lf 12819325087) (lf 12819325087)) (lf 1639378441399517228) (lf 3285391))) (node (node (node (lf 1155205) (lf 1135014320159031342) (lf 1155205) (lf 1155205)) (node (lf 15906250925) (lf 135798813884424) (lf 15906250925) (lf 15906250925)) (node (lf 1794243) (lf 129752707727386) (lf 1794243) (lf 1794243)) (lf 2040055)) (node (node (lf 927837191354310790) (lf 131951999713310) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 1466515) (lf 15838666860) (lf 1466515) (lf 1466515)) (node (lf 14967070931) (lf 13154385988) (lf 14967070931) (lf 14967070931)) (lf 3227907)) (node (node (lf 1515673) (lf 7379481341585722294300) (lf 1515673) (lf 1515673)) (node (lf 68723570860085) (lf 87970057289736) (lf 68723570860085) (lf 68723570860085)) (lf 16040911075) (lf 3227973)) (node (node (lf 1318945) (lf 8486313017503677579310) (lf 1318945) (lf 1318945)) (node (lf 106115557105825) (lf 108861046964236) (lf 106115557105825) (lf 106115557105825)) (lf 69826438324271) (lf 3219847))) (node (node (node (lf 13355901063) (lf 1144021520219095098) (lf 13355901063) (lf 13355901063)) (node (lf 11879702671) (lf 1112477078420455438) (lf 11879702671) (lf 11879702671)) (node (lf 5839167571) (lf 1071941382300352538) (lf 5839167571) (lf 5839167571)) (lf 8523833403)) (node (node (lf 1204243) (lf 1035937875122503752) (lf 1204243) (lf 1204243)) (node (lf 1564851) (lf 103359462211635) (lf 1564851) (lf 1564851)) (node (lf 8523604055) (lf 882802289357127728) (lf 8523604055) (lf 8523604055)) (lf 3211535)) (node (node (lf 981871590655615122) (lf 8486403079600620503068) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 139101174472891) (lf 792708306576998408) (lf 139101174472891) (lf 139101174472891)) (lf 16175112361) (lf 3178833)) (node (node (lf 7084274890716363292816) (lf 9371846811632964010042) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 55531042054213) (lf 1071933684510752780) (lf 55531042054213) (lf 55531042054213)) (lf 9372026984762097385646) (lf 126456924602470))) (node (node (node (lf 7379454313395251101828) (lf 1117009268907638868) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 26941189365801) (lf 135800021450778) (lf 26941189365801) (lf 26941189365801)) (node (lf 1761367) (lf 8707709967489032486944) (lf 1761367) (lf 1761367)) (lf 8389500989)) (node (node (lf 954862087519223940) (lf 9150296712871999160344) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 8120639529) (lf 135805524607056) (lf 8120639529) (lf 8120639529)) (node (lf 1056863) (lf 1071964470836330564) (lf 1056863) (lf 1056863)) (lf 3359011)) (node (node (lf 10537361549) (lf 9372080982320913285148) (lf 10537361549) (lf 10537361549)) (node (lf 7084401006900703232156) (lf 891787501600555016) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 7449960547) (lf 3375461)) (node (node (lf 11745419427) (lf 1144046260170244168) (lf 11745419427) (lf 11745419427)) (node (lf 8486466157489772093634) (lf 103363622961166) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 2056437) (lf 1026927927893983260)))) (node (node (node (node (lf 1335431) (lf 1144021519011135528) (lf 1335431) (lf 1335431)) (node (lf 128654538801314) (lf 891811141637423112) (lf 128654538801314) (lf 128654538801314)) (node (lf 13490495625) (lf 78073916162062) (lf 13490495625) (lf 13490495625)) (lf 16712114389)) (node (node (lf 1171471) (lf 131951597060120) (lf 1171471) (lf 1171471)) (node (lf 8855234388183685070992) (lf 13154312260) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 117661972889752) (lf 11812208688) (lf 117661972889752) (lf 117661972889752)) (lf 70927023841401)) (node (node (lf 1261038683667218440) (lf 6420223628153316507676) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 105016045559963) (lf 78074452492296) (lf 105016045559963) (lf 105016045559963)) (node (lf 15369789637) (lf 1071978765695696990) (lf 15369789637) (lf 15369789637)) (lf 3359035)) (node (node (lf 105014166282383) (lf 9297996775047603634216) (lf 105014166282383) (lf 105014166282383)) (node (lf 17114325151) (lf 8191048000041778364428) (lf 17114325151) (lf 17114325151)) (lf 132507057823917) (lf 3391859))) (node (node (node (lf 1006706695) (lf 900827139937992756) (lf 1006706695) (lf 1006706695)) (node (lf 130304812916909) (lf 9395658764) (lf 130304812916909) (lf 130304812916909)) (node (lf 15906480325) (lf 7231970438291049119770) (lf 15906480325) (lf 15906480325)) (lf 2039929)) (node (node (lf 88520417992841) (lf 131952670801960) (lf 88520417992841) (lf 88520417992841)) (node (lf 11363716799950966136882) (lf 15972884590) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 16846119067) (lf 130855172161606) (lf 16846119067) (lf 16846119067)) (lf 3383707)) (node (node (lf 1269787) (lf 6862999529118679597084) (lf 1269787) (lf 1269787)) (node (lf 35738221977645) (lf 720650715760164872) (lf 35738221977645) (lf 35738221977645)) (lf 15503777959) (lf 3162439)) (node (node (lf 4362346527) (lf 7896044232040197341236) (lf 4362346527) (lf 4362346527)) (node (lf 869299194305052832) (lf 130851279847436) (lf 869299194305052832) (lf 869299194305052832)) (lf 1648386740300103726) (lf 3441023))) (node (node (node (lf 40134926082057) (lf 1026927930309902400) (lf 40134926082057) (lf 40134926082057)) (node (lf 105015240155279) (lf 78073312182286) (lf 105015240155279) (lf 105015240155279)) (node (lf 14430134419) (lf 108862389141536) (lf 14430134419) (lf 14430134419)) (lf 16980598971)) (node (node (lf 1269907) (lf 1135023663994601556) (lf 1269907) (lf 1269907)) (node (lf 1564823) (lf 1071964475467087940) (lf 1564823) (lf 1564823)) (node (lf 12913288357382577635358) (lf 891809491833110576) (lf 12913288357382577635358) (lf 12913288357382577635358)) (lf 3326223)) (node (node (lf 1286173) (lf 9371909845535072895004) (lf 1286173) (lf 1286173)) (node (lf 139100906021037) (lf 7231970428395444469768) (lf 139100906021037) (lf 139100906021037)) (lf 16174882985) (lf 3342673)) (node (node (lf 864779649745617040) (lf 9150620990736868098106) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 125908377247941) (lf 1071933685718958092) (lf 125908377247941) (lf 125908377247941)) (lf 16175194289) (lf 139651064135806))) (node (node (node (lf 106507) (lf 1135024766928781398) (lf 106507) (lf 106507)) (node (lf 1369129474381414440) (lf 12013797408) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 14430134471) (lf 999887084515360800) (lf 14430134471) (lf 14430134471)) (lf 1139548161054703804)) (node (node (lf 1677910023) (lf 9297969744653746339864) (lf 1677910023) (lf 1677910023)) (node (lf 12416622745) (lf 12013535312) (lf 12416622745) (lf 12416622745)) (node (lf 8657821729) (lf 8781713136357328388164) (lf 8657821729) (lf 8657821729)) (lf 3408169)) (node (node (lf 12684894365) (lf 6862999530218191224862) (lf 12684894365) (lf 12684894365)) (node (lf 4362592315) (lf 74775381278728) (lf 4362592315) (lf 4362592315)) (lf 15906726115) (lf 3539301)) (node (node (lf 15503515783) (lf 9298276031209849946212) (lf 15503515783) (lf 15503515783)) (node (lf 8486466157489704943750) (lf 122055320911886) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 2023651) (lf 1144021518205829148))))) (node (node (node (node (node (lf 155653) (lf 1035935127282958366) (lf 155653) (lf 155653)) (node (lf 1333096279248805926) (lf 806221308240166920) (lf 1333096279248805926) (lf 1333096279248805926)) (node (lf 44535120437257) (lf 8781442890692871716878) (lf 44535120437257) (lf 44535120437257)) (lf 2007157)) (node (node (lf 1206988890263601156) (lf 1144039662764933220) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 132504104607919) (lf 891800691847618592) (lf 132504104607919) (lf 132504104607919)) (node (lf 9076798001593970114710) (lf 8781650066171335786528) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 70927023726687)) (node (node (lf 14429642899) (lf 9150620972045170425880) (lf 14429642899) (lf 14429642899)) (node (lf 12416524441) (lf 135804585246814) (lf 12416524441) (lf 12416524441)) (node (lf 6913040483) (lf 1071965570347958342) (lf 6913040483) (lf 6913040483)) (lf 3309873)) (node (node (lf 18144022454287) (lf 8412553054010376405022) (lf 18144022454287) (lf 18144022454287)) (node (lf 4228243487) (lf 1062924287440945160) (lf 4228243487) (lf 4228243487)) (lf 1925347) (lf 3539303))) (node (node (node (lf 873787397950718084) (lf 1026927928967725100) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 33538393350157) (lf 74774777298952) (lf 33538393350157) (lf 33538393350157)) (node (lf 1695949) (lf 7231844337501482516506) (lf 1695949) (lf 1695949)) (lf 16443547861)) (node (node (lf 87420906365063) (lf 954848892573876252) (lf 87420906365063) (lf 87420906365063)) (node (lf 434227) (lf 974928) (lf 434227) (lf 434227)) (node (lf 778331) (lf 130854501072956) (lf 778331) (lf 778331)) (lf 8658083905)) (node (node (lf 1253527) (lf 9297915703657241051164) (lf 1253527) (lf 1253527)) (node (lf 16845856923) (lf 84671522357256) (lf 16845856923) (lf 16845856923)) (lf 134706081079493) (lf 3178813)) (node (node (lf 122606218076303) (lf 1080973873275011116) (lf 122606218076303) (lf 122606218076303)) (node (lf 70922862567457) (lf 8191075021639542636556) (lf 70922862567457) (lf 70922862567457)) (lf 9298240007368016167084) (lf 3408249))) (node (node (node (lf 9597689991) (lf 1116999922052169780) (lf 9597689991) (lf 9597689991)) (node (lf 26941189316623) (lf 1112497969007476748) (lf 26941189316623) (lf 26941189316623)) (node (lf 16040714439) (lf 891797393983979546) (lf 16040714439) (lf 16040714439)) (lf 16712114361)) (node (node (lf 97317584773261) (lf 1135001673762045996) (lf 97317584773261) (lf 97317584773261)) (node (lf 1098981675520925874) (lf 96762392371248) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 6107602973) (lf 1048656) (lf 6107602973) (lf 6107602973)) (lf 3178765)) (node (node (lf 85232590957989897477251082) (lf 7379535384781250838556) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 95507501207548606221221916) (lf 9127460872) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 15504023721) (lf 3457353)) (node (node (lf 88521357598865) (lf 9150611980239078457396) (lf 88521357598865) (lf 88521357598865)) (node (lf 680003) (lf 891789697402585100) (lf 680003) (lf 680003)) (lf 140203907735759) (lf 107214464483380))) (node (node (node (lf 84122371432583) (lf 1144021520621748288) (lf 84122371432583) (lf 84122371432583)) (node (lf 12819226767) (lf 720660606197432346) (lf 12819226767) (lf 12819226767)) (node (lf 14295916741) (lf 10738466848) (lf 14295916741) (lf 14295916741)) (lf 16846119099)) (node (node (lf 12147957893) (lf 6420169582758764707864) (lf 12147957893) (lf 12147957893)) (node (lf 3825639465) (lf 135802974240838) (lf 3825639465) (lf 3825639465)) (node (lf 1144036915530088654) (lf 1062946277673500720) (lf 1144036915530088654) (lf 1144036915530088654)) (lf 3490073)) (node (node (lf 33537319477261) (lf 9150620974244193681436) (lf 33537319477261) (lf 33537319477261)) (node (lf 106115557073053) (lf 8707745983091911983112) (lf 106115557073053) (lf 106115557073053)) (lf 1117019166727536808) (lf 3490135)) (node (node (lf 2751782947) (lf 1135039060378615872) (lf 2751782947) (lf 2751782947)) (node (lf 8412670172895966150788) (lf 87970459942926) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 958515) (lf 131954482806808)))) (node (node (node (node (lf 548883) (lf 1144021518340046878) (lf 548883) (lf 548883)) (node (lf 12416589993) (lf 806229004821676040) (lf 12416589993) (lf 12416589993)) (node (lf 13490512069) (lf 891790796914212878) (lf 13490512069) (lf 13490512069)) (lf 8121131061)) (node (node (lf 112711552868493) (lf 136355549569144) (lf 112711552868493) (lf 112711552868493)) (node (lf 132504104607917) (lf 87969520574496) (lf 132504104607917) (lf 132504104607917)) (node (lf 16711868617) (lf 103365904662576) (lf 16711868617) (lf 16711868617)) (lf 140204578693311)) (node (node (lf 7895918115861830975622) (lf 6862900449926877265948) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1531963) (lf 7231754255613330292744) (lf 1531963) (lf 1531963)) (node (lf 15504007331) (lf 1071978764487606352) (lf 15504007331) (lf 15504007331)) (lf 3473717)) (node (node (lf 86441664369572614550798358) (lf 9371846796239801221150) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12953575583) (lf 639588118269378572) (lf 12953575583) (lf 12953575583)) (lf 68726792429613) (lf 3309933))) (node (node (node (lf 9463472261) (lf 1026927929101942830) (lf 9463472261) (lf 9463472261)) (node (lf 1351139265865973805) (lf 1112518859460280328) (lf 1351139265865973805) (lf 1351139265865973805)) (node (lf 1695939) (lf 107762474844186) (lf 1695939) (lf 1695939)) (lf 1040503)) (node (node (lf 927828394321764486) (lf 1134992877669023772) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 1482931) (lf 16577708126) (lf 1482931) (lf 1482931)) (node (lf 8255168603) (lf 122058944790596) (lf 8255168603) (lf 8255168603)) (lf 8658034753)) (node (node (lf 1319065) (lf 1080958479038251036) (lf 1319065) (lf 1319065)) (node (lf 35738222026797) (lf 693629114774667272) (lf 35738222026797) (lf 35738222026797)) (lf 61029808136231) (lf 3547567)) (node (node (lf 7010483411371519295630) (lf 1117024660526923820) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 106115691323553) (lf 96766418878476) (lf 106115691323553) (lf 106115691323553)) (lf 9298240007367613317292) (lf 3506553))) (node (node (node (lf 10134610055) (lf 900827140340645946) (lf 10134610055) (lf 10134610055)) (node (lf 61027123585039) (lf 999876091076919308) (lf 61027123585039) (lf 61027123585039)) (node (lf 16040714383) (lf 1071941381092147226) (lf 16040714383) (lf 16040714383)) (lf 8389615707)) (node (node (lf 792721505079378060) (lf 1135009370343440442) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 1564857) (lf 1062946276330856496) (lf 1564857) (lf 1564857)) (node (lf 1567320846086340636) (lf 130857722298476) (lf 1567320846086340636) (lf 1567320846086340636)) (lf 3293453)) (node (node (lf 120409073885339) (lf 9150422815860589019164) (lf 120409073885339) (lf 120409073885339)) (node (lf 106115557187765) (lf 9127854088) (lf 106115557187765) (lf 106115557187765)) (lf 16711999657) (lf 3244363)) (node (node (lf 106113677893785) (lf 9298276004821570879540) (lf 106113677893785) (lf 106113677893785)) (node (lf 1728707) (lf 891789700623810572) (lf 1728707) (lf 1728707)) (lf 9372026984762366017710) (lf 116561319952468))) (node (node (node (lf 110512261177481) (lf 1135017070347386952) (lf 110512261177481) (lf 110512261177481)) (node (lf 131404458745999) (lf 846761396367941658) (lf 131404458745999) (lf 131404458745999)) (node (lf 1745093) (lf 8707655924293503942688) (lf 1745093) (lf 1745093)) (lf 8658067565)) (node (node (lf 954848893111255172) (lf 1080949682676662296) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 4362543129) (lf 129749620490291) (lf 4362543129) (lf 4362543129)) (node (lf 1144036915261587614) (lf 891820486949388356) (lf 1144036915261587614) (lf 1144036915261587614)) (lf 3277083)) (node (node (lf 10805813403) (lf 1144046257217454108) (lf 10805813403) (lf 10805813403)) (node (lf 139100905971885) (lf 8191246156226359771144) (lf 139100905971885) (lf 139100905971885)) (lf 7449976939) (lf 3162463)) (node (node (lf 11745435815) (lf 9371972920119112007752) (lf 11745435815) (lf 11745435815)) (node (lf 12027664485213765386246) (lf 8707583856803861233678) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 811059) (lf 878307490923020316)))) (node (node (node (node (lf 1335429) (lf 1026927928699289640) (lf 1335429) (lf 1335429)) (node (lf 12550791341) (lf 16577003528) (lf 12550791341) (lf 12550791341)) (node (lf 13490512009) (lf 999877188910710798) (lf 13490512009) (lf 13490512009)) (lf 7852564533)) (node (node (lf 918828891648401540) (lf 1135043458626453624) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 132504104607889) (lf 12617441340) (lf 132504104607889) (lf 132504104607889)) (node (lf 14295834777) (lf 122057602613296) (lf 14295834777) (lf 14295834777)) (lf 1148555360443547838)) (node (node (lf 10330428900450345598984) (lf 9297870667660967264284) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 94905178124558541550665754) (lf 8707493781512778776584) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 64328745918533) (lf 130850474541136) (lf 64328745918533) (lf 64328745918533)) (lf 3424567)) (node (node (lf 122606352326811) (lf 8412553059507934543912) (lf 122606352326811) (lf 122606352326811)) (node (lf 17114325179) (lf 6936669403027247153164) (lf 17114325179) (lf 17114325179)) (lf 13429788191944845590572) (lf 3309935))) (node (node (node (lf 13221601413) (lf 1144021519413788718) (lf 13221601413) (lf 13221601413)) (node (lf 12684992653) (lf 1112467182681440268) (lf 12684992653) (lf 12684992653)) (node (lf 1925315) (lf 10335813658) (lf 1925315) (lf 1925315)) (lf 2089207)) (node (node (lf 79724190736521) (lf 1116979578671136798) (lf 79724190736521) (lf 79724190736521)) (node (lf 1482805) (lf 16577822828) (lf 1482805) (lf 1482805)) (node (lf 16846151899) (lf 13288210502) (lf 16846151899) (lf 16846151899)) (lf 3252619)) (node (node (lf 10805780617) (lf 8486285986010308657180) (lf 10805780617) (lf 10805780617)) (node (lf 33539064438813) (lf 720650712538939400) (lf 33539064438813) (lf 33539064438813)) (lf 15504007367) (lf 3260741)) (node (node (lf 18144022470681) (lf 9150395804158429397038) (lf 18144022470681) (lf 18144022470681)) (node (lf 106115288670369) (lf 9395896332) (lf 106115288670369) (lf 106115288670369)) (lf 69826438291503) (lf 3416479))) (node (node (node (lf 13356032135) (lf 900827140743299136) (lf 13356032135) (lf 13356032135)) (node (lf 16040468655) (lf 9529876494) (lf 16040468655) (lf 16040468655)) (node (lf 6107603027) (lf 96767761055776) (lf 6107603027) (lf 6107603027)) (lf 17114833147)) (node (node (lf 1812127763) (lf 131954818285640) (lf 1812127763) (lf 1812127763)) (node (lf 1466535) (lf 999902477677985843) (lf 1466535) (lf 1466535)) (node (lf 6376054815) (lf 8707746005082144538672) (lf 6376054815) (lf 6376054815)) (lf 3244303)) (node (node (lf 981886983952629915) (lf 9298059818845317169180) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 103916399665325) (lf 8191147077034557440008) (lf 103916399665325) (lf 103916399665325)) (lf 16711983273) (lf 3211601)) (node (node (lf 725166411895472272) (lf 9150548933142830039098) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 11953868501719538221060) (lf 76974404534284) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 9372022478413690945710) (lf 16107724944))) (node (node (node (lf 7379454317793297612932) (lf 1135023667417153620) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 35737416622121) (lf 1112511164086730778) (lf 35737416622121) (lf 35737416622121)) (node (lf 12618104422856248672278) (lf 882793493264105504) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 139105067180221)) (node (node (lf 954862087519273092) (lf 1080958478769815576) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 8120639513) (lf 130853897093200) (lf 8120639513) (lf 8120639513)) (node (lf 778273) (lf 107760730112068) (lf 778273) (lf 778273)) (lf 3391779)) (node (node (lf 12684861595) (lf 6862945487022662680606) (lf 12684861595) (lf 12684861595)) (node (lf 9298023808194401697948) (lf 999873890375827464) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 8255299691) (lf 3391845)) (node (node (lf 15503515811) (lf 9372081006510169096264) (lf 15503515811) (lf 15503515811)) (node (lf 7896134315035445444742) (lf 107761669537806) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 2007267) (lf 1035935127148740636)))) (node (node (node (node (lf 1597575) (lf 878300894926897196) (lf 1597575) (lf 1597575)) (node (lf 128655344124076) (lf 891787500996575240) (lf 128655344124076) (lf 128655344124076)) (node (lf 13490495625) (lf 1062927585975828494) (lf 13490495625) (lf 13490495625)) (lf 16712114357)) (node (node (lf 1215988393071165446) (lf 711654512695427100) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 8855301943827497320592) (lf 13288128563) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 136353804877976) (lf 107764756545596) (lf 136353804877976) (lf 136353804877976)) (lf 8658083965)) (node (node (lf 10330428900450345598984) (lf 6641584557038233780252) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 12685107355) (lf 7231763262812585050120) (lf 12685107355) (lf 12685107355)) (lf 130307497681093) (lf 3391803)) (node (node (lf 122606352326799) (lf 9371846801737359360040) (lf 122606352326799) (lf 122606352326799)) (node (lf 9371810785588751483038) (lf 87970325725196) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 139104396091565) (lf 3473779))) (node (node (node (lf 4764803079) (lf 954870335466537012) (lf 4764803079) (lf 4764803079)) (node (lf 130304007577741) (lf 12013633548) (lf 130304007577741) (lf 130304007577741)) (node (lf 13758931085) (lf 8707709964190497603610) (lf 13758931085) (lf 13758931085)) (lf 13872528070710259515448)) (node (node (lf 97316511015049) (lf 783720902826508332) (lf 97316511015049) (lf 97316511015049)) (node (lf 1387172460663054386) (lf 1048627) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 1126021967331868826) (lf 13288603718) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3178761)) (node (node (lf 32437673631771) (lf 8412526031313100505116) (lf 32437673631771) (lf 32437673631771)) (node (lf 35738221977629) (lf 96766150443016) (lf 35738221977629) (lf 35738221977629)) (lf 131407143526599) (lf 3211591)) (node (node (lf 2214830105) (lf 8486340042399976734772) (lf 2214830105) (lf 2214830105)) (node (lf 869299194036617376) (lf 9396289548) (lf 869299194036617376) (lf 869299194036617376)) (lf 1648386740300070958) (lf 107212585435160))) (node (node (node (lf 9740205143286557491204) (lf 1035935129564659776) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 131404458762415) (lf 135799216144398) (lf 131404458762415) (lf 131404458762415)) (node (lf 8043744303020015894674) (lf 10738073632) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 17114816747)) (node (node (lf 1728659) (lf 1144031962760986710) (lf 1728659) (lf 1728659)) (node (lf 2023615) (lf 1112519962998456388) (lf 2023615) (lf 2023615)) (node (lf 140202699612319) (lf 999895880608383024) (lf 140202699612319) (lf 140202699612319)) (lf 3358995)) (node (node (lf 18143888236557) (lf 8486529180390187106332) (lf 18143888236557) (lf 18143888236557)) (node (lf 139100906021021) (lf 7305757404690416893960) (lf 139100906021021) (lf 139100906021021)) (lf 16711753897) (lf 3359063)) (node (node (lf 864779649611399312) (lf 9298194943326812946490) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 8412670172896167502018) (lf 5903651735997144842254) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 16175177905) (lf 878294296514854936))) (node (node (node (lf 122891) (lf 1144031966183538774) (lf 122891) (lf 122891)) (node (lf 106114751783085) (lf 10738393120) (lf 106114751783085) (lf 106114751783085)) (node (lf 14967038151) (lf 1062937480238071840) (lf 14967038151) (lf 14967038151)) (lf 139105000128700)) (node (node (lf 5838675991) (lf 8486340027006813945880) (lf 5838675991) (lf 5838675991)) (node (lf 16711622837) (lf 16576938064) (lf 16711622837) (lf 16711622837)) (node (lf 1056849) (lf 1062957272789778500) (lf 1056849) (lf 1056849)) (lf 3457321)) (node (node (lf 103914654638221) (lf 8486313008707584557086) (lf 103914654638221) (lf 103914654638221)) (node (lf 8523358271) (lf 8707863076682223829000) (lf 8523358271) (lf 8523358271)) (lf 1941739) (lf 3359079)) (node (node (lf 8486285992611741450374) (lf 1144046262183510118) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1646665) (lf 129751902421006) (lf 1646665) (lf 1646665)) (lf 2056419) (lf 878294296917508126))))) (node (node (node (node (node (lf 90119) (lf 131954482855966) (lf 90119) (lf 90119)) (node (lf 1333096278779019272) (lf 806222407751811080) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 1477220814650114056) (lf 882783597659455502) (lf 1477220814650114056) (lf 1477220814650114056)) (lf 8389599349)) (node (node (lf 1206988891270258698) (lf 1117019164512288870) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 132503030849681) (lf 87966299349024) (lf 132503030849681) (lf 132503030849681)) (node (lf 14430150857) (lf 999887086797176864) (lf 14430150857) (lf 14430150857)) (lf 115457138711704186634616894)) (node (node (lf 10671546503) (lf 1135039057694261272) (lf 10671546503) (lf 10671546503)) (node (lf 16711622825) (lf 1112519965682810988) (lf 16711622825) (lf 16711622825)) (node (lf 7181475939) (lf 108860241739846) (lf 7181475939) (lf 7181475939)) (lf 3326257)) (node (node (lf 52229017165839) (lf 8486340030305348829214) (lf 52229017165839) (lf 52229017165839)) (node (lf 8523341855) (lf 1071931486695702536) (lf 8523341855) (lf 8523341855)) (lf 2056427) (lf 3359083))) (node (node (node (lf 872488965) (lf 1135014320024813612) (lf 872488965) (lf 872488965)) (node (lf 59927477755949) (lf 135798813491208) (lf 59927477755949) (lf 59927477755949)) (node (lf 1679555) (lf 720660608143589402) (lf 1679555) (lf 1679555)) (lf 16443547829)) (node (node (lf 96217938927759) (lf 1026906486611935260) (lf 96217938927759) (lf 96217938927759)) (node (lf 483379) (lf 2023504) (lf 483379) (lf 483379)) (node (lf 745555) (lf 12617515068) (lf 745555) (lf 745555)) (lf 8658067577)) (node (node (lf 10805780631) (lf 7379472334386467536924) (lf 10805780631) (lf 10805780631)) (node (lf 9224227824150620029082) (lf 6493947543058389352456) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 1099008066820260036) (lf 3277117)) (node (node (lf 122608365592731) (lf 9371846803936382615596) (lf 122608365592731) (lf 122608365592731)) (node (lf 70922862469153) (lf 8707583855704349605900) (lf 70922862469153) (lf 70922862469153)) (lf 8855504637150434525356) (lf 3424633))) (node (node (node (lf 10134560903) (lf 1135014320561684532) (lf 10134560903) (lf 10134560903)) (node (lf 34637904994319) (lf 98415686582284) (lf 34637904994319) (lf 34637904994319)) (node (lf 13893165199) (lf 8191246166121964421146) (lf 13893165199) (lf 13893165199)) (lf 2039993)) (node (node (lf 97317584773257) (lf 131953073455150) (lf 97317584773257) (lf 97317584773257)) (node (lf 466967) (lf 96765009854512) (lf 466967) (lf 466967)) (node (lf 1024085) (lf 129757271130206) (lf 1024085) (lf 1024085)) (lf 3195149)) (node (node (lf 85232590957988797898440714) (lf 7822257242551085383708) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 95509714830349899919622172) (lf 122054918258696) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 16712081639) (lf 3539273)) (node (node (lf 106113677910169) (lf 9298185932829023305780) (lf 106113677910169) (lf 106113677910169)) (node (lf 811075) (lf 8191246158425383026700) (lf 811075) (lf 811075)) (lf 140203907735727) (lf 107214867136570))) (node (node (node (lf 110511187370119) (lf 1035937878545055816) (lf 110511187370119) (lf 110511187370119)) (node (lf 16040583343) (lf 10335182874) (lf 16040583343) (lf 16040583343)) (node (lf 1745107) (lf 7305703374689027883040) (lf 1745107) (lf 1745107)) (lf 9372081034554964132026)) (node (node (lf 14295670937) (lf 6641530511643681980440) (lf 14295670937) (lf 14295670937)) (node (lf 3825639449) (lf 999907975236206643) (lf 3825639449) (lf 3825639449)) (node (lf 1004422578034032798) (lf 882808889648119868) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3522841)) (node (node (lf 2214830093) (lf 9298194926834138529820) (lf 2214830093) (lf 2214830093)) (node (lf 139101174472877) (lf 8781532959386884407304) (lf 139101174472877) (lf 139101174472877)) (lf 1117024664419893416) (lf 3539287)) (node (node (lf 3154452519) (lf 1144046259633373248) (lf 3154452519) (lf 3154452519)) (node (lf 1630279) (lf 6936696425724523053070) (lf 1630279) (lf 1630279)) (lf 1007735) (lf 1116999920173121560)))) (node (node (node (node (lf 77978150488493595035746308) (lf 878307491728326696) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11879653513) (lf 720650710592782344) (lf 11879653513) (lf 11879653513)) (node (lf 13490512069) (lf 8707754993589701623822) (lf 13490512069) (lf 13490512069)) (lf 8389566565)) (node (node (lf 112711552966797) (lf 138554572243011) (lf 112711552966797) (lf 112711552966797)) (node (lf 132503030833297) (lf 11811577904) (lf 132503030833297) (lf 132503030833297)) (node (lf 14430052505) (lf 107763951239216) (lf 14430052505) (lf 14430052505)) (lf 140203773386943)) (node (node (lf 1253401) (lf 7895918118056491204636) (lf 1253401) (lf 1253401)) (node (lf 67624059232283) (lf 7305541231908302716936) (lf 67624059232283) (lf 67624059232283)) (node (lf 8634112179769926238370) (lf 122054381387856) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3506485)) (node (node (lf 88521357615255) (lf 9298275992726942973982) (lf 88521357615255) (lf 88521357615255)) (node (lf 17114341567) (lf 639588121490604044) (lf 17114341567) (lf 17114341567)) (lf 1639378441399517284) (lf 3342701))) (node (node (node (lf 1122437) (lf 1035935128356700206) (lf 1122437) (lf 1122437)) (node (lf 12685025453) (lf 1071955126732570632) (lf 12685025453) (lf 12685025453)) (node (lf 1794255) (lf 10335420442) (lf 1794255) (lf 1794255)) (lf 974951)) (node (node (lf 927837190414786694) (lf 774706006990356510) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 1532083) (lf 15838576691) (lf 1532083) (lf 1532083)) (node (lf 6376087579) (lf 129755526299716) (lf 6376087579) (lf 6376087579)) (lf 3162371)) (node (node (lf 12416393353) (lf 9297933718055750565916) (lf 12416393353) (lf 12416393353)) (node (lf 33539064504365) (lf 8191047997842755108872) (lf 33539064504365) (lf 33539064504365)) (lf 13208400242012121219110) (lf 3178821)) (node (node (lf 8191210140627843104918) (lf 1135039059036438572) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115557171377) (lf 103363488743436) (lf 106115557171377) (lf 106115557171377)) (lf 1957999) (lf 3539321))) (node (node (node (lf 11208351879) (lf 1116999922454822970) (lf 11208351879) (lf 11208351879)) (node (lf 11879702695) (lf 1112511163147206668) (lf 11879702695) (lf 11879702695)) (node (lf 1071978770998018190) (lf 84670985928730) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 8389615675)) (node (node (lf 792721505079378056) (lf 131954281414720) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 1515687) (lf 1062946277069520944) (lf 1515687) (lf 1515687)) (node (lf 1826911) (lf 15838740588) (lf 1826911) (lf 1826911)) (lf 3326221)) (node (node (lf 120409073901723) (lf 1080969474154692636) (lf 120409073901723) (lf 120409073901723)) (node (lf 106115557187757) (lf 7231916385199915925512) (lf 106115557187757) (lf 106115557187757)) (lf 16712081637) (lf 3293515)) (node (node (lf 106113677893777) (lf 8412616119798322495546) (lf 106113677893777) (lf 106113677893777)) (node (lf 1859779) (lf 999876089399083020) (lf 1859779) (lf 1859779)) (lf 8855513644349823500462) (lf 117660831580246))) (node (node (node (lf 6198790635083801870468) (lf 1144024269602144328) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8781505959783715618958) (lf 891797393312735258) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 2007253) (lf 8781442900588476366880) (lf 2007253) (lf 2007253)) (lf 70926889492541)) (node (node (lf 954862087519273106) (lf 9150287705672744402968) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 8120705081) (lf 129754385449040) (lf 8120705081) (lf 8120705081)) (node (lf 9371950412022486253726) (lf 999906875724660804) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3440927)) (node (node (lf 88521223397517) (lf 9298275991627431346204) (lf 88521223397517) (lf 88521223397517)) (node (lf 139100905971869) (lf 8707754990291166740488) (lf 139100905971869) (lf 139100905971869)) (lf 7315742819) (lf 3318163)) (node (node (lf 11342766215) (lf 9371981927318366765128) (lf 11342766215) (lf 11342766215)) (node (lf 12027736542807803314182) (lf 8781370833098833657870) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 111830139851395718072385586) (lf 900827138327379996)))) (node (node (node (node (lf 1597573) (lf 1116999921246863400) (lf 1597573) (lf 1597573)) (node (lf 12550774947) (lf 1112496869227397128) (lf 12550774947) (lf 12550774947)) (node (lf 13490512009) (lf 1062927584633421838) (lf 13490512009) (lf 13490512009)) (lf 16980582645)) (node (node (lf 918828892453732493) (lf 1144050657881211000) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 7084346957107568115856) (lf 13153894451) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 16711852185) (lf 129754184122416) (lf 16711852185) (lf 16711852185)) (lf 1148553160883421374)) (node (node (lf 1261025489527685128) (lf 9371657643955939688476) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 11585104751532957909018) (lf 5682236760618164142088) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1603345246266892386) (lf 8781713150650979549278) (lf 1603345246266892386) (lf 1603345246266892386)) (lf 3473719)) (node (node (lf 88521357582479) (lf 8486340035802906968104) (lf 88521357582479) (lf 88521357582479)) (node (lf 12819226783) (lf 7305604284502109274124) (lf 12819226783) (lf 12819226783)) (lf 1639378441399468076) (lf 3482023))) (node (node (node (lf 1613957) (lf 878304193998700596) (lf 1613957) (lf 1613957)) (node (lf 15906349229) (lf 806232303625043980) (lf 15906349229) (lf 15906349229)) (node (lf 1925339) (lf 7231916395095520575514) (lf 1925339) (lf 1925339)) (lf 2023655)) (node (node (lf 88520417992845) (lf 1134993977180651550) (lf 88520417992845) (lf 88520417992845)) (node (lf 1387141674337476658) (lf 15972810803) (lf 1387141674337476658) (lf 1387141674337476658)) (node (lf 14967070875) (lf 122059079008326) (lf 14967070875) (lf 14967070875)) (lf 3326211)) (node (node (lf 12416458905) (lf 9150368772665060474908) (lf 12416458905) (lf 12416458905)) (node (lf 68723570860077) (lf 8707583853505326350344) (lf 68723570860077) (lf 68723570860077)) (lf 16040911047) (lf 3293509)) (node (node (lf 35736342749209) (lf 9150422825756193669166) (lf 35736342749209) (lf 35736342749209)) (node (lf 869299194305118384) (lf 122055186694156) (lf 869299194305118384) (lf 869299194305118384)) (lf 1648386740300103782) (lf 3359103))) (node (node (node (lf 7305658333200028598407) (lf 954870336271843392) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 97318524477583) (lf 12013649934) (lf 97318524477583) (lf 97318524477583)) (node (lf 14430150867) (lf 103364830920736) (lf 14430150867) (lf 14430150867)) (lf 16980599019)) (node (node (lf 10109185075051814371347) (lf 1135017066924834888) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 1466519) (lf 1071960073394044988) (lf 1466519) (lf 1466519)) (node (lf 8523603999) (lf 8781532981377116962864) (lf 8523603999) (lf 8523603999)) (lf 3260687)) (node (node (lf 981886983818403986) (lf 9371846795140289593372) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 139100906021045) (lf 8707655911099364409352) (lf 139100906021045) (lf 139100906021045)) (lf 16712081609) (lf 3244369)) (node (node (lf 864779649745649816) (lf 9150611983537613340730) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 11953940559313576148996) (lf 8707863078881247084556) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 16175194349) (lf 136352529252472))) (node (node (node (lf 7379454317793767399558) (lf 1144030866671910996) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1369121227842879528) (lf 84670985691162) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 12618104422856248573974) (lf 8781532972581023940640) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 139104664527037)) (node (node (lf 1237015) (lf 6862999526919656341528) (lf 1237015) (lf 1237015)) (node (lf 12953526453) (lf 135805658841168) (lf 12953526453) (lf 12953526453)) (node (lf 8657821777) (lf 8781650085962545086532) (lf 8657821777) (lf 8657821777)) (lf 3457315)) (node (node (lf 103914386186381) (lf 7895981169550786134046) (lf 103914386186381) (lf 103914386186381)) (node (lf 9298010295745849426076) (lf 1062924286098538504) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 13355992209000642732130) (lf 3424613)) (node (node (lf 11745419399) (lf 9150621006130030886998) (lf 11745419399) (lf 11745419399)) (node (lf 8486430125394151096454) (lf 108861181181966) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 2007251) (lf 1116999920441557020)))) (node (node (node (node (lf 1335443) (lf 878304193461829676) (lf 1335443) (lf 1335443)) (node (lf 128655344107682) (lf 1112497968739041288) (lf 128655344107682) (lf 128655344107682)) (node (lf 1646729) (lf 1071934785230585870) (lf 1646729) (lf 1646729)) (lf 16980549861)) (node (node (lf 1215997189164187654) (lf 774704907478728732) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 8855301943827497287824) (lf 13289021510) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 136353804779672) (lf 12617121852) (lf 136353804779672) (lf 136353804779672)) (lf 70927023841345)) (node (node (lf 1261038684137005064) (lf 6862945485923151052828) (lf 1261038684137005064) (lf 1261038684137005064)) (node (lf 16845873339) (lf 639585919246123016) (lf 16845873339) (lf 16845873339)) (lf 16443613413) (lf 3440955)) (node (node (lf 122608365609119) (lf 1080959579623637036) (lf 122608365609119) (lf 122608365609119)) (node (lf 1581121) (lf 6936696424625011425292) (lf 1581121) (lf 1581121)) (lf 132507057627309) (lf 3506547))) (node (node (node (lf 1543626759) (lf 1026927929504596020) (lf 1543626759) (lf 1543626759)) (node (lf 130304812884109) (lf 9396215820) (lf 130304812884109) (lf 130304812884109)) (node (lf 15906480269) (lf 882790194729222170) (lf 15906480269) (lf 15906480269)) (lf 1693419988264583224)) (node (node (lf 97317584773263) (lf 864785696119324716) (lf 97317584773263) (lf 97317584773263)) (node (lf 12685090997) (lf 1466496) (lf 12685090997) (lf 12685090997)) (node (lf 745557) (lf 14898937936) (lf 745557) (lf 745557)) (lf 3211529)) (node (node (lf 50029859676187) (lf 8486313007608072929308) (lf 50029859676187) (lf 50029859676187)) (node (lf 68723570810925) (lf 103363220307976) (lf 68723570810925) (lf 68723570810925)) (lf 131407143297191) (lf 3227975)) (node (node (lf 4362346521) (lf 9150422829054728552500) (lf 4362346521) (lf 4362346521)) (node (lf 869298094524989600) (lf 882782498147827724) (lf 869298094524989600) (lf 869298094524989600)) (lf 140203907735787) (lf 107212988088350))) (node (node (node (lf 9740205152082650513412) (lf 131954483134528) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 131403519221903) (lf 1112518859862933518) (lf 131403519221903) (lf 131403519221903)) (node (lf 1744981) (lf 122056528871456) (lf 1744981) (lf 1744981)) (lf 17114816731)) (node (node (lf 12147957907) (lf 138554572406908) (lf 12147957907) (lf 12147957907)) (node (lf 2023575) (lf 108857020432435) (lf 2023575) (lf 2023575)) (node (lf 140202699579599) (lf 1062946276331094064) (lf 140202699579599) (lf 140202699579599)) (lf 3375385)) (node (node (lf 2214830107) (lf 9150611967044938924060) (lf 2214830107) (lf 2214830107)) (node (lf 106115557138605) (lf 8191201120230085984264) (lf 106115557138605) (lf 106115557138605)) (lf 1117024664420122824) (lf 3408215)) (node (node (lf 1306097771362959395) (lf 1135039059975962682) (lf 1306097771362959395) (lf 1306097771362959395)) (node (lf 7822338331541218279556) (lf 84671925010446) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 132507124990128) (lf 878296495538143256))) (node (node (node (lf 221195) (lf 131956697751652) (lf 221195) (lf 221195)) (node (lf 106114751783081) (lf 16577200160) (lf 106114751783081) (lf 106114751783081)) (node (lf 14967038103) (lf 1071944679627030560) (lf 14967038103) (lf 14967038103)) (lf 139105000063164)) (node (node (lf 5838725143) (lf 9150422813661565763608) (lf 5838725143) (lf 5838725143)) (node (lf 12953526441) (lf 1062971565098647603) (lf 12953526441) (lf 12953526441)) (node (lf 663585) (lf 1071964472044535876) (lf 663585) (lf 663585)) (lf 3440941)) (node (node (lf 12684861581) (lf 9150395795362336374814) (lf 12684861581) (lf 12684861581)) (node (lf 4228341807) (lf 8781650052977196253192) (lf 4228341807) (lf 4228341807)) (lf 16040943843) (lf 3408231)) (node (node (lf 1384489) (lf 1135043461646352504) (lf 1384489) (lf 1384489)) (node (lf 44535120453701) (lf 130851414065166) (lf 44535120453701) (lf 44535120453701)) (lf 2056403) (lf 954870333990141982))))) (node (node (node (node (node (lf 155655) (lf 1116999920575774750) (lf 155655) (lf 155655)) (node (lf 11879653543) (lf 1112467182413004808) (lf 11879653543) (lf 11879653543)) (node (lf 1477224663142154248) (lf 8707745986390446866446) (lf 1477224663142154248) (lf 1477224663142154248)) (lf 8121131109)) (node (node (lf 9887652997285959254020) (lf 1135033563021803622) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 106114751766697) (lf 98417028759584) (lf 106114751766697) (lf 106114751766697)) (node (lf 16711868629) (lf 8781713116566119088160) (lf 16711868629) (lf 16711868629)) (lf 140204578824415)) (node (node (lf 14429708439) (lf 9298275989428408090648) (lf 14429708439) (lf 14429708439)) (node (lf 16711622809) (lf 5903588682303826657288) (lf 16711622809) (lf 16711622809)) (node (lf 6778806307) (lf 8707863110767084290118) (lf 6778806307) (lf 6778806307)) (lf 3375413)) (node (node (lf 52228882915343) (lf 9150422816960100646942) (lf 52228882915343) (lf 52228882915343)) (node (lf 12953575611) (lf 78074720927756) (lf 12953575611) (lf 12953575611)) (lf 1941613) (lf 3178861))) (node (node (node (lf 4630585349) (lf 900827139535339566) (lf 4630585349) (lf 4630585349)) (node (lf 59926672416781) (lf 999873890375589896) (lf 59926672416781) (lf 59926672416781)) (node (lf 1794253) (lf 8707583863400931000346) (lf 1794253) (lf 1794253)) (lf 16443416757)) (node (node (lf 96217938911367) (lf 131951865495580) (lf 96217938911367) (lf 96217938911367)) (node (lf 417827) (lf 14898937907) (lf 417827) (lf 417827)) (node (lf 1007707) (lf 108864805060676) (lf 1007707) (lf 1007707)) (lf 70926889590849)) (node (node (lf 10805780617) (lf 7822194192156302082076) (lf 10805780617) (lf 10805780617)) (node (lf 1548349) (lf 7231817306008113594376) (lf 1548349) (lf 1548349)) (lf 1892455) (lf 3309885)) (node (node (lf 122606218043535) (lf 1080981569856520236) (lf 122606218043535) (lf 122606218043535)) (node (lf 106115691421873) (lf 8781370831999322030092) (lf 106115691421873) (lf 106115691421873)) (lf 9298240007368015970476) (lf 3449251))) (node (node (node (lf 11208302727) (lf 1144021519816441908) (lf 11208302727) (lf 11208302727)) (node (lf 61026184060943) (lf 135799081926668) (lf 61026184060943) (lf 61026184060943)) (node (lf 16040845519) (lf 999883785980477466) (lf 16040845519) (lf 16040845519)) (lf 2056315)) (node (node (lf 720655664502898824) (lf 131953878761530) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 319511) (lf 135801497845808) (lf 319511) (lf 319511)) (node (lf 696349) (lf 130856782774366) (lf 696349) (lf 696349)) (lf 3244301)) (node (node (lf 102815008792731) (lf 8412553052910864777244) (lf 102815008792731) (lf 102815008792731)) (node (lf 95509714816837451367415836) (lf 129751499767816) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 16175128777) (lf 3162443)) (node (node (lf 106113677910161) (lf 9150620987438333214772) (lf 106113677910161) (lf 106113677910161)) (node (lf 1614019) (lf 8707754992490189996044) (lf 1614019) (lf 1614019)) (lf 140203773452463) (lf 107215269789760))) (node (node (node (lf 92919001391241) (lf 131954818703432) (lf 92919001391241) (lf 92919001391241)) (node (lf 16040452239) (lf 10335739930) (lf 16040452239) (lf 16040452239)) (node (lf 14295916741) (lf 792721500716531744) (lf 14295916741) (lf 14295916741)) (lf 2072701)) (node (node (lf 14295670941) (lf 6862891440528599253016) (lf 14295670941) (lf 14295670941)) (node (lf 8120639541) (lf 122052099571763) (lf 8120639541) (lf 8120639541)) (node (lf 1144036915530088606) (lf 8707863105269526151228) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 3162395)) (node (node (lf 4093911069) (lf 1117024659453181980) (lf 4093911069) (lf 4093911069)) (node (lf 139101174472861) (lf 882780302345797640) (lf 139101174472861) (lf 139101174472861)) (lf 1117024664285675688) (lf 3195229)) (node (node (lf 6912548903) (lf 9371900862525073948744) (lf 6912548903) (lf 6912548903)) (node (lf 56630687899719) (lf 7231844330904412749838) (lf 56630687899719) (lf 56630687899719)) (lf 974947) (lf 1135014318682636312)))) (node (node (node (node (lf 1106053) (lf 954870334661230632) (lf 1106053) (lf 1106053)) (node (lf 12416524425) (lf 9127223304) (lf 12416524425) (lf 12416524425)) (node (lf 110514274869385) (lf 8781541969884674048014) (lf 110514274869385) (lf 110514274869385)) (lf 8389566517)) (node (node (lf 774704907479523460) (lf 138554572824700) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 106114751733905) (lf 11812134960) (lf 106114751733905) (lf 106114751733905)) (node (lf 16711868569) (lf 108863462883376) (lf 16711868569) (lf 16711868569)) (lf 1148555360443678942)) (node (node (lf 18143619768329) (lf 8486213928416270598172) (lf 18143619768329) (lf 18143619768329)) (node (lf 11584834534455804051482) (lf 630578719991365640) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 1876069) (lf 1071986461069115472) (lf 1876069) (lf 1876069)) (lf 3359031)) (node (node (lf 88521357615247) (lf 6641611585233067819048) (lf 88521357615247) (lf 88521357615247)) (node (lf 12819325103) (lf 5903651734897633214476) (lf 12819325103) (lf 12819325103)) (lf 1639370194860933164) (lf 3162479))) (node (node (node (lf 13221568645) (lf 1116999921649516590) (lf 13221568645) (lf 13221568645)) (node (lf 11879686285) (lf 1112519958971924488) (lf 11879686285) (lf 11879686285)) (node (lf 1925327) (lf 122056126218266) (lf 1925327) (lf 1925327)) (lf 974935)) (node (node (lf 927837191354318991) (lf 963857191340261406) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 1466531) (lf 15839158380) (lf 1466531) (lf 1466531)) (node (lf 8255135771) (lf 130855037943876) (lf 8255135771) (lf 8255135771)) (lf 3195139)) (node (node (lf 1253513) (lf 6641611578635998052380) (lf 1253513) (lf 1253513)) (node (lf 33539064504349) (lf 8781343808202534502408) (lf 33539064504349) (lf 33539064504349)) (lf 13208400238163494748198) (lf 3195205)) (node (node (lf 8191210140627843072142) (lf 1144046258291195948) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 106115557171361) (lf 107761535320076) (lf 106115557171361) (lf 106115557171361)) (lf 61030076833839) (lf 3187075))) (node (node (node (lf 13355835527) (lf 1135014320964337722) (lf 13355835527) (lf 13355835527)) (node (lf 12819243183) (lf 806232303759261710) (lf 12819243183) (lf 12819243183)) (node (lf 22549241928) (lf 8707863086577828479002) (lf 22549241928) (lf 22549241928)) (lf 8523833435)) (node (node (lf 792721505079361672) (lf 1135012668878323776) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 1515671) (lf 891816085010481203) (lf 1515671) (lf 1515671)) (node (lf 8523604059) (lf 15972958318) (lf 8523604059) (lf 8523604059)) (lf 3162383)) (node (node (lf 837756402579759250) (lf 9298023790048298139676) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 106115557187741) (lf 7305703361494888349704) (lf 106115557187741) (lf 106115557187741)) (lf 16175112393) (lf 3342667)) (node (node (lf 106113677861009) (lf 8486403096093294919738) (lf 106113677861009) (lf 106113677861009)) (node (lf 1613893) (lf 1062926485121794060) (lf 1613893) (lf 1613893)) (lf 9372026984762365821102) (lf 125357412974692))) (node (node (node (lf 7379382255801213173892) (lf 131955624009812) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1450033) (lf 84667764465690) (lf 1450033) (lf 1450033)) (node (lf 16443416773) (lf 8191201133424225517600) (lf 16443416773) (lf 16443416773)) (lf 8658067517)) (node (node (lf 954862087250788484) (lf 9297861658262689251352) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 3825541145) (lf 129750358917200) (lf 3825541145) (lf 3825541145)) (node (lf 778321) (lf 1062957271447371844) (lf 778321) (lf 778321)) (lf 3490079)) (node (node (lf 103914654638235) (lf 9372062967922403770396) (lf 103914654638235) (lf 103914654638235)) (node (lf 139100905906333) (lf 8781541966586139164680) (lf 139100905906333) (lf 139100905906333)) (lf 8255283307) (lf 3514795)) (node (node (lf 15503532199) (lf 1135039060915486792) (lf 15503532199) (lf 15503532199)) (node (lf 12027736550504384708614) (lf 96766553096206) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 2023669) (lf 954870333855924252)))) (node (node (node (node (lf 1204359) (lf 1135014319756378152) (lf 1204359) (lf 1204359)) (node (lf 102266259734690) (lf 891787497708085256) (lf 102266259734690) (lf 102266259734690)) (node (lf 1646789) (lf 1071934784022380558) (lf 1646789) (lf 1646789)) (lf 16712114405)) (node (node (lf 918828892453707908) (lf 1144052856904466556) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 8855301943827497320616) (lf 13154803780) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 16711753881) (lf 130853695766576) (lf 16711753881) (lf 16711753881)) (lf 9408965512754617893054)) (node (node (lf 1261038684137005078) (lf 6346436651858344083484) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 12819341499) (lf 5903597689503081414664) (lf 12819341499) (lf 12819341499)) (node (lf 15906676963) (lf 1062971566440939614) (lf 15906676963) (lf 15906676963)) (lf 3522871)) (node (node (lf 122606352326807) (lf 9150422822457658785832) (lf 122606352326807) (lf 122606352326807)) (node (lf 17114325167) (lf 693631313797922828) (lf 17114325167) (lf 17114325167)) (lf 139104396091621) (lf 3359091))) (node (node (node (lf 1105927) (lf 878307492533633076) (lf 1105927) (lf 1105927)) (node (lf 15906218125) (lf 1112477078286237708) (lf 15906218125) (lf 15906218125)) (node (lf 1053962173398220994) (lf 792718202181648410) (lf 1053962173398220994) (lf 1053962173398220994)) (lf 2023639)) (node (node (lf 97316511015053) (lf 1144001176435408926) (lf 97316511015053) (lf 97316511015053)) (node (lf 11363716799950966136882) (lf 15973376110) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 14698569883) (lf 129755660517446) (lf 14698569883) (lf 14698569883)) (lf 3514795)) (node (node (lf 12416393353) (lf 9297942725255005323292) (lf 12416393353) (lf 12416393353)) (node (lf 68723570860061) (lf 8781370829800298774536) (lf 68723570860061) (lf 68723570860061)) (lf 16040911015) (lf 3342661)) (node (node (lf 2214846489) (lf 9371846805035894243374) (lf 2214846489) (lf 2214846489)) (node (lf 869299194305118368) (lf 129751768203276) (lf 869299194305118368) (lf 869299194305118368)) (lf 1648378493627318318) (lf 3383707))) (node (node (node (lf 1122313) (lf 963877535526600768) (lf 1122313) (lf 1122313)) (node (lf 131403519221927) (lf 16577052686) (lf 131403519221927) (lf 131403519221927)) (node (lf 14698602707) (lf 107762877497376) (lf 14698602707) (lf 14698602707)) (lf 16980599003)) (node (node (lf 1237139) (lf 1144024266179592264) (lf 1237139) (lf 1237139)) (node (lf 1564839) (lf 107764152664132) (lf 1564839) (lf 1564839)) (node (lf 69825364451359) (lf 891809488611885104) (lf 69825364451359) (lf 69825364451359)) (lf 3293455)) (node (node (lf 981886983952621714) (lf 9298113862040845713436) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 103916399599773) (lf 8781442887394336833544) (lf 103916399599773) (lf 103916399599773)) (lf 16712081577) (lf 3293521)) (node (node (lf 864779649745649808) (lf 9298185936127558189114) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 11953940565910645915652) (lf 8781650055176219508748) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 132507192107185) (lf 138551552508028))) (node (node (node (lf 7379454317793767399556) (lf 1117010368419266646) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1369129474381430828) (lf 10737836064) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 14967038163) (lf 8707755003485306273824) (lf 14967038163) (lf 14967038163)) (lf 139105000128748)) (node (node (lf 2080579607) (lf 8486313005409049673752) (lf 2080579607) (lf 2080579607)) (node (lf 12416622761) (lf 8590590003) (lf 12416622761) (lf 12416622761)) (node (lf 6376005665) (lf 999906878006476868) (lf 6376005665) (lf 6376005665)) (lf 3375401)) (node (node (lf 10805813389) (lf 9371720695450234617886) (lf 10805813389) (lf 10805813389)) (node (lf 9298023808193998979228) (lf 1071931485487497224) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 16040960235) (lf 3457381)) (node (node (lf 15503581351) (lf 1135039061855010902) (lf 15503581351) (lf 15503581351)) (node (lf 8486466154191170060422) (lf 9530114062) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 2056439) (lf 1135014318951071772)))) (node (node (node (node (lf 1597587) (lf 878307491996762156) (lf 1597587) (lf 1597587)) (node (lf 128655344124066) (lf 74772159815688) (lf 128655344124066) (lf 128655344124066)) (node (lf 876635) (lf 87971265249306) (lf 876635) (lf 876635)) (lf 16980549845)) (node (node (lf 1215997190170861578) (lf 837755302262030364) (lf 1215997190170861578) (lf 1215997190170861578)) (node (lf 8855301943827363070096) (lf 655411) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 136353670561944) (lf 122058407919676) (lf 136353670561944) (lf 136353670561944)) (lf 8658083961)) (node (node (lf 10805780631) (lf 8486258964412544385052) (lf 10805780631) (lf 10805780631)) (node (lf 138001394393243) (lf 8707502788712033533960) (lf 138001394393243) (lf 138001394393243)) (lf 15906676933) (lf 3506491)) (node (node (lf 87421577519247) (lf 7379562415175108132908) (lf 87421577519247) (lf 87421577519247)) (node (lf 35738221944865) (lf 7231844329804901122060) (lf 35738221944865) (lf 35738221944865)) (lf 139104127590573) (lf 3252619))) (node (node (node (lf 2617368583) (lf 1035935128759353396) (lf 2617368583) (lf 2617368583)) (node (lf 1062952877965025420) (lf 16577036300) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 129756131000460) (lf 8191237158922709663770) (lf 129756131000460) (lf 129756131000460)) (lf 1693423836756623416)) (node (node (lf 88520417976457) (lf 900814493138354220) (lf 88520417976457) (lf 88520417976457)) (node (lf 16443187381) (lf 1048695) (lf 16443187381) (lf 16443187381)) (node (lf 1024091) (lf 15838576720) (lf 1024091) (lf 1024091)) (lf 3227913)) (node (node (lf 50029725442067) (lf 9150395794262824747036) (lf 50029725442067) (lf 50029725442067)) (node (lf 68723570810909) (lf 107761266884616) (lf 68723570810909) (lf 68723570810909)) (lf 9076870067985174806694) (lf 3342663)) (node (node (lf 88521357631633) (lf 9297996781644673400884) (lf 88521357631633) (lf 88521357631633)) (node (lf 565315) (lf 8191237151226128269324) (lf 565315) (lf 565315)) (lf 140203907735783) (lf 107213659177000))) (node (node (node (lf 9740205152083657170950) (lf 1116999922857476160) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 11745419407) (lf 1071955127135223822) (lf 11745419407) (lf 11745419407)) (node (lf 5704933445) (lf 129753110380576) (lf 5704933445) (lf 5704933445)) (lf 17114816699)) (node (node (lf 12147990681) (lf 139654084034686) (lf 12147990681) (lf 12147990681)) (node (lf 9076653869361316282518) (lf 108863664291910) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 140202699579551) (lf 8707863098672456384560) (lf 140202699579551) (lf 140202699579551)) (lf 3408153)) (node (node (lf 1946378253) (lf 9298185919634883772444) (lf 1946378253) (lf 1946378253)) (node (lf 106115557138589) (lf 882780299124572168) (lf 106115557138589) (lf 106115557138589)) (lf 1117024664420122792) (lf 3424599)) (node (node (lf 1368227) (lf 9298276008120105762874) (lf 1368227) (lf 1368227)) (node (lf 8412634141899923931268) (lf 693632413309550606) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 958563) (lf 878297595049787416))) (node (node (node (lf 1155085) (lf 1117018065000661092) (lf 1155085) (lf 1155085)) (node (lf 97318524493969) (lf 846764694902824992) (lf 97318524493969) (lf 97318524493969)) (node (lf 14430036119) (lf 87969520812064) (lf 14430036119) (lf 14430036119)) (lf 139104597409980)) (node (node (lf 10671562903) (lf 9297996766251510611992) (lf 10671562903) (lf 10671562903)) (node (lf 12953526425) (lf 1062971565836959838) (lf 12953526425) (lf 12953526425)) (node (lf 1056801) (lf 999907975236288582) (lf 1056801) (lf 1056801)) (lf 3178801)) (node (node (lf 846764701413228684) (lf 9297969747952281223198) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 4228341791) (lf 999873892657643528) (lf 4228341791) (lf 4228341791)) (lf 16846282987) (lf 3457383)) (node (node (lf 26940786663433) (lf 1144050660901109880) (lf 26940786663433) (lf 26940786663433)) (node (lf 40136939708425) (lf 9530507278) (lf 40136939708425) (lf 40136939708425)) (lf 2056371) (lf 963877533244899358))))))
set_option maxRecDepth 524288 in
private def p24696 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a5268fc6351a3d14fe31a853e87ef0f241fb43f387920fca286c3cd0a190f6e1e383da87c70f1c1f143e1878e0f821efc3c707bd34ce2218d32890718dc2414269889609a2690c3c71a4139d605e804f088a34e210ac01d042a0552739c191031a0b7a03bc0c5082601da6c7c4411b1d095612a82de8f271db43c94e718a3214843004ddf8896377a737c2410b6d397e0938e5e9cdb0ecc7304e6b818a107403b409d808201ec1e086bd0da21cec02d805d013602741f580fb0706079469a4e698cb20872733c07b0d7a1b4402d809b021a06040e94e61808a3982732c5270ac1398e06280769cb701e472d4e61808e0b7a72fce5f01d534d66ed805b05de34d272fc01700d927f64fe82029cbb00ac0484e5987fa00a472c844e9cb7009472d46c18e521b0272dce571cb31d4c36280809caf100422740778266083403ac075001e01da72ac58104a60862729c03b1bb509a602682690159394617b80e8833f067c16f4e4f883a01ba726c17f1139392e10782de8e2f0b2439587168dd31ec43744c2582c2059c6124e158b063852722c2df009a097c05846798c2a19e2610c4b5034639125c9cc21173a05745c94c2182ca057c6104e498d7a1b163d886c499cb19ac6724d25855a3492723c8630d3e217a722c151002e02aa5ccc16902c22e62721c65d0d25390633885908dcf00943734e3f84c60b7a71ec043005a01b2192c2ad07220c9271cc1671c7138ee1338d229c7305a40b08b8e9c6f19c44674e35855a0c92719c2670b020862718c39f04ed38be2c286009c5b05dc70e4e2b8b02086a382c7290e091e663cc85ec9c5300c40b880d901e1387e13385811c3d37c61d08c7e8ddf1dbc3774061834637c202fc0610002017a713c10d03b11d7e3d3875e9c4b16142c186009c47010c05980ac9c43099c701457d8afe15f43004e1f843e00640584e1d8256074a70dc3c7005e10641ef4e19821a03aa70bc4b502a538560f0821e9c271a342744e11879a1802706c16d1c1a0242707c2fd0769383621381509c1700440aa4e09886a087a3c8c45d09951c963c887248d9b1ca43664e07821a016a702c581047e086a3b3c7b10ecd380e2c085ce9c03160410f8021086d37fe13380ae9bfb160421b4dfb815e02c46fcc043019d37de02180b3015537d602180b9015537ce2c0821e9be303646f7c4b502a137b601280829bd718dc31984ec9bd3109c2118de78c6e18cc2714de58852097c0ef82189bc706a41cb80b08dcf020436186c50f5e1ec437386bd0282001c02e4de1817a377e12e80ac9b93066c6e44ddd882e191424f83d90ab9376e012805c9bb303ac1af80ee8dd71e443754dd79b9a020a6eac12b1ba711ac0754dd18ce208a40b485911a5602126e7c2b1055e008a6e6cd2b0b21372e29a840d07e9372613380b09b8f099c05647038eda1c0a6cfc0291b3d371621e80969b87370410482de9b83083c09680729b7f06540cc82de9a37079c68d478b8eda1e2a275c43b012d139e275842d09cd36f6217843509c936ee2e185bd086d35c631983931ae11a4e31986929b7300bc20c83e08e9f1d3c2104db78e5e1d4a6dac6cd0e521d626d9c38d076936c601c80830d8e017435fc79f0d7d1e263d887889b5f155c24e4313854a04ec1894dad854a0c4a6d5c2cf059606aa3dac7b70f6936a625681870281369e16c83ba9b4b07341dc4da39b3a020a397c7b10e5d368669686c29b3f02041e98d9d8d9a1ca439b4d9b8c5a346a6ccc12f00dd1c663db87189b2f35cc15c4d958a2e18026bbcd770571364e3cb82b89b2304cc0374d4f854a0dfc09d862905e603dc6a74d8f88f613926c6c13303a9362e1c583ba856f18a417382b69b1304ac0744d87872e17326c2c2fd071a0a441da4d3584060b2469a86f69a9f062c1648d4f0dd90ae615182b88d1f18cc329868e8df71e5437d4d838b360ef23d2c7a70f49360608d8d7f8d6e1eaa6bec6fb0f2a1ea26bdc2f11af318a4151860b056f18f415b8d778e121e8a6bac38d07751d863b0877f8f2a1dfa3cbcd73022d1ae635c87970bd935ce36f87098f661c226b8c65f0d251c3e35c870f05911dee3db877a9adf045c6b6c2c91a6a1b726b5c5ff05bd35a629b82de9acf057c59546e387fa286235bc6b70dc535965a183fd167d358e15686330cbe1802161c2ab0585358609780729abf1934188c2a5062127fe20e807293fb1dec3db86f68eb71edc3ad467f8ca61a4233ecb0f16160ff458643bd8cfe17c433e43b9877a0b2c1dc49e193c227f434e89fe9abb064c6adc0d902a1356601980909aaf0e343494d5582ee354e01880909aa311ec1f947318f3e1cc223ac62f08e934860198d209a9f1e9c38943f587920fd26a6c0330876024a380c2750d8a1ec43804d4b84a61732359c0830d8e1acc39883d48ed31e443b44d498aee10da6a3c2370b49351609380e89a8712c43004319863206440a74d41808234fe1238d3a9a7b12d421b408380f2020a69dc07b013934e612880ac9a6f0bfc1dd475d88e617b43ae87b30f311ce63d787389a6b1edc3874d338042006429a83f49a63010404e4d2f8d861b3e3d786ce9a5b1ebc3734d2b8f161db43654d2988a211ca693c63503de0b7a692c3930cbe0c92691c44b0161348621d83de8b8f18cc2e38d1f83ee14fa68ec20b040e0b7a68dc5030a59) (q (ReplayFast.packedGroup 6 0x1eb27c1c4b3086d3e06020809a9eff11fc1f94e19804e0f4c70c805a9ef7129c252802707fe0fac02d80fb1ef5386622e8e189efb1c641884f7b87a60f541f583ed08c2140c3ae4f79883a01d27bbc4171d493d862358f609bef37dc1ca8e229eeb091c04f4f7380920f2420987729ee310447714f6f809e3db61e484110ee50e4e32f83930d213d0e0ab8f4309d93dae1c881548183030411d80928a37146c29186009ed3161421b4f678b6e3d963c986d69ec7060c6e54f6188160f727afc22f012d3cf611780929dbb07f476e4e4b8412392a09bc1371e7909560558255015936766ce80869ebb0f4442c4e3f84be38fa7adc0b11eb3069c0d482de84ab0e5412a4f578ad61d3a7aac6bd0d8a387a7a9c2bf05bd3d462b5858e9e9f012c02682de833f06840cf49fd83ce27f43ba4f4d88723b0a7a5c06f1e8a01ca7a4c4391d493d1e25481830daa05027a2c20d019534f62be8d3c9e870c8419186909e8304c409182de9e7f147c1ed4d61805a358279ec12105bd3cee02982de9e73060404d4f37830a026a79ac47708b53cce0208f318306056c797c09b1a5e0202796c5771a793cae01c805a9e5336740404f278b0234f2792c38f04d93c7621e8f1c9e4702d46aa4f218062025a78fc5350ac13c7611b80969e3710f4061823b01293c6629c83f69e2f07842864f159e1234c2789c24d0431189e074862701d53c4632c83249e1f0e241da4f0d833611246fa4f0b8086371e2258dc69bc3112c6f04d9d9b3a0f52784c6d10d8a020a783c5790c0139f60748e7d01d53c161f682410a4e1732781c267043d3c061e38439086d3bfe30a867a9dfb09046cf4dd3806a374a77dc2310b493be628e867a9db710e476d4e13848203ce2bb84430baa384a076c0f3002203b277bc57b0462086277ac18f01613bce25b86009de302f46d4825d04d206640ca8dbf1a3a0ecc14e4eef8efa1d2c28a4eed831e3a2a775c515022e1b943bc4dd5806a3752774c18701353b9e11b80929dcb112c6fb4ee388861eda75ec57b04623af275dc02f1d753b8636886c501091a5e1c9865f0d2d365628e8d949dbf14543b587148eff108c21785a485931dfc1644edd848209d276dc51f1db311ac1ed4ed78156012c16f4ed58aee17542d24ed3889213a2768c46308d218020a2c4a902893b3e1fd8d909d9b1b0c0404ecb88fe042a764c73907d93b1e1c78e349d8b10e429185a90c3e0f8a761c02f08d63a8a760c73b0d8a020275fc61f0cf53af621c85db0a3e169275dc40f009201ba461c3bd1185041633183248203040408280228dd71b3c04d46d58dd61b5404d4eb983fa09d275bc66b0b293ad6061822f1d5e004c0474eb3802e01ba758c0bf1aa93abe1178e549d5b35c42e94eab8a6a0fc2754c3df07ba188e23186230a32180269ec4471a793a9e69d86d70e0609d2752c46b07b93a8e20c83dc9d4319ac2c84e9f88f60fc2713c39d1c4d3a7621180909d370ffc1e94e9781863a5a74cc22f011d356621d8d589d2f08bc6a64e9582ee023a749c0391a7d3a460af80849d1f107424f4e8d8e9a1df2745c16b1ab53a262e984e70a4e11c41f747a789461e9a743c4a30e9d050e25481429d0b11740754d2982d634a2741c013043106260c487169d03105c1ed4e7f8f2616da73bcd2d095239dc0a04e7d8c4e0b0a73dc4a30de939e669684a9028a39de00586f49cdb106c03a4e21875639b270fc0250101384e29a85cc9b9700e404d4dc3844e37b208fc11f02520b7a6e0c44307e536a605e825d089602ba6cfc0391a75354621782189a9f11140278dc69a6b111402780b09a53036407541fb8a6e07ea3bbc1870eee001c04d4d1b8ad6091c2dc4c2188220fd23dbc53507e91ece027872a8f63111402780aa8f5f00e436186cf1a751e9e1e086f48f3f112c70f479d804a34d23cdc02d1b851e6603c8d9e8d6700a435947958366353a15bc60b056d1e3e0168dc08f0b111c709477780fa36a23bac62d1a351dce2208d508a5f18b4297452d8c5a14b21e9c3bf07a50f5e1df83d687ab0efc1ea4315854a0c52187c2a5061d11ce31784728c7f18bc69446298c5218fa31dc6290c7518f6314863c8d0b18ac34243ef87820fba0a2c07d0289050e03e814287d30f041f443ed87820fb20a0c07d0281027e03d809e856b0a8c15a42bb85460aea050c07b0141026e03d809a87d70f041f5408180f20202042c0790109021e03c80868edf112c710476d88923082395c4431b951c8639587208dcb1cac37246f38f4e1bca394c7a70ee91ad639486b48db31ca436c47138f621c4a006c7b100191d8e3b7876283bb1e540ee476b8f2a1dda3a1c7950e851d363d987988d5f1ecc357474b8f661dca38dc7b30e3515d63db85748db71edc36d40d58f6e0352393c76d0e4d1ac63cf86b08e7b1e7c39e46f58f5e1bd2356c7af0d591d263d7878e8e8f1ebc3b545ed8f3a17b238ac79b0bd915d63c2857488431d2c21047138e921082388c74d08411bd63a3842085931c5416446f38e260b22378c7110591077637a81dc8db71bc40ee46af8de6077206ac6db01a90036357800c8d6b1ad400646b18d620032356c6ad001934c603d8d309b730f1c6dc467f8c6619fa6abc6331aad0fe61e483f887e30f241f846978c661a5a348c6330d21116e1e5845a87bb0f1c1ee46958c66) (ReplayFast.packedGroup 6 0xe473350d581ba008a869c47b08223aaa868c04f1ee138461e58e10a19f1884866c2f90585432e0b880d91c31432605b8ddea18f05c403050c5809e416a7c7c2411f1d352e2c085d91a95430e6998e54a183020c36287531cad42fe28f846b1d01357625a8d5c9d0310e474050bd8872102c79f50bb8af6086285cc02f081e0f72082c14d020942de06c8156a16b11ec24c45d1838a40fa2e5c5d1085e172a859c0d9029d42c623e84e4a15f184c15c4b939c722e4a08ec4d3023942b607d81169b2f03dc6cb8112a157183c15c50a985ea1a7631082c28d0b0e5c34a46498d3a192434250a78dd6387a839c4a920e636840424f55804a00e47aa805c9b6b113c6da80848de700f401f86f29c1b0e2c1db40f981f238321a3c2fb0c360b0a043c087068e1c9639286c89c1b03dc04d47b58f6a1bda6d9c3011b6502460c7816d1c1a024400b8423015542960168d98a14707dc13650a186c60ee284fc34d1a4942760999096a137059404242e984ea0ba413b509982d2021284bc06f0ab201b284ac2df1c7e0c5c10b50938636053a069c0d301ee05022d5c1730b5542460b88d52a11f3ab46f9502f8d9e40ba846c233012d422e21985d2a0f30e8483c507d8076100483e8e56a11316042e94e9f88823a7a36bc6d71a753d0e23d84b5002e3d0a843c433004535461178d50a10b04bc03a5083871a112434a46d78dae1e4c2dc508180920fd283fc039089e41f67d4805ca0f7100472b8fa91ca541e63378344a0ef13ec67d5075846605ec047507382be0502838c19b08f602c41fc84e70482149c34085ba9f7f109c7df506f805e0f82836c2e7057541ae338856b1b991c5e152837f0e2d41a60f3852f8a0614ba7c4c36507793c1618d821a9dbf15ac2b98ede8f731ee43424e8380821b3c39c8f051a75354605b82511d06024c00780131aa202b2741c251084610a47418f88a0cf10f411e80949d4700ac21d8ea29c47009c20183d283d7388c6fb81eaa0cb00a41e950638a0615bc7468d9a9fff1ce436780411fee026c2388ffea0c300ec1f6505f844e020a82ec0b503361ec282dc3c908161dca82cc3ad052d415e1728116823b03f431f4115823a0b1408a4f1980a63c6279dc0511e75415621d83dca0a70e640ab50518eee1b0a707c28f1c1d413e20180390d861b1c36786bf1a76026c02e903501ee0e0c0f282ef1add4136097849ea09700ec1ff805aa093007400980ee9afb080c6be863ca08f0a4c1dc50458e160aea821c04f088a0fca755c4431d5541061478566a07f0bfc1db503d85120ee24ffc0ef002e27fa81dc1871b95229645088a307a222927dac0391f6a017281cc133019140de69285cea06b100c013805aa06700a4041503184c2099416f4f858a3214c478b463b9f0a18ea817c751089d1dde69686cf0eed40b63628753089d0c961928fd503b13df67be87a0a05718dc318849a9e5300a479441038206008a814c6350c66174a813c2291915409664a82231941408e01c80a0a0430e541c88df2a03f00b401880c8a03b36dc227501b844e08945d64da38052368c1e95019886a10b480bc6350c66172280ac03900b9404e21a8427012e4046009821ca01f00e47e546b3877e1aca806c2770e0634aa805c91312120cc448550098d9e34c2803ce6100e540162b586f48dd700e437586c2a00705bc7f65001844e16427ffc18109c93ff602083ec9ff710a410f4ff980523eda0f5c06f00e207ac09b40c1805603026e6cdcd010d3fde02083ea9feb08dc7f9c57b04393fc601280391b3e026c6ed805b070603dc13881e50f3904b60968fef857a03a27f6c429084e0c6c7f5c1551fd3007410e4fe780760faa7f2cdb707a53f8e0af8fe18052020274ec02b1d3a388a2d5c0d906360552060c43d0181046615d8d730231168e2d184290b55178607d82e5022e1b7436f875b0e1211cc2f082b89fbf008c6e781f105bd3f7607b81b70235195632a8657086d3f6e01a8f4988163d227ecc26b033202ba20ac41500923b8a7ebc60b0c793f561c38e349fa7013c22280ac9fa30e5c2e2867e9f9f188432c8e3505960b0a7e6c5bf0d290c960a383249f97113c7d58d3a9f9315dc2d34fc78ca61a4a3a7c07b030e12b43a7809a93fb1b1c362873113fa0f527e2c5d7089617327d3cfa71cad3f0e37a87870b213dee2178dbd09c60e6434849fd80761af439d805b00ba0fb417789fc9ed700ec2518f7a8e171bec3854d5b9ed6356a088c50302223ef61018fbd0a293f0605e819b03b13bc62ec8ef09f7f10d42d24fbd8e961be27ddc4b502e2356a7dcc0251f6f05940404fb58dd61aea6aec16b1ab93ece318855e9e0f16ac2d286551e0d3ec635886c69f5f147c76a4fad8892066c0554fab8db21d627d4c6c10eb13e9e39e87549f4b36d40404fa388921392695c757089d163e012858f1a56020a7d0cdb501053e7e25487129b53066c6d44ed383363b4a37fc275013e1b3c37f47218e421e0a7cec6cf1f013e6e00b80729f3312d40d74f978aee173a3a7c6d90e9d3e5631282c29e0716047814e7f826203aa388ce7f0e21393e0978e4e9f27196471a4f91887a3b9a7c4c0b71f113e3e0fe82989f1308bc7c44f8d834e02aa7c5c01701dd3e261288093015a10a400c82189ed312cc7b4451b896612c428d4f87806210ec7bb4f858e2e))) (q (ReplayFast.packedGroup 6 0x2d1427b8b30a0f30fec0278f6d088a07ac5da844503d613dc5cd50738f1e38fa836ce3f1bf507ae02180b3005607aa79ac5771e6941ae12c80af07160a6a813d0b702fd3e360258f8c9faf2dc427a8b6a9f43109c21a85a684ab013412a4f85817a013c3d8819504a93bee31a8637009e0fe2776c4a909462cb2763c4ef09f62dfa02fc29f00be076a71ec3b1194936460938e3c991300a4642cfa1089d2ce627d8b38990715ec77d4af78096069c23e80d70246042a572cc8909ea320a553c4ef09f6321254dc63507f12a2e2118a9a950b12b437a405f821a07f402f4a7f8952128c6234a6b8af6094410d4a658af609447824a5385620ab40aa489f82be307a1a1c3fd089d021e5298343113e299464e80870cde2bda532ca6509de35745534725831e37d42168eec8687294c44f872514fe29ac15082210052020c3658727054a0d0a529ca8d04620a8244fc23505430a8444f8a5286870d0c83c8a8a94ff05a40b28a7e913f227c54f4a0f89723bca44fc89f0a1e00a453683fb08062a145078ac9808629d605c8d9094df00a45364a6b89fa29fa534c21d1d8e086244fc89f1f0a2a145348ac3193a021c572866714de3fbc7764a69950a227c7c28a6915ca2b2453580870cde29d2564ceed084e10d42d48667010e2a42534ca691aba2b22542c89f1f0a3f5c5618725993a2a147fc87250685227e813889e87af15ec1eb5055803a053a813d02714cb2b945324a6995ca29a2813c179031e43aa44fc89f150a2b94537817300c213cc5734fef884e298e21a85a8913f2b9444f84fd14c5227e15281730af60c6c78290b3014a227c0b28a76959313bc5644087854a0a8c014822302d2021a7c2c2a11f0a294a7f4c449033602ba217c423085e16a276bcdbf1dad3f6631b810705bd3ece31a8fb29e6b14d479a4f858af6094410c80190436176c7ec80a9015a0a6414d838b0846082c7c285a70cb23f540c783b69fb302f454f8fd789fa29da7e7c543052d3f1601483fd14d93ec63d387509f0b15ec12885a704360d4414d4f77845241aa08cc2e502313aa620b8ea89e8f05747a34e7980fa39e273bc07d1ced3d860af90729ba301e46e84f4b8c0e18f27a2c227204d04b6016812c9e6b09747e240d5855203520eec2a703b91b6e15386da8d5f0a9c35742b785460ada78bc23521b517461c585d0812302d4048464986f61922771c60b20d9160e2c18f849d3b02cc74e4e4f806a3dda6f1c3551f9d36de1738fd69b43112c7ec44b189623cd256ec0351ec12b4e2248de295a30d848544acf8066415255ac5831e2d2a6e21785a694db29b42274a83818a0ec414f4a6d9b6e0f5250fc04921d11dce1d282768d630e2413645e38ad616da1ebc31b1fd2053a150c5e30ee60f5c55a8029077e01ec04c82a9054e04bc1508add00821ac47d886d302b205a40b28d3f01362b445428ac303020ec406281d0854304bc5728a6f005a01fc150804908261e6c7a545e38ee6178c5728a9b0092104c6b0812f005a01bc03f809905423d14532879b8092104c6b0812f005a03640b5862701d21e3c16183190f3611fc0c6810a8f3701243c7879b1a4e18dc1fb477394da287c27e877294db2b9401483bf00f60aa4153803921ba1ac47d88a6f0da605640b480d901363684568477395ca287c5048a0d1aba13bc513437181b20c641d8816b0b560c6c1168435216608741b8821b031a006400982bd1fbd1dc60168e4e8bd304c47f7434384460d0a210c25305350f5e5728a9f15a6178c1eb841514d90f5e54f85e315a601ec1eb85e9084117ae1e487728bd30efc01b80491f62059454145e380520efc03d82a9054e01041fe86ad1f621cb42bac4c707a51086569802d159e01fc04c812f1e950f5e5698acf0b5a43cc22e83d7006e01047718a9a87af00a41df807b055217a42f185eb054e1ab435886c30e5a1b4c04183d70136060474584a1084216242ba87710a292b4e54f90dd15ca424c5698a08a1bb00a41df807b05520a9c01c86ad1f621cb486e5093953e00a41df807b05520a9c84986ad1f621cb40b28a0d21bb131c7115093959e00dc0208039142e28341e4877309e6289a569cacf077e01ec569816921ba3ec2569ca9f159e00a486e8d5d212613bc56950dd806e010401c8ee3142d424e0b580d9077e01ec15482a70d621b4c04d8da18302424a572c15f1fc636848774acfa1da43d40b2816902be0fec01483bf153e43dc03d82a9054e1cb4356804109de43c406c8413159e2a0c86e8ae4a1f3094c78250f587f600a41df807b05520a9c87a86ad0e5a43de2639064a1eb010401c8411142d43b61df807b21da3ec47f080390d86287c69684ef09fa43bc5138a0d1aba2822876d0ed21ea13f42098adca1eb0fec1df87991fc211743618d2d21de43c48798413150543ce01681271a5143c62098a6ca1df0aa41528144a1db0efc03d80411f630aa415380291f623f826c3cd870b9143ae06c9092a1d3104c6b050e7877e1e62752c0351d4943961df807b05520a9c01c8403004e113c35a875889d700cc2754343854a0a8c0b1839f0685438e01d9034a1c31004830431982de0c6286ec19321b9437e1168317049e085a86ec4b502de054286dc57b062e086a6c8c02d1b2104de09b8072a1b3010c05c8d90a05f0104817809aa1af054421680aa9ccf) (q (ReplayFast.packedGroup 6 0x41d4048819b1f5a006471a512d877e08845a48b23167a448603e84a9224138d60498427085213a410e865f14d10f961f280b508963684134908904ce16046e38fe9015e003c00c804b031e41d46f982ad1a4a38d476b811f0ede174c2fe86450a8e120c24e512b8c6e18cc273512984d2368422582ab05ea3b5a2cac2250ce21652785cc2f1c7f0efc663856b22121e1c5228c9e9beb02d46e34bc589de2f126e4c00f1b8d2f1605a8b95145228ac5bd819b1fd211247c68bab026a38fa5d5c17703a51cce05a8732972b00ac3b2c41d21b11cce1338fe88e3702d4785467d80c21c6c20183fd079e13bc1fd867d009e11141fa85eb162202e40998df50a7201d410787328cfb19f47868bc48e372eac030871b172a013c01b844f0eaa1afc81a802700ba08042778bb1089e1d4c3978e230eaa1afc3a8873903623f9c3b290c6972b1c6c0308bb709de2e523c0c7750f021adc08b4b95889e1d5c3c98dc9225244ac5ca8bb520e311148384b958ea20efc5e291091aba2e52895cbc91ede2f5a894c44f0ea61cbc71187550d7e1d4439c8027036241f47f390e3218e08043b2c0fb0eca448e37281169b93009c22787530e5e0f5471187550d7e1d4439c85ad1dd637248914eeb80763b7a1f6c0270ea61cbc1ea8e230c221d5435f87510e7200ec7f383ed21c6017407d850304023baa76fc0271dbd448e8688bc49843111461051078c8a0b7a863cfe721c6425607d863e9dbf41f47f383ed21c603ec84a4de58ae23b7a6e4c4491b911c6e38d8b08950b1604847437786ee084c1b94a4d82f20ebc0ed4a49841210747258fd90e6b18c424e4733949a29246df471b80c207ae05c9012821f1a7407640618e3607ac0308a851922043c62d47238ad639ea087c10f220d15b68688cb286930434076410f98b6043c8638c2c861b0efc39c8f6b0de9043e5a18cbf099a01f40ae84a906921cd439687330e6e1c9c3b486c10e463274112839f0ce20d14265830d1ede1ce45518a9f004e0efc659803b0dea0fac02d856d021d1c8e2328027077e448c0be80310466025c2148aa5154200ec802805b198204341338de50432086c23681e1063a18021a4c4a902ba2a8c54f807d099a009c1df83d307aa1174230845f0a223dbc659803b06921af435d91250e721c4c89383eb0ade0b1c3ae4349996600ec5528aa3153e2a8401383bf00ba016c0ff810d1bca3274112839f0ce23f0c660858104ce449c3918349068a0acc1859049043d449e1df87390dea418c1f6410f821e1d72892c56b0e25448e7b78cb28ebb118422f875ca24319c47e15119871a1a5287dc41121f511962329118950b2ecc030c1eb0e3601845425101a202314a670c50119c1447e39887551cad11de23b8600a23b2ad430041118a560442887c50119c501861df910509fa446c88e8c610ad6113c3a987510eaa1cbc88486bf183e05c406c803100c238648878c5ca23b44748688c58a23b16b40138e5720fa1d4c3a887550e5e1ce435f8e2307aa3f9c83090e308a203ec3ba87810ec611cc27a8c62a23713f462f511981b612c288bc175193d425631f87610ee93796018823302fa025c07680eb1bca0af400e80d72129445638b8764a22738fc10c51118d063332887c0051cf54436308910b83fe3bba882d1051661406e80d84e8a21301f488151058a022d2a87ec2250ce241b62b58590a0371a0412085b89ddf140c777852c950b28fc5d58b9b176e07ac067871b077e44145dc856b089e1d44542842d08922ed485b8b910b5608fc80d85dd11812a1638d8bb703d62c248828bb9089e1d4c3aa86bf0e5e388c22e87510ad628ec06783bf21fa005c00780370096013481a810d01de4424542906ca2130af417a823f20362eb41cf88bca1fb2ee422787530eae1e4c013872f07aa143c3a8856b077e02b4055824104be2a142db852721fa30845d850fd804e43f2882c1eb0e362c24067844b04ce16047e980ad1762005c0078019006e395c6f982190ea61d5411f872f0d7e0d5c70c50fda0fa07f432285dd0abd07ae0f590fd1549422622586330c6a099c84441eba1fa4414884841d03d5442662d8449220f13cc65e41eb954207aa882d0fd1765440e2549004a20313dc64950ff85620aac07750fda0f243aa87dc5dd11a543de0218e3aa1eb392c52141198c1e0462876c57d0b9d43ae27e8b9a950b28ec542819f00fa2e42542ca3b033e2e445428f5917693bee0b981549c8315ac85b4e318086290a705c2251c6104de20e8136948710746b041218e621d541a1410b8242035c085471b8e36290c6cc8a1d144a0ffc5714a1d88060ff450e4d99888a3bea521c71b07f6010c5218d99148d290e31b863507f6010c1fb83fd148602cc3b84a45844a390238dc71b1c1629148758a2107fe2b7c1e4804f0062373a875c3fb00863666059802b1b31382e20183fd14222a7402183c91b9e00ac51d471b8e36382c87590eca1e30ffc6594fc38ad63f0a877c78b0b2943b61e78cb307fe3592875d07921d507ee0ef81faa1d7382c5d950e9802637ca86ed0050ea1382e1fe84030e362d0470590798166404e02187709c170ff45d8871b809e41e47b68cbd09e6316a0bac233063605d47f690131c16025a378c71b0de1436e06c817101d542de03e8a84a15312d485b5079a0f2100c0278f6d2127) (ReplayFast.packedGroup 6 0x6d610c8357047d029e0308195034e0fb403f80cf09ee0064025857321e2316c0258037001e005c030802920be1b1c39886bf04d2089c03f8da31bb6016c70c845d15422a9408680ef06d209cc053826b115a0b7c0da82f5117909ce45d8273117a0d7c1dc457380c206540d3807f019e09a42258a251442099c2c08df3043237ec1c8823f05be0af41a6864502620c2227bc061034e01fc0678dc683d7183c17282b91ae604520d3c1eb034e065403083ed0826111402183f50a7243441f9847f1ee6366455084f70052417c65e86c3077e38c4107819f0a5733047208c2c89ef41cc69a44cf899e08620d3c1a7032a316a0d3c1a7032a13da27cc15b185913de27c8cc2899f0c6c11f41a780c206541f681a700ae01fc87b8cbd089237ec1208cc1099e32ca0d3c195197a069c0d48e3109b32a845528e4a899f00a482f86cb0f261c0c3c582270ad616e480082e904ee16dc13a86490a561ed410244ab8ae612ac37a43ed832a32fa1b4c369047d06561f68403032a2cec1f683fb008629d403083ed07f6065426784d9077e16ec3a387630d961e4c361844500860fd4293807909ee2eac63644f7832a136427b87468ec73fe462947479ee6338463445bb9ee6337c27b8c6a89b3010c0ca83ed07f629d41fe876318c9133e86883ed07fa065464741998c3a14920cac06107da0ff420183fb005201e41df8ae5032a0664027844507ea149c592822720be1b2c361878b0f261edc2dd84f509b213d43a38445009e0fd429383f308e20efc26744d98482178c5c244cf9a6a06040c784d9099e40145c244d989b2107c25685b5165d16ee2dd856b200a12fc2c847b7888a0fec02787b6964b0fec1fe819508062d1a0ccc06107da0fec1fe8ae5032a100c5a041958052010c05c813300ea07f40ca84451b320fcc3d88fd308fe06641208b25044e1c06380905e964b2abc725419583fa04cc05c8043005232dc113905f0d961c0c13a8241015206640ca820f153a2922572c06107da100c1fd802900fe2e5482f86cb0f262b940678b25009e11141fa8fd321a2149c12085e3166e13dc2dd4ae580c200a45ca905f0d961e4c36183ed07f601e41df8043164a11147b983f50a4e2f1462e8bab21a23dcc5724bc589ee3dcc2808cc8975715ac80284cf0b692c961f683fd164a31625cac3ed07fa100c5ca8b6d166a3dbc27b8b7a972b0fb41fe8cb71ee6331427b8c5e96b707f452143ed80c20fb45ad8c9496a72d4c227471b80f200ec7e2844f0e3616247d84b5d8a4e16da5adc02900f20efc2278c8916a71d4c362872f010241941ea858909861c4a3b1c50119b10fb60308029165a0fb22ddcf6f16f90fb63b18b5307da11140278b5b1996113c3ab87510f261d1c8388cc51842104429383f308e244442dd85b50482107c69a818109b12d6e86883ed83622d1c65b83ed089d2d5e17a82de8ec707ac3b18b571ee644025abc06100522cb45a9c061089e1d4c3628ff918bd1d8e030876316a6323c6448079077e3f142278e590b121d4437a84a11e8a314c0ad85ab18512d4e8878c6a8ec701840148763165b40b482f4b258a0232ea3b1ccb700c201e472c816518bd1c4615682af1be517b6322849c87cb40646f541db857a03b2048c763012101861f280610bda076c388876318592bfe3c58f508e23076c03085ed07ca024461641db8bda00c403e80610bda02d438883e5077e076c2548c9120ea3274338822515fd076e03085ed016a076c2258dfe83b701841f281db031e30b20edc5ed0062018438885ed07ca076c254807d016a0efc0bb9075193a19c4047822115ff3f0c66041db80c217b413380b504d2112c0cc80ad002e2bfc592811f02ee03a489481da964b18d431985d30852355257fc2ab02562bf60bb80e88e230f9465f467d8892066c05845ed97660f9603083bf0cfa0f941fd840307fa17b405a8afd001e00ac3b18fad169e2d545928b53184243447e9807d095a1c4257ec0b5012243645928b4f16aa01f4027844521a241747e983f51dda1c465ab82410a4e15ac38845ed806217b41fe840307f602d41df809121b22bf457f907509de2cb257fd0d9012202d482e8b6f165241d42b5910916b61e1c5224afd88060fec86c83fd224117b620183fd07f602d46e490d9016a2f121f2c0610cfa0f942f688a189f632622f6c0310bda2d74277844f016a41d40488f0b0eaa1afc3ab8703016a066c7d68fe91c6a00dc1208221206a389c13b45ed8bda13ec67145ed806217b23b1c00f002202d40c7816d21ad17b62778b5d077e009c05a907501222e5468a8aff15fa313c673844f00fa12a40b087530ea21d5437a872f0e721afc2b885731c46118422f85ed02ee1d8c45090c70822341a5cac0b503363eb47f48e35006e0904110844f201a1d541ce81d90d7e381a5aecb5d1bea013c27785ad196a00ec38d4b5d816a066c7d68037089e009c3aa86bf00b604345d5471b804e395c3a987510eaa1cbc39c86bf1c463b7c1ea40ab8156005c07482f503a10f96030867d07ca2cec0308b950cf90f961f2871b225a2d7405a8f0d0056024486c841320ea13bc71f8c44a25b2e54890cb6d20ba3a562778b7a8e370f9405a871b178b099c7e98b4087cb2f145ca83e516bb00c405a809120ea44b474a4b2d96ba2df45968225224138d605a80930846)))) (q (q (ReplayFast.packedGroup 6 0x2b7e5bb8a21144a3bc250ecd0315c62b7c7784a1986121db4735829d1cea100c1fe8b6f143a286477843098eda39ac14e8cd9061235f42788b7307fe39d467f4d7d9cd63dbc1d98d6595be0ffc51043b3817a3fa412c819b22563eb4026844907650c2627884030ad639ac14e80bd00f20efc335906d0f0e1d2480284a106122d12695c2f11af90ece08f8ed707663f02673c5e30f2634aa3b6c29d017a33643b680291aca36c266ccce71cd60a7411082291a9e13c466c4d65991235926d8cc851981336665a8cbd168a3364671c1fd20f51db6335802900f20efc2b5906d1b9a1e1c0ac815f1cf6338c27d876d185935ce6f0801904ba422477882ad1be535965528aa11de1353e05e82511fd1339e73a829c99c7322465e4cd9817a327c1d882510529314e0c98d8e96a7094c1168296853b39ac66c8c53053a2d0c1ff8b5299c308b472a4cd9853a100c1fe8c531cd60fcc5a04c6da1de1b2a629ccd918a600a404186cb0f1639ac5a48c6d1695337e292856295ff2bfc3654cd9853a314c201802901061b2c3c58cc1198631b6335906c80df00640374c5384420a746368c5280df004c0374c6d98da0fec1e78e6b1aca430c5a04c6d87fe100c1fd90c31965314e1148c53193a314c14e8403045231b264ac49f002e15041fa4c6d9cd62cf2635c04907ed31960ce84e498a70a74629829d07f6398c6328c69969613ec5a14ab58a662ad2632c3fb077e100c01c83ff19822a945508cb30ad60dc40958c2d0e9e32f47b6847b00320144029849d21be441a629cbf7080639ac58c4c4583ae02025e2c56b0cd61632315c0391e56376c08681fd03a218ac14a47638c66172a1b8c5ab08620dc23a3c22917e11c6e15e82de853b0efc14e80c50e8e08a43b18b1917ee2fc427bc4f7157212842d584a917b913de5fe871b09ed2ae603c8a91a1ba113a3b1c747053a03140148ab903c61d8c1148a9315222eae5d5844e96a70fcc65941e3845232745518a9f005201e41df87150d8a1cbc04083d507a6144c28885890e26114c0f14ab9805201e41df8b5316851d8e1d887630bb2113c87287530eae1d443aa872f0f261b3c35f83d51fe216241868ab897571d443aa86cf172b1afc7f847158d7a1b447f841e380722a8c54f8713094216ac616813d027e12bc7da800d03bb1c540f181dc8e8f2e5414e802901061b1c35f86b30a1e03141378c8516862a7c55180391bb62c940eb81fd0daf1764597857319650a7614e8bab1cd61b5c3a38abb89f62d2a36bce6b15760ec41378029154a2a7c5518cc315422d0c2108cc103ae3f8c09586d702f230b4103820b1ce6074255dc229193a1d1c59e429d97560a740d880291cd6330c0418b4b157e2aec827429d975609bc0148c85053a2c947358b4291ab08b414a429d80522eac64285ad0bb239ac09588d5193a0ec40bc81d103020a740fe8db116850a7614e8241178a37b46979022978b00a46428b4291ab39ac0148c8504de19b41938587077a2d0c6f6857311aa10446594421845a10825d5c02900f20efc7358b95044208a458c8bf717e20ec42108bfd0ad6113c3a986c50e5e1c4c261ce1f09860f4a210c5d908412e566448bf6970b10444694b5d8a1e29b2597c4111e3d1b5e1148c9d02f20ec45508aa3153e2a94110826f00520a7c14a85d90482093c1268cc10dae047c0eb868303a232f40c98fe318592b562d58b228e8f00a43a38229044200a4807824105320a542ec83b1089e43943a987570ea21d5439787930d9e1afc1ea8ff10b120c3456a4b25805237b454f8aa303ae3302572cded1c923caa324c1d71bd902863248221053e0a6c0fe8241014116ee0c9816f0636385a0ebc0390d861b1c36786bf013634ec2dd805a814300e47aa8ddb02b21aec0eb86cf014119260148ded00721b0c36386cf0d7e016c02e810d03fa192202fc22102b2017a53aca0f02ad22ee3278e8c915b3f9422747b78ac2149c7fe47b59cd62c723cec1691eed1dce0c08d8e8daf00e42b586d68ec70884014900f04820a5c3a3c1fd20fd14262b385650a121492324c1d9053a18ae0c08241204516ee07b838304921e722b9c02913f913de5fa83f3888614d46a540a1830202821f6c13108da127a1b4c04f07e50c36315862d0b69069e10f8e151c5d06562938562814f10546594061832a3244053804f00c200a41f6905f0d961e4c186856b1842149c73780a71ede018401483ed20be0c342d686c3034e06541df8d35031e14ac65e430d814e06548688cc0834f029c0d3819500c200a403f80cf1fa6090465f905f0d961e4c186856b009e2d74610430d80c200a40ca81a7014e01fc0678cbf20be1b2c38182271fa609041868c7d0ee6344a186c061034e029c03f80cf1a9d0c26224819b20363fa2053c06100520fb482f86c70e621afc36180a7034e065403c8b4319662a7c5518cc1060715ac18640a7814e112c2d683ed032a0c2409582670b0232cc030802920be1b1c39886bf0d86089c03f8079077e0ffc01d826b0d66368c54f8aa303fe117427b8369002e003c00c80ef0606386227bc51300760ffc39c841f1fce114489343698cfa02c465e818f216e30b2184c1a7032a2d0a181c369043109ce322830884d70ffc72940a780c2069c03f80cf04d2029c108830305ee099c2c08dc7002e003c00c80e91be6) (q (ReplayFast.packedGroup 6 0x289452e81fd202a359a52ec2970482057c52e4a25876205e439b86c10e5a1b3c1b883d7144a06045d54a5d9b3e2caa52dc72f0b122ab2503c15f18911ca6794807f018e00a41ea87310eaa10862278a5b06e2057c5ef41d78902139209fc58915a9017e11081d700be04fc14285db08421bf662d84fb18c510861d88be0850b162401486d7197d04fe0eb805f027e176c110850f1f7e16ac394889e827f162462f83b10b122acc1378371084204fc665405f80be29742ed8be302f2229a02fc50f04420a142ed8fbf0a0e017c503837102be2c52283c15f0b562f6a02fc22102b20ec42ed85a31f7e00a42d586fd07a61cdc360805e850b16242838bea83af143c1108589005201fc06381d70efe316414280810d8a2ab65588aad0e2a2d1a142c2210a1e1dfc28782210b120a140af8c3098b30884287877f14bb16245fd477f8bb61dfa0ebca5d03ad2f86634802901021b0c3678f5503fa2c9677e82968dcf2fdc2b8c4fb17fd075e1df879908ba01fc06383b102f2143c110828503ae1b9c2b88b248dcf0884287807f018e0a141df879908ba05e42c4857117f5075e110850f00fe031c142802901021b143a983bf0f3205e4373845d0b1200a413781d70ae3176c2b885a283af2ac455681d7168d2eae01c902300ba09040fe829694cf1194300472995ee143c11085a302f2088415080290e520f4c397871502be299a592c589168e332c2ec83f30b022d4c65b8e8303fa1aec7294af782be2c8a52ec07f018e143c110828514ba057c6194a5d82be13ec616472984421bf2142c3710a5618d4318827f050a157a37ec45d0ae304ac115c57b01da378c10e801d0455141e52e837102be2f82115c01301d504fe01483bf00f208ac5588aad18622d1c37e80390e2a1ca439783d30c2214542838571001a04fc3894ad5889e30523b0cffd1fee3e0469881e91b361d8408e47b7883a42122c4c1dd0176077420e85890bb22bdc56a81dd041a00a404186b30d86143c0538bf70e721eda2c4c58915aa2bdc01480830d961e2c5924b5797ee3ff46594b25998232743b68cc295ef2b5464449ff825e27fa4fec34701dd095e12b89fc95ab0a742c48229193a08a453bc4fd18a916260ee8589017702ec8094a1d874e398250cc6350c6215922c4ca19045a162401480830d861b3c53b8bf7143a32cc7998d31185a09042954a1d943a077253bc589191128761068a1e9433077414e872293fb096c16f474799821cfe2ec825305311626014829d03ba1c8c1df807902ca020479486c30d8a16243a9844f0dea128425485ab18591c8e1068a7d14f2290c0978019008e011486f82df057a0eb413946e7889e2fda36bcfa5089d19261a583b68ae7347414c44c39ae2086a257c2ab16ad12b604186c30d9e2b940db8dca8607094c70141e39caa006469141dd83ba2d0c0f181dd095a094401480830d8e1cc435f86c31b4612bc2618303197913e616082bd06120b7a261c1dd005212b404181e304a212bc69a8cb30d8609bc03c83bf0e4615ca181c0291a6a32cc01d805b021a2a945518a9f154211742248af708ca02c400b800f009a03bc1818cc10bb2352c3b7879f0a621a347a98d62860701e418144af83ba00a4256808303c609bc2578cc113fa15b2257c4af03ba00a425680830d86078c1df856b0986192465e44c380f239ea256c4af03ba078c01482210452327426181fd040e082c12884ad1a6a32cc13586bd0d8a14ac27c8080895b2a9455080790302067c7ac8c2d197a056c25686e6898707740f184af045232741108aa1154a0944261844b0bb2352c2c08e550ede2d4c29b821b00320eb47ad8d70898709441148c9d044200a466084c30892192469a80b11966006486f8219042e10d42c2831b0d2230b4276815b08e202047f387390d8519260148079077e068c616815b0102440c36144c3845232741108029077e32f4261852b8b5610d478244c3985a14ac0ad8ecc895f077414e8c5a83bb07742618c89095e1924114822100f22cf45a0858121f22c8c0ad8e588c93192425744c383ba130c1f98029190a192601483bf045201e459e87471691130e0ee84af853a2cc2184c68d08ca43b20eecc8903c60c2427e822904420a741378c5918aa00ec0ee857318c2387c2258d4b1caa0564293801d0026438439d873f0e5e1b0470c41dd807600a403c83bf1572113c72d8fc50ea61d443aa85130a221cbc35f81dd07a50c2627e829d00520efc1f98c611572113c3a986c50e5e130a0eec453094229ec53b805d0b56307c09f84af03ba1ab20f1c30903c62d0a27bc411117d078e1848bf703c600a401c8ded0d8e1afc02e81fd0d66143c1378a9f15462c9432486d6861300a418484f7190a0a7401483bf045208845988b3d14322d242c083f321f22d047998b22943301e43a3c56b089e1d4c3628713010212840ad8ad489ef2c64184c029190a0c2414e802909ee113c3a987510eaa1b1436786bf1c3e372c0d98f2a89ef29dc53d8baa861332241df84f70e8d0a76735829d017a28647e98a1d06122b7e56f8d0507fe2de256fc3fd08062dc250ece6b143a2b7a571c2ad055e087a56fc3091912330a50ec22904420c2414e80bd14323f4c71e829503fa2d2c661907b19752866128829c8edb19b483643099cd60a743b6830914322b7c1ff8e751439) (ReplayFast.packedGroup 6 0x3212541c11118b529c6884875094cf0e6c28f8b468223044427e8a828b270ff42c441119aa204421cdc03508d6105c1f0411189fa04441cd8ebd19510e6e5d98a930b2601e41e08a67073609441168fb90a561b0c6248d2d09521bd42b48e4f0dae086c2118019061602c40c0814294cf15ac01a802500f2393c2358417084e10a41f085190a42094411685ab15c6086c0b2830b063a02043618e790f4e29c45338c468b272ecc64e8a93197e058c012822901021b2c3c5856b006a11ac20b83e10a1e19c42c94a93995204466a884fd0221293e00e8013203a2962088c11107fe02ec5d981dd149e32fa088c4fd004e0ffc01d83c1017609bc64e8bb303ba058c3cc8fe11e521b0c36386110e721afc8308ddb0222016a541c0bb168529be25a81a31f4529ae29381fd0abd29762bd8f008a0b10e428f85db14b6118c2824a5b8872105c79f4a5987aa295c287835b0b45295e1ea83d30a1e11742d18de301e1294673f819e949f08e401d83ff0bb627f43a3801d002605947948fe10a1e1b1c2d186bf0e620d6c70c4a2581b23bea511c02f083243624ffc2510a5527f61188a6a9357106485249a78452326a46ac4270d02138a460c4491f191d1e1288ef68e6f13f42778ba28e53059444f472384a2235238ac6310c6a17bc2fc8cde8daf08b410c46c18bee35aa2bac575193912ae0b4815f1875126e7cc815488eb05a40b28c708737059463d436d83c214fa142cfdf03ea0b7a087c61108be3792050c15f0eed01b67348a6880bf0284036805f06d9028603685db00be01fc05080c704622302050c06d0956017c36b8da3014211742ed802901061b0c36386cf0e721cc41ea850f021e2da47fe8ff71f02140c07e81810d8204ac22e847116f2288c043828509e21d743238eff09350a160bc83b103a9043e09586b916e613c45bc40a18bb600a46f686c70e620f5428780a10d8103e617780391b3e026c0f28284814300a46f686c30e721b142ed808704de0284087809d1bda1b0c6d180290d8e1cc41ea861115ca1afc80a82ef0d9e06c468284f101f2045c36e86e50eb61eb423a863d0462268c4d5848b134d043e3168ffd15c102860148ae5021a368c6f686c30d9e1b1c35f873107aa143c38a85db202a07f47d9845d08221ae459785670ac21a3c32086450a7219ec08785ff0cb2368c22e802915ca043424c847f05be0eac05081bf049e0e6a38ac5db005240540fe823907622c9236bc05f19111b0611885a28d73104485a4575994a140427a8c6e895701b402f836d0955147610685db04722a0a1b6c0290106368c363845d0e620f54287836d041a176c016841d025e290c2b3801713f90db66d1845d0052020c363873107aa143c10685db0472168c016812f1486005c077836d01d5141611c85a30cea3c1a255c05f09562fdc27e802901061b143a9851c8957017c6d1802901061b1c39883d50c221afc36187391a5a01b404383bf00f206c42ba8c89163a2964605803b1ca6117c02d82ef0d82304c3d38fe720c2141407d81e7022e1b743bd86b90956366a360c2ef036213346ae8bdf0952057c06981170dba1d6c31f8fe68c5713ec59045758256368c22e8411216a322460984f1183114762278be8854337b401484ad209d0a1607b83831add01b602f806c827f077c10f406d805216246428cbe80bf0a1402f82a1041a176c1108029027e01b40b18f290102143c361873909fa13cc65e8f73083a39945ab406d8442176c37e820d00d904fe52a8a5717ee04fc27e8be2827f00b40628127027d0a8602f82850dce01fc28e81b102c6031c0148221054209bc27e8b4315463d5462281fd0e8d147602f828504421b9c0b482a118d200a404086c514b600a482784fb157d0a1602f816905090d5600e801301d10d2606c829582d603a2115c15f184d017e02f8295069208340168221077e14742ed822b02b21e64794845d0a1e168c1b689fe8457176c016822100520efc0b287991e52020422e850f0d8e168c398822b01b20f541e9850f08ba3efc2d1815506aa03c2115c12f045514762c4851789fa32fa14ac29500bd108625a85aa852b0a5414fc507193901b60168029018a049c14c806d048200dc69d86d10d8a1cbc04083d302b2117472f4295841a08842c4829f052a176c5418c5a852b00b463d8aed15e205e4062812707620a5403681d1002e011c0228395025a0b7a14fc29f044208342ed8a830e450a7e01486d7041a1edc10682210b1203140af8c27148616ac18d8019086a087209fc06d1c420a7a02fc05f027e0d2664e8501194904fe03f81b1018e162437384fd197e04fc27f8b78827f176c1108029077e059479480810f323d5428786c708ba07f42d186bf053e3cac1b383610691017e02f8bf1027e108459e450789f63292210c221054200a454987150d8a1cbc2ba8080827f1624650405f80be1ca409f8421144a176c01483d50e6e1b0439686cf0442145c2838b328a2f176c0148b390a0f40547c78d9e884300a41ea87310eaa1624210844f18f5108601483d50e6e1b0439686cf044216240bc83b10c5640745ba413f80520f543988755027e176c1108f290842294452785071f7e3e840af85170a3a19cc7798bda8e5301fc0638a250e51296e5518714944b00a41ea8f2914b6176c1d887370d821cb4367822114de))) (q (q (ReplayFast.packedGroup 6 0x243648684d11229389e32c8fd49147236426288a291b322ac26388d89c4315ac6e84e0981c64352703c1331cd9380e0998f789a0701d46108e511a0537fe7ca80ee9bf700a47848f369bf3004c7574df5823e17b26f5c2531c55378e19790ae9173084445c4de188d641326cec02902d236726a4c44b1a91377e57f808494d30d9c1de49e58af6086a331c66314d105f60be89e485970b5c165821089d705f42754c65887a00c4773453388f61104095846508223db435c8e9f093a11b429986450c023cec2598c649bb701e472c4dc9804a3b047fe4dc78aee111c7804db1956a3b42629c4b518a5357e0198c6b0876111c6374d5b884e31ba638c645200d31be1e38f831d5131ae2148c7093cb10f411e8f2093c32a740af90509353079413882028d3b0bdc34e497785560bdc16f497586fe357a350c323034d103e207897509a225da207c4d309aa26a21f6c3ed13c21a844f240718092103c0178ebb00e212242a18c6a8d3310f46374643809e3f4c33e80ce87db1a0434c41e384ce078a130c64307d907ee13081fa87af08d41eb4aaf89fa2a9a3cdcd99155d0a5614a879a8ca303646ad438187021942169c02d05a50f9622383e4821701140854d9181723642613c581184d2a1e52b8a8695db0abc5764da1888e3a226c4c51320c535f632d84369adf063c05e87b09ad7102c095846b2169359e01a812b08d634a23b0c6cf0e721d826a5c41321493516061817700623a62691c4d3193d340e6108e7c99bf112c05a82691b423b5a66cc3c1200928d60af81831cee1b0c51a8fb6834b069419090a8999700cc7a44c9b889e3ea47954c718afe3aa22b9cddf009609742ec906b0ae512b601284ac98df08dc2bd8093086e004c082821c98c31cac0078f4898b30e946524c558ad64002622c3ff1d0530ee23183dc984f08b487c4c238cd619c46524c2180223aca605c67706e528062e283970d211a9e7a290248d33278434c86a18d421a9a34cc69913c51a9e3538a0097c309f417e8f0e97b7089c646405d80ba03e479544eb846613aa0b1c4b902c52eae03080c89747409c70b4b9f80623c725cec031171f05dc78e4b5780520efc03c84a90dea1b0c54e4b39804a1b1454e4b31834613a2467c3bd0772233a597c15f1c3d2c960c18f80962b05dc5744afd8176017a574c0bf1ab12b5e15c870b04092b5664682231935259e54585ce8af325ac34f89668a1b15e42864abf84ce03ca328c65106212ae60bb80cc955f11147c24a9d82be020254bcfa721c129e61c683870cc9141e027844507e905063748140852b00b415582b1024e0a52157c2af0a0e2a5a52ac2ab056236222c4c02d1a890abe5578589055d1596208856494230aac158803115f9159629a8564855f0abc5578a110806009c52c8a3b14f232123ccc17b20cd1d96201844f1f563a4a157c02d14ae0abc3b28a5485a7049c87f42af955e296452b812721fe117415882ab01d205643cc83fd153a105404c82d305a20aba3ccc3bf0f3228ea558c0bb00c1141e01a8a570256141a388c2410e210abe2bd826d15c50ab615782ad1e052a0e2258d231bf202ba53dc4390a3e168253cc22114df0abc1568ff28543100c1504a6585a60b4415782ad042e08742c0826c94b30abc1568ff4883f107c2654a5789fa29e2529c20d148528d60008a3494a334bc7f04a4f80823ccc51ac0031e8d27fe7048156913f11ac567476d88762b7216ac2d105aa0ab4158814f1f32294a371cf9d0d85198620880548b130abc15682311fe514e6201805e8a5700d4011450788d643fa25ec4030dc50da612e844b0aee175c2e6431f80c208f46e24089811208fa088c4fd0221096600280092009048620185888223044465981211ede02ec2798b7282c7036418f8efa82432ecc7b780250242059404086cb0f16102c235803507c2143c5e281dc824300942b58587087e04840b280810d8613fc12c4121804a0484040808302c608844ff8c9c824315ac03c86c30a0e1b2c3c5804f184214e46cc844508220da423f81210c8a11e429980d907920fb430084b9086e198477d8c9d097a0772283cae915ae0efc73d44bd84521db212ccd0d19e631341df90b68457189430041dd89e63432090c19f05be096405841119aa2044405d8b31024204440ee8a83155a088425e850704a23af4295822b1cb5141e20083c11572396c25085ab113d12f675e8c5f045231520eec1111735051e836878b0eae395a090ca83022207740908147044212f4128852b0a0e308c4cec15f1cb5141e11082510a5600942008c5f0bb627f45278746897b051c1108401174a2e7c2ed802714ca27f43a3801d0026447c52c414788020f045568ba5173e176c11c802704a229944fe8747171e0074009807d0952296439687390dea43842d7899c8243077454181110242317c62b80870a0e01e420083c114f605a470f87991e5212f4361861108be379437a4121946a08840ee8a83080204445d28b9f0bb6009c12889fd0e8e007400c801303be051c0bf812114ad28d60ee8a8302222ab45ce8ba5173e176c128823113fa1d1c00e80190026077c0a3817f1c7224aa0a3ca37146a10040a3872d0e723f9c277847114de2e8a0a3c0271c460f5422e850f0efe02c40a38a50955b009486041dd9506100408880bb1736077462b4a93804a) (ReplayFast.packedGroup 6 0xd42bd8ec50872147c1ef83e30b4a16a423385470ce64472031c063019d198625984e28c9f03ec08d410980b2044a081c109020506de07b81b720ad0816309904504090d6e1ad8f928be70ffc02f45d1839a278a2c4c15b0306226a2bfc41711a515860128dd687f3111402790430a8e0fe2257c7af1bd9115655084fb157909ae01280831c9209aa1bdc40320fd09662b587870e920c343c687050d9e091c68d8d3f013e09dc174837b04b2135c379864f0f710ac615582b10b1109f61238ea6842f05ec6ac420389be0e6408386930bfa120a0fac72b001e103475584290afe0f741ef84551ce1038e20180270072113c7e58c9b20fe1d440f282ef0d9e038c4d440e5880200e42278fcb193641f43a881e505de1b3c10180e381361bdc06ec38301ee1c3a034c403193501560728055039e03740718069042e07d2072c05506be0d84072827c83eb18941ae834b055607d425783891e2e385410d8525074f10a42c28ea885f31994708421187120a041dd41ed87120a0c1dd41678aee259a06fc65d1a8501a6072805506be0d7417c80e3042207b403481cf06960eec1c4816680d301541ae835f01c607b404b8425042201a41f080df051e1c541d341ed83da08440e78b9b093713fc5dd43a780d201541d3828f052612bc5408560885f00ac04742d7819e2ac406541ed842210bc03480df00aa0d741a582f901c6037416b8067051e07b216bc35d06960b5c2b18567093638ac2ee42d785560e9c14982d6885f01541b0835f04fa18c402a835d0696038c06e85d1074e10ba2e8c12f039e01fc067406980aa0d7c1b0827d00d2038c02a835d01ba0d2c1d3828f05263ecc217c1f5095d085e53e84ff158101a602a835d06be0d2c17c8211039e038c1dd838902ce01a2108c05506c20d7c13e41f5885e077c0fa821683db08440f6842e8b4728940b18ef2885f077c843821c85af159c693855c82a700ac6e240df825e037a031c0cb00c602c206fc2d7122e01541b0835d1fde0d7c1a585a3039e07141d48153085e12bc318863701be29cc58185f30ba1168e02a836106ba168c1af80e504fa0a4c33042d780aa0d841ae82d70b460d2c14189e48cc305f4067427d84fa228a2f9c5f30cc204ec35288aa8cc31a9446545f38d4a22d22e8c8a9119204ec45945a1884a10cc2d443e388720f8a16bc2f905ae04ac1dd442f885e067c53184e886270dfc18945758fda008a034c0690ae915e6215908a8aeb073c067450b85e20794102436d84e217ca1a0c6a50d3625ba19ac01d043d0b0e21e85a082cf059c04b405580aa04ac1dc427d82b2132446c4255866e0a620cfc423084e13a206fc0df116e134445740df89a6135446d405585f215d424b8f9500aa0a0c13e849b0abd015602a82d712b1015612a8a3708520d0451b825508520154143821a80ab245c12a84290846173c2ba842505f201547ca84971c12157c28584110a7d01960e2838b035901562bc857500ca125c06f819f00aa09bc51b80e505f20b0c568812b0bde180c45285d105120db419a80b70cc11746095836d05f20b0c2f788a50aea019412a84230ba202bc33048a5871207d42574579803209542148a371c5d0d06145821a84ab15e4148828305160be4161860315a20d1c06f8255033e01542ba826f146e039419ac5d1091a04ac81f838d123a0cd41a084c512da17cc49b489d8d3e25c2126c24d03be421c10f4579868e037c02a85750ba21234095903f071a15e448684e71991103e604805f17190db616b903e85331a9465242559aa60a240718096833f28dc06f85d12165059e214821a80ab05640b380550526095451b85d12166067a12ac0e3011d067e17c8a3700aa067c141816717260eac25781df042d067e2f782c280ab067c17c8f9500a9067e0b38159146e0be4155828f0586038c2f7808f081e347202ac57500aa125c2af40559f66059c0ac8575146e126c14c81cf00d21044071819f012e02dc211842508522a0448b80550b9e0db4704419f81ba056417c82ab1726031c8598155033e10c454041678256056451b8167084e095406e815484ab08bc5c94167851205640b38d531725059e0ac8a3705f20aac06e8d53081e059c12a84ae8be70794695457585f20b0c44e88a50be6186c312828b05220a0c51b85d90ac604ac81f82d7042e14fc00c8f6d0ae9227645285ef0c421894071828b0526037c04780e507c203741418a3705f20aac44e840f095e245412ad0b302aa071412a8922922b22943108625146e037c07280e307c20a4c1458283011e22740958b92913b250c493889d13ca2452493c92907a20cd248accad134e2eba19ac927128a0cd44ab48a5a19a189430d9041219a189407280e307c2037c30d86210bde28dc1558567050e34742d1808f081e22941de891512d219bc6728ca0922b0ef46528cfb122a2f0212ac42d04a9250e4a98943066a2492491c38b03552476273890d193d245e319838d095d126e1c4863503ee12ba0d5c14f0355103e1c583ab21662e4a1a0c341123a248c19a89168683139c5cc840f06820ccc4cc414f8936053a494c95f128e0cd44944a8183e62a02717c27d043d2b96010821e950307e47044a41804a2b9251bc38712b304ac81f4915845219c44964167922a28dc0b38a40922b05940b48a80921b243426a84d312b1)) (q (ReplayFast.packedGroup 6 0x1714149838d08ee09541a6836302320ebc31984550c0a36ec045843f0b061804240813f05bd18162ce8dba89c30e34348865b22320a4c23b825506c6028c0898119075e18cc22a85dd0b3a08f421b84dd0892032473082e1821643d2151c2e5123224c440189328533184c307860b12be15344b641ab85ca42aa08cc293071a0d54442411384aa08cc14980a304aa032c3ca85c51505028e12a8363069a0e3414981c707760b3c08980a3035622bc00f84db1b76022c06540a3822617140e3838d05260eec167835504aa0d8c1a684770c66028c08c869309b60a644428dba8533022c06790e905fa0b3422a81368367184c56b41198b8a197434384e082270e34149835504aa0d8c23b8691110a0462052c38d0526044c0e383bb059a06cc2e280a504d906ce0d98113038e0e3414983bb05c20b3c1aa825506ca0d8c1a6832708ee0a6432e82a3223213860d68155066f00746f942a385260e3408981c7077606cc1708255069a0c9c23b8687023235e441a42998d26137c14c82b711e90a666bc8939137206ec07d829883670e341498113038e0eec180835504aa0d8c1a6832708ee26f447e894b03661a4c26684df13a606ec2f041b384aa0c9c1c682930226071c1dd82e1060211dc1a689bd06ca277c307835506c60ae4383877b109a0bf44cb82cd059e17ec32e865b12ca276408c85ad0d0e36ec3ba81af035a022c4ea80a302aa033c2a7801100e5046632d865d052644642708958822709541b28363069a0c9c149838d08ee0cdc3f98119137a261c4a589df05460b940d980f721561c1c38686b70226015c30285fb0cba196c3cb89b5058a27642df8fcd12ca0b340fc85dd1aea19f411e80c88f2f095414985c50f2b08d42ee460594021a444da85bf13b20b16316860482331fcc149838d04aa0d941b1834d064e11dc08c854d0aae15543ca82c7058a03dc4bc89731302260c02c82048f2b0c042aa85570a9a0a4c6ba81b10f2e1e5449c479791ce1e5c41f86130c1e275a3cbc2e50f2e2732473c2e513261e5e3cb90ae907f0b94401c1e700b22b5a08cc5570aaa15144ca89cf137626144ed805901ee04623f9c255069a0a4c1c6835506c6239c1b284c911fd0a6617982990f2b13244df4337871a0a4c1aa83368c0b07a406e4355839e34da19bc255069a0a4c1c68477066e0b9c17988f4866f09541b28363069a0c9c149838d08ee0d5419b8d7911e90cde19b8d7912f10cde0d980f705320cda1aac2b712710a663058d9284ab0a4c1c68477207a0ed46d98da50362073c0e382e1122a0d5432982550532242c30289391246239a302c605125223d2302c0f7123a0cde4df8605128618f214cc94b0992277a12ac7f306aa1974149838d08ee36146d2903d039e071c48a83b505c236cc12a82991006446214cc6530d0e18b42ee85870b320a64490891112ba24fc47681e70a06184c38b87790a290a6614f8337065e272a12ac7f305260e346c28477076a0b341aa865d0cb6194c6d2903d039e071c48a82e1107e44644ab84cd122a06c447b84490bba09b42cc825505320a7c19b832f11f10a6647788e506620ada12ac2a50c5a095414c837f01ee1e5438787a10c7a36dc303893a8f2b079c0f489188e2f03dc38b425592061e54493825492070b1c0f381e9123a263a47bc437110b007c00a80e8907f1974401c5c50b86244c70047f385260e3423b83b5059a0d542fd865d0cb625943298da5207a073c0e3891505c206c46d98803107e17142e189130fe610da41fc293071a11dc6d98d851b4a40f40d881cf038e0ed41708915059a0d542fd865d0cb625944018653223213342ee859d0fe610dc26e844904da22144a3883f120617844fa488592f623dc4c8483f928e35e23f9c7f3110a221c41f83371af125962df8fcd0a7e0f242208959886e255e2ce85dc928f0cbc1988964928b360431e4929925223fa4a1cd7f022d242e4bc89871216262419f8d78926f1dd43be87091dc50d56149838d1b4a40f40e78a010d22071c48a835492531a9419f8ca486ab16f41c6847706aa087a489c08b0b3a381214cc91320160a62493c32f1af123ee6bb8db684ab09544bf48f79362271c49e88f703ca1e52401c803137623ec4ec892381ee247630581170dbe1c2415d49158cbe35c469286911bde12d400f89151b75200e40189850cbe35c469286911e4e2456045859d047d11de17a835d076907de2e481f70b9d03fe24f84990c8211da032c0ff00c9243674982471ecd236e0fd81368e6b18dc39a48d98052417a469c19b03a914ee209853b2101232e2ea8fc891931b3c2b586f5001234fa1f8c6370c6a0fc245bd05f1a5e34fa45ac5d71f91146e28d8dc69167169c339c6730cea384212fc1df04be42ea082c2370af6112c13390bb0436006401080b1020a1ee2452c0b50f311c7e21e803102e2424445280cc8ddf0dfc6d6818b0dde1c7a457c38b035d22a60b783d6914b08ec6e248a3844e3d443c3878d0d9e1b3469f800120bd226e201901c80db01b42d347ed82e22e7a127c321049e27fa3dcc57b087a10da38ac64d06251bde1b183b682830504368453d863608740f085a283e307c413643f580a614f41fa46f3897e31522d2cfab0685096612387870f1a09643a487051a361a8c13b4573848e3ae22a3c65d0b9d119e225857287c7) (ReplayFast.packedGroup 6 0xae40148287086610c4212802108563264163804106260b3c0ac81bf1fc23cbc36186cf1a6235041208d131c0208641ab8e8b086210ac6268d25030e13a468642cf86260b3c11e82c70082326415c8029086610c421280210856007c18a8fe11e5e1b0c0c086cf02a234c46a08c4d0482344c0c38e0104323434274909f03a90c561898169193a2be457d82cf002a007c3138e1102be058c6264313859e0b1c15c8015003e376c18981591d090c4e1fe802911590b3e03f823d013240e414342c7879232ea11ec2c7057200a414383c917fe02e40308adf19862b0455e8c89044208f43398b5d0b410b1e03f82b9050e0f1c1e480c5017a2b7c20742b9878e32c2143c3c7050e32c2148c433084a08e445942878522326421280151e7a0a4415c8287058e326402f8bba858f0a4464c801b085634e215cc2911932006c21583c905722f4c1638d3900bd0b1e7358ade85730a4464c8425002a3cf215ac42507922f2c7588b7085230a445dd84251aa90a1e1e383c9050e0ae2148c3c707920a4466182b505732b7c675840116cd0ad666187c9036204ac3dd82b90f7e0ad417781150dba1b943ad87ad0c521f5424584910f9a1f2c2779094857315643e942b58f761f241e487bf040232ec15a80fb022e1b74372875b0f5a18a43ea84910f9613bc31f42b58f921f347f384850e761f2c36284c71c3d0a46143841d0f910a1e00a801b1d9d09f61678da684cb0c6c11a8fea832705bc0c98e1684ab3e2c6b0423d994a088c64c41eb8a3610e41ef41e9844e09f412380010e01075e1328581043e086418b823e836f194c33c413b85fa0a446ba412386c20bd41418f0e821312d42248b3081eb0b9430982bb040a1c3416386b7021102961778f4a80ab0c0409180a500aa26dc1c4827b07750156052812300aa240418081e913360bbc4f8854d0a8a0a2c4f589ed07720eec850834d06ba0e2c4aa89d11382262c1528de3058a1c1a052c1e90602048c07a80a5134a0154480899b05de27c42a681ed0a8a27ac4db89ed135204ec28186f913e61d2c306858b0a2904de3078137057104ee177836113820ad409bc70b1351029605283b881eb0c9c07a8347138103d6180832702460edc1c389d1065a03d44d2412380aa240418086410362235c0e681c7024606dc193813713a2196433d4137864e262c07b8955054a0cbc199837f027627044d281370512266c78782ef136e045c0f286dd0e3203742f28314836f048c0db8ad1138106de02a89010362235c0e3898b01ee0b9408b86df0e120ad2091c8d7039a255426489f2823b0b94307833f1b2501560eb811d1382048c02a411d823a0c0424a83b713ce131c4aa84c506ce27ca08ec1e913360b8c1c4838b070e26dc4c589d103ca125424781b713ce27a408e862f222907a62ab89f083af073c46b41b781ee03f4480848f13d104de1b5869c823300b4681411385fa0a1c1da40f5a07a235a052c9f10526235a051c38d04aa044c1d7808b0cba028c50080f5086a0a4c1aa8363069a11dc80f833501d1022e3cb829304aa044c1c6847706c6028c08c808b075e029406480f5871a18cc22a84810b86420a045c23d01161772052c1130c660e3412a83af08aa398407a829308ee0d341b18365014a028c08c8355026e0c4c0db85570aaa401c0eb859d21d217720dbc327036206dc02b81e90992241c4fc82e50c2607aa189c4550b3215442a785dd21d2401a0f5c4c91b2e241a0f4c327036206dc02b898d03d623c20dbc2e7124d04de1c68477064e0d341b283af026e18cc22a8e61083a075c211859d0bba43a42d685bf1c2a01cc2ab85511c9606dc32381e9062613244bf431386261c743d284c911f2271414cc2f31e9507a64d989cb138e25f44e1897503d21c846cd41d783ae170c70041d7871a18cc22a91190d22196c17084dd086d06de319869303ae180209bc63308aa17c434986910b8643a4858852c823704ec37740f585260e3423b8255064e0d341b18365014a028c0898119075e0a941aa863308aa13842df85c50b86022c08d86030be21a4c09b8481036e23bc47188e906fa18b40f480c921d20a64476852d05ce1a9407a863a836f0b9422a86330b8a170c2408603011616fc0d882a50532032402b90e90a5a03d44a28963126a244416286dd036d14b6725841d200d12067a780b08533175404585c50c3215342aa8dbb087e0f84837800f0cfa032209bc6030b8a16fc2d6890911ca2504497893d0c9a07a431682990e2e04dc3c1893f1b36153449d429985e6190449f411b85260e3423b8255064e0d8c05280a30232138404585c50b7e16b41aa84811aae191c08d890911ca24bc49e829905e60bbc49f855712350a6631681e90e2e1e0c2968d9b0bbe24ec09b854d127d046e1498d570c8e17142df80a3014a0e341aa825506ca0d8c19382990236243c49988e905ca04dc4b1854d0aae15544ad891f12a20794151c059036504de1bf8f7d0c79046e12a836306ca0a641498d570c8e16f42e285bf02260ebc0d880a3014a0e341aa834d064e18cc22a821f0f3e04fc00c801301920b7c02b80f5026e155c30282e502361b7437287190f5a0c4431e837d0545181631682a511de238c47088ed12ea0df40f482e70de10a8e49a85570aaa0a8a045c08b1b751206051811309c2170c27286870b7a))))) (q (q (q (ReplayFast.packedGroup 6 0x4de24b811d0602124407a82c700aa22441c683b7002a007c09b884106be03aa09bc2b30b15015608e80f5058e005400f813702760acc0d98055092e0a0a0d9c3011aea0a4c2aa87c882770474180813b0aaa06ca09bc11d06020fec09b813b0367153422a8631023a03d416385bd086610c438088470c32192417c413b823a03d40f6843300420e346ba86d7076d04de1fd811d060203d40f6854d058e16f40d9845d07a21c04415838d1aea04ec1db828b10260c9c09b882283670fec08e830101ea07b42a682c70b7a06cc24a870110520e346ba813b076e0a2c4078327104204de17181368367047418080f503da115431882c7049a155c70881b306521fa43ef87db064e35d4171813705161f72126c3fb0a9a115431885bd079a17c430c870101fe355a0d9c2e5023a0c0407a81ed0a9a115431882c70aae38442a28329064e09340d98883105635d409b828b1045093640c8d7505261efa0d9c2e500b206cc0f281e71059047616381bd0b7a0f341e58863023a20dc126885d0a9a151413d885910b61f8417282d907a2215430c8d630aae2124406833103ce0a8a16cc1bd049a217413d811d002a007c4298283892203ba126c23d037a0dfa0e2c187183d04760de823d06fe06f408e885d0b7a15342aa80e70506216208ec1bd023903d60de81c501ea047626487ea81eb06f40e2811d10ba153442c85bd01ea039c126428389c2215207ac1bd023a071442e827b036203d213dc54d10b216f424a885507a2125c42940f5906e21742a688590b7a1f8407a824d90aa0f442aa885281eb153442c84910aae214c406805901e9071608e82c708620f2c21583c9038a0b64168838d07160e1c31f83a910a2202c274861b0906211c43d83311a450716126811d06020ed400a801f04f607141b184770d3907161638433004208741a781c509921fe213dc24d023a0c041da8433004209ec10e834f086600842e1862884f7093408e8301076a0d8c23b8628849b0cfc163828311220eac08e8301002a006c00f827b0d221a541a5824d0d810d2e218842b032e42c213dc4330c2609ec572833f847a0b1c1418891076200841c982531dee19bc3358ca0823b08f4352811c83570e1c17a834b0769047616381bd0866008442f8895071a047417a81ab08ee170c1da41ab837a217c11e86a9062904760de885f023a1c343548628823b210c0de885f023a0cfc38a411d9086047438381ab0fc91c563fa870d839a1f52383c1bd10be072c26487f4838b10cc010870c823b08f40de885f058e225418a838d086600843838719023a1f9417f81c503960ed440387f50e2a2134386c65f069a1c2e5008218823b0b1c44a83c9023a03dc07d8807040621da08ec1bd10be210c0d887d5039a04743fa42c7847a1a0416385de8d530a4c3ea464985ea0e1c324464f802a007c075463f886610c416d838705f10b1e11e82c70d36223a163c5550a9a18fc44086810b7a10c400a801b08560f2443583d110e615142ab8495090e221c40b8073058e21e427184d107ce2daa31fc69b0479162e00a801f01dd13861e88852837b08f41ce81bd0d02162a26ec86b05d721cc1e88880837b08f426e86a90c7e08f427086a9112e151444388810b7a0f341e585570aaa205c43583d110e6125430c87e71ac606f442781e70c5a0de415284950fce0bac02c848710f203ec6b6864e8d531aa411e45418a8215342e6470190da220c1e888748df320041e887fc8de321f41e8886e8b17162c378448b89162172378c8630d362182377c015003e1a76078849501d1103e2078e468cf3087c1198d248c0b10cc01086048c9b19341de465d8c66194c22a8e108c9b10cc010836b0439103e355840e8c7b0f341e3863c8c7f1534447463d8c2e149231dc6ab04790b9e40287e31116210407b82e7123918a611e8015003e03a407884950629184e0108e548c1f0a24108459d884a00542ce460b95a203a2302c5c5043d179607482ff1ae90a0e145843300420a0c10c4211842208621a8c23d0866008410c821d042217141a883010bbf177c34f86a5112d177e449869b1129170e1a5821c8b83100459f45bd847a0f1c27d8ca88b430c5411e459d812e07340494599879a0f242e08d1e858f0b1c435458b8d521a8c44b44e18d52223a26ec6a90d56224a262c631055619cc1a3448b8d462242207c6a311290eee355888a87130e6433f437f8d4a217a1bec36504390dd600d842b015a071c058433d8c66194c70843359b0a04ec0e6837486672b545d7432b91221a7c4454329886610c41808a79076d0c5644786a511150c4e219802104620872163c0590fcd08f611e82c70df90b3e0c28f2e858f13f466142b99eba215215ac2b5103e0cb441b42b586560ca440d4287850e207419e884e850f0cb41988824848b109400a908c847b0a1c16380b507920ae411e82b5048a2ffa163c23d17750ad656f80bf17a60ff45e54245847a2eec14380bf16960b1c15c8cc3056a0b3c64c8189804e41fc0ff8201004e226c1e983d50082395c8728a971f961d443aa862d0eea091436787390d7e3bac3c181891b950ad61678c99056a3a4c3678751089e330a15ac2cf193208f415c8287056a3504367875106862de405f8bd2859f08f414380c3177508f615c8287079208f404c82cf018a2b7c02f42cf847a) (q (ReplayFast.packedGroup 6 0xcf41db8e0d0772138c27083ab01820bce17983fd08062daa179c2f919fd0bae1628063092a08f40f681bd0c2a29bc19e82990a9a122a162c2c500c6125402a863105ae0f341e584550c0218f430a82ea858b018c24a805505ae17fc2f882c5067a18f417542c580c612540f6863d05330b1c11e82d701ea1c0435186f105720d9c82341ed83da1bbc03142058c6218541e683cb0c0219643398313077107b603180f50866008417d81ed058e06f4307833083db018c262863105560f341e5861b0c02196432641e58d461c0209bc5a90a9a169a08dcc251939018e08d823d0656018c08d8137058d0386123806780523c52032c041044e37ea031c11b00ca018c1da811b01ea019c07081cf027703d400a823d06560a4c06780cd063e0ee2033c2d700c613441da84bd0c3e046c1e683cb0e6a08f419584550c02196409d87e500ce158c40a859900b20bbc41781e5040a2b44421406781ea0a4c22a8425002a0bf42a480670af21774339859b0772369404b8375019104ee11e869f01ea08f419582930fd221441798299054a1e843d586b703da206409d8059022a0cec0d88d8a83db1fa407a829308aa0bf42a4888900ce15e441985dd058a19cc405838b1c1d019e07a8015003e07b409181cd01d1018e07a80630c6e18d42ae856300ce36ba031c11b00c60196207823c80c712f41da861f079a0f2c22a86010cb2046c07a8431084a0054215801f09f212240708067039e0bfc27181550ace019414981ed00c6170c1dc44f9897a005400d807315a2083407a801f01d20d9c6d244d1823621fc11e869f11050eae26883ab1015134626a84d10ffd0cee3f4833b101512f608d82c6876b046c38085bf0d3e08f2115c4bd1ac9046e08d822b0b410cee1798fdc86730ce41ff83fd16e90ce65b684031a010cd6725856685eb1bc416b42b7879a0f2c2c5422b8456046c16b8455065a1bc2115c22b08aa0df2159c3bb04790a1e2e3821884ff09fc10c422b80aa223c08dc63301ea115415b838d05260d5411e805506720df43f38893050e211417a81ab045635d41da884f0c8e06c40e381cd064e20243fb80f709e2046a143c0f508aa0df4051843300420a1c32f870a850f0acc07a80a300aa0a1c19a8d7b102d0ce615b805501ea0a4c1c6835506721f9c449888105321e8c384833b1dc6211219dc0f501460a4c21980210356087219cc0f5056e028c176c43300423f4410c42b788aa0b5c0de833d065a0df431085bf05720ce417682b710750bb616b833905da180c1e888fb0b2d0ce6310857507a220ec19c833b09f220822bac59706720cec41184f9867e1fbc1e887f086fb187419e432f88aa13e216bc45505ae0cbc1be84f989f206f21bec2d710a618ec434432f90a621b4351823c85af03d42ef824d05ae0e341aa8455067a187c30a849e85af09342ef83cd079621b44338455047a1a7c4348631060218542a286010cb20b5c1b0834685af212c219802110720df4432886d01ea008400a801b003e36947878575104e15e419785b319450a0604b82d6849b093407a41b3850206ca126c281049a03d22efc05510d5170e1b28096826f187409b45bf90e221a41e8887e8b2f1874310883c87cf0f9c5b4458b85561884300453b8672207207ac0f5047904de1e683c70b2e149207ac13701ea14ec3e343bb8776217207ac0f50c2a04dc3e380f50d4619743ec453b8d561f52285c0611779133642b84d110c507062668818826f03d422a81370c3e0cf43ec80f5026e08f400a81c1003e1a7c3ea84950c1513e630a833c838303d40e08a690bb61f4a0e0c1c101ea0d9c1dc44e186ce10c41c3838b204d04de09b87ca838307043e9432d8c3e0cf217cc3ff16e507060e080f506ce04dc218842b0f961ef475f80e70cb2194c3e18d830f8a1f6427487c109aa0cb464f413789c203d409b82f90fa616b407a86530c660f341e584550b7e18043e8861d0c2a18843e787d5126e1f0a09bc7d908ba16f411e869f0faa1f4c2a68555026d138622e87bf0fa615442de8559026d133626684d50ff5133626684d1020e204225fc4bf0e2511de1ff83fd16a108ae1e683cb055608aa1fac06119dd041e1e583c9020e120a0dec1bd00aa2182163c055058e225a1d5c4d310f50dfe21a8f7a84cb15ec1324363804e412a06fc63301bd0d7e20c8de086a30bcc856434f80520f521a5c4430a750cfe1b78d8286630c046ba43298062436a18ac4391f5d0c2622183f485f30e3433f40558cce0152172c0131f210b8e15584f8813b009404e42d985b60c22151c20f14910a46013904e8253013c83840ab825202aa145c56b1b1104460d8811085070f04892411d8256293207ac7d700ab047411e8055062a03d4149828a81eb0a0c11e8055062a177c08e80f5086600841dc829106a20e4c10e4291847a0154145c6a50fa90a0e08e823d00aa177c1c6831501ea005400f828b214211dc2f2427b80c20332126c433004206ce14482188277220c44a881905fe1fa414c80590f52158c37d85990a1620ca09bc7cf0f920f443e5405580aa03d408e82c711220c041c683b7026e125430c813b07960f346b184330042005400f80e90dee087209dc3cb079a18646b1843300420d7410e413780aa04dc43380f5023a0c0416388911aea18c41c683b708aa0a4431e86f10b79) (ReplayFast.packedGroup 6 0x87207ec04100f60f0422782151f9613bc3a9875104960a0c3678739094a3e041f580fd0315040e01784171c9e11ac1cd812f13561edc21184291842011402385510a8603bc80b8d8712ed005600a8102851f00543dc428d802a1a62144c0151e590a1e00a8dfc850b00547934281802a373a13fc0150ca9098e00a8f6884b3005469e424d802a10da011c0150045091618b8263043501a626d8068847b007406b911284572e4c726421594e2113a108c2471f9508163a8834283f343f4112825883e3198c10e41438daa050a0f2c21d072a07c20e7c5a51a81052600a8ee5087a35240a48e5c839305f408241c38af601b20e0c6350ec502de864800f089602dc2ec8467012610a480b41bd80f60f043a987510eaa1cbc36787390d7e34c48708f6b0b5e1bd2072c02501c9062e0de818a837f3d6424041bd8dda1d7c23941bb880229b44568343152e41f428186110eaa079c35f8fbd05de0d8a0dbca6d115a184477741b38f0229b20d7c02708020d0c83e8a6d115a2a5c3a887550c22140c39c86bf0a2a3f9c1b1877901f60bbc8914199880629b20bdc5f50975056e22383028277099c71d85810f3e00642674137802a0364295412382d642ca083c57b043d040615382a90d5903d60c3815f1e5d039e00a80d90062054432881af042a0402062c47719ae100c5a740a58ad62432045c2f71f2901ce00a81f303f2008a035c015072e0a12034c0151c8635f4349406380f21bcc802405582b63b845924021863605bc82a821e8037059416740158b7a006c00a81bc803f009c034401580aa005400d801f1126124400d81b6803f006c00a863900c6007c2ac8493102e1f9c2a78881014a1e8c3d587090d6e008407387f7090a06ec1a888788043006c40b88810c0e0bc415d8844803f18e400d85a0802b005400d806b0b41005600f80f5086600840d9838d01ea36cc1aa801480d7007c00d80f50862022c149805500d615342aa84dc80d7015400d8433084a018c44985590a9e16a42ee85c5102e21cc41888250c120db200fc01b058d005600a801f1bb1006e00d806b00e6031411e407380e60d9c07a81cd049a0ee2044c4fd166901ce039806b0036005400f823d0656124424b80ea80e7006c2aa810700e601ac07a8425002a08f4207808905260a02083c107003601cc035823d081e107409d410780361554039806b020e08f422a82050915041e035832b047901ce0398425002a025c11b8073084a005404b8233077901ce035801b01ea08f403981cf092e103a039c23d00d6006c00a801f00e60cac24880ea80e7006c039806b020e075407a8015003e0a4c0648375024603a2083c23d01ea071c062c48b0aaa103a044c365207901ae0838089018a18cc32982b7003603d42128015026e01ac2ad817b04de01845d580cd012e06c40e481bf05cd05ee0bd8015011218cc32982b7003604dc07a806b018a10940e0806119162eac06682cb012e05b42ce835b0331070607a8433004209fa0ccc2b5109214ec41a417b803604dc2ad80f500d6041c04480c502f60a3c159417b81ea109400a8061175603340bd8096826f03143298137011203140cc810708660f3401083c9050e157a0ccc3cd078e0662083c2ed0113031407a8107051a17740e083bd01ea0a340448244838303d4146860506b208fa044c0f506de0222083c0c50ca6041c09bc6150ced041e0628f890565031621280c50bb611541be8c82818b03142c380590659031600d84310856031424b848d020e1754347838909c9041e07a823d07760e341aa40c5803e18cc32982b7002a03ba039c41d003501661578aa0803708ac00f80630c2a18c422a8e1107920b5c00d821115be04dc07a801500e60bcc02c848b039e071c1d5848701d5016616b83c905e62b7c108813700c603d42ab854d0a8a01640e383ab090e1be426a870080b301640ea848f0755016607a81c3020e0f2427a81c1099a1a8c3f4887b111201641f3407380c60b5c07a8431085619842748487038e122c2a681e48037018c00a801b051201cc2ab84330856152c2e480f5026e031405c86150c621154708865900420f2c104823d09161ac40d34289826604da115c063036e185432e421180c606dc30a813705ae03d400a801b079207340e4823d0422154c2a68073091608ac19e4211847a04dc07a81bf0392073403181b70c2a0b5c2188015003610ac1e4821100e608ac19e84e905e60eac24381e583ca0ae2108c23d00c6185416b84310856155c245833d05a23f1c27284870de106de0db81bc83db05e41a341b7886204dc07a81cd038e073c031863105ae006c21583c900aa0b1c404838d110a0aac327848705c221e427284d305e504de03180f500aa04dc16381bd06620a4c447413783da018c07a843300420a2409b8301042104de031832f00c604dc11e80150036122c2ab8073036e07b414c806307920b5c11e84310856121c27184f105e506de0f68289047a018c2a682c50916185419e8a6f036d0b16318863d14de19ca144c0f506de40f416282890b3e0ef2162c36f047a3afc3298d8309150a2619f82f4826f018c16b8495058a04dc144859f0b361bc2144c0f5058e06f41448330826f0b140318433084a04dc30a86170b5104de17582c500c60c1c0f682d708661094247813708aa10c421583c906ce))) (q (ReplayFast.packedGroup 6 0x7ae2b882271a821b443628789010a1324836415189f6333a081c671083e374207fc0ab01fe040c0a884ef055e105c27d8cc9199a2b046e3851b03d615dc2ea8a5b087212cc009846905720aca0cac02514cd0546450813f0532288c2b8413f9576100409dc0251659040e07f8091175e024408182af09de2edc51f8b87176a15dc2ea8a5b0872147c53d844b08d231bc16380130571040e27785870532024451d8a3f170e2ed42258a2303362c2454b852704ce160471d879f0276174c00b804d0d1a349408f81791ba503fe450813f03a213bc0558151055e00bc7a6809901222acc6628c6b0736040c28c80ff0195054611384fd0dfa13ec0ca82411a62054436841958b023b0c1cd835f084615020a8c6c5010a057c0b48cc9194a16ec61940ff888e106c0178041026631bc07f84270d0e067c2718181032e067415184710a5a3e0432286d3093e1cf41ec819507dd037e272849d0c82037a09fc13f02a20b2c16284fb07f60abc5c18b3f0baa15dc21c851f14f60f6c1ef861f00260ae41638ec6858b0abc22787530d8a284c5a38b3f058a0c5459e822121310b2e0a8813f01222c2c58984390a3e0b2c1fd8ed88597024458585d5013203242bf415182a207c445042ab804a1004020807b0782395c54b8c850ea21d5431686cf02022e520f8c025080241ec72b8c850ea209c48044151827e024404c80c9080202445db8baf0baa15fa09fc15103e22cec0a881f1055605642c38041044e02146da86c307f61b3c39c8d3b1f0209043888181027d06d608f80ff9da203fa09fc4fd09de13ec37e8b6701222dfc51885810b06368434686871da203fc08f81df036a04fa155c0911611081633888c283e3056472d81d082a3024404c80c902a22cfc20081f117b600946f684ad0d8a399c37e41f181222eba0a8cabb080205440e88025165a10045478a8d1852027459741d18122073e27d8bba82a3100406c8e4f084e05440c0902e813b1b1404e41bd9bf23d7a0d9c3bd1155062622382870b0207c20a3c30b1bd501b611b857b05ca01b207ec2531bd634942e540c380623c740bb82aa812300c414c81770312049c05f80fd05320624758843d162a024483b829903123ac42148423017e024406181770062051c758843d162a0bc20a3c147040906be0bb8eb483130a640bb80311e3a06240488299168e06c40d74189853205dc0188f1d01220b820a3c1270d9e1ce47418f811a623ff484b81810482149c00b8045008e07442e9891701d103f61fd818881230a6408c80c3053205dc75a8f8701220ff42e0409181220a647c380c3028e2cec06180fd1919051e55d85ad0362051c055c4fb196102464508031053205dc7c38a55018602441fe8401060e285422580b519be02ac0cd8ec681230a647c38587018602440d981bd00c22c620dec4ef16c106ce3998b1881233e1c06185ad053205dc0d88031152e149c0a38bf30b02099c2258091016a02b42e9808f003219e20a3c44f0ea21ce47f38a970eaa1afc01390e320fa03ec10081b281fb16b40de40c38532046406180fd028e0c4c5c040c3853205dc01880c30532073c08cc177017e049c0188118839f3e1c07e814706262d8c5aa8061039e2c7a07ec0fd036f00c414c8177018503f607e8587028e0a640bb80311f0e295417382cb07f60ff40db8b6485cf02d40308d5516ca2b6c2118d911bee083c1048ed6859703f45fe8c97053205dc07e8147089e1d5c3a887030d9e3e040c08b49024e02fc21781d104420e7413c81fd1c05046683a841d023103f614c81770062030c0a38f87053203f41fd83fd05d60b9c56482ca85d705dc01882eb036e2d32175c07b0ad60f046a086d10f1201f487e84bf20da0bac11080bf085d0b9e1fd817700620c1c0dbc127017e062683a811881fb3e1c2c3829902ee00c41e0844f042a1d5c38180fd0312024405a8061164e023c61a8d911d3a088476e40fd836203f20c4cbef089e1d4c3c483c1042a43f41798bdc828f0a640bb803101863e1c0db8313028e06240308cae83130c4c0db8f87028e062466a8c03037b009c200844f14da22b43b08750831310045fe8189195d051e200829902ee00c41e081bd012202d4030808f0442051c10a867105ce30e20dec401053205dc0d880fd0782100410a844f0eaa1afc3a9872f007600c45f98e1901b22f720dbc3131f0e06dc0de8d5105fd06f614c8177036200c418b81bd0187030c74c41bd8802334c5668acb180206f422743178802113c3a886cf1a8206bc60341b786263e1c0db8cf8862700c45c78298836f06dc54b430787fa100458d430188c2442a175c2eb164d06de013840120fa079c0db40bb81762cfa17fc06119590ade15b8c990746322a17cc50116410bde04c82f682af0cdc0ab42f78196040a17ac47d021502ee5f980bb19190bce0ba8bf085e32fec5588cac85db18b431783e885d705d45ac42e7842a05d461542e19f0e32b216bc4472032379a167c0111f350b2e27d8b66858f111c13f82b2816f08ec05b42c5846a0f8a15dc43d0af6351a15cc5310a190ade1cf8c58856b13fc64c42b3888e405c6a1824c839300c40e482ab819a3e42154c329219e38a2153cde500f90a6627e86fc80fb01f47cf42938aee111c2328f970b9a1a1c34685311b2a180432083348497111c131418b863a) (q (ReplayFast.packedGroup 6 0x392a04ac23520060992036c43d046e01b40b6809480db10f403640b78c4a159a025c0df02fa037c0258455016e0304085871f01f1042e06f804b1e3605b407c40fd857a09ca06fc0911766012c08e8c27009615dc2eb811d04720c5422a809101be03f4223901702ce054412e83691f2e14dc34681f120b206fa07ec04b04720c54048814281bf0adc02585770bae047411c831508aa024428e80fd028204c406f86c30556009454e810a8263012c1d882390bae094c6f58b531ae20c0c2e585430efd04760488bb300963af40488131023a012c0a9818f02ce05420c7c1a30462078a0b3c5d70aee111c80b8455031d054e04881310096050e0a181510bae08c46f58d710edd054660285f31639050e22a85d7041a107450c818e8283301402f83ff0f6904c608e81310096026422a85d704a608c40e08deb031e0c84063873f04160a6a098cd5d009608c46f583230bae04c42118d71060504c611885d719063be445a411d81f2012a08dc041028503f622590171de1037e39c86cf0096175c2bb8447202e11540208e831f0234c41fd8181048217347cb85270a6e14c434683ef08e2047c06f40f98bae094c11880fd1bd63494181816701f21dfa085cc3d00be0ffc7358b2a81f3389c7e740b382c22e5a025c04b173a02cc0e4804a816717542bb804b087a05f475880f9016605c414482d502a6039c25c84b7203236541618ebf055103e6025810b08ca17542bb8447202e10f452c823701f1042e0259079012210f4758810b17d213cc609410b809610f4758809114fe05f408d8cbd087a3ac40588f810da21d9c097843d02fa175411b82bb0386232c00c86671486022c3c8904881f3092c6ca8ed48097012c0488bb2816306140e24083985a3ba465e404b816202446488091217e012c04182c51686161c2d683ff01222fdc62d8165015b439c7aa8f2906023722041c091168642fc02582c50baa02442c385ad010609040568c9d02f22fdc5528d31046a1b443628fe3185a3fb45508264815b0ffc0b482231b3a439c135910d0159020e0d890bf058a021c03f80c901222fdc55180830442088c85d8c9d118a077c08e82711171020e1ff8029010609ac52080f90d85012e85f8091009632a41568091168617542bb844b202e099c2e785cd0a4e14c40568221098604ac085867c815b0ffc01d802901063b24361404ba17e0b142c3805900fe033c13485d50aee112c80b809104ce2a0c05685cd1f2e0e6400b800f009614c416f81310c8a042c0d68b430282088c64e81730bd105061ff8150821701340078017089611943468687037e180423682bf01dd02c60488c91016200b47a680910216005c00c8037008a05041498221044632740bc8a550bd22a9481890ba85273d342ea809105960b9436186cf1a62090438881c10d861b3c6988241083a175414982e085cb40cc65442e18122330c16cc4f119790b2e0488bf6828301fc04880cb0f6e2fdc6548c5b09b20adc014801b034a32f2085c41d025e02c40168f4d00fe15dc2c380910ee21e3c0658bf700b232a45528041005205041108223193a03c46168fe301ea1b0c0858cbc828302447a68ca900520104552858700b200b42bb90331e2a1b0c120810b197a03d46168141058d042e3678f81030234c412080410e7217542bb84470b9a3e5c74185270a6e1a341fd83ef0f1e11c408542c781b205ac73e4281833a1e12058c02d00860a042ea8577089604bc20e8a430f1e082413385cd1f2e02c42a583991fb21272162c0911951099611a81491daa12dc25c8d94829305bc13240b38166052215cca9d1f6e307a15bc09118b6293c61641438306050a078c5ab0a7a058c25a846d01e10aae5958fe316bd073645f8925039a267a078c5f5058212ec06c817301e1008e06c802282f709fc0bd867a8547327415b8df118cd0a5e22382d880e701cc29f4251844e36d2103c46b025e03b2085c10b05bd073e69284ec837715ec0a0c2351e0902ee0a08f808123024405d81ce836b13bc5da40fb89f62f02072c417093d02a62ed8231015102ee07d826f0176164c01481bb053203ec05d83fd15fa017c22a83b31d8d02ee27e80bb01f61bf41558e6b157502ee05d80fb08aa1bf427780e5217e2fec1d98cc481cb39ac0728aad0452081c1d981b4840f08a45fc8bf10b7626745ee40e5968a0ecc58c40bb81f61bf405d8a99152a03ec137820701ca2cfa103ce6b01f502ee13786fd17e602ec5568221040e32b42ed80a8840f02f410389a6836b327c05e820682b716042c185d9082e11541f2844702b61734343868d0a6e06d2105c2fd076d081e1d88ce30e4507c62248207041606fa0f5c0db1c9e109c22d41d1a1123bc20c7c20d0bb608c41298ef71bd60a5c00c8013070e236a054c0bd13fa1d1c1288019053602b405483b11516063c78840f98d9e03e20cac6df022d054681986c70e620d3c28786c30e7209ac535906081f703ec0e8413f898e22b2092c06117f503ee07d83fd005222b42638dda81f703ec45040ff826a049472240fb8156074407f8151027e0a640f58a23032a299c0d883c1080200ec2278e5b20f62a5c3a987510eaa07fc10085290e721afc1f5805b01f604340ac8079022e1b7436d800d01a2374a0f5c1eb14ce3d3427d8ccc83d707c485f8bfa827f0a640f58a23027d) (ReplayFast.packedGroup 6 0x32fc01580031ee604cc14a8a1f03fa01a40bc8131056210fc0598bbd179a2e5c1df84a3030e19ac1558a470826012403d8fc30dfe2f4412084431b820d2c2c0828708f2151c30040b383fa026411381e9016602148198272816707f42098f7300921b2c3618703060209e413a84431b820d2c184839d0482047423c847f0c0215f42e78d710d12194c4bb837280d30a54060400380062f3c1098003179e33bc68080b301c207b46874003816610fc0018bc300d209545e840038166049c015822702f235743358003187a33a4254815f125625a41b280ba8007089c6ae90330d961b0c38186cf028606040018f811885050e0bc82b1026644ac0ea839d075e0ea413c8e6116b5049e6ae80c180563274336802b193a0e841de8105024e058a059c02b016613c468440b3818204cc01581b100ae19ac0a181ab02b2041405981311132237408a86770dba194c32c871911be0e0446341ab8cd6058e45388dd02f20ef20a1c66b21e611b446e810b877a058c33b40c1821610fc20e802b018205e41588133026200b404c81b100ae06ac0a182ab038e19dc2fb827f0ca6113415080e9003a035c14d82ce85430dac1b089af0d4626820e3c2ab0cd60c9c4f789ad120a045436e86e10e321d0c2038041038e03a44e4801113ee13c42f041c7911a0c9c1ae835313c627741bc830f0622057c2b7874f179906ae47581150dba1c641938cbf055619ac49589691f120d6433b894d1292191c1654143940e2f3a060c179056204cc098802d02c643cc06c83490cee0c642f4869302860fb43188491200e03040ea4143838e06ac091410b8056042c64e83a10cde0ef405981278ba225a2085c13321e611b420e802d06920b1c1a382a0805700ac1618f7305fd000e0af8f610006050a036c23f135900ae08580bf00da042c1618d11017e00ac6ae8177189a41d464e83bd18460584455410b99322f4c08582c30582057c159410b8216012c1618f0d1832344c0938f4d19e5049e0938fe085a73f8465441278d861b3c6a08f731a0902ee020812702f207540c080bb00063cba12ac3c11e1a2e2c6ae8255172d0b066ae81048217042c1618f731e1a32646888d131a0a2f4c60c856b0782374416c8c9d09520ace2dd8c4c84ab12a416c4213844e32fa0f7c56b16ad042e161810b005a0b5c22381330b02084c20c8ec308d60d7c21382d30502095416f9031200e07bc2e64255805a0bec182825484270b0c0f6c43f00d106262c090371c0901a6125858102160b5c099818902f20ac409882b300d2078410c9031075e0af433b837682630b040984069831205e4158824b0b02042c16b82b303c2075c034821320620ebc15e8c0a80d3111c14385811c2a173c1a680691b1906261258581005a04cc786823f14ca062400e81e1056611b4313904903da3a3a18ac0bf00d90c4e54e8c3e860f02846164301982e312c0508d0a85ff024465d42fd8dc6021217ac091191d0bce205817915ba00d4095846b1baa108c64a83e085e318d41fb42eb87f6149c283403d8e061e4c367803c85d3089c5d742e7804e0dea172c5690e9d0b8e27e8c7483ef0efc0fb8e9285c31b4404f42d983ee3502165c37906210b26164825c82a300940a842c99a36135c7ba42c581222ec2161ccc3057f13bc66442b782f2375207cc5cd01f235a2008c01d00210aae1138bb280e310ec05f8070855333dc2018b7e83cf091c2f140719c3601c485c403d844e15ac12388a303d234fc68d8d411eea0ba42db81e720d200f41c282c88543083c284429b83ae392a0fbc6d903ed0a4e014822718da417a148c4550a3e141420b86350c6215720ccc02703310a2e341824711be1a14462401594ea007400a428982be30b2139c15f187909c60488b4084d7012c66042698dd637b2133c4fb05b108e627d81e280d310b4034411b82ba046a0c4c285031100562fe82388023004400a405180a23b2a036c79900d907ae23581ea81bf161406f4265888e0b8a12ec07b119108ee317875c847317dc350420b8c5a0a2a0fbc07b1ead07c66b8838f0b95005622c8015090507760ee8aaf09e213fc63c41dd955e077463f41e389e233b20edc4f109f6336a0e4cf3b1efe0b7a0e2c1f70d8103ce18480f2837f0d0444e896c826311b4076411d8c6e2a6a082c0b3193903e61cc83950b9d02ce0b480b281e73f6479d8dc080b319d4300404b809605f402c80f3009604c406140f381f2012c11d8094812700c421e8dc51572024a04ac03102e2371202cc105009704740258cb3039204745d98131168606fc552804b1966161c02c81c517ee03cc12081db02ca057c62d80951859076e3d78fe08393318465441bf823a2ecc64e816902622d0c01280810d861b3c0258cb3038a06fc5fb41c5823a012c2b641a3809e3f4c77a80ce823b04c408e804b168213bc8698b44823b0474277804b1762434c5da411d834604720e1c4ef1969068e0d184ef18c2434c65541a3834613bc55f90d3010e161c1578c9315562aa45fc82a109fa088c1488c5d193e2cbc04a8c2e837f384c6cf41a39e6a14e20c7c0371ee106360bc81da83173dc40288f3b1a3a19142b2416782c21dda0a9c4fb16e1054601c801a8287001c79741418092352a011c02d004504c620a804b1966047602584fb1975042e0cb82f481bf08d40c540c1831a)))) (q (q (ReplayFast.packedGroup 6 0x18cc03540a9836e02a2002c403077e08542b58bf917ba39ec0028031219502a6015840308aa02a4071805f03a20a62071c0a901220fcc5d840a98222038c015845502ce02a4093419788f613b2054c4fd01521bf2093c09109fa049c63b8f6f032d049e0488127076613bc6834127804e100c6b7844f0ea61b143978fe107a6117409384aa82cf059c14c41bd84ce2f620d6cf6f0e6d059e08880e30152059c0488e75178d0446015840300be2ee401584030222017c16241118056100c02f802b01c606b406384030222059a0d6c455017606b41338b8c835b06c401c8403089e0b9c00f90e50ea20bbc3678dcb1a760e0c07b8249022e1b7438784ef149506ae0138403115a007c090c45d021a1ae2088c5db1709038e0158121058a00ac071812108062ee41df8111173608546b78b9081c700ac0908bb9004e100c1df856b089e2e1c51c8a3d115a1d4c03d80e30f121c4c260859081cb191407241a181222db20cec6cb0d8a1e4c3a985e305d6113a08acaff1bd902f631b82f0815705ac70e402b914200ac13880ab0056115405e8115169106362778b10830f13bc5be40bd817a3a5c88240bd88aa4414099909305e602f209bc4fd02662c1a07cc671036502f658480bd1c422cf205ecfdb168d00ae05580f90056354405580f90056010c22a80bd08d6049c8628aae824f1e6c09a818c817b061c08890c5017a39d4205904308f211fc86285871b3200d456e846b084e049c205846b0a0e11140278d99026e06840f981c91e82191424f40bd8f6202f45534127835a0e441cc8126830f3f6c862815a824f0f741f084291ce20ef4332402b80561db4021402b824e00ac8758025030e06743ce84fd17c906760c384fb1d7a306a0c3c127005643ac01281870f3a29da0c3c03908aa010c093802b21d600940c38e1f1e5e1b0c3678d9f0482060420585ad033a110405f905b08f60fc40078019074e31bc10f8427039d067675e8181032e05440c18b01189e0e6c06c85210a3229d41918e7108f207aa0cbc4ef1901061e7ed84748057049c0218455030e00ac012879d0266052a015c133029615ac338840b006a04ac23583e11a52143c2c6802b0f0d06462058c3a830f010c22a81331d7a056e27d84ef1a2d049e021815b024e115487584fd17c615ac01c840d004a13f401a8add0736108c21384290a1e0fc42c7822101e2307c39480f51e5e1dcc62e416789fa2e92093c15b024e446a0adc04302b6115409981b482b71154099815b02c713bc5fc415b88aa04cc01c802509f6332407a8c3301b20ada099c40d0882416c23d83f100a604cc0ce8df5039105662778bd4829713bc64f41278bb60a4207cc12701f1052600c8ce0824f049c14c41439ce20e6a093cd731cea050a07cc0ab1f0e0a6409380f9029202445e48d6b09de2f5a0a4c143004a00e427d80351ad604ac2358d291a3203d46284143812232e2099c44120b611ec6c7800f023336f46ad40f98532046404881c3082e176422a844704a61604814815b0606065c07c84df026a17b2093c0ab024e13ec60e41278232047604884fb1821046622a81158886102c1f885d90a6a07d46c3818a822708bc6f581bd02960a1a070d0d301c102fe22080be820713f462b40e18886030420883f08183176429a84431ee2062c00b825b03e2361c2e5843520a502fe7a18f6c8177110420883f10a6502e611889e4814f13ec67e40839cf21b0a038d0fd048e1e343828e0a80df12d45d1406d8882098a010c6710d961b243c58769083e2912001c02100060e6c2a6835e804301b401088a080db008464840698446089c65040218042010c7b9804989f60afa021c4fb05fd00ae5d68bb51722059c5c34021823232a40018021008602e4016909c80432ecc20e8021009611540158221044632745fb8cc1154a15ec02486c30d9e35046598f7300da0c1c65e4049809200b4078402b97ee40cc36587030d8600840258069005501b645481490376064421690a3210101a67b98295143e15cc180402b809601a2010ccc3197e19ac001841d00da177420a80292066375c36586c30ad21c0c3678bf7014e34c47c08241030201bc64e8143004200aa037d0330d921da4365878b064e0e840b4823f00de073201ec6cb007a1b0a037c10307a21652036c2ab197d01a66598bf701c23302015c06d17ed000e001802b1ee6099a001c02b09f632440018f4d010601a418a800280d32ecc01582671e1a2fdc001802b04ce357402486c30d9e09ac1238d311965012614482d2800700ac27d8cbf0056000c02480bf042e0ef403884191a4202fc703855302661cd424e806907da080c0ec406995d2072c05f8d4d042e3a8c20c8e0708d2118c0378be102260b441c381a6809301a401580491ee6076a034c06900920bd2034cc910093020c155802b0006106403480491346106433580bb13dd012601582ab000619ac09983cf0362015c20487450dca012402b811511e6241405dc36f06d6081a059c091196d000e001808389f600aa001cc910232000a036c083008232ca001c00300da0fd460a406d800602cc036843f044e00ac0998179026202ec06080611e1a078a060cc0517be00a4335815f1b9a25a4278856b0cee304c1258c1681771c945fb40b38a162e2a036cc9d044a00ac034cc9d0cda01261de806c8007) (q (ReplayFast.packedGroup 6 0xabc27e8133190d00361578fdb001a007c01f8025009609bc04c80c30072104405e8095011e33d407a8c40811f009401c8d3f0da21b142778312803f012c1378099003d003607d804b04de0ccc6f686c30d9e3a4c0534005800200140258cad0f662fea002c005055e00345fd82af000a00347b7815a80a30004656400d801a10347a4851f217a003c0098ab5017a037c768403f89de2efa006c00d000200ac1378f6f003f030c7b64005800a0122006c4fb000213bc67b4005855e001400682af0266431401f400d80023dbc6034005888200141fd83f1001a297428f90bd096636c2006c0011ede02ec27e8be6800b00040158fdb04de0ccc22787530d8a37b407d4001800a003484980510001003600f800c8113110c2c08f710a6a34cc01b8d3b0482423a000c00500022d2200fc01f00a3024400290d31681007e0488005000228b4517853316dd00360028ec6800f1bf427f8cba800b0a6405480050806001c173820103fe06c4013889b07aa0144288801f0806113c3a886cf1b9603dc01c8d3b0ea60b9c10081ff21ca226c711807b004e0efc22f81170dba037436d800d01aa40ec5544051803e100c22787510d9e372c07b80391a764394711802707aa184408b86dd0dc203743b585e70a29001e05480051136388c013840307aa00e403d805104de01840008089165a3f2c28882e7003e113c12182010ea21d643678dcb030203dc0d582c5000e38b2044c091196e2bb48698b050a65001e08681b108ba009c1df901f02ee03ac06886b50d5e0652002c0a904de0144002827b011207741378403000d0226054826f00a2018408e4007a1a643ea002c05101520014137806102c500160008051015209bc0308091000a434c5fa400584de01840488c0f14be29842994001819a001c0b380010112001404984ef144e07e488b4007819a001c0938001853202240b3800501260334123809101ce05b400083fb011e2d02000c0e702ce0334048824701120014673862d0002314c50b40e782ce03340488089000a001c1fd8b41019f17ac74f80370a4e34fc7b281e6800f059c123807b011200141df844f04222a4467387530ea2001c31686e90d9e00047ba82a5141204f40a240cd80a2059c1378061000a18aa044c051000a3a540028051011202445b68a2b145214ca047ce9f0bd6149c0478f650bc5023e00b80371e7237ba002c09300a202a41378061000a09ec0678403004e22b422787530f121d94066845d21fa00c40b880e701b238a404784b502aa0d4c5f840cf800a09bc3b28061007f13f45f5400584de01843b2803f019a100c22787550d7e1d4c39787510eca357400240cd88061d941df821517b900fe13781248003091c03d8091077e113c1088a9119ce1d5c000803f0f2629b44568d1b0a26144429784531175024e0668b0900a2059c1378061019a024c01480cf044e15ac82f86cb0d861c0c3c986cf061a038c123803d1eea09dc0dc8a0c81c70be458b40cf80a203340498088819b024c2d68051080602a43b2826f0122033c03080cd21f62e22066c027080609bc0308b2d17f5024e066805102ce09bc5d580931aba3b1a066c05102ce09bc5d58093012203340d08b0d03de2ca2066c16700a209bc5d58093019a280c27780bb162103361df8029019a038c82f86cb0d861e2c03140e380a228a427781b716f503360148051165a2d1a049c09104de018420187650126303409d8b888127100c13785ad21f50146049809100a2054a029c3fb0bd608dc02940c3846a014a049c09300a2441204ac57b046a038a029c57b0032014c10e8f252175024e0288ec70b0e0abc05d405180a20a6202cc26f018501465ce809100a204fc5d8405180a2016404a80a9044204fc137809301e1025609f80a90eca08841378093170d014604a80590442052c2018027115a11740bc8d990b0e0abc2bd824504be047c07682bd047a36fc02882de812b071c02c80cd0332143c1108095087a11142bd8f6f051e05ec2d440cd819a04fc0d640cd8806113c3ab8793027e04a40da405980b20534054826f03460334025813f18ca13f45d341a3973a04fc2c382af009602ec0de414d8152100c3b28059027e09bc0a680cd170e08dc27b414d8152016409f8b9d0b0e1d941578a330a6606d202cc05902973dbc0ee405980b204fc08880f180962ee202cc0f10332143c09f8587055e08d40a580590806053405440598af608d42228d99087a0a3c15d85a9156a0fe432b845700b1053613780cf09ed052e201844f0ea6009c45681990b0e0abc22f88a50af608d43088d99077e038c51e8a39054e2e42078c0f11ede052a078c4030152113c3ab87030332143c09f8f6f01e211142bd81a3087a08dc14785a902f60534120827707420e7c631414d9a6a05344f2417b888a05ea0d1c26f019e3f4c120827707420e7c5d440f1880602a409f844f0eae1c0c222826f01e2072c0d1824104ee0e840788bba8397100c22787530332009c4568611077e28e451e8b9108be0a9a078c445016a03c20e3cf6f038d07262778cc6827f100c22787530d8a387c013813e838f13bc02584fb1a31070e1338ade836f02ec19c416781522aea093c4fb079e13bc15440e7806205c4848808f084e039a088c0b5114a1114078c28d0f61038e078831b202102a605488a080d7) (ReplayFast.packedGroup 6 0x11c006812f059e00b40e780ef08da0734638850880a300c404c805f00a231a41ff809280a300c404c805f07f600a422a812f041a290c167800d003200dc0228149053e01440b48f2f0302093c0f74097853a0ce402f405180fe02c45c98f2e806307b402581f9035e01240aa803100d204ac50880bb03e20a7c0bb80031aba19c402c8c69019a0584049829f00960ffc02883bd074222ac496895312d2253c2aa80a3037d00c6034812b02ee28440188003017631a41198097084e37a41408093004e00e422383ff1ffe1aec396901507a638640fe845d002e035c07681fb0e3507e603181f589e201420d7c1ed035e01220f9c2b501c507c614f822500b107be097802d1c96401c32282610a1107b637e84ff00a107ae04284ff011102de12c846d0c8202dc0774173877e3a1a011c12f02e604c401140e195da017c070833882af111c1ff8156820b22c4466827d115d02c608280b083d3000c036411d800604720abcfff086a31120a7c581188904b618d8156804703640b9812d05aa0c6c0a790b30bf2078470a83950045079606e8055022903de0128f32819f033c0d280f6837715ec11a831b037607941eb40239cc2008a0f3c6d11a7d053e06c817306360b542d182dd05b6053a0f1c749008505760ae816502d904160c1810483bf054c79980d483b705d414f41d9800604620bdc1c902f50756254825c8183434c06040bfa1a602fa0e8c1df1e25073e0e08264831717640c541cd85a20a5a041c15f01062a720e5c52308de3a02058c0b1024907260ac829d023104160c280c28003000408241c780020a8a0dec00114fd06de0008a20836b000457741ad80022bc20d5c001179d068e0008ae683430004570419d800231f20ccc00115e506560008aea831b000454f418780022a8a0bdc001161d05c60008ba082db00045cb416780022bea0b1c00115e9056e0008a8882b300045ba4155800232fa0a9c0011a0105360008d08829700046884145800231ea09fc00119b904f60008cd082770004562413780022b0a094c001158d049e0008d0c824b000463c411d80022dca08cc00116bd045e0008cee822b00046744111800233b2086c00119e5040e0008c7281f7000467840f78002342a078c00116ed039e0008cda81c7000463340df800231fa06ec001187903560008c48819f000462540cd800230b2061c001188d02f60008c4c8167000459540a98002310a053c001186d02560008b6881270004659409180022f0a047c0011a0902260008b78810b0004599406d80022d42034c0011951018e0008cbc80b3000464840518002330a024c001176500fe0008cc0807b0004552402b80022ef2006c5ef0bf214947d9400189fa000437e8e6b000500161d68a1c80030014000800d167d0016028800d00d20124763803f000200ac01e8005044e0034099905b18a628143888a0b006e34ec6978e9080930034882403f812200345a0805900c601b401f840b001a00040158049000901b6031840b00b200040158005001a424c06780e280c7003451684fd166e04cc0c34059807a02440068059053201a40318fd702be35745914063800a00f4000802b044e377c2b580850d961e2c2c8860d0d86094400680911436285c0318669078a0f0c3a68741080901a6862803e80b300340488b6f218a061a01ec03d00a302440068152807b00f401f40438d9e0b2201fc00d1d8d00f6006803d007e280c09b403fa1a600fc206800d000200ac0028043009304cc0678a04808728b4099403f887611040368a57081a348456783f10c4500f600690c50eda0632019c24115090036024803d006600fc7b7800d081a000401580050086033c5c34043807a00cc01f90d3177100ce01f90d3008600fc000802b000a00cc2088059007e00cc028800115b202ea028c033008600fc000802b000a10440288059819e2fca028c00105c500ce021803f000200ac137843b081a00cc036847b02663c64168826d06fe2b8a019c033007e103421d83df0a3211041f883dd14ae01b476840439ede00fe01e8091176200040488f87194d00f603f804300920004015803d000a003401f840d08820fc46e186c30d9e416c869847b001e014452b80591b96060408c8d8e80b313f45f64051956e04ca01fc40d000a00040158dc30d961e4c113856b022a143c220905b08f63a7c007852707be23542da403d807a00fc00687b3039100fe862800c807b00142b58001005609bc0128dc3044e2a4c6eb86cb033a0fec3c982410a0e190c29385b50d360b0a006c0010122329c01e800100560014174800d175e2fcc65780251b86321436183fb0d9e434c044403d8002024401e800d194d00f6002800100562ebc5f98a99152a00f46e1400d800213bc7b78caa800b001400680b2803f02d47d6400da17e00040488ca7000b00145a38fdb00022cfa002c0050eda0144002800d00020164015400d800a0444665800102050016000802b000a0034656801f02b20034656808f003f01a40ad8093007e0884206803909fa317c2dd801f0b0234cc10c82411a7630c459c86d08127009401c8d3f0da21b141578fb70266317a034c06902b201a4047c2af09fa04cc5d2406980d237b436186cf1d26367c120803f04de023c22185350b023ab4702408f89de345201fcded0d861b3c74990d3003f))) (q (q (ReplayFast.packedGroup 6 0xdc3db820f0052001422a812901c63984799801b014e06940734005806e00a41e78005002206640b1819d1cc23ccc00d80ce802300440b286fc80af01a404c800300fe032c20c812f08d601d46dc8553093d014601280390d7a1b4402e402d805a03346348063004a278200ac0d91dee072c0f08014805b018c6348151005a0a7c27880df18d2011c0b490a70302009404086c30d9e3a4c2788c991b3e1b342d6807b1ace05ac091810d0d2e0a740b9814b0b62176c4b5402d98d2054402886fd008e31a403f80990192009401c85ad02de06ec0168055916e0162028cc6909e2054406f816706e10116235812b056e08b40bc8131003a036c06b80ed1c4a437c15e8044808f001c01f404583a20b7a019c62d0c5e0fbc0d0402f853e19c403f809900ae00ba016c0070bba0b0c09f828b0299005621c8015141e3b443008a5d032212c422640158be217ec19180148043143c5e2401194a23502003c007000a0044235812b205600d487f841701ca31ac24c847d08d600d409590ff2056119422384171c9e0e6c24f84271ce215341408687038900460038005004204ac2358035073600440728dfe8043001c00282b70023005c095846b082e1cac0088498800f1bf4023802d0042012c0038a4f01a9001e0168033000e0084028822700aa0112028c0a701ee01b2016c6fd005a011e27f81dd21a6023a016c6fd03ba12d4019802100fe001c04c80cb0096059402381591f72429c36181810d9e34c4120812d0d4e00b2023c02102ca077425a807f000e0264065804b008e089c84d82fd0d8606043678d31048204b414f81c707720ef471b4047804205940ee84b5006601fc00380990196012c0368fb9214e1b0c0c086cf1a623264120866b025a071c467404589fe02f2016c23f005900860ee80050042001424d8417008900ce00284190066011644f80048067001400382f68043056c5438020800f1bf4003807f000a0774025845501320114019829f02fe014402380c700ca06b406a81530b12102c82d8dab01e60064810406580fe05fc5c980c7053e012c07c40479ee6054c054822903063d84068812f1ba500ce0ee8007008a011c27f80050066023a028c007008a011e52780cc808b13fc0b3804508aa0304047404583ba309c14f8007009600c628b816500fe08a4338909b05fa1b2c0c0872700de0c2c0dc8344800f00140ee8455000e056c010cd5f02e1001e0028f870042012c04c81ab02ba00c414f817f0ce2001c017c0c70365001e002802f083211ac09782071b72001c0754031804200140ee8031012200ce0a4905a806305b408d822d028d00860ee849b000a10ec2238112801b3e1c024400580d20014869804b02aa00340108057009600c403f80451756001402381bd0066039c0d180c311b2089c208853502be1b2c36481270f161da43358ea11d6e132c257845f07a2090c10588d0806700c40108045001a012c0028047007200a422180f5014e089c25784111a6614d4019404780ae01fc5d580ab030209a41138058808b00c4010803900ae012c1df800d000a110c04c829d08aa06b40a685d90a6a03840c580d505ca361a010c04b001a0014018807f004207a408e80031756056446c86c30d9e028405980ab0302063c04d402180ee05ea006c00521a60772002c031000a012c0068cad00fe026408a81ed0256008408c843f0bb204f406482271b8612bc36182410d9e04347c081810472357412581d302f20c94702402183da00142ec8002801b024c0f68031000a012c2d685d9000600346ae8021008a011c0ac80d502be02b2022c13b026e07a4053809d1fc500860f680050bb2012c0188003001a357401483ff0672031456f8af720be19ac0228293053e0f44010400d806200142ec81ed0006012c2d681c3001a0554023c04100520efc03d822720be368c35980670d86184428882430e7204041768ff71ffa11446cd820b0efa375c37a864b0e99003600285d900b100160258004800f022c1674005806201fc04c8005000e04ac00180c9001a111c6ae8047022e076409e80dd00720094113815f1e5e12bc0c0824103a605e40c44047806201fc00280070132000c064800d1aba011414f80011fc21b0c0238f45047e0812023c15302ae0562022c03100fe026400180c9025605e40e9818102aa016446c86c30d9e3e04049400d806201fc0028099000e000c06482c3001a0ef402284f10299011614f867111b9003601880050132001c095817902620554161807f0006032433588a711ba057c08580cc800f0014018807f001a001c0818117027a089c0f2843f0509001e0068005006201fc04c80cb087e001c11f86a7050a08aa016c3b9038e22f2003c029050a001c0ef8144800f111c01681f311b2001c361814f03d500b603f8099019600b409787b70ee208241078017008a07cc113800700ce090438881c1039e3984077846d03990036002803100fe026406582c3001a040c09e8111074a0614082400d82aa016437e809300ca018a002c03101320014735809700d10016034803100fe026402f83fb00a2001421f82850052003404a86fd015200e4798400d87fe31a2002c46508aa00b4097820d059e0034002843f008e02dc0bf40478c4e03a41a38508800b08345218045001a04bc002804701fa095a023ca43008a) (ReplayFast.packedGroup 5 0x91c00481f503ee1bf4003811c80232e74005c6fd09e600340314005801a0532001c003008e43f43c386cf0e9209740218e931a823dd468d84a1023a02540c0868100090026008800900163d1a009c3ff07a9003600681ec8023060c03e82e0801b001c000c0010091001e0038d4500b1001e003800d033202ec008400d802600441378007013200341fd8e9f0a4e02940298014801b004c74986d30d7e1b44397800d004e00e400883d30242016a00ac01115da02ea009c26f000600440db80ba802309bc0018007001a004404a804101e201ec6ae8177016612a40f38283173e0562008c03f00220ffc6ae8177015212a40fb8b9f02a5004601c803f1d261b4c39e80330da21cbc01383bf07aa0f4c230845f031a35746f2807d01990036034800d0003000400840058882065a000c099000a00b402380010072008400e801b0dfa3ee436186cf1b3e0904011802502ca3cbc0c084550b5a00f477b801900263db400a80930be601a2011cef700323db485f80a90be6037200dc01d000a006c016401d804a00e40af8f2f03061bf40238025153a1b0c3678d9f0482057c09c8021000216b4002802d1dee02e400e8019002607841858f6d00e6020c2d785b10bb625844fd81791a49008602c8025008e00140168e930da21b1454e8fb90dfa006e6ae80cc80030004008c00518d10006000804702aa00e401280548003011c002802d000200442b5801b0842374414f401b800a115402380110ad600b403d80b3095228d404281c90266025466c8787073600840444011800a0562000c005005a0264000846515da06b4008814502ca429c0c0818301aa42a4191801b0286045a00dc05f017e0ce2008c1ad036a2bb40ca8025000a00b404c81b11aba03540af8a9d214e1b0c36281810d9e01446cf83fb0482004408b80bb012d00466ae812b08ca11ac01a8ea5008a127c1f0819f0c2e0d1c6929049034d00060088455053a00140168047004a01ec0958d5d003611ac099902b00021b0c06684a919b2024a000c45500fe02040228000803700140168d5d008e009403d80dd09522a743618cd901760452008c455008e15ac012801105721ca436186cf1b3e090400d822d019a39e47b18b570616056c081821b006a0e9a00dc72900fe05fc0174011800a0094023802d08421e7414f4005800e00fc008800509e639ac37e40118132018c7b9809300221bf452780cd00460a7c00d806908323b6c018401b800a018c7b9809300221bf452780cd0132008c14f80411ff21b0c3678d3b0482294c00c8ef71c420552008ce6b000b000c03f809901960504049800300fe026406580570ee2)) (q (ReplayFast.packedGroup 4 0x1b2c3c9800b1a9e005400680690036002c00383930d0216e412080050cf9006e043809300271b1c39886c30e72009401d80131d3600cc087400d8016001c0cd800c802b018408b810d01f604f401582270cd615ac2b040118016353c003863308aa066c22490c5002217ec25980030cb61a2c78090b10bba03fc72282cd0a7e3772008c00b000e0e4c31984550d222b4c1cb800f00323fec754400d809e2b4c34884b31b1d001e005819b09ce11ec76984a10212067c7868c69012603340068049004a057c54e86c30d8e1afc3988006801b066c0cf8f2280171ccc0258da9033644ac71d879f055a00640268e3303ae08fc1a68357023e234a004c69103520022003c3c1004a00ec03c81011a5a0334727806907fe3ca41b183d301a6001a004c397015d000600086e6800f1ce4230845f07fe0efc0c3803f1bca41847f386f50f4e14a4253823a800b006408340038966196c12640018002000c6a2800a8007011c02c8247000a001c0018fbb0302027c368878921fa076a001c007000a01640238175053e43f400180710f0e078c0924007800a1fb40aa400580b2011c002829f000e43f400180710f0e075460f4007801a07d4008814c800b07d40be800509d607d40238059048e15ac0668009002a04440038102802b016402384a90ad6) (ReplayFast.packedGroup 2 0x1ed03ea018c00084550016066c22480070726001405a801f11823fa40048017001e006403580030cb6087409a808d03a50016024800b007e353c02c800b1e1a31a46a78011002a00340038393000a088c14f819300d2021c0128093019a2a740098b56800b00447868c691bda))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24696 : (runProg 6 (evenMask 217) (s24696,get4 s24696 0) p24696).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 46] [58] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6239 := (m.poolC false [12, 17] [58] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 29] [58] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [58] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6383 := (m.poolC false [17, 46] [58] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 53] [58] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 54] [58] 0 0 (by decide))
  have Z6397 := (m.poolC false [17, 63] [24] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [58] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 54] [58] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6677 := (m.poolC false [46, 53] [24] 0 0 (by decide))
  have Z6679 := (m.poolC false [46, 53] [58] 0 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h18 h38 h39 h46 h48 h56 h74 h82 h85 h104 h108 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u110 := (R u46 Z2329 46)
  have u112 := (R u48 Z2435 48)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s24696 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4232,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1006,(R Z5871 u56 56),Z1006,Z1006⟩,⟨Z1825,Z7115,Z1825,Z1825⟩,(R u121 Z2945 121)⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z4688,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1235,Z6308,Z1235,Z1235⟩,⟨Z2209,Z7480,Z2209,Z2209⟩,Z3211⟩,⟨⟨(R u91 Z550 91),Z5020,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1427 91),Z6680,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u48 Z2455 48),(R Z7773 u104 104),(R u48 Z2455 48),(R u48 Z2455 48)⟩,Z3546⟩,⟨⟨Z724,Z5248,Z724,Z724⟩,⟨(R u27 Z1566 27),Z6881,(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R u101 (R u85 Z2742 85) 101),Z3791⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4336,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1095,(R Z5998 u104 104),Z1095,Z1095⟩,⟨(R (R (R u37 Z1888 37) u38 38) u39 39),Z7296,(R (R (R u37 Z1888 37) u38 38) u39 39),(R (R (R u37 Z1888 37) u38 38) u39 39)⟩,(R u121 Z2979 121)⟩,⟨⟨(R Z326 u39 39),(R Z4758 u8 8),(R Z326 u39 39),(R Z326 u39 39)⟩,⟨Z1254,(R (R (R Z6370 u18 18) u82 82) u104 104),Z1254,Z1254⟩,⟨Z2276,(R (R Z7519 u18 18) u82 82),Z2276,Z2276⟩,Z3271⟩,⟨⟨(R u74 Z593 74),Z5085,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u85 Z1487 85),(R Z6747 u128 128),(R u85 Z1487 85),(R u85 Z1487 85)⟩,(R u116 Z2581 116),Z3596⟩,⟨⟨Z764,(R Z5460 u56 56),Z764,Z764⟩,⟨Z1621,(R Z6938 u104 104),Z1621,Z1621⟩,Z2800,Z3858⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4456 u56 56),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1148,Z6060,Z1148,Z1148⟩,⟨(R u101 Z1995 101),Z7360,(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u116 (R u108 Z3092 108) 116)⟩,⟨⟨Z391,(R (R Z4809 u8 8) u56 56),Z391,Z391⟩,⟨(R u74 Z1352 74),(R (R (R Z6400 u18 18) u82 82) u128 128),(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u46 Z2335 46),(R (R (R Z7544 u18 18) u82 82) u104 104),(R u46 Z2335 46),(R u46 Z2335 46)⟩,Z3359⟩,⟨⟨Z640,Z5125,Z640,Z640⟩,⟨Z1520,(R (R Z6797 u18 18) u82 82),Z1520,Z1520⟩,(R u116 Z2675 116),Z3653⟩,⟨⟨Z806,Z5616,Z806,Z806⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z7000 u128 128),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2839,(R Z3992 u8 8)⟩⟩,⟨⟨⟨(R Z167 u8 8),Z4548,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u85 Z1187 85),Z6164,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u46 Z2134 46),(R (R Z7409 u18 18) u82 82),(R u46 Z2134 46),(R u46 Z2134 46)⟩,(R u121 Z3149 121)⟩,⟨⟨(R u74 Z498 74),Z4904,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1394,(R Z6571 u104 104),Z1394,Z1394⟩,⟨Z2428,(R Z7681 u128 128),Z2428,Z2428⟩,Z3436⟩,⟨⟨(R u46 Z681 46),(R Z5183 u56 56),(R u46 Z681 46),(R u46 Z681 46)⟩,⟨Z1539,Z6843,Z1539,Z1539⟩,(R u116 Z2696 116),Z3721⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R Z5747 u56 56),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1762,Z7065,Z1762,Z1762⟩,(R u57 Z2917 57),Z4080⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4248,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u116 Z1025 116),Z5965,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R (R Z1844 u44 44) u52 52),(R Z7136 u128 128),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,(R u57 Z2949 57)⟩,⟨⟨Z287,Z4708,Z287,Z287⟩,⟨Z1241,(R Z6320 u104 104),Z1241,Z1241⟩,⟨(R u108 Z2253 108),(R Z7488 u128 128),(R u108 Z2253 108),(R u108 Z2253 108)⟩,Z3252⟩,⟨⟨(R u91 Z558 91),Z5060,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1446,(R (R Z6717 u18 18) u82 82),Z1446,Z1446⟩,⟨(R u121 Z2516 121),(R Z7809 u104 104),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3564⟩,⟨⟨Z742,Z5256,Z742,Z742⟩,⟨(R u91 Z1584 91),Z6892,(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2760,Z3811⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4388,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1115,Z6018,Z1115,Z1115⟩,⟨(R u101 Z1892 101),(R (R Z7308 u18 18) u82 82),(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R Z347 u69 69),(R Z4765 u8 8),(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z6383 u18 18) u82 82),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u46 (R u37 Z2285 37) 46),(R (R (R Z7523 u18 18) u82 82) u104 104),(R u46 (R u37 Z2285 37) 46),(R u46 (R u37 Z2285 37) 46)⟩,(R u48 Z3280 48)⟩,⟨⟨(R u74 Z603 74),Z5096,(R u74 Z603 74),(R u74 Z603 74)⟩,⟨Z1501,Z6770,Z1501,Z1501⟩,Z2606,Z3613⟩,⟨⟨Z770,Z5487,Z770,Z770⟩,⟨Z1635,(R Z6945 u128 128),Z1635,Z1635⟩,Z2804,Z3862⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4472,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1167,Z6082,Z1167,Z1167⟩,⟨(R u101 Z1999 101),(R Z7374 u104 104),(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u57 Z3106 57)⟩,⟨⟨(R Z402 u104 104),(R Z4846 u8 8),(R Z402 u104 104),(R Z402 u104 104)⟩,⟨(R u27 Z1377 27),Z6473,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u48 (R u46 Z2345 46) 48),(R (R (R Z7560 u18 18) u82 82) u128 128),(R u48 (R u46 Z2345 46) 48),(R u48 (R u46 Z2345 46) 48)⟩,Z3376⟩,⟨⟨Z648,(R Z5134 u56 56),Z648,Z648⟩,⟨Z1526,(R (R Z6804 u18 18) u82 82),Z1526,Z1526⟩,(R u116 Z2680 116),Z3663⟩,⟨⟨Z814,(R Z5648 u56 56),Z814,Z814⟩,⟨(R u101 (R u65 Z1698 65) 101),Z7007,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,Z2853,(R Z4012 u8 8)⟩⟩,⟨⟨⟨Z185,Z4580,Z185,Z185⟩,⟨Z1193,Z6245,Z1193,Z1193⟩,⟨(R u108 Z2157 108),Z7429,(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R u46 Z3166 46)⟩,⟨⟨(R u74 Z506 74),Z4916,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R u27 Z1399 27),(R Z6610 u104 104),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2432 u112 112),(R Z7733 u104 104),(R Z2432 u112 112),(R Z2432 u112 112)⟩,Z3443⟩,⟨⟨(R u46 Z691 46),(R Z5188 u56 56),(R u46 Z691 46),(R u46 Z691 46)⟩,⟨Z1543,(R Z6848 u104 104),Z1543,Z1543⟩,Z2700,Z3746⟩,⟨⟨(R u27 Z954 27),Z5767,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R Z1786 u39 39),(R Z7074 u104 104),(R Z1786 u39 39),(R Z1786 u39 39)⟩,(R u57 Z2925 57),Z4120⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4284,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1036 u82 82),(R (R Z5974 u18 18) u82 82),(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R u116 (R u108 Z1852 108) 116),(R Z7144 u128 128),(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,(R u57 Z2954 57)⟩,⟨⟨(R Z295 u69 69),(R Z4720 u56 56),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1245,(R (R Z6357 u18 18) u82 82),Z1245,Z1245⟩,⟨(R u108 Z2263 108),(R (R (R Z7504 u18 18) u82 82) u104 104),(R u108 Z2263 108),(R u108 Z2263 108)⟩,(R Z3259 u128 128)⟩,⟨⟨Z582,Z5070,Z582,Z582⟩,⟨(R Z1469 u21 21),Z6726,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2547,(R (R Z7816 u104 104) u128 128),Z2547,Z2547⟩,Z3574⟩,⟨⟨Z753,Z5347,Z753,Z753⟩,⟨(R u91 Z1591 91),(R (R Z6918 u18 18) u82 82),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R (R Z2777 u38 38) u56 56),Z3823⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4416,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u85 Z1125 85),(R Z6028 u128 128),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u101 Z1898 101),(R (R Z7317 u18 18) u82 82),(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R Z352 u69 69),(R (R Z4780 u8 8) u56 56),(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z6391 u18 18) u82 82),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z2313 101),(R (R (R Z7530 u18 18) u82 82) u128 128),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3321⟩,⟨⟨(R u108 (R u74 Z607 74) 108),Z5105,(R u108 (R u74 Z607 74) 108),(R u108 (R u74 Z607 74) 108)⟩,⟨Z1507,(R (R Z6779 u18 18) u82 82),Z1507,Z1507⟩,(R u116 Z2621 116),Z3635⟩,⟨⟨Z777,Z5516,Z777,Z777⟩,⟨Z1646,(R (R Z6950 u18 18) u82 82),Z1646,Z1646⟩,Z2821,Z3868⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4512,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u85 Z1177 85),Z6112,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u57 Z2067 57),(R Z7397 u128 128),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u57 Z3118 57)⟩,⟨⟨Z406,(R Z4863 u8 8),Z406,Z406⟩,⟨(R u91 Z1383 91),(R Z6501 u104 104),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u48 Z2388 48),(R Z7644 u104 104),(R u48 Z2388 48),(R u48 Z2388 48)⟩,Z3384⟩,⟨⟨(R Z666 u69 69),Z5152,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1530,(R Z6821 u104 104),Z1530,Z1530⟩,(R u116 Z2686 116),Z3689⟩,⟨⟨Z824,Z5671,Z824,Z824⟩,⟨Z1726,(R Z7014 u104 104),Z1726,Z1726⟩,Z2857,(R Z4032 u8 8)⟩⟩,⟨⟨⟨Z190,Z4612,Z190,Z190⟩,⟨Z1202,(R Z6264 u104 104),Z1202,Z1202⟩,⟨Z2170,Z7441,Z2170,Z2170⟩,(R u46 Z3178 46)⟩,⟨⟨(R u74 Z510 74),Z4934,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R u27 Z1403 27),(R Z6620 u104 104),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u48 (R u46 Z2438 46) 48),(R Z7746 u104 104),(R u48 (R u46 Z2438 46) 48),(R u48 (R u46 Z2438 46) 48)⟩,Z3477⟩,⟨⟨(R u74 Z702 74),Z5192,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1547,(R Z6855 u128 128),Z1547,Z1547⟩,(R u37 Z2712 37),Z3775⟩,⟨⟨(R u91 Z973 91),(R Z5785 u56 56),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1812,(R (R Z7084 u18 18) u82 82),Z1812,Z1812⟩,(R u121 Z2931 121),Z4168⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4312,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z5994,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u108 Z1859 108),(R (R Z7151 u104 104) u128 128),(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R u121 Z2975 121)⟩,⟨⟨Z300,(R (R Z4747 u8 8) u56 56),Z300,Z300⟩,⟨Z1250,(R (R Z6363 u18 18) u82 82),Z1250,Z1250⟩,⟨(R (R u108 Z2271 108) u112 112),(R (R (R Z7511 u18 18) u82 82) u128 128),(R (R u108 Z2271 108) u112 112),(R (R u108 Z2271 108) u112 112)⟩,Z3265⟩,⟨⟨(R (R Z589 u10 10) u44 44),Z5074,(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨Z1476,(R (R Z6734 u18 18) u82 82),Z1476,Z1476⟩,⟨(R u116 Z2570 116),(R Z7848 u128 128),(R u116 Z2570 116),(R u116 Z2570 116)⟩,Z3589⟩,⟨⟨Z758,Z5361,Z758,Z758⟩,⟨(R u91 Z1598 91),Z6927,(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2792,Z3835⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4432,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1136,(R (R Z6045 u18 18) u82 82),Z1136,Z1136⟩,⟨(R u101 Z1937 101),Z7343,(R u101 Z1937 101),(R u101 Z1937 101)⟩,Z3052⟩,⟨⟨Z384,(R (R Z4795 u8 8) u56 56),Z384,Z384⟩,⟨(R Z1330 u10 10),(R (R Z6395 u18 18) u82 82),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u101 Z2322 101),(R (R Z7537 u18 18) u82 82),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3341⟩,⟨⟨Z618,Z5115,Z618,Z618⟩,⟨Z1511,(R Z6792 u128 128),Z1511,Z1511⟩,(R u116 Z2630 116),Z3642⟩,⟨⟨(R u48 Z787 48),Z5590,(R u48 Z787 48),(R u48 Z787 48)⟩,⟨(R Z1656 u128 128),(R (R Z6957 u18 18) u82 82),(R Z1656 u128 128),(R Z1656 u128 128)⟩,(R (R Z2830 u39 39) u56 56),Z3883⟩⟩,⟨⟨⟨Z161,Z4532,Z161,Z161⟩,⟨Z1182,(R Z6139 u104 104),Z1182,Z1182⟩,⟨(R u121 Z2106 121),(R (R Z7402 u18 18) u82 82),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 Z3138 121)⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R Z4874 u8 8),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u91 Z1388 91),Z6562,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2408 u39 39),(R Z7659 u128 128),(R Z2408 u39 39),(R Z2408 u39 39)⟩,Z3390⟩,⟨⟨Z671,Z5171,Z671,Z671⟩,⟨Z1535,Z6829,Z1535,Z1535⟩,(R u116 Z2692 116),Z3696⟩,⟨⟨(R Z828 u112 112),Z5699,(R Z828 u112 112),(R Z828 u112 112)⟩,⟨Z1755,(R Z7036 u128 128),Z1755,Z1755⟩,(R u116 Z2892 116),(R Z4048 u8 8)⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z4644,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R (R Z1227 u8 8) u56 56),(R (R Z6294 u18 18) u82 82),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u108 Z2198 108),(R Z7463 u104 104),(R u108 Z2198 108),(R u108 Z2198 108)⟩,(R Z3206 u128 128)⟩,⟨⟨(R u27 Z520 27),Z4989,(R u27 Z520 27),(R u27 Z520 27)⟩,⟨(R u91 Z1423 91),(R (R Z6626 u104 104) u128 128),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u48 Z2445 48),Z7766,(R u48 Z2445 48),(R u48 Z2445 48)⟩,Z3509⟩,⟨⟨(R u74 Z709 74),Z5235,(R u74 Z709 74),(R u74 Z709 74)⟩,⟨(R u27 Z1554 27),(R (R Z6862 u104 104) u128 128),(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R u101 Z2732 101),Z3783⟩,⟨⟨(R u91 Z982 91),Z5860,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1817,(R (R Z7090 u18 18) u82 82),Z1817,Z1817⟩,(R u121 Z2936 121),Z4188⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4236,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1011 u18 18) u52 52),Z5954,(R (R Z1011 u18 18) u52 52),(R (R Z1011 u18 18) u52 52)⟩,⟨Z1831,Z7116,Z1831,Z1831⟩,Z2946⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z4692,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1236,Z6313,Z1236,Z1236⟩,⟨Z2222,Z7481,Z2222,Z2222⟩,Z3219⟩,⟨⟨(R u91 Z554 91),Z5048,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1428 91),(R Z6688 u128 128),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u57 Z2490 57),(R Z7774 u104 104),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3550⟩,⟨⟨Z726,Z5252,Z726,Z726⟩,⟨(R u27 Z1570 27),(R Z6882 u128 128),(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R u101 (R u85 Z2745 85) 101),Z3792⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4348,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1109,(R Z5999 u104 104),Z1109,Z1109⟩,⟨(R u101 Z1889 101),Z7297,(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R u121 Z2980 121)⟩,⟨⟨Z331,(R Z4759 u8 8),Z331,Z331⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R (R Z6371 u18 18) u82 82) u104 104),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u46 (R u37 Z2278 37) 46),(R (R Z7520 u18 18) u82 82),(R u46 (R u37 Z2278 37) 46),(R u46 (R u37 Z2278 37) 46)⟩,(R u48 Z3274 48)⟩,⟨⟨(R u108 (R u74 Z595 74) 108),Z5086,(R u108 (R u74 Z595 74) 108),(R u108 (R u74 Z595 74) 108)⟩,⟨(R u85 Z1493 85),(R (R Z6765 u18 18) u82 82),(R u85 Z1493 85),(R u85 Z1493 85)⟩,Z2584,Z3598⟩,⟨⟨Z765,(R Z5469 u56 56),Z765,Z765⟩,⟨Z1622,Z6941,Z1622,Z1622⟩,Z2801,Z3859⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4460,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1154,Z6068,Z1154,Z1154⟩,⟨(R u101 Z1996 101),(R Z7362 u104 104),(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u108 Z3094 108)⟩,⟨⟨Z393,(R Z4811 u8 8),Z393,Z393⟩,⟨(R Z1355 u82 82),(R Z6461 u104 104),(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨(R u46 Z2336 46),(R (R (R (R Z7545 u18 18) u82 82) u104 104) u128 128),(R u46 Z2336 46),(R u46 Z2336 46)⟩,Z3372⟩,⟨⟨Z642,Z5128,Z642,Z642⟩,⟨Z1521,(R (R (R Z6798 u18 18) u82 82) u104 104),Z1521,Z1521⟩,(R u116 Z2677 116),Z3656⟩,⟨⟨Z808,Z5640,Z808,Z808⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z7001 u104 104),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,Z2840,(R Z4000 u8 8)⟩⟩,⟨⟨⟨Z172,Z4552,Z172,Z172⟩,⟨(R u85 Z1188 85),Z6233,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u108 Z2145 108),(R (R (R Z7410 u18 18) u82 82) u128 128),(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R u121 Z3150 121)⟩,⟨⟨(R u74 Z499 74),Z4907,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u27 Z1396 27),(R Z6572 u104 104),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2429 u112 112),(R Z7686 u128 128),(R Z2429 u112 112),(R Z2429 u112 112)⟩,Z3437⟩,⟨⟨Z685,Z5184,Z685,Z685⟩,⟨Z1540,Z6845,Z1540,Z1540⟩,(R u116 Z2697 116),Z3722⟩,⟨⟨(R u27 Z938 27),(R Z5748 u56 56),(R u27 Z938 27),(R u27 Z938 27)⟩,⟨Z1763,(R (R Z7068 u18 18) u82 82),Z1763,Z1763⟩,(R u57 Z2918 57),(R Z4108 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4252,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u116 Z1033 116),Z5966,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R u108 Z1846 108),(R Z7137 u104 104),(R u108 Z1846 108),(R u108 Z1846 108)⟩,(R u57 Z2950 57)⟩,⟨⟨Z289,(R Z4712 u56 56),Z289,Z289⟩,⟨Z1242,(R Z6345 u128 128),Z1242,Z1242⟩,⟨(R u108 Z2257 108),(R (R Z7501 u18 18) u82 82),(R u108 Z2257 108),(R u108 Z2257 108)⟩,Z3253⟩,⟨⟨Z560,Z5061,Z560,Z560⟩,⟨Z1447,Z6721,Z1447,Z1447⟩,⟨(R u121 Z2529 121),(R Z7810 u104 104),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3568⟩,⟨⟨Z747,Z5276,Z747,Z747⟩,⟨(R u91 Z1585 91),(R Z6893 u104 104),(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2771,Z3816⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4400,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1117 u18 18) u21 21),Z6020,(R (R Z1117 u18 18) u21 21),(R (R Z1117 u18 18) u21 21)⟩,⟨(R u101 Z1894 101),(R (R Z7310 u18 18) u82 82),(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R Z348 u69 69),(R Z4766 u8 8),(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z6384 u18 18) u82 82),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u37 Z2290 37),(R (R Z7526 u18 18) u82 82),(R u37 Z2290 37),(R u37 Z2290 37)⟩,(R u48 Z3283 48)⟩,⟨⟨(R u108 (R u74 Z604 74) 108),(R Z5098 u56 56),(R u108 (R u74 Z604 74) 108),(R u108 (R u74 Z604 74) 108)⟩,⟨Z1502,(R Z6771 u104 104),Z1502,Z1502⟩,Z2613,Z3620⟩,⟨⟨Z771,(R Z5503 u56 56),Z771,Z771⟩,⟨Z1640,(R (R Z6947 u18 18) u82 82),Z1640,Z1640⟩,Z2805,Z3863⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4476,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1168,Z6083,Z1168,Z1168⟩,⟨(R u101 Z2000 101),(R Z7375 u104 104),(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u57 Z3111 57)⟩,⟨⟨(R Z403 u104 104),(R Z4847 u8 8),(R Z403 u104 104),(R Z403 u104 104)⟩,⟨(R u91 Z1379 91),Z6481,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u46 (R Z2354 u38 38) 46),(R (R Z7564 u18 18) u82 82),(R u46 (R Z2354 u38 38) 46),(R u46 (R Z2354 u38 38) 46)⟩,Z3378⟩,⟨⟨Z654,Z5135,Z654,Z654⟩,⟨Z1527,(R (R (R Z6805 u18 18) u82 82) u128 128),Z1527,Z1527⟩,(R u116 Z2682 116),Z3665⟩,⟨⟨Z815,Z5650,Z815,Z815⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z7008 u128 128),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,Z2854,(R Z4016 u8 8)⟩⟩,⟨⟨⟨Z186,Z4584,Z186,Z186⟩,⟨Z1194,Z6249,Z1194,Z1194⟩,⟨(R u108 (R u74 Z2158 74) 108),Z7431,(R u108 (R u74 Z2158 74) 108),(R u108 (R u74 Z2158 74) 108)⟩,(R u46 Z3172 46)⟩,⟨⟨(R u74 Z507 74),(R Z4917 u56 56),(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R u27 Z1400 27),(R Z6617 u104 104),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R Z2433 u112 112),(R Z7740 u128 128),(R Z2433 u112 112),(R Z2433 u112 112)⟩,Z3446⟩,⟨⟨(R u74 Z698 74),(R Z5189 u56 56),(R u74 Z698 74),(R u74 Z698 74)⟩,⟨Z1544,Z6851,Z1544,Z1544⟩,(R u37 Z2703 37),Z3750⟩,⟨⟨(R u91 Z967 91),Z5778,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z1787 u39 39),Z7079,(R Z1787 u39 39),(R Z1787 u39 39)⟩,(R u57 Z2927 57),Z4148⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4292,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u85 Z1070 85),(R (R Z5976 u18 18) u82 82),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u108 Z1853 108),(R Z7147 u104 104),(R u108 Z1853 108),(R u108 Z1853 108)⟩,(R u57 Z2955 57)⟩,⟨⟨(R Z296 u69 69),Z4724,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1247,(R (R Z6359 u18 18) u82 82),Z1247,Z1247⟩,⟨(R u108 Z2264 108),(R (R Z7507 u18 18) u82 82),(R u108 Z2264 108),(R u108 Z2264 108)⟩,(R Z3260 u128 128)⟩,⟨⟨(R Z586 u10 10),Z5071,(R Z586 u10 10),(R Z586 u10 10)⟩,⟨Z1470,Z6728,Z1470,Z1470⟩,⟨Z2558,(R (R Z7817 u104 104) u128 128),Z2558,Z2558⟩,Z3575⟩,⟨⟨Z754,Z5357,Z754,Z754⟩,⟨(R u91 Z1592 91),Z6921,(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R Z2778 u38 38),Z3824⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4420,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u85 Z1129 85),Z6032,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u101 Z1899 101),(R (R (R Z7319 u18 18) u82 82) u128 128),(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z380,(R Z4781 u8 8),Z380,Z380⟩,⟨Z1307,(R (R Z6392 u18 18) u82 82),Z1307,Z1307⟩,⟨(R u101 Z2316 101),(R (R (R Z7531 u18 18) u82 82) u104 104),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3322⟩,⟨⟨(R u108 Z609 108),Z5110,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1508,(R Z6785 u104 104),Z1508,Z1508⟩,(R u116 Z2623 116),Z3637⟩,⟨⟨Z778,Z5518,Z778,Z778⟩,⟨Z1649,(R (R (R Z6951 u18 18) u82 82) u104 104),Z1649,Z1649⟩,Z2824,Z3875⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4516,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u85 Z1178 85),(R (R Z6113 u18 18) u82 82),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u57 Z2070 57),(R (R Z7399 u18 18) u82 82),(R u57 Z2070 57),(R u57 Z2070 57)⟩,(R u121 Z3132 121)⟩,⟨⟨(R u1 Z417 1),(R (R Z4864 u8 8) u56 56),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u91 Z1384 91),Z6513,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u48 Z2389 48),Z7649,(R u48 Z2389 48),(R u48 Z2389 48)⟩,Z3385⟩,⟨⟨(R Z668 u69 69),Z5155,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1531,Z6824,Z1531,Z1531⟩,(R u116 Z2688 116),Z3690⟩,⟨⟨(R Z825 u112 112),Z5684,(R Z825 u112 112),(R Z825 u112 112)⟩,⟨(R Z1734 u38 38),(R (R Z7015 u104 104) u128 128),(R Z1734 u38 38),(R Z1734 u38 38)⟩,Z2858,(R (R Z4036 u8 8) u56 56)⟩⟩,⟨⟨⟨Z191,Z4616,Z191,Z191⟩,⟨Z1206,Z6276,Z1206,Z1206⟩,⟨(R Z2193 u44 44),(R Z7445 u104 104),(R Z2193 u44 44),(R Z2193 u44 44)⟩,Z3193⟩,⟨⟨(R u74 Z511 74),(R Z4962 u56 56),(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R u27 Z1404 27),(R Z6622 u104 104),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u48 (R u46 Z2439 46) 48),(R (R Z7747 u104 104) u128 128),(R u48 (R u46 Z2439 46) 48),(R u48 (R u46 Z2439 46) 48)⟩,Z3479⟩,⟨⟨(R u74 Z703 74),Z5196,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1549,(R Z6858 u104 104),Z1549,Z1549⟩,(R u37 Z2714 37),Z3776⟩,⟨⟨(R u91 Z977 91),Z5788,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1813,(R (R Z7085 u18 18) u82 82),Z1813,Z1813⟩,(R u121 Z2932 121),Z4172⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4320,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z5995,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u116 Z1860 116),(R Z7171 u128 128),(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R u121 Z2976 121)⟩,⟨⟨(R (R Z322 u8 8) u39 39),(R Z4751 u8 8),(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨Z1251,(R (R Z6365 u18 18) u82 82),Z1251,Z1251⟩,⟨(R (R u108 Z2272 108) u112 112),(R (R Z7512 u18 18) u82 82),(R (R u108 Z2272 108) u112 112),(R (R u108 Z2272 108) u112 112)⟩,(R u48 Z3267 48)⟩,⟨⟨(R Z590 u44 44),Z5075,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u85 Z1481 85),Z6738,(R u85 Z1481 85),(R u85 Z1481 85)⟩,Z2573,Z3591⟩,⟨⟨Z759,Z5381,Z759,Z759⟩,⟨Z1603,(R (R Z6932 u18 18) u82 82),Z1603,Z1603⟩,Z2794,Z3839⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4436,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1137,(R (R Z6046 u18 18) u82 82),Z1137,Z1137⟩,⟨(R u101 Z1938 101),Z7350,(R u101 Z1938 101),(R u101 Z1938 101)⟩,(R Z3074 u52 52)⟩,⟨⟨Z385,(R Z4799 u8 8),Z385,Z385⟩,⟨(R (R Z1331 u10 10) u18 18),(R (R (R Z6397 u18 18) u82 82) u128 128),(R (R Z1331 u10 10) u18 18),(R (R Z1331 u10 10) u18 18)⟩,⟨(R Z2325 u110 110),(R (R (R Z7538 u18 18) u82 82) u128 128),(R Z2325 u110 110),(R Z2325 u110 110)⟩,Z3351⟩,⟨⟨Z621,Z5121,Z621,Z621⟩,⟨Z1512,(R (R Z6794 u18 18) u82 82),Z1512,Z1512⟩,Z2632,Z3644⟩,⟨⟨(R u48 Z790 48),Z5593,(R u48 Z790 48),(R u48 Z790 48)⟩,⟨(R Z1657 u128 128),(R (R (R Z6958 u18 18) u82 82) u128 128),(R Z1657 u128 128),(R Z1657 u128 128)⟩,(R (R Z2831 u39 39) u56 56),(R Z3976 u8 8)⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4536,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1183,(R Z6140 u104 104),Z1183,Z1183⟩,⟨Z2112,(R (R (R Z7403 u18 18) u82 82) u104 104),Z2112,Z2112⟩,(R u121 Z3142 121)⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R Z4882 u8 8),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u91 Z1389 91),Z6564,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2424,(R Z7662 u104 104),Z2424,Z2424⟩,Z3401⟩,⟨⟨Z673,Z5178,Z673,Z673⟩,⟨Z1536,Z6830,Z1536,Z1536⟩,(R u116 Z2693 116),Z3716⟩,⟨⟨(R Z829 u112 112),Z5700,(R Z829 u112 112),(R Z829 u112 112)⟩,⟨Z1759,Z7053,Z1759,Z1759⟩,(R u116 Z2898 116),Z4060⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z4648,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1229,(R (R Z6295 u18 18) u82 82),Z1229,Z1229⟩,⟨(R u108 Z2201 108),(R Z7465 u104 104),(R u108 Z2201 108),(R u108 Z2201 108)⟩,(R (R Z3207 u110 110) u128 128)⟩,⟨⟨(R u27 Z522 27),Z4997,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1424 91),(R (R Z6628 u104 104) u128 128),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u48 (R u46 Z2449 46) 48),(R Z7767 u128 128),(R u48 (R u46 Z2449 46) 48),(R u48 (R u46 Z2449 46) 48)⟩,Z3512⟩,⟨⟨Z711,Z5242,Z711,Z711⟩,⟨(R u27 Z1560 27),Z6875,(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R u101 (R u85 Z2736 85) 101),Z3784⟩,⟨⟨Z985,(R Z5865 u56 56),Z985,Z985⟩,⟨Z1818,(R (R Z7092 u18 18) u82 82),Z1818,Z1818⟩,(R u121 Z2939 121),Z4192⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4240 u56 56),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z1013 u18 18) u52 52),Z5958,(R (R Z1013 u18 18) u52 52),(R (R Z1013 u18 18) u52 52)⟩,⟨(R (R Z1842 u44 44) u52 52),(R Z7129 u104 104),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,(R u57 Z2947 57)⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z4700,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1237,(R Z6317 u104 104),Z1237,Z1237⟩,⟨(R u108 Z2251 108),(R Z7482 u128 128),(R u108 Z2251 108),(R u108 Z2251 108)⟩,Z3234⟩,⟨⟨(R u91 Z555 91),(R Z5052 u56 56),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1429 91),Z6704,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u57 Z2493 57),(R (R Z7775 u104 104) u128 128),(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3551⟩,⟨⟨Z733,Z5253,Z733,Z733⟩,⟨(R u27 Z1572 27),(R Z6883 u128 128),(R u27 Z1572 27),(R u27 Z1572 27)⟩,(R u101 (R u85 Z2746 85) 101),Z3801⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4364,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1110,(R Z6000 u104 104),Z1110,Z1110⟩,⟨(R u101 Z1890 101),(R Z7299 u104 104),(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R u121 Z2981 121)⟩,⟨⟨Z334,(R Z4762 u8 8),Z334,Z334⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R (R Z6372 u18 18) u82 82) u104 104),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u46 (R u37 Z2281 37) 46),(R (R (R Z7521 u18 18) u82 82) u128 128),(R u46 (R u37 Z2281 37) 46),(R u46 (R u37 Z2281 37) 46)⟩,(R u48 Z3276 48)⟩,⟨⟨(R u108 Z598 108),Z5092,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨Z1496,Z6767,Z1496,Z1496⟩,(R Z2592 u82 82),Z3602⟩,⟨⟨Z766,Z5472,Z766,Z766⟩,⟨Z1626,Z6943,Z1626,Z1626⟩,Z2802,Z3860⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4464,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1156,(R Z6070 u104 104),Z1156,Z1156⟩,⟨(R u101 Z1997 101),Z7365,(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u116 (R u108 Z3098 108) 116)⟩,⟨⟨Z396,(R (R Z4822 u8 8) u56 56),Z396,Z396⟩,⟨(R u27 Z1365 27),(R Z6463 u104 104),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u48 (R u46 Z2341 46) 48),(R (R Z7558 u18 18) u82 82),(R u48 (R u46 Z2341 46) 48),(R u48 (R u46 Z2341 46) 48)⟩,Z3373⟩,⟨⟨Z643,Z5129,Z643,Z643⟩,⟨Z1524,(R (R Z6801 u18 18) u82 82),Z1524,Z1524⟩,(R u116 Z2678 116),Z3660⟩,⟨⟨Z809,Z5641,Z809,Z809⟩,⟨(R u37 (R u1 Z1678 1) 37),Z7004,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,Z2841,(R Z4004 u8 8)⟩⟩,⟨⟨⟨Z176,Z4572,Z176,Z176⟩,⟨(R u85 Z1189 85),(R (R Z6237 u18 18) u82 82),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u108 (R u74 Z2147 74) 108),Z7425,(R u108 (R u74 Z2147 74) 108),(R u108 (R u74 Z2147 74) 108)⟩,Z3155⟩,⟨⟨(R u74 Z501 74),Z4908,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u27 Z1397 27),Z6581,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2430 u112 112),(R Z7696 u128 128),(R Z2430 u112 112),(R Z2430 u112 112)⟩,Z3439⟩,⟨⟨(R u46 Z686 46),Z5185,(R u46 Z686 46),(R u46 Z686 46)⟩,⟨Z1541,Z6846,Z1541,Z1541⟩,(R u116 Z2698 116),Z3724⟩,⟨⟨(R u27 Z941 27),(R Z5749 u56 56),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1765,Z7071,Z1765,Z1765⟩,(R u57 Z2919 57),Z4112⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4272,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u116 Z1034 116),Z5969,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u116 Z1847 116),Z7142,(R u116 Z1847 116),(R u116 Z1847 116)⟩,(R u57 Z2951 57)⟩,⟨⟨Z293,(R Z4715 u56 56),Z293,Z293⟩,⟨Z1243,(R (R Z6353 u18 18) u82 82),Z1243,Z1243⟩,⟨(R u108 Z2258 108),(R (R Z7502 u18 18) u82 82),(R u108 Z2258 108),(R u108 Z2258 108)⟩,Z3257⟩,⟨⟨Z565,Z5065,Z565,Z565⟩,⟨Z1457,Z6722,Z1457,Z1457⟩,⟨Z2537,(R (R Z7811 u104 104) u128 128),Z2537,Z2537⟩,Z3569⟩,⟨⟨Z751,Z5310,Z751,Z751⟩,⟨(R u91 Z1586 91),(R Z6900 u128 128),(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R (R Z2774 u38 38) u56 56),Z3817⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4404,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u85 Z1123 85),Z6022,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R u101 Z1895 101),(R (R (R Z7312 u18 18) u82 82) u104 104),(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R Z349 u69 69),(R Z4769 u8 8),(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z6389 u18 18) u82 82),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u37 Z2291 37),(R (R Z7528 u18 18) u82 82),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3317⟩,⟨⟨(R u74 Z605 74),Z5100,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1505,Z6774,Z1505,Z1505⟩,(R Z2616 u52 52),Z3632⟩,⟨⟨Z773,(R Z5504 u56 56),Z773,Z773⟩,⟨Z1643,(R (R Z6948 u18 18) u82 82),Z1643,Z1643⟩,Z2806,Z3864⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4504,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u85 Z1175 85),Z6084,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R Z2009 u104 104),(R (R Z7376 u104 104) u128 128),(R Z2009 u104 104),(R Z2009 u104 104)⟩,(R u57 Z3112 57)⟩,⟨⟨(R Z404 u104 104),(R (R Z4855 u8 8) u56 56),(R Z404 u104 104),(R Z404 u104 104)⟩,⟨(R u91 Z1380 91),Z6483,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2382,(R (R (R Z7565 u18 18) u82 82) u128 128),Z2382,Z2382⟩,Z3380⟩,⟨⟨Z660,(R Z5144 u56 56),Z660,Z660⟩,⟨Z1528,Z6819,Z1528,Z1528⟩,(R u116 Z2684 116),Z3668⟩,⟨⟨Z817,Z5666,Z817,Z817⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z7011 u104 104),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,Z2855,(R Z4020 u8 8)⟩⟩,⟨⟨⟨Z188,Z4588,Z188,Z188⟩,⟨Z1199,Z6257,Z1199,Z1199⟩,⟨(R u108 (R u74 Z2159 74) 108),Z7432,(R u108 (R u74 Z2159 74) 108),(R u108 (R u74 Z2159 74) 108)⟩,Z3173⟩,⟨⟨(R u74 Z508 74),Z4918,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R u27 Z1401 27),(R Z6618 u104 104),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2434,(R Z7743 u104 104),Z2434,Z2434⟩,Z3463⟩,⟨⟨Z699,Z5190,Z699,Z699⟩,⟨Z1545,Z6853,Z1545,Z1545⟩,(R u37 Z2706 37),Z3756⟩,⟨⟨(R u91 Z970 91),Z5782,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R Z1788 u39 39),Z7080,(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R u57 Z2929 57),Z4152⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4304,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u85 Z1073 85),Z5992,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u116 Z1854 116),(R Z7149 u104 104),(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R u121 Z2973 121)⟩,⟨⟨(R Z297 u69 69),Z4728,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1248,(R (R Z6361 u18 18) u82 82),Z1248,Z1248⟩,⟨(R u108 Z2265 108),(R (R Z7509 u18 18) u82 82),(R u108 Z2265 108),(R u108 Z2265 108)⟩,(R Z3262 u128 128)⟩,⟨⟨(R (R Z587 u10 10) u44 44),Z5072,(R (R Z587 u10 10) u44 44),(R (R Z587 u10 10) u44 44)⟩,⟨(R Z1473 u21 21),Z6732,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨(R (R Z2563 u18 18) u52 52),Z7846,(R (R Z2563 u18 18) u52 52),(R (R Z2563 u18 18) u52 52)⟩,Z3577⟩,⟨⟨Z755,Z5358,Z755,Z755⟩,⟨(R u91 Z1596 91),Z6923,(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R (R Z2779 u38 38) u56 56),Z3830⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4424,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u85 Z1130 85),Z6042,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u101 Z1901 101),Z7333,(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z381,(R Z4782 u8 8),Z381,Z381⟩,⟨(R (R Z1328 u10 10) u18 18),(R (R Z6393 u18 18) u82 82),(R (R Z1328 u10 10) u18 18),(R (R Z1328 u10 10) u18 18)⟩,⟨(R u101 Z2317 101),(R (R Z7534 u18 18) u82 82),(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3327⟩,⟨⟨(R u108 Z610 108),Z5112,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1509,Z6790,Z1509,Z1509⟩,(R u116 Z2626 116),Z3639⟩,⟨⟨Z783,Z5529,Z783,Z783⟩,⟨(R Z1654 u128 128),(R (R Z6954 u18 18) u82 82),(R Z1654 u128 128),(R Z1654 u128 128)⟩,(R (R Z2827 u39 39) u56 56),Z3880⟩⟩,⟨⟨⟨Z139,Z4520,Z139,Z139⟩,⟨Z1180,(R (R Z6114 u18 18) u82 82),Z1180,Z1180⟩,⟨(R u121 Z2093 121),(R (R Z7400 u18 18) u82 82),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z3136 121)⟩,⟨⟨(R Z429 u10 10),(R Z4866 u8 8),(R Z429 u10 10),(R Z429 u10 10)⟩,⟨(R u91 Z1385 91),Z6527,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u48 Z2392 48),Z7650,(R u48 Z2392 48),(R u48 Z2392 48)⟩,Z3386⟩,⟨⟨(R Z669 u69 69),Z5156,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1533,Z6826,Z1533,Z1533⟩,(R u116 Z2690 116),Z3691⟩,⟨⟨(R Z826 u112 112),Z5695,(R Z826 u112 112),(R Z826 u112 112)⟩,⟨(R Z1735 u38 38),Z7028,(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u116 Z2886 116),(R Z4040 u8 8)⟩⟩,⟨⟨⟨Z192,Z4620,Z192,Z192⟩,⟨(R (R Z1224 u8 8) u56 56),(R Z6289 u128 128),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R Z2195 u44 44),Z7451,(R Z2195 u44 44),(R Z2195 u44 44)⟩,Z3202⟩,⟨⟨Z512,Z4979,Z512,Z512⟩,⟨(R u91 Z1421 91),(R Z6624 u104 104),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u48 Z2443 48),Z7761,(R u48 Z2443 48),(R u48 Z2443 48)⟩,Z3483⟩,⟨⟨Z705,Z5214,Z705,Z705⟩,⟨Z1551,(R Z6860 u104 104),Z1551,Z1551⟩,(R Z2722 u21 21),Z3778⟩,⟨⟨(R u91 Z979 91),Z5829,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1814,(R (R Z7086 u18 18) u82 82),Z1814,Z1814⟩,(R u121 Z2933 121),Z4180⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4324,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z5996,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u116 (R u108 Z1864 108) 116),(R Z7172 u128 128),(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,(R u121 Z2977 121)⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R Z4753 u8 8),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1252,(R (R Z6366 u18 18) u82 82),Z1252,Z1252⟩,⟨(R (R u108 Z2274 108) u112 112),(R (R (R Z7514 u18 18) u82 82) u104 104),(R (R u108 Z2274 108) u112 112),(R (R u108 Z2274 108) u112 112)⟩,Z3268⟩,⟨⟨(R (R Z591 u10 10) u44 44),Z5076,(R (R Z591 u10 10) u44 44),(R (R Z591 u10 10) u44 44)⟩,⟨(R u85 Z1482 85),(R Z6740 u104 104),(R u85 Z1482 85),(R u85 Z1482 85)⟩,(R u116 Z2578 116),Z3593⟩,⟨⟨Z760,(R Z5427 u56 56),Z760,Z760⟩,⟨Z1606,Z6935,Z1606,Z1606⟩,Z2795,Z3840⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4448,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1141,(R (R Z6047 u18 18) u82 82),Z1141,Z1141⟩,⟨(R u101 Z1941 101),(R Z7354 u104 104),(R u101 Z1941 101),(R u101 Z1941 101)⟩,(R (R Z3076 u44 44) u52 52)⟩,⟨⟨Z387,(R Z4802 u8 8),Z387,Z387⟩,⟨(R u74 Z1345 74),(R (R (R Z6398 u18 18) u82 82) u128 128),(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R u48 (R u46 Z2330 46) 48),(R (R (R Z7541 u18 18) u82 82) u104 104),(R u48 (R u46 Z2330 46) 48),(R u48 (R u46 Z2330 46) 48)⟩,Z3352⟩,⟨⟨Z622,Z5122,Z622,Z622⟩,⟨Z1518,(R (R Z6795 u18 18) u82 82),Z1518,Z1518⟩,Z2639,Z3645⟩,⟨⟨(R u48 Z796 48),Z5595,(R u48 Z796 48),(R u48 Z796 48)⟩,⟨(R Z1658 u128 128),(R Z6993 u104 104),(R Z1658 u128 128),(R Z1658 u128 128)⟩,Z2834,(R Z3984 u8 8)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z4540 u56 56),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1184,Z6160,Z1184,Z1184⟩,⟨Z2117,(R (R Z7406 u18 18) u82 82),Z2117,Z2117⟩,(R u121 Z3143 121)⟩,⟨⟨(R u74 Z488 74),(R (R Z4899 u8 8) u56 56),(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u91 Z1392 91),(R Z6569 u104 104),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2425,(R Z7664 u104 104),Z2425,Z2425⟩,Z3432⟩,⟨⟨(R u46 Z675 46),Z5180,(R u46 Z675 46),(R u46 Z675 46)⟩,⟨Z1537,Z6834,Z1537,Z1537⟩,(R u116 Z2694 116),Z3718⟩,⟨⟨(R (R Z852 u18 18) u21 21),(R Z5703 u56 56),(R (R Z852 u18 18) u21 21),(R (R Z852 u18 18) u21 21)⟩,⟨Z1760,(R (R Z7054 u18 18) u82 82),Z1760,Z1760⟩,(R (R Z2909 u104 104) u128 128),Z4064⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R Z4680 u56 56),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1232,(R (R Z6296 u18 18) u82 82),Z1232,Z1232⟩,⟨(R u108 Z2203 108),(R Z7466 u104 104),(R u108 Z2203 108),(R u108 Z2203 108)⟩,(R (R Z3208 u110 110) u128 128)⟩,⟨⟨(R u27 Z531 27),Z4999,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1425 91),Z6677,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u48 (R u46 Z2450 46) 48),(R Z7768 u128 128),(R u48 (R u46 Z2450 46) 48),(R u48 (R u46 Z2450 46) 48)⟩,Z3530⟩,⟨⟨(R u74 Z714 74),Z5244,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u27 Z1564 27),Z6876,(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R u101 Z2738 101),Z3786⟩,⟨⟨Z989,(R Z5869 u56 56),Z989,Z989⟩,⟨Z1819,(R (R Z7093 u18 18) u82 82),Z1819,Z1819⟩,(R u121 Z2940 121),Z4220⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4244,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u116 Z1022 116),Z5960,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R (R Z1843 u44 44) u52 52),Z7134,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,(R u57 Z2948 57)⟩,⟨⟨(R Z272 u38 38),Z4704,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1238,(R Z6318 u104 104),Z1238,Z1238⟩,⟨(R u108 Z2252 108),Z7486,(R u108 Z2252 108),(R u108 Z2252 108)⟩,Z3251⟩,⟨⟨(R u91 Z557 91),Z5054,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1430 91),Z6716,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u57 Z2497 57),Z7788,(R u57 Z2497 57),(R u57 Z2497 57)⟩,Z3563⟩,⟨⟨Z739,Z5255,Z739,Z739⟩,⟨(R u91 Z1580 91),(R (R Z6887 u18 18) u82 82),(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2753,Z3810⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4384,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1111,Z6009,Z1111,Z1111⟩,⟨(R u101 Z1891 101),Z7304,(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u121 Z2982 121)⟩,⟨⟨Z343,(R (R Z4764 u8 8) u56 56),Z343,Z343⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z6381 u18 18) u82 82),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u46 (R u37 Z2284 37) 46),(R (R Z7522 u18 18) u82 82),(R u46 (R u37 Z2284 37) 46),(R u46 (R u37 Z2284 37) 46)⟩,Z3277⟩,⟨⟨(R u74 Z602 74),Z5093,(R u74 Z602 74),(R u74 Z602 74)⟩,⟨Z1500,Z6769,Z1500,Z1500⟩,Z2594,Z3603⟩,⟨⟨Z768,(R Z5484 u56 56),Z768,Z768⟩,⟨Z1634,Z6944,Z1634,Z1634⟩,Z2803,Z3861⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4468,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1158,(R Z6072 u104 104),Z1158,Z1158⟩,⟨(R u101 Z1998 101),(R Z7372 u104 104),(R u101 Z1998 101),(R u101 Z1998 101)⟩,Z3105⟩,⟨⟨(R Z401 u104 104),(R (R Z4845 u8 8) u56 56),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u27 Z1374 27),(R Z6464 u104 104),(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u48 (R u46 Z2342 46) 48),(R (R Z7559 u18 18) u82 82),(R u48 (R u46 Z2342 46) 48),(R u48 (R u46 Z2342 46) 48)⟩,Z3375⟩,⟨⟨Z647,Z5132,Z647,Z647⟩,⟨Z1525,(R (R Z6803 u18 18) u82 82),Z1525,Z1525⟩,(R u116 Z2679 116),Z3661⟩,⟨⟨Z811,Z5644,Z811,Z811⟩,⟨(R u101 (R u65 Z1692 65) 101),Z7006,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,Z2850,(R Z4008 u8 8)⟩⟩,⟨⟨⟨Z184,(R Z4576 u56 56),Z184,Z184⟩,⟨(R u85 Z1190 85),(R (R Z6239 u18 18) u82 82),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u74 Z2152 74),(R Z7426 u104 104),(R u74 Z2152 74),(R u74 Z2152 74)⟩,Z3158⟩,⟨⟨(R u74 Z504 74),Z4909,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u27 Z1398 27),(R Z6609 u104 104),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2431 u112 112),Z7724,(R Z2431 u112 112),(R Z2431 u112 112)⟩,Z3441⟩,⟨⟨(R u46 Z687 46),(R Z5187 u56 56),(R u46 Z687 46),(R u46 Z687 46)⟩,⟨Z1542,(R Z6847 u128 128),Z1542,Z1542⟩,(R u116 Z2699 116),Z3743⟩,⟨⟨(R u27 Z945 27),Z5760,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1773,Z7072,Z1773,Z1773⟩,(R u57 Z2920 57),Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4280,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u116 Z1035 116),(R (R Z5973 u18 18) u82 82),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1848,Z7143,Z1848,Z1848⟩,(R u57 Z2953 57)⟩,⟨⟨(R Z294 u69 69),(R Z4716 u56 56),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1244,(R (R Z6355 u18 18) u82 82),Z1244,Z1244⟩,⟨(R u108 Z2259 108),(R (R Z7503 u18 18) u82 82),(R u108 Z2259 108),(R u108 Z2259 108)⟩,(R Z3258 u128 128)⟩,⟨⟨Z570,Z5068,Z570,Z570⟩,⟨(R Z1468 u21 21),(R Z6723 u104 104),(R Z1468 u21 21),(R Z1468 u21 21)⟩,⟨Z2541,(R Z7815 u104 104),Z2541,Z2541⟩,Z3572⟩,⟨⟨Z752,Z5327,Z752,Z752⟩,⟨(R u91 Z1590 91),Z6917,(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R (R Z2776 u38 38) u56 56),Z3818⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4412,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u85 Z1124 85),Z6024,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u101 Z1896 101),(R (R Z7315 u18 18) u82 82),(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R Z350 u69 69),(R Z4776 u8 8),(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z6390 u18 18) u82 82),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u37 Z2296 37),(R (R Z7529 u18 18) u82 82),(R u37 Z2296 37),(R u37 Z2296 37)⟩,Z3319⟩,⟨⟨(R u108 (R u74 Z606 74) 108),Z5102,(R u108 (R u74 Z606 74) 108),(R u108 (R u74 Z606 74) 108)⟩,⟨Z1506,Z6777,Z1506,Z1506⟩,(R Z2618 u52 52),Z3633⟩,⟨⟨Z775,(R Z5505 u56 56),Z775,Z775⟩,⟨Z1644,(R (R Z6949 u18 18) u82 82),Z1644,Z1644⟩,Z2819,Z3866⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4508,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u85 Z1176 85),Z6110,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R (R (R (R Z2034 u8 8) u38 38) u39 39) u56 56),Z7389,(R (R (R (R Z2034 u8 8) u38 38) u39 39) u56 56),(R (R (R (R Z2034 u8 8) u38 38) u39 39) u56 56)⟩,(R u57 Z3117 57)⟩,⟨⟨(R Z405 u104 104),(R Z4857 u8 8),(R Z405 u104 104),(R Z405 u104 104)⟩,⟨(R u91 Z1381 91),Z6497,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u48 Z2385 48),(R (R (R Z7566 u18 18) u82 82) u128 128),(R u48 Z2385 48),(R u48 Z2385 48)⟩,Z3382⟩,⟨⟨(R Z665 u69 69),Z5146,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1529,Z6820,Z1529,Z1529⟩,(R u116 Z2685 116),Z3670⟩,⟨⟨Z820,Z5667,Z820,Z820⟩,⟨Z1712,(R Z7013 u104 104),Z1712,Z1712⟩,Z2856,(R Z4028 u8 8)⟩⟩,⟨⟨⟨Z189,(R Z4608 u56 56),Z189,Z189⟩,⟨Z1201,(R Z6261 u104 104),Z1201,Z1201⟩,⟨(R u74 Z2163 74),Z7439,(R u74 Z2163 74),(R u74 Z2163 74)⟩,(R u46 Z3174 46)⟩,⟨⟨(R u74 Z509 74),Z4919,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R u27 Z1402 27),(R Z6619 u104 104),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u48 (R u46 Z2437 46) 48),(R Z7745 u104 104),(R u48 (R u46 Z2437 46) 48),(R u48 (R u46 Z2437 46) 48)⟩,Z3465⟩,⟨⟨Z700,Z5191,Z700,Z700⟩,⟨Z1546,Z6854,Z1546,Z1546⟩,(R u37 Z2708 37),Z3763⟩,⟨⟨(R u91 Z971 91),(R Z5784 u56 56),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1791 u39 39),(R (R Z7083 u18 18) u82 82),(R Z1791 u39 39),(R Z1791 u39 39)⟩,(R u121 Z2930 121),Z4156⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4308,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5993,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u116 (R u108 Z1858 108) 116),(R Z7150 u104 104),(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,(R u121 Z2974 121)⟩,⟨⟨(R Z298 u69 69),Z4732,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1249,(R (R Z6362 u18 18) u82 82),Z1249,Z1249⟩,⟨(R u108 Z2269 108),(R (R Z7510 u18 18) u82 82),(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3263⟩,⟨⟨(R (R Z588 u10 10) u44 44),Z5073,(R (R Z588 u10 10) u44 44),(R (R Z588 u10 10) u44 44)⟩,⟨(R u85 Z1475 85),Z6733,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R u116 Z2568 116),(R Z7847 u128 128),(R u116 Z2568 116),(R u116 Z2568 116)⟩,Z3579⟩,⟨⟨Z757,Z5360,Z757,Z757⟩,⟨(R u91 Z1597 91),(R Z6924 u104 104),(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2790,Z3833⟩⟩,⟨⟨⟨Z88,Z4428,Z88,Z88⟩,⟨(R u85 Z1131 85),Z6044,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u101 (R Z1904 u69 69) 101),(R Z7335 u104 104),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z382,(R Z4783 u8 8),Z382,Z382⟩,⟨(R Z1329 u18 18),(R (R Z6394 u18 18) u82 82),(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨(R u101 Z2320 101),(R (R Z7536 u18 18) u82 82),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3337⟩,⟨⟨(R u108 Z611 108),Z5113,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1510,Z6791,Z1510,Z1510⟩,(R u116 Z2627 116),Z3641⟩,⟨⟨(R u48 Z784 48),Z5550,(R u48 Z784 48),(R u48 Z784 48)⟩,⟨(R Z1655 u128 128),(R (R Z6956 u18 18) u82 82),(R Z1655 u128 128),(R Z1655 u128 128)⟩,(R (R Z2829 u39 39) u56 56),Z3881⟩⟩,⟨⟨⟨Z141,Z4524,Z141,Z141⟩,⟨Z1181,(R (R Z6116 u18 18) u82 82),Z1181,Z1181⟩,⟨(R u121 Z2102 121),(R (R Z7401 u18 18) u82 82),(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u121 Z3137 121)⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R Z4867 u8 8),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u91 Z1387 91),(R Z6538 u104 104),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2398,(R Z7652 u104 104),Z2398,Z2398⟩,Z3388⟩,⟨⟨(R Z670 u69 69),Z5163,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1534,Z6827,Z1534,Z1534⟩,(R u116 Z2691 116),Z3694⟩,⟨⟨(R Z827 u112 112),Z5696,(R Z827 u112 112),(R Z827 u112 112)⟩,⟨(R Z1737 u38 38),Z7029,(R Z1737 u38 38),(R Z1737 u38 38)⟩,Z2889,(R Z4044 u8 8)⟩⟩,⟨⟨⟨Z193,Z4640,Z193,Z193⟩,⟨(R (R Z1225 u8 8) u56 56),(R (R Z6293 u18 18) u82 82),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u108 Z2197 108),Z7458,(R u108 Z2197 108),(R u108 Z2197 108)⟩,(R (R Z3205 u110 110) u128 128)⟩,⟨⟨(R u27 Z518 27),Z4986,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1422 91),(R (R Z6625 u104 104) u128 128),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u48 Z2444 48),(R Z7762 u128 128),(R u48 Z2444 48),(R u48 Z2444 48)⟩,Z3508⟩,⟨⟨(R u74 Z708 74),Z5221,(R u74 Z708 74),(R u74 Z708 74)⟩,⟨Z1552,(R Z6861 u104 104),Z1552,Z1552⟩,(R u101 Z2729 101),Z3780⟩,⟨⟨(R u91 Z980 91),(R Z5833 u56 56),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1815,(R (R (R Z7087 u18 18) u82 82) u104 104),Z1815,Z1815⟩,(R u121 Z2935 121),Z4184⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4328,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u85 (R Z1094 u69 69) 85),(R Z5997 u104 104),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u37 Z1885 37),(R (R Z7293 u18 18) u82 82),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u121 Z2978 121)⟩,⟨⟨(R (R Z324 u8 8) u39 39),(R Z4756 u8 8),(R (R Z324 u8 8) u39 39),(R (R Z324 u8 8) u39 39)⟩,⟨Z1253,(R (R (R Z6369 u18 18) u82 82) u104 104),Z1253,Z1253⟩,⟨(R (R u108 Z2275 108) u112 112),(R (R Z7517 u18 18) u82 82),(R (R u108 Z2275 108) u112 112),(R (R u108 Z2275 108) u112 112)⟩,(R u48 Z3270 48)⟩,⟨⟨(R u74 Z592 74),Z5083,(R u74 Z592 74),(R u74 Z592 74)⟩,⟨Z1483,Z6745,Z1483,Z1483⟩,(R u116 Z2579 116),Z3595⟩,⟨⟨Z761,Z5454,Z761,Z761⟩,⟨Z1620,Z6936,Z1620,Z1620⟩,Z2797,Z3854⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4452,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1147 u82 82),(R (R Z6048 u18 18) u82 82),(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨(R (R Z1957 u104 104) u110 110),Z7357,(R (R Z1957 u104 104) u110 110),(R (R Z1957 u104 104) u110 110)⟩,(R (R Z3077 u44 44) u52 52)⟩,⟨⟨Z390,(R Z4803 u8 8),Z390,Z390⟩,⟨(R u74 Z1349 74),(R (R (R Z6399 u18 18) u82 82) u128 128),(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u48 (R u46 Z2332 46) 48),(R (R (R Z7543 u18 18) u82 82) u104 104),(R u48 (R u46 Z2332 46) 48),(R u48 (R u46 Z2332 46) 48)⟩,Z3353⟩,⟨⟨Z625,Z5124,Z625,Z625⟩,⟨Z1519,(R (R Z6796 u18 18) u82 82),Z1519,Z1519⟩,Z2646,Z3651⟩,⟨⟨Z805,Z5596,Z805,Z805⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6996,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,Z2837,(R Z3988 u8 8)⟩⟩,⟨⟨⟨(R Z166 u8 8),Z4544,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u85 Z1186 85),Z6162,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u46 Z2122 46),(R (R Z7408 u18 18) u82 82),(R u46 Z2122 46),(R u46 Z2122 46)⟩,(R u121 Z3144 121)⟩,⟨⟨(R u74 Z497 74),(R (R Z4900 u8 8) u56 56),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u91 Z1393 91),(R Z6570 u104 104),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2427,Z7679,Z2427,Z2427⟩,Z3433⟩,⟨⟨(R u46 Z680 46),Z5181,(R u46 Z680 46),(R u46 Z680 46)⟩,⟨Z1538,(R Z6840 u104 104),Z1538,Z1538⟩,(R u116 Z2695 116),Z3719⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z5705,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1761,(R Z7060 u104 104),Z1761,Z1761⟩,(R u57 Z2916 57),Z4068⟩⟩,⟨⟨⟨Z247,Z4684,Z247,Z247⟩,⟨Z1233,Z6305,Z1233,Z1233⟩,⟨(R u108 Z2205 108),(R (R Z7467 u104 104) u128 128),(R u108 Z2205 108),(R u108 Z2205 108)⟩,(R (R Z3210 u110 110) u128 128)⟩,⟨⟨(R u91 Z544 91),Z5000,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1426 91),Z6679,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u48 (R u46 Z2451 46) 48),(R Z7771 u104 104),(R u48 (R u46 Z2451 46) 48),(R u48 (R u46 Z2451 46) 48)⟩,Z3545⟩,⟨⟨(R Z721 u110 110),Z5245,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R u27 Z1565 27),(R Z6877 u128 128),(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R u101 Z2740 101),Z3789⟩,⟨⟨Z995,(R Z5870 u56 56),Z995,Z995⟩,⟨Z1822,(R (R (R Z7094 u18 18) u82 82) u128 128),Z1822,Z1822⟩,(R u121 Z2941 121),Z4224⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24696 ok24696)

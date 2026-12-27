import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s40263 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 116061638510497148659695712) (lf 6051252710184853962766) (lf 57349)) (node (lf 55528088969251) (lf 86871619387416) (lf 55528088969251) (lf 55528088969251)) (node (lf 1135009372759752860) (lf 8486457129393218813992) (lf 1135009372759752860) (lf 1135009372759752860)) (node (lf 134705812644005) (lf 1153057305031344160) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 900803497552822404) (lf 3359023) (lf 8781388854094412939290) (lf 900803497552822404)) (node (lf 128104447385737) (lf 105564659515436) (lf 128104447385737) (lf 128104447385737)) (node (lf 954873085387358340) (lf 1116998268758130752) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1958123) (lf 16577691740) (lf 1958123) (lf 1958123))) (node (node (lf 14429659287) (lf 3260781) (lf 8707854082677108604960) (lf 14429659287)) (node (lf 131403519221903) (lf 136354877866086) (lf 131403519221903) (lf 131403519221903)) (node (lf 135254830145746) (lf 738665109102297096) (lf 135254830145746) (lf 135254830145746)) (node (lf 2023603) (lf 6493974564656153624584) (lf 2023603) (lf 2023603))) (node (node (lf 52229017165839) (lf 107212853608476) (lf 120959433146436) (lf 52229017165839)) (node (lf 1466535) (lf 6862999529118679597084) (lf 1466535) (lf 1466535)) (node (lf 140202833862875) (lf 9529876494) (lf 140202833862875) (lf 140202833862875)) (node (lf 16846119099) (lf 8781343810401557757964) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 1204359) (lf 3162371) (lf 8707601871202370748430) (lf 1204359)) (node (lf 125905424130181) (lf 86871887822876) (lf 125905424130181) (lf 125905424130181)) (node (lf 17114341567) (lf 9150620980841263448104) (lf 17114341567) (lf 17114341567)) (node (lf 131407277777123) (lf 999889283538378788) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 11544002701) (lf 3391803) (lf 122056126218266) (lf 11544002701)) (node (lf 12550791331) (lf 136351522422836) (lf 12550791331) (lf 12550791331)) (node (lf 1925327) (lf 139651399532656) (lf 1925327) (lf 1925327)) (node (lf 130307833233580) (lf 1044956066809086003) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 10805780617) (lf 3375481) (lf 107763145932836) (lf 10805780617)) (node (lf 35737416605737) (lf 7822194189957278826520) (lf 35737416605737) (lf 35737416605737)) (node (lf 6376104027) (lf 1112510063367127048) (lf 6376104027) (lf 6376104027)) (node (lf 7852564565) (lf 9445471630853560107016) (lf 7852564565) (lf 7852564565))) (node (node (lf 105014032031887) (lf 107214061568046) (lf 8781695121958818873412) (lf 105014032031887)) (node (lf 8120705081) (lf 1008892085954936860) (lf 8120705081) (lf 8120705081)) (node (lf 53332690051105) (lf 1071955127135223822) (lf 53332690051105) (lf 53332690051105)) (node (lf 141304224719069) (lf 8560027917512914272268) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 11074084997) (lf 3195149) (lf 9445615749340171108366) (lf 11074084997)) (node (lf 11745419427) (lf 94568603549726) (lf 11745419427) (lf 11745419427)) (node (lf 11806492703664302850080) (lf 9298113870836938735660) (lf 11806492703664302850080) (lf 11806492703664302850080)) (node (lf 62129454227497) (lf 11811577904) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 10109185075051814371347) (lf 3195211) (lf 9445795899922336022554) (lf 10109185075051814371347)) (node (lf 15906250925) (lf 138551351017536) (lf 15906250925) (lf 15906250925)) (node (lf 15034073288) (lf 9150593984532266614870) (lf 15034073288) (lf 15034073288)) (node (lf 140203773452463) (lf 5903588682303826657288) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 102815008776339) (lf 3408255) (lf 8707863092075386617892) (lf 102815008776339)) (node (lf 105564995961000) (lf 9150611964845915668504) (lf 105564995961000) (lf 105564995961000)) (node (lf 68725718605853) (lf 806229005090111500) (lf 68725718605853) (lf 68725718605853)) (node (lf 974951) (lf 122054918258696) (lf 974951) (lf 974951))) (node (node (lf 35736342732825) (lf 13423370352) (lf 140753058660456) (lf 35736342732825)) (node (lf 1414197357364863026) (lf 7822194193255813709854) (lf 1414197357364863026) (lf 1414197357364863026)) (node (lf 17248821409) (lf 1112510064575086618) (lf 17248821409) (lf 17248821409)) (node (lf 141304358985967) (lf 9445615748240659480588) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 10134610055) (lf 3375389) (lf 9445777878926756741134) (lf 10134610055)) (node (lf 57728186064937) (lf 98967321215016) (lf 57728186064937) (lf 57728186064937)) (node (lf 9445602264933327044768) (lf 1116988373153480750) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1117020816129425576) (lf 1112510067393658948) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 12147957893) (lf 3277151) (lf 8707655924293503942688) (lf 12147957893)) (node (lf 1433647) (lf 136353669906516) (lf 1433647) (lf 1433647)) (node (lf 5704933445) (lf 1144050653250650224) (lf 5704933445) (lf 5704933445)) (node (lf 70926084186161) (lf 8559928836122088685576) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 10537361549) (lf 13087801408) (lf 120958090969136) (lf 10537361549)) (node (lf 1515701) (lf 9371702679952213475356) (lf 1515701) (lf 1515701)) (node (lf 139103322218653) (lf 1112516660705427468) (lf 139103322218653) (lf 139103322218653)) (node (lf 1153058410315284664) (lf 9445777875628221857800) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1008894837821505688) (lf 1144039662764933220) (lf 8781713156148537688168) (lf 1008894837821505688)) (node (lf 16980074669) (lf 7822194198753371848744) (lf 16980074669) (lf 16980074669)) (node (lf 57731139018789) (lf 882793495881351200) (lf 57731139018789) (lf 57731139018789)) (node (lf 70927023808625) (lf 8707908114877520871436) (lf 70927023808625) (lf 70927023808625))))) (node (node (node (node (lf 548869) (lf 141304359002337) (lf 8117288046444081840142) (lf 548869)) (node (lf 88253503491431971867082756) (lf 98966247473176) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4362592303) (lf 9371900844932887904296) (lf 4362592303) (lf 4362592303)) (node (lf 130307497435301) (lf 882795691481915428) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 900812294652502148) (lf 3309873) (lf 8191147086930162090010) (lf 900812294652502148)) (node (lf 128105521160329) (lf 123156845821996) (lf 128105521160329) (lf 128105521160329)) (node (lf 15638012101) (lf 1008923977697722454) (lf 15638012101) (lf 15638012101)) (node (lf 59930565189677) (lf 15570108467) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 14429708439) (lf 3211631) (lf 9445732852826087604256) (lf 14429708439)) (node (lf 16040583343) (lf 17046683760) (lf 16040583343) (lf 16040583343)) (node (lf 6510272597) (lf 1112485874110955528) (lf 6510272597) (lf 6510272597)) (node (lf 1859795) (lf 8191075019440519381000) (lf 1859795) (lf 1859795))) (node (node (lf 52231030431759) (lf 107212987826206) (lf 130855037943876) (lf 52231030431759)) (node (lf 2023615) (lf 9150422815860589019164) (lf 2023615) (lf 2023615)) (node (lf 123710025162911) (lf 990890333842407438) (lf 123710025162911) (lf 123710025162911)) (node (lf 68727732019293) (lf 7231844329804901122060) (lf 68727732019293) (lf 68727732019293)))) (node (node (node (lf 1597587) (lf 3318163) (lf 96766553096206) (lf 1597587)) (node (lf 8412490009117514285188) (lf 98966515908636) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12819226783) (lf 9150368781461153497132) (lf 12819226783) (lf 12819226783)) (node (lf 9076870068535266394278) (lf 1044925280483172388) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 9961593097067773902854) (lf 3375425) (lf 140747824168986) (lf 9961593097067773902854)) (node (lf 128654538801314) (lf 123157785346106) (lf 128654538801314) (lf 128654538801314)) (node (lf 128657491869890) (lf 8412724220483030745172) (lf 128657491869890) (lf 128657491869890)) (node (lf 1957999) (lf 1112519964609069148) (lf 1957999) (lf 1957999))) (node (node (lf 828750302635278472) (lf 3473785) (lf 9445615761434799013924) (lf 828750302635278472)) (node (lf 11215908654132681343016) (lf 963880281621315608) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 6376087579) (lf 1112511162878771208) (lf 6376087579) (lf 6376087579)) (node (lf 16712114405) (lf 8191147077034557440008) (lf 16712114405) (lf 16712114405))) (node (node (lf 122608365592719) (lf 107214464221236) (lf 9445804930211334963268) (lf 122608365592719)) (node (lf 12953526453) (lf 9298185919634883772444) (lf 12953526453) (lf 12953526453)) (node (lf 8657838173) (lf 1152999578523328526) (lf 8657838173) (lf 8657838173)) (node (lf 17249050845) (lf 96766418878476) (lf 17249050845) (lf 17249050845)))) (node (node (node (lf 13221601413) (lf 3326221) (lf 129751902421006) (lf 13221601413)) (node (lf 15503515783) (lf 105563719991326) (lf 15503515783) (lf 15503515783)) (node (lf 106115691323553) (lf 9298122878036193493036) (lf 106115691323553) (lf 106115691323553)) (node (lf 13282196222757368004648) (lf 1112510066051481648) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 10403111059) (lf 3342667) (lf 90170691190816) (lf 10403111059)) (node (lf 1417357) (lf 15034024032) (lf 1417357) (lf 1417357)) (node (lf 1835208) (lf 1117015860944175200) (lf 1835208) (lf 1835208)) (node (lf 1076488969238724782) (lf 76974940848136) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 981886983952629915) (lf 3178881) (lf 8781695104366632828964) (lf 981886983952629915)) (node (lf 483379) (lf 7895918118056491204636) (lf 483379) (lf 483379)) (node (lf 68725718556701) (lf 720652914179440652) (lf 68725718556701) (lf 68725718556701)) (node (lf 2023655) (lf 140746616209416) (lf 2023655) (lf 2023655))) (node (node (lf 10625756950164884652056) (lf 1035945575126450262) (lf 8781650099156684619868) (lf 10625756950164884652056)) (node (lf 1532059) (lf 1008916278297755678) (lf 1532059) (lf 1532059)) (node (lf 7181492323) (lf 1112518860668239898) (lf 7181492323) (lf 7181492323)) (node (lf 140204578824415) (lf 129751768203276) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 9740061028098481635332) (lf 3211553) (lf 6051252716781923729434) (lf 9740061028098481635332)) (node (lf 89464347826477860678582280) (lf 116559507521576) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1614019) (lf 8412670162993851039802) (lf 1614019) (lf 1614019)) (node (lf 1117020815994978472) (lf 1044942872669356083) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 810733705035399300) (lf 3375461) (lf 8560172043696106668064) (lf 810733705035399300)) (node (lf 61026184060943) (lf 14362214486) (lf 61026184060943) (lf 61026184060943)) (node (lf 7852433477) (lf 135800423866400) (lf 7852433477) (lf 7852433477)) (node (lf 13577380161132323209264) (lf 5903651732698609958920) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 10805813389) (lf 15302418532) (lf 130853695766576) (lf 10805813389)) (node (lf 2007221) (lf 900814493943431196) (lf 2007221) (lf 2007221)) (node (lf 1135028616763703452) (lf 1153019920293822476) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 8523849851) (lf 6493893502061884063756) (lf 8523849851) (lf 8523849851))) (node (node (lf 1335331) (lf 1144040762276560998) (lf 1335331) (lf 1335331)) (node (lf 16980123829) (lf 9297942731852075089960) (lf 16980123829) (lf 16980123829)) (node (lf 107598678076773038304280612) (lf 10738393120) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 70927023743041) (lf 9445795892225754628108) (lf 70927023743041) (lf 70927023743041))))) (node (node (node (node (lf 286739) (lf 141304224751841) (lf 8781370833098833657870) (lf 286739)) (node (lf 88255274414894044026257412) (lf 116558433779736) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4228341791) (lf 1008898683024703528) (lf 4228341791) (lf 4228341791)) (node (lf 8707908163813707907236) (lf 11006271524) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 1155085) (lf 3424565) (lf 107762474844186) (lf 1155085)) (node (lf 8560118005452542083208) (lf 138550008840236) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 127556839309448) (lf 1117015866312949856) (lf 127556839309448) (lf 127556839309448)) (node (lf 68726792429613) (lf 15838576691) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 18143619768329) (lf 3441009) (lf 8781713116566119088160) (lf 18143619768329)) (node (lf 8781505959783715618958) (lf 6346382606463792283672) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 6510272537) (lf 1112496869227397128) (lf 6510272537) (lf 6510272537)) (node (lf 2007157) (lf 6493992579054663139336) (lf 2007157) (lf 2007157))) (node (node (lf 88521357615247) (lf 1035935127954047016) (lf 8707854102468317904964) (lf 88521357615247)) (node (lf 9076653869361316282518) (lf 1135017067730141212) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 9371954918371161194702) (lf 1044913185855266830) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 14020102025499227619420) (lf 8560009903114404757516) (lf 14020102025499227619420) (lf 14020102025499227619420)))) (node (node (node (lf 872488965) (lf 3383707) (lf 8707655914397899292686) (lf 872488965)) (node (lf 1368103) (lf 116558702215196) (lf 1368103) (lf 1368103)) (node (lf 35738356162593) (lf 9150422824656682041388) (lf 35738356162593) (lf 35738356162593)) (node (lf 1908841) (lf 1062947929356861476) (lf 1908841) (lf 1908841))) (node (node (lf 96217938911367) (lf 3547567) (lf 8781641055673546145818) (lf 96217938911367)) (node (lf 1417261) (lf 139650460008506) (lf 1417261) (lf 1417261)) (node (lf 7449731087) (lf 9150621005030519259220) (lf 7449731087) (lf 7449731087)) (node (lf 69826438324327) (lf 1062971565098647603) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 50029859676187) (lf 3375485) (lf 129753378816036) (lf 50029859676187)) (node (lf 11216124835161333661736) (lf 7896161310237346398232) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 14832853147) (lf 1112516660436992008) (lf 14832853147) (lf 14832853147)) (node (lf 16980549845) (lf 107761266884616) (lf 16980549845) (lf 16980549845))) (node (node (lf 8191210140627843104910) (lf 107214866874426) (lf 130856648556636) (lf 8191210140627843104910)) (node (lf 12953526441) (lf 1116978477548830748) (lf 12953526441) (lf 12953526441)) (node (lf 15101321437) (lf 738675009270349850) (lf 15101321437) (lf 15101321437)) (node (lf 16980484317) (lf 8707655913298387664908) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 1105927) (lf 3260687) (lf 8707854072781503954958) (lf 1105927)) (node (lf 22542605918217) (lf 123155906297886) (lf 22542605918217) (lf 22542605918217)) (node (lf 12953526433) (lf 1144008871808729132) (lf 12953526433) (lf 12953526433)) (node (lf 128108608659625) (lf 1112518862144634928) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 12147957907) (lf 3178845) (lf 8707601881097975398432) (lf 12147957907)) (node (lf 97318390243469) (lf 16644636792) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698586323) (lf 1035953266137808996) (lf 14698586323) (lf 14698586323)) (node (lf 62129856946281) (lf 8707493781512778776584) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 18143888236557) (lf 13087473688) (lf 9445804912619148918820) (lf 18143888236557)) (node (lf 1532083) (lf 6346436651858344083484) (lf 1532083) (lf 1532083)) (node (lf 12839492372788973043740) (lf 1112496869495832588) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 8658034793) (lf 8781641045777941495816) (lf 8658034793) (lf 8658034793))) (node (node (lf 123705863954589) (lf 123152819290179) (lf 9445777921807710224476) (lf 123705863954589)) (node (lf 16845856923) (lf 9298113863140357341214) (lf 16845856923) (lf 16845856923)) (node (lf 15772475619) (lf 738678303241830432) (lf 15772475619) (lf 15772475619)) (node (lf 9445881521099733975230) (lf 8560280119092047478796) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1188972293469052934) (lf 3195173) (lf 8707583863400931000346) (lf 1188972293469052934)) (node (lf 97318121824393) (lf 126455112319016) (lf 97318121824393) (lf 97318121824393)) (node (lf 1459221260487139394) (lf 9298194943326812946490) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 7449960547) (lf 1062957276212330564) (lf 7449960547) (lf 7449960547))) (node (node (lf 954862087519223940) (lf 3408231) (lf 120957017227296) (lf 954862087519223940)) (node (lf 11879702695) (lf 125359358771296) (lf 11879702695) (lf 11879702695)) (node (lf 14295916741) (lf 1112466082901360648) (lf 14295916741) (lf 14295916741)) (node (lf 2023669) (lf 84671522357256) (lf 2023669) (lf 2023669))) (node (node (lf 14832378013) (lf 16644595832) (lf 8707854091473201627184) (lf 14832378013)) (node (lf 516135) (lf 8412490002516081475612) (lf 516135) (lf 516135)) (node (lf 53332690001951) (lf 1112477078420455438) (lf 53332690001951) (lf 53332690001951)) (node (lf 17114833147) (lf 5903651734897633214476) (lf 17114833147) (lf 17114833147))) (node (node (lf 11208532131) (lf 138551552344176) (lf 11208532131) (lf 11208532131)) (node (lf 12148121757) (lf 8412580081105698816040) (lf 12148121757) (lf 12148121757)) (node (lf 128108474425509) (lf 990879886938439712) (lf 128108474425509) (lf 128108474425509)) (node (lf 70926889590849) (lf 6493947546356924235790) (lf 70926889590849) (lf 70926889590849))))) (node (node (node (node (lf 1106053) (lf 1157564759124410560) (lf 90169483231246) (lf 1106053)) (node (lf 125906229436579) (lf 10201464856) (lf 125906229436579) (lf 125906229436579)) (node (lf 8523341855) (lf 1026913081534218280) (lf 8523341855) (lf 8523341855)) (node (lf 1892455) (lf 990882084149420068) (lf 1892455) (lf 1892455))) (node (node (lf 9887652997285959254020) (lf 3408183) (lf 8707745992987516633114) (lf 9887652997285959254020)) (node (lf 12550791341) (lf 123156980039726) (lf 12550791341) (lf 12550791341)) (node (lf 876635) (lf 126457259884646) (lf 876635) (lf 876635)) (node (lf 13429788191944845590572) (lf 15973376110) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 3825410057) (lf 3391859) (lf 8117360116132747804708) (lf 3825410057)) (node (lf 62125695688749) (lf 8264898033328603856920) (lf 62125695688749) (lf 62125695688749)) (node (lf 8120868889) (lf 16577003528) (lf 8120868889) (lf 8120868889)) (node (lf 8121131061) (lf 8191093033839028895752) (lf 8121131061) (lf 8121131061))) (node (node (lf 105014166282383) (lf 1144021519011135528) (lf 8707863109667572662340) (lf 105014166282383)) (node (lf 3825639449) (lf 8265105201110486532124) (lf 3825639449) (lf 3825639449)) (node (lf 9371954918370892693662) (lf 1062927584633184270) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 17249050875) (lf 7231862344203410636812) (lf 17249050875) (lf 17249050875)))) (node (node (node (lf 4630618117) (lf 3260681) (lf 8191237152325639897102) (lf 4630618117)) (node (lf 11342766243) (lf 136349911810076) (lf 11342766243) (lf 11342766243)) (node (lf 11806208975238511067168) (lf 7896161321232462676012) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 66528037642343) (lf 1153011673151234084) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 113261375897743) (lf 3260741) (lf 8707908122574102265882) (lf 113261375897743)) (node (lf 59926403915789) (lf 123158187999296) (lf 59926403915789) (lf 59926403915789)) (node (lf 16040845519) (lf 1144030862041284692) (lf 16040845519) (lf 16040845519)) (node (lf 110620845065368920025317422) (lf 1112519965414375528) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 85232590957988797898440714) (lf 3473789) (lf 8560280132286187012132) (lf 85232590957988797898440714)) (node (lf 864788446912544936) (lf 9150548914451132366872) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 14698569883) (lf 1071931486091722760) (lf 14698569883) (lf 14698569883)) (node (lf 16443416757) (lf 8707745983091911983112) (lf 16443416757) (lf 16443416757))) (node (node (lf 18144022470681) (lf 1035935129564659776) (lf 130856782774366) (lf 18144022470681)) (node (lf 16711622825) (lf 9372062967922403770396) (lf 16711622825) (lf 16711622825)) (node (lf 15101321377) (lf 10335182874) (lf 15101321377) (lf 15101321377)) (node (lf 115457138711704186634747998) (lf 8191237151226128269324) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 1543626759) (lf 3162395) (lf 8781650056275731136526) (lf 1543626759)) (node (lf 57727649128485) (lf 138549069316126) (lf 57727649128485) (lf 57727649128485)) (node (lf 106115288670369) (lf 9297996778346138517550) (lf 106115288670369) (lf 106115288670369)) (node (lf 136904835899561) (lf 16577495108) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 14295670931) (lf 3293533) (lf 96767761055776) (lf 14295670931)) (node (lf 130304007577741) (lf 123159530176596) (lf 130304007577741) (lf 130304007577741)) (node (lf 14698569875) (lf 1117019159479058534) (lf 14698569875) (lf 14698569875)) (node (lf 62129856913457) (lf 6493893499862860808200) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1279072873855819802) (lf 13087653934) (lf 8560172052492199690288) (lf 1279072873855819802)) (node (lf 1387139475112869924) (lf 8486258964412544385052) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 123709890977949) (lf 1112510063635562508) (lf 123709890977949) (lf 123709890977949)) (node (lf 141303956283577) (lf 8781650052977196253192) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 123705863938201) (lf 1035953271707844708) (lf 8707908159957497610334) (lf 123705863938201)) (node (lf 16980123835) (lf 1116979577060458526) (lf 16980123835) (lf 16980123835)) (node (lf 59930430972003) (lf 792721498770374688) (lf 59930430972003) (lf 59930430972003)) (node (lf 70927023841401) (lf 8560289126291302236172) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 92919001325701) (lf 3375401) (lf 8117306067439661121562) (lf 92919001325701)) (node (lf 97318121808009) (lf 139649252048936) (lf 97318121808009) (lf 97318121808009)) (node (lf 125908377215173) (lf 109964048597056) (lf 125908377215173) (lf 125908377215173)) (node (lf 16846266603) (lf 1153057307447263300) (lf 16846266603) (lf 16846266603))) (node (node (lf 5838725143) (lf 3309929) (lf 130852622024736) (lf 5838725143)) (node (lf 97318524477583) (lf 139653010145376) (lf 97318524477583) (lf 97318524477583)) (node (lf 16443416773) (lf 693629117391912968) (lf 16443416773) (lf 16443416773)) (node (lf 2007219) (lf 8707556831907562078216) (lf 2007219) (lf 2007219))) (node (node (lf 14832345229) (lf 107212585173016) (lf 8781650074967428808752) (lf 14832345229)) (node (lf 1515687) (lf 9371720694350722990108) (lf 1515687) (lf 1515687)) (node (lf 105785658228184424664186958) (lf 882783596854009870) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 17114816747) (lf 84671790792716) (lf 17114816747) (lf 17114816747))) (node (node (lf 15235080355) (lf 1144050653250650179) (lf 15235080355) (lf 15235080355)) (node (lf 864793395117523100) (lf 109962437984296) (lf 864793395117523100) (lf 864793395117523100)) (node (lf 134706081112293) (lf 1044923082466983968) (lf 134706081112293) (lf 134706081112293)) (node (lf 70926621089889) (lf 8559982882616152113166) (lf 70926621089889) (lf 70926621089889)))))) (node (node (node (node (node (lf 90117) (lf 116061638510494949099438144) (lf 6493974567954688507918) (lf 90117)) (node (lf 55528357404707) (lf 92369177608216) (lf 55528357404707) (lf 55528357404707)) (node (lf 1135012671294636188) (lf 954855487496159272) (lf 1135012671294636188) (lf 1135012671294636188)) (node (lf 128108474179749) (lf 792723697793630244) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 900812293645844612) (lf 3178801) (lf 7231916395095520575514) (lf 900812293645844612)) (node (lf 101716705222793) (lf 13423181868) (lf 101716705222793) (lf 101716705222793)) (node (lf 1026930679425286276) (lf 1144019866925006912) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1925347) (lf 14898937907) (lf 1925347) (lf 1925347))) (node (node (lf 10671546515) (lf 3309933) (lf 8781641058972081029152) (lf 10671546515)) (node (lf 11745419407) (lf 138553901154406) (lf 11745419407) (lf 11745419407)) (node (lf 1108007568553951382) (lf 806234502379896840) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2056419) (lf 7231844327605877866504) (lf 2056419) (lf 2056419))) (node (node (lf 52228882915351) (lf 1116999920441557020) (lf 122058944790596) (lf 52228882915351)) (node (lf 1466519) (lf 900822190524940316) (lf 1466519) (lf 1466519)) (node (lf 123710025195679) (lf 12013649934) (lf 123710025195679) (lf 123710025195679)) (node (lf 9372081034554964132026) (lf 9445426597056309575692) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 1335431) (lf 3195139) (lf 8781388847497343172622) (lf 1335431)) (node (lf 125906229502117) (lf 92369446043676) (lf 125906229502117) (lf 125906229502117)) (node (lf 12819325103) (lf 1116985074618597416) (lf 12819325103) (lf 12819325103)) (node (lf 128108608643239) (lf 999897534573559844) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 94568470126724) (lf 3440955) (lf 127553684439066) (lf 94568470126724)) (node (lf 15772016803) (lf 138550545711156) (lf 15772016803) (lf 15772016803)) (node (lf 1794243) (lf 1144050658216755320) (lf 1794243) (lf 1794243)) (node (lf 138554371817644) (lf 1112516666074136668) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 12416458905) (lf 3408249) (lf 8117450188125295378468) (lf 12416458905)) (node (lf 62125695672361) (lf 7895981166252251250712) (lf 62125695672361) (lf 62125695672361)) (node (lf 6241869907) (lf 999873890375589896) (lf 6241869907) (lf 6241869907)) (node (lf 7852564533) (lf 7231916385199915925512) (lf 7852564533) (lf 7852564533))) (node (node (lf 122606218076303) (lf 878307492533633076) (lf 9445777908613570691140) (lf 122606218076303)) (node (lf 3825541145) (lf 9150593952646429409308) (lf 3825541145) (lf 3825541145)) (node (lf 8657838175) (lf 1112519959374577678) (lf 8657838175) (lf 8657838175)) (node (lf 17249050869) (lf 8707601870102859120652) (lf 17249050869) (lf 17249050869)))) (node (node (node (lf 13221568645) (lf 3244301) (lf 120955809267726) (lf 13221568645)) (node (lf 15503515811) (lf 95668115193886) (lf 15503515811) (lf 15503515811)) (node (lf 12953575601) (lf 9371900847131911159852) (lf 12953575601) (lf 12953575601)) (node (lf 66527500738601) (lf 12013928496) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1237139) (lf 3244363) (lf 9445804907121590779930) (lf 1237139)) (node (lf 1417381) (lf 139650862661696) (lf 1417381) (lf 1417381)) (node (lf 15034073288) (lf 9372081014206750490710) (lf 15034073288) (lf 15034073288)) (node (lf 140203773255855) (lf 6051162634893771505672) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 120409073901723) (lf 3441023) (lf 8781650068370359042084) (lf 120409073901723)) (node (lf 105564995944616) (lf 1035911484695953432) (lf 105564995944616) (lf 105564995944616)) (node (lf 68725987057749) (lf 1112473779751305228) (lf 68725987057749) (lf 68725987057749)) (node (lf 974935) (lf 127552476479496) (lf 974935) (lf 974935))) (node (node (lf 53330676293661) (lf 138551888470140) (lf 130857722298476) (lf 53330676293661)) (node (lf 11585104751532957909018) (lf 774706004842872862) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1153045214564941984) (lf 1112511164086730778) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 141304358985919) (lf 120955675049996) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 11208351879) (lf 3490077) (lf 8781713106670514438158) (lf 11208351879)) (node (lf 57727649128457) (lf 102265856147496) (lf 57727649128457) (lf 57727649128457)) (node (lf 565315) (lf 9298276001523035996206) (lf 565315) (lf 565315)) (node (lf 1049465172316979368) (lf 999906875724562483) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 14295441541) (lf 3318163) (lf 107762877497376) (lf 14295441541)) (node (lf 61026184060967) (lf 138552693194836) (lf 61026184060967) (lf 61026184060967)) (node (lf 51132995625029) (lf 1144052852273938544) (lf 51132995625029) (lf 51132995625029)) (node (lf 70926084153393) (lf 8707502788712033533960) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 1286299) (lf 14228676692) (lf 122057602613296) (lf 1286299)) (node (lf 12416622757) (lf 6420241642551826022428) (lf 12416622757) (lf 12416622757)) (node (lf 1135030266232520916) (lf 1062947927746248716) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 1121531563521933496) (lf 8781713103371979554824) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1008911880453079196) (lf 126456924340326) (lf 9445795942803289505896) (lf 1008911880453079196)) (node (lf 16980074653) (lf 9297933724652820332584) (lf 16980074653) (lf 16980074653)) (node (lf 64328745918533) (lf 1112496870838009888) (lf 64328745918533) (lf 64328745918533)) (node (lf 70927023808609) (lf 8781695091172493295628) (lf 70927023808609) (lf 70927023808609))))) (node (node (node (node (lf 155655) (lf 141304358969569) (lf 8191075022739054264334) (lf 155655)) (node (lf 88255274414894044227608610) (lf 102264782405656) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 4362592287) (lf 8265105207707556298792) (lf 4362592287) (lf 4362592287)) (node (lf 134705543946405) (lf 882803944261713956) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 106507) (lf 3326257) (lf 8560081968405024210970) (lf 106507)) (node (lf 6789194545579406164104) (lf 125355869110316) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 13490495625) (lf 117661166862422) (lf 13490495625) (lf 13490495625)) (node (lf 68727060930661) (lf 15570722920) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 14429642887) (lf 3285391) (lf 8707908125872637149216) (lf 14429642887)) (node (lf 16040452239) (lf 138555109113976) (lf 16040452239) (lf 16040452239)) (node (lf 8120885333) (lf 882780298319126536) (lf 8120885333) (lf 8120885333)) (node (lf 1859763) (lf 8560009900915381501960) (lf 1859763) (lf 1859763))) (node (node (lf 86441664369572614550798358) (lf 1116999920575774750) (lf 140750642741316) (lf 86441664369572614550798358)) (node (lf 1368215) (lf 9297996768450533867548) (lf 1368215) (lf 1368215)) (node (lf 140202833862863) (lf 1112510063769780238) (lf 140202833862863) (lf 140202833862863)) (node (lf 70926889492573) (lf 87970325725196) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 1597603) (lf 3326211) (lf 8117360104038119899150) (lf 1597603)) (node (lf 8412526037914533249156) (lf 102265050841116) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 17114325167) (lf 6862999537914772619308) (lf 17114325167) (lf 17114325167)) (node (lf 1108013067185963174) (lf 1044925281490239524) (lf 1108013067185963174) (lf 1108013067185963174))) (node (node (lf 9961593105863866925062) (lf 3408193) (lf 8191345245313766752282) (lf 9961593105863866925062)) (node (lf 128655344124076) (lf 125356808634426) (lf 128655344124076) (lf 128655344124076)) (node (lf 1695823) (lf 9150593983432754987092) (lf 1695823) (lf 1695823)) (node (lf 69826572574823) (lf 1153042459476590643) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1269787) (lf 3539321) (lf 120957285662756) (lf 1269787)) (node (lf 11216124826914795126824) (lf 1008916277895102488) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 14967087323) (lf 1044909887320383496) (lf 14967087323) (lf 14967087323)) (node (lf 16712114389) (lf 8560081958509419560968) (lf 16712114389) (lf 16712114389))) (node (node (lf 7010483411371519295630) (lf 1116999922052169780) (lf 122060555403356) (lf 7010483411371519295630)) (node (lf 12416622761) (lf 1035913683719208988) (lf 12416622761) (lf 12416622761)) (node (lf 6510321697) (lf 1153057303823384590) (lf 6510321697) (lf 6510321697)) (node (lf 139104664527069) (lf 8117360102938608271372) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 1351813) (lf 3162383) (lf 130851414065166) (lf 1351813)) (node (lf 8486285992611741450374) (lf 13423067166) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 141300197744817) (lf 1008900882047959084) (lf 141300197744817) (lf 141300197744817)) (node (lf 13282196226605860028456) (lf 999895880608145456) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 14161207443) (lf 3424597) (lf 8117306070738196004896) (lf 14161207443)) (node (lf 1941677) (lf 15302459492) (lf 1941677) (lf 1941677)) (node (lf 5839167571) (lf 1135030259722092640) (lf 5839167571) (lf 5839167571)) (node (lf 1144045712696787118) (lf 8117197971152999383048) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 981886983818403986) (lf 3211649) (lf 9445777891021384646692) (lf 981886983818403986)) (node (lf 417827) (lf 8264852999531353325596) (lf 417827) (lf 417827)) (node (lf 12839492374438441861204) (lf 1112477078286237708) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 2023639) (lf 8191345235418162102280) (lf 2023639) (lf 2023639))) (node (node (lf 10625756967207516225564) (lf 117660831318102) (lf 9445732885811436437596) (lf 10625756967207516225564)) (node (lf 2056379) (lf 109961766895646) (lf 2056379) (lf 2056379)) (node (lf 15504023779) (lf 1071955127940530202) (lf 15504023779) (lf 15504023779)) (node (lf 140203773386943) (lf 130851279847436) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1188963496369373188) (lf 3277089) (lf 87971265249306) (lf 1188963496369373188)) (node (lf 97318121824421) (lf 117659019165736) (lf 97318121824421) (lf 97318121824421)) (node (lf 1728707) (lf 954865383100809274) (lf 1728707) (lf 1728707)) (node (lf 1925227) (lf 1044942877702815812) (lf 1925227) (lf 1925227))) (node (node (lf 954848893111255172) (lf 3391845) (lf 8707745996286051516448) (lf 954848893111255172)) (node (lf 61026049777679) (lf 136353804124246) (lf 61026049777679) (lf 61026049777679)) (node (lf 12544308438262509879364) (lf 135801497608240) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 13577380161132188991536) (lf 6051225685288554807304) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 1319069) (lf 15436636262) (lf 140749300564016) (lf 1319069)) (node (lf 16443154597) (lf 7822194192156302082076) (lf 16443154597) (lf 16443154597)) (node (lf 1135030266232471708) (lf 1153057303689166860) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 8389615675) (lf 7231763265011608305676) (lf 8389615675) (lf 8389615675))) (node (node (lf 2617548835) (lf 136347495825475) (lf 2617548835) (lf 2617548835)) (node (lf 12953428125) (lf 7822257249148155150376) (lf 12953428125) (lf 12953428125)) (node (lf 107598678058756990325784612) (lf 16577200160) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 70927023611969) (lf 9445804899425009385484) (lf 70927023611969) (lf 70927023611969))))) (node (node (node (node (lf 548883) (lf 141304224751809) (lf 9445453619753585475598) (lf 548883)) (node (lf 88255274414894044227608580) (lf 117657945423896) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 8523341883) (lf 9150593959243499175976) (lf 8523341883) (lf 8523341883)) (node (lf 9003056068993060733092) (lf 12013830180) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 1206980094170578948) (lf 3473717) (lf 8117450182627737239578) (lf 1206980094170578948)) (node (lf 8560118009301034123400) (lf 139649520484396) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 745551) (lf 1035953272043389028) (lf 745551) (lf 745551)) (node (lf 13429788193594314408036) (lf 15839158380) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 1677910025) (lf 3457393) (lf 9445795903220870905888) (lf 1677910025)) (node (lf 1450033) (lf 900812294651707416) (lf 1450033) (lf 1450033)) (node (lf 8120885273) (lf 9127223304) (lf 8120885273) (lf 8120885273)) (node (lf 8389599349) (lf 7231862342004387381256) (lf 8389599349) (lf 8389599349))) (node (node (lf 105014166282395) (lf 107213658914856) (lf 8781641078763290329156) (lf 105014166282395)) (node (lf 1515577) (lf 8412670146501176623132) (lf 1515577) (lf 1515577)) (node (lf 8265145767599913156766) (lf 1044933529370951694) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 14020088513050675347548) (lf 8707583855704349605900) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 2483101701) (lf 3178761) (lf 8781442890692871716878) (lf 2483101701)) (node (lf 3154452519) (lf 123155772080156) (lf 3154452519) (lf 3154452519)) (node (lf 70922862583857) (lf 9297996777246626889772) (lf 70922862583857) (lf 70922862583857)) (node (lf 62129454243941) (lf 1062939679999754276) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 95668115988614) (lf 3178821) (lf 8560289133987883630618) (lf 95668115988614)) (node (lf 26941055082509) (lf 13423345728) (lf 26941055082509) (lf 26941055082509)) (node (lf 1827023) (lf 9298194957620464107604) (lf 1827023) (lf 1827023)) (node (lf 69826438291503) (lf 1112518865231642718) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 85231410240267290920763402) (lf 3391869) (lf 130852890460196) (lf 85231410240267290920763402)) (node (lf 97318524526761) (lf 8265096191712208519192) (lf 97318524526761) (lf 97318524526761)) (node (lf 14967070931) (lf 1062947927477813256) (lf 14967070931) (lf 14967070931)) (node (lf 16980549813) (lf 8117450172732132589576) (lf 16980549813) (lf 16980549813))) (node (node (lf 8191210140627843072142) (lf 1144021520219095098) (lf 140752253354076) (lf 8191210140627843072142)) (node (lf 12953526425) (lf 1134992876326748188) (lf 12953526425) (lf 12953526425)) (node (lf 141302345490653) (lf 792718200235491354) (lf 141302345490653) (lf 141302345490653)) (node (lf 9445872513900345131228) (lf 8781442889593360089100) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1006706695) (lf 3293455) (lf 9445723835731228196878) (lf 1006706695)) (node (lf 26940786663433) (lf 125354929586206) (lf 26940786663433) (lf 26940786663433)) (node (lf 12953460897) (lf 9298276000423524368428) (lf 12953460897) (lf 12953460897)) (node (lf 136904835915977) (lf 1112519961656279088) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 14295441555) (lf 3195229) (lf 8781388857392947822624) (lf 14295441555)) (node (lf 130304007577765) (lf 16913072252) (lf 130304007577765) (lf 130304007577765)) (node (lf 14295916691) (lf 9150621013826612281444) (lf 14295916691) (lf 14295916691)) (node (lf 70926084202605) (lf 8781280757807751200776) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 51129505521691) (lf 13087506460) (lf 107763951239216) (lf 51129505521691)) (node (lf 1466531) (lf 6862945485923151052828) (lf 1466531) (lf 1466531)) (node (lf 12839492374438441811996) (lf 12013633548) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 8121032761) (lf 9445723832432693313544) (lf 8121032761) (lf 8121032761))) (node (node (lf 106113677910169) (lf 123158389456992) (lf 8781713149551467921500) (lf 106113677910169)) (node (lf 12953542837) (lf 1008893185466564638) (lf 12953542837) (lf 12953542837)) (node (lf 15504007331) (lf 806234503990509600) (lf 15504007331) (lf 15504007331)) (node (lf 9445881518900173848766) (lf 8707854071681992327180) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 1188972293469052932) (lf 3227941) (lf 6493992588950267789338) (lf 1188972293469052932)) (node (lf 128104984289447) (lf 11275206696) (lf 128104984289447) (lf 128104984289447)) (node (lf 1459212463387459588) (lf 1135009369001164858) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 8255299691) (lf 1112518863486812228) (lf 8255299691) (lf 8255299691))) (node (node (lf 954862087519273092) (lf 3424615) (lf 122056528871456) (lf 954862087519273092)) (node (lf 12819243183) (lf 15033303136) (lf 12819243183) (lf 12819243183)) (node (lf 134705007206597) (lf 806222407751811080) (lf 134705007206597) (lf 134705007206597)) (node (lf 2056437) (lf 8117261021547782684680) (lf 2056437) (lf 2056437))) (node (node (lf 1286285) (lf 16913031292) (lf 8781641067768174051376) (lf 1286285)) (node (lf 93696104730989123072213014) (lf 8486276978811053899804) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 69825498701855) (lf 738668407637180430) (lf 69825498701855) (lf 69825498701855)) (node (lf 16980599019) (lf 6051225687487578062860) (lf 16980599019) (lf 16980599019))) (node (node (lf 1351843) (lf 139646433361987) (lf 1351843) (lf 1351843)) (node (lf 16980025517) (lf 1008916278968844328) (lf 16980025517) (lf 16980025517)) (node (lf 130307497681093) (lf 1112510064977739808) (lf 130307497681093) (lf 130307497681093)) (node (lf 70926889525345) (lf 7231817309306648477710) (lf 70926889525345) (lf 70926889525345))))) (node (node (node (node (lf 1204357) (lf 1157564759124213952) (lf 8117306060842591354894) (lf 1204357)) (node (lf 99517413531813) (lf 136349643374616) (lf 99517413531813) (lf 99517413531813)) (node (lf 12953575611) (lf 9150611973642008690728) (lf 12953575611) (lf 12953575611)) (node (lf 61029942616103) (lf 990890335318802468) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 94568470126724) (lf 3424567) (lf 8781532969282489057306) (lf 94568470126724)) (node (lf 15772016813) (lf 11677859886) (lf 15772016813) (lf 15772016813)) (node (lf 12175328519692063621130) (lf 1117019164847833190) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 13429788193594314358828) (lf 16577839214) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 10805780631) (lf 3424627) (lf 8191147092427720228900) (lf 10805780631)) (node (lf 35737416622121) (lf 8412471985918548705304) (lf 35737416622121) (lf 35737416622121)) (node (lf 8120967193) (lf 990866690986631176) (lf 8120967193) (lf 8120967193)) (node (lf 8389566565) (lf 8560027915313891016712) (lf 8389566565) (lf 8389566565))) (node (node (lf 122606352326799) (lf 1026927928967725100) (lf 8781650085962545086532) (lf 122606352326799)) (node (lf 8120639541) (lf 9298122869240100470812) (lf 8120639541) (lf 8120639541)) (node (lf 1843297) (lf 1062947927880466446) (lf 1843297) (lf 1843297)) (node (lf 139105067180253) (lf 90169349013516) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 4630814725) (lf 3293449) (lf 8560172033800502018062) (lf 4630814725)) (node (lf 11745435815) (lf 138548935098396) (lf 11745435815) (lf 11745435815)) (node (lf 11806492703664705568816) (lf 8265096202707324796972) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 62129454243881) (lf 1153057305299779620) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 927837191354310790) (lf 3293509) (lf 8781695098869074690074) (lf 927837191354310790)) (node (lf 11879686309) (lf 125357211287616) (lf 11879686309) (lf 11879686309)) (node (lf 14966972559) (lf 9298276022413756923988) (lf 14966972559) (lf 14966972559)) (node (lf 110621361578709332567638062) (lf 1153057309863182440) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 85232590957989897410068490) (lf 3539325) (lf 8707854084876131860516) (lf 85232590957989897410068490)) (node (lf 864788446912544936) (lf 9150593950447406153752) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 16846119067) (lf 1112519958971924488) (lf 16846119067) (lf 16846119067)) (node (lf 9298276040562678857908) (lf 8781532959386884407304) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 35736342749213) (lf 107215269527616) (lf 140752387571806) (lf 35736342749213)) (node (lf 16711622809) (lf 9372080982320913285148) (lf 16711622809) (lf 16711622809)) (node (lf 17248821469) (lf 16577151002) (lf 17248821469) (lf 17248821469)) (node (lf 115457138711704186634747966) (lf 8560172032700990390284) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 9597689991) (lf 3195163) (lf 9445732842930482954254) (lf 9597689991)) (node (lf 31338833158153) (lf 139648580960286) (lf 31338833158153) (lf 31338833158153)) (node (lf 141300197695665) (lf 109962840637486) (lf 141300197695665) (lf 141300197695665)) (node (lf 128108474212521) (lf 990899676335603763) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 10537345157) (lf 3342685) (lf 8117360113933724549152) (lf 10537345157)) (node (lf 15906218149) (lf 125358553464916) (lf 15906218149) (lf 15906218149)) (node (lf 8043744303020015894674) (lf 1135033558256975974) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 70926084202545) (lf 78074452492296) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 10805813403) (lf 13087703092) (lf 8707746005082144538672) (lf 10805813403)) (node (lf 1387172460663054386) (lf 756690506821730332) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 139103053766869) (lf 999897532962947084) (lf 139103053766869) (lf 139103053766869)) (node (lf 141303956185273) (lf 9445732839631948070920) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 123708011454621) (lf 125357412712548) (lf 8781713150650979549278) (lf 123708011454621)) (node (lf 12550840493) (lf 1134993975838375966) (lf 12550840493) (lf 12550840493)) (node (lf 59930162520133) (lf 1112485875721568288) (lf 59930162520133) (lf 59930162520133)) (node (lf 70927023841393) (lf 8707863078881247084556) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 110511187370117) (lf 3408169) (lf 8191093043734633545754) (lf 110511187370117)) (node (lf 128104984289445) (lf 95669054717996) (lf 128104984289445) (lf 128104984289445)) (node (lf 117111478853765) (lf 1008911877164236864) (lf 117111478853765) (lf 117111478853765)) (node (lf 1941739) (lf 14764703795) (lf 1941739) (lf 1941739))) (node (node (lf 10268893331) (lf 3178861) (lf 140748226822176) (lf 10268893331)) (node (lf 131403519221927) (lf 15301738596) (lf 131403519221927) (lf 131403519221927)) (node (lf 1098999269653364932) (lf 1112473779482869768) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2056439) (lf 8781343808202534502408) (lf 2056439) (lf 2056439))) (node (node (lf 1302559) (lf 878294296783290396) (lf 8707908134668730171440) (lf 1302559)) (node (lf 1515671) (lf 783712104586002460) (lf 1515671) (lf 1515671)) (node (lf 105784551419033653416149022) (lf 882803942785318926) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 17114816731) (lf 8191048000041778364428) (lf 17114816731) (lf 17114816731))) (node (node (lf 1859747) (lf 1144052852273938499) (lf 1859747) (lf 1859747)) (node (lf 1135012671697354924) (lf 1117002670025932840) (lf 1135012671697354924) (lf 1135012671697354924)) (node (lf 130307766132933) (lf 1112516662047604768) (lf 130307766132933) (lf 130307766132933)) (node (lf 70926621089857) (lf 8707556835206096961550) (lf 70926621089857) (lf 70926621089857)))))) (node (node (node (node (node (lf 155653) (lf 116061638501487749844697152) (lf 7231844330904412749838) (lf 155653)) (node (lf 55528357437477) (lf 94568200896536) (lf 55528357437477) (lf 55528357437477)) (node (lf 1564735) (lf 9150539916047970631720) (lf 1564735) (lf 1564735)) (node (lf 134706081079493) (lf 792723702357032996) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 7379454317793297612932) (lf 3211569) (lf 96767358402586) (lf 7379454317793297612932)) (node (lf 128105521225897) (lf 116559775957036) (lf 128105521225897) (lf 128105521225897)) (node (lf 8412670170696942895236) (lf 9298276011418640646208) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 2056427) (lf 14899634270) (lf 2056427) (lf 2056427))) (node (node (lf 14429642899) (lf 3342701) (lf 8560289137286418513952) (lf 14429642899)) (node (lf 16040452263) (lf 16643981424) (lf 16040452263) (lf 16040452263)) (node (lf 135254360342678) (lf 738665113665699848) (lf 135254360342678) (lf 135254360342678)) (node (lf 2056403) (lf 87970057289736) (lf 2056403) (lf 2056403))) (node (node (lf 52228882915343) (lf 1135014318951071772) (lf 127556503011396) (lf 52228882915343)) (node (lf 1564839) (lf 7822257242551085383708) (lf 1564839) (lf 1564839)) (node (lf 123710025162959) (lf 9530433550) (lf 123710025162959) (lf 123710025162959)) (node (lf 2072701) (lf 6051252709085342334988) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1597575) (lf 3227907) (lf 9445471634152094990350) (lf 1597575)) (node (lf 6641602578041397330052) (lf 94568469331996) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12819325087) (lf 1134999473396514856) (lf 12819325087) (lf 12819325087)) (node (lf 131407277777063) (lf 999889285216452644) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1171471) (lf 3522875) (lf 129752707727386) (lf 1171471)) (node (lf 15772115119) (lf 139650057355316) (lf 15772115119) (lf 15772115119)) (node (lf 1925315) (lf 8265105231896812109908) (lf 1925315) (lf 1925315)) (node (lf 1135037413930598572) (lf 1062970470351863900) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 12416393353) (lf 3424633) (lf 8191237164420267802660) (lf 12416393353)) (node (lf 62126769446957) (lf 9150359763266782461976) (lf 62126769446957) (lf 62126769446957)) (node (lf 8255152219) (lf 999897532694511624) (lf 8255152219) (lf 8255152219)) (node (lf 7852433461) (lf 96766150443016) (lf 7852433461) (lf 7852433461))) (node (node (lf 122608365592731) (lf 1026927929504596020) (lf 8781713136357328388164) (lf 122608365592731)) (node (lf 8120639529) (lf 9298167905236374257692) (lf 8120639529) (lf 8120639529)) (node (lf 6510338081) (lf 1152999578522771470) (lf 6510338081) (lf 6510338081)) (node (lf 141304224653533) (lf 8781388846397831544844) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 1155205) (lf 3260685) (lf 122055320911886) (lf 1155205)) (node (lf 11745419399) (lf 98966650126366) (lf 11745419399) (lf 11745419399)) (node (lf 12953575585) (lf 963864885774172204) (lf 12953575585) (lf 12953575585)) (node (lf 66528037642281) (lf 16577331248) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1269907) (lf 3260747) (lf 6493992592248802672672) (lf 1269907)) (node (lf 11611185293) (lf 14228717652) (lf 11611185293) (lf 11611185293)) (node (lf 1687752) (lf 1026943867859796064) (lf 1687752) (lf 1687752)) (node (lf 1144045712696983758) (lf 6493884492663606050824) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 837756402579759250) (lf 3473791) (lf 9445732855025110859812) (lf 837756402579759250)) (node (lf 1466419) (lf 1116976278525575192) (lf 1466419) (lf 1466419)) (node (lf 53332555767837) (lf 720652909616037900) (lf 53332555767837) (lf 53332555767837)) (node (lf 2040055) (lf 129751499767816) (lf 2040055) (lf 2040055))) (node (node (lf 53330676293657) (lf 116561319690324) (lf 140753327095916) (lf 53330676293657)) (node (lf 1564859) (lf 9150359766565317345310) (lf 1564859) (lf 1564859)) (node (lf 1859683) (lf 1044919782925033498) (lf 1859683) (lf 1859683)) (node (lf 141304358887647) (lf 122055186694156) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 747680011046158471) (lf 3440927) (lf 9445795893325266255886) (lf 747680011046158471)) (node (lf 57728185999369) (lf 105564391079976) (lf 57728185999369) (lf 57728185999369)) (node (lf 680003) (lf 954873084648259642) (lf 680003) (lf 680003)) (node (lf 9150634525732254580904) (lf 999906881429028932) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 14295670937) (lf 3342687) (lf 8117450185926272122912) (lf 14295670937)) (node (lf 34637904994319) (lf 139652204838996) (lf 34637904994319) (lf 34637904994319)) (node (lf 6241820741) (lf 9372081032898448162936) (lf 6241820741) (lf 6241820741)) (node (lf 13577380161132323242088) (lf 8781289765007005958152) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 14832345243) (lf 14362894422) (lf 127555160834096) (lf 14832345243)) (node (lf 1482917) (lf 6641602571436743295004) (lf 1482917) (lf 1482917)) (node (lf 1008927827197329564) (lf 1112518859728715788) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 1153058410315186360) (lf 9445795890026731372552) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1008911880453079192) (lf 1117019164512288870) (lf 9445804952201567518828) (lf 1008911880453079192)) (node (lf 12953493677) (lf 9371720700947792756776) (lf 12953493677) (lf 12953493677)) (node (lf 64328745918501) (lf 10737836064) (lf 64328745918501) (lf 64328745918501)) (node (lf 70927023808577) (lf 9445777877827245113356) (lf 70927023808577) (lf 70927023808577))))) (node (node (node (node (lf 286727) (lf 141304358969537) (lf 8560009904213916385294) (lf 286727)) (node (lf 88255274378863047984037892) (lf 105563317338136) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8523358271) (lf 963862686750916648) (lf 8523358271) (lf 8523358271)) (node (lf 9003074085041039229124) (lf 882795694904606756) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 122891) (lf 3375413) (lf 8707655920994969059354) (lf 122891)) (node (lf 8560118009301034123428) (lf 11543642156) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 128106595131529) (lf 1117010368754810966) (lf 128106595131529) (lf 128106595131529)) (node (lf 62129722662957) (lf 15570231400) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 7895918115861830975622) (lf 3309935) (lf 8781695102167609573408) (lf 7895918115861830975622)) (node (lf 131403384938639) (lf 139654620758136) (lf 131403384938639) (lf 131403384938639)) (node (lf 5839167513) (lf 882803942382665736) (lf 5839167513) (lf 5839167513)) (node (lf 1728691) (lf 8707583853505326350344) (lf 1728691) (lf 1728691))) (node (node (lf 86441664369572064459407374) (lf 878307491728326696) (lf 8191345268403510935620) (lf 86441664369572064459407374)) (node (lf 2023591) (lf 9371783744745506291740) (lf 2023591) (lf 2023591)) (node (lf 140202833862815) (lf 999877188910473230) (lf 140202833862815) (lf 140202833862815)) (node (lf 68727329366109) (lf 8117288045344570212364) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 873787397950718084) (lf 3416479) (lf 8191147080333092323342) (lf 873787397950718084)) (node (lf 8412526040113556504708) (lf 105563585773596) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 17114325151) (lf 7822257251347178405932) (lf 17114325151) (lf 17114325151)) (node (lf 1108016365787996326) (lf 1112516662316040228) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 9961593105864873598986) (lf 3440961) (lf 8560280126788628873242) (lf 9961593105864873598986)) (node (lf 128655344107682) (lf 136351925076026) (lf 128655344107682) (lf 128655344107682)) (node (lf 7449862223) (lf 9298185950421209350228) (lf 7449862223) (lf 7449862223)) (node (lf 62129856897071) (lf 1153057309057876060) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 17044376608787) (lf 3187075) (lf 122056797306916) (lf 17044376608787)) (node (lf 11216124835161333678124) (lf 109961364242456) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 14832853203) (lf 1044933528968298504) (lf 14832853203) (lf 14832853203)) (node (lf 16712114357) (lf 8707655911099364409352) (lf 16712114357) (lf 16712114357))) (node (node (lf 8191075032088930599054) (lf 1135014320561684532) (lf 127558113624156) (lf 8191075032088930599054)) (node (lf 12416622745) (lf 9150620974244193681436) (lf 12416622745) (lf 12416622745)) (node (lf 70925010313249) (lf 720660606197432346) (lf 70925010313249) (lf 70925010313249)) (node (lf 16980549869) (lf 8191147079233580695564) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 1613957) (lf 3211535) (lf 140747018862606) (lf 1613957)) (node (lf 1384489) (lf 116558836432926) (lf 1384489) (lf 1384489)) (node (lf 141300197744801) (lf 9298167914032467279916) (lf 141300197744801) (lf 141300197744801)) (node (lf 136904835916005) (lf 1112511165563125808) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 14161240211) (lf 3227993) (lf 8191093047033168429088) (lf 14161240211)) (node (lf 15906218125) (lf 15436677222) (lf 15906218125) (lf 15906218125)) (node (lf 5704933395) (lf 1144037459111051360) (lf 5704933395) (lf 5704933395)) (node (lf 1144045712428351662) (lf 8190984947447971807240) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 981886983952621714) (lf 3277185) (lf 8781713118765142343716) (lf 981886983952621714)) (node (lf 417811) (lf 8412426952121298173980) (lf 417811) (lf 417811)) (node (lf 12839366271999406669852) (lf 1112479277309526028) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 2039929) (lf 8560280116893024223240) (lf 2039929) (lf 2039929))) (node (node (lf 10625756967207516225560) (lf 1026943873429831776) (lf 8707908158857985982556) (lf 10625756967207516225560)) (node (lf 16845856923) (lf 8412670147600688250910) (lf 16845856923) (lf 16845856923)) (node (lf 15772459235) (lf 1112519960179884058) (lf 15772459235) (lf 15772459235)) (node (lf 9445881521099734106334) (lf 140746884644876) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1188972292462395396) (lf 3293473) (lf 8117288053041151606810) (lf 1188972292462395396)) (node (lf 92919941079177) (lf 123156577386536) (lf 92919941079177) (lf 92919941079177)) (node (lf 1859779) (lf 9150539925943575281722) (lf 1859779) (lf 1859779)) (node (lf 7449976939) (lf 1044942873676283972) (lf 7449976939) (lf 7449976939))) (node (node (lf 954862087519273106) (lf 3457381) (lf 8781532972581023940640) (lf 954862087519273106)) (node (lf 61027123585039) (lf 138552827412566) (lf 61027123585039) (lf 61027123585039)) (node (lf 121510330785989) (lf 2023475) (lf 121510330785989) (lf 121510330785989)) (node (lf 1007733) (lf 6493947543058389352456) (lf 1007733) (lf 1007733))) (node (node (lf 14832378013) (lf 917571) (lf 8191345257408394657840) (lf 14832378013)) (node (lf 516153) (lf 7895981168451274506268) (lf 516153) (lf 516153)) (node (lf 1826911) (lf 693632411363393550) (lf 1826911) (lf 1826911)) (node (lf 8523833435) (lf 78074720927756) (lf 8523833435) (lf 8523833435))) (node (node (lf 6644080675) (lf 136352529055856) (lf 6644080675) (lf 6644080675)) (node (lf 16980123821) (lf 8412553059507934543912) (lf 16980123821) (lf 16980123821)) (node (lf 130307766132963) (lf 990879885126164512) (lf 130307766132963) (lf 130307766132963)) (node (lf 70926889590897) (lf 5903651735997144842254) (lf 70926889590897) (lf 70926889590897))))) (node (node (node (node (lf 548899) (lf 141303956119745) (lf 6493992582353198022670) (lf 548899)) (node (lf 99517145063587) (lf 123155503644696) (lf 99517145063587) (lf 99517145063587)) (node (lf 4228243487) (lf 9298167911833444024360) (lf 4228243487) (lf 4228243487)) (node (lf 9003074083391570215076) (lf 11006828580) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1206988890263601156) (lf 3506485) (lf 8191237158922709663770) (lf 1206988890263601156)) (node (lf 8560118009301034107016) (lf 105564793733166) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 745539) (lf 125357748256868) (lf 745539) (lf 745539)) (node (lf 13429734148749317144620) (lf 16577822828) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 31338296188937) (lf 3482023) (lf 7231916400593078714404) (lf 31338296188937)) (node (lf 26941189365801) (lf 7822176175558769311768) (lf 26941189365801) (lf 26941189365801)) (node (lf 8120967253) (lf 12013600776) (lf 8120967253) (lf 8120967253)) (node (lf 8121131109) (lf 90169080578056) (lf 8121131109) (lf 8121131109))) (node (node (lf 122606352326811) (lf 1116999921246863400) (lf 9445723865418042146884) (lf 122606352326811)) (node (lf 4362543157) (lf 9150539909450900865052) (lf 4362543157) (lf 4362543157)) (node (lf 9371954918371161194654) (lf 1044913186862333966) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 141304224768237) (lf 9445453618654073847820) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 4630585349) (lf 3211529) (lf 107761669537806) (lf 4630585349)) (node (lf 6912548903) (lf 125354795368476) (lf 6912548903) (lf 6912548903)) (node (lf 35737953509409) (lf 9371783753541599313964) (lf 35737953509409) (lf 35737953509409)) (node (lf 66527500755045) (lf 1112518861339328548) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 113260302033030) (lf 3195205) (lf 8707863086577828479002) (lf 113260302033030)) (node (lf 59926672416805) (lf 116561118134336) (lf 59926672416805) (lf 59926672416805)) (node (lf 1958095) (lf 1117009263874408532) (lf 1958095) (lf 1958095)) (node (lf 110621361578709332567834702) (lf 1153057309192093790) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 85232590831888008332066826) (lf 3416479) (lf 140748495257636) (lf 85232590831888008332066826)) (node (lf 106114751783085) (lf 9150539907251877609496) (lf 106114751783085) (lf 106114751783085)) (node (lf 16846151899) (lf 1112518859460280328) (lf 16846151899) (lf 16846151899)) (node (lf 16443547861) (lf 8191237149027105013768) (lf 16443547861) (lf 16443547861))) (node (node (lf 8191210140077751713934) (lf 109964250579008) (lf 127558247841886) (lf 8191210140077751713934)) (node (lf 16711688377) (lf 1144000075715706908) (lf 16711688377) (lf 16711688377)) (node (lf 123710025212065) (lf 1112485875318915098) (lf 123710025212065) (lf 123710025212065)) (node (lf 2089087) (lf 107761535320076) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1543577607) (lf 3326223) (lf 8560289127390813863950) (lf 1543577607)) (node (lf 31339370061861) (lf 10604118046) (lf 31339370061861) (lf 31339370061861)) (node (lf 17248559281) (lf 9372062976718496792620) (lf 17248559281) (lf 17248559281)) (node (lf 128108608430249) (lf 13153894451) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 12147990675) (lf 3244381) (lf 9445471644047699640352) (lf 12147990675)) (node (lf 11879686285) (lf 17047289982) (lf 11879686285) (lf 11879686285)) (node (lf 14698602707) (lf 1117018059967430756) (lf 14698602707) (lf 14698602707)) (node (lf 62129856946225) (lf 9445363544462503018504) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 51129237069837) (lf 13087604776) (lf 8117450194722365145136) (lf 51129237069837)) (node (lf 1466515) (lf 7822176177757792567324) (lf 1466515) (lf 1466515)) (node (lf 123709890978005) (lf 16577036300) (lf 123709890978005) (lf 123709890978005)) (node (lf 113643749955258445950943288) (lf 8560289124092278980616) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 123705863954585) (lf 1117015865977405536) (lf 9445795936206219739228) (lf 123705863954585)) (node (lf 12953542829) (lf 1026907583976079390) (lf 12953542829) (lf 12953542829)) (node (lf 8634112179769926238370) (lf 738678307805233184) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 9408965512754617893054) (lf 8781641047976964751372) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 92919001325703) (lf 3309861) (lf 7231862351899992031258) (lf 92919001325703)) (node (lf 128104447402121) (lf 136350717116456) (lf 128104447402121) (lf 128104447402121)) (node (lf 1459221259480481796) (lf 9298276008120105762874) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16040960235) (lf 1071964475467087940) (lf 16040960235) (lf 16040960235))) (node (node (lf 2080579607) (lf 3457383) (lf 127554087092256) (lf 2080579607)) (node (lf 11879702671) (lf 136354475212896) (lf 11879702671) (lf 11879702671)) (node (lf 14832804037) (lf 1112467182413004808) (lf 14832804037) (lf 14832804037)) (node (lf 2007267) (lf 8191047997842755108872) (lf 2007267) (lf 2007267))) (node (node (lf 14832345229) (lf 17047249022) (lf 8560289146082511536176) (lf 14832345229)) (node (lf 1515699) (lf 9150359765465805717532) (lf 1515699) (lf 1515699)) (node (lf 69825364451359) (lf 738668412200583182) (lf 69825364451359) (lf 69825364451359)) (node (lf 16980599003) (lf 6493947545257412608012) (lf 16980599003) (lf 16980599003))) (node (node (lf 15235063971) (lf 139651063988336) (lf 15235063971) (lf 15235063971)) (node (lf 16980025501) (lf 1026930677478359080) (lf 16980025501) (lf 16980025501)) (node (lf 130307497681061) (lf 1044923081459916832) (lf 130307497681061) (lf 130307497681061)) (node (lf 70926889525313) (lf 84671925010446) (lf 70926889525313) (lf 70926889525313))))) (node (node (node (node (lf 1335429) (lf 1157564758855778496) (lf 8191093037137563779086) (lf 1335429)) (node (lf 125905692598437) (lf 138548666662936) (lf 125905692598437) (lf 125905692598437)) (node (lf 12953575599) (lf 9298185926231953539112) (lf 12953575599) (lf 12953575599)) (node (lf 108203214782563847118798886) (lf 990882085961695268) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 10470137988) (lf 3473719) (lf 9445615755937240875034) (lf 10470137988)) (node (lf 12550774947) (lf 138550143057966) (lf 12550774947) (lf 12550774947)) (node (lf 1695939) (lf 136352864600176) (lf 1695939) (lf 1695939)) (node (lf 139104127639781) (lf 17181335680) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 10268893321) (lf 3473779) (lf 8707655926492527198244) (lf 10268893321)) (node (lf 62125695688745) (lf 8486258962213521129496) (lf 62125695688745) (lf 62125695688745)) (node (lf 1549304248956256280) (lf 990890333439754248) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 8389566549) (lf 8707601867903835865096) (lf 8389566549) (lf 8389566549))) (node (node (lf 87421577519247) (lf 107213927350316) (lf 9445732872617296904260) (lf 87421577519247)) (node (lf 4362543145) (lf 9371909845535072895004) (lf 4362543145) (lf 4362543145)) (node (lf 6510338141) (lf 1062927585371848718) (lf 6510338141) (lf 6510338141)) (node (lf 16980599021) (lf 8117306059743079727116) (lf 16980599021) (lf 16980599021)))) (node (node (node (lf 9463472261) (lf 3326217) (lf 8707745986390446866446) (lf 9463472261)) (node (lf 11342766215) (lf 139648446742556) (lf 11342766215) (lf 11342766215)) (node (lf 11806492703664705568800) (lf 8486457131592242069548) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 66527500754985) (lf 882803945067020336) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1204243) (lf 3342661) (lf 9445777885523826507802) (lf 1204243)) (node (lf 1450157) (lf 12885819456) (lf 1450157) (lf 1450157)) (node (lf 16040714383) (lf 9372062998708729348180) (lf 16040714383) (lf 16040714383)) (node (lf 110621361578709332299202606) (lf 5239505895649074839560) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 102815008792731) (lf 3359103) (lf 8781641061171104284708) (lf 102815008792731)) (node (lf 97318457409704) (lf 8486529178191163850776) (lf 97318457409704) (lf 97318457409704)) (node (lf 9224371956933029675162) (lf 1153019920025387016) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 991351) (lf 9445615746041636225032) (lf 991351) (lf 991351))) (node (node (lf 53328528793629) (lf 1116999922857476160) (lf 129757942218856) (lf 53328528793629)) (node (lf 9150449853405299277976) (lf 6346436652957855711262) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 15101304993) (lf 990876586591281178) (lf 15101304993) (lf 15101304993)) (node (lf 115457138711704186634616894) (lf 8707745985290935238668) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 10134560903) (lf 3277083) (lf 8707908115977032499214) (lf 10134560903)) (node (lf 57727112224777) (lf 94569274638376) (lf 57727112224777) (lf 57727112224777)) (node (lf 141300197695649) (lf 9150539919346505515054) (lf 141300197695649) (lf 141300197695649)) (node (lf 136904835670185) (lf 990899682174271556) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 12147990681) (lf 3162463) (lf 8191147090228696973344) (lf 12147990681)) (node (lf 130303739076749) (lf 126458065109076) (lf 130303739076749) (lf 130303739076749)) (node (lf 1744981) (lf 9298276032309361573990) (lf 1744981) (lf 1744981)) (node (lf 70926084186217) (lf 8117206978352254140424) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 10805813403) (lf 13087752250) (lf 8781532981377116962864) (lf 10805813403)) (node (lf 11363716797751741530148) (lf 9150341751067296202780) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 139103322218709) (lf 1112511163147206668) (lf 139103322218709) (lf 139103322218709)) (node (lf 1153058410315284712) (lf 8707908112678497615880) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 123708011454617) (lf 1117018065000661092) (lf 9445795937305731367006) (lf 123708011454617)) (node (lf 16980074677) (lf 9372080983420424912926) (lf 16980074677) (lf 16980074677)) (node (lf 59930430971973) (lf 882793492458659872) (lf 59930430971973) (lf 59930430971973)) (node (lf 70927023841377) (lf 8781650055176219508748) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 110512261243017) (lf 3424553) (lf 8560027925209495666714) (lf 110512261243017)) (node (lf 101716168319113) (lf 98967589650476) (lf 101716168319113) (lf 101716168319113)) (node (lf 125907571875973) (lf 9150593972437638709312) (lf 125907571875973) (lf 125907571875973)) (node (lf 16040943843) (lf 14765416540) (lf 16040943843) (lf 16040943843))) (node (node (lf 10671562903) (lf 3195245) (lf 8191345248612301635616) (lf 10671562903)) (node (lf 105015240155279) (lf 136354743648356) (lf 105015240155279) (lf 105015240155279)) (node (lf 6376054867) (lf 720650710592782344) (lf 6376054867) (lf 6376054867)) (node (lf 2023651) (lf 9445426594857286320136) (lf 2023651) (lf 2023651))) (node (node (lf 18144022454287) (lf 878296495806578716) (lf 8781695110963702595632) (lf 18144022454287)) (node (lf 2023609) (lf 9150368772665060474908) (lf 2023609) (lf 2023609)) (node (lf 105785658228184424664121374) (lf 882783600276701198) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 17114816699) (lf 8559982881516640485388) (lf 17114816699) (lf 17114816699))) (node (node (lf 1351717) (lf 1144052856904466556) (lf 1351717) (lf 1351717)) (node (lf 1135012671697354908) (lf 7896161319033439420456) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 130307766132901) (lf 1062947929088426016) (lf 130307766132901) (lf 130307766132901)) (node (lf 70926620958785) (lf 8781343811501069385742) (lf 70926620958785) (lf 70926620958785)))))) (node (node (node (node (node (lf 286725) (lf 141304359002361) (lf 87970459942926) (lf 286725)) (node (lf 55528894308389) (lf 95667712540696) (lf 55528894308389) (lf 55528894308389)) (node (lf 4362592315) (lf 9298113868637915480104) (lf 4362592315) (lf 4362592315)) (node (lf 134706081079461) (lf 1112485875990003748) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 900812294652502150) (lf 3260721) (lf 8117360110635189665818) (lf 900812294652502150)) (node (lf 128104984289417) (lf 117659287601196) (lf 128104984289417) (lf 128104984289417)) (node (lf 1026937276495052932) (lf 116561655234644) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1941613) (lf 16577708126) (lf 1941613) (lf 1941613))) (node (node (lf 10671546503) (lf 3162479) (lf 8707863089876363362336) (lf 10671546503)) (node (lf 12819226767) (lf 16912449648) (lf 12819226767) (lf 12819226767)) (node (lf 135254830145686) (lf 1112479277041090568) (lf 135254830145686) (lf 135254830145686)) (node (lf 2056371) (lf 8117288043145546956808) (lf 2056371) (lf 2056371))) (node (node (lf 52228882882575) (lf 878294296917508126) (lf 129755526299716) (lf 52228882882575)) (node (lf 1564823) (lf 837755300114546716) (lf 1564823) (lf 1564823)) (node (lf 140202833862871) (lf 16577052686) (lf 140202833862871) (lf 140202833862871)) (node (lf 70926889607277) (lf 6493974566855176880140) (lf 70926889607277) (lf 70926889607277)))) (node (node (node (lf 1335443) (lf 3252619) (lf 7231916388498450808846) (lf 1335443)) (node (lf 8412526040113757855906) (lf 95667980976156) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 17114325179) (lf 1144006672785473576) (lf 17114325179) (lf 17114325179)) (node (lf 1108016365787996386) (lf 1112511164757819428) (lf 1108016365787996386) (lf 1108016365787996386))) (node (node (lf 9961448981879698046982) (lf 3350935) (lf 130852219371546) (lf 9961448981879698046982)) (node (lf 102266259734690) (lf 105565599039546) (lf 102266259734690) (lf 102266259734690)) (node (lf 1925339) (lf 9150548947436481200212) (lf 1925339) (lf 1925339)) (node (lf 138554371768492) (lf 1112518865097424988) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 101715631349897) (lf 3449251) (lf 8707745998485074772004) (lf 101715631349897)) (node (lf 62126769446953) (lf 9150395792063801491480) (lf 62126769446953) (lf 62126769446953)) (node (lf 6241869851) (lf 999873892053663752) (lf 6241869851) (lf 6241869851)) (node (lf 16980582645) (lf 8117360100739585015816) (lf 16980582645) (lf 16980582645))) (node (node (lf 122606218043535) (lf 1035935128759353396) (lf 9445795923012080205892) (lf 122606218043535)) (node (lf 8120639513) (lf 9371954881531346681884) (lf 8120639513) (lf 8120639513)) (node (lf 70925010329633) (lf 1153019920428040206) (lf 70925010329633) (lf 70925010329633)) (node (lf 17249050861) (lf 7231916387398939181068) (lf 17249050861) (lf 17249050861)))) (node (node (node (lf 11074117765) (lf 3293453) (lf 127552879132686) (lf 11074117765)) (node (lf 15503581351) (lf 102265185058846) (lf 15503581351) (lf 15503581351)) (node (lf 17248559295) (lf 9150548925446248644652) (lf 17248559295) (lf 17248559295)) (node (lf 13282160193960349040680) (lf 990888681219186736) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 1728659) (lf 3293515) (lf 7231862355198526914592) (lf 1728659)) (node (lf 15906218149) (lf 14362935382) (lf 15906218149) (lf 15906218149)) (node (lf 1835214) (lf 9298185957018279116896) (lf 1835214) (lf 1835214)) (node (lf 1144045712696983726) (lf 7231754255613330292744) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 981871590655615122) (lf 3539327) (lf 8707908128071660404772) (lf 981871590655615122)) (node (lf 434227) (lf 1143997876692451352) (lf 434227) (lf 434227)) (node (lf 68725987057693) (lf 806232303625043980) (lf 68725987057693) (lf 68725987057693)) (node (lf 2089207) (lf 130851011411976) (lf 2089207) (lf 2089207))) (node (node (lf 10625612834976808796184) (lf 1135023667417153620) (lf 140753461313646) (lf 10625612834976808796184)) (node (lf 12819325083) (lf 9297942726354516951070) (lf 12819325083) (lf 12819325083)) (node (lf 6913040483) (lf 1062947928685772826) (lf 6913040483) (lf 6913040483)) (node (lf 141304358887615) (lf 127552744914956) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1122313) (lf 3178785) (lf 9445804900524521013262) (lf 1122313)) (node (lf 89464347826477860678582308) (lf 13423149096) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 811075) (lf 1135017069743407162) (lf 811075) (lf 811075)) (node (lf 1117020816129196200) (lf 999906877402497092) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 14295670941) (lf 3514795) (lf 8191237162221244547104) (lf 14295670941)) (node (lf 61027123601455) (lf 123159664394326) (lf 61027123601455) (lf 61027123601455)) (node (lf 7852499029) (lf 135800021213210) (lf 7852499029) (lf 7852499029)) (node (lf 111225898279995991999184944) (lf 9445372551661757775880) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 14832345243) (lf 15033983072) (lf 129754184122416) (lf 14832345243)) (node (lf 16443154597) (lf 6862963500321660567580) (lf 16443154597) (lf 16443154597)) (node (lf 1135030266232520860) (lf 1071955127001006092) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2056315) (lf 9445804897225986129928) (lf 2056315) (lf 2056315))) (node (node (lf 1008911880453062808) (lf 1135033563021803622) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 12953493661) (lf 7822203205952626606120) (lf 12953493661) (lf 12953493661)) (node (lf 59930162274341) (lf 12013797408) (lf 59930162274341) (lf 59930162274341)) (node (lf 70927023743073) (lf 8781713105571002810380) (lf 70927023743073) (lf 70927023743073))))) (node (node (node (node (lf 548871) (lf 141304358772929) (lf 8707583856803861233678) (lf 548871)) (node (lf 88255274414891845003001860) (lf 13423018008) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4228341807) (lf 9150548923247225389096) (lf 4228341807) (lf 4228341807)) (node (lf 9003074085041039229092) (lf 1112496871106445348) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 221195) (lf 3391797) (lf 8781442897289941483546) (lf 221195)) (node (lf 8560081976655523119240) (lf 136350985551916) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 15638012041) (lf 123158725001312) (lf 15638012041) (lf 15638012041)) (node (lf 68727060930605) (lf 16577790056) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1253401) (lf 3342703) (lf 9445777888822361391136) (lf 1253401)) (node (lf 131404458745999) (lf 139654889193596) (lf 131404458745999) (lf 131404458745999)) (node (lf 8120967255) (lf 882780301741817864) (lf 8120967255) (lf 8120967255)) (node (lf 9224480056518695862450) (lf 9445453616455050592264) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 88521357615255) (lf 1026927928699289640) (lf 8560280149878373056580) (lf 88521357615255)) (node (lf 2023575) (lf 109961632677916) (lf 2023575) (lf 2023575)) (node (lf 140202699612319) (lf 999877190588547086) (lf 140202699612319) (lf 140202699612319)) (node (lf 14020102025499227619436) (lf 8191075021639542636556) (lf 14020102025499227619436) (lf 14020102025499227619436)))) (node (node (node (lf 1089541) (lf 3547567) (lf 8560081961807954444302) (lf 1089541)) (node (lf 8412526040113757855876) (lf 13423050780) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1581121) (lf 7896044227642150830124) (lf 1581121) (lf 1581121)) (node (lf 1108016365720846502) (lf 1062939679261089828) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 81605370723245044522893318) (lf 3522881) (lf 8707854079378573721626) (lf 81605370723245044522893318)) (node (lf 128655344124066) (lf 138550948364346) (lf 128655344124066) (lf 128655344124066)) (node (lf 6375989263) (lf 1035944470044786772) (lf 6375989263) (lf 6375989263)) (node (lf 69826572574767) (lf 1112516666208354398) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 32437673631771) (lf 3219847) (lf 127554355527716) (lf 32437673631771)) (node (lf 11216124835161333678120) (lf 1117002668952191000) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 16846135515) (lf 1044909888327450632) (lf 16846135515) (lf 16846135515)) (node (lf 16980549861) (lf 8781442887394336833544) (lf 16980549861) (lf 16980549861))) (node (node (lf 8191210140627843104918) (lf 1144021519816441908) (lf 129757136912476) (lf 8191210140627843104918)) (node (lf 16711622837) (lf 9298194926834138529820) (lf 16711622837) (lf 16711622837)) (node (lf 8657838113) (lf 738675004706947098) (lf 8657838113) (lf 8657838113)) (node (lf 16980549853) (lf 8560081960708442816524) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 13221798021) (lf 3244303) (lf 8560280120191559106574) (lf 13221798021)) (node (lf 26940786663461) (lf 117658348077086) (lf 26940786663461) (lf 26940786663461)) (node (lf 12953526449) (lf 9150620983040286703660) (lf 12953526449) (lf 12953526449)) (node (lf 128108608659657) (lf 1112516663121346608) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 10537345171) (lf 3277145) (lf 8560027928508030550048) (lf 10537345171)) (node (lf 11879686309) (lf 1638512) (lf 11879686309) (lf 11879686309)) (node (lf 14430150867) (lf 9298276029010826690656) (lf 14430150867) (lf 14430150867)) (node (lf 9372022478413690945710) (lf 8559919828922833928200) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1286173) (lf 3309953) (lf 9445795905419894161444) (lf 1286173)) (node (lf 1482931) (lf 9371657643955939688476) (lf 1482931) (lf 1482931)) (node (lf 12839492374438441861148) (lf 882803942651101196) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 8121131113) (lf 8707854069482969071624) (lf 8121131113) (lf 8121131113))) (node (node (lf 10625756967207516209176) (lf 123152819290123) (lf 8781695135152958406748) (lf 10625756967207516209176)) (node (lf 12819325083) (lf 954849989938020382) (lf 12819325083) (lf 12819325083)) (node (lf 15369789603) (lf 1153006175592538138) (lf 15369789603) (lf 15369789603)) (node (lf 9445881521099734106302) (lf 8191345237617185357836) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 9740061028098481635332) (lf 3391779) (lf 8560009910810986151962) (lf 9740061028098481635332)) (node (lf 128104447402149) (lf 125355600674856) (lf 128104447402149) (lf 128104447402149)) (node (lf 1613893) (lf 9298113878533520130106) (lf 1613893) (lf 1613893)) (node (lf 7315742819) (lf 1112516664463523908) (lf 7315742819) (lf 7315742819))) (node (node (lf 954862087250788484) (lf 3359079) (lf 9445615759235775758368) (lf 954862087250788484)) (node (lf 11142328850567662002214) (lf 139652339056726) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 14832804051) (lf 806221308240166920) (lf 14832804051) (lf 14832804051)) (node (lf 111830139851395718072385586) (lf 7231817306008113594376) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10805813389) (lf 1597552) (lf 8560280138883256778800) (lf 10805813389)) (node (lf 466983) (lf 8264916049926136627228) (lf 466983) (lf 466983)) (node (lf 69825498701911) (lf 806232303759261710) (lf 69825498701911) (lf 69825498701911)) (node (lf 8523833403) (lf 8117206980551277395980) (lf 8523833403) (lf 8523833403))) (node (node (lf 10699552943005363372067) (lf 138546787516483) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 16980123805) (lf 9297996775047603634216) (lf 16980123805) (lf 16980123805)) (node (lf 128108474425541) (lf 990890335050367008) (lf 128108474425541) (lf 128108474425541)) (node (lf 70926889590881) (lf 6051225688587089690638) (lf 70926889590881) (lf 70926889590881))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1157564759124410592) (lf 7231862345302922264590) (lf 77978150488493595035746308)) (node (lf 125905424130211) (lf 125354526933016) (lf 125905424130211) (lf 125905424130211)) (node (lf 8523341871) (lf 8486529186987256873000) (lf 8523341871) (lf 8523341871)) (node (lf 9003074085041038983332) (lf 16577232932) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1206988891270258698) (lf 3359031) (lf 8560172040397571784730) (lf 1206988891270258698)) (node (lf 11745468579) (lf 116559910174766) (lf 11745468579) (lf 11745468579)) (node (lf 876611) (lf 1117018065336205412) (lf 876611) (lf 876611)) (node (lf 13429788193594314407980) (lf 15972810803) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 2214797321) (lf 3359091) (lf 96768029491236) (lf 2214797321)) (node (lf 35737416622125) (lf 7895963151853741735960) (lf 35737416622125) (lf 35737416622125)) (node (lf 6510256153) (lf 9127780360) (lf 6510256153) (lf 6510256153)) (node (lf 8121131093) (lf 8117306057544056471560) (lf 8121131093) (lf 8121131093))) (node (node (lf 88521357582479) (lf 1135014319756378152) (lf 8560289157077627813956) (lf 88521357582479)) (node (lf 3825639465) (lf 9298113862040845713436) (lf 3825639465) (lf 3825639465)) (node (lf 9371954918371161129118) (lf 1112516660839645198) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 141304224768221) (lf 6493992581253686394892) (lf 141304224768221) (lf 141304224768221)))) (node (node (node (lf 2483134469) (lf 3227913) (lf 8117450176030667472910) (lf 2483134469)) (node (lf 6912598055) (lf 10469900316) (lf 6912598055) (lf 6912598055)) (node (lf 70922862469153) (lf 109962706419756) (lf 70922862469153) (lf 70922862469153)) (node (lf 57731273498665) (lf 1153011673150677028) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 113261375774854) (lf 3227973) (lf 8781650062872800903194) (lf 113261375774854)) (node (lf 59926672416781) (lf 117660629778496) (lf 59926672416781) (lf 59926672416781)) (node (lf 1695887) (lf 1135023662652325972) (lf 1695887) (lf 1695887)) (node (lf 110621361578709332567834670) (lf 1112518865902731368) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 85232590957989897477251082) (lf 3441021) (lf 8191345250811324891172) (lf 85232590957989897477251082)) (node (lf 106114751783081) (lf 8265105198911463276568) (lf 106114751783081) (lf 106114751783081)) (node (lf 14967070875) (lf 1071931485487259656) (lf 14967070875) (lf 14967070875)) (node (lf 16443547829) (lf 8560172030501967134728) (lf 16443547829) (lf 16443547829))) (node (node (lf 1318945) (lf 1026927930309902400) (lf 129757271130206) (lf 1318945)) (node (lf 12416524441) (lf 9298275991627431346204) (lf 12416524441) (lf 12416524441)) (node (lf 17248821471) (lf 1112496870435356698) (lf 17248821471) (lf 17248821471)) (node (lf 70927023726687) (lf 8117450174931155845132) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 2617319431) (lf 3358995) (lf 8707863079980758712334) (lf 2617319431)) (node (lf 26940786647049) (lf 136350046027806) (lf 26940786647049) (lf 26940786647049)) (node (lf 17248559265) (lf 9372080991117006307372) (lf 17248559265) (lf 17248559265)) (node (lf 136904835899593) (lf 13154803780) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 14295474323) (lf 3277149) (lf 7231916398394055458848) (lf 14295474323)) (node (lf 15906250925) (lf 117661971955796) (lf 15906250925) (lf 15906250925)) (node (lf 14430134419) (lf 1135032458745348196) (lf 14430134419) (lf 14430134419)) (node (lf 70926084202601) (lf 6051171642093026263048) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 51129505521677) (lf 13087637548) (lf 8191237171017337569328) (lf 51129505521677)) (node (lf 1482805) (lf 7895963154052764991516) (lf 1482805) (lf 1482805)) (node (lf 139103322218715) (lf 990890333708189708) (lf 139103322218715) (lf 139103322218715)) (node (lf 141303956283625) (lf 8707863076682223829000) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 123708011454623) (lf 1135030264486920288) (lf 9445804943405474496604) (lf 123708011454623)) (node (lf 12953542813) (lf 9298194927933650157598) (lf 12953542813) (lf 12953542813)) (node (lf 1876069) (lf 1112479278651703328) (lf 1876069) (lf 1876069)) (node (lf 2105473) (lf 9445723834631716569100) (lf 2105473) (lf 2105473)))) (node (node (node (lf 110511187370119) (lf 3326245) (lf 90170288537626) (lf 110511187370119)) (node (lf 101716705222821) (lf 138549740404776) (lf 101716705222821) (lf 101716705222821)) (node (lf 11953940565910645915652) (lf 9372080998813587701818) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15906726115) (lf 1153029268759904324) (lf 15906726115) (lf 15906726115))) (node (node (lf 2080563219) (lf 3211625) (lf 129753110380576) (lf 2080563219)) (node (lf 16040468655) (lf 138553498501216) (lf 16040468655) (lf 16040468655)) (node (lf 16443482325) (lf 693629112828510216) (lf 16443482325) (lf 16443482325)) (node (lf 2007251) (lf 8559982879317617229832) (lf 2007251) (lf 2007251))) (node (node (lf 1810589) (lf 1035935126880305176) (lf 8707863098672456384560) (lf 1810589)) (node (lf 1564857) (lf 9297933718055750565916) (lf 1564857) (lf 1564857)) (node (lf 69825364418591) (lf 1112485874513608718) (lf 69825364418591) (lf 69825364418591)) (node (lf 16980598971) (lf 7231817308207136849932) (lf 16980598971) (lf 16980598971))) (node (node (lf 1368227) (lf 1135043458626453624) (lf 1368227) (lf 1368227)) (node (lf 16979959965) (lf 1035937876733116456) (lf 16979959965) (lf 16979959965)) (node (lf 125909316706469) (lf 1044933530578911264) (lf 125909316706469) (lf 125909316706469)) (node (lf 70926889394241) (lf 8117261024846317568014) (lf 70926889394241) (lf 70926889394241))))) (node (node (node (node (lf 1597573) (lf 1157563659344150720) (lf 8560027918612425900046) (lf 1597573)) (node (lf 125906229469349) (lf 139648178307096) (lf 125906229469349) (lf 125906229469349)) (node (lf 12953575583) (lf 1035920280788975656) (lf 12953575583) (lf 12953575583)) (node (lf 13208400238713586335782) (lf 1112510065246175268) (lf 13208400238713586335782) (lf 13208400238713586335782))) (node (node (lf 11543879812) (lf 3359035) (lf 120956614574106) (lf 11543879812)) (node (lf 15772115117) (lf 12080513076) (lf 15772115117) (lf 15772115117)) (node (lf 1794255) (lf 138551887888496) (lf 1794255) (lf 1794255)) (node (lf 138554371817700) (lf 17181892736) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 88520954929289) (lf 3252619) (lf 8781442902787499622436) (lf 88520954929289)) (node (lf 62126769446959) (lf 756688307798474776) (lf 62126769446959) (lf 62126769446959)) (node (lf 1794139) (lf 990866692798906376) (lf 1794139) (lf 1794139)) (node (lf 8389566517) (lf 8781388844198808289288) (lf 8389566517) (lf 8389566517))) (node (node (lf 122606218076311) (lf 1135014320024813612) (lf 8707908145663846449220) (lf 122606218076311)) (node (lf 4362543129) (lf 8412724189696705167388) (lf 4362543129) (lf 4362543129)) (node (lf 70925010329693) (lf 1112518859862933518) (lf 70925010329693) (lf 70925010329693)) (node (lf 16980599005) (lf 8191093036038052151308) (lf 16980599005) (lf 16980599005)))) (node (node (node (lf 1122437) (lf 3178765) (lf 8781532962685419290638) (lf 1122437)) (node (lf 15503532199) (lf 92369580261406) (lf 15503532199) (lf 15503532199)) (node (lf 11806492703664705503264) (lf 9150539918246993887276) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 66528037642341) (lf 1112496871911751728) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 5570224147) (lf 3162443) (lf 8781713113267584204826) (lf 5570224147)) (node (lf 11879686285) (lf 136352327729216) (lf 11879686285) (lf 11879686285)) (node (lf 15101190345) (lf 9372081013107238862932) (lf 15101190345) (lf 15101190345)) (node (lf 140203773485231) (lf 5682227753418909384712) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 120407194837147) (lf 3383707) (lf 9445723847825856102436) (lf 120407194837147)) (node (lf 105564995961004) (lf 1026904285441196056) (lf 105564995961004) (lf 105564995961004)) (node (lf 1810525) (lf 1153057303420731400) (lf 1810525) (lf 1810525)) (node (lf 1040503) (lf 120955406614536) (lf 1040503) (lf 1040503))) (node (node (lf 35736342749209) (lf 1135014321366990912) (lf 130857453863016) (lf 35736342749209)) (node (lf 1531963) (lf 900812295054360606) (lf 1531963) (lf 1531963)) (node (lf 141302345474209) (lf 990890334647713818) (lf 141302345474209) (lf 141302345474209)) (node (lf 115457101795695841518534718) (lf 8781532961585907662860) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 11208302727) (lf 3326235) (lf 8781695092272004923406) (lf 11208302727)) (node (lf 31339370061833) (lf 95668786282536) (lf 31339370061833) (lf 31339370061833)) (node (lf 141300197630113) (lf 1008901981559586862) (lf 141300197630113) (lf 141300197630113)) (node (lf 1117020816129425608) (lf 990899678147739716) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 14295474329) (lf 3211615) (lf 8560081971703559094304) (lf 14295474329)) (node (lf 15906218125) (lf 14227996756) (lf 15906218125) (lf 15906218125)) (node (lf 6241820755) (lf 1135043453861691504) (lf 6241820755) (lf 6241820755)) (node (lf 62129722695729) (lf 8190993954647226564616) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 121506840682651) (lf 12885450816) (lf 9445615768031868780592) (lf 121506840682651)) (node (lf 12416622757) (lf 9297915703657241051164) (lf 12416622757) (lf 12416622757)) (node (lf 123709890928797) (lf 1044933529236733964) (lf 123709890928797) (lf 123709890928797)) (node (lf 9445854497302812360888) (lf 8781695088973470040072) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 864779649745649816) (lf 1135032463510175844) (lf 9445804944504986124382) (lf 864779649745649816)) (node (lf 12550774941) (lf 6862963506918730334248) (lf 12550774941) (lf 12550774941)) (node (lf 59930430971941) (lf 882803943993278496) (lf 59930430971941) (lf 59930430971941)) (node (lf 70927023841345) (lf 9445732841830971326476) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 756688309476966532) (lf 3457321) (lf 8707601877799440515098) (lf 756688309476966532)) (node (lf 128105521160357) (lf 102266124582956) (lf 128105521160357) (lf 128105521160357)) (node (lf 1026937276696404162) (lf 9298167925027583557696) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16846282987) (lf 14764925020) (lf 16846282987) (lf 16846282987))) (node (node (lf 10268893319) (lf 3244397) (lf 8560280130087163756576) (lf 10268893319)) (node (lf 131404458762415) (lf 15435956326) (lf 131404458762415) (lf 131404458762415)) (node (lf 122609976631447) (lf 720650715156185096) (lf 122609976631447) (lf 122609976631447)) (node (lf 2023635) (lf 6051252706886319079432) (lf 2023635) (lf 2023635))) (node (node (lf 52229017165851) (lf 1026927927893983260) (lf 9445795912016963928112) (lf 52229017165851)) (node (lf 1564851) (lf 9297942725255005323292) (lf 1564851) (lf 1564851)) (node (lf 123710025195735) (lf 1112496869630050318) (lf 123710025195735) (lf 123710025195735)) (node (lf 16846250171) (lf 8707556834106585333772) (lf 16846250171) (lf 16846250171))) (node (node (lf 24741763391523) (lf 85772107743256) (lf 24741763391523) (lf 24741763391523)) (node (lf 1135012671697289372) (lf 8265096200508301541416) (lf 1135012671697289372) (lf 1135012671697289372)) (node (lf 134705812644037) (lf 1112518861070893088) (lf 134705812644037) (lf 134705812644037)) (node (lf 70926084087873) (lf 9445426598155821203470) (lf 70926084087873) (lf 70926084087873)))))))
set_option maxRecDepth 524288 in
private def p40263 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x98c9c0c11700e14dfe0bf85a526fb045c0e4483783464c8a039c91f106e01c6039800100e14dee24484c0a6f31394965537789ea4dce234937291f303f447c5375908a4ccc0e75373809a121a9b8c5910e960424282536f88da1a0c254536d8d0a4dae341870e90b321644968866a6d30c2c99752e78a564b9a9b3d36509514b263a592c8a6cb19fc33e870ea6c70abc01180ba889b11341c8875b103d4d86115836307214d7e19681cb05c205ec05d535d8a6a19fc254535b8b7a130a9acc1fb055d4d5e020812704fa02222dac5b525014cde0239336a6ab11b438753538a564cb29a8c1f3054d4d3e0f98224a69b1704263534b824202029a4c4a7055d4d1e12b8f9aa68b11a424592fa858b0b14937534389ba15429a0c4dd01dd4cfe2db84c6a67b016c9004849914e212299dc4dd01d6043c0355339804602da99bc2c501454cd63e086caa667242c4355331925e234a997c6810d954cb634084a8a6570c2c994c68125254c9e02d80b4a64b1a041575323818a4c8629b8146a63f00c404a531d8e961d1c2c8531b83e600b298cc3810e1618a298bc0350bc209743238474a62b0c0405b5313806201b242ec90b10b91e663cc87a30e1d4c4612c925ca61f0f2c3c1530d809e4c2e16181f304514c26982809488bb240c46c444d889a11741c8530786aa0d4c0165305a40a1a5a981c2570411496e018826324b54c0618580b69113238c44452ff8322051a97ec289024a021297dc04d09ea120297cc19703320e4297bc23523cd4bd690286949207238c4814599876e04a22cac599093e1652979c4a1094e164a978c1050a054a8e3a3842725451f463a387d0a5df1da439f87db0d5e1eea976c06b1097212c4968832a5d73e1c0aa90daa5d30dec1bb81b4a5cf16d42b348c99192126a972c3af01d12cee3a28b3aa5c7247c41b47658e8a1d9295bc4dd0ac524f695b893ca5c3213447ec92f11f948be3a2922ea54f4a9c1ad52df877648ba96ec157210d0f0e1a4812f07854b6e1a483c2a5b324fc49e52d78e8a0ee43af52d58a52061409a52d3870e1182968d2c5012922d649788b4a59f1ec42b352cda41220fa965c463258f00e496380929677197459d52c9899e1412963c473258b212445388bca5870e2c0d548af915e22c449d4891924e224244fc93f113d3ba60aa8ee8911f08fc315482d905a223c1ad52c18bda1c3a95fc1b106b54af63a286590ebd499621586c8a42b099c1b9921510f1062e0c5837324ca21921adc34706b54aee3a387710f994ae63a3877124221f3295bc93f12414ad6958826890ff245443f52b3915a24964938924a56321fc48a892883634a9449141ad835a0e1c0d852af83924ab642092ab925e21a2417c82f115d3f468568fd102a243fa47ac91511e9245e3a2872d075e1d7a418c831122e1bba954c5cb0c554a9e45592a5926a223a951c77d0fa1225e418889706e521f6493887c91df24fc4774913922a244a21cc8a908714a863a3842b0fa21f4c38382fb07214a7e1a887470efa1c3a94ec40f25371dac1e0c34907814a663b887cea52f19ec949529582da079a949c1f305514a462988146a51f1d2c08084cf0a054a363a2872916694a2e381860ea50f1d14943528986e648544544c058e8a301230bc7490486174c31446118c221bd430b528787721cac3b1528586ee0e1414852839902337c3ef8ce0a50305b427a8564832b065493fc0c5028d49f6024809ca4f71cd43065279901e10843e85277876e0a4a0b4c16924e549d606f9273808a027247cc3b303a604a222dc45b08960e42323c8bb0c8e20a641488f8a4e30b74937c047013d49b6929926b91fe22de48f88b6a4d301140ba809ca4cf0ed43b25265924e226a931c7451675304e024809e96770ee43b248f78c9623f449788f696731bcc38284fa85a30b4404f4295847e18b2147c28f06f20a5259ac3b90ec52cce5998b351672142459d4c0f87761d92602c3bb0ec52cde59b8c0f182614246024b37966e302c2858bfe966f143c28a8bfc96672cc459b850b16652cc628785151661498612385cb0c51497e394875ca4bb00dc159925b812a49661959257908224bc442525585ee1b22929c4630bba00d423a4827812a210c41388b708e949462ee8694a49f2114926c90b11ad492e23185e7007611d2924c03304ba01b2923c67b0951491633a84a8a4870b343505241824203a291fc8bb10eb238c43a523d8a661c3a91dc3c70326051291cc6750d4148de17480aaa46b12dc26252338a6e12a2901c037240602560458094a4630074914522f8e4e1d82055c08d015548b601d82590bc20832915c4b7244d48a615f809ea44f0bd405b522580460074911c287010548860418081243f0edc146521d8766118290dc9351231486636a8694a42f0dcc4469215927e225a909c2790105484625a84c4a3fb10b43b891fca41f20fc906c92d1095482e08f8390a41324b442c520790b624bc42652059206238c4235203841a210c439c91f10e5480625b80b6a3ff128426151fd8e8e163440487d081b7033c06d802ca3f71d2411f8390a3f312f405d51f78e8e1b048fac2470c5d30868fa8cd90c8230828fac6330c6e308a8f9c633193947c611f8628a3df18cc2e385e8a3db040428151eb850a09cc1c851e9872a10ea8f3c5c70c392c9e1ca839f164d) (ReplayFast.packedGroup 6 0x2d40308390a8df133c2815429896250a2a36c26300da4fc4239546b85ea4a5aa34c5270271519e290854ca417049c90554398a4250e2a32c8bd28c721240495461907e024aa2fc5e108e951762eb8474a8b717f4350545981be1202a2bc2e1252d515630286a50e624e1aa29c5fb0d41514601a944f916e505aa26c69511fe22dc23a544b8f8a1642a24c391288f040c083802ca88b4834054485d90ba214405454438f161b8434d544180420202a1fc2bf279d48ce25c9232a87b1204a1dc7350c1d50e62ce854ca86f1e2c3708696a86b00cc12b806ca8674fc423a5431a7a601faa17c2bf013550b615f8c12a857011404d542980a648daa13c4a70d894da60fa9368a84b056c93f542385e60e42a10c4e508ed507e21e88a11155507617a80b8a837148446454198072505e2728472a82b13c438754138f7e0f044a3c8a5128d504624c854ea81f056c97b540d8bee182c387540b823e09c29f9c04b27e5502648686b8a80f48242938135002621baa01c04128055016126806ca80709e403f53dd88924f72a00c03101254e9e09093a6a7ff00e423953fd85ea0d029fdc42905e20e429c7c05301514e2615b931ea6f3046c0918390a6d317c431085d4a6c70c0425e80b8a69b014c035533580a602aa97ec4a105514bde06280eaa5ab14b429785f70e1d4b2e312824aa58f147c44d51f3830a24648f4c00b0151479e33682e90d7509c6138828307212cc6029883f241a02aa4a7c8f111c61e424a6c4bd26c50e8e01883a2927f0d449c7493581164b1a499c08b26f124be2319388925b022c965482788c6209a493c4b52699247e25c933e923b19fc99a491b807e4bf248cc08f25a924563a092f69217146c59849078e82479a30fc7410c3d18763a0861c88e7118c239447788c611da238c46308e111d623184748eab1cf43aa47bd8e7e1ef23dcc73f0f711efe39f87be8f771cfc3dd413b811e04ea099c08f026504e60478138826f023c09b48e78c6a47ca09ac08f026902b604680ac86b30d1c1ac435d868e0d72053c08d014d02be04680ae8153023405448cb880e47a2049c08b0125025e04580968133022c04c48b1897a4da2452c8b111491bbe49386ee90af249c42b48a7924e232a415c8a7105521de453887690bf229c42f4855914e215244dc92f1135005e497801690e324bc438486391ce218a476c91511d923ae49a891883df24d40f748e3926a24ca46ec93511d5228649a88a0818324fc0604881927e2202467c8e3129d2336485894c918f242c4674825923e2092462c91f119921be496886e904324b441048c3925a241a460c92d11b91bbe48d86ee917f2474377449b918a126a44ec8c30935226e460849a9133231c24d486f917e126a1b9c89d06e5215e44d8372904722641b941ef90de07ba060c8570181005e4118016905720ac00b4825904a005a410c821002d4c660218482a5bf1d1496f52ef882e4bba447c749111d4bc626b92f0a5331d1c94c52bd87724af2954c749255149e63a39278981f1d14607525f8e8a497a933c74524cd2cd63a28b34a4c31d2493042958e920a523e6c7470f992c9e1d08b268fab1d1c3ea47cf8e8e1f3a26dc46b09b51d8e3a287628ebf1d143af475d8e8a1d723e9c7470fa51d863a287608c571d2431551f58e9247d2317c7490c5d189e3a48626a3e31d248f846298e9218a2316c7490c59175623685d488ff11a423f448588d21212241c469090547b63a591ec8a031d2c28045038e96140a283c74b0a0d121e2348486861b12f418647018e024c629fcc4b7264d4a5e1639296a51b196494653f789ba1592470c90b11c10a76013829d02954fd615d9292a7e70e44091836301d14fc645a8834a74b0aec1144841812a210449793a4890f013c279860b090d4fbe3db8ce0a78b14bc9e253ed8ea22c129f5c2f3079e4aaa9f4c04126354f9e15d8224a7cb173c01653e3893e159217cc2f907212436471890ca7c317bc2ff870ea62b12f498a53df82da04840f35215824248529eec45927a54f6e0f993d9809608a2413c0390572179c41353d7811a20d4426806b0152043c0bd81e0a7a701749e953d588920bfc1a053d380be0e4290ad3d301d50e8e989806b074648529e9c02100fd4f4601e809ca5f711a497d483d914e20f2044c287010f021c00c8088a79f1a0417b82a8a79b16ec26353cb822e16ac0e7521b86e61bbc90d8898845f09fc1c84227845e0074113430d80c60c3405b53c989a214f29e3c19d07214f16296870ea78700e441353c1875203ba9c5c2890721216e497885a90d74e2c4355359804e03ba955c68326b1234e95588d2a77f19a433385cb0c5d4ef63ab881e890311a424053bb84c601c29dcc835276f24bc42053b5843a0a3a9d9c46b09514ec6234804f0905235e46b890b11714ebe2958564a75b1dec3e852578062098c04a925706614eae1838390a753016c9d3c03f00fd4e9641a806aa7471d2c0308506a71f159c2b287770e624e3a9d0cac315721f8c55f539f8b5a153a9cec30b0d020aa2282c74b0a094e6e0b28566a73321044978835272f045c035539583e60ab2479c92711e5222e453888a923324643775393804608a29b1c30b0d024d8a9c8c469091a4bea9c7c4ef271b4dbc387538b921620e29c4c0390bba209a9c3c469090d4e162d5854ca707)) (q (ReplayFast.packedGroup 6 0x55dab12c4810c292fd65fa9625192a190c64e56258c82191464b4bf597f22fec31f8bf4ac4712d42605621856e1b5434b555faabe2112b0fc4e52271513ea278842ac3b493c2a6561b84ce0bbc440887891070cb44428883276e483404a8001014d58662538143055d585e08380fd010158560a780e8ac2700e4ad1521f8102020c11d921eac234ccc0e4560f896e130ab06c7b70af94c169828098ac17114c19f5609859a581e33d82acac0b235c2a85603824611640f3560189ca57fe23988d70a9957f60c880b4abf700c4029933501524c4c035841501ea0c5411983a2abf30494afbc36101d157d64238853012a000405455f3829657c601382acabdf13942a555ed82aa57ae01c8092abd30314af3c3c9029557963e987cd06ee1bcc3b055e38cba2cd2af0c58724f21c148f64775805a4c1c12083908ee71dcc3ba84a8abbf0eec09455dd882e1eeaaedc019004608b2aecc30f2baf066405c55d5903a206c3938b34ab1700dc2ef958aa787118c9e155d38d024fd2ae8c5bd098d573e3b792daab9b1c742a48790ab971da43dd55c9a1ca1e2c87555c78fbe103421e55c58cea1a8aae1c7710fa155e604681850a5255e405455c18a5612e425455bf806e56f615c8094ab77177c90155b98a4215e2adbc42d0fa956d6158809885a3136ca654047808e0b42979c4a125e6164421687ceab6719d434f554baa9649fa43dc26710f617a2ad8c4a70d4156be0af85310ac921ee46e887aab5b129c2b255ab8eaa4acc21d55a9808a05d4051541589f25052ad3c53702c249faad2c0312b47055c04955a18f0a159aa25c4b928955116a228832ab3f0554293854cab3b126cacdd24d0a9506560ad8194ab331d1433054c98d4e1a843b994c8ab2f09ec1698342ab2b20944215541a8721484aa055938f4a16fc2b384a70d3d564617080b8ab1f117c1a1487790ee2412ac6c0312b171a549028094a6c7149c44d419b83364d8aac4d4d90e1d561e0dd832cab0b0cac0569583a41a220a91fd23f08e956060108084aaff14dc0d9557d806a505aabdc8b508e555e642a88c8a96b1a04a5a557781860e42a04d409113155d6006806caae71394aab522d807648b2ab8d23f041955be01a956d89ca4e14ab5c8d708e555a6126833caacf20f403641a7834e02d2ab2c023055154e629a9538aac714d42999542aac300ec2f38476a67700d499d8472aabf49349c2555da70a234446a9209116e04d40028472aab70e2c0d95505822e5412a72c48d29c9556617480acaaaf555c2395237896248daaabc8d728cd55563c585ad0aa5554e1cd8754a45b517c91f922caaa32304468554f8ace159439887730e1d55362b2877d89ba11ca213c77d084e1f3aaa5c42502955526471878e85b30b6404f5289a51210eaaa3c86b0391551629d85392a8717cc302870eaa83493424d553f909a23f490c553da8ce53fca9dc85511b554e634284a8aa6f05f49c7550580a65412a9ac527270b13949c255338bce4862a98c849013154be1c88125275154b60848506a43319b490c552b80b6489a9c5c275271554a6397860eaa4f14ac9235525895a21ba17cc0b505f202daa91d4cd0131548627794caa94f07cca5353ab86064eaaa8fc50d039154760d381a907210be621482f889af135c28254678b42519aa8dc165018a052aa8cc52b0ac5500641a93b7280113fe27f84daaa2f043c0e45515817a04d2a89c377035d54460bf85290269543e030806307214f1e0d093c6aa1b532c25448598a4e05f409a88590391542e029939890bb149c0be885d0269542609293d2aa0f008c115550583021694a7f950383924ccc428550190664834a7f52f782ca4bdaa7fc4af030202a2a7ec0a9241e024a9d2c1f327491eae3d584f70ad148ce33a9232a9f70eb409454f9822e4d32a7bc0390bba53d6a668092a9e71a0491954f185520ab411d8423062153be2cf854aa9db212c03654eb85660252a74c7a5245d539e0fd85d4a9571cb4a5554e58bf64c62a71c03f010153861d8828ca9bf0bc415454dd89ca24d2a6dc4af030a02b2a6cc0e90e7203aa993c19b09764c9aa6bc05b260312f498054d58b7e159aa69c33703bd534601c82b32989533e04a94cda58a11d2a65c679299319dc38754c78ea24fbaa62d2d128bd500e0909402a8bb22d4a2e54c383f6184aa60c7a50d4552fe3c2854aa97b20a432554bb90922322a5cd3c50e1e19e425454b7870e4a62a5ac30b055d237e44d88dea96711a425443d18a760f440a554b185821a82a57c04d090552b6a14884b00d1523e257948ea9570ebc3b054a9818e136aa2bd45701550d5e01882b304ae4c7c423884310ea4b8c45b931300e211cc006810f09ba03ce104835701db03cc00d80eca94f0b1c11454a58566095ca51d31f27724c4aa50c67b05820aa2a4fc00d240552761588094a93700c412e945f27e24c4aa4cc5f30c0a11e49e285690d3b1a7425454978a721c3aa4ac30b252d524e47888dd0bd14ece3d5879b278a4ecc387549183225092a47c1850151523633d82c128a5522e33d86a0a91318249bb5487a76e0262a42c27100fd520e3d2869e98270b64609548180a601b2a3fc7850d3d51f60278609270d51ee40f881d28f31dc43ea5477884e1df43ea52c18bf24b02a3ac6d924b551ce2f488ed117d0dce47a8372a8e3) (q (ReplayFast.packedGroup 6 0x5e7e290854ea8b70b4c33d945aaf3b0adc497535588d64d52b7bd6f7108554060299501272d559e131956724a55e6e28d8a16af331cac3ae5797851e29cabcac069001a0832bc9c48924215e46234932ca6cf11a4276855526cd5e3e244978eaad30b84ab4578f8c064ec2bc6c6c90d8e10b433f858d0fa15e2e2eb847e832b14dc0ca5789891217ec24157878a421542bc2c67b055155c6ab88474af0703140a65781806253e2bbfc4af0151559eab388bcaefb12cc263577b89124beabbcc4cf0a015dde0ea8080aa4b1484a9257758cda1b4434a577389164842bb8c04d090152be24494aeaedf0acc04c56f589665bd2badc05b27f25ccc99e46cd88261dbc1e089470f751b1e36684a10d8d06c6bad81b12aa55db606281448d87056c08d818f2ddd1afe35f86c30951574e17b95d2aed71dac3c857698e361dac483c68b0f1d1c8e391835a846f08dc3568906aecf0e943aa5765913e4a6abb1c89f11195d862b083f8ab570e7432287190ff656aaaf1c72b2bc55d7e38986450ea95d7638f835aaeb71c641ae481390260ed4917575981fa06aababc7270eb95d5696c95caaea707741a1575188561f4aba7c7df0f7b1da43de574d91c6248aadec0392b7a4b14ab0574b8856570ab62c5272d8a4b3404b57498f52159aba3c76f0f7950060188053280201b2ba2c72d2e8d04d6ba28134ae8f0ebc3b15745892602a2ba1c2e106815d063d386a2ae7f4b8c034573d85ae1a8ab9dc7b10d454b3e0b892ceae7322dc44e573788d659c24b3c96700595cd6403922eae6710a404080832c2e049411d8390ae63129cb84572f8e563012b96cad12e57303c9318086ae53215447257279676303c03f5583815a560c196572582ae025ab91c04106be09f4112572186560e74196571f82f24cdab8ec03729d5579e29895e6addb1ea422b81712dd95c6e0bb8566ae331ebc3875717830a5922a76d4ed28515bfe29584b32dfd5c560a88092ae2714c40b3927eae230e449d583c5054d5c3e12b82b306615c361e48144ae170d6c392871f0aa15c260b195e880af015402b570786ca012c9a7570580aa01a2b81c15121315c061af827f04495bfe2d88596a4e7058493956fda8520ba4b7d56e3adc64c92b32c4af2cc95beeac1832aadf305cc93956f7a5c64e02b7ac5b9098520b6411872310591b3e34086ceade7129401656f180a6043c0bd9445a88a01aa97ec121010d0b5616a92fcaddf0314a1285392522536427d80eaaddb0d9420156eb8f6e2b529c9c01927255ba615f96daadcf01049d25229807a48a2b72c5cb0c4d328e3db875119455b8e95186ceadc35ad41e480c5094e052ab6fc52702fa04dab6ec03d013d5b6e022809eadb3496404b529588a64a52b6bc19303bd5b560be81cb10d2219c42d920d015a029c24996d3801604d2b68c0c9031e051ab67c36504495b361619292ad97058c41b56c982d6115c20156c784da07c411256c582aa04d2b61c27906855b0616d867b2d3d5afe30385f50e1d5af625d80b4ad7708d4b5cc5c70c3d5ade0c09648ad6b0f2415556b38c0e17d49e256b1858e4e52b57c66d0ce651cab56c6752b824eb425456ab8bfa0b7491c52fd85ea027c00c801d25fa02dab54c2df01415a9e293815302695a9601e96a38592027aac8c17b2b215a86029949aad3f07cc1e482acad3b16c4261569b856e0252b4cc437039d5a5e0a793f6ad2b11cc46b854aad27133c0848502ad23055cb47c54f28c7518c46d568d819a136ab45c5b709815876b0e8098ad130554499568791aa5a1645b8470ad074b340495681889e09dc1a1567f82ae59f6b0e80968f731da43dc405780ae225ab3dc027003a03ba9acc04b26b208b2b3cc1f3045959de01a94f8839f16bc0e75675840a4342b39c1512bd559c60808504acdf0e1c1bb8128acdb2374491484180a62102b35c04b01de59a6013822aaa0f541c03f566780864e1a039c073108559960c2938eacc7093403856618f621ebc306565f82ee03b2b2ec55d0e621ecab2dc58d085a1f4ab2cd659202e407c2ee9020acb359642f085e720b9596681e85df2075038e07180d30059595e2818b32993750345fdc04f270d2fde64d8bfb0c722fdab24c053288a01b29dec351069e59223d0c7a1277959560b883feaca7098c59b484180622102b28c0fd0369593e8238185214503ee07f80fb0059593601c8094a5db014c97680aa86130c141848390ac971ea42b5564982e2115c3d483fcac8f05b42b553e989464fa28f9d209241a12bc8f956458bae53d2a43c5ed27892466a6d8919109a0014a43564380a63b22a7ac03929e95906082802cac7f18f4568563d86a607ec9e2531788c64c5a7d0ca89150e143c5474c919f42179c7f04c8d80a6029a644c429084a4c92597c72b0ec52cae3b495cb0f22238c4a04b2996523224595850f165d3226289851119212ca66448b290a363232aa9c7192aa558ee4928910ac7318f45d55637913e24c264dc6450c76326ab1ac03925a211cab19c4a7093e58c63a487470d8958be0298f24ac5b012c074562b818603a2a36c03528d958a68178f69125e409a660c4a319570e0c0329306994f17742ef8e0a9233536c903891896672ccc4858ca5994a14442868caa994b329c28b8cc09217146448585131949589e32792a8aaef012c07680eb069e) (ReplayFast.packedGroup 6 0x33a6c0a813296cb0d241a382b3301e29f41ee8a7e868b0d14675981102ba064406280b524760064011806330164de422881de826712dcbf88b650bae36b46ec813329e9339e0bb85688267175c3d88db91b7a04cc2fa8607068a339c0a88ce9278a5ac492383cb08d65afa673c5f50c0e0d1467393c52d62491c1e5846b2fc504ce01c8dd11b5e0544099809302fe210c71088b70b6214ac95b84769bb3175c6ec98031b7b14c4b844dad96ca175c7238dbd1b59391e723834902c60f245154e4796ca175c01c97f11c8e36e4c0b8843116e11dc26e8ea1303637b2723cdd91c8e60440ab961302c6211441b924d2f5a392a5b2d41716ca5f84bfad8192faa59e46d757e196ca605c422924d2fc25fd4c0dc1572d823742c0cd6791c315fd6b608dd102c620dcbfa8e20985703140b18c2aafc35b0470c4ea1829e055c70c80c51857012c1b280f096cb60641a4834705665c74bf0884710ea4c0cc078ea13036055c5b283e307ea30aa5b2c349068e2d941ee8b66b03737d4bff8cfc9d433a84bff8d1ab0335fc46ec94172fe2391cc08961302ae058c41b88451c964934bfac5210b42153c3c286a6a92f14eca4b4dc59b8a5f54bfa4dc59b5e17f46e25803b00636cac0bd6c11c32584c6e8581582ba06445c0c67b1701604e0138144b02336ccbea8e46b01f19ec352567980960d94b3c57f1afe2067c6c0580d8ea21472b41d2110cb648e2099c34d069200e40a896830265602e1c8947100c2030c24e802cb0131bcc3818612a8e34be4a38413d87f604f420155998e925662c03c33d067e60161d882909b7b36f4a7a580382a253d26d6cdad2faa37b26dec15702a236f2107c34b068e083ac00c821106548fe33d82ad2d62530a107d23f041d5ffe25b97fd891e1312bfdc11d27515fe636b97f78f6e2c22a95c4b72a555fd670c85fd1d415fce0ab94f4afe319ec17a86a305560f6419f5571807655c2b77c15b2ddd55e6257957890bb054c42e485982a62162a03c08f280d56ae19395aaad8b0554b6256b7895e5adaac5c2b92b155fbe01a9396a3cf1b548f35223891e488a981c033260506c61cd81b0adbf054cb6f575f8fda5d7a485c10f121557e601f95f899830e04660545f8076517abf6c03328bd03061a680c083df0d2c0f757bb858e5eeabf5c48f24495efe16597be846f18cc11b56c780825b1aba7c40d2e9d5d1e2099746ad7718dcb5d57e989665a2ab4fc2c32d3d577e08095deab9f104cae755d9897a576248ac63712295ac633d96b0a9cf1a0ca7357e782024b229b4c67d26d14bc63a592f0a57b1ca495e57e589421a8abf1c3451b5e339cb5f57e18bc236e2903d207027536e601c8db8833f0b2c33d973b033d5f7e5868ac30fe22c3abeec4530685067e0cf8e7aafb703f40d957bd89665ef2becc53102be159abebc7850ad15f3e21b832caf9b107418854eb87521182a0bc67b1d2f1ec43524e418daa1ae26dcd4eb0566211c43a97cc99db19ec35146c3909257aa0cfd419116648241e38db9282e00fca0c88bd109257ac0a79613116648241e3920d033e3a5c258846f19da0ba4056817b0d860484b774ced818a505c01f9419117a2124af5814f2c26118c01c808d069a0d2c459882100a20d146f28e4119da0484229923b290a063c0ef555f8502021aa6ec5210af550860ab8e83aabe584a5c0c3c92be2051248dc0c52476114c0ad970907920af4253976d055a0fe4155818f004600741b087748d875c346d646258b3e58321e3c1552f9d067e04697d50d86505c1e394dd033e4b14af543c7891e3a220cfd7d5096a00e423194dd2b2a57ac0288845249a3a246dc934b123637943128ced02c6067c1e3462584ea189433185d72841067e062803f023a3a0c075810d09ba067c5c043c782c60d141e383910cfa18849324e83818a040408480eb24fe137429b8b81a8ce3a0a1e3c0c5007e0d141a483472bf20e441e3814b170214ec29c83690e1d53760a78157068a33b46dc8de5269600fc062923b2bf24f4aa0bc0391a26118c046834d0696014ca0b46c388c6537401c8463011a0d341a586c300a2505e41088b3282d4cee39b860c8d87055c0a797d50d864ceaa4dc2f7067d4cee01c8463011a0d341a58d131b72014ca4d80c51042384441988b300964cea361c46f068a00fc6768db91bca0314090923b00fe1b0c074827106ca3904a688e10afab0554af692cd2f9d5b5e01f934b0242056ca0593dd2dad5f4e17b96b4afa300fc090940eaf9f0d341a49468ab2b0d341a580392b2a57aa932d2650d895d4e2478089050e5d4c26455e9abd203aca6c853909f547c62e5865123e15c36062970cad9f012cb6757cd86960d1c01b8210ad2f4ffcb4b95eaaf97012405157c989164c62981c34b068e4c0abe3c81125bd5f1636f8694aa670ad4a9957c38a62059c2b4523b82ba48eaa05d7c30102502c04157c380be01749058271010d5f0615e83c505e60a9abdfc67b078a0aaa49fc4b30b6224fa9a5c03f26955ef62dc84c6a427010490957bb80820a040f985fd04514976174925caf731d84bdbc6f50e525ed63178662af670eec3b05215807e4852bd8c2cd2db95ebe454843caf5b1394a1c57abac6a5ea645988bd241a20f4afd57a780a64f5abd2c0d10059155e2ab84a8a8a3514442157a389ba58d2bd0c05329fd)))) (q (q (ReplayFast.packedGroup 6 0xe4c6385dd08ea22f44248099029e63940f381e3024e01dc03e807b260e4fec1a058c7b18e00e4c758094b1db1d143a3881cb1d7210c45b924b225d63a604c920f015d634e37e860cb18f117cc6941e583ca0ac41a1833f049a0b84c6343a38962014c41f8843241a4b8c05480ab074601aac72d8e503cd631e02994012626053c41981e3241a631a0f2c039263e014c41f8843241a4b8c035806d021e09340f258e785ee6332c72c0fd03c5638e33686d10c961a4c3a68785103d6386c3a846f31bf1244c6b58dd859e4d62c3ad875317f123cc6b481b8f6a206ac3ad8bf30ea6362c6dc08b117622cc45e890310de212434c8541013163664138f14b1af170426458d584f64f0c2eb93d983e60aec9ec58bf84f662fac69c2bb2d856346c64872f0cd15ea6bd48472b19f0554a0058cd857a0cfac53c8b5314d632e2729634b19319a433385cb0c2907960f28341082b05ec1708c8c874703d420a82eb074563069db88b52d2d5d0e0298835109a4c4c99a824d2e8561d6c6085c10992117cc6482b106861974c3a58c9b1824f34259849f124e170426498b902da1e5c22f81e303ce1594adb881d0cba0d041a180d308520a640a59650b183249c2e084c908be6304158833f0686197440e881f08561dc4bbe87d4b183170422f8039012a630441f884300a64834971931300d60934087834103ca0b84c63c17b014d630622f98c1249655f480d827b317963161228774b187127426358c18072022c23188b3117a212404c9043209605543368ff52a4a065482258bf88be62f615d8342b177055c9cf580b82a205fcc05539f8f164e7ac5cc0390ac6159c26e814f1c951ad639f87410d694e6e298939ab16f00fcbad57e386ca5f8ac5ac48f237d62ce2dd84c0aa3316c4a8c58b182a25912c57c0990bae5332079c00d01e501ce12b80732e395d3eb5d974f0d6d547e284951eb15b05440e4579f8b425e7ac55c0c301e162a6b579888b14f11d4c52c5d72cf1628e6de907eac9705dcb2558a18cda1b44928585d81866172c4fc46d03ea00b2be7c6e12f9d6276123862c927b24f43dd5259a4b25a6ac4dd32b1e2162660a894f6b12f0acc89856af8ce25abac4ac6850551624e0c89884aacb0ac4980830b0d025592c48c3a90721623e2eb93c2b11b22ccabe588baafa235cbd65889895a33aac43c0c709f56216b4f83c902ba129c0a458838d821982a04c66d2811620605a802101d20ea40ef587f86c603b23ccc79907f961f63a587470b2961ee00c9300b0f34e2c9058086b0ef100c14c83fcb0eb1ea440f587388ea49ac34c5871818600b2c37c66d2a4961b60bd9712b0d70f2c3875869877e04e2abac0272c5955c601a924b0bce0ad412b88bd2ae220f4aba58678a4e55bac32c24d303d221e9998886b0c72af4584986188421f4ac2bc6e10b5a615ac2fc17f0a5215f2c2ec0c5035d616e45a957cb0b355f48955857886e1e2c4025855917a20f49c045d583ea1752c29c24d270161463368696b09f08ac01380f0b09b03c4013822ca92713947a7461d8b8e524c30e584b894202dac24c8b508ea611e2eb9816b08b0444411435f83e60b0c1af822cae635cc4b4f5843897a1d1c3a486cf86161b3ac1cc66d0daa60e2c12c1253049610600292092d4d60fe4bc89ed0a26272ac1ec8bb12061a6ac1dc5e70bba433a064c0c9005960e601d85e7056a5132c1bc34f06a608aac1ac355069e03bac19c0052d4d60c601f811d018603aac17c385035d60b6061962c84db09f41368390b05713dc387582982c6052ac13c0fd072160961b1962cb03f07ccc0f5823884a0ff2c10c02d01864eaa0a0c11d01860432059c0b7093a128425d802d055e02cc0818140b03f0b0cb67581d82ee1592c0dc2c326556066336944caabb139429381532ab9605e1619678b02b0d94b2f58118f8a22c2c07c527301d5fd637084372fea510abcac87525c65e52c07c1530a994a4607e80c9252147e618781a923f1602e21b85a70395600e0f99802845f09bc117580387920b0c153457b82fe14a42bd57f5866223f444257f19142208a641c7b719055f8e06281632c5933ae0478ceaaf0714dcbc157e18c021c3abeac425035d598e2f382b50d29546eaa784a8828310940a081aea96310dc19854958a62546aa33c05b00824c1aa02c051280a4e4a0d3c061034d4ea629381550a9d4d661b2816b258b114c20152b7894e1a8a17cc06305f13aae17e80b89d43133c27d4e4b81324b142394e478a4e148477a4dd988b20a141a14dcf82424ea26e2c2d7282d36e633d94b09b670b5cb9d4dad82ae519a675c52910dd33a61b29359044e043cb314b658a5205fc09b4aa5869e0d442004aa386aa0d440a54aa1820603f4b16434da1960554834434b8cf61a7a099c2cb0265067e26e967c8267067c0998d80868b4934bd64133826612dcbf8834d06920d2c01c846301160d142de87b102e215ac2b384dd09a2129c28f85310a5e11ccb1a86a5116648244108051016a05ec09d8db305665f8a1a2cb650bae53d45b297f1096e04cc1a285d71b7233a467586071b8a18c433d8347029e0d94a4a8aa10f4e2a7c3718dac95430d1cb648dad0802100c551895b08361144254875f0f022a843e787d915492d96bf884b702660d145b28ce92fe936b675597d51b9d33ae70c97d51b5d) (q (ReplayFast.packedGroup 6 0x1154ae092a305556246906866d096202a4098886eb06f209c0f2803905c260dc7f781b980a64d340dc80a69fdf209c7f7583785c2400499a82f70962434a9c9c49109894d860259837004601849b04dd3889e0d02646d8911ba600e4646809510864b8c9e185d7272601449155393a62609349c95891991a374cc4898a50072025442192e32786175c0259381049a4e92c52c039104e07941898df91bea4034c5e95d3221962466e98c8d31a947ae3458ad29ba7209c8978039191a025442192e32c6a13749e185d7104e07948f584b705ea480405c8021003201440318061262601ac126810f0682107cbf78dd2b05b0d3cc484dd3ab32374c9e08390a3d700e4646809510864b8c41391eb2cee6472b83d2e32fdd5a5e17b9324a3d707948644c8da3d63232acac03927b20d94b6785d7004e11d4b1688bd021e20f49a651eb85621a1c8f5959505ea07cc1538351315556561589595314a53d2b0dd865280156568f5982d056205440ab92c700a600e4b83824d00da629c41a52c79ff236f482751eb856247aa49fc531127d47ae13d9706991b0ac441381e5191a0bd490080210032008c03082a7225e0cf419f828502526452646d91d062660b48f580530562209c01c92c72802024c41f8843241a482497194ff269a0454249907732225c2417b85372285124ea9b817d092604dc6468233081e586a963c15102ae41dcc888dbd05ee44f28f5c8270cda47ac3368053104e00e404584632b2a024ca7a868d323d47ae258808b08c605440ab96971c32387483c91eb258e5c22b4bc4b1007236f46d78db1074600e404584631b5e36c48f588b51136147cb4b85b120f6060408b8e2cb23b209c80c591ba732024a7f7c15102ae3fbc6de901ab05b0ac40f28687323a6484c168df7323560b613d982cb2436474158882703ca00e4c908df91bea4034ae9910d0962629c8f559218d2e6472c8fc847121a0e8c25886b4b23b079441390c899d30b3c674591b85ea62ae9fa8683315564663e2932f85ee4cbac8bc04b06ca4f64b67802703ea49ec07858ab83e611bc025981706ca607c2eb927b0c1a09ac13b94f50de25c440a798aab22b0f4c1eb80e8b2270f343875911ae12129cb5a590f822e16bc0a8990d8392612e9568092a7270aec17a93f52726612ac85c8112955642622a833ab20f1f640d858cd8f6a4e843f287eb15e907960f284533199640e37886fd0e8a185432f547ba8f6575459a86f30fa9640633685dd0da25132c46d525311963f622f833eb1f3124490841e585ea0792c75c2f52402008cc39c2bd055161662f385dd225d60f63c298b8b05b0bd419e514b8bce61ca6e6c5e70bba452a6e5cdcb1b9a0e42c0cc4af10dd5ea63c598eaadcf212498f567985ee63f2b2cc2bd279d587e30a8664abf7008c00e80808937126c9268550a9771c143d9544584f25b9a9fdd83d08e94b9e22985bd03c60ffc9cd84250b7a63940f192e703691a2613582f10671079634481e5311e0b3cb3c51518f0a44e20f2d3fb03ca1a2422982b102d60d941fc8351258a1ddc343846f30ea0cfc1358423302e1cbc30687b30dfa16f49bc9294a29319b43698692a27316f42b3507d8cda1b44349501f9b26365c0f9981f02d60d94be0827704d63c6e9bc982d07211056029934d2626043c12681df082a0ce2716c05328891a269fd81e50d12407a715c7470d8d1a2634493c30d12179c2ee963509ba638cb0f46898d12114c15c82b10d0e11bc3088acb157638ac1a1833f16762bf43fd914b05ee1b448a84e2b8d0e11bc3088afa9c531ff457e468982d6114c15c82b10bba1a24716891b20fa38a4258949b229138a615c808b08c638a489c95ed0a4e52ea714c2b91c5238ac01c808b08c616f4afd93df09ba5ea478d491bae12128c48d55fb8b7a15949ef851f1e36226cbd3501f83ca1a1c237965927861a1c23781e52cb218449fd901eaaf712d4ae8501f8572407c81286dd15f555d61b29574a7af009c00e80f0a3d720d442695fa8d2f09ecc0f41e5b0321a5c15882b92ea663cc229833f068609340f291eb00a64c4c41a88b530b147ae22980390116118c78b990131ce11cc78f88b30cda5ef4a928f1883cb114c2de817103ca63940f18d071a0610a48f54e39aaf64f5a71bc34f06a20fe234bd8190c624fec189803931e61a5cc7c98f1104e3c8471c8e37317a4542c7cc697096a574441398cb227d1a5ec8198f131f2114c4138696ae8712642a546978072641c369866d09625d0c78b99010f1611cc9358696ae874c7c9db9742b20f632c89e5905893e1312c81c82731fe12d4ae88039320622e445e924d10924c7c04c8f17320205543c585a90a963bac29081951e31640e01c847330b264062728f16b1ff123c90858c98df21d84c6458fd857a0ce2c7dc48f25f963e6bd198e2aaeb55d4b6758f785760ab2a27d44f01316066c79981905724062c0cd8f327f600e4c7a904d2032179cc0c904ab1eb114cc7358f384f661d2c78c48f31df048404458eb8da66142c71c5bd2ba205b49f158e18bce60663699818b18f4c7c9dc934cb17b0e8c98f587588a662f2a67c5d7299d4feec70987508be00e42e098d727f60ac415c96c306860cfc126807d03ce053cc6385dd08ea22ec481882931c60bdc89958c7807263ac04953fb88be1704c7698d73186) (ReplayFast.packedGroup 6 0x814867420381820ac401c8203049a0d1478588619bb252021e8c4750bae36e21a2c12d007236e42eb8475117a20f4c688f42825b114c19f823b250a0a441bd837d076e04b2101c2b108de5f7433d8db91b661a8c39790ff247e05541e4906e83ff0ac480684532fba0cfc11d901f08a6365c6c9928505224de41bd812d83be079c48d85b90369005e06082b1191a11bc7ae905d002e5004a7a824d040a645c8a34017991a442c01c808b025a0934a408835116a11d4239957d0bae13748e696792af6451c8f082030962005a096c2b12fb903060ff991503fe51740ff98af01820d1413d824d056200e433d8db9311e1a8c2eb85ed0bf2194432c865b0f3a1e9c23a88bd107a04b4a4084532dea5a0c5688acf159a4ae45598ad50ff61aac7b3434585625f740ff9921315e030401c867b1b721a8c2eb85ed0bf21e7423a88bd107a04b4b8483c932222e0429c8537055a0bcc0d98353071e1c3a096c03901160d34096827382aa41aa096c67b05623c1c6f98def20da4d343879355025a043c255985309a212a20ffc0c1191a07fc0a7816b1e1a5004a7a824d0bae08149ec90d083ff0304646803903fe0f44139824d28023c347a784e508e65ef445c83451ead0f460ff80c1056232346fe824d04f62184062970932220f241e8849f094e14e419b82ad07fe0fe42638e3703f60da438787b30b8237fa430cc8d10c241c6880815520e121861588c8d0072114ca4d96751df242bc4309480aceb00e404581551e9e44ec8e984b1025937f60ff82b1191a5f748808dfd1bfe055483897092b1364441e480c5094e14e429d853705e65db415681b3003a20ae0fd80fd2b1109ce1588c8d2fba3c34aca94012cea53d20ffcc8d1b7a0ac487b84530b7a574419f81e3252a12cc1799650825b014c231827308ea22cc45e920d107a02a4a40812d03fe20aa139c20504066002060cc8d04e60304c8ac14f28b9622ec45970881830304646827328bb59146dc40c1991a09ccc57945d0182623eb848db9093e196c26240c1818a62bc15897dd1ae235bc060988b87a264546dc545da08605547fa4dd9906a51746dc42738562366c8078ee31b3e05ac2298dd906860cfc13982f307225ef4c7290570b7a623cc459050b25705f4b535929818a11d423985d709ba56c4353814b324f0f7407855ed807e05440ab90af1d4a3a9c062970932220f241e895f9094e14e417982f1055a0e440fd811d2b115456293815508c657b449a883f09ba4824a8a80eab24b14dcb845923823a50c26c4c2b11b1164862fe93d89b13053c33d8db31b1104f6bf197130f6223e409e52c782a2055c963591f907a4e5a7fbc15102ae3be46de8f4e9b1305440ab8ff71b163624c8ed709018a0f44ad899158a724b02c6ac15102ae3fec6de9050b1a300e4aca824d290162f637f84fab15f19ec6d94ee99dd23c1a7f6cd3512363be2430d85b1069030680481552e123fb200bc46300a603040368835116a005c26684728183014c0368835002e5924c0080f702b2030443058ab8f6e309ac29c67b01da0f74156802730a5623e6cf9051123605547fd560d896214a40c2960cb003014cb24806d025a6002c29c01d01d5542601f80832a12021a8f5d4ab0ec21ca411542fb85f6614a834c2cf007211bcc8b93d9029e62ba646d1eb191a41a4c479444b14b058c93f51eba3d641a44978827225d47ae64690690d0e11bc24782870992021cc5291eaa79f017c14398a7057a4f3cbe08343277e4f4c22a86f90ec1629e3a487450ccd47ae9e191eb159d62461a78353044941a6646983720d262442ee803908ea22f442482b929ee584c0a890771b7a44aa125c03f067201fc092811d00ee0e440fb82f1279e0aa412586830c4d0ce61798443067149563409254b14b5f1cc685891991a60dc64682b908de44bc1588687091e0a1c1a1844f08aa6244567868f15a5624691798d0b0a70bfc1c8583784f2607ac02c3d905555b865508128abcf11d423985d72dc13bfe0b395e6991b60dcc0280391dfe177423a88bd10923234b098f3eb06f601477f94f702a232346de8ef0b00b07946468f04adc31374b3cc04b059e0d940bb984c9dff3bfc6468f429dff1a5c77f5405857a644277fd405191a00e477f8099108622dc9258f149dff32340f288271dfd50166468fef85723c5277fceff02a2055c7758dbd1e2d3236343803908de32343189253117a20f47f784b72cf224bc15882f50172480400c802300a2018c03094052626093419c8225083e60b439b98d2acf332347f78631125e0ac417a9201067e0cf40319804a0d3079415c90c89fdf494c45e883d116618c4343846f29ee24bc0a782b11fde59e483485dd24a622cc45e883d29ee24bc1588fef1176240c0f284632dc2494c45e883d00a64c4c126892f056253dc0a786310d0e11bcc8b56e1829e574c9fa9803202219ac2538fed20fa0554c4487852012402c2d88566a0d3494c45988bd107a53dc49782b11fde053c34390690c6211bcb3cd853322d41a62ee9253116622f441e94f7125e0ac47f7814f1176240c0f2846f0c621a1c834805326260934c8b50698c621a1cc8b83652ba60cdc80884030f0a41f27f7c827241a0794231983720d259dc7f75069829e40040299313049a5b840459069069a624486984b5279e59e4340932f0056))) (q (ReplayFast.packedGroup 6 0x69a973cd431a820e42963c2f529414ae6020989099b31d4436b8cd8a47f22dc23b51e98a4213940aa95fe9567055c559514d82ae0d328a3c1512161433e2af80eea15b5feca974f67807222d47b38474a0db03f40d750698c261cdc39a967a9fef1ec49cd479f8f3e5c62774c7450e921bc437e961e9bfb05ac1b283f897f313bc06380ea926b0d9449a4bf79dd2055c0a88ef295772fdc64e8c990c7a2fe249ac04b1fed04f639a84fb0e12184a08ac115002e18c455d9069027a2aec16780170c6224d409e8abb002e0b3c6fe506984f241a255dc115002e00e4a628aba9fdb55fc0a54e3787e203ba674c5a93019105613b826b0721045620a80170c6233a408a82b108de053c8364e2982fa47a4b534ce9802e18c4158813d082a38a449acc8d0072118c71b8fed29ea024c49a85d7108613749718ce929253fb61b2804b191a00e40a78fed31a220d445a8ff788ea11cc2eb84dd30993fb678681571e9d38de1b28c8d007211bc0bb95e7322e22f41268277109220f4a4080931e1a054477c97132dc25f8a714c017056204f420a8dfd8c6211bc0b5845326b20d9483699171c6e0fe413587771bfa012c2378fed004e031c116872f0c1a1ecc27d86fd0b8263f471480ec9fdb03a4078873109f61ecc37f85c131fa38a69bc842903c537f60b5845306ca0fe471b8c8d0072579c45e883d31a234d42de81e3252a10949bc4415991a005c09e84151bfa2aeca2f85e1117a53d44248fed1c52584c87b4feda1ee05446de90a49c53053c15895ed220137f66fe96a10bc23c347fb94f49bfb00e478e90d100a6646c0ab8151314644ea55dcc8d226110561588017191a118c0b58453082a00fc09081df02f62aec6fe951529ea24d42f084dd2fa241fa6fecc8d05622aec0aa8e951236429255dc1211b8a18c423786110b7a5f742e0913b24c647542f0875115f91056229816b027a0ac400b8c8d00722aeca7a80930bc220fc4218f1d241a4b8c20a4abb827a005c6468abb02aa3fb40aa8c8d2d4238d448d907e957704f400b8c8d15763d3cb50913a9577114c0b580170c6211bc308813d056232348568f1d0bc216f4c6f92e715e22aec7b28dfd1c5142b664680392d42114cabd85bd229a4a540f184b12de141b613c9916a03f21843504f678bae1a9a066c0cd02953c6e3ba8245072106e635392b70372159a77bc53102e20f24b2a814b0f3e1ebc01380cd26d60ab2430c67b10c138ce0aa91f29bfb4b7c40981e69bb316f433bc4910991005e00b86769b8b05ac22981e69b2716c4bbe43d19b06361c38740178072005c04a8843116e0f426c4c4a70ad119de00b8677191a46f4143803f091e488c043805f024a34b4c658c8d235d34b626498a70b764844bdc93be8cef005c09e8677191a3d1233bcc8d0072631c98f88432c6a22dc33b811721ed19de26e8c8d31c6113eabe91ae840707dc157413d991a412208ad645288903062578e2c802f005c2378115027a517415880c1029e05440ab98370ced030601f80c0827b0454158813c8373053cb22413d88de04f464691bc827b0a1c24797eb0686629cb678443089e1154c649508822b005c08a81b904065174158803908de053c0a881570cee012c1b28d2d117a20f4c688ef7027a3d32696c4753252175c6e290ac8cef0ac433b90ad0cf636e4430c3c90d461eb491f46778f6237146d992b70cee1eac30942038372045400b92c728b906e608a8017191a00e47ae905d03720934b5b94812802476441a814f02a2055c45a90b9239a11cc29885b127ed06e664681b9280253d410285d727b2451a0dccc8d02a2055c85c8dbd2399045600b81b9049a04546c48d930072218208acc8d1e8a005c0dc824d04f6080c64694011a5a0452101cc8d00723b8cc6a96f7012506e600b82031b1206e46c9d45d029e05440ab98af1de6348468e80c5311506e600b945d00720ac433d8db90d46175c23a88b3117a483441e81b905c2601419d4d899b125172101c017056232341018d9300960d94c4896cf27b2009c2e785d70c0253d40a7815102ae56540788ef91e9e34d427799132929364e6468f45191a005c1018d2d022a53d4a008205226104560db82b1191a0c4c0a7815102ae42bc7528ea72b120452696c053007205dc6de8d2d02a2646a696c053272e20d441988b5241a11cca7f84dd216a124e2d893ae822b3d3c01c97091a5a20fc421920d24124b8c45b9481269a11d408a82051c6638bc89d907f0746055c2494d2d8072584c0498ab382a242ba1a2c1571265080e64680391dc66354a7a80930bae210c9ec92e3204208149c041ff818a04b60ad80e8802f32342378017025a07fc13c834502d6080a1a2c1ff050609e4096803f056237dc6fd910b0cf636e435198090e5e184c91f935503f60f149e9987104e1080e158846f0242114c0f385b90b7a080c125c67b1b721a8c3978613247e1c241ee84fb01d9080e64680391d6e47648e684e508e6246c45c90b9249a0554bd641ff85625f7409682b11bee37ec1a18443089e4f4c1259508825b00fc15880c1850e123cbf592230686113c9e740178182005c0a7816b1e164034a0094f5049a175c10293d9219d005e06082b1002e07fc1018345049a50047858d311a5a114c096833f06ca09dc13583f908463c6a1a2c2b12fba3c2caca940129ea) (q (ReplayFast.packedGroup 6 0x478e3b5878f2c6e4b6a6e6d1e31b9a468a930c6c124c167361a783ab072151e620f81d7036511062159478887f104494d436d88820db421f59cb893e12843c152bf8e324afcaa952b388764accaa959c986f20e2c094593b822e551ab40c25704c644ba19cc2bd06711a2615d868897030b2c5c04ca5859e5a02485c90b1949479e25891e6af2312d4bc8554b818a552ac7bc41332754ebe47293aeafa707ccc7b414180ba0502bafc6812fa53a863958ea0a8df0e94baf44d7821251ba082c10509ad52662349498aa9f129caa759c78ef212a2ce2c84d276e5c72ce1c82910755cfe12b80312e3a480c421800d2e7d67062d5967cb08305f42d584e50a4e4e14aff984111a166fe062954b03e15cb63a8972cb37b542cad259bb89e24f82cdcc531009a13d4b89928103aa503aa13c7c5289612e4a1354ff895e0234906886f001e53facdbc30d2bb251c2bc1c4370dc62af242ec155096205f4a03883f2b460004002885c834b06941e79782b36b5d14b2b56b78bda5adacd9c0c7281966c6384860eb35f0ad410659ad896a131acd5c6c524ca4eb2c2dd42930b62132b10c66d2c4166a636c82e9262152c637194b0a49f13940ab96130b56493acd3c2b90da619b4ca059a589121312cd1d25f2f324dcacd0c4892c45667e42593ba9c73014c71c5559896255620e7c437022e073ac36d86d1c596676be4848b2dca2b32a37c58928dd5f4e15e97d2b12f0adcc4b5441803651029cac2c32729666e1a783ab25f166661938a5caeef4fe402d9776b32b2a34548868b1515077e090816b03bd457e8af919f234e1b8c8ad515fb32a456436e915eb32f1d4464e59958dc21b7c8d15993a95603a28f4c59d23d166468d6979d22c1663e93d87350e1213eacc6c6df26215b6636f96d8a89f00e4a27598ba106455c0c29026b313006c0108082b30f10a4b28598380460074041597f85660adc89d5945b306461a941c51916593216bef8c85250665fcca24c858fc21fa43ed8c84b30b10a4188597f8ff61f943f88ce28a070e0c3868502a47f00e491f4c91b2fe324291fd23f0131660e15c82b72229519601c946508ed66068c38fa7056a3e62cbfc5dd0bc23e8ab7dd6fb015565f601f96eeae0f5c1c427597b908622dca0c597988a2079acbbc0b5017200641229379310251c2a9ecdad02ae54f446d800132eb2124ad156758a7659d2cb9c04332a713d4ca997c2a9ab1e94a6a59718a6e6292cb0c0432632120439a99608b6b14ac2da596f829e5aa2cb6d39727725692cb3c03908c6022c2939966b03b16c4c0e596b8e1e13c426d596989165bd2cb3c86f107e64e2cb2c48b2d390e8e41f920d0745658e33d99618d06183a1d1d42907455a76259969cb23312e4c8c591faafa00d4029991f11794d4e23484b926a5657e2eb9372b2bb1e9cae258bb856e5c94423884512064934a1b84993175656e2db9622b2b3558ca595957859a5b6acaac2430ba618aaa08c097108e2114481924d28221a62ca9c177018a649ca4a582183e66082ca8c2430059653e1da8729102a1d8298dc7f1036107c60629825317a653459c804127a64c6c072811d072209b40f8822b005a1cd49aa531b818a62f4ca68b3929b24d5498d58bd8de262f2ca6c70d0df213eaca5c6092f91652602583650459651e07e80ff016965163ec8ac0b287633457c59418f164c22c9fc4b7279964f605b8429016964ee3b783c08b17162c2c084a8b2730554049593780a605f442e80051c5964d625b84c6aeff014cbbf59338e561d82c98c4913209297e5398a65063e297a1a9c35306a20aec153412d807e04b2c97c35106aa06440ad8144825b0d3c1aa8121025964b637c870d069e0d5427d80f0a48300fc92059298f62591ac90c353069e012c11556f182de5aa20afc15f2de1646e33a95c0b22b0554a7a591380ae22a2c6ac2590655634656686ab15a963261a98351296901e6448894280eb01e403a802cb18f17ec34f58a38562581ac38c04f05b661c2c47c2cb2c0f0d4c1a89606b117045c501571986ea0e0c1a783552e3160d61c0837f06a60d4415382ad0d020c42b04c35306a258229a4d34902995a5e1a983512d2d55fe02684f530692a960bb8aa495470dfc1c1835106aa0514abf8aa2a5730b4c95c587186a60d3c304822c857f0afcad4585386a60d441609606b09b0aec95cc279257160a6026802c8a9f1e142a74aa58f622a92c02c301097a19d436448e580b62392465c395254e232ac00c1672de15fee1ba838302515ee608b8a08ae3304a407456f18a622a8ab70c0eb075a03c2b5bc5f929715a0e0a8909e8027054400948058ea22012aa3d54700e159e643381c8aa2323ec46886950a9a175c26e848480274824c4480132a2159d606283cd3051595626e8c2aac8b51bc2b4524fa49e154aa43c5f9290d185e14a96e50c2e08a2b0fc2f5280957b60a89092abcf031c078559588d205dc3d892fb09ea4ddca4c9589893e15a2a98c3b3025154be4668900a47f48fc4214f678f623d9aa8ac67b2965531625d9526a983068cbc154a1a5763282a4dc0c530514e7e2938153273d524ea988904a8bb05eca0e51498f164522a22c5b71f2921de43b869491cb11a4021930690bf217c47253f7a80e23429e7c4a129814ebe021848b2eb54dae0808506a6b3114c9fe41a78976) (ReplayFast.packedGroup 6 0x4a4223856b34560f4c40784db0ba62e648978623093e128cb3386610eea3adc6b088271cdd198689780b718362e7a311c3e509b60d942e98b99225e0f9c070809b0ad60f4ca4d8b9e8ba70da406880e107a60fa41a78749305a090c2e996f30f064d545a744db86d2034407083d307d20d3c3309599305a188c12185d32de6136cb9b8b4e8ba7128c016456b87ce0f4c1f483ad069e15ac0728d8929f65624d1b84a30a5a14bc29591ed24f20384068836934321994223866900fa334c3309599005a174c7e846698cd247ec32f4665875a15ac0ee80e529f60f9c1b49a1901a268dc251958907ca0fa46c483d30cca0a1c03a8461071258f2332c48f347219920c1ca7b152229fc5478a411526297438987d90305591620f9645035568e664982aa96172c2c53a8afd155a1a44102907eb46f0fa407283e70ad168d61b480d101c20f4c1f483ad069e07e49b584dab46768cc53d840f14fd56261f280e507d20f9c6c483d32be25622a3cc41f28f25916a958460ab1315ac1f383e92b1216c48f684d52c8968ce53d8a8d15222a3c54986af0e261f6c5955589a9f60fa41f380e52b1268cc3a287491d1e131403e8b98b46715ac07283e707d268cc210880f0b624eb42b45a3386d20fa41f380e529f636241f283d3075a0d3c7e880e103f268b620e82aa83f311b41a7982d27a607e401654fb8ad641be0ee94fa9fa34f1426d456b87ce0fa4072856a8adf61f42b74eb5807a028a6e1d12f173f68b4557cfd1155e3df40ab906e955f2e7c7e8456f8e8a1d2c2b78dc31d6a2abc5565a3188c21074bdf42f9871a0be2af6d5ed21c92e7e0a981551f2128c60318b9e8ae315c45185a2f8ea23df2557da2f155e04bc51987ef14752abe55787ef155168be52887ef14b12ab651c8aad025e295ad16ca23146a08145125a2b87d20f943534b9f870a0e345cf5a298b5216747ef4ba9894a1a925cfc775016d150e5d48b930a862e7a1e1c4110785577635795dc83071dac1a48182a5b7019c0944cc7947628f43ec8a38995b0c545114ca98cae5d125cdc7170e3a2eda5a5c6452ecd2bbe3f787dd1771060e119873f074a5d9c490889f25b2225c96d81830f792b8e5db8b9b0a162e5a2bbc5770a8a151c656457799521524663457383ea1c3a2b8c14f16962b8a2b7c5770ae2296c2b78a4e8ae315c42b98aeeb44f074cd12c41f035d688e20e824530593fb6c62982c974f074c7f64ba58fc62eea5d1cba3174a1f645d358c585e207dcb7982ae96bb2d743f687d917690cd606880e1066a107411ec3ad305a08f4c62833cb44332447dd5a1f8252687613895088aef2be4573857714a1686e15d9350b4331d8440988150ad5685e3a28747102d2d765d98bb70fc22eea5accb5d2c722d6431c8b5aac731914b1c4b5d96ba2ec431d8bac85a31a8c95b82d09fdb107c6104cd380ee305a26dc4db0f061c3a64bc747084260b257fc63d15fd324e20e8749048e60b2580c63b1601308660d81aa982f07740944b9d8bae305c5ce48e791ce325c64986391929239e4738acc98373fb40a24b4f84862d3a60bc6430c7e264a5cec99513da19044ee4b99982e308466a8c1b19a52d3e12497a4816707dc03180b2969715242a38ad896932d245a58b990aee2e9a5a5c5730ae22e725a4cb4b169215bc5a74a3195c628cc2a18a3095c728ec571854515ed2dbe2858b0496d72dbc5bb854316d508f61d6834f072208f411c97a581c25e92d01c23d34056856450929ab42758dcc7b597d824265f2b3cc17d23e659e2cdec0313379684636b875119c165d6cba88dab41f16dc9bd5a0d8b521e2c9d45a0b82f65dfac02c4b72ba103060c080c0a99b00d4a66931ea3fb19d41868301300a589c05c86cb23fa1a7ad04c75d24be1c9c34f5375ab4a055c9ba5a07803a50fad02c1812ab1680e11c802cb4031c5431f8754b3ff1de43e659d786ca5b1ac50c5e733ad625611d83108e73013c0f993f505766254341940d19361c3c39c822caa9300e4a4998a0a48b12f492253a3a74602d238cc7192aa6552449142138cf60aaa105c03300d1001e1098007041567de2f385df231d67ce2348490b07767dc874528b8c8267ca384c6f3251516262c4952c8e071c24381853cad0f11bcc1d99f72215452e27296870aa52f7601d914a978f2f6c5e386af17b967f638486f509f567ee07e858d035d334631d863317e1306e31d8c1a983f06040be90b2982f305c6688c190c6a307a668c6430c7a3342bb4d7690ea9305e32286390c7e305acfcd63b0ea967decfb90d10bc243aacfbc5dd0bbe431a4a2c6ab128967d635491f48a0f4bc4016810b0a0d25163dd86e912262512cf9c207225d5df62db977caacf0e141bb828a8a9f166c2a7550d806a559a47fc4692ac65432435c8ff243121660a9885902fa00140e4886b29f1532627884f9299167c6ab195b0a4fb05cc93e59ef84ba5002cf6c675097252cacf5c04d08d212cc24597c909021cd4ab184f12a1967a636586c5048e18aacf3c52b09ea6072cf2c04d2a86120acf1c1ad1495677e0a899deb3c359bc83659dfa3e620fcb3959dd82fe05449579672b3b7227cc7b59d989661302cebc2b9247d675623381ed1041674e29d853927c1674626984d102955fb6a408835116a5fb2ce7c8f312215da6b1d86e8915f1fd421d88af2ed1))))) (q (q (q (ReplayFast.packedGroup 6 0x103e3b78413113e4b6420787bb16fe1aac6498bae92731dac347878f17361c4c5ca4417875a0fa41e983e707ca026c07287d7101e220449b89311272249444f8913082e09344be8a310ed651bc2078b7d19262d644bf4a31901e111c3eb81dd01ca026c1f383e9176e19a45cb497f864651bc3478bad17721aac373497d96ea51bc5bb44179262227c1d683e907a60f9c1f2809b01ca1f5c4078881082e0eb41f38571145d22065b38b8717162e345c28b890d1e1da45cd878f126e2494a378b530ae22e0a20bd8f716c1103e20783c085df0c8c32283a50cd22484494888110fe0bbc62c8c9318e208d41348067182d0bbe19186af0466105c17748e787d2104c3b783c32b9e5d1c3dd812b0ada689c5e38bdb19261aac5eb466987d20eb438b8b4b2ece18f464f8cdb0252174e03b85d28b671dbc44f92d90786573cba385b317a115c603e8c1683f315c4223845503ba0f941f383d3075a04a407080d106ca07e475a8245305a387c72482b31ab1188eae797470b6704ac2b69a268aef1c742bb41f986ca203c22381dd01ca01ec39b83e507ce0fa41d68d890b6604a4b9d81f90dfa183c9c8861483f30fa41f38d8901a2038403d8737075a0d3c0fc93c5346915c606880e1101e039404d83e507a60fa41d69a3312ae2a3c54282d10a161d2c5434547ae6e081204dc0d101c21d141f283d3013652aa2a2d9572f9618522a1d0f12d063f0a242d5ed1f6d0c5621087d085a31074d118774840b11a423682d10c2904be210880d08c101ee072807a8137111c102407b81c20f941f3809b062a01ec24283650a8e68ac1f4812f0a8615140ee85708a8b3e4c7c485e71f09150ed15854706ca01ec070848507ca0f9c04d812f0a860c541f483ad069e06dc2b88545088e2054334982d02526884a84823f11cd15161d683e907a60f9c1f29a2b00f6151c1b280e1090a0c5404d812f0a8606dc1a780d112fa15142219a1e8a8b15147cc8f771f7a3f047d38153056a1e2c5bb4545945e054c7bf85e71ee5150e6b28d4d0bce3542097c3e907ce0c542a181dd01c20f9404d807b090a0d94068854707a60eb41a785450252188c5d3976d12fe3e247b884e517262f340978c6892ff2b6c2728f771ed6054c0be8b4c92fb5db4a4d8ba7278e127c2518a308aef5dacae68769186915ae55990708a8f0eb42bb81dd025201ec1f483e707ca0c544be857703ba151c2b59a2b07a60eb41a780e101a20d943118ba72eda28bc0ab914d057241c24beca91144a15245424623aa56016c0418623088e19a490f828d016e1274d014623aa5611841c4975a862b01ec565807b0a8e2b441f483e500f62a0c4be856b3456188c18a844723a9188e03d83e515060fa456986910fb20c542108ad48aef151c1f2862307ce0fa42b8857692fb1a4456945778a8e01ec2b59a2b07ce0fa45648a2f15a625f420f83150d2215dc57e43158ad668ac1f283d31d4e0c520d2c0e1034925f61f283e707a625f4348897f0292051425395f092ff02441f383d3215e0544556836522021fbc5cf845308ae45fa4becafd1556294c3f787130ccb1dac1e196372ed5151e03d85458e5a1d141d6834f2e8a1d8422b8447025260b426dc2752a1101ee1f283d3075a01ec3a2872d0ec2111c18ac0e1034a60b211ec7492b322e647514205848a60b20d2c0d10489060e6148c93189d01ee1f283ad034a01ec60b862280f7069426d856b07ca0f9c1e983e900fa01ec04d82050a8a077424780d10306110ca95833d1836324c5cc8aaf1d1e25f419a4183875a1184202841f084210740c14205834a0c542b59a2b07ca0fa4102999522e1081618a81a500f601dc102856b34560f941f383d308a6110ca9580d106ca306ca9581152f92123c11e9123232267dc5b8420587ca0f9c04d856b07a635647d58443305a0344c6241a5862a136c2b59a2b07ca0f9c1f481a50a8e2a7403e807b00ee199404d897f1fae3eac7e984530d223e341b285af1f3a081460a497f8ad668ac1e9897f088603441b28b0b05723a9c7f64b0b9c3e3fb24bfc97f22e12a762b59a2b07ca0f9c1d6812901c20d94229809b223245c415c8faa8ccb136c18a81a50a8e15acd1583e507ce01f403d809b0cca45c47d5897f85724c2c88c466587ce68ac26d81a500fa114c22180d106ca0f4ca958ba718360fa45858af10aef145456d423d822a57b20d2c56b34560f941f383d3075a077460b85c300fa01ecb6e97c9091e03441b281a5088654ac19e85771836324c5cc8aaf1d1e25fc11e41a588c210740d282a732aa2e646e14577aa560cf46498b99225e688400b82b9233d151e1f383e90ae1150e2bb8542848b19940fb8245054d0c562b59a2b07ca0f9c1f4831503ba03841b2809b153915165b585470a8a31322a3c5490a8e30ea2b7cc970ade60b254ec6230ae22e7a18ac31309b615acd1583e507ce0f4c1f483ad0252118407080d106ca01f4202841f0842107404d814503062c2c5cf8315091e2a746568a26953b15245578adf0c7e2b6a18aca77062a2a725cfd97f19a5060e5468a8f14ba19140c144db87ca0f4c1d6845702520384068807d00ee136c5cf8665192d334e7e982b51f392e7e1f4881694f7525ca4d466583ee1986b7982ac8a8b1514620462395122a3c28a8a8489b70f941f383ad08ae038404d836501a2) (q (ReplayFast.packedGroup 6 0x173cc1680750886559a177c3e907ca33b20fcc5372935060e03d873707ca0fa41d683650306305c0fc8205891e122c30841f98d46123c24585cd0c25060e1b280e1030606940ee80e5013601ec39b83e507ce0f4c1f483ad05a20814230841d03f2172cb12807b075a06940ee83e907a60f9c1f28737013603940c1836505a20814d1842d18e921bf4c538abb0a8a0bbc307420581a20d3c1d681dd07d20f9403d873701ca0d94221840f01c260b410282d1169e07e2207c74b343d0f0e3ec8a78866b11a4351861483f3060c0ee80e5013601ec1f283e707a60fa43338abb0e6e0d940fc82ef2556183a177d2b729362abc118cd892e7507e6be599570c21060e0c183e7013628e20c1c3e7075a07740d281f9083a1184072818312f62d542858b570e960cd20c1c3e907ce026c072823103f2324c5ac818307a60bbc5c58bb307862d745dd9767081e24821e1d5e115c50bbe1f483e70136077407283ad034a107423083e507a60bbc1788c9685df08c45ae97671102248c4718939176a104cd0a41f987ce289c04d83e707a60fa40fc423197361c4c5cb41f9944628ec51c8a2b253a228c492946f146d060e1f283e7144a0f941f48a9101360f9454783e507a629fc0fc818307ca29743b583490e7a1c742a483e5074a0bbc20883c31146229449d976b0fb2105c64b95e10462215c07c8c44882f0f9462842ef8e3a15241f28417088e0bbc5494447914a24ecbb587d91525105e0d283e5082e2902177c76b0fb2573449892d90c462f0a0fcc1a503ba039404d83e507a60eb45f08c3f185a0e943b582ef18861f640fc853f088e0f0cae78bc10256054c0aa841f03563e5416a8460888f22844a097470ada170a177c0e507a60f946168349013630fc39e81a5192e578420b823118722f0420883c301f25fc20fcc1dd01ca0f4c1f28c2d0ed6026c61f8713034a0f9c1d6976b1262227c1e1812917820344a3c96452d962e9a0c1c1a501ca026c1f283d3075a0bbc0fc818317c230fc616946f0e261fb4ba6976a83070eb41e983e5013603940d282ef03f21c740c195e1082e111c3f684eb28de248c471976b0a1630ba275cbdf0cca2ef2223c71d013601ec1f283d31862311c1a4876b0e86132c5e283c31146229445386ef127617143c986870e6e0d94275846f0c29105e210858d0fa259d4d1341838e3a026c1f283d3082e30c462a87db08262cac35786ab0305105e3f68577126e24c4492889f25b251bc5f28bdf0ed2188c1e18bbc85df039404d83e507a60fa45f18c53188230cc1d286450e2e0bbc62b87e111ce24843aa42ef87d203941f28c410136314caf0850b189107e60ee854917c230fc616946f0fda1dac490889f25b20f0c5e0841f08c2188c621858d25420cf20d2c1dd01ca026c1f283d30fae115440781f9082e174c0d2854905de111c3a485b317c2310c61f8c2d187a51bc20986ab2eaa24822d9c54907ca0f4c1f4868f10fe39444be92b7293636d2223c2ef03f2105c0d285490ba6203c22384550fae0774072809b07ca0f4cc16823120de019c334868f10fe25f42d98beb18da51bc1d28645256916ce4bf8713197a16ccae78cb11142324c4a092ef18b925fe3b5878f23c624dc2098925197a51bc604497d82a605547c3995721c121fe191831918122fac5f38c930d9a1aac600466997c2310c61f8c2d28de0e9432287690e26104c490892912464b6443f88e30f7609a436a878e85df07741d68129075a111c1a791fb03f2105c0d2854901ca2b741f383e500f6034407083ad0ae2087c223834f03f2105c0d285d3101e1f5c0ee80e50e6e0f4c1f482ef305a151cd0142ef9d6a15241778ae518ca16ce20986ab2b9e251cae542ef82a605546a541a58ba6203c22387d701ca0f4c1f483ad069e06946378cbf05de301c8fd8cb30d561b32177c3e903ba03943eb8417034a0f4c637880f197e16cc43c809b19760f9462085d3088e0eb419183a50c8a04a40338269046208d4c168749196506962e9880f088e1f5c0ee809b07ca0f4c1f483ad034a30cc63a8c770cd20bbc5f7466987d20f4c0d283ad0ae2319a0d2c80f088e026c1f4866919ca0694c16874b0a16330a0d2c3e507a60692334c5d3082e203c22387d703ba239c49086cd01360fa435786ab12fa19a46318c9319b925f61f483ad16060d3c64991fb17d1239e44f92d911cd174e20b81f9101e1f5c072809b07a60fa44be85d31242227c96c897f0a92338c4738c7292ff32e4635876f2b9e5d1c1e1812b0ada689c5e7497d99be152465a45d3882e07e407283e9075a174c4be8549180615c4643497d984a15c464f45d387d20774072897d082e07e440784470fae0eb409497670c7a25fc2a48c870ba632ba4bfc80f088e1f5c0ee80e507d219a465b497d8e2e1c4c65b4417901e111c3eb80e501360f941f383d307d20eb44408417176a26044be8b7b0d9a1acc5d58749169e60b24bec3e70fae0eb41f483d307ca026c072880f1102105c5d88bb51766676c4908713192625f45ad8571171d25f6b1c9766882f0eb41f483d307ce0f9404d80e50fae203c440841716ea2ddc5bc87130ed6104c4be892125b21eec97786ab16c6324c5b9497d96ea2d2c5a8857116d1105e20b83ad07d20f4c1f383e5013603943eb880f110224e45dd840f124228c45af85711721) (ReplayFast.packedGroup 6 0x654a5e3c52d093e5ada5e2c7a7059657125e1c5392d7d106e20d841d26490b46168822c9783527435142df894a0b7c5dc86a297532ee416d8ba8977b0b6cca44bbb8e6213ea5dcc79d0f5a4d525dac5210f1653ba5d9c1f706065e125d7c25700662d5a5d6c38506ee0a4a5d5c0390f625cec34f82b1299d2e9e20f81b2973719d4d044acb8a422b2a5cbc48924692e5626e978a966319b45984b93856e486447d8905241a212491b80012d352e46290968e971f059429897132a9606ca5a8c2b504ae2d425c6c1612d512e2e1e782f326912e2640687ce970f0ec411d828a970b12cc2544b83830a5994294920696b708ec5ad829289a75e3c234804f26160d7c5fd97c909a6680c1494b7f869a5be47c9434d869a0adc87b4b7db03e030c1364b7b8d0a0f2c9ca4add818e012c0bb836509de03c21a6c34d05662b74864860921c52dce02d93e896d312cc29984a895bb0ac433d834d06262b74b4f85d729ea41ac0aa96b10cf64a4c21185f50c0e07cc2fe846f2c0e0f2c025981f04761a8cb308df316d25afc9aa826d2e46031c51880fb021601740864add856643222fcc5f915ba1a8a1a6c2b10cf61a94c0b82b30562505c3d390d50f5a1e743c290cb1bae581c33d8b7920d60d342938b7b055a0efc5b98527000a00bc01c9469218e48249c388d126852dee6eb801d03f61c3c2d4968f0072431c278938696f30f2415681fb14f52dde2938b738b525a3a5b8d61703651eae25387ab2a412dae120831096d35ac41e581f3252e605cb6783650bae5afc11d94f5018e49dc0a7962c96cf316cba88ca096c712bc17487b70d792d86c9e81ae96bb098c01a8b5c96bf014ca864b5da86652025adc37706212d5e02994ec96ab0134bc44b538a42510c3c5859f2b3624025a8c6d52df92d3e33a8db2969b0ae498f4b4b89e64d9a5a4c751168b52f445d4b318da2562a595d231287d2c2e02992488ba31b2c2e8862a96074b1c17a802324012bfe25a993523fa48d2572c48909052b8e01c81550a4e57fa56ec79d0e1d2b6e304981695970234c0c4ab3944628dc1938a2c955b012cc104aab868e102c90b8980953b10849d64a5386ca012cc274a3188525122513c429304d260638f835c92ff1cacbd9497d8a6a1642085c10b2c8101ee07d807a92f723b44494939a79e4f32498d9ff25761a8a47fc36501dd239e24c859d2bdd237635487d70dae1edca5048c99192017c02e98789193020404182752415229e0cd85c51cad228e3c2968e8b8b17144518e92834b0ac42eb81a4914b157427d48a3b0a6390a440c38106fe0dd41c192e702a6355a43fc15702a236fa2e2ce432dd21712380c4b72725174e33684b1119117167218c8d1aa5104e43f85c51c8654ac0cd870b0df22204380861330a648a445185d308261b4457d48a3aa56005c6af47019102390cc29870091036134721487f8336395a380c19b0e161be430a8e430b8a1aa43858381091e0a1cbda46c789ca62822e2ce992d2e390a0cdce430f26066ca9580432f92122c26292fb090212cc26e85c51cfa360c742953d1bcd171638586f9024263bc043827930a6183a0cdc19b0b8919a615c967c8b8b171491a84891d1511f6907977e8337390c0cd847c8b6705440be8a2088fb18c423e96970e0111f637c83750c621d8c2d9863107020dd4334419b8c62390c385870707020dfc43f847d060222040cd862b0d8e249c3e8488186021e4c451920088fb21fc721879308d2220491a847d260e228e0288e7d1a2a379c018996c9103390cc2984b7098e17042dc8e931d321b44383837f0fa21be41ba86310ec63a74a638e8490ff390c6c98d150e1618c41c0862b0e0e0dfcc9f887f0fa23a6418086c690ff1be41ba86310ec60e0cc02993f0252379c74e81170ea21b5c5a24669809e0a4455d847d891612241c08375009e11f41488668902f045c50d4793a85a354a246c48d31dd1cf624796f48cd318c438586f907020dd43b186678c562e62332c0312611198608a91868827329c209912e8c472cc498f45d3822a358a2e2c04d0b6711a41c08caa8aef00e4c8045718b4253722b7c48f0985104e65384128a8f4c7c90292188a8b0ba425896fa89d7171c47888dd0bd5111e1a783552481110ed098790882f0e6c95f44138bce39aa208c16b01d1038630288fe80f701ec1d680e10251060e57a8af70fb22be2070c457088a074c0c183e507ce0f4c1f480e101a25db4122856e80f7048403d433580be020a177caff1609026e23684a5066901ee06880e1030601ec04d83e507a60fa440b8245192d0b461e99394834b00e4968847680f70d941d6807b01a2038407281a50306026c39b83e507a60fa41a782ef08860b442088667314e60b42a393d332a1104624782d187a60f9c1d6807b01a20d3c1f483e50e6e026c0c181a501ca0384177952b174e0b4403b84110b9e183ccb186a288230f941e9866085a3110c1a782d1071a6872168c73707ca0f9c1e983e9192e60b43a5874930fa0b445a48abb1d5d0bbe2308389083a151c177996334590bbe2088077091a00b42e782ee8823199c2e596252fca13020d2c07d03490bbebdf8614834b13240c1c3e707d20eb40ee80e5034a060c2b882ef0ad2170c207c4b309890bbe177807b0306034407083ad0ae2087c07287370946680c24086150dfa))) (q (ReplayFast.packedGroup 6 0x6148354439a95647b21a3c267094a00ac1a382ad07ae12940158fed0fdd0d1e1f583e50fdd099e07a8960837f25943f6896e81f303e44b287b5229a1f843ed89f681f325940df826701f210e4a5584cb135a1c94933994f068e270a265c96504ce03e421c871d0fb606fc933994f13820d1e59d8653068d10e64e387db13890d1e4b2834713be27c44d6899713ce0e5c10386ab122a318c47843478e7e1f6c3b489a913b6264c4f18347072e081c2e384392e6e272c2658831111a0d7221cc4dd1fa1099e13387db0fba274a133c9f10fce275a0dfc0f512ca26fc3ed89ba81eb03d44b2842f13a903d607a81bf1386195c66e41bf81ea25944ef87ff13e203e44e387211386337459d86310ca6265ca5589e7073a0c9c11a89ad0b8e081c133887b130a21e207cc01f005225fcc99898325c903d64b287ff01ea47ec7b580f9037e25943fa846d13fa27144ed8eb723ee1c744e089cb13c62cec3a184cb1d6a171c4c994ab13520d1c1038981111a224c41888ed0f0e17a20dfc9650fea1ca4bd989fd138a25e475b917e81eb3dac4b280f5037e27f44b287f52cb6270424e8cdd0ca65e320dfc7ff12c903d64b280f50ffd03e6234846b0e56260c2b484fa81eb3dac4b287f508da11ac4fe89a113123adc20489cb0e8603e455589db257a1ca44c997b3253e0e74119831b12f226c40df834901ea10e2555c9650fea270459d899329560e7411989a9040e2aaa4c1c46908d6157c4c151fb92ca10bc4ea814f003e00a48fd897f295603c28fdc14f003e00a4cc941d5885a0754cfd4cdd99ba67ca3ffd1fb13e21ffc4eb51fb8fea1fdc4e951ed93aa25928f1c65d04553dae7b589649d6f11ac75b51d58e6e18524c2c8ef0da624524c1c72b09f51fc623684690e5218522b4c9650946007c01489850ad21fc44c1897f332545fe28689caa29b27b44fa87d913e11fbe4b2801f005203a407881dd12fe1fba4cdc68b133541c61f480e8a0df6514cc04dbf93b61a444f84b9d973a36fa1b3c46d08d200ac00f86110c1a0d9c1124fed87a60ab27e8c01f005203ba452c9c50e6222927bbc42d25313dc6252802b07b20fb41564f6b8fe225c275bc5870a01339e4f2863f13b126564ca8ce713d93ad6319863713253abe3a3877126a926061ca89809b8711a48a94d5f8e52184a673c63d1325275667389f113da1fc44dd47ef8fde27544eb87ed13a51fbe3f789f10ff227da3f7c7f30fde27b24fecd5f0fd21fd44fe4d5f93ea1f7c4f84ce799ce26fc3f689bc99cf1fec3fa89f699c725944b887ed12e52ee60c094fc97530934b6749659b8611a47e6918b175225948e28d5f191a45aa5d4cba922d6370c7e684692316259464691c492cb3a7c74e8bb912c92ea674f8dc31f9a3a7467182b3056e44d45d491c499c73a7c74e8ce3094a11b42358ce7238a17e43504ce788d2462c671802b19ce175c2f399492269339e6e18fcd08d24f0c8c5496599c61294351495188d625c428d850f12a259c44b24ce399c6370c7e64ce39d3e3a741588ce3094611b4235963509ba3abc8d9879f19cd3abe67182b1319532f62518cbc9d174b0434f4e85893a1312735c1171caf00c497649958c7218ec4ca4e37847e18ba6f9c96b0d5625d26ebc73501e1370e00f96a29b7f276c4c7864513b936ce00f809f07d602725d4c5fd1751357e8e0979d238935361318b5699cb19b4c2c944c99c711a48c54cdd803e0094b93413589ca2b8a008c011001a4824906813499b712ec9ae4cd384ba5fb263bc34f18ee61aa665c05d0a09330e1bd92d289e714ac23484f309da314265fc15d197532f6014814707be053265dc191170132e61e482cb2be532de2b180e70acd32d6076988701d132ce2fe8fc6826b05f409a4cb180a651b2657c5c1326932b6290859f2d2932ae3138ca7896a325e12392a90d89324e29a96be98f766645464c7788da4f9263ac1c515911f1eba2928701dd18a61c287c70c5131ce25e830b017531c636a82b70a8a0ba4000925898df5d0ca1b4c33876e30ca1cdc39b340131b6217832714bd31ae0f982c32e4531a6b9180273049032602e80c8913b5a1444e4c678c9e5b92632c4d109f5225e20f841d01710db6953836c81eb03d42058896970f0cdc5c3497b86ba25ec8f74c63a54a0d7262ec7f5064e10ea62cc8df0af91ba63568237339e1ba262bc52b0acd315662a8c568177543c05d4c5787325d7249bc791126e2244bae4c55aeca2232123c6c5048e1b2a629c6090d413146a9c938c989f6554315846d005931365bd87aa9893212ca404c458966460a621d2f52b7d310602184808987127c2614c3d85ee61ca5e3c5691b12128c5e34c3b89ca5a5261ac7a706ca0b6cb644c338476289a353c2db0d4d2d165a28476986317749fd4c2fa6ee4a0424392d4977b00e4b4d42318f6208c23d5d37715ba5032297c52f0ee615a2118d73b0f5608c22b9c79d0f5a51f430484f10ae62ef2616c78518530d9416196c8982b332466587f118f530262df974898033004a6a4c07a4be5e649c34c01a90e564a5f7d20d0cda21bc007923697d7147c89c4bc7978e1a7a5f4c7b714f12f9e161932897cb19ec165973a97c74f14a8d4be18a5a14bcaa1869e97bf0b2c33d9247178e3a5a5edc2b32e7d2f5eae9907497a30dec1bb81b2979f38dc0754bcd809a) (q (ReplayFast.packedGroup 6 0x202c40a862f0e560d7432c870f0e221d5ccf980670d1a189c21c8269131e264475a868b22f509a61ce89b913463344134439d8ed203d43eb839d081a317445488ab25b2238cae5878f0d561a2c4ec468d894a007c012849d0052091c62786c48cb31294251930e872f195c4c0435d81ea1f5c4c989a913ea26ec1cb871f0ed2103421d88ad11562244471835d0f1e081c34387f113b518be4aa896f064e2582134c62f0e3e0e5c07a89d9139a08d4405881504d210e44db887d081a22b462e462f840e1a2c88e45e980fa00ac00f822b0e52009424e85e9098a67cc602807e8bd301f4015801f0456127432b84c48737101ca0f83c085a325bc3478956843711b423491d481371d143a3881880fb026c11d82d908d21274262807d0922196c10d83b7302e0a2a10dc96f12e6026c11d849d098a18bc168846900fa1244318865b0cba196437281fd0bd2086c346871b01ea1f5c37389b9137a268c8f7966d07351b9e38d8b270dce27944bd89aa8dcf1c6c07a87d70eaa4c6c49489a711da47ba372c1fd074a086c373868b0d1919664b7849d098a11a403e84910cba25c404d823b05b201f4145839312e6127426280f508d2124432e84a50cb61a7c4c682d1103210ac31893cd318616dc3eb87551252244c32c8b390faa1aa449586e48cb3248c471809b04760b6403e828b07560dd44b9849d098a03d423484910cba129432d869f131a0b4440c87470fae11b4235873b0e1e1d9c483896880fb0b4423598c312e603d42db8501013608ec24e84c50c5e1f5c16c8469091e01f432c828d06ee0e4c1dc83ab10322544406820530121a1c3ea86a9307e25c448899f90dc9244631c89c90a2625da406c09b04760b6424e84c5091e196414683b90c5e25cc252869f1222197e32f880d13d924468de88af92d21a2c4b7480d8cbe278c31a89da8cb309f424e84c500fa123c16898c312e603d42db809b0476170432c46e793c626ec4f689db122226a232fcce70c6618e44ee465988d61404015801f0586197c40c86592e8a08b232fc4a5272a0f141a8969f05860094014874728ee0e4499581ad02190b46c61897301ea16dc04d823b093a131431785c105b2129401283b1083a203c36297cd016a0b44247828d272a5a7c1eb83d3154206ba168c4a508d200ac00f8491170e196c16182d08c5f11b44c14237927a554a04dc49d094a18bc36588af12e625d44ac896f12d603d43ed92ef128623cc492823712d2196440c89710c72554c4ad821f0e6e0f9404d46598cb2197a317c97301ea18bc407880d0dcd22be2368e368c5f25cc07a896112ce18bc40598c28c5f25644b7831f081203d43eb84a508da12744b88713074222bc364823f0c5618c432a86510eaa58ec31748af87421c4c07a87d728ee2574457843b12d222b48f8892512d618e43aa496792ce03d24c1c6550c55259e2db98c28b2f0dec1c582928a0b1414084859692a31c7c38989aa928b019c24849118c6a4c6a375c23b2f991ba65bd870e8dcf00ac00f802500521b9a1e0c76b080e0f02373c95112cd1ab611d99848d1b277c4db89dd263626922f4c2670fae25cc4b5897112d225844ab871307421a442e387552cda17a232fc4a508da11a44c08729043a1a8c30643a5874a267c4cd899c874b36fc347868d13bd0cce2e098c285b30e944b9833305b118be318896f01ea1f5c23689690cbe1a2c31786a90dcd0cce31880f512de1f5c189849d098a196c32e865512d225c44b5868b0dd21bac4ac8911066e24944b083a134010b66234849d272611b41d2888f12d625bc13c82d90c7218cc4b8898112d10b66a9583a504f211b4447897312de1294234801f05b20ccc4ab809f0d461a3c8cf80171fc10b664b5896f094a11a400f849d12b21b2435691a1002e3f8c16c861123c224ae3458968874b0c4c4aa8973128a08ce4b8896f08d21274a37864512424b64119898500ce13141d28490846703d43eb846d06e208cc11a899712b225ac4ba91f50d52572a1d2d46f125620bc49489130c8a1c4c1d280f50fae1274c6184c52ed21bac2db86a90d1625a43278df3101e51dc4b0898312b9251607a87d7062612744cc863112de630c26288151016194c4b08975128a25aa4ccd74512b62554234802b003e009424e896f098a124403f8c050e5225a4115928a932f11b4119823512b247dc4b5498d88da11a4388871b0e2618544ee4985874a09a4958946e93070e742038c5c928b1da42068944930311b42348d5e81f303e44ca864513c525fe25392f28023054400849798cf632e248ac171181122062358b6890ff21fc440489385ae5d0211ec745047902ce18180b290f70ecc60b4879aeee583a430c52b30391ffe2599a0e8fdf00e423a4787896e57f23a1c48b18811cae2e28e3c81eb1e1407a43a380620e8a392c2cb10c11c8609198808e3b057c77b461d80c64d822b4d8a7277d0d1e0a99840841f173c83441bf8076083a096c12d2dad04be4b980f5837e03d207cc46d0c62265431589e481eb03d467189ec81eb03d41da834701f212940158e8519ba2cec329865729561d8438886f3087210840978c3d171110e64fa899913d227844d7868b072e081c4bd40f5a3da03d421c89a30e3e25944dd89b519ba2cec32b86310ca626344db89b9072e081c11a868b0b8e21ec36d861c8997) (ReplayFast.packedGroup 6 0x2ab23b9c01f28cd1d9e00f94b88d7f007c35f40e3803e038a3abc01f2a4d1cb600f96ac8e57007c996471f803e53ca38dc01f260d1c6600f87728e2f007cae04715803e1dd2376c01f2a711b9e00f92468953007c25440db803e036a016c01f00591b961e28307055515ce16d85730d491b069e992ca8d1f1eb45bc468d80465c8a333c01f3235197eb0284708cb309b4a184497802a125c43b820c8ca314cc960464388524b0c1884635855a10a45b5462f850a374a314d31500465962306c7491c5513b600b90e4894b14b4276968c89471e2c400449d806200d47c4446dadce236a235c01f018a60a2234c6c1088110e60ad976c847f08fc32892a8880f50f498c43a5830a12bc0aa94fc873b0d34b26414782ea56a42988146853b4fc49254147803e031402281472a9606cc14e9446872f157c2ae840286cf007c21394f32545092638f89368487007c121824900590d7600f842b1e350cce00f93ad338e1f4216ccafb0c862c12168cbf525522aea10dcf5f04b23c7a0fcc21b057a3c9415e82c903f23ea2133c01f096614dc6284205803e12cc2d884a926de4c74aa741f985b20af416182cb049a099c16882c9056200fc10283330792031477f8163028a07e40bd9117205243648b091632b7e055c2d0953d108a1374999951701d50cce199874309ea137416f908521b2458429399c086670ccc01b85df06ba026442188b708ea454a1aec35d02a24f0c86b435da786420a199c92f22290b7e16f815125b90b7e975906a840b00fc0b59215274e0484010805f010e03a4102848b07ca5d140f385bd33fa199a16cc2bd0596459a168d33d060612dc02d993d1c8639148564269907e56fa133c2bd22c9091e1e4815d30260aba11bc58f2759086e15e821b05865a048b24233904e456210dc2bd0586086a111c493096613ca10dc25d2d02445a0eac2af07b60aa2097c3952eb903d61549293298500ae22b881e8053055c5dc4025aac249acb31401f804a2594015801f12c225bc01487fb12e21c9c75783752e6900a60128965005625844b787e912e90096c61801f0fae204440480f5004a07541d0812f0e66086c1118975081a00a421d42238c3211b42348631132a197c10f8612805322a496c88ad124a03d420681d50742009400f98c30fae1d5437687170f761aac014421b825e03d4119801e825f630c00f880912ea0754012861901ea630c00f88090fae1034111812f04361dbc4b7895b1be618e411b422392b603d420681d5074200943eb896f0c724aca0ead8c3003e20444b84025b186007c408897112de088c012896b03aa091c07a98c3003e20244ba895b12aa1034ad54247893a1954262423387e604ba0ead8c3003e202407a87490e6611b4235834f0e1e1ddc0ea87670fae08cc49092d912ea57743dd99f512b108ce00f87490e6611b4235834f0e1e1e5c07a83a10fae11a43aa87171672258a012d8c3003e20240124223b186007c4048631004b00944b5421b92ba25bc14c831f12b107562068407136504be4ab832512dd03d6015896081371c5431a875480573dc400f402988d211ac452402588da1a34313401f804a00ac00f868706ba088c10d401f80561274c61812f04ce4f342db833301ea009416c84a5094611a400f846b00520fc41ed809d0296075434f873709f6258c6e1807d89ca4582015c49d025e099c9e698c30b6e0ccc262809b01ea00941a782d9094a128c236801f08d6027c351802b10321cb4654870f074a1e0c1e681d4805704bc13398c301ea01f4405802a83ab11a4870915b1f6245dc8b880390ad655ca097c4a5004a0f9435183d30052128c1f3814b1b6603d416c812f12e60b444a990e11f620544846412f88ae04ba07ac07d12aa009403e862f12de0c8c1f28956804b25cc07a87d704d200943188971082e256a07cc1dd243900ae4aa823312e50096134807d004a2e74015801f04560e5c897402584d201f4252846d003e11ac24e8029004a18bc4b980f501f210e43a4862b0c4e0e0412387c10e1e07546eb40f9804a03e403e862f03ab0fac1b340f9803e027403e80250fae18bc13484a508da11a424e98c3101e325c655897312de25c44ad89751be606c43b491a11fc6209c38c40258bae09a403e82d908d2007c1b382b1004a02740ea80f92786456207cc96f01f209a44b841d585b23ebc4b7897101f301f43228954804b01f41b382d908d21cac2eb826908da053c1f582670136206440f859b004a0b7c1ce810f03b203e47c38faf087218ac313862907160c343e281b31ed23eb40c08987131219144c540f9856201f416c846d08d217a48ac84390c56189c314838b061a1f140d98cbd0cb10096134807d06ce0fac133881f10320f7c0a782b10bae0b64251846d08d2009424e80290c22183416286f3073a07640ea814d0b1a56dc07e842d036602dc18691f701f23ebc2f4915883ab09a4133839d021e207c2cd881900fa0b642368025093a075405a91650872189c3e286591f0e3eb47b496791ee9196616c84690bd2455c81390832cf2435a2f4c0392a450d9e25286a306cd10e64ca899113c619144f2439d80fa007c012849d00fe67cc26240f981f226544c8439780fa25544ad820712d10d76457897284d325cc25285e9093a13141cb869f3186166c3a2807d05b211b4234846b01ea)))) (q (q (ReplayFast.packedGroup 6 0x4c44159971d24ba211c41f8255049e2224486920d065a1ce435d955908661d042e4861f030e0dca673d07b19bb0b2c33d8cdd203d11f623e931e99c712c40c2960d2e5202ba66ec15d323931e6b328c6dae525832066c15d0199297e63c8c9d0fca328218eca5f19ba31b418e4cdd957a0c6c54d4cdb8cf632ae16386a28fcf327465087d9193d1d7e3e987cd06ee1bcc3af47cb82d60484aba430f897a0c3c3e547e399561f9c58287e3161132ae57c8af50fc22bca5b1c4bd336d2c3624f99aa953b129c54e49bdb00226f210dd68104350816295820485bf024416f4aa582a259e2118caa504611bae92f8b0c8ae761c42b94533b1922d8a17cc38105f10cde19b86ea819714cc0654c778e6e31da2fcc5ed0bf11136d0b844c97df02345f748ff809623fa46ec56d11b931ce2e58caa846305dc118436d872a0db25b1d84318e523b6c4788ec8e731b6c5b145d3811a174a17cc38b05f10d4e1a98738952b5a1cc1d431d863a2a5227fc87d0369032e06584fe99a70df41c6829299a3321c9418c9c999f2b3c5688639159932f600d962c99730ea41134c9384c63ea2569ccb915a531fe7e38017230931f663e903921ce05f484a4c7d899640140bf8ff298c714cc6494b0d922e498c11347fda7426334ca187fd161928e651d8a390fda28da3fccb0516121f6458347e78ff21f9c5864b9d973a2bda4abcabd12ae2c1a5dbcc63176e1fec3f48b0c982b14645424bb7960a1f9458447f3982a1fcc66787fb18fd1fce3fa87f30fda31f21e1ca77078629d25d2c42d06652e8e01c8e4a95df2e8c5778ba5176d32e656887d915a932a6c6697de98c72af455f87e11585271602589c493cb279416cc2d90c8a190457e4c5d83e60b1c1164215842a00b251ac42d08521b2a514c0c5009666fc078465f89ca197a511c053095e5204425c84b0155081e5148a35040e288a628c42d2b85313eabe93f1286931060069434987b210c9719480982f514498f4c09a93e528a5f1c75114e92f7e0ca8ef097735bdcad14b9d95e61fb457a4b898a3e228a014c05300512d865b080b4970f149cab64b858a4e27c22b8c845249a4ccc41f88c102ae060425785711b592df600594fc96d700fc4e14b6987d628da593d51f29b915c6a8f8570828300fcb0b814084270b841094b0180960d940b5811b2c5519660b68121008214c406296d12a96609432c4afbb01227843e88c9689cf139c26f86ee8fe317842f446c18fe20a3217dc52702aa58720f8c04102425f440ad96ef032607c208fc03f32450226143922501124f54c53811f024e482c17d86c0855319d498082cb0551132e0c084ca953b127c54e86ca95774834a2b4aad832210e2555d38b2a1128c6cbd971c93fb10dc2d681ca92f305744bc49f7886e4d7a4fac4dd13e3055cce049edb0121c0c29e86f70c251f263e487c10b8527a606380c50a79277e40495c285bb0b744ef49e7aa8a12a230ec25d22390bbe1778645160103560fa804b0c3a627c11587bb01aa03644c249e594e629bc31f8a7493c70dd41c08293312127861c292a924c9277e304923893bb19d416d8c5293b70314189819b009e0b3c1b289c9313e17dcaed49d982aa3bc24ebc1e303ce30cc19f40bb901a02ea4eac2cf322d274e1b2816b2c5927360bd817d2e264262168cc0505a1272ea54936c939359d4a0a8c2a8ae751f427c84f1299618242b949c782425f8a4e2c1f31387031401646a78f621a9a4e0c105166526fe27b9520937b2b746159675305526ee0bd817d2e263dea4dcc4f50a5e1eaa4dbc52d2d7d26d616d8e96821b0d9402581f30d020b0c9ca8c6b2d9a5b1c1e2830910ee4f4c5be80fb021604324d9c1f316f6605ccd9802c84c3098421a8330879b144c568414982ba0f340a44983858e522a00dc01b2cd119e633c89829363090c627475389aa14023a7c7530e9e486a4d7c67b135d0aa601182a8935f0b2cb5a49ad9e3e54ac81149ab8bae1fba4d4d91120f5269e89b997120f1269678c94e52281268e16b960a93430934c67499f90fa06ca4cec95520e5266e0ca90729333681ca17499780be0c423e5c7cb0d95265601a8cd2932719ecb9d499184ae59224c7cf130bbe3ce2109c3bf0425263699b8f109317147c254495192a242324c4d5d31dc925d62ee8974930f4de44c2d87f2aed260e29a84a893030b6c9ed497b90ee042c0a049778d025a7a4bac4e508e125ce29b951492e3147ca8a496f897a1caa4b5d7131f012596298896492d314c437349678cf60b2c74b496582ce25e24b1c5310e552586295872a92bb1a0438b495b89de13dc9b649598a5612ec25449578fbe2c224aac51f2e11254e939907492a303149909176927b13c4b3a93e092471a0425cc4b90dda248a49bc01b2b0124ae33d82cb0792515453d49298cf6490a154c30b0551248e25c9631247a12a2490c08f26c5244e25c86ec92230bfc20d83408b1f0af4c8442ab87960aaa064c5830b1e207200fc01f0191241e00f8cda91db007c5ef469d803e1a72297c01f0a5d238e00f8c50915f007c5f14557803e155a452c01f170921f600f944690ef007c518480d803e3c6a03dc01f00f5042e00f810a80eb007c03a47f1803e680a07dc01f01f51eee00f97a48f2f007c9224507803e141a3c7c01f24651e0e00f94c48b17007c2c54775803e) (q (ReplayFast.packedGroup 6 0x492c5ee88b30f0a2fac437468d9eda1a342618e391d91164e7bb85929c7305b4c7184dd0b7a132424484b11f6a00d471c5321a58236e2838cfa7175e3e62261c48f0b7a130c0b6803f02424f7c89c944120e11a36346932121e14ca636b93eca64305a47e1868d8d1a4c6e9348f8a8d1b05a43468fc690ab00d4a14884d116a4c8442a468da63616f43468fa91eda3b246aa8d5304c62ebc5ab8f9b006a30bc7da468d82da16f49ef8121088e10bc0f0817b083e3ea47b686d9024200fc25882e92ab2560c6aa885305622224197824d04b24e9ca18868d1f3545462ee9150a643147caa6531ba5e24b862de92e0a6331edc3af530f8b4631b2985c5a3159138f62a2832b001a38f444253078dae531a46fc4b111bd4546231866d22a2494a46fc5a311bd4bd60b68205892613bc10252f388c619b49259151917622cc481886f20fa147c8a84b4584b217845a24f779eee1642978c5bd0992638c27a8490a5df535424f95d0a5d71d4497546478bc209643238476a5db14ac25986e6a5d709742ef806f3386192a972d28528f54b8622993de8677112c179833a93af117cac798ed13ad083e10784fe9dff0acc77f907ea5bb0ac449a49d582c6275296ac0a5022931a60b18c6891bf14a446f4147828e4222969cfd912ea3f3a71ec8711c794b4602081f3060631ac43b52cb92ea3f1a514c1631451185637886fd0c2a5662962c17713a926e60bb89b895532be43668aa8a58705f4c564b7d82fa2df295fd5fb2f811f2e16787caa56b3de4adf9076a567674cb8447bb83e61eea958c73511c51eee3dd822498830134a2c4bdf82aa2f7a2bad20d0ae925ae7ee948f12d527ce3db89f2841b310410652a589ba657a951c6812dc513ae27596b88417014410552a19fda4e2294fc0512d794a5629b84a8a5272deca069816a3df0c4cb4097969813095c1598c0898bb107c27f4439ace605f48f7415b832210e4a48815b079e127ccbb4721816a00643904c4982a23bc2079c257286a03cc038476d83e645fcc0f473f858e5ac494b94a718ba2ecc21199cc8d77259cb5986e68d730c641918c492669171e35e96af11361aec35c876d0b8e51ca35ec73f0e821af2947c1531d7d4a2e0b882d70f624b1494a80e53251237e046866d11be5832943c0ad03960b84217833ea507005c76744f789de13dc471527f80964a5c62e83630ee949964998155211d0bf617e95d6a17342e42f0907e86bb1d1c1ae46518cf224a432886e6a4c3053c0a988371ef12b765bd981715ba5f824ccc175133149760be95032a6d322e64e8c8b16594966baf9098a48f1154c735245aba63e72921c7a50f0130069d2933b269d16fe2df8c0108be63b2920c38b305d158e2b1952926ed48f698e84f2a4674a143e9523189965dfa5adc11721c127be4f992bb13dd08a602792970c120b1c0f98b5b0451487e9db885b3066568a90ec7850f0319ecb9e477f8efe1e0290dc1171f25485ea4b942498a70b0433d8c528317044c0c55215a7ae6522907c24d2ae9482ea3e86092991481e29094fea3fb448459891848f031e0425451fb859619ecba051f7aa664b84aac4a2986ca28a2634c36518d26294aa596c715420e4202cc059208532f60b58cbca3eb1e942df91f189ea591a136c04104da01fa73dd8db2ac11b0e27285a90aa61b0c46d4cbd824232f202cd1af2d3620fc9068847121a222473d8059235d025615b8fed012947be9079558a3db209c89551d5a9b231940754c6d98da536a7f6c8471fda20fa8d0c5d728c91e763ce86a2a2ff19ec16594f0900b233c4025159981e52ac931925f2a0d33563a885df19a91c762ef944286130c245f340cd858605c4298988507920334b4f871d0d06075caa74cbd86ca32f273fd6750f65016673f805896fb0554b62800516f9016602c91b082bb05740f1474f807230c22bcc5270a42428227eca1915d2144c2868b052bc62b7a0c4c0372edd061e2bc8189030e13f43a7514d82ca3da2834c0352a01408e01384fea03f127c48a4fed9112243490680589fc706b463e8a549fa30ad415b8f98933f267cb894f71a37a53448984f6b899602a20b3c53102ce3dacb894c298f5230a27b5d54b2fb65f8a4cfc53100960594aa5899e804b19b4012411f871e047a5b8d54b16e13da693f954b306206ca78dc3830702019438d41f183e2429277bc4e52a79217e0a9985f10be2d9275bcb571d6b2134004889a90ab118c42a94289d5f118c42a9a04979f13745e745758aea2fba742c4af0051392e49e90a4805300c40144575a3ce15d4aac4e3d84b2177ccd74e378bbe5dd2715d52d2745322e2898c8a9033498440c4dc3a5e2370c07849b3809e26ca6f9c29b095100ae2df87a90055375e37b99b0866b045c420423fa55208fc19a4dd38a4227c26e1d28f01d136fe36a866d12da5492079c10f01e536ce0bd82469abf5ca4a6e46ad8d5a077a1b9c2b704b256ea11ac4f709de22ba02cc2b70daa19b417484b1172631c491b91e72ab25c8435c82352d76016420c837290ab21542e94ccd8242274a5d0c7b70b461d7a3f9d0d3227a055c7d2475f8fae3334c3092bb0ebe1fca54dc4b12a6d1ce60b18ba08c3f602c95696728b9300e4b484433b3fe1f343bd84a884ab2c24ba88a9a84630b5c118424fb3fe4aec34f413385d21b6c25687b70266) (ReplayFast.packedGroup 6 0x37d4885809521bd121e54a8b35006e3774a6890e10572121a6eecde11bba43ac04a90d69c132f9429f868d1a034324660d0f5166243da1ecc11521c508ce29f868d096205b46808cc107b200c4119888313764594018825d2d4259240bd92ed2e26662a441c0311376445a119c883175e3824119917a9c135a84598915a910700c4258808d225e27048a889bb22390f6666083d91c12220c7928e0d1e85220e2de816d007e04849ef8bf903c24bbc217817b122e364c2808b3309ba39a417482b3110658d436c86db234539a68b5915327fe22ec46791651c7b1b5c3a891630f6e168c4014e09a25e3c542de816d02424f7c0f0842f02f6445c17486d92ab2220c890884d05623d9a1ecccc102da0f6401b8e091c7a39a46978d2b012a3d72734d4d10a8a3ce271ec4b1011a3cac7918f2d0bc24bca706d4d11e6138262de816d02424f7c0f0842f02f6203417482b32ab2220c42686d50db24edcb26919e901b4594406916687b333041ec8d899e2600e44bf43d98b7a05b401f812127be078420f95d11b26127c89c83d907d2526c81180e8998316f40b6804d09ea4bec9bb934525024f8c6608d89006226ec88b91651c123914a4c4e099662459a6c4c5bd09ea64a49a293770bae3c945c98f449a0316f40b6853f0d1a12c46828d0108a637140f1810f02f63392682c5bd251534069708d01022a3cc2680c5bd02da4d14cdc85b508a637140f19651250a0ce2672c0311c59245e48b979901d932de2de84c899670ae44204c6da1e604cc87d4c019726179c6f08ddd01292cd68628b9321a127067068e09222a025489349bbad022d5a4bfcf111e3a341468080948ebf1aa47a08f490f6e168c36b875e92731edc50f48df9cd202548cf480d8572121c8a946018086122c20386fd281513de934807a828f5ba40ba81b71b6a420c83481470a5612cc27b44f38066014c12b94ac890f1b4401d8ce48217014c08543f58a6e1b9a1b1c48b098901ee03d8fc28677175c57242319022108cce5407b9c7208c47b6833b00f60fd41b143e79d9a3b3c35489310dd64c1c76a43639d9226ec01a94891f690cee976807b80f63db214ec5af3019032e2e28d4e80f7032c1fa807b2f1e590c7648fa91f6a042eb839428819701ecbc783f507a601ec1fa81b70d5207cc15d85b1096614ac98e827b00964e949a7810b1e36180465b83630676238c10f84ef018e032c5fc880d11bd01ee1fa807b2c8648dc42792e31f8e4e0c764407b80f64bec14e43d39f8a3b248348fb4853b0f4c2dd969d03e606dc4cf829c87a75a740f981b71f8a06042d28bc9133e06b2111d745251a4d3a03dc3f50922066c7d483f5044601ea10fc0fb025101ee24884870d520aec03d84c707ce0f4c19b9377043e13cc152976107f513ce15d94b30aae156420143d383e60aec0279a1b27ea0cfc1e983d9045a0f5c23c8d8887cf0aec02793a5269e0d0c23c83e907a60f9c6c497d280f7013c0f985070d52128425f97d327ea51dc03d8b35066e57543fe8fcc80f707cc15d804f274a4d3c1a184792e8a01ec599422387ea124406ec5b1096614ac98e804f090e0aec0f988e309e6088c065951911be0bcc178841500ca4d3c016974501ba270246fc3e334350fd67b688df2f7624e2085c5b1096614ac0f986ed095225fc08592c92a32124c1fa83f7269d237e46f8f6c97a706045e948df91be30047d48fc71f8a1b64d0285a510a6233c57985bb1f9a10dc3a887b710053006976893991be06dc9a28d931f523f247da8fc51d5e14a40b38f7891bf1aa413c8c0111be0b4c6c983431272499cc308c6d196636e2636cfc5260e3f3246fc6a911be300613c8041091e488caaf805f2659237e9a28313082609e402082bb03e630049a78343067a1bf41d4807b083a50c214ecfc91f6a3f347bc88df1f8908c671c8231053a3db47648f9b18bf2ebc7d4429d853a3db25f9c4890bf611fa5e9c17d1ef50a7614e8ec925da3e6c01989bb822e12c406089bb1c59158e2b18f9a853b0a747b648df88c6237a14ec29d1f363b2408b8563806603047e2429d8ac65a7424496431f363b247e48fb5053a5fba2b1c5b10ac61244cec496580664baa321cecf0da23b422b1c4b30b621e4c295931d26de13cc2b142319c7208c47b68e3d26763ea4247969d0c8662cc260859b05d23f147e68c6d12ca3de2321d69d093e128432186db1f9a5a742dd87a52906159c0a78fc5030268142d288512666072c2178327103e4a345f9464385d21aa43218fc51f9a10dc3db98628c8706dc2dd8fc5030216945e98c5f1fee190a99dcfa91c7a123c99d969d1f363f2415a8fc51f6a179ca9f9a04a6775dec71ed33b1ed9151612c86d9056a38f40008544a6773f1c99d8fa90db22b3c0db93430dce1d5c2988fc5035a060452a5343896612fc7e285a515e54cee9a28fa91f363ed4c1c8fc89c7b096417486d9056a38f2118c2311ed934b6298914c846300fc118848f050e488c043805f024a34b2118d3451aaa08c47da84631f363f1c2f084b11f9219b4368924b02ee36f445d88b31ef2240c67586931f8a1e1499bc5b118ad4cb62b483bb1a594c6ea148117333d38e63468e3921e13dde5d78f329c7305a47e1868d8d1a4c6a5f5cf0321d62d4486340258daa009227bc4f709251a360b4868c97bb12c4046866d08c6))) (q (ReplayFast.packedGroup 6 0xdc12e99ef2c92053c0aa817b170242124ddd969137666a47a149bbb2d23c924c7c883131e2ebc441898f0ada459401b84b104ba2cc4cf79649029e05540bd8950931f65a44c799a92e3a3d746978d2b1fd9263ecb48f2b16623cb2441d96911063c524afcf9b18be65a476448dd846601ec46e895f175e45824afcf2733523d3246ed1191e2e128e01889ba88933c9c7a78d1f1a3602521b6d13b2232387470c92a11e2d092e11988dd0892092c31897bd0946005c1b648cdaf5a5544b06436d8626229c1b68e09224200dc8c18f3100a60e9472c8cdd21210db6c7888cd131e3cc48c38037062612c4046866d05722d34cd38623108e20fc22982e110ea54941a0801512be093490182090bca0db24c7c0370962466479a82b90c46669c170919d057a63f2466d1251e26383c0298031074a3d9a251c24b0c62005c8c0424baf7a392c251898f002e139446680372d42092c6c48f40931f263c8c24b9d92625fe24c7c8cd0496637c5ce8f310922498c12e8a66849704840b582d704952336890803909ca11cc45c924d225a14842ce921d0a95128e7348115230a460c2ce8dc5131e461c2ce866d0572177c36897752b1a240479e88cd0ea21edc251498f8c2212c435485c108be3f9497282b106820b843118f39131e1b446624dc58b3a37148c3918b0bbe1b443a887b70f164524a9788009b8b04842e08dc49ecf246c83a4e4b9c9644ac8c08017230217843f788bb119e46ac7b391b30dae1d443db85a3243a20027b3c5c1098e12844494b098dae1d443db8b052bca2c22734c11522413626290859d1b11335e3c58cd50bbe5d5c66b4e4b99c237d40f28b31231d37d608a919099c344ec0f2912297bb46040f291ae8893237418988a7046601346fa844931e21224bc48ae52f7a635c24084c90bae13742cd870900a600c45ee8ce1334e46dc74a83a51c953386258808d226244b4336878b0da614844b6959c97bb3a7c8dd83a5127a42a2384cf451e92343c7a0445d88ba4522224cdf50d521124bde87091c5e668c5ce8f4323823a3c8da85a918f2246c8514b9d973a4ca401880531d3e46ec1d2891b21512e763548f491e821d4436b87b719c20b5c49849d188a62eda3e6c60509f24dca384d7bd13a2668c384912f238246f436987cc8e134ca438449eb896202343af8f491e8a3d042cd87510dae19b43c585210f6e226e4f5889b129620023e6c0370f991c26384913493a312c404686a90b82117c7f292e506820ac417086231e863d1478a8f410cda177c36897750b3a23ec4e89524903f2074220881e91ef1f8c95d8b9c8f9b470473491bc8e132cc48e24449809a0484245874329c657ec04398d72f32017c02e828308921c2447b8e8f08a6268c43b81de8e133a7c5ee4449891665a43a197790242635cbcc8b290b360134be484b10d521804384838908921f34b2e812d190a47048e28579226a46ec854866d05721b440aa8185280e54426fac04d1bea63c4244978915ca635c2eb912b1e7e46bc8d9866d05721b4cac64df58d523d9cbde8df505823f9449891ad23565fe48d94fe58b82117c972958e9beb44ac6fa91ac9ecf122cc6b91b32f92497c24588f7235939a633682b9328138365829757160d328e7a68f4b19463d4a6facb31235d237618988a704663e6c46e8e0d2f7a01ec7e285210b3a3ed401d8df49c1b237402697891f8e237402697891c1a5ef47cd86a91d92097473499a31f8a3f3436b87510f6e308c9198ce09cd35ef43548e2f8b82117c97282c12b1d383602697890916635cb958fc71f9a23de36b999691bb01ec46e88f71c1937e67638ecd08c613946fc4e0d80f60234bde8ec91f923ed47e2866d08c6623247bc07b1f3612c404698f111ee31fc7e285211f923ed433685df08c6139444e48f7824216e46e248dd91ba01347cd88f72f7a3f1c2448ae531ae12042eb84dd1f8a3f247e68d0f9a1e452247bd7bd1d9209747068fcd0dae1d447e485df11ee4522706c6311f8a3b2412e859d0d52170422f8fc90da24b9460848dd8d5263c4cb4848b2f921d0c30098d72e561c2439a84490f661f3446e8c851fc93826160975291bb3f3464288dd1f8937e6290889c9beb13946c4d21d2d29343e22e8bb48427483490480af042604da600d7392ac12f7633d82c12f0a537ca11468d8b522b8a2dfcbaf21ad08ce1198bdd0b7e5dec29f868d1a1e432460090d9073a20fc906955902f65c4c26592ed21e5300601c8d89180243da6c4c82721c1343ebbd90c7006e2f946ee4bdd8b7e18c429f868d002e5dec8714855807e488c143848f00be4cb404345bf97ca14fc34685bf1a1e16f40b6977b0c6221546c48baf17ba459a6c4c53f0d1a12c45d788a722b62d3441f920d271e05ecb8982053315215601884b1011a27042318d8905d250a45ab8855109a214c71793b7116a243498f87ef27fe0c8c2e3c4e109d2171a6c4c46300a6229c88e866d1b7a41ccabc82052235343e5f284c32ef6362401b8d0b9e4a3d1468b8d1301292f7615c8bdc8f373c8c6858d0f012a3ce22dfc5bd02da5dec318853f0d1a1aa418998f1114e364cc7195d12c0613bc24f801722723cc46fa85bf29d21e6c95d87e31cf24c826fac4b100625e9c9db9121169a461a119c2331c112cd6782803113764362243ca95166a00dc2438de19bf2) (q (ReplayFast.packedGroup 6 0x107687990f7006e12c415c8f050463014c31183a520d60b84a0241418d525f240a090f70bae2e4c86c41418e865de4be485ef0086122418999a5050e488c45384c90282629ca84941500be170c22d87c30ad208c41a0436d849a163a176c463096202343368c00830f04640998233027a061c68090c921e243d4cd490d9006e12c404690f30a42167487184630bc21394b4a889d05d71e14335973c830f3404864818721e243d401b84b121e63c14029825d33de0e94b24814f20d605ec5c04187a1ea122c0c383630992128444985c2830f66a486c4119826608cc2598187083a046417590c905da43c435884c70b360db42df8f028d630bac87884b3091e13042cd836d0966378c6ef867b0dda220425492c1059656c2176c6310626229c00b8de303150bae25882eb006e0bb46ee867304aa121c87046739bda37c4880809521b50bb6175863105da13b4258825521c513b600b90ea85db18c427642eba18e37546e890d10072025464690c4823310740c3813300f6352c7c28d471f1219cc7608baf1f0e04647c9818b896636e433d86ed11024b0208cd57d117a20f4459920d00a600ec2318d451a9215b4258808d0cda21bc293938f015601ac17582ed0232062a339c1331f0a10747c4803b00f613940c386731f2612cc24784c10b3613946a38d4b0cf61bb444084a92582147c34f87852d2919ce24785e72ac222ec48184c922925112338ccff19fa3c3404a8f008c3744045c990da883b061c19dc4b33349061e1198133027a061c20e833a890f0d34c65441d8966131c2cd90f10966438c1b6c4e515c60fd4835433b87b2121a12ac4e50c8d061e09e8133030e432459a8cc10626229c2598deb1b72092eab19514830f122c207413d9f1604ce119824b06765ef409e818706da04cc12a841d14620954c2d8f14883b04cc12a8a31317e123c12a84e5007210742ce8ae30c3664144bc90768c3738548988e110129107627280391c4a38847118e27228a02542d4914115c6339a12ac2e90962095460c8f13224a383c705805300620e944e08cdd20e90956174848f317e346c8928e0f1c1644a49879075007e65f40c988c8826744ac12a8baf1e7e62fc8d580370d52016409991b284ab0ba45f9918d0d5262fc8ca86db0f6e09521b6c13d00f63e6c1b689a530b63b221b6c07b05d262fcd148fb509ca00941b698bf091e0ba46a98d551f923f3420e8cdd1ef1107662f8ce286db62fc24786a91ab635747ef86db16ce321c62d87b5007e23241bb841d3266297a0c3c23304960cecbde813d0c6212c44538fa922c2061c30d836c8c8f118c01b866d0572179c73d461ba2a600dcb1791631c8a0e94413908519ba459a1b6d1151e22381470184e52f5655f20c3c13d1f524584c5f916b222e454c1b68e45030e459c30d8cdd2109186e2d4815511990db627285a91c9a2b8c844818719ba45da0c3c037133504f61b68187094604f20c3c36d030e186c32382b33352632c8c246478c36448427293ff11664834aac817b32fa220a30dc1bf225653448d641bfa31e66a4891418780f63ed42728f9b1f8a14842ce8fc70076118c258808d04b21b642f081bf08ee22743238b45116619c433987410c361ac446081870af90db67d4915322c20db42729419117622e4467924d22c614842ce97ad0a9645940a781550f0a0b2c84283c907fe10bc22b8e3d22d5306615986231e612fce7bb912293370ae4c70413d851e01ec4cd89a5175e139476782590db21784601813d1831266e7cc84e5133526965d78ec693373e648978cb11d85263ea6898cb235925fecd491849107448483b96892255203649981551335104609a908486db203488b433b849608cc258808d110625fc208898f05d2269419d82b306da343c290859d2e3a188c41f8845241a38cc5f7924d246e5564007817b2a4a19ac6958bf309ba52fcc634d2b9df234d4699804d1a565092687c9a516aa00dc5d7844886db0acc17484b10c463d0219dcd0f06da2d5417484b10676014c0188623074a0ac415b907f009a5c24c1a8e351a57674c572436d96aa0db2687c2e90962389478c8e210062188c04a82b1228219eca2949a585d21224be48743317e175c39a85ef1726346ca72804300ce269471a8e31229e4c3c464907f0326485a4c7c4110466092c441897f114e263c687916322c258bc01b83a51c8a421402692b315c9343e244911922363c44703805300620e94839804d15ca24f4240498faf921d0ca7298bf0bae13748b59117131e34ac68791669a5745c4621c66d05721b4c621498f806e45b472691770cda0ae4369878b260a055449e90888823092c441897f131e10442514d1f8c463d52251c2e90962128c15999a90c463d0a251c4a31e29346eb8e883f241a48dc62fc05126952d4e89699a92369263e119824b110625fc8b08411096258bc4c79163222e00dc792916504ba0e94b249401210a05ec0a78b80931f445c8b38b3122c925fe03d8f9b12fe263c7d48b551d922d447e449bb8b824dea4c7d7c90e865394c5f85d709ba3ea47e68fc51f920ad45a9497f9f36104462f8ec8892f002424b44118086122c0909441010e1b041d584109107263c441433b9e2225fc78e802f06762e4a4c7c5b912bf12cc9bd48dd8bae52ba441d969049623744af898f110626ec5d784b122ca) (ReplayFast.packedGroup 6 0x1e840299579019a1f2eb989086819b12c4046816d22a2393c066908a8f43175401580a5036e38e401c866d08c611247958d090bba1fbc4599889019a3bb22eac0a5036e38e401597bd0962175417482b7125e347a2eac4b1011a3ca48b6917502da4542225c1b7014a04ccc7980a5036e00ac0f28e390a7e061c33681332f7a12c404686a9074614847ec92d30bba22ec481914913063f7a0c3c02b036e029409997bd08961f2c0c3866d08c602342ea9525116625d43d08fc68bab17547e247cb836e02940998187014a06dc71c844b026600ac33684632f7a13b42ea87cb0bba1fbc45989c7311242123e5c0a5036e38e43d0c4ed22c917562769162889700ac33681b7014a04cc23197bd011a1aa40f287cb1c723f14a9288b3259500ae0b481b7014a03648c381b7014a04cc06c844b2f7a12c44e088cd0056245c029803114620e9448a89d6805723344e08853036e029409980d908965ef425889eb006228c42ea802b0f42245617482b70c451e860db80a50266036471f916b019a168c63c90828bab396c72f809522a900ae2e0845731da4ef480f891500561e84c5984a70ca6195c2ea93c49463399c731809522ad27ae6868f331a2217c24e0c853036e0294c7981329337036479848cd836e029406c8fb490a719b40db80a50266036422597bd10a6266c4e0891700a600c44669157074a275eb989082938312c40468fb91d8e3e9c7dd852128523ad46a64917922e3c8a4cdc8530a7e06dc05281332f7a1aa422982cf130605acc6e83651bfa1dde3bb87b30e621cbc90a4983859e114c4bcc5c131fa61d4179947a90a706dc05280d908965ef471c885312f2260c2de899b22be269479e88cd22d526963548ba0933706dc0528c290265260e79988cd22a925e642980a5036e38e406c844b0922635c5ee918b0b7a4c2a429c0a5036e036422597bd1bb24632225c169036e029406c91870d7206dc052813301b2112c7da47cb84f20104c5f848f24465fac9ab805f23d615a2225c44b22a51ae60db80a5026609e43e545c78bfa260a23ac03908c60ba4258808d2852353431186b9109a214c45a890d08ea171c9ff492b8cda390248bcf3911bf619463848cd80623534464ce6d11bd2276354876c91070ac4087920e8be32b742f8981681e700cc0794575896215d240fc2cb32391eee03391ee8c4f0134313418bb0a6062a3a0c037334d1cb602587ba8e1312bc7b5415bb25e056a0afc04122b103360af80cc823f0e0c08f46b1896a1cb2344cc0f122d19c62538b0c82371be408d41f783ee537a17cc37905f1189ec47892a8bf317e435040d58dfa03522dac4b117dd13b601c8b930bba3a24746809488972e4c63885d7049a32f21d1c4e508c6227443785dd116655f49414187850263ea06cc1190d52061cbc780d90746112cbc7804f03e6141c27682331e3616d431380312852353442693b7271246f2313cf4305d212c404686d91e823cfc7a28d0b0a422e4c63880090c6e50222dac23305d212c42de937709ea30bc2eb87451726242c72b8d3489db229c27682332e62189a276c5bd1c8a30ba1d1d78f0d5265a411481950b6a65a4bc781fd0c4e13b47a18e891d1a46f41d1938889db13b46898d171e7e2f7c7a282b71fda025a313cf2522c242140aa961a89db00c46a6441d8a5648f2135cafd2f362bc206cc18702320c4c45380d884471c643d9411b8de21bdc37984f91935036ebcc925f17f50366135978f009e1aa462982bb029a0364bde85f70446189c27680db0236120425f8433083a27448e0803109620bbca00964902aa05ecc4290a8883b27ac7a1411b809e07cc28386a90bee189c15d82230bae314c26e84f108f2046c3e987090962107230bc0fb00c911ae599810501dd09ae0a6978f009e1aa415d81f301b2088cbde850709da185c13580db08d6120425f84331e7e00c42dfc4530b1f0d0c19f8bb7049a0b8451191ca88d70aec027822309621aa423c84f102361f4c651841d959a2b445638ad50a261acc72b411b87120bcc1a940db83e6013c283978f05760364111841d1666114c08d81f30d12019423580db03c65944cc384253435107623c91ff1652537c08d806501c509ae2de84f502da66e46178b330712114c20e40d983e60aec02793a517f608b413584f101b20394073802d00ca0e3c08394d306a513b62e0845f103e63f220ed65103c5061e08c86a92f1e061c20e844bb29608a220ec1872f1e01ec7e48fc704665cc420e4233891608ca20ec66d096202347d48f791d9250a413185271d6d08ce66680212695061e629879300f614fc167845302d663746fe81490eee1ecc37886f70e62326a0a6c48b04f24bf20a4c5c113ad050629d8148823304cc08c813d028243240a6818721c643648fd8c6c830f04f40998187028218c4118c01721c5053609e823302660504864803721e212c40a68ddd04aa43da0a6c233026604640c3813d028243c425890c9083a00dc318814d09da0ae412a82311e0510768738255220d05360c38141091e0a1c7748133046604640c3848f0992170c1439989320a0c4c453813d219200dc87884b121e600fca849223089601441a0834305c210a421182b1029a41ac265815531d105060c38b55046604cc08c8187027a43c4864803702821074338858f175e43822c7cb5121b1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf761f38c5307ce12c4023813d009a5e2433d82c103ee3e6c019805300ce601c170884b29f104f6b748643014a38e41f3804700a600ac2588f8907ba04f2321c3e718260f9c0528c5302790f9eb748047005612c4052807b07ce190c90d8f931aca16acc8f80af1f7a276c7bf4739a81a4ec2321c047014a01ec32185d50ddb647c7da46b993b65f8c353c38f06fa04a2321c3e7008e1754bc780a5022e013c033802b0c863f1c30bc6d1143267240f986171385190e02384b1014a01ec2ea81170b5618f60578f788bab00ac7c545bfaa064e3a1f3c047074712c4052807b0232045c2d580af1ef264942b140af82a64972023c3e7074617542df80af014a011c03d83470a835b0475f43a387ce1a5c1f380470baa12c4052807b0b7e16ac05784e51da219b40c38ebf08de02343218ecf074617744ba8df91176240c8a486931daa15042db87388bab60dc1f345bf87ce011c01598371d81163e2f3914887cf5ba41f380af014a046403d85ab09ca16fc761803b0baa3b4467883130b8a163c9478cf109ca062c6dc8ecd0bae50e446b84768bab12c433682ed030e147cb848ebe8b7f0c4c2e2848f050e629c0664213a4125b4c109458f82c6207a1f3d6e9015e029408c807b07ce0d1c7bc846f0e4a36e21fac4b307e90f9e052807b09ca04641a38fc91f360bb428f97091ef102be057804707ce60dc763442385a6482a1f3c0af008e3b2419cc04b04f21d0c2458087330603949f34131aa12525caa540af862602bcb74813106723b1c0658d51091e0a1c0664339add214fc01586a90f26017476440d989661bb202ec489009a12042788ae50bde17fccd282872446641426484b3010e6624c53805f00ba332ccb585c32a1215a43e1845b2f8e0364ce54131815e04c4b748fb4826304c4b748ec8844b12cccac41f19d7e061e0a9817d27ee603a099c6fd0b9e007c9f59a1c82631d0c278848b2f921e4cb74853f005604c41b184b30f0213242e187951aaa6792098c73532c601343c9943b0dfa173c15e80cd2f8261cc0fb828312f609c206cc4230681033619c9508815f029403d84f7245250b4799402b815e00ac0db80a503e100ae0db80a5015e024409980cd005612c4169813100a60364abe88b3117a483441e93352ad24c4a06cc02b019a06dc05280af01220364099813100ce516cc6f803100a65ef416986eb030e0e9411242f1a8c650e2112c313114e4a5c1799731303e2c046db8414830f465c994919c826300ac0db80a5015e024409982d301b20334bde86a90896516cc6f86eb126204c42728187007236e43c085d70e4a1e1423b89d911ae5e1a0c3cf5526523d6a098cf371e7a4c1c79a40af8056029435480af0eda0892057c0cd00565ef40db84b1014a1aa40c3806700a6089402382d328b60364c6f9a290dd624c41f380352afa22cc90684e5008e4a5c6dc82f105e6336c17085d70f0a2c04b988ca5015e5a548a5813125cd0f9e7dc8fbb260e3f021eed57d157622ca0c3c02b2f7a061c2378225008e0b4ca2d844b31be0f9a0c3c02b036e0294112804701b2061c7634225805606dc05296f10279033606681b7014a38e40f8c0910266227401540cd83e202940db8e39019a00e4048813301b200acbde86a905a6089423a945b31be0f7437589310b7d0f7623a82d30d52637c7a686eb12624c1c7a943378c7a299a112c02b036e029471c809102660b4c0f880cd00720364bde86a9009611d47a580170c62637c37589312d624a5c0f98cdb0b1e0cdc1ee822483e302940db8e39012204cc01586a903e2112e16982792fb903360db80a51c72024406c80cd230206dc0528091026600ac2fe86a6819b5ef401581b7014a38e404880d90266112c06685d5014a06dc04880d90d7200c43d08d4d23091e8605281b701b2454a35cc0a5036e02444cd45d585a611d4a2d86a931be463c5ce919488eb516c6ec444b836e029471c80910266036401586a9030e07c633d82c72d624a5c0f994f10846265c9d3418785a64ae4b6194031cb24f72066c1b7014a38e404880d92f7a460a015c16900565ef40db80a5026607f4066818708ea139422581f10b3a1754c2d8ae32e623be22eac4752f7a00ac0db80a5026607f40668187089607c42ce84e50baa2b8cb98908c8bab00ac96a844a88eb00ac0db80a5026607f406681871c7204542ea80391a163a4423a45d5814a04548b341f1814a3d5c7588475022a45da0c3c0cd036e0294099802b08de5ef40c3853f09ca112c8db859d15c607c2225c0cd1f91061e35c80cd036e0294099802b2f7a1aa471c91670072010402c8e931d2a16f40f9812102da19649ef8c5d03c103360db80a5026600ac23197bd011a19b40c3844b019a175401c87a12a4a20fc459969b2afa3c923d0c0390f42616c42947a18cda12c4cb397312111175601581b7014a04cc0c3844b019a139433684632f7a12c404685d50a421674a9288992b3a22cc48687850f1655f476a8ec50b82115c40d91e68bab3b34c2d8fac819b00ac0db80a51c7200e406685d50f4200ac06685d50cda118c79280532af21f2c4538e450be1175605281b71c7200e4bde84b10baa0ba415b862310a7349c69180948bab5ef4453916d1c9a17c2066c02b014a06dc71c80390baa03343d0d69b108e20fc4868574819b1754015866d08c6) (ReplayFast.packedGroup 6 0x38b408a817d25da41ea1b6c339022e011c018802b09620294716817d18fa4bb484c42bd86da0aac0fb80cd008e0ce42588c8d057a05f483a8b31212d0db615580f503ee03340238339014a18c400b836d315e39c484c81512a0a46641eec17704090db60528047019a18c400b82ab03ee0ce425882bd02fa424215ec03100a64e3ca7e884d02a24edc5a69074855703d419c80cd022e011c01884b130d903d60fb8339019a045c02384b105e60db415e83dd055619ec07a43dd808e03340188053067200ac2588c8d07ba190ca7e817d212d0db617981f70672033408b8047005612c40528631002e173c321950506da10748fd818b233a31f42d785be86db00c402984b129fa024c0be883f108641d4849920d25c61d0499a8069213a0b841b646438122055c24245cf822e3984c9b8db6883b045c8c8993721310bce01582c1814a099a07acdb90d461cbc32180f485570294cde8df484cf0af41e4970902c6129c55182ad003a0bca0fbc0cd055607dc19c8117008e00c42588e2d02f605f4b898be5214907de06682ab04ce0ce408b80470a9a12c4cde8e5705c246bc33d82c103ee601a133c04d0626066c0238339005652342448ae50902099c0ab856b1d4e24f2133c04d091212042788ae50bfe045c258950504ce46bcc9b90a484cf46dc74a826685e70af40629709280a59d40b183c9094e14e41798c1b2eda0ab41c7882a85570c4c0cd8339019a045c023803100a612c420e85cf09125dec0268481090639ac155824d00d220d441993b7241a2d34ad28a9b1c3e24f483c42ab8912013424185ef090213c439a83130336629ca0a936d05c20af4155464385c2395a2e7c0470672033408b8cb3225d1076023831303360ce40668117006212c459899bd29f2210472b80c11c5a20d415882e102f605f49db89a9134e024c29585b10966053c20e85648a9b019cc1b80cc89fb0334bc798371e861b440669837005602942a68f3f2f1e07cc0278277043e0c4c0cd80dd25f6141c27e454db03e0332141c09704ab4814bba40cd8b9e0a0c0238339014a0954066854d02ae16ac32186ed0ebe00dcad18845249a1e543c087850aa65e7c2728f351a22062a3cac0171e711d7e6838f1d1e26062c272953d1e311bb67ae8f371b7213948d046438b56055c189819b0c861224a468d35009a2b9424085ef09ba5054a9e80d91ead190e189819b225e34c47ae80370cf636e43c082250f0a2e447aa454d814a3d347a7948d0f2903360238339005612c435486430b56153437680cd006e568c41f920d108a493499985ab02ae02943d084b30ebe005c8cf47a18f420b043c092870f0a06042a984e5232d1e868cf97ad23b11d7e3c08b890e4b36e434e87808ddb0334897454d82ae5f243a1805d09ba1cd4897953d32c600dcad18845249a154c2a687850a3e12a4259878123b1190e023802b014a1aa43768643019b0a1c24798a701991bb602e91ac84ab173c1418047067212c4376875f0e4a1e8412a8f308f4316ac0ab8f1309ca584ca9e9465108a3c6492695550aa63c84348868b0b6e0af46254725808e0ce4336875f10ba0a0c2e786ed0e4a0c4c0cd84890f4256fc15c8741107e481c026848109ba27c428f97091dea1ffc77e47a18912341c0268ae5090217bc26e94152a7a036478c4795802e3cca3afc5cf05061bb479f472585063d0a376c68700561aa4376828700ba1854066c48f050e0c4c20980cc8ddb011c19c866d0d5200ac376885d0122029489795bf0e8220fc9038c7f0626104c34380432f92122c2038133217a5fa485946ed8626104c34391ad050e123c02e86150199190e00b918e80bb0c4c209805c8b9f0a0c2e78047014a005c35488552ef63cc22e7c02b008e0ce414180a5002e36f48c28f43014a122ccb28c1f33c50f9ebed91d485070f9c14185cf008e190c01b8631067202440158db90f02175c3c2872f0c261bb4a7a81570e4a150a376d18102ae16acb47851f0a4231149b74643808e0ce46dc85d722425fcc89545cf97ca0a0a1f3c5cf0056011c19c828307ce0c4c0cd867b1b721e0478a8785006e346479f822502ae16ac5c88f408b9f00ac14183e70626066c9bb92fb0be618c433d92ed24861e0468c875f097e4eca1f3c6310d525f241b1848b268a5b9425984c90b86333c567880b31a10a0e141864287bb19b4598912310ba41d2141c04707ba0134189819b0c62011c19c84b10d524d14be48743091650ec37e85cf01a6510404380810dda0a0c02893d3226246bc01b815729fa05ec0be8b8b2149034e3a1863101a65cbc03a83e68ddb1b445674643814a011c08a91870c6247f402343e7891618c4533963f33390f767a28b311e290ce6015833907ba0294023801721d2024434b811887bb011c1ee8091014a046419c802b07ce12c494b8db905c2175c99a884d116a1fbc87143e787ba18c4023805300ce0244052811900960ce401584b103e6607c12682772626500410f8833029e483499a82e127ea0d94c0b868324f603b21eec0a50056011c0488119306e3c1219cc3dd008e02440528119067200ac03390f10d72607c4d0906a87bb011c04880a502320c4c453802b1bd6313219cc02b1e0a011c04880a506720462023d6e9008d04f629c853b2d7e56c2023c047027a0f7405286ed00f50f761ee8c1307cd)) (q (ReplayFast.packedGroup 6 0x12c436a8fd1172631c42a6892b09e618dc8978037119113ce052807b18e212c417486d51fa215344958619049a2e4c2eb84f3091e198a2a6c909121e24349db888b2bea561c04b4545815e07c47da80af03e2461c15b86d505d212c4b928847121a1af472a8fec89e73b1c78980370f3507c605580a503e201ec27e85d7172613cc0558f4489fb4ddcbe48f3e89e74d148d741f183e2046c27997c90bae17dc3a184dd09e216ac023802b0d5202940f984a50586607c5bd983529e250343358e9509622e4c0c38d4289e707c4bc780470056120e02682c3303e605c5bd89e30b2e334c2fb940d0b32505406388fe83e307c424197c90e8613c42eb84f31f9250ec38586fd09ba54f45a984b32562147cc4b89f089e72e4c7cd85451f8d120e0f885ab0056120cbe485ef0e8613c427c84dd0b5600ac05284a51f9254f427984f782fa603ca9d955889e7371c6e490b501b24f82252c0c502c60f245518a7b071e0e2460d44838e861374258866d030e5f242eb8b930e8613c42418f731a82350c15a93e12432036447d8f7b118615d2241d7c90bae2e4c3a184f1014a058cb3a8aa31aaa4f820f8c1f106db02ac2518ec883e316ac02680ab0962122457284810bae13741b681f11da23c7477c82b316f907c6258866d172607c21b6d9052e1102be05780ab008e49f4b528f22815f011c0579153028e011c9a29160815f011c7d480af008e1aa4052876d008e12c41b69115006e568c41f867b241a482471490830746455c20ec4b325290e8e4229333107e23040ab85ab03022c9ca9e436d808e051c72180dd1c8a67aa06ec74309ba54f48b140af808e02ac05280af00f603748a980471c86051c9a297c90e8639242fb8b7b2829051e02380ab1e49037672180dd22b644548aa95bf107e36f4841815123e60f748ab40dd81ba4bec8b040af815e03360238fa8815f011c05580af028e03348b3811b1c8619b442e8eed1b6a5f243a185f709e21ba20a3d731015d042e25992b0815f02ac02380af22a6037624584891e5a3c445988f2a815f011c05780dd019b456c066908281bb0134241848109ba13c4a9e80dd01b2459c721866d10ba36d483993e11662422a06ed17721120336336885c815f011c8a9804d0906120426e953d324a390c88d91771c9a2cc449e91748157042c06680dd015e011c01580a5028e024471c957d116622f4906883d1bb6390c02984b101560b845c692972462431486e92490966194486f41478216011c06e86a9014a1db408c410b815e014cbf78835116a4edc01a84b1022e38b40be817b20d2647c08580dd008e02941b6807b171a051a1b6c8412bd61fbc158814f0bae505c8b69323210d037606e836d019b02bc01584b1014a0ba4c2d80cd1c710db601580dd008e4362179c1f3292a059449f899e845314fc499973105bd037605780532fde20d445a93b7006a12c408b8e2d02fa05ec41e9069323e042c02380dd028e5c4cad3916c828f029402380af0216647c01a84b1022e38b40be8e4308de051c84340dd806a118c052807b2bd64c7c0a782b112a224d4925899d0ba502be179802b015e08a406e99571f110bce01580af008e08a486b80dd1f12019c1628bea845349f411442bd8bae177c57290de845302bc06e85d4815f02bc16282f2815f02bc08b84f305e608a406e84b1057a448cc9b8952815f02bc179c229022e037402390711f4e50a442792e330ca01c2057c229022e037402384b1057a45542d580af24e6420a114c2f332ae0bcc08b80dd04524c6ca1484f3109e4b8ca7c802f2f1244bc6b0857284530bcc06e8067008e1aa4052836d005e00ccbc482291f2d0db608b84b101ba029403d9937008e3dd417980c11f5a0d4e25989728673011c8b042f3a4fa045c06e8067008e00ac179978f06724c6c7f086d51432672493b981e86730bccbc7804f022e12c406e80a500f664dc033804700563ec47ba86171f5d0bce06e83a2857b0294155c53f09ed0376023802b014a024401880dd0556046415e90d71bba35345ab90e9049a17f44c042bd8122029408c948905790aae06e8031022e03042588e5705d2364c023916281bb011c01584b105560bcc06e90d685e70244052811900ce011c354978f04520af604880a502325e3c0188047005637846a690d8855700c402384b1022e66f4a7c80c11cae38b441a82e902fa4edc8aa916d210e12cc29b951522e22d34b98911884ef10dc07a40dd85d203361a68622808f0af4155854d01ba09dc06680470056029417998af02290bce318849103e60aecb4e899f035a31f45e589930da23ce215ec0cd04ee03742a68047014a005c34b8f36855703742a68f3f008e0ce42a680dd04ee0d147984277819a03742a68c531e8a033406e854d008e0ce4015866d09fa21741798cfb03ef2dec0f9804f0626066cc0f9817136609dc2fb8021043e505447f40dd8672045c0238031019a12c405280dd1cae38b4170817d252e0454155909081bb07dc06681f30672045c02380310a9a0c4c25880a50336013c15e80dd0a0e395c0608e2d05c205f48508e87094a0d4a15ec339022e011c01884b1055666f4716817d213d0aae0668339022e011c2588e5705c2600a0fbc697019903d608b85ab26e9033619c80cd022e011c01884b1014a07dc07a82ab057a0db400b9069132a) (q (ReplayFast.packedGroup 6 0x310475c8130826703940129189082600943a1934509ba04cc88f9173057225544f84133a68a122cbe4803f00ba04cc20340e58582051c072814b1e4666f46de915482975e4c24140e5828e0b046de80e5223200ac79340e5b37a3c4407295be828f00941608f2f1b7a66f48b9411985ee26a2072d9bd0e3e03362b88f40815f014c01893992b7e36f489140abab7e3c7cad2913c8147043c47f4095856231a2046c17d243e21a4961405982ae482401b817d2dbe00440e588cb0421011e5a693b9161500ae08b8cb2804b0094052808d1c72024408c80470d521db401280a5011a38e404881190156011c015809500b2028c05790e309da43da057c0af073a43dc6f48de51fd902be6f18ddf0be1028e87280390ce5025604a97c9268a175c30d40959e023c345c985d709f9023601280ab00563c14b528025014a046402386a90eda00ac0128059011a41ac7c58527069a055404b883f0b6a43da046c025014a5cc408c40598056011c86c8025804a655c0578059014a025403d8439004a02345f2909e812b06fc02c85ab015e139427b8f79011b009402386a9014a058c03ec67b05960f244d786351701016601280af008e02940a3805900f602340238025015e00ac25882cb17ca19ec843807d05be05f4b3984b3107e12a428f8212811b00fc23780c502c657e40b180c51c860b2c6de83c92e1226bc5c08e49048a289c8ea407da10e677c8b64059815e13942d58025008e12c402c81bf1eea054c0be8527301e2344165821280b30334057961302ae2114926895527090096052805901220aac02c8025015613cc03e96a500b101f602c8025015601f42d580af09ca13dc9398ef880b302bc03e80a500b214fc03d8025011a5cc421c90a4811b02bc03e80a500b214fc03d8439004a4294b8980c502f6556442693b71dfe593202cc08d015e01f4052807b00721aa402c408d80fa16ac05784e509ee0094852808d015e13942d5807d05d211bc01580a502c62a8c062803f2e120f2429b853923aa5db408e8ba703660e242148a99152e4aac2e180e50f31023601280af01563b441a28f4e804b029404680910556009404680af00fa02acb52809523ee0b1478b409582f605f40c08ef32b4e3d2a012c08d015e01f433680ab096216ac2728187004a5a9416292731dd50236057807d0daa19b417484b1014a023429f807b00722ef45c982b718e24c242a688470bc624ac8f388892d761da4be7894e811b02bc03e86a9014a023403d803900b10236057807d0cda12c42d584e5030e009404a808d11be3de2046cf731b5e36c40464095815e01f405184e5004a0254237814b1452147c29b85b5107e584c7e2414bb24a3e7c7128e210119028e2908eae812b02bc0558047014a025403d803908910256057866d00fa02ac25885ab09ca061c04a8ebf19ee33e4046409580fa649405784e5004a5cc40558ec30aea3c62046c039012901f60f89269008e02bc0f8807d01563cb49e89171068e0584846407d83e2024405282ab015e01f4272833880fb07c4b5281f100fa12cc022866d008e02ac2588f270b56061c7768161018a14dc051814b053e12a203ec091014a01f4155814f015e02ac02393d11e523c9c29084e505da263203ec091014a0aac057804700fa02342588047015e19b423180ab2d4a3ca4aa08f2683e307c4023916683e309a40238e4303e2128c0a782048b2f4f4c5b544a384d207c4052853f00f6128c2a2c4dd10c1128e49680ae83e30294134853f00f602bc3368463008e12c404681f1029e05442a284a30bce0ae4adf95bd108e20fc26e890310de1a6428f97d68a8b011c0158167814a059c84241f1814a09a429f807b015e19b40f88463008e00ac258808d2bd620fc437851f0b2e13748a685448b2f02bc13480a50a7e24b403d4545a2c6677c84244a3a236677c6de907284d3011c7d481f1008e00ac0df917104d245b4251992505bd128e02380af29ee45bc1b68281303d0db6413911884d3011c057866d33be421cb8497310a3e4464a7f826883e302ac0238ec50156011c05780391a1506fe1a280ae81c3123cc5940af83e2655c0f880470d5202943b680af03e20db42a280e1014a01ec0df859725da460a070c0ab01c2652ca448f3e81c3029403d84a3268a5f243a184f10b7e12cc73e8e8101c116fe5a99a05338a44aa251c0a5094601ea2a2c0a503e2011c354876d03e22d541b68545091e165c8c1969d2301165e052836d00f602bcd02884d276e5c74890454583e22d542a2436d83e2011c35480a50eda02bc0f8836d0b2e3ed4057897f2241165e05781f106da3ed405781f106da15d48c184b30cf6220425485370b2e20fcb92971d0562628c70785f88b2f12c490692091c5242422bac1570b560604d02953d0aea2144999951e8aeb12c40c08d5f340915160558f3086db011c35480a50eda0134bc487cd05d212c41b697c90e8617cc26e84f10a8a1b642ba8f9b1aa6355412c94cb282a03647e281812b0a0ac43ce4575aa7a2d4ccd484b31c26385c125454586da1d0c26e804d2f123f1c897953d05662d4c4f884b312e10db6026978906d907c6b7c81f089e75a947a741f1815e02ac02381f10a8a461c27980a511be01ea279c0a500f613cc8c89127139a00dc1599559109a4edc6de9703013113ce052807b05d2) (ReplayFast.packedGroup 6 0x9c20fbc0c1096a07dc237801f014a02ac9e68d9312c606b45e98fcd04d231fc7e482718bba1b745ec925f17a909a63a88c7e83ef030415f81f6848b045c50041f78182007c0fb93451f6907de0fb8131803e3b24ae9813083ef2574060c1f722c2007c0fb8fa92d4a030400f81f71f52647c1a392731dd907de00f81f72dd23f0a109c2f70d0261cccaa925483ef007c06081f72452007c0128fcb0182007c7e4821303ee63fc92384e508de09144ba88b9249a099e7e28bb51f9909160528c7e842707dcc7f891f068e02941098fcd0f161b743a88e0c8427099c7be41f783ee5ba40128fd31faa3b2c02997ef106a22d4925924483ef5ba4c8f80251da60d1cbaf8ebe818307dc060927d22a5084636e896483ef03040dfc01f1f510306060801f24523ed401297731f950306b7480c082cf1b7466b40c18182007c7da40c1a85a030400f8fc281835ba400f80c11d9103661118cde812b013424480948183059c00f80c10f26574c08b85ab01b2014c7e38f9b0e3e49247bc883902fa054cb0840d9809a122457284810e6a03620b3c01f1d9216ac00f811702621ae47e284af0c7904c608b856281835ba4015c0251f95007e00f9167014a045400f802b037e04c2055d8ff10a900ae015801f0156059c79c8491022e00c4060969d2331059e00f81311e8a4d4c0188117018246da098c025238502ae015801f2ef6461a015c01f0156059c01540ab803e0094098802b8056007c8d785ab02963d12015c01f015600ac0b3c167037f5dcc8c34167804a47848d291d30e86122c2d584dd2a7a476c56485b72e5a4792015c01f028e007c015871f00b102ae00f8025015604c620981672ba65dcc098416780ba4692055c01f0056016405581479df266f485740ab8a6e02accde9791232102ae79c8d331a6a12240268913012b2b94cdd848080b346bc7a28e85236d00ae0128f63337a474a00fc01f005602ac02c809502a2677ca7b9165004a458c2d8811b22d1025600f802b015601642e2802502ce051c04a819f1b6a043204ac5c51ca6423c8be8531012a24ba0b3c01f005602ac02c848f037e5a740b341f1804a45a20dfc01f0156051e413911680b301640a89673108a4934a9a916080b30164237908522c2584c2b891630a6e28a202cd16100b2445a015c01f00560544b3999df10862114971924d2a6a02acb3b8f271b263ca2015c01f005612d40a392d50d021cac38b8531211241a4776419f896a258a0a3c01f007202ac0a383451e4e014c08b97ef106a058442088b5029e4b720a3c36d323e1394ade8f1081574b5400f405989ca56f2015c01f004a00ac96a908f1e5e14c402997ef20d220d4c6085b122f100ae01292d51e5e647c8b9401f803e02ac02c802b0826051c8a984b5014a067c9e68d9331fe3f8c8c286dd2315067eae981310c22460401f817d02a216ac293808d2242461408782b90bbe5b14b3e8a8b017a2f3a0a3c02b08260164055801f2106574c25a80a5028e4f346c998ff213a3f8c36e9184828f41d4adf82b90c86424c2d58571212a04c430891850bbe2bc4a0885b70f164272015c0590156007c0158147030e3c8a0a3c0ab2ba602ac00f80590056054425a8119030e3c4cadf883f23e6258479a41199e62052c2d591808057420c777802b17ad016605597730156007c02c84f5023205440b081472ba63c920a3c15102c2054478a95bf107e47cc9a98f4082334214ae98ef1022e00c40b088410182053c15882b90926046202cc0ab028e054402c95d3033e0584793419f8b56052c792405982a201640b08f3e8297054408b803130964b0a02cc17d02a201342d58527243e0234434811702963c547a18037057256fc2ef968f108e20fc3c5878d10ea01620a5c4891e2a120415c819e828f02ac00f814b2ba6051a0d9d9bd1de9052e77699bd210d051e0a38ef3005641e20a3d9bd1de103762c58ca681b317bc49140ab803e02ac069c025231102ae05587432f92066c012934509e2051c06981510296394c8b9940d01b203720a5c48b04f2021c6208a2e81a75e3c245908f2176484c13c802301a6021a0a3c0ab268a1d0c26e8025028e423c16f9173223e16ac2938668828f4d143a184dd0916029402e9961028e05f420799e2828f009484090b1057254f44f890b70a3e2292055c0ab004a13d40a388612371051e01285a5214e3d1c08b8aa4815702ac012908f1e5e051c8b940ab804a02ac0a590b11ea2061e0a881618062542c049414b804a052cad28d3b03ed052e2d5883f1086211490492e3249a052c046992b301e043c05e84dd11fd052e01297811df502ae01280ab107e48340b0814b246212bc1d18f5082c300940558845249a210c97191b1009a00942d5815702c2061c04681171e8d061e0128efb21022c2c85d416189121ffc24084dd301e5554861414b804a3d648e490b7028f045c2d5808c82671b749f6411b891e588a072d2af012d01de01299bd1eb1007e072811b003e5dccc1b9152803f046c07284132ee6454c00f8dbd2301007e09884b50d0258c429f84b5007e031417b9255048665544d8862b003e4c94cfe83cf04e268749e9834100ee4f02098c48f050e489477489112a11046e07280250266046cc1b915c8237104cbe485f70236394c4e4411baf1e5f242fb811b091609e4043998301a6)))) (q (q (ReplayFast.packedGroup 6 0x5fa2056c1610456004400f8025015a051c85885ab01a1051e0be85b31442054c7ea40d1a17e42c47c08157317628cc2db90c2815b05841158011003e009405281ab080a10b420f8425014e16bc2d58fd52162054451e86cd1455029e2b680a7086e120c55440a7954e2b0c3b7941280f3251c3df400182c208ac008801f0626009405281ad02320db4000966f3392294418885c314861f5c172831f14b61b34523807905d90006012801104560db40b08119021e03440a780df03921d0c0008025002208ac1b68161023202940d6801f028e2932000c867241a21a49db80ad014e12bc00090b7239264e47ee4147804a051c52084a3062e139452483192135051e1f583df07ee29245238a5905d25d8c1e040e582ae0392068c125023a0094008822b06da058408c80a5035a007c1898a2114a221fc0a385c3094a03441e282990542625452096cf056a1fca068c7d7024a047401f8a470d9a296c220835d101e03441fe44a5814a06b408c87d7028e290c17284a50fe60ad45208079148e1b3452d831f901e292418f8a5480f351dc1ed83e107aa296c5228a59149204bc03c95ca894b0b0c9a88a4133ae0f1425181531b9505869398163018a004400f8313014a0584b8483c9094e5db427b92ab055e129400e94d889ef10a4610838b062113b606281632bf22a8c1e484a52eda1bf40fd92ab0852165a0b0d925014a0584b3781632fb65c320b0d92509da0294245816089db08ac00884ed324a137401284f3805646c4a9e91b889db64940b1822b00220094052836d1ed2147c01584b101a6055cbf984e5249e59f434891c2896300948d844a3a3a60adc7ea44838b6e471a03bc07723910f9e2458a0e86db16942d591c8845749a4008801f014a36f411581ad079e009408c81771442051c1f385b306da430a1f3c36d1fd50f3e0bb87a90b76159c24f93cc845705dc430933709de1ea429585b10966164c14394b72591084686191df33be46a20a3cfe702a242fa08cc17d030242da066c5af0b563d4a057cae52c664f8202cc5590e550046b7c801f015e14fc2d580110232055c02c891f019a1c7c0a3817d0296487c1158f64819b62eccde8f4880b3055c29f801f337a016415b80cd012d046600f831300220464bc983e7123e08447688fe11fd2045c13186e3079d084600f83130022046405783e7123e5e4c38f848300a6128c21b8211279621a44369331119e4e7cd1798568423045c29f8153155e07d41088f728947045c2d588591f05120e75f8ed502fa03021f3c01f06265e4c7e38ec9022e098c0388833241a0f3cbd086df1fb50f3e50c99c924ee29ca08cc011015e0f3c1f3853f324a120c08c99bd1ddd120e2d5991f026a3bc21f3c0af079e055c00883e709063ce477b8f568907647ca82919887cf02bc1e781570022007c15b80970ae20f9c2419095323e3bd2241c5ab029604d479a43e7879e02bc00f8157056e025c2b8801102c628dc1f399bd1e690f3e00883cf015d11269eb82ac879f3ed4c8f8ec8845721a44fe4011aee602bc00f83cf045600442478449230e055c15b98bb012e15c48c1995b231511262d584e5026a54f485290a13176656c854401182ae24cc8c384b502ae24cc34082b7012e20fcb188439212200448c28373224110e6340939506a204321f3d24f2fe61a2c8db43cf815e08ac7da83471ef109c67bc8bd3048b55747da422bb24a029401f80af0a7e12d40b183c904565db20b0c163007e64145b898a48183054c9cf88d313f902be00f80c1015e3f0c8d782b7066a3cfa057c0af003e02940609793179a05dc27a8493035a05842d990a502623bc20b0c0a5035a0c4c7648fc717a6091413199c924ee28fa060d773015f007c0608271015e0f3c7a78fd30ad605821e7c3e7079e2ef442192e32cee3cfa1e7cecb006a59dcab8883530923e72057d1af079e3edc7999731015d0f3e1e78827056e0cd4b1a96551e2d0f9e7db81311e650f3e76580352cee55c441a8f9d116a1df46154271803e05dc0cf8d93081e09c41f383ce881f02940d68c7d14423ed40a8909087cf09c415b83351e82677c77843cf833e05dc25a8961014a06b42d990b520d23be2060c0c1235e3f248c3819f096a258485299df236d0306060918101823f0c73e8e81021a47b21d1d9df213d08ae0b180c50d025c2451a83e6818303042cd99ac8183257400f80a5033e12d40d680c1056e2f4c115848f01c20f3a115cfc70dbe2952060c01f014a067c0d6822b096a030424780e1074605f40a883cf97961b847e643a3814a06b485486e11796060485040c1807e05dc19c819f045602940d6801f018205f40a88a510b763f341b6c6e114a9030600f8313014a3de406081ad14a2293c2dd868914ae142cb1a915f1fc508ae0cf8177096a258411543398a024dac5fc422b814a06b400f98ff144205f4060c181018231f20fad78f090501d6062804d13920d94bf185f703ea01d4115431982fa053c21783eb2daa0bb6520831914a90ba61fb83f114b204bc52242c1807e04941dc807e857f295451f832714910aae39980ec853f15c4b9242878b6214ac9b896fe83ef354c6aa940c837f16c408d4131856e0cd2060cf7b216a5e74859401f818249a40df96e90262007c01541318182266406084b512c207dc09842719d9241a47e242698ea2) (q (ReplayFast.packedGroup 6 0x43641319313106a20cc9db920d2712599488340a780f212d4bbd821280f3257400f8011000202940538631033e41ac03c801701c243641ce883f241a599487940e180023c12053c0a50002004400f819f014e3c2c8749105002e132c86f834d08f9029e0528011003e00040cf81ad096a029c5a793cd17360384018811921ba44243a886e31609046625784cb2c9229543228a5681c302940d68f091e023c3c26586e314a9029e00080a701820384873910716be4372070c031095e132c918964919ca213413188b521ae494c5ad40c19e063c34bce8f00814f000405281151e06439c63e8031095e5924126825d258a431a008d3450021016629884a88023004400f805900f3000487140598cea2eaa008c19f096a0044055848f037e038405281ad0002436487990f721f6132c3708bca802312d44b0801f002200040cf805921ae378c87590e921ce10e486395bf06e620fc006920d0e11016600f8011000200a41a693c3152a01642ee8dfb1bee043202cc00121ed00a600090d8803f00047c54011833e12d400080a5279a364c1ec80a5035a00047c98f891f223e547c784cb04d1000600099570052004400f816100b201e401281871e8d01e601290b1337a3bea02cc0251f023b4c03c8fd4803f007c0148011091600940528363096606b402c401f8002655c00f4079822e16ac42c401f8052004403c800125da007a03cc0d3004a01e405389332361029e0128f81068e3f5200fc00132ae0004008801f01a600ac05384b1094e2eaa00fc01f00220304069401f8022007c01480a5035a123c01280598232292a00fc00132ae00940088001005202940d6801f0296046401580a709620164a4184a1098d052e008814b004a00440008029014a06b400f81190b76016602c8a5502ea093c52d41758fc21f6c52b975714b1052e01580a70961007e00f80290022009408c80a5035a052c0ba849100ee130408b84ab179238b42d28035233505d601293d102ea0db4528414b803e0004008802b014e12c43d8971a803f00940088029023202940d6801f0922292a00fc0012f6200940088029023202940d6801f1495029e1a280d2803f009401480110bae046405281ad000212fc00f85bb24be016434e814a80b308447f5401f804a00ac03c94f501a50046cd6800100b216dc00f8b551736004425a867533da16043628c7324721a7c4ee82d707da0a3c4f28bb72381007e00084b50cea0164008801f0d3e02b42c086c52422124431080a6803f000402c84b50cea007c05685810d8a04c63279210815b12d4395401f80b2007c00040a78f5a06ca02cc00132ae66b4000805916aa01343e680a5005206b40088675096a58c405381310b8612a478d870333d21f0440594150e1e295c52684d50a16293a053c00100b22d5425a867526ee16ec64b89e10d610166cd680a7096a170c02c8001002200a41e980a70b8619d45d5840e814f66b40008011014a09c4908802907a616ec11581ad096a19d4cae87a705621a7c2eb865b0c9e02b436286c9014e1f0493c82e102fa054448c8187057e3ca2138c0010cea224a115d8f9002363fc00841b38cea623c25c4011b35a000400881ab859648e2008c0010022007e25a8675003d046e25a86750b0612a200fc58b192d00460b080010022122c00f9622802300040b08011003e046a0c0c67524720fdc34f40a7a1260e8c855401182c200440148001096a19d43d386a30d3e0b6c053416197ca00020a5ca5514b21fb452b41478e5e172c309413182fa06045e981b32155034619f834305fe1052056c02904e20a7cbf99182814f27b4254408d992e2784ae1402980022e340144077804a3d1a014c0a700020d4c012808d015a36f40158077095e3d1c01491b080ef009403b40ad8002029c1a980ad014e0234012874309ba13ca056d973014f023400080a701a20fd401280ad0262464c8cd8e851e7504c60128131323e41a48e44131804a3d6477b8f5081a300049768025011a029c8c480c1804a3d1c83491b8815b00947698fbf20d23f72053c0a7011a00ac069808d004a0d148d840a78a62000405280a7094203140b294952e2600fcaa584b3229a2e3cbed84ef071e041c0748c7707b63a5a053c5310dce0002046c0010cea12d425485310f1e66b400fcbc50b8500462e199ac80035be40008011045605840128079003e02b405385ab011a03040a58f46818316ac01290bf1df662ec08b9505218628542db90b6811b16ac0128fe71f023b4c0be81172a0a03040468a14814f009405340ad8456004401291b10b56009400f8011045605848d8802b214e0094293813501a6470c3a182b713e902367ee85b71fd501e603c815302ae3e0203cd1471fa9000600081610456004400f8025014a0234b37975900f216ac053cfd51ea2128c19a4079804a029c03c90bf1f0204c477d40a7828e0342046c00102c208ac008801f004a047405680df0e86029c0d5817d00f216ac52591d31faa128c8c9848f125e473a03cc17d029e15b4087831314a202342db842f07ae0fbc07c96d5148e296420284210ed64a7403c8a5a835742c47c08345213502365288a490b6e10dc7f590c3011a475a053c001023a02b406f874302c208ac008801f004a02940d58405085a107c21280a70b5e16ac8e98fd50946475c8c9892f316a) (ReplayFast.packedGroup 6 0x1d4436e878b02fa03460688cc882fb057c92f81672241034666f87190f6605acb2e82aa81830004abd918081135a0498940298002166c2e080291e6e467c8cb918f2346014c01885210f160e94b479097029e031422996750d1248ec3e88bb6805300a479c91992322014c01883a524b100a600085c1096a03043a886dd0052011c04487850f16637467040299e6600a4bcc925f24c6303cba281672cd63c4a014cf330f16344436e87510626229c66f87190f6600a43978cd51e2503060008313114e39e479e8047005244a2044c5c11c1901260088fb48053114c1678b0101a10046000802900a6004402480c1030e06540be8089117a113a0cace9325e9061e01480110092030401a882716be0adcb4d9635299a2104c65884309ba175c08792e3290209344ae8e7d235a44acb35936906d6248a0bec187106a0654a1a907f2d1244ea060c049014a00a4008811522ce029408a8001104e05f40df8089018105f645392f48183203488c4049805200440d9804902fa077cc4b80c083bf05f48db81df109a4edcc4b931e83bf5994bbf817b2e2642920bec035000205f4060808902d622f496e417d806a019c25a8001014a16f4025816d011205f419c88bd26d24ffc96e84dd1082591cad68565121658c478d87272789012601a8001104e0adcb4d9635319620fc26e920d009244b489596650b7a56bc83b4049806a5a6c42192e32902093415b9635108220fc906810f299a175c26e98cb000201248d5804b2cca503c84f4049896a00042de804926d2566402599212cd605b41b58bf9115d06ce052811522ce209c88b81b3011206fe45e957d22c106ce00088a70b7a022445e925327fe459426e936902da591c2b2852d2c661e7a0c3d3b7116a4c7cabe8b9e82fb00d4000804b02da05f445e93ff09ba159429692dd1082043c07580ed018666d20bec035109220f498f948111064d32024c0010b7a012cb35816d17f25d1402480ea811300d40298849107a4c7c03681f305622ea2008c029011200447e495711f3500467e4800116be3f1c6a98d55002104f6493800081130004bde802900023f247d4957b1f861394abe88b9249a099c000845f31cd01260619656805301240148f450112012401498d8811301240148ec880f3239c5654029805201e4c7f80a5022a3dc48b34079805263fc0b098590002079401c87ef117a2124b4d8079123e45ac01c98590fde22f4424969b0002079488b916533220ae43c5808880f3616401c87ef117a2124b4d88b9249a00040f2916333221674bd68121007e10440a780c52bd100a67e48001005204f448f873d19223f1c36f8078827b63fc0148161192218447e380010dbe3f147e180790b3a170466240799f363f349258259169100a600088a7096a3ea40148212809301247a28049027a01e20bac78b0b5231ba09ec13d056e0584c658f3e82c355ec000413d8002079479240c1b19646ba044c6dd0e9d01e60248ec88023012c58080108093000405281f30082012409086810b7a05b40cf93df03c21c5c20d84fe80930484025816b16020d944e9992d01da32d401098bd0e6209b4222982303bd00a62478088803f05acafb401183e60b0cb8083088003000401290f902c2007c33a84b52c62030403c8631027a00440248c1305ba52cc14782cd12525824ae299f128aa17cc38c808d33d21c3c01488071012134426a9652802304f400f8675096a58c403c8011000243c46f38f8b0f9a15cc86499ef02aa41ac1658b78803f007c93e8078803f007c0b0c00100f25e4c87a401f800243dc000813d003e011c8648001027a052cae990d8829700c49c48263187904f600080c11e0903862449623096a025433f87c90d950306bb98078814f683483540798002438c25a80790e56147c05382cd125257142eb878501820384cb7865e81c324a416695c50e5e5b74b048b2b096a1cac34096310022000478390db21fe00d432896ab0bda43f48659497095e132c4c840c180f2029c49482cd2b8a1e142eb96dd165612d4395851f0022000431880c109ca11c445c924d0a96166c248962281833c1c5ae90da814f029c0a58028814f01e425a95d3018236e43c092550c62051a03cc13d00f22cac05382c5005200040708053189e4322053cb2b0022000486d8f07220255c416290ca80f3000403c80c102ea13940a58f8721c2029cade90c4829705d4000817c8183000405280171f1501e609e8011000201e40a584e5018232c47c380a72d424312060c0c11d81029e00082291f0d01e6318813d096a004400080a52ba64cbc053811500f249547c28a950f6a25d47608619007622ec45988bd00a6097498b8829118220f403786490dba144c28d8f9532323e3c25795b8827b5a9409e8001014a0584014817502fb121c00f4175802200048784161822a63fc7c8413d8022000409e814b02c205d44ba88bd10920e747c5417580023e4c5bf98ca82c304f4014414ba1b63e34880834d125d04f600080a5022a3e2a08cc13d0d39029e7c9811521d501e687281151f1900469348011004a000487c401192ba007c008807901c2000425a9793014e19d402c93cd173643d405281ad0062046487940a78022029c03c9793003e0384000814b21be44148859389107e48340cf92308297007c00880a701c2014c000819f20d6))) (q (ReplayFast.packedGroup 6 0xac0698077008e139409893ff117a2124b8e80fe82630044012913281a7004401291b1007e00040908047005202942de816d0986364c9ef81e1083e3fdc107896680ef00040148011004a3414032802b231213949ff88b311724934231802900025ef4008802523722b2c1758078805700040b4802a808f00440128f4700520044052876d0002112c014c131002200948e180d30002011c24496f501a6011cbc7802b002200940ca80530052013457285ff0bde03fc9c4883f241a061c0bd8077002200040129665214e3a6474d921680ef52948a140298062034c24480110002009418998d7114e32dc0268ae50902019474d893d0051011e0be802b008e00440128077237e0044012814b22d1011e00097bd008d00a68538029238d011e01580d3002200940ca81ab23720094008803100a6000403283a5008e3ae448d90ba808f014c01883a5004a00440238e9b214e276c89941ab82fa4bc4000419582fa01da0c3c011004a5dfc8dc417d80020044069817d0916010c052812102d6021ca2095fb01d2131425094f103aa0f94356417d8002034c18988a7091605342468121257e1802069c0d3026305a4000407988c601e2069c1310022034a098c011004a470c0158131002200948c4802b014a00940008011022a638c26e93ff117a212407f8bbd238504c60088025026200040f280fe827b49948b94131856e632c8d840ff802207c203bc01100ed019600884b0805700ac008d9ad02fa04c40088001014a0194908408d896a19d42fd813c80cb17042dc8675096a122404681810cea12d42de85b90b8252cc244808d247219c4caa848b0e32061c9e4847b13d20fcc4e1824301d203fc03241878b8216e425a8675091202349b941678b8212d42dc8675091202340b3417db35a004400085c10b7204c433a815f8d3e631c25a813c826304c400884b50cea0004254815f335a1c9c2de85c12f66642c632816b01d9057e33a84b509521a7ccd686750b721704d04864d0ce104c600097bd335a00040b58001002204c42de85c10cea12d4254818502fa19c490886550c9e48e416b871913d2166c3c2851f07da0fcc078802f030e057c61d831d31062edc8c54187a2c230ec8a94131b35a05f400886750d3e12d425480010b8204c4338417d80025ef40be99ac830b1cc4632417d802200040d585c1096a19d409e416785ae48e20afc15f08d20c720afcbb7236504f664b89e106650346a5591e2802300040b48010818329b453a85150a1e146c5348a6b2fce280a008c0112f7a0002054c6f7297500a60aa878b16ed004601491b700225e4c054802900220304068813d237a000401884af22ce098c3408a232c920b846d9413da37a00c42579167214a098cb8b40d180020126abd8048818300a47e440a980520044bb98f44805300a4bc98010805302a401480c122c603440a591b481a303047a08011096a00a4000823301a103060548001014a12bc06082b7027a4e240a58623107e0b84906977f02f6593c3408246827b004401484b5000204f40af80d11e85057e00082331e8504f600880290152030425a8001027a057c06886df1e2a5c741b99311107e07a41708e33264a0f24778415f800202940af8d151a321a0458089b32d9a0c14032415f856e249c0af817c827b004401480a9018204f400084b501a2249c36f8f151e925c742ef82590ea252f442340d18086122c0689961080e04849a5808700be0a3425483ab03fe1c0a09ec0c1002202a415b813d01b6059c79f817d809e5f24245823f15062b44566821d066d059e02784b5000202942de80d11e36346461740c1815200a400880c102ce45940188053074a011c8428977222d059e8b2800122c216f409e916b334605863a885a315e90306bb98f2481530044bc98fc51f8e0044014816101523ea436f80c1051e3b241318fcd0ea2668c61140c1802200a40548fa90dbe036c9f68fcc81530584060859d005200042e08fa91f8e1b7c054828f18220964b408ec2815303040b080290b3a3ea43eb80251d92098c05489771ef10586bb9801082670ad438e40c180225e4c00884b5005200040608d5d1ab63f647e78fad0b7a034476682632f22249c296850109ea30bccd1828f166d0346245935a8183004400080c11d923f0c00884b5005200042de813d1f524ddc27a816d25023f3429785a301a25a041478a6c81a314b40fb40c1896a122c9ad8fc2815314842579665030a2144b2488e1000a15f43668b828053004400080290a7e01264939793096a1a0417b804924aa4cbccaa8367055d0126bc984b52f220bdc92a8703153a223c1a0402980220004abd89272f2646b48d999a30265004600097bd00920044060802923060344054918681a303448c340a9895e000479891532302014c01882b727120e94311883f21220b84340920d1b6602a2068cf3122a64e2441f920d033e59948484029b1fe00a2060d8f5000100a600891870052012400880c1230a454c0a58f30818300a400884b5000205848c081210182455c8cb86df01a217045798a190a36145c2888b0515be3a8457440c1896a04f40be9184805300448c3804900220004abd80c1005219da060c0012af612d40608927230a0346000812102fa46742d487510dba1e2c068919d02be497c0b3912482fb0004090859d2316) (q (ReplayFast.packedGroup 6 0x142c59242c18e8a0b041c842a3854600b217fcab5157e142c55b42ef85da2b5c575851914250bb61758ae10a262842175c50d0a16286a174c431111a227c96c87b925362ac2172d84331924f1c29941b3ab4a211499981b285b3147c741420d804200640744109804652d204dccd119165de42b692c9021232745968bcb074e146c64785871942106410687110dea1cd43988c950fce327c3de8943124a026c3aa8c990c62223c5fa420daef216142bf92c907065de4267874b11c501ee16c80bd00f613220d2c001206a5394823407b80025a7436c86d50db616ec830906520b612b40d297b100f5069600085bb29ca4104b4e905b196e404c0d2814f0abe158410697c31ffd069600085bb29ca41046d58da7034a1ec45e341a5800216ec6d58da709ba15744df869f034a1a8a16cc2d905bb000481442d99c8a0b7205ec0bd05b2458216ec413316d0b660008f3f2a56410a11bc023258d050e354856d0b4e4c6205ecf3f046e1b5405e8143059a4cf49fc87731d024b420a1c1432d4a5ffc00086d50cda406c7b7971d108e240c90c96630bae5f2481b414385b200048278143225e60e48c742d980020b64170933d20850b6600082dd2086016c189933d06060b648c042dd8daa19b4928890511160cac12c912a846f3cfc11b80bd235e08dc1658a8c85b3010c2459220859b00048214237846e1b64bff91ac846f000482880010db647ec82941439d464eba09dc297005902f635480bd02760b347a781431e2e0acc76596f123f63c1c21b8f52828700041668f4f1dba12dc68e8d21085e0ac49378ecb05ca2ecc33d96b123f61b942138f53086e0d34a3883b9176d04ee15882d902860b7415882d900b610bc18982b305d204ec25b93f92ffe47ec5d9867b051a64f489f84a9077208dc5db42e98d522ecc2178c6b16f65b04020805b03e600b494b96b10cf61dcc25b93f923f612a443b84271d5a136429e85830e8a1ff216cc00105620c4c35482e8817b000415883130d520b6405e82e9adba3dbc15b82b320a21db480d40bd856202f40a1d6dd27f24cf45cf877302860adc75392d082870ac4b6e8b9f0ee64cf49fc8d5925a102f616e82b300b60ac405e813b00821cb403f413b80b612dcc9e82b13146387c5d990ac817b4cf4170805b096e64f49fc97ff05ba0acc1588313049a08ec197867b2c0e2214254885b017a0a34a7091fb077208dc89f8ac30ffa1edc2c19136817b12dc33d84a90a3e4cf411d93f902f6010413e81f32d622dcc43b83bf028602f409d8dc085bb0ac4b6e8fc285b30ac416c82dd065e093417296db1d950b96159981f1e2d0b7600082cd1e9e3b7425b8d1d1a420ac444293b72db63b2c1598f1716f65b045d9867b027a3bcc25486e51e6659ccaf5834d029e5ef4a3893c90246261216cc001059a3d3c76e84b705620b8499c9784859b0ac415b82b51d9649bc78b42ab8db662aa14fc51f0e4909ce22e955484e310a4aad831084d31c1429a82550a0a164212ac5350ef212a211fd26d047d093e46888fb22922e545da42478916635a121c6db190508fe2ee907c84674ab44fe422b8a4218920afc55702bd08a616c8c6705dd08465bd8738841f000482e420d8b4a05fcaf5883f108a2304999857b2a3e24b20fbc03703e30ae42ef82550131077e28f88a3256d06fe04584632e7255f20d9c5ab26f906ae1a69634832b045c039418783d22daa0bec365009a2decc0b981f0586180c30585f713c6334c38794152bcd052e12b803325c621cc106413d8c1204c6025927f00c21cfa07fc4b50d020bdc365858b3342084a069c4b50425029699283cb07924f2203eca3707ee2c1a03bc73701dd01967b08f2b31763d32029d6130739011e3c585ad282100ae04884850c8609ca014c15704e50096231941a802311cc46b95548003029401280110052011c0158b5501a6014c018800100ee03fcb40806d106a4edc03299392e3a5004840814f00f903fe00080fe80ef052c000c0650052011c5aa80110002034c03397bd0626229c09884231c5e668c012802b0062014c8df91b9238e16741d2875111ee429c568867b1b7212fc4f34065805200040238b5500ee0192098c02500223a6a069c011004a3d1c014804716aa0004245874332d20484c6b977933460f9c03cc3cd158d01de9a292f0808f0044012918900ee01e402380530052004401280a51266053c0aa80d30eda04c4a52807d210104c60528025002200a403c80771266034c0a7853f00fa04f2069c04700f200c403b957d117a20f4a40824d31960ac4bee800080f300a40088001004a034c03b804700a60044000802500f204c40b48fa5189e3eca098c14b00f301dc023957d1172493445980290022000401297bd02d23f7490e807880ef011c03b813102fa014c008802501fe5294899417d8262052e0148011014a1db2098c011004a46240988077008e019c0088001004a029400b86312d42376489e4131800200a4bde804700ce004401282d308ea516cc6f91d712621bac4e8407780520044000802500ee034eb788fbe80ef01dc0238053005200440008025006a034c0b48fd51f4a3ecc12b948110664bb49068fdd341625aa069c0290022000401281691a0a3f5203bc04700ce00a40088001004a02949388fd508ea1db2023c011004a3d1c00880252312) (ReplayFast.packedGroup 6 0xc4c3b6811b03be1c021f3c66703be5ef4792987508a6565c96b87010dd20f9cd0885848263199c1d184b719b6077c08d813132621a72098c667074634fc69e81308ccf153c6578c350949153e34b84cf17ca3cfc5818f250cce0624422924d096e19ec254851f0596131c2a786a28ccf055c3338f04846f08dc91346b195fe037234bd6f91d91199e0a78cbb13b1198e256822a8a772da455e45398a4214ea154d6351e61037608d85390552060433a80dd33590aa629c97bd1e0a1e3c3318c49123e3c9408d82a907ce0e8c3718a368cc714e4b7c84ef302214e4bde8f050f1e3bc4b7c86671d96054c08d8ecf0cea3c945cd8ed5086e1b8c3a88c8117620fbc1f586a28a7700e44ec9600837316ec3d281b88a73133c34b811b31f10d4625b84a8828b322cbbc8cd082375be476484cf028a0d440d38d930c6a3c1425b99a51e62131c1a286211a42347433a830d0f2e0c3c08d866311020e4405a81852582008400c81812dc10d460a28f05099e12dccd28f3106a22f941a2862086a312dc3588145899e5be476499350b3660140ef8f312f7a05147a584e515c632fc77a4145b00a3cfc0ef8f31007264d42cd84e50a425a54aff8785029e27640c8878700424bfc0a284a70a7614e41a88d191d151c96c2a957c86c7055c930429f84ba098c88b424b8e3a5ef4259824b081e133ccab84ef02ae0d8c2098039053e55b2125c71d099e1c94259841309aa12fc12597c88e4b655c27797bd068a632c1a6848c80a75144029471d8e3a655c27797bd068a103a38ec71d08265ef4211c19b32ae13bc20782dd097e569442192e32702097421183c08e3b655cbde826309de103c38cd6f72b4915460aa84fe88e7149c0aa98a1097200e423995ff117216a4926916b185a154238bc155289d1c4648f83a28e1700e40188f308e130adcc1e93088def07dc78a439b97e230741cd8bec8c3b5a0430e46ed8e4e1eca374c3a308421edc2c246e78bbe17848d346cd8b3a5802365c9b7136917263c285c88d93045c5ed46c5aafa323445e916b10924e2235ec4b7264e38aa29ac4a9110214d49f0464982a200dc159864901311ae69c3872f19bd1ac632a87968d5b3d546e98f4c8d2f1e5c25b865503bf077cbde8f4083bf133c65f84cf03be3c9417a89a283bf077c26784b72a29186e2de92ce83bf133c253849f03be15b46578433246a1224d048f431e8e1b64a638f4883bf15b434b81df0c36120a34bc675096a52ca0efc4b50cea58c42b681df0d2e186ec0287030c351a5e1b384b10f622f820efc56d0a7e2764381861b03be2f141d141df93ba129401b859f0596077a30dccaf061a5e4c30d468babb22d8c186867f88a205ac9bc86790b82079a33cc451096e05ac9bc836103ce03b41068b39016e5974c3b4677896e4d6a339cc63302d19a615b93b711fa0264b10814f2b4106a60d48eaa8cc7220474541b983720ac4b2698b91086129c45b89ab0d3d120ecab848281b31f5c3c586dd0ea21d7406c465f8e56195618593010172008c0308c892c3206ba312c7cf03521892328c14f106e00a2326c4b708651926423884511124ccc19695910395191678397831ea5090e21b8461048504ce15b938924b6211c20282e1120604cc5f383c08c87167425b84b3087118f629b84111c6e0f02215c42b066518d625d86788c5756dc3ea8625885602e2311cc2718461f646124621817a3d4230dc62b0ce1184e15a86128c3349a416646178da21b4c1ec4613829621aa301d8390781180646089488bfb332466f87192cb917e639882228bdf235c4ba458fa4d6163a2f6c2b52fe9178e15b97090a091776cba8dac8bab16bc37089f6800300044d645d3800226221e8c00107a1173e00096288b9700046b645bf800236722dcc0011b3116d60008d9a8b6700046cf4597800235fa2c9c0011b1916460008ee28b0b0004772457f800241422bec0011b1d0636000818c8af700048244575800240f22b8c0012061159e000900e8ac70004815455f80023b622acc0011aed155e0008d7c8a9b00046bd45378002412a299c0011fe514560008ffc8a0b00047f844ff80023fd227ec0011ff113de000902e89e700046cb44ef80023db226ac0011b05133e0008eda899700046c244bf8002361a25cc001202912c60008edc895f000467a44ab8002405a252c0011dad128e0008d7489430004809448d8002400a242c0012009120e0008ebc88fb00047fd447b8002413a23ac00120a511c6000905888d30004819445f8002419a22ec0012021113e0009008889700048204445800240fa220c001204d10e60009044885b000481644298002402a212c00120a910860008ede8837000481c44198002415a20ac00120b5104e000903488230004823440f8002401a202c00120990ff6000906287eb000482f43e780023b821ecc00120c10f5e000903a87a7000480643cd800240821e5c00120010f1600090248783000480c43a78002406a1d2c00120c90e8e0008ee686e7000481b436d800240721b5c0011b290d9e0008cf286bb00046c54353800236a21a3c0011b450cde0008d70866b00046bc432f8002360218fc0011b210c660008d72862f00046d2431180023682184c0011add07561b093ab03a9006e1b5801a860b0c145918c470a3230e2182c3051642144c61f43058a1a))))) (q (q (q (ReplayFast.packedGroup 6 0x32426e801b014a01f435686df0232374c79f41199e0a0324052801b1a4a34a47a589f10932147c723958b06a23c6433e89c880fb040408284cf003666842e181191a4a01f208cc01b0202041478299a10b861a5c26e80c9099e374c68e807c820b1a5c06484dd05510406493801b099e576425e80d9866622c2057c01b000a02ba064c00501ba0ac406485911e5a4cac1598f1c81930ac400282b70572626c2af40af9e52374c79340a5803603747ab8dd31e9d028e00d800501ba3cb47ab861f1ec901f625b97910616134448e80a5003a02ba032ca3315720fbc57b401badf23b24bde8f05000a03fc00d82b70abe5b2c7788e4307ba3c9c29382b91e2207d4a108f3080375ef4782806500fa1224798963509ba006c04a88610961006e032807d09123cc4b1a85452f7a3c14032807d09123cc4066963509ba036407f8bbd108a4ccc42388892786175c41383452f7a3c1407f84b30c4234746908f1701463d4c2db87c5003623fc06481012bbe04a41d9881c81931f14a2594270b2a194c47c80c880374da401080c3018e04148fc897d045e006c38740a38baa5a6401080a281b35ef4782814f02ae31242498837096103360028f24812b055ca27407d89665a2c07f97bd1e0a001403e855f07465a74c5d84b080fb5ef4782969d00fa1884b92884712063d2407f97bd1e0a0014bd498bb1e5d01f648397bd1e0a5a7407f8f4900fa3cc4b268845249a02540ab84e52aa90256798964d108e2224bde8f052d3a03fc0028f270dc210dcb1a93c3104e30dc55e833109ba175c09e83eb049a294a03ec06500fa3474690809480fb019407f97bd1e0a0014c5d8d091c860252032cd93026e03fcbde8005123e019403e8f271ea61b7c3a8864524ce2c1203ec4b3098e03646c997bd1e0a04dc48f806501fe1b7c0ab8097108e22241308845249a62ec06681711e620504354856d151a28dc29d807d07be0fc43c694c1153e668c778835b160a567c2858ae90b0e0ba206cd7bd1e0a364c09b891f00ca05c479880cd01fe12cc00280dd22d61e2c36e87513346046406c4171925e03fa032c0ff2f7a3c1400280648283364c09b80ff2f7a3c14002855f096262ec388413d81fe5ef47828f2131763c5a09bc0051e4a03fcbde8f05000a04dc2c28d391a6e3d7c36f892f1e625b2c6248ef1012e211c4228903111221d4926826133ce18842d585272752567c3c6878909ba137c9b985d72f8a19bc41881f5111a3c7c10d970b000d04debde8f0501fe3d0cc928c491de255241418f310bae4ddc9b9862109ba2e1207fc0dd1e89001606e80051e8902c6bbe84b705f20c0405c84c72f1a16342e84005800a3d1c31484ce800b00147a096f91d92133c25b941d028204f405e859d01fe3d0c36884ad099e05ec05881371e921e2c3db8751045618044004137899e018407f81371e863464189819b027a02f425b82f9326a116c2e0833f1e0a055c16786f6828348ac26740ffadf23b2407f84ce827b00147a084cf246a64fc0028137172e04f432681411676499c9fe41419e923d1c9838f42827b12dc263831303360be491a993f06024c5430680b900322d2cbc69627270d04deb7c8f31191a3b22098c4f51e61001600284ce81ff2e5c0984005af7a1a5c07f8f051b26188432884b305ea489c05c802302f6068c77884c7000a4e7c2db8f48800b149c46888db2412212409b96a7077e0014ada82a68263323479840ff8c5204c407f8f3082635be464684ee823301342fe86b881bb05c4267946b23f6133c0b89297060e3c9406e81df02620464782813d06fa34fc69d82431a5104f626784b702e25ac43bf82c72c0e19ec1a880dd027a05043658620828304c4b7c8ecd02323c1476a85a701ba3b4c3db84ad02e25ac41df885f0a8104f60b882c72c0e133c09e8f31023219ec1a880dd026207ec8dd8225028217d43039497278a2fdc4998620844b04642d78f0483f705c41639607099e04f4798867b02323c1406e82250d4a05042d081fa844b05c41639607099e04f479896b1077e0464782867b06a203742fa8607278a525c3108ef117ee584c9668b64828305c4163867b099e0374352814103f71ec431040dd82e21aa406e86b10ba5077e0b8813128ee5ac20b8c54f094a1ac478f84b7046e3c9408d912f0db204c478c91fb08665fdc790413182323c142a78131094a1ac43c1862123f605c42d68f2082e30464b7c854f02623b0c25287830cf610745fb8ef106a2147c3588621110218d46818d07059605c479882250d4a1e143d693a90e1e23440fd968f24120ab4002986882e3153c09881191e0a129433d96f91d861e0c20e8bf706a2147c3588e830c4104c6b7c813102e233c4677867b0ce60d420b8c1191e0a04c435892ed0c42055c0b88adb1e6105c608c8f0502621ac4310867b05b20d420a0c1191e0a0d44352851f0b9104c625984af06ce19ec33984a882335ef42a796f902323b342108f191a4a34a40ef8667096e0b6c8dd8f310d763d2c1b284e50b522b8c77a81910f0e0504a488bc32bb5046608c87b10c3604c416d92b6826304642de861b093e129c0b8854f094a341c68182cb17661b94a38937932f104662a78f1503be3cc416d8cdb026219d425a86b12c6248e4263848306ce12c408c859b0a7104c666d86670f5a5ef495d813107ce) (q (ReplayFast.packedGroup 6 0x19b448198470d2900961b683c5225e1ffc2554015b02e128a005c5372df2003c2778003019a0adc33686d52712211c48186950bae002c07a98170209002eb7c84ef019a000c9c4883f0a6e19b400a8523001e0adc36a88472412009444480bf10864b8c018930900aa055c218843501120c6c06e81ef01b6215c432812f001604f4450843f0272063209ec157036504be29184650062022c0348821038a1334b3f4089856e1b549c48847111219b44818695121a00c4984878d28ea022447485eb09c624b2044c8ef25b2022202ad6f909de033400193890a6e0adc36a8847111202fc33689030d2a210c45b890d00624c243c6805508121034a3a86b72afa13aa05fc2e304a60caa02ac0cd0a6e1b5400196f909de00c415b866d26120054097800f2712211c41f9209004a240c34a884325c6243444481ef027a22b445488f325b2022418d8055001602fc034839f10ad015629b80cd001e5be42778003056e1b54018866d26124e244238889121a240c34a813d11524b6445688f301120c6c41f846501164824012884325c6209402a8056827b14dc066866d0daa5be4277800327120adc42192e300624c243c5843d073e097c038412f801e14dc066866d0daa5be4277800327120adc42389030d2a210c971890d111200c4984878b128223c44558089087a0c6c02ac39f00e1005629b96f9001e13bc00180cd056e19b436a9389108e20fc904802512061a5442188b725c62434444803126121e2c3c4878d10621bbc45f88eb11d2250c47a808905ce0b8cabe80150bd6015492b93bb073e208a06ec31b01b904161b697bd0795037621a882301b70444b8240898daa19b4196974f065500962778349078e0c642e582c3079229fa00ac031106223ac45488e90bd6098ca3a925700d20b9c171839f308a10f2007c0cd0a6e036c36a96f909de0adc33680032712211c48186950bae022c41f952508ca119c00a84ad121a1ad4424802510ea222401893090f121e34007833510622234c0b84ab2e1e095c0978208801f033429b80db0daa5be427782b70cda000c9c4884712061a542eb808b107e5494007884325c60c4ca57808909aa12fc269929281b714dc06696f909de000c16e80dd01b6041436986d1027a1042082c08b01b6050408287b70f161f5c2b6866d0912093c4f795248283036c082813d89120f0420282b931ae103c09bcdd30263137405d4119857256fc423890311ba1a52082c08b0782104415c85df04ba18f424b986f11f5036e2b6808b2f1e104436882cf01b6101422a896d30de20fcad28979081d036ebc784110da21f5c06d87b70b3e1e2c25685210cda022c20887511135037606e8412820305ac22982cf06ca37f4c6e81490eed037625685210cda06fa066c5370af6033406e841123f60b2c33d9a090ada24c4983840481ff1e14158846d0a9503762bd8b5501b903ee2cd86430981037600185372df213bc2bd80cd095a1484018859d082655f40df8c3b117a19ac3c28849178103362bd80cd2df213bc21c97bd081e055c499833b0825033600184390e3a1042059c4dd02e9000e00184ce80fb64f438a9200803b05ac2e08a32803706440ae400983e60b0cc0f8365009609fc13780ed01f65c42002c5ef2f59000eb7c8ec9000a03fc0018f3101663fbc00d8f170bce17a4002801b0c420c2c3408009029e01f45fb83c9003901f6002801b0c42348468e800301ba1a2a00dc07d01fe02cc7f780031e621c2c00d8099108a493406697ad1e31033607f80030d8e3cc200ec0c5296a2534101801d2dc2068417240b3b02e175cc0d8101000653d4798400381fe00140598621019a04040018f46805f07d40b5817c80070adc0048003091211fc24085d7005e524c90c4003856e002400d81051e2a2fec2eb921911f624144248003013104160fb8f428203001403e862081771224bb840b3896e002400d830b2f224c04bc9830d0caa00640118927270e4aa495140a38a421b32001c0031e8101f60ab89d902023c12002d8050d2e01f47988009015e3c146de8ef101460544002801b29ea209c2eb98171e3100160028f250c3e3d22051c0dd2df2028c76840af8b76592a03ed8051b7a1a5c7828ef102a20014bbd817702fa0a3c004804d25f64dcc0599627326a16ec6038b591e85002603e8131015e1a5c06e8f45056e5e8a001c003001261ba03ec69700fa188405d815713b23c14267810187922ab205dc0dd1e8a02bc15b807d0c42137405d8099108a4934a1c801b1e8102ee05d807d0c42022c00d80091e8219b426e84ad2a8102ee03e8f46815f01f426e801b000a0374b7c8f290abe34247628e431e5a3cbc25b866d095a02bc310810502023cc432380c91e22053c0ab804b1e0a03140c8923b160202ea080c0050abe12dc72196f91d8a3424080814f02ae3c14062804d0f0e064491d806101771c8405d41058036001479484ad01ba3cb433696f91d8a2764080d6f9000a3b14045801b1e52550400482f081931484256866d0116118c01c802530de126c42488b301321a4423b40af89ba001406e8f2d00fa3cbc336801b1e5213d479884632df23b142af84b71c8634249ff88b331123bc44ad805880fb137434b8101020a01f427a8f05019202ba03ec10509ea01f2052c37d071a0a2cc53407d82023c1434b8105099e) (ReplayFast.packedGroup 6 0xd34a218901249a04442a940898e865f2424597bd0242021cbbc82dd251a1b846454075880a5f242eb874309160134237810b021a0c242468337069a05c4044995b08ba0a0c598802900ea0f2a0b8c04d09161d0c08684290b3a10a4290834d0e8613e426e967d022313b4014410daf7a0484c5f85c1010e5104bbc87c71651042e16e83450216000c00595a5022e210c97193bb08265e4c208410b868a104c08681b70e865f2426e84f9021606344f884ed02e9042e2eb84f109ba16ac0ab82b72e4a27c4423851f12065e440b8811106220d1c085410d868a068c0d5810d2f1e122c3a197c909ba13c42eb81bf056e5c944f888470932147c481979102e25f141fa41bf8b6a16cc108410d8aea0adcb928847120615342cb9817021a175c0b8844483570d14017841283470d14220802f0ab2390c245874309e208420c8d70909fd06362b882b307990466b74811883170adc15c84b882fb117c222861f0a2905e6bce856282eb149c23e4171856e48620afc0370bb9057659b826305b9052633a84b50b76057a0a0ca190da21b642bd80bf05b904e60bc93d100065c7cab883ca825f5e742774119822a13ba089c48f0b761322009c01328c1044604b967d108e1484481841908e248642164105967e2cf431c8b4081ef0ccc64240db8c3e1012034c069081e017e2de97bd00be0e141c5816d02424e9c0f0823916d606d2034c06901ee11bc02f8b6b020a08e412084e531960ac49d3833d01b501a607b846f00be2dac0888239274e08e41e997eb00d103de07b8111007213942a882f108725ef42074111870a0e041c6838b08f6123c55540f781ee1544082c03f00be0e141c0838d0716113c090948504da158ca6883a681ef017c1c28381071a0e2ca7a89330bc2113c1d3812104d90376014893281b712340d5848480d3017c247806909de123424384848157123c1c28381071a136a034c03d010501561c2837907020e341c59a1f010d005ecab84ef0a6e104c00b80031b2602ac21c84110372101402a86d7081e16f44d24055887216942088537080a1d4436b87b700aa0f042f0945f117620a4467864b1006093421782d70685005e209853732ae13bc0338017001a06e403440bfa91a003429b8411248601a621c8b090809015616986eb12626842006c00b001a003e30c84ee801b002c166800d25da15ea006d9e7001a14dc2d8852b00065ef402a800f191a15341ee405580625e741318669090a20d49c0400f812218c424684410b9e53dc0a885e2801b003c02a800b00d202fc2d8895f001902fe2bf835d031611ea034c055001614dcb7c866d09de01a423d87ff2f1e11d41d386d3023101a62d8895f08210156005800f00aa5be406d84ee80ab364c2bf8373004b655c00b84ee802b19b4384400f89665ef4005853700064cfc6c984c708ea158c22786db086e045c50c8abd2cde03e2006d2ed041d002e265800f08725ef42078003001a0054b7c84ef0062568c422924d10864b8c0ab8069019a003c00580250c621a1c05f84ab066a06cc07a9381272e102c126826500aa2754d068532817f003400a96f909de01a4066800b000600c4ad18845249a210c9718157078212fc19781b301ea4e049cb89db0816099402a9a0d09fd01a600582dc804b494c64688bd085a2124bde95a509190056005800f019a5be427780bf2f7a01a4b7c800b09de03340078015017e055c012916b09ee1ffc4998440804b1044b7c84ef019a003c00a80dd191a009206ed6f909de0334bc780db991a104a05fc36d084a10b4bc78c8d08350056005800f019a000cb7c84ef006214dc00a836d084a10b413d82cf2fba10a4ad18157108e2114481924d2292036caaa40158a6e033400196f909de00c43c5800b001e005405f95a302ae16b442388452d1e240c926851f0a4e4524aaa85e301b713742eb8c8d01b60f5c5fd912e81b7036c255848908fd036e13d93d8817f5ef4034c105091a0f4cbc78230802b14dc06686d30f1619b400196f90cca13ba006c537019a5be427787412df213bc06685371662002cb7c80cd001e00342f384ef191a10b4bde97f309190036007800d0b260c5c18f87ff0669003600196f909de003c00580bf019a14dc07a84ef0cda0ae401880bf2b46211c481801510ea00341b8836f04a207ac21d92a70411003627780bf02ae003420581b2802b1e342f28698801b00c4ad188452666210c971884710ea055c15c8015001a01a412d843b115a22ac42b85ab039203dc06d87890a4a5a3a06dc08b2b4620fccea81570572036c273967e81b70ae404584950a4620840f6820111d61e34a0840bf81121054214842508361224c6b4089af7a12841e987ff09090036006805504b60e541044055b22610ea00ac39f02224a22005c00f0a6e033433696f909de000c0189389056e1b54984884710861e2c481888910ea4b8c34a80bf001654cc981970f1662095c19582e700aa0054104800d00d2045c9c4884711121b54b87825710864b8c0188069073e0adc19582e70cda21d498180bf26121e2c21e88ad0226215a00ac031072a005406d882c80ab15f41a985570ffe0daa00ac395087a22b444887228017033429b86d52df213bc15b866d00064e2442389030d2a175c01893090f16003c00a800b0bb6176401284ef00064e2442382b70daa))) (q (ReplayFast.packedGroup 6 0x4ffc45c924d081e01262d58157012a154c15887852b89005e1668001002a19d425a9773000601244c58017242210e42ce805505ba131c0b382d72b890156000995709de01542eb860918120f0202ac00132ae13bc33a937324721a7c26e80fe802f000400a8675096a5dcc0019631000215cc00b404980060004cab84ef2f7a247c207842304ee101200bc00132ae13bc2078423032a0f0200ac537001b0004cab84ef0d0e1aa40068015002e0b34066824b0e86652c26e83c1081e057c21c4017802a0034000995709de0b34207841302ae092c27280392aae10e200ac01709aa005200bc017001a1aa431880010d0e0b3416e80cd0db2091c24581213346026a00bc00d0d5218c40008687002e0b34066824709160484cd184050dae026a00bc313114e0056bde81b7001a1aa4000995709de1a1c16684bf0872104c06685210b3a00e4034960101121542006c6a90002003400a98e309ea005a00ac00d02da16f4bde86310002005402687cd291247d49a284f506721d74147815d00050056354800132ae13bc16e801508250036354800132ae13bc0068003268a104c00b82dd002b53443b683c0801b1aa40008067001a005436c82dd017e005a00ac40f0872045c033805d1431000600a8055268a5dec0018057001a14dc2bd80010092104408b86d1028210e402ed66f2fb65c4c52a817f09fd01262078001802a15ec024819b00aa000402b85372ef616f425f8411185e2cc41e040578af6012400a80552ef6034c16e4049802a01549bb85d7268a5dec0018001056e4e24423884312064b8c20886df27061a6c20787850b7a47c2007c2b70a8d0006000800e802b015402b841300ba104c1898055009201b400a85bd02da130c090805f27be13cc03a80b329c20fa410693a6802b01b402480150216484200ac01500da012402a805701b6041c085807b07fa1174238845f02fa1b84088407b8216041c06d806700ae0c4c000807b022202142b3847d074a187c20c408581b6041c0858057021a02ac08a94ab022600fcbdb97b3010a24dc867820c822b15a4089c2810c050446b898d2d171e2f4426b9933023a322a086c3d3084a0f6430f8dbd09f9042e2478410820f036c264848f041e0f4c21283f507b2185c0a140db8226104200ac06d00aa00542d884b30add0056024805512ba16c429580570072083c1fa86d5002901b6024805500ae042c001963509ba01b425a857b2ae2041c0cf840f279a364c27f80db0871041e25a8055009216f40b685652c8e14bc208852d07824da43d783d080db015c001810b263e211c481883f2c6a138427484dd299a118c006853700da041c2de816d06ae36f4b2387852c4216e42df8419315211f2085c31305620adc0c698350b6617c410741078072118c2148567073a0d34256866d0daa20fcb1a930919d613743c280e1af8641aa036c537001a015c0018117036e0c4c0369713292a05945c7827128ee4a445038a1f0d5e2862036c439022e1694cee84fe80af49a4277405580020b32024c0010092104c02a857f089e05a4277811502f1015620980490c62015493484ef00d2045402b806d00ea1e142bd80390dbe0adc61840b38b7a4f7c0b6812103c2107c22397bd007e196497481b5023e4f4c0618215154101d62de93df02da04840f0841f088e5ef401f96472fb244e497481b5093e047c1c780c3020e08d4c4f94e080db49a4277805d822a0b7202bd26909de04542b3848d24d204ba02ac4130092000c08c8055091a159c92988bd10924e2409c84ee80ab000c08c86312f7a16f40b680570832017402a83a480bb05b40b484ef023215c41ab83cd00ba58d426e80ae80bb0ac4b76405782d213bcbde800324a622f44249389085a015c8b5892f05625bb40c5405782da16f431887d700ab1a240b0404980020124209805509de04542b1857131321414298819f0bc615dc234405580920004b7492690ac5012602a84ef00925e74209405580021862024c0010afe15d493484ef29a20f342d980010afe06dc1799817316211f200fc2570e49002e0b993d10005000600096f909dd000600f80552f7a0004005804900ad000600f80550af6079420980550242007cc78803f00ce15ecbde848b0e860534bb980fb31ae137420399a30dfa04b40008617028901562bd840f00ae01b400f848b2ee614fc02e874309f20152000c0010a2a00dc15c82fa80ab055c29b841103ee0f0413c805505a2021a036c01f00ae002c25f84b50626066c29f82f701c2084a02bc01f0cc2104c646801f80ae104c08580570af601d400f800300da305a00fc01f082502260b58121007e0314cbe81ff247657e40c799cd2861007e207806907821394090803f0a7e62840a78551325a0314cbe97d103fe064c0c798bd339a007ca1840758216015c2bd806d00ea632c2424075af7a012c08580570af601b40b5981706ca5cc4c0f82c31b864a3403a98cb0a6501d60aa8b6d16ea144c285850f16220bec090870a80db0adc0c58441091a5cc427284730a09015e2bd810b00ea000c005840f05ba12d415b9389108e2114481924d00ae01b44dd841080db104420280b30175015e9c4884325c60adc01886df24ae098c9dd925b073e01b420481330fae0cbc26580572f5d01d608587432f92137427c85d700ea1e2c2d48089091a) (q (ReplayFast.packedGroup 6 0x129c03b405d8002004c5cb84b705f254ac1be805d05224d64000405d80ba0c4c00988a70201017600080130b7a4a0425398ea8027000425b80bf05ea489c05c802300c2004cbe081ae8027000400998eb0d061a1425384b7244e018400c802105ea02e4044805d05f22e5c058862d0626066cbbe8625334643ec03a84c701b616240498dfb00ef5054cb5807726e5024e3a88cd934221acc630408980ba02c487c405d8026026c00084b731d61a1491380512a56000c0368031272e20d49db95a501260544000806d2a56000c01880930626066c04880bf256a150c6dd87aa802701b404d8c8d0002004cc9f9181011201740364089800202fc0368013327e00ac04d80012a56000c03695a5108a4ccc04880bf21224dfcbbe80aa802701b404d8091002602cc8c08089000201b4a958003014e569487140a7817e211492680a7273e4242053c06d017e029a059cc8d00d9004e04d806d191a02fc8488001096e517404d80131b260004036952b000600c404891bb321e02ca009c0130196166c2d299ad21d9032e000952b000601b401890e302a2045cc8640138cda438c000952b000601b401880128137032c04d97bd236d026e00080cb0226026ca95800300da00c4085884325c643dc0a89187236e03dc0d9939702f64a7a085c001022654ac001806d00625c5487b40f7819646bccf391b6819702c48e180010ada026c25b9187172e46f406590f70222045419991c50f6e668cd0840cb800254ac04d9187172e46f425b811300da000c0a881170b4a05fcaa381b3235e4ddc97d93cd24be08a204dc0bf214a000425b82f90136032c18985c501ee069c0d483910dfe1d1c1438ea681ef3a5400082f5000212dc18985c501360be405c92f9000212dc05c952b02f6000c036810b049a131c2cd90f702a264ea04dc0cb235e000408f87d7023212dc1bb837b017e364c263810716c20ccc05c802100320c0404d83bb076603dc2b0855d2dc1047e0008119096e01b405f952b0006047c9e68d93098e444c86091dd0b36045ccee411f819646ba08cc001019660148d740dd8b7a05b4b0140cb817e01b406e80cb022702fc85240cb800201b40aa97bd0a7e0c4c2e2846f096e044417c80cb1d6619fca3840cb800254ac001806d0062028a009c1510025023ec21800080db000416a808f00da3f22047c08f2f7a5ba47e2812f011e0454089875101625ba47e58001011e032c08a8113025e1b74bde80b1172e5ba408887d3023216f42cd866d095a1edc08f8fc30f1620044a5892113f65d5c4fc412f8002032cb748b971f8d04667e285a315f21edc7e54115995e0002065c08f0196044600084b705f9032e000808f096e13140658459000254ac17a8341050a1242065c001011e0c4c45384b705f251c41c782d50195035606a8000816318a4000408f80025ba4058808f022a0bd408840cb80020c4c06584b705f235541c8411180022e5c18980cb096e06a40d382f9017e02e40bd862f2a3a4b9c6ac8d4b2aba3542058c08f2efa000404780b102320454b7480bf2a563de47e68fc702223f0a096c12d1ef104463688110816302c40004119add23f2a047c08f2dd23f12085c001096e02fc0854115add2023c6c98fc4811f000408a8b972dd23ed4231812f1f1605fc294808f096e04b42d293cd1f9a18a408c84ad1f950466000856d0c5204647e5866b0f6e3162097d6e9023d04b67c582451f85047e05f8f788233000425b80bf05ea489c05c802300c25f54157411580020bd4000856d096e02fca95920101720184d1281af06820cfc15d928482275ba47e641118f16000c336823f1f163ed49cf88d911aa240c46281170d264a9414e410d8e060d42085d201068202e40309a24820f0deca8940ff8062177207dc9ff142a070c50640db800254ac43d85990681034e06d80d3163a190459e40db96862c7c31b8b3e81a718cc31d8b1a816702cc88340cd8b8601ea05fd61f000102ce7c78c8d21cd02ae8c18c8d1f89026e000952b000646dc87b81171272470a046d235000102268c58c8d1f9902160008061033a02d203dd935000101d603a86d70dba444203ad10d0da6442a036cb03000101a630485fb051d017e6e6805f0dce453a02fd8590bbe44a202ed0e3191a43da02bc51915d501565b78ade8093142458b4025943228341938a02802f0004bc899a10b0222c200ad7bd1f15003625e865e8003005c006800132ae13bc2088b550826009416e8015059a0124c65840f0566015c1e04025800200342088b55004a104a00bc00132ae13bc00a82cd002e103c0ab800d08221a1c066848f01f6069409a8e830a3e064200bc00d082200043438015059a03342478e090242021cafd917e802b2f94000400d801a14dc00b957b002a01542098313096a000433a9631002e1f349bb85f303364f14a8a4055896a005c9e684b50002005c33a8059002a18c45cd8d9300aa02349bb4055835a11042258c7d0dc61d445ec4015802a005c000867532ae2eac2774017801a14dc00b841300aa0b3400b863109ca012402e840e80930004cab84ef09ca4ffc45c924d00910176000995709de00e433a84b52f7a249c21c840515f651fc6564055859a015402bc0010cea12d44c580570f0a32aa02bd7bd0002655c27780391876167421c4055859a0004cab84ef09ca) (ReplayFast.packedGroup 6 0x342ff84b70bf6003c001801700f2095c93e978f0912175c05285ed1ac64db429a40938002010c29f8007001e12240db85c32c1d001e021800f0036000c03c801724fa00342fd86310bae1f5c05d84dd0b56045c12b9381106a20e443888c70a3a105c00382b51f9101e693e978f1f35010e021927d2ef63f0a023c8472f2a210a021d78f0036005c001800d001e175cbbd86c92255005e0008013002e45ac3ff84b7091262cc93e800f0036000c05d84dd01c63ea400980ff22c5005e009800d0bf6459cbbd80430fae49f4006978f001e06dc2eb80473342170cbc7800d0bae003c93e80432ef6005c023c013223e3ecc8b982b902ae011a021d27d001a17ecbc784890bae010c97d80131f5645c4621911880870034007801b0006175c2d680430062568c4238903229204c40008013001a17ec007801b000600c4ad18845249a03fcacf91772d964232021c0130002003c93e800d0bf6175c7d89149120249349cf8f75017613741398bb5029e20dc7d6400f808605a4007406180264d1c7d4400f800248d400d80030912003c06580130086122400d8003001e01e47d4404f98063034286850b163e30146114043adf2010a024cb370e523014024809301562ffa021c01b0006003c7c5401b800212dc02d848b0086020cbfe8060801f000400d800f172e019c00680e7009e1824b40807881cf6014000404f8002013cc9a40d381a614242868a1481a72b9c28b8a12809f0004006806700f2098cb40804f01a611e430597bd096e38ac2e0925f0166088c8e08c850ff207740ed86e105da28e48e68ad70a922bb2069c0012f7a12dc006960f090217042fc925f01662b4c8e040798002004cbde84b71c56003406980e714ce0224946927700f2283a073c00100265ef425b8e2b001a11e407b8089251a49dc14983b105da0bfc1928ae881a70004bde84b71c560034069847901ce03de5358a690a1214342858a6d140629d42e08c0e81cf004c04493b5251a49dc18240d38026299c9da8a82801f006c00685d7001e18241a6931f01a6210a007d0f7001e006c9c48843069a00342eb80d382964322007c00f30360002007c00d0bae006c00790f88037006c06f8001096e5e4c006830d2552034a00dc0130036436206fc01321b1006e009800d0036037c2fd916681bf000465780132f7a037c006925f22c6000400984b72f7a02cc8b587b73422459206fc01322d1006e00991690002601400080132f7a12dc06f808b001a175c07385c122c20004009803100ce115c00d908522ca05540f8802f222d03a6009916281cf004c8b580b301c6452447d91630da627ccc3740e38026458206fc00100261a1cbde800d0bae12dc24485ff137619dc8b580b30446458400080132f7a022c8a488fb12024934d0680df1c9a056c84440df8f1661bc3db89fa81a75ef449380b30d9e0002055c50d181501d69d58000801b52bcc0b8013015645940008013096e01ec07385c10b6e5f24147800d01c62e64ba280ab009a4dccb978b2f06ee03a41c980d309f213c440888150e8a1f5c721800301ee02d401194e701be4db4a0a877f055a01d408b90c521c20af41cd40f782c6041a074c001041a03a4c2e80b481cf004cbe4828f001a038c07399a31731039e05580dd80264592055c01301ba5f24147800d01c601ec5cc80ab01bf19ec1a58811341102ae00997c9051e000cb4080dd01be003403d80e31732668c2e080ab21ed038e000989d0c5a018c90040df80260374be480032d020a3c00081b7000612dc08b8a03328e04a41dd89e481bb004c00097c900065a0414784b7225e037487a81171406651c094937726e649d406f83ad235a3f1c0ab820681bb000400691bf00f612dcbde85c1086646d45f491c081b7004c72240d985662972060c013222d029e00996810c3a45ea049c5170a222ff203ec001096e01f2044c00100c608ec900400d8002004cbe4809333420034c0d828e801b4c3400095650002022400684b70126668449397c9000238ac00180c1014e0002060c0c100ea3e82065c01319263f1a024cb1500922c62006c0010112003205fc65f000102ce0008ba5085602e2053d799014d02c61c78389035d02ae36f8a7281271a040008351012612dc2e080890ca9024e0008093014f61ec9c3409b800219f408640938112024c2e180010aaa25ba049c001096e0224aec80d88113005cb7c8001002601ec2db93732f32241cbe4804d09e213e404980df01ce0604b2e80890002632400080132f7a069c18685b7096e026c00083bd014e4d941878390814f1d243a38b99190a3aea04dc89708c20df49b2858b1161024e00080130b6e5e642d8871f2f7a12dcb8c8093013602ac053889729d502ae00989e522c9026e0008093034e16dcbcc85b10e3e5ef404d887b02520df49b2858b176e004c8b580a795662794557409b800208349804093802600040d3830d096e2eb46699277339a4d9410683510b0602d2044c02f051d01de9ce800080eb5a040fc406d80260ffca75840080c3000400988e50086016cbad97c90e860e340409221042e038a02ec01321ae0d347c4401380022c0c00083130026229c25b82f90222026c03681e500ba3964a3880dd0cfd017600084b70026044418988a72f7a38ac02e82f926f2000402684b7244e63ac34286830042)))) (q (q (ReplayFast.packedGroup 6 0xcec7281e303ce032c091937900ea018c07f402f836e07840a58153028500a67e6918b29a2470200dc67b0401005e0038017003600bc02d803f0e365a946aa8fb51f8600a47e3945f09ca22e4463819b19d23f2c7e6983923f63f22017d6f90006006c00b80071f6a3f0c017801f1f1500be00d80171f86001c7da8d531aaa000c12b803300f25ef40008fc50af204547e680b30b3e1394abe8c3b117222f43c288c7107a1474037874d0fda1f6402880b70c462d1c61980b48037005c934801b01ce3e2a00dc007002e49a47da8d531aaa01e400d8029000655c44768fc88053123c0cf401b800e005c9348fc704b206dc0fe807900363f244b48f790052044c2488b130eae3f14cf0817f177d00a603c805b034e4f347e686e3086e131c50c80f91579006e0038fb5307255c47e581e50005005e00380730006063c1708017003602342478029230a00bccc69186805f001c03c8969279a42448c586e3086e16bc1014029802e01cc001801b011a123c15980792c9a209ca688845237a4ccc4b481b9214647040a89698803701cc0018191002e01cc001817502f60acc003898f230216ac072401780e6000c02d803f0e3601e40d38175006e0acc0fe8007002e006cbde81b3032607240fd812101ee123c044812f05820eac0149181230642442ce82fb09ba03b40e88b3280535ef401b8029235a428c8f491b4805307f4044812f0756001c3f885e1029e32d407686f50e6a223c082401b802e016c01f871b031e05d4159800721e2438c6f59733091e43d43f8922d030e00a200bc05b007e1c6c0c78175056607f403c801b002e37acb99848f21ea1fc4916814f03d22dac43e820503d5006e00390e3002f064c2de84c3011207c49ef40138b565694072884302f64b8c10580b4801f05c405f400d836e003c0de8ab9001a2852007ca49140200360ee83b30269001e00980072df202aa003c0070036000c00b96810226003c0db800d00f200bcce481ab2a6204a49548a6507760eb4538843714ea298420b86390f7500be007801b0006001c00b81132d02622a00bc01b005d004e00380130036000c00b802f2d01005e009801b0006001c06e802f0411004e007801b000600c45dc80170026038a00bc0170026003c00d8079008e13d4003801b001a044c02180490b76497c5f181be808f13d445381b713721a9cc0a4017800e0374009c00f0036000c0188007001a01e400b804d25f613d40239381106a4edcb4d806900261814024804f0b6216ec0a491bf0866319c53886ab14f101a600391bc809b005ccf38047002e13d4007801b000600c40db800d00f201a4026810f00e220d441d93b711125a6c35397fb01d644c40578bcd05660624a588151218103ae27a85f30c0a03aa026c017009a04da075d3c529521d9a026d57f009a13d497b800f036e01e4aca8177071e0e2407581af004202d209bc0172afe013427a800700d200340bb965f01d60da401380c30c1e1bf42e681d480d3011c00b84f503e6605400685f70c1613d4026800f036e006c03c821f06fa0dd49e289cb0951011e00b84f5009a003402180470a0e4dac10c967a808f679c00b4043801a01e402384a90b9a010c27a80071bae54a4a8c8500808f14ac3a9404389ea003403c869d2a3207da00bc00d002e17cc304800f0036000c0188091036e175c0218e8122560acc08b80470312189c2a14043801e006c38c8002802f005c007801b000600c49c08835276e568c8d740178036000c9c4884325c64e040074007802e00342fd978f001e006c00185d7000e045c5ed913100d2006c001800d0bae001c00b8043001e045c5ed80312b4621149998157039e5e3c89a87ff225901a60038017056e010c09b800e8027004c034400182b60002109c679000108461b18000841f18ac000420980260a7a103c62500010026004800084071924000420186a200020ffc67f00010426084800083f71af400041f992b200020fbce2b000107560ea8000805f004c01741f580261b020f8c01329c107be5b1800083db2ab400041eb96c200020f2d4d70001078600982de81f3004c07c41df8026330a0eec897000107263c38000838b4e8c00041bf802645aa0dad99b000106ce43c8000835b004c83741abb28e00020d4d92f0001069ec9e8000834b1dd400041a3834e00020d0d51d0001067ec5b8000833b624c000419ba60200020ccd4710001065e9e380008327373c0004191affe00020c7d33d00010636b888000831757640004181861a00020bec837000105e697c800082eb4fe400040b7816e00020b9c1a10001018e031800082e312f4000416d802642120b3c0131f610596009916682c3004c870415f802645da0aec0131ca1053600991728297004c7d54145802642320a1c0131ee90506181800082730c2c000413580261182099c307000104c60099152825f004c146411f80260a4a08cc0130515016e02d80008227004c147411180263e5a086c0132235042e009911e8203004c86240b98172000205ac0b5000103fe900800081ef065c00040cb8332000205dc0131f6502ae0098fa8814b004c7c340938976000203cc4b70001001e000800700f2005c93e800d0bf617fc00d80030bae12dc04980bb09e202947f48d6b1ad214d430993651fd5029600080130086006c04980bb09e2) (q (ReplayFast.packedGroup 6 0x139457190a8806b00240db8169009900260b480351f9200d48d78035006201e402b800900b6056c05a80f71d2a0184094806b00e2021a030c05b0392018438b8093029201040694061af7a00d474a807900b6069c01c803100c601840aa81990292028c0af82b32281018602d81c901a2024a004c4e5036e001c03c80550012018c0658061128a2b1202bc4e5006a06dc00380eb00ae015400486110102029c53740eb806a6454272803100f2018c065892d00c206740a78dc9130d034603c80cb00c600c402d8149039237240cc409b8cea026c0754071824e01d201ac0d1006a000403840d180f200d4000805b016a03dc0ad80310292036c03a4035806a13940db803100f20344162809100b6056c0a480b501ee03bc6aa807481df06dc01a84e501a20b14048804102920adc069c05b039201e40d384e50062048403f8089174606640aa8dba81a300d427281b702d201c4048c045056e0152038c68700ad01ae0a1813702f1015e018800700f2016c01f812100e2069c03f81290112048c0974055ac6a011201ac1b7012200d40b48044806b3a04031809100020adcb1a80ef2712210c9718035006201e48f6805500ae043c9bc806b00a2069a02bc04b00f25ef40fb84dd01a61704078802300a2034403582eb00ad03c60d380b503a22612077c09100024e2442188b724a646b2048c15b017a04e48d84071807e04840014055836e024402680e731ae2b3c54182c30002593442192e3108e21d4c65963500aa209c370913e80ab1374000913b02d603ca004c16b0002018c03c80cb01ce018415b80912f7a00c402a832300124ffc5628a69117a197441e81f715c201c42898ad6801313945cf8ea70011015603c8acf03ee2ba456f805509ca197432b8a53173d0186018800700f262f40918198809b0114000804d000e2514046404d8036147c33d80350b8e039c03d859b009a0ac415986a30f0a30ec895404da99a175c02640459f16000400a80610d5201140038115009e25147e296eb1f99032e09980cb017101860228fcb000e25149084045806a00c46aa8fc501de14842ce957d09ca30ec45c8785249a01847e5818b030207bc022837b1f92099c2e0844c80c33f14077957d1172493445980350b3a148461d878509ca118c03c80f11f92045404685c701660d2c7e680610cb60aaa078c2670daa61bc2e089ce81df039c7e140af806a02b62d48c3a808b0454056808d335a147c338859b1876193c0574015808a0052057c7852b6501cea28839c808b5ef4000834d2c6a364c27290f0806301ec01880e70b760dfc2d887070fa20dd409a86f90ec22edc74e403181de0114039814f000e653437c8375006201eccab80af2f7a17040ec85030ec20bba057c37507064b6c50881171bbe24b46a3403181de001cca6804515be01cc453838106ea00c4162811314d2050419183eb150900c60228073029e001c0188d63125a39c2018c8a7000e65340228adf0dc21b540778073029e00c401a892d1aae359c6b480a3123e356a018c8a7000e65340228adf0dc21b540778073029e353c72e80af1cee00c4178891f1cc9011602280ef80b600fc38d4045800e01ccca6837507060d3c1aa8045009603bc96d81d900f50116003994d06ea0e0c1a7835500f203c496d80ef0032011405a817b02ca13946a7813d1bbd05964538d571c3606546f740f182d601ce003994d0e0e0e041ba870d069e01e407897bd02d206a4c9680ed0a7a0064025803f021e006c05a811303a601cc0a084e51d4a355c4138e1a8283229c56f816514d103c6003994d06ea0e0c1a7835501da03c496d803e80c7018c0a080fe80e7229c6a780731c1505260208127029105fe0928149829201fa0a2cb87028905d602d812500f905ce03c85272aba054c0bd956f00b602d20b8c3bb25b505b687586d521d905961938ab4825b001c096416187664b6a098c041026204a4041415b80f2016c05b413b80b600fc09d80b6823f016c01f80b5016e04660418c330005019e033811e8227019c08c408180ce044a001c0810005020e041800280ff01fc0014087810e000a093c1270005047608e8002824b0494001414984fa000a0a1c289000504de13a800282630a040014129891e000a090c121000500f601e8002807f00fc00140418082000a02dc05b0005048e1be81fe82370d3c0ea40d18cae0342082c0072241036606c800081d705c4cf440e98f760002049d859217101260628048808f011c21940438126010a072c093040d038e049826881bb156c0c240d596fe0582040c05b0101020e02d808280ff016c03f40c38322046a060c093263902fe1318000815f001c73a40a5800e3962017c02f173e007cc338f7280df02947c982b51f0900be0178b9f02a6007c7b94069876204d2027c079041e1a143bd82008093008406181ea808f09541034001adf20002021c5810b1a1afc05c40018156010cbde80e9008e010c01b803501b6038c00080a302aa05b2023c0e70087019c03c80370092036c06f804302ca209c060804702da5c4c02c808502e65f8c4de99c90b32173406a4047806e012406f81512ce624b442284dd26664dfc023404d8cf60b2c3504049806e038c1a280de8087045c01b807912d2010c0b681bf02a216bc49699dd09ba011e43080e8808706e401bc0070261) (ReplayFast.packedGroup 6 0x2dc1f683eb07aa07b406e87450e8e39846a88db702aa2bba06ec45100f207740188063033102de0ee81db03ae03e410680b4816702ac560405980b2010cbde80790fae02cc642800d00865ef43eb8079016601640048037011a2cec05b80d992ae29dc1938ac0816f1f5cbde8079016602ae4ab87f50fb62b0a02cc04300d200c400387d700b21d1491782cb001a0ddc1bc821280b301640214077801a2eea02cc7d700f25ef405b8bb6808701a4164804280ab01ac654404380ee01a4055992500aa016406c804301ba03960008437157903760068007002a3e2c24e906b21ca57240158b768087000400386e1008610dc00a90ea80871f5c56087db00862b0a06cc2cb00d1016600680070fae0fdc1f9805925be03b459c80dd00361bb202cc7d701562edc1f0877100b101563eb80430fae01ac03c805b00aa02d2035c03f006201e43a2806b018304a408f40558ffa160c02a815a817f003437886fb0f6502ae05f800d0fae170c00380790ffa02ac39392df295648bc1fb83e106f603b410681eb33a213ea05fc0790fae02ca05bd74b18a202e2055c0ab15862b043ee8ab8815702ac58787f715f102ae3ef87eb15ed028651e8a2d0fbe28ea03bc06900f21f5c1f5806100ae0f941f683b5076601dc05080ab001a1f5c2e1808700020f0c0c182570b5e4322055c079009258b2050c7d700d20fac03c8061076a0ecc03b83e5041a1f8c03c80b501fe160c6f9407780f201841d983d507ca0fac03b800d000e03b459c805980b2039203bc00d00f201841d983b503be001c2e183150e0a2ce4b2b406b8eca0eec1dc807e80d301ac0348a9280d701e43eb80478166010e03c8047008601ea034ca8d0fb61f843f48a91151e204c540402380ee008c0cd40598212066a006c1770019013e0039186801b01a4006805901ce01e40d592db075a0ddc0b0803107f2100c1028dbd009207ac836801901725b84152804e80d3003402c80e700f206ac96d83ad06ee058401882051b7a02dc8368049003202e4b70829b30ee013e2ad84a8801b003402c8117009d015614d8200809f015493480e700b23e2c01880070586013c03490ed040a003a034cf8b00020054007835721a5013e02c80010062039c5f286a9040a013c035806906ae4342035c6a900b2000400380e717ca05b487397f7079e43ba034c06900d5003602a80a1001a0fcc504400d8142003402a80ab0c621ea402c800107da283450780bf1436197401240bf80b2000400380e717ca28643fd90ef222655c40d840ab8f52039cbab8a1b07da2834055910f0ff62862055c059017e280c040821d142e18fc50c40a180aa287499b80ab14120f3c03c80e700b202cc50f80c101422832060c7690a7e0e543ef824881574cdc50e800d00aa01e429f83cf016652ac50f8a1b0fb21da4389879107ca24ec506882f0742571a006c05500b2000403c80e70a7e0f3c0068a150b6202cc50f80a1141a10dc0558a1d0ed203041ed94ab1416286c389844281830f3c03c800d142a16c40598a1f015628743b480590002039c02a80a1141a10d421b853f04922822055c055001a28541f9855d01d90286000805700c20ed41f283ed1406286c5048a1d017e095cc83400d81ce0f3c4ff805500f2166c0e180fb001a0fb40308c572736041a02ac0a101560304077805901ce038406c80eb06ca0164000800700f2039c863801500aa0f3c26e94ab03ee0c1206cc00103fa095c06c80890756044a077c05901ce028405580e10002030403c8a7d079e03bc0fe825701b2022402b811301022a042018377077218c454784170a361f945448a930b62277a077c0a10156030451280eb14fa14fc1cc8359112a218c0ac812b01de100c3d780f10ec22a3c28d8a89072e3052078c07901ce01640788a5d07722a3c289851b150e2a242d88107038903c65408001064e2a32077c07901ce01841da8a8f0a36144c28c8a89150e2a142d89693038903ae08b8058815702ac50240c181ce016406080e1822e3e2a060c0590002039c08b834c8157016400080ab06462862055c05901ce280c1e7800100f2015c5068325143101660738058814f02940cc405980620f7402c805b00f202d405380aa80b3016c03c81a7016a016406080a720d9030602d8079016a018c018852b018204940d040d385720402068c34d00dd02de05b81eb053607e2055c0ab03d501660ad85b100f2016402d8079034e02d40f5906d0157041c1c7810302b600c403c805b023e00fc0d2812903ea01fa053c15b00f2016602c82a52929026e07e92da812741b40978087807e01fa038c1df02c101ae6c9803521e501a601a839d108e240c1a686d530a21e14336963509ba20fc231988901c1015601a8045069a0152030c1dd0269015e0ee8068809b00fc090807e806b039c004d7bd00f2002408a80b3006a016c06180b5039205ec04d96f1009a015c8df8fc709ca01848dd868d21650186272859d21464704acf95510cc5015e05e91ce809b002401a97bd00b607240618079022a02cc04d804d017a46c2026d7bd0012045401a805b0392030c03c80b50166026cb78804d0b52001c01f812100fe022400d851f00ae00e4b00814f23aa27a437d86f3036a32d202bc121007e01fc93197bd00b60724026875101563f2c7e286e327dd01368dd8fcd0b3a))) (q (ReplayFast.packedGroup 6 0x1641bd837d024a0d840438cb5052a058ca7381eb0b6e00fc0ad805b0062038c38780c70546220202cc00d0096001c00991fb0c22056c09c806300f2016c05a803f2df200c400581b7025e1d8c03f989d023a289c02c81eb2e12147c5cc823d1ac25084737405980c600c403c805b016a056c01f804b025e01fc5138013085e16dcc76404b802600c4003804b23f6605c02c805b02b604c40bf81a50de2634a02cd81f302e018c00991fb00b2196c0464059801a004c0038079001606dc033998f076e23fc02485b7128a002c63a8a0e808729841938a9e8053000453a83271609004e00896f91f9a003400881bf0016001c023804300ae44a4159919500f200a408b8257002500a600881bf0016001cb7c80470086015c89480550051015e008800d037e00c403c8345227e53448e881950181015601880790181011e0088e9e80875cc400580112df2001c021918b002200341a291b28087003400880071f823f5c0b98f828083045c01240218f461cea004c0092315002e0058021001a0044004803b800e462a011c12103cd0086005842f0042008a019c00d232e16748c7402f801a46642ce91908047170401898ed006500860b5800b80165be47c5400b8032003400580df00e643c2005c0190016056c01181390041008e24380de8043003405e91028017002c7c5401f807e016c0bf81a48037016c03c80b502b600f404f809d053604fc2544019800e438a00ac37d071a044a008c04305625b6c021801f056233b4038806500860ac4011801f0036010400a814f0032008406e802f007600e42728011028900be06e8043003e006c020806f022202ec0b384e50bce09ca010c00d00f2016c05a817b0086007c00d804101a22e7c02e8173014100660068043003601c4032801f00820004068802f001a010c0328071008e068c00f801b008200040688b9f0b5a10dc01880790566017415b937502f638d483f810f016a02e403a8ae3004200641b09340808f010c00f801b00820004068804705660adc8a0861f20fd011e006801b0086000400f8041005e034200ac07100860ac4011801f0036010403c87d7002a10cc023800101a201640068b9f02ae029a023c00d0086007c00d804100f21f5c02b85c300a90056021807100ca0ac401180470086006c00f8041056201e43eb8077016a069c0bd806d002a01ac02b84271909015e03080570766021a00ac00d0086006c0008015173e0174053c15301433dfc15a8f7280ef003402d8001002a08445cf40478fae011c02cc043003e006c02080790fae331c02c80a080e3010c158801f003601043eb9911079204cc0b1806c80d3003406640658036001c06c4041801a0ac400380092df233b40d6401b8082019402182b1006201e403180cb00361d1403881990772089a00dc7d7008e007c00d8c848083019402182b1003e01e43eb8041008e3214030805719710106032804305621f5c02081f3295608b2020c7d700f201640208001003e010c3eb804701660c944ab4065803e1f5c023801b00ca01041108069000101c63a283af0331019602182b100ca4d3c00d87d7008e52ac5db406580361f5c0238064803700340318043056249bc018800700f21f5c0ee804b00e2015c1d897bd0012066401b8d510df61bfc0ce82b70a7a006c7394071801a01e40ee87d700860ac40318031269e0ea40308009014d007e01880430562018c00f81f300e20e1c1c48377031901c602182b100461f5c94c801f015601e43eb981f302e015c032d2bd176d01760ab82332bd5007e02182b12db6007a01dc0d301a9007e00680430562008c3c2805d00ca007c05d8111029600ec272807102ce163cab040718036147c056401f801a019402e80430562008c05587850fae007c00d851f00ee00ec0568f8d1faa1b6c05e80e101ca01c450c4077801a3e147ce8fa50b5e10dc27280af0db6152c06188d9100a44ba00fc00d00ca017402182b1004602ac3c28031000e01e43eb80a9017e01bc5cf80770b5e139400f8fa31f4a039c2a9827311aa324445b957d0181039e006814f02a63dcc73f970907921ccc2538448803f018c021803100f200ec00f82b500b602d4073814f02a63dfc01f80c52dc2065a073c4e50b5e55ac2a9406580860ac4011805d01ce03ac055878500ca000436180dc81d7003400387d7015201dc0558785008603ac068924f173d03ae006814f0fae00040f080dd02fa13942d485c315b1039e02e803900860ac401180ab0f0a00c400d851f01d6039c006867b0f0a0ac4159834d249e054470f868f20f103ae01c80ab0f0a010c03280e7800202b406ec00d017a0532032c00d05660d34af5924f108a44f499981cf0179017600680ab0f0a010c00380790fae00dc02e81ad086e006c05b82b3224616bc07a815700ca016c2e18583016902de0038fb4815700340218007001202ac05b80d99f6a00dc02182b3020902de0ce800d0fae00c4003807900c602dc010801901b21eb400d96b118ca0f8cc9340d9801a2dec06580bf0f660664397835e816f00343eb806300f2032c0188007016e02fc1098198816f003403c80b501ee2dec03180cb2f7a00c400d96b10a7a0f8c37f84d927e502ae158816f2855011e03c804680d302ac06c4059876a0182021c00d00b201a43eb807907ca010c004800702d2) (q (ReplayFast.packedGroup 6 0x1c0048031011a012c2d2800a802f0054002800f000e0024af58845249a007c27297ad247e441c2f390cc802b002400796f9000a00c400a95eb108a4ccc06880330181005600280150002001c0078039002e04e406e84e50036028c0af401b802a000400380050272037415c810d0192042a00bc0010022005c05e819b0151005e002800f000e00e404c8845249a1394bd6923f021a179c0af400d810a000a003d9250007000c00b8001000e04a4c6b97e901620152003c0010006006c2e08007029e115c01140078036001c0078003006a5ef4017801c800f000c006801b006a5ef4033800700a6167400e4007801e0014b7c8003001a006c01a80cb006e5ef40c4884711120084003801c8043009c36f98d480375be40078005004e003400d8037019600ac010808900ba01fc12c96d880435be40078005003600ac00680198196006400fc005006216ac01280968037005c0108001001a006c08392410125006e00a8003000a003c000801b001a00fc0d185b700ea04941b08087077211ac26e93ff117a212400f80b92bd5007e00780ad30b209aa00dc017000600341be838d025e006cbbe80b080370004026400d80360294006401b8036007c0148e8f001900a64978004803f001415b80db0019006e00780050036003403b80b51b92057401a81730699006e002800f001a01dc05a8035012a37fa006c0150002007a002c0032efa00340028fc4801b00540008017002200f404f829702d2006c43e80c2800b02dc0088015000200c4007802100ca00d401f8049005a090401481291aaa004c043800d1f8e3f240428005339a5852014c0150002005c6aa80c6804b4ab4005400fa3f6000e00a80010006011c00f4003801e000c01d803500c2013c02b4003800200a4020803f002a005c0008027006200ec01a80bf018e020c0018043004a026c126810f0566055c036888700e50106000803d013a027c00180cf00f100a60008029007a0112014c015027200a433d804100f500a6000812903fa00ec05f805f00520acc3f788bd10920142014c03b017e02ccc1c802880a3593401d4041802e00ec01a80410155011600a8017007600d404f8069053601ec020c583040100ce2d5800a806305ec00b402785c20052010c0110175005e0088040802b00040ad401180b60006000803b002a00840008011002d0086000800fadf201aa000c0152df2000400b800f0042139404840218042003c4938018801f008448f81b7001d0086bbe96f90002005401380b7006a01147e58021022e1b54057808502c22862013c001002e00540459389056e20fcc65806f1b7e0202010cf8b016e005c0b98f78802f0004013801700420002013c067006a018a00bc01700b206540324021802a005c03282b700ce611ca6640178002005416280672ae2016200ac0150042655c0138017022e16ac05b957d117222f4999883d00e25fbc0bd80510081009ecab80451f1604540134007800e00ca017c007005d007e018801e8197001c0d640c78062046203cc0790275012603c8048801b0034096408580f20212008c0110d8902f600680bc80570034003802a818701e40f540c1801a2e7a05fc011037d017e003801100bd02ee03c81a6817300342b54075806201d2005c00b039502d60068ea6816700447f440af80162af2056c0070c2102ae00685c2815300340a640a7801a4732050c00d1d51026e00680111d59023600691368113003400391908103001c8c1403b802200ea03fc00d000e463a03bc0071ce501ce00581c680e3002c0e6406f800e4622036c00b065101ae0088fcc80cf0034003918080cb00347e14063801a43c2030c01121a90176003800d22450166006912a80a7001c892404f802238ea025c00d2195010e0088e00808301e405a402980223faa013c00700223f02012c0111ad5005e0068025006a00047e190f124e2045c00b912a804b001c00699571f6d008600a8021002200348fd91b28043000400480530016001c00480f521c500260068007002204540044015801a002c0278035002a43dc07a91ae802b5be47e44013807e04740ba400b8096008400a80810002002c0db842f00b2009c00980610085004e008804b00420054040842f00020c7407496810026001c0128029082e18e44f28a71028e2062012c021009600540408059004e10bc0058001063a5a0403c81b70532298c02e8025035605c200ac013008247ec00a406186c20fc455981bb03820afc04d80248087010c0004041802218c400580210096004c04481130eb60d841db8041082e5ee2020c0210096022408983b7102e002a00ac0070096008400a800b000210bc0208011004200040318327085e002c18e8059004e0a6c14b863100f206dc0d5811b02e2018454f4063802210bc005802100020c7402c802705360a6414b863100f206dc531805d004a06ac08d817114c2018620b802880bb008402c802700160004218842f03822acc1f883f714c2315453b405980020c841928a72804f31ec0004015802a1852010c04b000e008402a80c302521d24c81402180f2016c05a803f02b6012c0098031000e10bc8fd80630c22016437887a306d261dc02e802701ae21dc3ac802080bb00fc02d802d02760a841fd4059801a012c003801323f618440ad813900f2016c01f800b036e) (ReplayFast.packedGroup 2 0x4400189c5000a0024003814f0002055c6f5800a8003001c0a78001017a002c04780a08017000c0068011000200fc06280132bee01f2003c00700165be400780090031002e0338007801e001400095eb1086211445b9333002a005c00387f1249602d402a80a6800f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40263 : (runProg 6 (evenMask 217) (s40263,get4 s40263 0) p40263).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1.H3 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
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
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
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
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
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
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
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
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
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
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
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
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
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
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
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
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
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
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 41, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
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
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [24, 58] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [24, 58] 0 1 (by decide))
  have Z5906 := (m.poolC false [23] [24, 58] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 12] [58] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 46] [58] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 51] [24] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 51] [58] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [58] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [58] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 46] [24] 0 0 (by decide))
  have Z6151 := (m.poolC false [6, 46] [58] 0 0 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 51] [58] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 63] [24] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [58] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6239 := (m.poolC false [12, 17] [58] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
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
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [58] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [58] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 45] [58] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 46] [58] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 53] [58] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 63] [24] 0 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [58] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 46] [58] 0 0 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 51] [58] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6669 := (m.poolC false [45, 63] [24] 0 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6677 := (m.poolC false [46, 53] [24] 0 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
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
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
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
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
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
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h35 h36 h38 h44 h72 h74 h85 h94 h99 h102 h104 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s40263 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3285,Z7068,(R u1 Z3 1)⟩,⟨Z887,(R (R Z4734 u8 8) u72 72),Z887,Z887⟩,⟨(R u94 Z1551 94),Z5385,(R u94 Z1551 94),(R u94 Z1551 94)⟩,⟨Z2582,Z6348,Z2582,Z2582⟩⟩,⟨⟨(R Z189 u72 72),Z3536,Z7318,(R Z189 u72 72)⟩,⟨Z1031,(R (R Z4802 u8 8) u72 72),Z1031,Z1031⟩,⟨(R Z1760 u102 102),(R Z5747 u120 120),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u101 (R u85 Z2742 85) 101),(R (R Z6580 u35 35) u99 99),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨(R u91 Z548 91),Z3814,Z7476,(R u91 Z548 91)⟩,⟨Z1184,(R (R Z4895 u8 8) u72 72),Z1184,Z1184⟩,⟨(R (R Z2217 u99 99) u108 108),Z5973,(R (R Z2217 u99 99) u108 108),(R (R Z2217 u99 99) u108 108)⟩,⟨(R u121 Z2938 121),Z6781,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z733,(R Z4176 u120 120),(R (R Z7735 u35 35) u99 99),Z733⟩,⟨(R u91 Z1384 91),Z5115,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2411,(R (R Z6133 u35 35) u99 99),Z2411,Z2411⟩,⟨(R u121 Z3150 121),Z6930,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3317,Z7092,(R u65 Z25 65)⟩,⟨Z925,(R (R Z4751 u8 8) u72 72),Z925,Z925⟩,⟨(R u91 Z1586 91),Z5409,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2621,Z6381,Z2621,Z2621⟩⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),Z3591,(R (R Z7365 u35 35) u99 99),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨(R u85 Z1079 85),(R (R Z4835 u8 8) u72 72),(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨(R u101 Z1896 101),(R (R Z5785 u36 36) u120 120),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R (R Z2802 u102 102) u120 120),Z6657,(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩⟩,⟨⟨(R u74 Z602 74),Z3858,(R (R Z7522 u35 35) u99 99),(R u74 Z602 74)⟩,⟨Z1212,Z4957,Z1212,Z1212⟩,⟨(R u37 Z2278 37),Z6008,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 Z2954 57),Z6805,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z764,(R Z4408 u120 120),Z7764,Z764⟩,⟨(R u27 Z1401 27),(R Z5174 u120 120),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2439,Z6162,Z2439,Z2439⟩,⟨Z3196,Z6955,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3373,Z7136,(R u65 Z64 65)⟩,⟨(R u91 Z973 91),(R (R Z4769 u8 8) u72 72),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R Z1632 u30 30),Z5479,(R Z1632 u30 30),(R Z1632 u30 30)⟩,⟨Z2660,(R (R Z6457 u35 35) u99 99),Z2660,Z2660⟩⟩,⟨⟨(R Z429 u10 10),Z3663,Z7396,(R Z429 u10 10)⟩,⟨(R u85 Z1125 85),(R (R Z4857 u8 8) u72 72),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R (R u104 (R Z2058 u102 102) 104) u120 120),Z5820,(R (R u104 (R Z2058 u102 102) 104) u120 120),(R (R u104 (R Z2058 u102 102) 104) u120 120)⟩,⟨Z2850,Z6716,Z2850,Z2850⟩⟩,⟨⟨Z656,Z3882,Z7558,Z656⟩,⟨(R (R Z1252 u72 72) u120 120),Z5044,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨Z2339,Z6038,Z2339,Z2339⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z6851 u35 35) u99 99),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z789,(R (R Z4576 u36 36) u120 120),(R (R Z7793 u35 35) u99 99),Z789⟩,⟨(R (R Z1469 u21 21) u30 30),Z5213,(R (R Z1469 u21 21) u30 30),(R (R Z1469 u21 21) u30 30)⟩,⟨(R u104 Z2481 104),Z6272,(R u104 Z2481 104),(R u104 Z2481 104)⟩,⟨Z3239,Z7000,Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3451,Z7169,(R u65 Z125 65)⟩,⟨Z1007,(R (R Z4786 u8 8) u72 72),Z1007,Z1007⟩,⟨Z1657,(R Z5581 u120 120),Z1657,Z1657⟩,⟨(R Z2695 u120 120),Z6548,(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨(R u74 Z499 74),Z3754,Z7431,(R u74 Z499 74)⟩,⟨Z1148,(R (R Z4873 u8 8) u72 72),Z1148,Z1148⟩,⟨(R u44 Z2119 44),(R Z5870 u120 120),(R u44 Z2119 44),(R u44 Z2119 44)⟩,⟨Z2874,Z6744,Z2874,Z2874⟩⟩,⟨⟨(R u74 Z702 74),(R (R Z4008 u8 8) u72 72),(R (R Z7654 u35 35) u99 99),(R u74 Z702 74)⟩,⟨(R u94 (R u74 Z1345 74) 94),Z5087,(R u94 (R u74 Z1345 74) 94),(R u94 (R u74 Z1345 74) 94)⟩,⟨Z2371,Z6088,Z2371,Z2371⟩,⟨(R Z3101 u108 108),Z6880,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R Z825 u72 72),Z4692,Z7849,(R Z825 u72 72)⟩,⟨(R u94 Z1535 94),Z5318,(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨Z2557,Z6311,Z2557,Z2557⟩,⟨Z3269,Z7031,Z3269,Z3269⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3293,Z7076,(R u1 Z7 1)⟩,⟨Z904,(R (R Z4738 u8 8) u72 72),Z904,Z904⟩,⟨(R u27 Z1558 27),Z5389,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2586,Z6361,Z2586,Z2586⟩⟩,⟨⟨(R Z193 u72 72),Z3550,Z7338,(R Z193 u72 72)⟩,⟨Z1035,(R (R Z4806 u8 8) u72 72),Z1035,Z1035⟩,⟨(R u104 Z1856 104),(R Z5761 u36 36),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2760,(R (R Z6585 u35 35) u99 99),Z2760,Z2760⟩⟩,⟨⟨(R u91 Z557 91),Z3820,Z7482,(R u91 Z557 91)⟩,⟨(R u85 Z1189 85),(R (R (R Z4900 u8 8) u72 72) u120 120),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u44 Z2224 44),Z5984,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u121 Z2942 121),Z6788,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z744,(R Z4240 u120 120),(R (R Z7739 u35 35) u99 99),Z744⟩,⟨(R u91 Z1389 91),Z5135,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2415,Z6146,Z2415,Z2415⟩,⟨Z3166,Z6936,Z3166,Z3166⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3326,(R (R Z7109 u35 35) u99 99),(R u65 Z32 65)⟩,⟨Z932,(R (R Z4755 u8 8) u72 72),Z932,Z932⟩,⟨(R u91 Z1596 91),Z5428,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2642,Z6385,Z2642,Z2642⟩⟩,⟨⟨(R Z322 u8 8),Z3614,(R (R Z7369 u35 35) u99 99),(R Z322 u8 8)⟩,⟨(R u85 (R Z1091 u69 69) 85),(R (R Z4842 u8 8) u72 72),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u102 102),Z5796,(R (R u101 (R Z1904 u69 69) 101) u102 102),(R (R u101 (R Z1904 u69 69) 101) u102 102)⟩,⟨Z2806,Z6668,Z2806,Z2806⟩⟩,⟨⟨(R Z616 u108 108),Z3862,Z7530,(R Z616 u108 108)⟩,⟨(R Z1222 u8 8),(R Z5013 u36 36),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u37 Z2291 37),Z6012,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2974 121),Z6824,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z770,(R Z4456 u120 120),Z7768,Z770⟩,⟨(R u91 Z1421 91),Z5181,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u44 Z2447 44),Z6167,(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨(R u94 Z3200 94),(R (R Z6973 u35 35) u99 99),(R u94 Z3200 94),(R u94 Z3200 94)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3380,(R (R Z7142 u35 35) u99 99),(R u65 Z68 65)⟩,⟨(R u91 Z982 91),(R (R Z4773 u8 8) u72 72),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1640,Z5486,Z1640,Z1640⟩,⟨(R Z2671 u36 36),Z6472,(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨(R u65 Z443 65),Z3670,(R (R Z7402 u35 35) u99 99),(R u65 Z443 65)⟩,⟨(R u94 (R u85 Z1129 85) 94),(R (R (R Z4861 u8 8) u36 36) u72 72),(R u94 (R u85 Z1129 85) 94),(R u94 (R u85 Z1129 85) 94)⟩,⟨(R (R u104 (R (R Z2063 u72 72) u102 102) 104) u120 120),(R Z5847 u120 120),(R (R u104 (R (R Z2063 u72 72) u102 102) 104) u120 120),(R (R u104 (R (R Z2063 u72 72) u102 102) 104) u120 120)⟩,⟨(R Z2855 u120 120),(R (R Z6722 u35 35) u99 99),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R Z668 u69 69),Z3887,Z7562,(R Z668 u69 69)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5065,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2348,Z6043,Z2348,Z2348⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z6855 u35 35) u99 99),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R Z799 u8 8),Z4632,Z7835,(R Z799 u8 8)⟩,⟨(R u94 (R u85 Z1481 85) 94),(R Z5270 u36 36),(R u94 (R u85 Z1481 85) 94),(R u94 (R u85 Z1481 85) 94)⟩,⟨(R u57 Z2499 57),Z6284,(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3251,(R (R Z7006 u35 35) u99 99),Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3470,Z7293,(R Z162 u8 8)⟩,⟨Z1014,(R (R Z4790 u8 8) u72 72),Z1014,Z1014⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5674,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R Z2699 u120 120),Z6553,(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨(R u74 Z506 74),Z3775,Z7449,(R u74 Z506 74)⟩,⟨Z1158,(R (R (R Z4879 u8 8) u72 72) u120 120),Z1158,Z1158⟩,⟨(R u44 Z2131 44),Z5894,(R u44 Z2131 44),(R u44 Z2131 44)⟩,⟨(R Z2884 u40 40),Z6764,(R Z2884 u40 40),(R Z2884 u40 40)⟩⟩,⟨⟨(R u74 Z708 74),(R (R Z4028 u8 8) u72 72),(R (R Z7658 u35 35) u99 99),(R u74 Z708 74)⟩,⟨(R u94 (R u74 Z1352 74) 94),(R Z5092 u36 36),(R u94 (R u74 Z1352 74) 94),(R u94 (R u74 Z1352 74) 94)⟩,⟨(R Z2380 u102 102),Z6098,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨(R u57 Z3106 57),Z6889,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z830,Z4708,Z830,Z830⟩,⟨(R u94 Z1539 94),Z5338,(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨Z2563,(R (R Z6315 u35 35) u99 99),Z2563,Z2563⟩,⟨Z3273,Z7035,Z3273,Z3273⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3302,Z7080,(R u1 Z15 1)⟩,⟨Z908,(R (R Z4742 u8 8) u72 72),Z908,Z908⟩,⟨(R u27 Z1565 27),(R Z5399 u120 120),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2590,(R (R Z6365 u35 35) u99 99),Z2590,Z2590⟩⟩,⟨⟨Z247,Z3566,(R (R Z7353 u35 35) u99 99),Z247⟩,⟨Z1039,(R (R Z4811 u8 8) u72 72),Z1039,Z1039⟩,⟨(R (R Z1868 u99 99) u108 108),(R Z5771 u36 36),(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨Z2771,(R (R Z6589 u35 35) u99 99),Z2771,Z2771⟩⟩,⟨⟨Z570,Z3828,Z7486,Z570⟩,⟨Z1199,Z4906,Z1199,Z1199⟩,⟨(R u44 Z2230 44),Z5992,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨Z2946,Z6794,Z2946,Z2946⟩⟩,⟨⟨Z752,Z4296,Z7756,Z752⟩,⟨(R u91 Z1393 91),(R Z5155 u36 36),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2429,Z6153,Z2429,Z2429⟩,⟨(R Z3181 u30 30),Z6942,(R Z3181 u30 30),(R Z3181 u30 30)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3341,Z7115,(R u1 Z36 1)⟩,⟨Z936,(R (R Z4759 u8 8) u72 72),Z936,Z936⟩,⟨Z1614,Z5451,Z1614,Z1614⟩,⟨Z2647,Z6390,Z2647,Z2647⟩⟩,⟨⟨Z343,Z3620,Z7386,Z343⟩,⟨Z1095,(R (R Z4848 u8 8) u72 72),Z1095,Z1095⟩,⟨(R u37 Z1974 37),Z5808,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2817,Z6677,Z2817,Z2817⟩⟩,⟨⟨Z622,Z3873,(R (R Z7536 u35 35) u99 99),Z622⟩,⟨(R Z1227 u8 8),Z5021,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u101 Z2311 101),Z6016,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z2978 121),(R (R Z6839 u35 35) u99 99),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z774,(R Z4500 u120 120),(R (R Z7785 u35 35) u99 99),Z774⟩,⟨(R u91 Z1425 91),(R Z5187 u120 120),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u104 Z2463 104),Z6239,(R u104 Z2463 104),(R u104 Z2463 104)⟩,⟨(R u94 Z3204 94),Z6979,(R u94 Z3204 94),(R u94 Z3204 94)⟩⟩⟩,⟨⟨⟨Z88,Z3386,Z7160,Z88⟩,⟨Z992,(R (R Z4777 u8 8) u72 72),Z992,Z992⟩,⟨(R u94 Z1644 94),(R Z5505 u120 120),(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨Z2677,Z6484,Z2677,Z2677⟩⟩,⟨⟨(R u74 Z488 74),Z3742,Z7408,(R u74 Z488 74)⟩,⟨Z1133,(R (R (R Z4865 u8 8) u36 36) u72 72),Z1133,Z1133⟩,⟨(R u121 Z2096 121),(R Z5853 u120 120),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2860,Z6728,Z2860,Z2860⟩⟩,⟨⟨Z673,(R (R Z3976 u8 8) u72 72),Z7566,Z673⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5073,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2354 u38 38),Z6064,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u44 Z3069 44),Z6872,(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨Z807,(R Z4659 u120 120),Z7839,Z807⟩,⟨(R u85 Z1493 85),Z5283,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R u121 Z2525 121),Z6293,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3260,Z7023,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3489,Z7304,(R (R Z166 u8 8) u36 36)⟩,⟨Z1021,(R (R Z4794 u8 8) u72 72),Z1021,Z1021⟩,⟨(R (R Z1733 u36 36) u38 38),Z5700,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u37 Z2712 37),Z6558,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R u74 Z510 74),Z3786,(R (R Z7455 u35 35) u99 99),(R u74 Z510 74)⟩,⟨(R u85 Z1175 85),(R (R Z4883 u8 8) u72 72),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u74 Z2152 74),Z5956,(R u74 Z2152 74),(R u74 Z2152 74)⟩,⟨(R u121 Z2930 121),(R (R Z6770 u35 35) u99 99),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u94 Z713 94),(R (R Z4040 u8 8) u72 72),Z7675,(R u94 Z713 94)⟩,⟨(R u27 Z1371 27),Z5096,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2389,Z6112,Z2389,Z2389⟩,⟨(R u121 Z3132 121),Z6917,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u65 Z859 65),(R Z4716 u120 120),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u94 Z1543 94),Z5367,(R u94 Z1543 94),(R u94 Z1543 94)⟩,⟨Z2571,Z6327,Z2571,Z2571⟩,⟨Z3277,Z7056,Z3277,Z3277⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3312 u120 120),(R (R Z7086 u35 35) u99 99),(R u65 Z19 65)⟩,⟨Z918,(R (R (R Z4747 u8 8) u72 72) u120 120),Z918,Z918⟩,⟨(R u27 Z1572 27),(R Z5404 u120 120),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2594,Z6377,Z2594,Z2594⟩⟩,⟨⟨(R Z272 u38 38),Z3574,Z7359,(R Z272 u38 38)⟩,⟨(R u85 Z1070 85),(R (R Z4819 u8 8) u72 72),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u37 Z1885 37),(R (R Z5779 u36 36) u120 120),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R Z2778 u38 38),(R (R Z6594 u35 35) u99 99),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u44 Z585 44),Z3835,Z7506,(R u44 Z585 44)⟩,⟨Z1205,Z4945,Z1205,Z1205⟩,⟨(R u44 Z2239 44),(R (R Z5996 u35 35) u99 99),(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u57 Z2950 57),Z6801,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z758,Z4312,Z7760,Z758⟩,⟨(R u27 Z1397 27),Z5165,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2433,Z6157,Z2433,Z2433⟩,⟨(R u94 Z3188 94),Z6949,(R u94 Z3188 94),(R u94 Z3188 94)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3355,Z7132,(R u1 Z42 1)⟩,⟨(R u91 Z964 91),(R (R Z4765 u8 8) u72 72),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R Z1627 u30 30),Z5473,(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨Z2652,Z6399,Z2652,Z2652⟩⟩,⟨⟨(R (R Z350 u69 69) u72 72),Z3637,Z7392,(R (R Z350 u69 69) u72 72)⟩,⟨Z1114,(R (R Z4852 u8 8) u72 72),Z1114,Z1114⟩,⟨(R u101 Z1998 101),(R Z5813 u120 120),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2829,Z6696,Z2829,Z2829⟩⟩,⟨⟨Z643,Z3877,Z7553,Z643⟩,⟨(R Z1248 u72 72),Z5033,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u101 Z2320 101),Z6023,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z2982 121),Z6845,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z778,Z4536,(R (R Z7789 u35 35) u99 99),Z778⟩,⟨(R u91 Z1429 91),Z5191,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u104 Z2470 104),(R (R Z6257 u35 35) u99 99),(R u104 Z2470 104),(R u104 Z2470 104)⟩,⟨Z3232,Z6996,Z3232,Z3232⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3441,Z7165,(R u1 Z99 1)⟩,⟨Z1002,(R (R Z4782 u8 8) u72 72),Z1002,Z1002⟩,⟨Z1649,Z5530,Z1649,Z1649⟩,⟨Z2688,(R (R Z6536 u35 35) u99 99),Z2688,Z2688⟩⟩,⟨⟨(R u74 Z495 74),Z3747,(R (R Z7425 u35 35) u99 99),(R u74 Z495 74)⟩,⟨Z1137,(R (R Z4869 u8 8) u72 72),Z1137,Z1137⟩,⟨(R u121 Z2109 121),(R Z5863 u120 120),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2866,Z6736,Z2866,Z2866⟩⟩,⟨⟨(R (R Z694 u10 10) u30 30),(R (R Z3996 u8 8) u72 72),Z7648,(R (R Z694 u10 10) u30 30)⟩,⟨(R (R Z1328 u10 10) u30 30),Z5083,(R (R Z1328 u10 10) u30 30),(R (R Z1328 u10 10) u30 30)⟩,⟨Z2359,Z6080,Z2359,Z2359⟩,⟨Z3091,Z6876,Z3091,Z3091⟩⟩,⟨⟨Z816,Z4676,Z7843,Z816⟩,⟨(R u94 Z1530 94),(R Z5307 u120 120),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨Z2542,Z6301,Z2542,Z2542⟩,⟨Z3265,Z7027,Z3265,Z3265⟩⟩⟩,⟨⟨⟨Z181,Z3508,Z7314,Z181⟩,⟨Z1027,(R (R Z4798 u8 8) u72 72),Z1027,Z1027⟩,⟨Z1752,(R (R Z5713 u36 36) u120 120),Z1752,Z1752⟩,⟨(R u101 Z2734 101),Z6568,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u27 Z531 27),Z3799,(R (R Z7459 u35 35) u99 99),(R u27 Z531 27)⟩,⟨Z1180,(R (R Z4888 u8 8) u72 72),Z1180,Z1180⟩,⟨(R u74 Z2163 74),Z5967,(R u74 Z2163 74),(R u74 Z2163 74)⟩,⟨(R u121 Z2934 121),Z6776,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u94 Z717 94),(R Z4108 u120 120),Z7680,(R u94 Z717 94)⟩,⟨(R u91 Z1380 91),Z5101,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2403,Z6129,Z2403,Z2403⟩,⟨(R u121 Z3142 121),(R (R Z6923 u35 35) u99 99),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u65 Z872 65),Z4727,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u94 Z1547 94),(R (R Z5378 u36 36) u120 120),(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨Z2578,Z6335,Z2578,Z2578⟩,⟨Z3281,Z7064,Z3281,Z3281⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3289,Z7070,(R u1 Z4 1)⟩,⟨Z890,(R (R Z4735 u8 8) u72 72),Z890,Z890⟩,⟨(R u94 Z1552 94),(R Z5386 u120 120),(R u94 Z1552 94),(R u94 Z1552 94)⟩,⟨Z2583,Z6353,Z2583,Z2583⟩⟩,⟨⟨(R Z190 u72 72),Z3545,Z7333,(R Z190 u72 72)⟩,⟨Z1032,(R (R (R Z4803 u8 8) u36 36) u72 72),Z1032,Z1032⟩,⟨(R Z1761 u102 102),(R Z5749 u120 120),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u101 (R u85 Z2745 85) 101),(R (R Z6581 u35 35) u99 99),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨(R u91 Z550 91),Z3816,Z7477,(R u91 Z550 91)⟩,⟨(R u85 Z1186 85),(R (R Z4896 u8 8) u72 72),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R Z2219 u108 108),Z5974,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2939 121),Z6783,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z737,Z4180,(R (R Z7736 u35 35) u99 99),Z737⟩,⟨(R u91 Z1385 91),(R Z5128 u36 36),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2412,(R (R Z6134 u35 35) u99 99),Z2412,Z2412⟩,⟨Z3155,Z6931,Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3319,Z7093,(R u65 Z26 65)⟩,⟨Z927,(R (R Z4752 u8 8) u72 72),Z927,Z927⟩,⟨(R u91 Z1590 91),(R Z5412 u120 120),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2624,Z6382,Z2624,Z2624⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),Z3593,(R (R Z7366 u35 35) u99 99),(R (R Z298 u69 69) u102 102)⟩,⟨(R u85 Z1081 85),(R (R Z4836 u8 8) u72 72),(R u85 Z1081 85),(R u85 Z1081 85)⟩,⟨(R u101 Z1898 101),(R Z5787 u36 36),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R (R Z2803 u102 102) u120 120),Z6660,(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩⟩,⟨⟨(R u74 Z603 74),Z3859,Z7525,(R u74 Z603 74)⟩,⟨Z1214,Z4958,Z1214,Z1214⟩,⟨(R u37 Z2281 37),Z6009,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u57 Z2955 57),Z6819,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z765,Z4428,Z7765,Z765⟩,⟨(R u27 Z1402 27),Z5175,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u44 Z2441 44),Z6164,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨(R u94 Z3197 94),Z6956,(R u94 Z3197 94),(R u94 Z3197 94)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3375,(R (R Z7139 u35 35) u99 99),(R u65 Z65 65)⟩,⟨(R u91 Z977 91),(R (R Z4770 u8 8) u72 72),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u94 Z1634 94),Z5480,(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨Z2662,(R (R Z6458 u35 35) u99 99),Z2662,Z2662⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3665,Z7397,(R u74 (R u65 Z434 65) 74)⟩,⟨(R u94 (R u85 Z1126 85) 94),(R (R Z4858 u8 8) u72 72),(R u94 (R u85 Z1126 85) 94),(R u94 (R u85 Z1126 85) 94)⟩,⟨(R u104 (R (R Z2059 u72 72) u102 102) 104),Z5837,(R u104 (R (R Z2059 u72 72) u102 102) 104),(R u104 (R (R Z2059 u72 72) u102 102) 104)⟩,⟨Z2852,Z6717,Z2852,Z2852⟩⟩,⟨⟨Z660,Z3883,Z7559,Z660⟩,⟨(R (R Z1253 u72 72) u120 120),(R Z5047 u120 120),(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨Z2341,Z6040,Z2341,Z2341⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z6852 u35 35) u99 99),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z793,(R Z4584 u36 36),(R (R Z7794 u35 35) u99 99),Z793⟩,⟨(R Z1470 u30 30),(R Z5218 u120 120),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2484 u108 108),Z6276,(R Z2484 u108 108),(R Z2484 u108 108)⟩,⟨Z3241,(R (R Z7003 u35 35) u99 99),Z3241,Z3241⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3456,Z7170,(R u65 Z126 65)⟩,⟨Z1008,(R (R Z4787 u8 8) u72 72),Z1008,Z1008⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5584,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R Z2696 u120 120),Z6549,(R Z2696 u120 120),(R Z2696 u120 120)⟩⟩,⟨⟨(R u74 Z500 74),Z3756,(R (R Z7444 u35 35) u99 99),(R u74 Z500 74)⟩,⟨Z1155,(R (R Z4874 u8 8) u72 72),Z1155,Z1155⟩,⟨Z2122,(R Z5871 u120 120),Z2122,Z2122⟩,⟨Z2877,Z6745,Z2877,Z2877⟩⟩,⟨⟨(R u94 (R u74 Z703 74) 94),(R (R Z4016 u8 8) u72 72),(R (R Z7655 u35 35) u99 99),(R u94 (R u74 Z703 74) 94)⟩,⟨(R u74 Z1347 74),Z5088,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R Z2376 u102 102),Z6090,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨(R Z3102 u108 108),Z6881,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R Z827 u72 72),(R Z4696 u120 120),Z7850,(R Z827 u72 72)⟩,⟨(R u94 Z1536 94),Z5325,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨Z2558,Z6312,Z2558,Z2558⟩,⟨Z3270,Z7032,Z3270,Z3270⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3296,Z7077,(R u1 Z9 1)⟩,⟨Z905,(R (R Z4739 u8 8) u72 72),Z905,Z905⟩,⟨(R u27 Z1559 27),Z5390,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2587,Z6362,Z2587,Z2587⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3551,Z7339,(R u37 (R u1 Z201 1) 37)⟩,⟨Z1036,(R (R Z4807 u8 8) u72 72),Z1036,Z1036⟩,⟨(R u104 Z1857 104),(R (R Z5764 u36 36) u120 120),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2764,(R (R Z6586 u35 35) u99 99),Z2764,Z2764⟩⟩,⟨⟨(R u91 Z558 91),Z3823,Z7483,(R u91 Z558 91)⟩,⟨(R u85 Z1190 85),(R (R Z4901 u8 8) u72 72),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u44 Z2226 44),Z5989,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 Z2943 121),Z6789,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z747,Z4244,(R (R Z7740 u35 35) u99 99),Z747⟩,⟨(R u91 Z1390 91),Z5136,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2416,Z6148,Z2416,Z2416⟩,⟨Z3172,(R (R Z6937 u35 35) u99 99),Z3172,Z3172⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3327,Z7112,(R u65 Z33 65)⟩,⟨Z933,(R (R Z4756 u8 8) u72 72),Z933,Z933⟩,⟨(R u91 Z1597 91),Z5431,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2644 u99 99),Z6387,(R Z2644 u99 99),(R Z2644 u99 99)⟩⟩,⟨⟨(R Z323 u8 8),Z3615,Z7383,(R Z323 u8 8)⟩,⟨(R u85 (R Z1092 u69 69) 85),(R (R Z4843 u8 8) u72 72),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨Z1958,Z5799,Z1958,Z1958⟩,⟨Z2811,Z6669,Z2811,Z2811⟩⟩,⟨⟨Z618,Z3864,(R (R Z7533 u35 35) u99 99),Z618⟩,⟨(R Z1224 u8 8),(R Z5014 u36 36),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u101 Z2304 101),Z6013,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2975 121),Z6825,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z771,Z4460,(R (R Z7782 u35 35) u99 99),Z771⟩,⟨(R u91 Z1422 91),(R Z5183 u120 120),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u44 Z2448 44),Z6168,(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3201,Z6976,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3382,(R (R Z7143 u35 35) u99 99),(R u74 (R u65 Z69 65) 74)⟩,⟨Z985,(R (R (R Z4774 u8 8) u36 36) u72 72),Z985,Z985⟩,⟨Z1641,(R Z5490 u120 120),Z1641,Z1641⟩,⟨(R Z2673 u36 36),Z6473,(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨(R u65 Z447 65),Z3710,Z7405,(R u65 Z447 65)⟩,⟨(R u94 (R u85 Z1130 85) 94),(R (R (R Z4862 u8 8) u36 36) u72 72),(R u94 (R u85 Z1130 85) 94),(R u94 (R u85 Z1130 85) 94)⟩,⟨(R u57 Z2067 57),(R Z5848 u120 120),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R Z2856 u120 120),Z6725,(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨(R Z669 u69 69),Z3888,Z7563,(R Z669 u69 69)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5066,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R Z2350 u38 38),Z6044,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6869,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R Z801 u8 8),(R Z4636 u120 120),Z7836,(R Z801 u8 8)⟩,⟨(R u94 (R u85 Z1482 85) 94),(R (R Z5273 u36 36) u120 120),(R u94 (R u85 Z1482 85) 94),(R u94 (R u85 Z1482 85) 94)⟩,⟨(R u121 Z2516 121),Z6286,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3257,(R (R Z7007 u35 35) u99 99),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3472,(R (R Z7298 u35 35) u99 99),(R (R Z163 u8 8) u36 36)⟩,⟨Z1016,(R (R Z4791 u8 8) u72 72),Z1016,Z1016⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5676 u120 120),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2700,Z6554,Z2700,Z2700⟩⟩,⟨⟨(R u74 Z507 74),Z3776,Z7450,(R u74 Z507 74)⟩,⟨Z1167,(R (R Z4880 u8 8) u72 72),Z1167,Z1167⟩,⟨(R Z2142 u10 10),Z5906,(R Z2142 u10 10),(R Z2142 u10 10)⟩,⟨(R Z2885 u40 40),Z6765,(R Z2885 u40 40),(R Z2885 u40 40)⟩⟩,⟨⟨(R u94 (R u74 Z709 74) 94),(R (R Z4032 u8 8) u72 72),(R (R Z7659 u35 35) u99 99),(R u94 (R u74 Z709 74) 94)⟩,⟨(R u74 Z1353 74),Z5093,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R Z2381 u102 102),Z6100,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨(R u57 Z3112 57),Z6891,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u1 Z833 1),(R Z4711 u120 120),(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R u94 Z1540 94),Z5354,(R u94 Z1540 94),(R u94 Z1540 94)⟩,⟨Z2565,(R (R Z6316 u35 35) u99 99),Z2565,Z2565⟩,⟨Z3274,Z7036,Z3274,Z3274⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3303,Z7081,(R u1 Z16 1)⟩,⟨Z909,(R (R Z4743 u8 8) u72 72),Z909,Z909⟩,⟨(R u27 Z1566 27),Z5400,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2591,(R (R Z6366 u35 35) u99 99),Z2591,Z2591⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3568,Z7356,(R (R Z269 u8 8) u38 38)⟩,⟨Z1040,(R (R Z4812 u8 8) u72 72),Z1040,Z1040⟩,⟨(R u37 Z1879 37),(R Z5774 u36 36),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R Z2774 u38 38),(R (R Z6590 u35 35) u99 99),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u44 Z574 44),Z3829,Z7487,(R u44 Z574 44)⟩,⟨Z1201,(R Z4942 u36 36),Z1201,Z1201⟩,⟨(R u44 Z2233 44),(R (R Z5993 u35 35) u99 99),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u57 Z2947 57),Z6796,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z753,(R Z4300 u120 120),Z7757,Z753⟩,⟨Z1394,Z5159,Z1394,Z1394⟩,⟨Z2430,Z6154,Z2430,Z2430⟩,⟨(R Z3183 u30 30),Z6943,(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3351,Z7116,(R u1 Z38 1)⟩,⟨(R u27 Z941 27),(R (R Z4761 u8 8) u72 72),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1615,Z5452,Z1615,Z1615⟩,⟨Z2648,Z6391,Z2648,Z2648⟩⟩,⟨⟨(R (R Z347 u69 69) u72 72),Z3632,Z7388,(R (R Z347 u69 69) u72 72)⟩,⟨Z1107,(R (R (R Z4849 u8 8) u36 36) u72 72),Z1107,Z1107⟩,⟨(R u104 (R u101 Z1986 101) 104),Z5809,(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨Z2824,Z6680,Z2824,Z2824⟩⟩,⟨⟨Z639,Z3874,(R (R Z7537 u35 35) u99 99),Z639⟩,⟨Z1228,Z5022,Z1228,Z1228⟩,⟨(R u101 Z2313 101),Z6018,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2979 121),Z6842,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z775,Z4512,(R (R Z7786 u35 35) u99 99),Z775⟩,⟨(R u91 Z1426 91),(R Z5188 u120 120),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2464,Z6245,Z2464,Z2464⟩,⟨Z3205,Z6980,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3388,Z7162,(R u1 Z89 1)⟩,⟨Z995,(R (R Z4778 u8 8) u72 72),Z995,Z995⟩,⟨(R u94 Z1646 94),Z5506,(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨Z2681,Z6488,Z2681,Z2681⟩⟩,⟨⟨(R u74 Z489 74),Z3743,Z7409,(R u74 Z489 74)⟩,⟨Z1134,(R (R (R Z4866 u8 8) u36 36) u72 72),Z1134,Z1134⟩,⟨(R u121 Z2100 121),Z5854,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2861,Z6729,Z2861,Z2861⟩⟩,⟨⟨Z675,(R (R Z3980 u8 8) u72 72),(R (R Z7643 u35 35) u99 99),Z675⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5076,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2355 u38 38),(R (R Z6066 u35 35) u99 99),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u44 Z3072 44),Z6873,(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨Z809,(R Z4660 u120 120),Z7840,Z809⟩,⟨(R u94 Z1527 94),(R Z5294 u120 120),(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨(R u121 Z2529 121),Z6294,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3262,Z7024,Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3491,Z7308,(R (R Z167 u8 8) u36 36)⟩,⟨Z1022,(R (R (R Z4795 u8 8) u72 72) u120 120),Z1022,Z1022⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5703 u120 120),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u37 Z2714 37),Z6560,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R u74 Z511 74),Z3787,(R (R Z7456 u35 35) u99 99),(R u74 Z511 74)⟩,⟨(R u85 Z1176 85),(R (R (R Z4885 u8 8) u72 72) u120 120),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨Z2160,Z5958,Z2160,Z2160⟩,⟨(R u121 Z2931 121),Z6773,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u94 (R u74 Z714 74) 94),(R (R Z4044 u8 8) u72 72),Z7676,(R u94 (R u74 Z714 74) 94)⟩,⟨(R u27 Z1377 27),Z5097,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2392,Z6113,Z2392,Z2392⟩,⟨(R u121 Z3136 121),Z6918,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R Z4719 u120 120),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u94 Z1544 94),(R Z5375 u36 36),(R u94 Z1544 94),(R u94 Z1544 94)⟩,⟨Z2573,Z6328,Z2573,Z2573⟩,⟨Z3278,Z7058,Z3278,Z3278⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3314 u120 120),Z7089,(R u65 Z21 65)⟩,⟨Z920,(R (R Z4748 u8 8) u72 72),Z920,Z920⟩,⟨(R u91 Z1580 91),Z5405,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2601,Z6378,Z2601,Z2601⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z3575,Z7360,(R (R Z294 u69 69) u72 72)⟩,⟨(R u85 Z1072 85),(R (R (R Z4822 u8 8) u72 72) u120 120),(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R (R u37 Z1888 37) u38 38),(R Z5780 u36 36),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R Z2779 u38 38),(R (R Z6596 u35 35) u99 99),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u74 Z592 74),Z3837,Z7507,(R u74 Z592 74)⟩,⟨Z1206,Z4946,Z1206,Z1206⟩,⟨(R u44 Z2242 44),Z6005,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u57 Z2951 57),Z6802,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z759,Z4348,Z7761,Z759⟩,⟨(R u27 Z1398 27),Z5170,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2435,Z6158,Z2435,Z2435⟩,⟨Z3192,(R (R Z6950 u35 35) u99 99),Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3357,Z7133,(R u1 Z45 1)⟩,⟨(R u91 Z967 91),(R (R Z4766 u8 8) u72 72),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z1628 u30 30),Z5474,(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨Z2654,Z6400,Z2654,Z2654⟩⟩,⟨⟨(R Z352 u69 69),Z3639,Z7393,(R Z352 u69 69)⟩,⟨(R u85 Z1122 85),(R (R Z4853 u8 8) u72 72),(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u101 Z1999 101),Z5814,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2830,Z6700,Z2830,Z2830⟩⟩,⟨⟨Z644,Z3879,Z7554,Z644⟩,⟨(R Z1249 u120 120),Z5039,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u101 Z2322 101),Z6024,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z2998,Z6846,Z2998,Z2998⟩⟩,⟨⟨Z780,(R Z4540 u120 120),(R (R Z7790 u35 35) u99 99),Z780⟩,⟨(R u91 Z1430 91),Z5192,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u104 Z2475 104),(R (R Z6260 u35 35) u99 99),(R u104 Z2475 104),(R u104 Z2475 104)⟩,⟨Z3233,Z6997,Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3443,Z7166,(R u65 Z115 65)⟩,⟨Z1003,(R (R Z4783 u8 8) u72 72),Z1003,Z1003⟩,⟨Z1650,(R (R Z5547 u36 36) u120 120),Z1650,Z1650⟩,⟨Z2689,Z6545,Z2689,Z2689⟩⟩,⟨⟨(R u74 Z496 74),Z3749,Z7428,(R u74 Z496 74)⟩,⟨(R u94 Z1139 94),(R (R Z4870 u8 8) u72 72),(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨Z2112,(R Z5864 u120 120),Z2112,Z2112⟩,⟨Z2868,(R (R Z6739 u35 35) u99 99),Z2868,Z2868⟩⟩,⟨⟨(R u74 Z698 74),(R (R Z4000 u8 8) u72 72),Z7649,(R u74 Z698 74)⟩,⟨(R (R Z1330 u10 10) u30 30),(R Z5084 u120 120),(R (R Z1330 u10 10) u30 30),(R (R Z1330 u10 10) u30 30)⟩,⟨Z2361,Z6082,Z2361,Z2361⟩,⟨Z3096,Z6877,Z3096,Z3096⟩⟩,⟨⟨Z819,(R Z4680 u120 120),Z7846,Z819⟩,⟨(R u94 Z1531 94),(R Z5308 u120 120),(R u94 Z1531 94),(R u94 Z1531 94)⟩,⟨Z2547,Z6304,Z2547,Z2547⟩,⟨Z3266,Z7028,Z3266,Z3266⟩⟩⟩,⟨⟨⟨Z182,Z3509,Z7315,Z182⟩,⟨Z1028,(R (R Z4799 u8 8) u72 72),Z1028,Z1028⟩,⟨Z1753,(R Z5734 u120 120),Z1753,Z1753⟩,⟨(R u101 (R u85 Z2736 85) 101),(R (R Z6577 u35 35) u99 99),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨(R u91 Z541 91),Z3810,(R (R Z7460 u35 35) u99 99),(R u91 Z541 91)⟩,⟨Z1181,(R (R (R Z4890 u8 8) u72 72) u120 120),Z1181,Z1181⟩,⟨(R Z2164 u108 108),Z5968,(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u121 Z2935 121),Z6777,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z724,Z4128,Z7682,Z724⟩,⟨(R u91 Z1381 91),(R Z5111 u120 120),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2404,Z6130,Z2404,Z2404⟩,⟨(R u121 Z3143 121),Z6927,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4731,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u94 Z1548 94),(R Z5379 u36 36),(R u94 Z1548 94),(R u94 Z1548 94)⟩,⟨Z2579,Z6336,Z2579,Z2579⟩,⟨Z3282,Z7065,Z3282,Z3282⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3290,Z7072,(R u1 Z5 1)⟩,⟨Z896,(R (R Z4736 u8 8) u72 72),Z896,Z896⟩,⟨Z1553,Z5387,Z1553,Z1553⟩,⟨Z2584,Z6355,Z2584,Z2584⟩⟩,⟨⟨Z191,Z3546,(R (R Z7334 u35 35) u99 99),Z191⟩,⟨Z1033,(R (R Z4804 u8 8) u72 72),Z1033,Z1033⟩,⟨Z1762,Z5750,Z1762,Z1762⟩,⟨(R u101 (R u85 Z2746 85) 101),(R (R Z6582 u35 35) u99 99),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨(R u91 Z554 91),Z3817,Z7479,(R u91 Z554 91)⟩,⟨(R u85 Z1187 85),(R (R (R Z4898 u8 8) u72 72) u120 120),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R (R Z2220 u99 99) u108 108),Z5975,(R (R Z2220 u99 99) u108 108),(R (R Z2220 u99 99) u108 108)⟩,⟨(R u121 Z2940 121),(R (R Z6784 u35 35) u99 99),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z739,Z4184,(R (R Z7737 u35 35) u99 99),Z739⟩,⟨(R u91 Z1387 91),Z5129,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2413,(R (R Z6135 u35 35) u99 99),Z2413,Z2413⟩,⟨Z3158,Z6932,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3321,Z7094,(R u65 Z27 65)⟩,⟨Z930,(R (R Z4753 u8 8) u72 72),Z930,Z930⟩,⟨(R u91 Z1591 91),(R Z5413 u120 120),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2627,Z6383,Z2627,Z2627⟩⟩,⟨⟨Z300,Z3596,(R (R Z7367 u35 35) u99 99),Z300⟩,⟨(R u85 Z1083 85),(R (R Z4837 u8 8) u72 72),(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R u101 Z1899 101),Z5789,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R Z2804 u102 102),Z6662,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R u74 Z605 74),Z3860,Z7526,(R u74 Z605 74)⟩,⟨Z1216,Z4963,Z1216,Z1216⟩,⟨(R u37 Z2284 37),Z6010,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u57 Z2956 57),(R (R Z6820 u35 35) u99 99),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z766,Z4448,Z7766,Z766⟩,⟨(R u27 Z1403 27),Z5176,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u44 Z2442 44),Z6165,(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3198,Z6957,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3376,(R (R Z7140 u35 35) u99 99),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u91 Z979 91),(R (R Z4771 u8 8) u72 72),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u94 Z1635 94),(R Z5484 u120 120),(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨Z2665,(R (R Z6460 u35 35) u99 99),Z2665,Z2665⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3666,Z7399,(R u74 (R u65 Z437 65) 74)⟩,⟨(R u85 Z1127 85),(R (R (R Z4859 u8 8) u36 36) u72 72),(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R (R u104 (R (R Z2060 u72 72) u102 102) 104) u120 120),(R Z5839 u120 120),(R (R u104 (R (R Z2060 u72 72) u102 102) 104) u120 120),(R (R u104 (R (R Z2060 u72 72) u102 102) 104) u120 120)⟩,⟨(R Z2853 u120 120),Z6719,(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨(R Z665 u69 69),Z3884,Z7560,(R Z665 u69 69)⟩,⟨Z1254,(R Z5051 u120 120),Z1254,Z1254⟩,⟨Z2342,Z6041,Z2342,Z2342⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z6853 u35 35) u99 99),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z796,(R Z4608 u120 120),(R (R Z7795 u35 35) u99 99),Z796⟩,⟨(R u94 (R u85 Z1475 85) 94),Z5219,(R u94 (R u85 Z1475 85) 94),(R u94 (R u85 Z1475 85) 94)⟩,⟨Z2488,Z6277,Z2488,Z2488⟩,⟨Z3245,(R (R Z7004 u35 35) u99 99),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3463,Z7171,(R Z139 u99 99)⟩,⟨Z1009,(R (R Z4788 u8 8) u72 72),Z1009,Z1009⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z5663 u36 36),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2697,Z6550,Z2697,Z2697⟩⟩,⟨⟨(R u74 Z501 74),Z3757,Z7447,(R u74 Z501 74)⟩,⟨Z1156,(R (R Z4875 u8 8) u72 72),Z1156,Z1156⟩,⟨(R u44 Z2128 44),Z5872,(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨(R Z2880 u40 40),Z6746,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u74 Z704 74),(R (R Z4020 u8 8) u72 72),(R (R Z7656 u35 35) u99 99),(R u74 Z704 74)⟩,⟨(R u94 (R u74 Z1350 74) 94),Z5089,(R u94 (R u74 Z1350 74) 94),(R u94 (R u74 Z1350 74) 94)⟩,⟨(R Z2377 u102 102),Z6092,(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨(R Z3103 u108 108),Z6882,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R Z828 u72 72),Z4700,Z7852,(R Z828 u72 72)⟩,⟨(R u94 Z1537 94),Z5326,(R u94 Z1537 94),(R u94 Z1537 94)⟩,⟨Z2559,(R (R Z6313 u35 35) u99 99),Z2559,Z2559⟩,⟨Z3271,Z7033,Z3271,Z3271⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3297,Z7078,(R u1 Z10 1)⟩,⟨Z906,(R (R Z4740 u8 8) u72 72),Z906,Z906⟩,⟨(R u27 Z1560 27),(R Z5393 u120 120),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2588,Z6363,Z2588,Z2588⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3563,Z7340,(R u37 (R u1 Z207 1) 37)⟩,⟨Z1037,(R (R (R Z4809 u8 8) u72 72) u120 120),Z1037,Z1037⟩,⟨Z1860,(R Z5765 u36 36),Z1860,Z1860⟩,⟨Z2766,(R (R Z6587 u35 35) u99 99),Z2766,Z2766⟩⟩,⟨⟨Z560,Z3824,Z7484,Z560⟩,⟨Z1193,(R (R Z4902 u8 8) u72 72),Z1193,Z1193⟩,⟨(R u44 Z2227 44),Z5990,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 Z2944 121),Z6790,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z750,Z4272,Z7754,Z750⟩,⟨(R u91 Z1391 91),Z5137,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2418,Z6149,Z2418,Z2418⟩,⟨Z3175,Z6940,Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3331,Z7113,(R (R u65 Z34 65) u69 69)⟩,⟨Z934,(R (R Z4757 u8 8) u72 72),Z934,Z934⟩,⟨(R u91 Z1598 91),Z5445,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2645 u99 99),Z6388,(R Z2645 u99 99),(R Z2645 u99 99)⟩⟩,⟨⟨(R Z324 u8 8),Z3616,Z7384,(R Z324 u8 8)⟩,⟨(R u85 (R Z1093 u69 69) 85),(R (R Z4846 u8 8) u72 72),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u37 Z1972 37),Z5805,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2813,Z6672,Z2813,Z2813⟩⟩,⟨⟨Z619,Z3866,(R (R Z7534 u35 35) u99 99),Z619⟩,⟨(R Z1225 u8 8),(R (R Z5017 u36 36) u120 120),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u101 Z2307 101),Z6014,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2976 121),Z6826,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z772,Z4464,(R (R Z7783 u35 35) u99 99),Z772⟩,⟨(R u91 Z1423 91),Z5184,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2451,Z6233,Z2451,Z2451⟩,⟨(R u94 Z3202 94),Z6977,(R u94 Z3202 94),(R u94 Z3202 94)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3384,(R (R Z7144 u35 35) u99 99),(R u74 (R u65 Z70 65) 74)⟩,⟨Z989,(R (R Z4775 u8 8) u72 72),Z989,Z989⟩,⟨Z1642,Z5492,Z1642,Z1642⟩,⟨Z2675,Z6476,Z2675,Z2675⟩⟩,⟨⟨(R u65 Z450 65),Z3727,Z7406,(R u65 Z450 65)⟩,⟨(R u85 Z1131 85),(R (R (R Z4863 u8 8) u36 36) u72 72),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u57 Z2074 57),(R Z5849 u120 120),(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R Z2857 u120 120),Z6726,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R Z670 u69 69),Z3890,Z7564,(R Z670 u69 69)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5067,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R Z2351 u38 38),Z6048,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3052,Z6870,Z3052,Z3052⟩⟩,⟨⟨(R Z802 u8 8),Z4652,Z7837,(R Z802 u8 8)⟩,⟨(R u94 Z1483 94),Z5279,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u121 Z2519 121),Z6288,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3258,(R (R Z7008 u35 35) u99 99),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3473,Z7301,(R (R Z164 u8 8) u36 36)⟩,⟨Z1018,(R (R Z4792 u8 8) u72 72),Z1018,Z1018⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5677,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u37 Z2703 37),Z6555,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u74 Z508 74),Z3780,Z7451,(R u74 Z508 74)⟩,⟨Z1168,(R (R Z4881 u8 8) u72 72),Z1168,Z1168⟩,⟨Z2148,(R (R Z5918 u35 35) u99 99),Z2148,Z2148⟩,⟨(R u57 Z2915 57),Z6767,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u74 Z710 74),(R (R (R Z4035 u8 8) u72 72) u120 120),Z7673,(R u74 Z710 74)⟩,⟨(R u27 Z1363 27),Z5094,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2382,Z6105,Z2382,Z2382⟩,⟨(R u57 Z3117 57),(R (R Z6892 u35 35) u99 99),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R u1 Z840 1),(R Z4712 u120 120),(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R u94 Z1541 94),Z5357,(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨Z2568,Z6325,Z2568,Z2568⟩,⟨Z3275,Z7053,Z3275,Z3275⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3309,Z7083,(R u1 Z17 1)⟩,⟨Z911,(R (R Z4744 u8 8) u72 72),Z911,Z911⟩,⟨(R u27 Z1570 27),Z5401,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2592,(R (R Z6367 u35 35) u99 99),Z2592,Z2592⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3569,Z7357,(R (R Z270 u8 8) u38 38)⟩,⟨Z1041,(R (R Z4815 u8 8) u72 72),Z1041,Z1041⟩,⟨(R u37 Z1882 37),(R (R Z5775 u36 36) u120 120),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R Z2776 u38 38),(R (R Z6592 u35 35) u99 99),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z582,Z3830,Z7502,Z582⟩,⟨Z1202,Z4943,Z1202,Z1202⟩,⟨(R u44 Z2235 44),(R (R Z5994 u35 35) u99 99),(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u57 Z2948 57),(R (R Z6797 u35 35) u99 99),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z754,Z4304,Z7758,Z754⟩,⟨(R u27 Z1395 27),Z5162,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2431,Z6155,Z2431,Z2431⟩,⟨Z3186,Z6945,Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3352,(R (R Z7128 u35 35) u99 99),(R u1 Z39 1)⟩,⟨(R u27 Z945 27),(R (R Z4762 u8 8) u72 72),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1623,Z5453,Z1623,Z1623⟩,⟨Z2649,Z6392,Z2649,Z2649⟩⟩,⟨⟨(R (R Z348 u69 69) u72 72),Z3633,Z7389,(R (R Z348 u69 69) u72 72)⟩,⟨Z1108,(R (R Z4850 u8 8) u72 72),Z1108,Z1108⟩,⟨(R u104 (R u101 Z1987 101) 104),(R Z5811 u120 120),(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,⟨Z2827,Z6688,Z2827,Z2827⟩⟩,⟨⟨Z640,Z3875,(R (R Z7538 u35 35) u99 99),Z640⟩,⟨Z1229,Z5026,Z1229,Z1229⟩,⟨(R u101 Z2316 101),Z6020,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2980 121),Z6843,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z776,(R Z4516 u36 36),(R (R Z7787 u35 35) u99 99),Z776⟩,⟨(R u91 Z1427 91),(R Z5189 u120 120),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2465,Z6248,Z2465,Z2465⟩,⟨Z3211,(R (R Z6992 u35 35) u99 99),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3390,Z7163,(R u1 Z90 1)⟩,⟨Z1000,(R (R (R Z4780 u8 8) u72 72) u120 120),Z1000,Z1000⟩,⟨(R u94 Z1647 94),Z5507,(R u94 Z1647 94),(R u94 Z1647 94)⟩,⟨Z2683,(R (R Z6533 u35 35) u99 99),Z2683,Z2683⟩⟩,⟨⟨(R u74 Z491 74),Z3745,Z7410,(R u74 Z491 74)⟩,⟨(R u94 Z1135 94),(R (R (R Z4867 u8 8) u36 36) u72 72),(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨(R u121 Z2102 121),(R Z5857 u120 120),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2863,Z6730,Z2863,Z2863⟩⟩,⟨⟨Z680,(R (R Z3988 u8 8) u72 72),Z7646,Z680⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5079,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2356,(R (R Z6068 u35 35) u99 99),Z2356,Z2356⟩,⟨Z3074,Z6874,Z3074,Z3074⟩⟩,⟨⟨Z810,Z4664,Z7841,Z810⟩,⟨(R u94 Z1528 94),(R Z5299 u120 120),(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨Z2537,Z6295,Z2537,Z2537⟩,⟨Z3263,Z7025,Z3263,Z3263⟩⟩⟩,⟨⟨⟨Z175,Z3495,Z7310,Z175⟩,⟨Z1025,(R (R Z4796 u8 8) u72 72),Z1025,Z1025⟩,⟨(R (R Z1735 u36 36) u38 38),Z5705,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u101 Z2729 101),Z6562,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u27 Z518 27),Z3789,(R (R Z7457 u35 35) u99 99),(R u27 Z518 27)⟩,⟨(R u85 Z1177 85),(R (R Z4886 u8 8) u72 72),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u74 Z2161 74),Z5960,(R u74 Z2161 74),(R u74 Z2161 74)⟩,⟨(R u121 Z2932 121),Z6774,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u74 Z715 74),(R (R Z4048 u8 8) u72 72),Z7678,(R u74 Z715 74)⟩,⟨(R u91 Z1378 91),Z5099,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2398,Z6115,Z2398,Z2398⟩,⟨(R u121 Z3137 121),Z6920,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u65 Z866 65),(R Z4720 u120 120),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u94 Z1545 94),(R Z5376 u36 36),(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨Z2574,Z6333,Z2574,Z2574⟩,⟨Z3279,(R (R Z7059 u35 35) u99 99),Z3279,Z3279⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3315 u120 120),Z7090,(R u65 Z22 65)⟩,⟨Z922,(R (R Z4749 u8 8) u72 72),Z922,Z922⟩,⟨(R u91 Z1584 91),Z5406,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2616,Z6379,Z2616,Z2616⟩⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),Z3577,Z7361,(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨(R u85 Z1073 85),(R (R Z4824 u8 8) u72 72),(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u101 Z1894 101),(R (R Z5783 u36 36) u120 120),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2784,(R (R Z6598 u35 35) u99 99),Z2784,Z2784⟩⟩,⟨⟨(R u74 Z593 74),Z3839,Z7509,(R u74 Z593 74)⟩,⟨Z1208,Z4947,Z1208,Z1208⟩,⟨(R u44 (R Z2249 u36 36) 44),Z6006,(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨(R u57 Z2952 57),Z6803,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z761,(R Z4356 u120 120),Z7762,Z761⟩,⟨(R u27 Z1399 27),Z5171,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u44 Z2436 44),Z6159,(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨(R u94 Z3193 94),Z6953,(R u94 Z3193 94),(R u94 Z3193 94)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3359,Z7134,(R u65 Z62 65)⟩,⟨(R u91 Z970 91),(R (R Z4767 u8 8) u72 72),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R Z1629 u30 30),Z5476,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨Z2656,Z6454,Z2656,Z2656⟩⟩,⟨⟨Z406,Z3641,Z7394,Z406⟩,⟨(R u94 (R u85 Z1123 85) 94),(R (R (R Z4855 u8 8) u72 72) u120 120),(R u94 (R u85 Z1123 85) 94),(R u94 (R u85 Z1123 85) 94)⟩,⟨(R u101 Z2000 101),Z5815,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2831,Z6713,Z2831,Z2831⟩⟩,⟨⟨Z647,Z3880,Z7555,Z647⟩,⟨(R (R Z1250 u72 72) u120 120),Z5042,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨Z2325,Z6026,Z2325,Z2325⟩,⟨(R u57 (R u27 Z3003 27) 57),Z6847,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z781,Z4544,(R (R Z7791 u35 35) u99 99),Z781⟩,⟨Z1446,Z5193,Z1446,Z1446⟩,⟨(R u104 Z2476 104),Z6269,(R u104 Z2476 104),(R u104 Z2476 104)⟩,⟨Z3234,Z6998,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3446,Z7167,(R u65 Z116 65)⟩,⟨Z1005,(R (R Z4784 u8 8) u72 72),Z1005,Z1005⟩,⟨Z1651,Z5556,Z1651,Z1651⟩,⟨Z2693,Z6546,Z2693,Z2693⟩⟩,⟨⟨(R u74 Z497 74),Z3750,Z7429,(R u74 Z497 74)⟩,⟨Z1140,(R (R Z4871 u8 8) u72 72),Z1140,Z1140⟩,⟨Z2117,Z5866,Z2117,Z2117⟩,⟨Z2870,Z6742,Z2870,Z2870⟩⟩,⟨⟨(R u94 Z700 94),(R (R Z4004 u8 8) u72 72),Z7650,(R u94 Z700 94)⟩,⟨(R Z1331 u10 10),Z5085,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨Z2367,Z6084,Z2367,Z2367⟩,⟨(R Z3099 u108 108),Z6878,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z822,Z4684,Z7847,Z822⟩,⟨(R u94 Z1533 94),Z5312,(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨Z2553,Z6309,Z2553,Z2553⟩,⟨Z3267,Z7029,Z3267,Z3267⟩⟩⟩,⟨⟨⟨Z187,Z3510,Z7316,Z187⟩,⟨Z1029,(R (R Z4800 u8 8) u72 72),Z1029,Z1029⟩,⟨Z1754,Z5735,Z1754,Z1754⟩,⟨(R u101 Z2738 101),(R (R Z6578 u35 35) u99 99),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u91 Z544 91),Z3811,Z7474,(R u91 Z544 91)⟩,⟨Z1182,(R (R Z4891 u8 8) u72 72),Z1182,Z1182⟩,⟨(R u44 Z2171 44),Z5969,(R u44 Z2171 44),(R u44 Z2171 44)⟩,⟨(R u121 Z2936 121),Z6778,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z726,Z4132,Z7683,Z726⟩,⟨(R u91 Z1382 91),Z5112,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2406,Z6131,Z2406,Z2406⟩,⟨(R u121 Z3144 121),Z6928,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z883,Z4732,Z883,Z883⟩,⟨(R u94 Z1549 94),Z5382,(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨Z2580,Z6338,Z2580,Z2580⟩,⟨Z3283,Z7066,Z3283,Z3283⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3291,(R (R Z7073 u35 35) u99 99),(R u1 Z6 1)⟩,⟨Z898,(R (R Z4737 u8 8) u72 72),Z898,Z898⟩,⟨(R u27 Z1554 27),Z5388,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2585,Z6356,Z2585,Z2585⟩⟩,⟨⟨(R Z192 u72 72),Z3548,Z7337,(R Z192 u72 72)⟩,⟨Z1034,(R (R Z4805 u8 8) u72 72),Z1034,Z1034⟩,⟨(R Z1763 u102 102),(R (R Z5757 u36 36) u120 120),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2753,(R (R Z6584 u35 35) u99 99),Z2753,Z2753⟩⟩,⟨⟨(R u91 Z555 91),Z3818,Z7480,(R u91 Z555 91)⟩,⟨(R u85 Z1188 85),(R (R (R Z4899 u8 8) u72 72) u120 120),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R (R Z2221 u99 99) u108 108),Z5976,(R (R Z2221 u99 99) u108 108),(R (R Z2221 u99 99) u108 108)⟩,⟨(R u121 Z2941 121),Z6787,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z742,Z4192,(R (R Z7738 u35 35) u99 99),Z742⟩,⟨(R u91 Z1388 91),(R Z5134 u120 120),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2414,(R (R Z6136 u35 35) u99 99),Z2414,Z2414⟩,⟨Z3160,Z6934,Z3160,Z3160⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3322,Z7108,(R u65 Z31 65)⟩,⟨Z931,(R (R Z4754 u8 8) u72 72),Z931,Z931⟩,⟨(R u91 Z1592 91),(R Z5414 u120 120),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2641 u99 99),Z6384,(R Z2641 u99 99),(R Z2641 u99 99)⟩⟩,⟨⟨(R Z321 u8 8),Z3613,(R (R Z7368 u35 35) u99 99),(R Z321 u8 8)⟩,⟨(R u85 (R Z1089 u69 69) 85),(R (R Z4838 u8 8) u72 72),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u101 Z1901 101),Z5793,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R (R Z2805 u102 102) u120 120),Z6664,(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩⟩,⟨⟨Z608,Z3861,Z7528,Z608⟩,⟨Z1219,Z4988,Z1219,Z1219⟩,⟨(R u37 Z2285 37),Z6011,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2973 121),Z6823,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z768,Z4452,Z7767,Z768⟩,⟨(R u27 Z1404 27),Z5177,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2445,Z6166,Z2445,Z2445⟩,⟨(R u94 Z3199 94),Z6972,(R u94 Z3199 94),(R u94 Z3199 94)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3378,(R (R Z7141 u35 35) u99 99),(R u65 Z67 65)⟩,⟨(R u91 Z980 91),(R (R Z4772 u8 8) u72 72),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u94 Z1636 94),Z5485,(R u94 Z1636 94),(R u94 Z1636 94)⟩,⟨(R Z2670 u36 36),Z6469,(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3668,Z7401,(R u74 (R u65 Z441 65) 74)⟩,⟨(R u85 Z1128 85),(R (R (R Z4860 u8 8) u36 36) u72 72),(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R (R u104 (R (R Z2061 u72 72) u102 102) 104) u120 120),Z5841,(R (R u104 (R (R Z2061 u72 72) u102 102) 104) u120 120),(R (R u104 (R (R Z2061 u72 72) u102 102) 104) u120 120)⟩,⟨(R Z2854 u120 120),Z6721,(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨(R Z666 u69 69),Z3886,Z7561,(R Z666 u69 69)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5053 u120 120),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2345,Z6042,Z2345,Z2345⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z6854 u35 35) u99 99),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R Z798 u8 8),Z4616,(R (R Z7796 u35 35) u99 99),(R Z798 u8 8)⟩,⟨(R u94 Z1476 94),Z5233,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R u57 Z2490 57),Z6282,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3246,(R (R Z7005 u35 35) u99 99),Z3246,Z3246⟩⟩⟩,⟨⟨⟨Z141,Z3469,Z7172,Z141⟩,⟨Z1011,(R (R (R Z4789 u8 8) u36 36) u72 72),Z1011,Z1011⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z5670 u36 36),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R Z2698 u120 120),Z6551,(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨(R u74 Z504 74),Z3763,Z7448,(R u74 Z504 74)⟩,⟨Z1157,(R (R Z4876 u8 8) u72 72),Z1157,Z1157⟩,⟨(R u44 Z2129 44),Z5890,(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨Z2881,Z6747,Z2881,Z2881⟩⟩,⟨⟨(R u94 Z707 94),(R (R Z4024 u8 8) u72 72),(R (R Z7657 u35 35) u99 99),(R u94 Z707 94)⟩,⟨(R u94 Z1351 94),Z5090,(R u94 Z1351 94),(R u94 Z1351 94)⟩,⟨(R Z2379 u102 102),Z6094,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨Z3105,Z6883,Z3105,Z3105⟩⟩,⟨⟨(R Z829 u72 72),Z4704,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u94 Z1538 94),Z5331,(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨Z2560,(R (R Z6314 u35 35) u99 99),Z2560,Z2560⟩,⟨Z3272,Z7034,Z3272,Z3272⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3300,Z7079,(R u1 Z11 1)⟩,⟨Z907,(R (R (R Z4741 u8 8) u36 36) u72 72),Z907,Z907⟩,⟨(R u27 Z1564 27),Z5394,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2589,Z6364,Z2589,Z2589⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3564,Z7341,(R u37 (R u1 Z212 1) 37)⟩,⟨Z1038,(R (R Z4810 u8 8) u72 72),Z1038,Z1038⟩,⟨(R u104 Z1863 104),(R (R Z5770 u36 36) u120 120),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2768,(R (R Z6588 u35 35) u99 99),Z2768,Z2768⟩⟩,⟨⟨Z565,Z3825,Z7485,Z565⟩,⟨Z1194,(R (R Z4903 u8 8) u72 72),Z1194,Z1194⟩,⟨(R u44 Z2229 44),Z5991,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z2945 121),Z6792,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z751,Z4292,Z7755,Z751⟩,⟨(R u91 Z1392 91),(R (R Z5153 u36 36) u120 120),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2424,Z6151,Z2424,Z2424⟩,⟨(R Z3180 u30 30),Z6941,(R Z3180 u30 30),(R Z3180 u30 30)⟩⟩⟩,⟨⟨⟨Z35,Z3339,Z7114,Z35⟩,⟨Z935,(R (R (R Z4758 u8 8) u36 36) u72 72),Z935,Z935⟩,⟨Z1606,Z5446,Z1606,Z1606⟩,⟨(R Z2646 u99 99),Z6389,(R Z2646 u99 99),(R Z2646 u99 99)⟩⟩,⟨⟨Z326,Z3619,Z7385,Z326⟩,⟨(R u85 (R Z1094 u69 69) 85),(R (R Z4847 u8 8) u72 72),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u37 Z1973 37),(R Z5807 u120 120),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2815,Z6676,Z2815,Z2815⟩⟩,⟨⟨Z621,Z3868,(R (R Z7535 u35 35) u99 99),Z621⟩,⟨(R Z1226 u8 8),(R Z5018 u36 36),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R u101 Z2310 101),Z6015,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2977 121),Z6827,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z773,Z4468,(R (R Z7784 u35 35) u99 99),Z773⟩,⟨(R u91 Z1424 91),Z5185,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u44 Z2454 44),Z6237,(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨(R u94 Z3203 94),Z6978,(R u94 Z3203 94),(R u94 Z3203 94)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3385,Z7159,(R u65 Z71 65)⟩,⟨Z990,(R (R Z4776 u8 8) u72 72),Z990,Z990⟩,⟨(R u94 Z1643 94),Z5500,(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨Z2676,Z6480,Z2676,Z2676⟩⟩,⟨⟨(R u74 Z486 74),Z3729,Z7407,(R u74 Z486 74)⟩,⟨(R u94 Z1132 94),(R (R (R (R Z4864 u8 8) u36 36) u72 72) u120 120),(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨(R u121 Z2093 121),Z5850,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2858,Z6727,Z2858,Z2858⟩⟩,⟨⟨Z671,Z3891,Z7565,Z671⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5072,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2353 u38 38),Z6062,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u44 Z3066 44),Z6871,(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨(R Z803 u8 8),(R Z4657 u120 120),Z7838,(R Z803 u8 8)⟩,⟨(R u85 Z1487 85),(R Z5281 u120 120),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R u121 Z2523 121),Z6289,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3259,Z7022,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3479,Z7303,(R Z165 u36 36)⟩,⟨Z1019,(R (R Z4793 u8 8) u72 72),Z1019,Z1019⟩,⟨Z1712,Z5678,Z1712,Z1712⟩,⟨(R u37 Z2706 37),Z6556,(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R u74 Z509 74),Z3784,Z7452,(R u74 Z509 74)⟩,⟨(R Z1170 u21 21),(R (R Z4882 u8 8) u72 72),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u74 Z2150 74),Z5954,(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨(R u57 Z2929 57),Z6769,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u94 Z711 94),(R (R (R Z4036 u8 8) u72 72) u120 120),Z7674,(R u94 Z711 94)⟩,⟨(R u27 Z1364 27),Z5095,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2388,Z6110,Z2388,Z2388⟩,⟨(R u57 Z3118 57),Z6895,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R Z852 u21 21),(R Z4715 u120 120),(R Z852 u21 21),(R Z852 u21 21)⟩,⟨(R u94 Z1542 94),Z5361,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨Z2570,Z6326,Z2570,Z2570⟩,⟨Z3276,Z7054,Z3276,Z3276⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3311 u120 120),Z7085,(R u1 Z18 1)⟩,⟨Z913,(R (R Z4745 u8 8) u72 72),Z913,Z913⟩,⟨(R u27 Z1571 27),Z5403,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2593,(R (R Z6368 u35 35) u99 99),Z2593,Z2593⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3572,Z7358,(R (R Z271 u8 8) u38 38)⟩,⟨(R u85 Z1069 85),(R (R Z4817 u8 8) u72 72),(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R u37 Z1883 37),(R Z5776 u36 36),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R Z2777 u38 38),(R (R Z6593 u35 35) u99 99),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u44 Z583 44),Z3833,(R (R Z7503 u35 35) u99 99),(R u44 Z583 44)⟩,⟨Z1203,Z4944,Z1203,Z1203⟩,⟨(R u44 Z2236 44),(R (R Z5995 u35 35) u99 99),(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u57 Z2949 57),Z6800,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z755,Z4308,Z7759,Z755⟩,⟨(R u27 Z1396 27),Z5163,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2432,Z6156,Z2432,Z2432⟩,⟨Z3187,Z6947,Z3187,Z3187⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3353,Z7131,(R u1 Z41 1)⟩,⟨(R u27 Z954 27),(R (R (R Z4764 u8 8) u72 72) u120 120),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1626,(R (R Z5469 u36 36) u120 120),Z1626,Z1626⟩,⟨Z2651,Z6397,Z2651,Z2651⟩⟩,⟨⟨(R (R Z349 u69 69) u72 72),Z3635,Z7390,(R (R Z349 u69 69) u72 72)⟩,⟨Z1111,(R (R Z4851 u8 8) u72 72),Z1111,Z1111⟩,⟨(R u104 (R u101 Z1988 101) 104),(R Z5812 u120 120),(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,⟨Z2828,Z6692,Z2828,Z2828⟩⟩,⟨⟨Z642,Z3876,Z7552,Z642⟩,⟨Z1232,Z5029,Z1232,Z1232⟩,⟨(R u101 Z2317 101),Z6021,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z2981 121),Z6844,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z777,Z4532,(R (R Z7788 u35 35) u99 99),Z777⟩,⟨(R u91 Z1428 91),Z5190,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u104 Z2469 104),Z6256,(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨Z3219,Z6995,Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3401,Z7164,(R u1 Z91 1)⟩,⟨Z1001,(R (R Z4781 u8 8) u72 72),Z1001,Z1001⟩,⟨(R u94 Z1648 94),Z5508,(R u94 Z1648 94),(R u94 Z1648 94)⟩,⟨Z2687,(R (R Z6534 u35 35) u99 99),Z2687,Z2687⟩⟩,⟨⟨(R u74 Z492 74),Z3746,Z7424,(R u74 Z492 74)⟩,⟨(R u94 Z1136 94),(R (R Z4868 u8 8) u72 72),(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨(R u121 Z2106 121),(R Z5858 u120 120),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2864,Z6734,Z2864,Z2864⟩⟩,⟨⟨Z686,(R (R Z3992 u8 8) u72 72),Z7647,Z686⟩,⟨Z1307,Z5080,Z1307,Z1307⟩,⟨Z2358,Z6078,Z2358,Z2358⟩,⟨Z3089,Z6875,Z3089,Z3089⟩⟩,⟨⟨Z813,Z4668,Z7842,Z813⟩,⟨(R u94 Z1529 94),Z5305,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨Z2541,Z6296,Z2541,Z2541⟩,⟨Z3264,Z7026,Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z176,Z3496,(R (R Z7311 u35 35) u99 99),Z176⟩,⟨Z1026,(R (R Z4797 u8 8) u72 72),Z1026,Z1026⟩,⟨(R Z1737 u38 38),Z5707,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u101 Z2732 101),Z6566,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u27 Z524 27),Z3794,(R (R Z7458 u35 35) u99 99),(R u27 Z524 27)⟩,⟨(R u85 Z1178 85),(R (R Z4887 u8 8) u72 72),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u74 Z2162 74),Z5965,(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨(R u121 Z2933 121),Z6775,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u94 (R u74 Z716 74) 94),Z4104,Z7679,(R u94 (R u74 Z716 74) 94)⟩,⟨(R u91 Z1379 91),Z5100,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2401,Z6124,Z2401,Z2401⟩,⟨(R u121 Z3138 121),Z6922,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4724,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u94 Z1546 94),(R Z5377 u36 36),(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨Z2577,Z6334,Z2577,Z2577⟩,⟨Z3280,Z7062,Z3280,Z3280⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3316 u120 120),Z7091,(R u65 Z23 65)⟩,⟨Z924,(R (R Z4750 u8 8) u72 72),Z924,Z924⟩,⟨(R u91 Z1585 91),(R Z5408 u120 120),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2618 u35 35),Z6380,(R Z2618 u35 35),(R Z2618 u35 35)⟩⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),Z3589,(R (R Z7364 u35 35) u99 99),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨(R u85 Z1077 85),(R (R (R Z4834 u8 8) u72 72) u120 120),(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R u101 Z1895 101),(R (R Z5784 u36 36) u120 120),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R (R Z2800 u102 102) u120 120),(R (R Z6600 u35 35) u99 99),(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨Z596,Z3854,Z7510,Z596⟩,⟨Z1210,(R Z4948 u120 120),Z1210,Z1210⟩,⟨Z2276,Z6007,Z2276,Z2276⟩,⟨(R u57 Z2953 57),Z6804,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z763,Z4364,Z7763,Z763⟩,⟨(R u27 Z1400 27),Z5172,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2438,Z6160,Z2438,Z2438⟩,⟨(R u94 Z3194 94),Z6954,(R u94 Z3194 94),(R u94 Z3194 94)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3372,Z7135,(R u74 (R u65 Z63 65) 74)⟩,⟨(R u91 Z971 91),(R (R Z4768 u8 8) u72 72),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1630 u30 30),Z5478,(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨Z2658,Z6456,Z2658,Z2658⟩⟩,⟨⟨(R u1 Z421 1),Z3661,Z7395,(R u1 Z421 1)⟩,⟨(R u85 Z1124 85),(R (R Z4856 u8 8) u72 72),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u104 Z2042 104),Z5816,(R u104 Z2042 104),(R u104 Z2042 104)⟩,⟨Z2847,Z6715,Z2847,Z2847⟩⟩,⟨⟨Z648,Z3881,Z7556,Z648⟩,⟨(R (R Z1251 u72 72) u120 120),(R Z5043 u120 120),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z2329,Z6028,Z2329,Z2329⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z6850 u35 35) u99 99),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z783,Z4548,(R (R Z7792 u35 35) u99 99),Z783⟩,⟨Z1447,(R Z5198 u36 36),Z1447,Z1447⟩,⟨Z2477,Z6270,Z2477,Z2477⟩,⟨Z3237,Z6999,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3449,Z7168,(R u65 Z117 65)⟩,⟨Z1006,(R (R Z4785 u8 8) u72 72),Z1006,Z1006⟩,⟨Z1652,(R Z5568 u120 120),Z1652,Z1652⟩,⟨(R Z2694 u120 120),Z6547,(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨(R u74 Z498 74),Z3752,Z7430,(R u74 Z498 74)⟩,⟨(R u94 Z1141 94),(R (R (R Z4872 u8 8) u72 72) u120 120),(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨(R u44 Z2118 44),(R Z5869 u120 120),(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨Z2872,Z6743,Z2872,Z2872⟩⟩,⟨⟨Z701,(R (R Z4007 u8 8) u72 72),Z7651,Z701⟩,⟨(R u94 Z1344 94),Z5086,(R u94 Z1344 94),(R u94 Z1344 94)⟩,⟨Z2368,Z6086,Z2368,Z2368⟩,⟨Z3100,Z6879,Z3100,Z3100⟩⟩,⟨⟨(R Z824 u72 72),Z4688,Z7848,(R Z824 u72 72)⟩,⟨(R u94 Z1534 94),Z5315,(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨Z2554,Z6310,Z2554,Z2554⟩,⟨Z3268,Z7030,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3512,Z7317,(R Z188 u72 72)⟩,⟨Z1030,(R (R Z4801 u8 8) u72 72),Z1030,Z1030⟩,⟨(R Z1759 u102 102),Z5736,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u101 Z2740 101),(R (R Z6579 u35 35) u99 99),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u91 Z546 91),Z3813,Z7475,(R u91 Z546 91)⟩,⟨Z1183,(R (R (R Z4894 u8 8) u72 72) u120 120),Z1183,Z1183⟩,⟨Z2209,Z5971,Z2209,Z2209⟩,⟨(R u121 Z2937 121),Z6779,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z728,Z4168,Z7686,Z728⟩,⟨(R u91 Z1383 91),Z5113,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2409,Z6132,Z2409,Z2409⟩,⟨(R u121 Z3149 121),Z6929,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z884,(R (R Z4733 u8 8) u72 72),Z884,Z884⟩,⟨(R u94 Z1550 94),Z5383,(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨Z2581,Z6340,Z2581,Z2581⟩,⟨Z3284,Z7067,Z3284,Z3284⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40263 ok40263)

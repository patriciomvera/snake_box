import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s24705 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408231) (lf 57349) (lf 57349)) (node (lf 12550774947) (lf 8486340029205837201436) (lf 12550774947) (lf 12550774947)) (node (lf 16040845519) (lf 8560289130689348747284) (lf 16040845519) (lf 16040845519)) (lf 141303419347177)) (node (node (lf 6198790635083801870468) (lf 878294296514854936) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 106114751766673) (lf 8486511182484352008250) (lf 106114751766673) (lf 106114751766673)) (node (lf 68725718605909) (lf 140749300564016) (lf 68725718605909) (lf 68725718605909)) (lf 16980598971)) (node (node (lf 7822122132367603810436) (lf 878300895061114926) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16980074677) (lf 140746616209416) (lf 16980074677) (lf 16980074677)) (lf 7315693667) (lf 141304224686305)) (node (node (lf 990878240020267148) (lf 1035953271707844708) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1459212463387459588) (lf 84671925010446) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 8855486620552901755048) (lf 3424565))) (node (node (node (lf 1335443) (lf 3482023) (lf 1335443) (lf 1335443)) (node (lf 1941677) (lf 7084324435803647606824) (lf 1941677) (lf 1941677)) (node (lf 1744981) (lf 120958090969136) (lf 1744981) (lf 1744981)) (lf 2056419)) (node (node (lf 774704907479523460) (lf 878304192388087836) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 134152768102548) (lf 76974940848136) (lf 134152768102548) (lf 134152768102548)) (node (lf 9298167940976811278492) (lf 8560289157077627813956) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 16980599021)) (node (node (lf 14429708439) (lf 1135014320561684532) (lf 14429708439) (lf 14429708439)) (node (lf 1135012671697354908) (lf 8781289767206029213708) (lf 1135012671697354908) (lf 1135012671697354908)) (lf 1062977070778040516) (lf 3326211)) (node (node (lf 999903581552427150) (lf 1008892088102420508) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 7896134315035445444742) (lf 7305703364793423233038) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 1941613) (lf 3375425))) (node (node (node (lf 10000343173) (lf 3416479) (lf 10000343173) (lf 10000343173)) (node (lf 12819243183) (lf 1035937876733116456) (lf 12819243183) (lf 12819243183)) (node (lf 1098995421161226388) (lf 129755660517446) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 16712114357)) (node (node (lf 927837191354310790) (lf 109964250300446) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 8120639541) (lf 84671522357256) (lf 8120639541) (lf 8120639541)) (node (lf 123710025162911) (lf 140752253354076) (lf 123710025162911) (lf 123710025162911)) (lf 14093889002893577273406)) (node (node (lf 32437673631771) (lf 131954483134528) (lf 32437673631771) (lf 32437673631771)) (node (lf 12953575599) (lf 129751768203276) (lf 12953575599) (lf 12953575599)) (lf 1071984270166999238) (lf 3211535)) (node (node (lf 6912548903) (lf 1135030261064368224) (lf 6912548903) (lf 6912548903)) (node (lf 12175328519692063621130) (lf 130851414065166) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 8855504637150434525356) (lf 3195211))) (node (node (node (lf 10134610055) (lf 107214464483380) (lf 10134610055) (lf 10134610055)) (node (lf 35737416622121) (lf 9298276000423524368428) (lf 35737416622121) (lf 35737416622121)) (node (lf 6241869907) (lf 140752387571806) (lf 6241869907) (lf 6241869907)) (lf 140754200461544)) (node (node (lf 945840594210685075) (lf 1035935127954047016) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 16711622809) (lf 8117360100739585015816) (lf 16711622809) (lf 16711622809)) (lf 8657838173) (lf 70927023808577)) (node (node (lf 15944730714125) (lf 1035944475614822484) (lf 15944730714125) (lf 15944730714125)) (node (lf 141300197744817) (lf 129751768203276) (lf 141300197744817) (lf 141300197744817)) (lf 136905372803303) (lf 3490079)) (node (node (lf 7046766601) (lf 9297996766251510611992) (lf 7046766601) (lf 7046766601)) (node (lf 14832738445) (lf 129752305074196) (lf 14832738445) (lf 14832738445)) (lf 140203907735727) (lf 3539287)))) (node (node (node (node (lf 155655) (lf 3309929) (lf 155655) (lf 155655)) (node (lf 128655344124076) (lf 1080987066340999196) (lf 128655344124076) (lf 128655344124076)) (node (lf 22549364814) (lf 1261594) (lf 22549364814) (lf 22549364814)) (lf 1153054011731837160)) (node (node (lf 7379454317793767399558) (lf 109964250251288) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 132504104607913) (lf 9298276008120105762874) (lf 132504104607913) (lf 132504104607913)) (node (lf 68725718556701) (lf 108864805060676) (lf 68725718556701) (lf 68725718556701)) (lf 16846250171)) (node (node (lf 7822230220957885309060) (lf 131954482987054) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12953493677) (lf 8560289124092278980616) (lf 12953493677) (lf 12953493677)) (lf 64328745918533) (lf 141303956119745)) (node (node (lf 52231030431759) (lf 1144039662764933220) (lf 52231030431759) (lf 52231030431759)) (node (lf 125908377215173) (lf 8781343811501069385742) (lf 125908377215173) (lf 125908377215173)) (lf 7449976939) (lf 3408183))) (node (node (node (lf 1089541) (lf 3252619) (lf 1089541) (lf 1089541)) (node (lf 130304007577741) (lf 9371720700947792756776) (lf 130304007577741) (lf 130304007577741)) (node (lf 12544308438262509879316) (lf 130853695766576) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 2007157)) (node (node (lf 918828892453707908) (lf 963877533110681628) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1396149973103722518) (lf 78074452492296) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 69825498701911) (lf 122059079008326) (lf 69825498701911) (lf 69825498701911)) (lf 17249050861)) (node (node (lf 1261038683667218452) (lf 954870335869190202) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 1564735) (lf 8117234002149041668108) (lf 1564735) (lf 1564735)) (lf 1892455) (lf 3383707)) (node (node (lf 3020234787) (lf 810740301567524904) (lf 3020234787) (lf 3020234787)) (node (lf 128106595147973) (lf 107761669537806) (lf 128106595147973) (lf 128106595147973)) (lf 1639378441399517228) (lf 3547567))) (node (node (node (lf 13221666949) (lf 3383707) (lf 13221666949) (lf 13221666949)) (node (lf 105015240155279) (lf 8412724196293774934056) (lf 105015240155279) (lf 105015240155279)) (node (lf 52232641470535) (lf 1818718) (lf 52232641470535) (lf 52232641470535)) (lf 16443547861)) (node (node (lf 97316510998665) (lf 1135014319085289502) (lf 97316510998665) (lf 97316510998665)) (node (lf 3825541145) (lf 96766150443016) (lf 3825541145) (lf 3825541145)) (node (lf 122610245099679) (lf 140752387571806) (lf 122610245099679) (lf 122610245099679)) (lf 141304358756543)) (node (node (lf 85232590957989897477251082) (lf 116561655914580) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12819325087) (lf 96766418878476) (lf 12819325087) (lf 12819325087)) (lf 1071983720075411622) (lf 3391763)) (node (node (lf 15503515811) (lf 6862900447727854010392) (lf 15503515811) (lf 15503515811)) (node (lf 1925325) (lf 8781650056275731136526) (lf 1925325) (lf 1925325)) (lf 1957999) (lf 3244369))) (node (node (node (lf 13356032135) (lf 116561319952468) (lf 13356032135) (lf 13356032135)) (node (lf 1369129474381430824) (lf 8486340039101441851438) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 14967087323) (lf 130857722298476) (lf 14967087323) (lf 14967087323)) (lf 140754200363192)) (node (node (lf 46731190542357) (lf 1144021519011135528) (lf 46731190542357) (lf 46731190542357)) (node (lf 1564859) (lf 107761266884616) (lf 1564859) (lf 1564859)) (lf 15101313244) (lf 70926889394241)) (node (node (lf 1279072873654468628) (lf 1035945575126450262) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 141300197695665) (lf 8707854071681992327180) (lf 141300197695665) (lf 141300197695665)) (lf 136904835915945) (lf 3457321)) (node (node (lf 97318121824393) (lf 900812294920142876) (lf 97318121824393) (lf 97318121824393)) (node (lf 778319) (lf 8117360107336654782484) (lf 778319) (lf 778319)) (lf 9372026984762366017742) (lf 3244381)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244397) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3288702989) (lf 6862945487022662680606) (lf 3288702989) (lf 3288702989)) (node (lf 5839167571) (lf 130852219371546) (lf 5839167571) (lf 5839167571)) (lf 1153054011597586608)) (node (node (lf 221195) (lf 131954482806808) (lf 221195) (lf 221195)) (node (lf 8855301943827497320616) (lf 1117018065336205412) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 12839492372788973043740) (lf 120959433146436) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 70926889607277)) (node (node (lf 5838725143) (lf 878307492533633076) (lf 5838725143) (lf 5838725143)) (node (lf 16980123821) (lf 78074720927756) (lf 16980123821) (lf 16980123821)) (lf 128108474425541) (lf 9482770506747171569856)) (node (node (lf 105014032031887) (lf 1144040762276560998) (lf 105014032031887) (lf 105014032031887)) (node (lf 8412634141899923931268) (lf 1163278) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 15906726115) (lf 3522871))) (node (node (node (lf 4630585349) (lf 3449251) (lf 4630585349) (lf 4630585349)) (node (lf 61026184060943) (lf 8264952085320225423400) (lf 61026184060943) (lf 61026184060943)) (node (lf 117112149942421) (lf 122058944790596) (lf 117112149942421) (lf 117112149942421)) (lf 8121131061)) (node (node (lf 9961593105864873598986) (lf 131954482839580) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 1564839) (lf 8190993954647226564616) (lf 1564839) (lf 1564839)) (node (lf 69825364451359) (lf 8191345269503022563398) (lf 69825364451359) (lf 69825364451359)) (lf 16980549853)) (node (node (lf 101715094446217) (lf 1135014320964337722) (lf 101715094446217) (lf 101715094446217)) (node (lf 8523358271) (lf 84671790792716) (lf 8523358271) (lf 8523358271)) (lf 13208337187768711561254) (lf 3326217)) (node (node (lf 6778363945) (lf 131952670801960) (lf 6778363945) (lf 6778363945)) (node (lf 127556839325892) (lf 9445615749340171108366) (lf 127556839325892) (lf 127556839325892)) (lf 139104127639781) (lf 3260741))) (node (node (node (lf 2617319431) (lf 13423370251) (lf 2617319431) (lf 2617319431)) (node (lf 12819226767) (lf 9371954888128416448552) (lf 12819226767) (lf 12819226767)) (node (lf 122609976533143) (lf 2097280) (lf 122609976533143) (lf 122609976533143)) (lf 2039929)) (node (node (lf 96766755192968) (lf 878300894658461736) (lf 96766755192968) (lf 96766755192968)) (node (lf 12416622761) (lf 120955406614536) (lf 12416622761) (lf 12416622761)) (node (lf 9371954918371161194702) (lf 140753327095916) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 1153061709118423230)) (node (node (lf 120409073885339) (lf 126457260564582) (lf 120409073885339) (lf 120409073885339)) (node (lf 17114325151) (lf 8117450174931155845132) (lf 17114325151) (lf 17114325151)) (lf 66527500754985) (lf 3490073)) (node (node (lf 1384489) (lf 6862972505321892069400) (lf 1384489) (lf 1384489)) (node (lf 1794243) (lf 7231817312605183361044) (lf 1794243) (lf 1794243)) (lf 13503584176538450182222) (lf 3375445))) (node (node (node (lf 1188972293469052934) (lf 126456924602470) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 106114751783081) (lf 7822257255745224917044) (lf 106114751783081) (lf 106114751783081)) (node (lf 14967070931) (lf 8191237171017337569328) (lf 14967070931) (lf 14967070931)) (lf 8389615707)) (node (node (lf 83418980732527781374738436) (lf 954870334929666092) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16845856923) (lf 9445615746041636225032) (lf 16845856923) (lf 16845856923)) (lf 6913040483) (lf 141304359002305)) (node (node (lf 121506572230805) (lf 1026943873429831776) (lf 121506572230805) (lf 121506572230805)) (node (lf 581699) (lf 8707908114877520871436) (lf 581699) (lf 581699)) (lf 136904835899593) (lf 3440943)) (node (node (lf 128105521225897) (lf 9297915703657241051164) (lf 128105521225897) (lf 128105521225897)) (node (lf 7449731143) (lf 108861583835156) (lf 7449731143) (lf 7449731143)) (lf 9372026984762097385646) (lf 3277151)))) (node (node (node (node (lf 1597573) (lf 3211631) (lf 1597573) (lf 1597573)) (node (lf 1450157) (lf 9150422816960100646942) (lf 1450157) (lf 1450157)) (node (lf 14295916691) (lf 9445777885523826507802) (lf 14295916691) (lf 14295916691)) (lf 1666398940121808978)) (node (node (lf 1206988891270258698) (lf 878294296783290396) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 1482805) (lf 1135039062526099552) (lf 1482805) (lf 1482805)) (node (lf 123709890928797) (lf 130855037943876) (lf 123709890928797) (lf 123709890928797)) (lf 14020102025499227619420)) (node (node (lf 14429659287) (lf 1026927929504596020) (lf 14429659287) (lf 14429659287)) (node (lf 16980025501) (lf 8117206980551277395980) (lf 16980025501) (lf 16980025501)) (lf 134705812644037) (lf 3195139)) (node (node (lf 855771350710796430) (lf 1135043458626453624) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12027664488512300269574) (lf 129751902421006) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 16846282987) (lf 3473723))) (node (node (node (lf 172037) (lf 3187075) (lf 172037) (lf 172037)) (node (lf 11142328850567662002214) (lf 9150422822457658785832) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 134704470204565) (lf 140750642741316) (lf 134704470204565) (lf 134704470204565)) (lf 7852433461)) (node (node (lf 783713206245908614) (lf 878294296917508126) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 1515577) (lf 7231790284410349322248) (lf 1515577) (lf 1515577)) (node (lf 105785658228184424664121374) (lf 122060555403356) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 70927023726687)) (node (node (lf 101165338640520) (lf 963877535526600768) (lf 101165338640520) (lf 101165338640520)) (node (lf 4228243487) (lf 1146892) (lf 4228243487) (lf 4228243487)) (lf 131407277777063) (lf 3260685)) (node (node (lf 10773348923201055637508) (lf 131953476108340) (lf 10773348923201055637508) (lf 10773348923201055637508)) (node (lf 127556839309448) (lf 120955809267726) (lf 127556839309448) (lf 127556839309448)) (lf 132507057627309) (lf 3211591))) (node (node (node (lf 4764852231) (lf 107213659177000) (lf 4764852231) (lf 4764852231)) (node (lf 8781505959783715618958) (lf 9150449846254446313516) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 122060220711062) (lf 130856648556636) (lf 122060220711062) (lf 122060220711062)) (lf 1693423836756607032)) (node (node (lf 10109185061857406386195) (lf 954870334661230632) (lf 10109185061857406386195) (lf 10109185061857406386195)) (node (lf 12953526425) (lf 130851011411976) (lf 12953526425) (lf 12953526425)) (lf 1843297) (lf 70927023841401)) (node (node (lf 981886983952629915) (lf 139651400097918) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 11806492703664705568816) (lf 8707754992490189996044) (lf 11806492703664705568816) (lf 11806492703664705568816)) (lf 132506789404901) (lf 3244315)) (node (node (lf 3825606697) (lf 8264979098121896673304) (lf 3825606697) (lf 3825606697)) (node (lf 14832738501) (lf 1212436) (lf 14832738501) (lf 14832738501)) (lf 140203907735787) (lf 3408215))) (node (node (node (lf 92919001391241) (lf 136352529252472) (lf 92919001391241) (lf 92919001391241)) (node (lf 132504104607919) (lf 9150422829054728552500) (lf 132504104607919) (lf 132504104607919)) (node (lf 16846119067) (lf 120958090969136) (lf 16846119067) (lf 16846119067)) (lf 8255266875)) (node (node (lf 117108257235077) (lf 131954482970668) (lf 117108257235077) (lf 117108257235077)) (node (lf 12953542813) (lf 122054918258696) (lf 12953542813) (lf 12953542813)) (lf 15772475619) (lf 141304358904001)) (node (node (lf 10537312397) (lf 131956429316192) (lf 10537312397) (lf 10537312397)) (node (lf 1630403) (lf 7231790287708884205582) (lf 1630403) (lf 1630403)) (lf 136905372803241) (lf 3309873)) (node (node (lf 1044931881915957384) (lf 9150395794262824747036) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 7449731087) (lf 120956211920916) (lf 7449731087) (lf 7449731087)) (lf 132507192107185) (lf 3490145))))) (node (node (node (node (node (lf 90117) (lf 3457383) (lf 90117) (lf 90117)) (node (lf 12550791331) (lf 9150422815860589019164) (lf 12550791331) (lf 12550791331)) (node (lf 14966972559) (lf 8707908119275567382548) (lf 14966972559) (lf 14966972559)) (lf 132507057856689)) (node (node (lf 7379382255801213173892) (lf 878300893584719896) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 132504104607917) (lf 1080987068354265146) (lf 132504104607917) (lf 132504104607917)) (node (lf 68725987057749) (lf 8560280138883256778800) (lf 68725987057749) (lf 68725987057749)) (lf 17114816747)) (node (node (lf 7822230220957885309074) (lf 878307492130979886) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12550774941) (lf 8191345235418162102280) (lf 12550774941) (lf 12550774941)) (lf 59930430971973) (lf 141304224686273)) (node (node (lf 1302559) (lf 131956697751652) (lf 1302559) (lf 1302559)) (node (lf 1459221259480481796) (lf 7231817309306648477710) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 9150666052579047833768) (lf 3506485))) (node (node (node (lf 1597587) (lf 3359091) (lf 1597587) (lf 1597587)) (node (lf 15906218125) (lf 8264916056523206393896) (lf 15906218125) (lf 15906218125)) (node (lf 51132995625029) (lf 122057602613296) (lf 51132995625029) (lf 51132995625029)) (lf 2056403)) (node (node (lf 918820095555379332) (lf 878307490923020316) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 516153) (lf 8117197971152999383048) (lf 516153) (lf 516153)) (node (lf 9298154428528259072156) (lf 8781650085962545086532) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 16980599005)) (node (node (lf 14429642887) (lf 1144021519816441908) (lf 14429642887) (lf 14429642887)) (node (lf 1135012671697289372) (lf 9445372553860781031436) (lf 1135012671697289372) (lf 1135012671697289372)) (lf 1099005867797004484) (lf 3449251)) (node (node (lf 1335331) (lf 756691608480841758) (lf 1335331) (lf 1335331)) (node (lf 8486430125394151096454) (lf 96766553096206) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 68726792429613) (lf 3408193))) (node (node (node (lf 13221568645) (lf 3473789) (lf 13221568645) (lf 13221568645)) (node (lf 11879702671) (lf 1117002670025932840) (lf 11879702671) (lf 11879702671)) (node (lf 9003002017000365523092) (lf 130855172161606) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16980549861)) (node (node (lf 79724190736521) (lf 954870333990141982) (lf 79724190736521) (lf 79724190736521)) (node (lf 4362543145) (lf 7231817306008113594376) (lf 4362543145) (lf 4362543145)) (node (lf 140202833862863) (lf 127558247841886) (lf 140202833862863) (lf 140202833862863)) (lf 14093889002892771967038)) (node (node (lf 50029859659795) (lf 1116999922857476160) (lf 50029859659795) (lf 50029859659795)) (node (lf 12953575583) (lf 130851279847436) (lf 12953575583) (lf 12953575583)) (lf 1071984270166999206) (lf 3244303)) (node (node (lf 6912598055) (lf 131956697333860) (lf 6912598055) (lf 6912598055)) (node (lf 1695949) (lf 140747018862606) (lf 1695949) (lf 1695949)) (lf 9298240007368015970476) (lf 3293515))) (node (node (node (lf 11208351879) (lf 107214867136570) (lf 11208351879) (lf 11208351879)) (node (lf 35737416605737) (lf 9372062976718496792620) (lf 35737416605737) (lf 35737416605737)) (node (lf 6241869851) (lf 129757942218856) (lf 6241869851) (lf 6241869851)) (lf 1153058410180968632)) (node (node (lf 1220629) (lf 131954482937896) (lf 1220629) (lf 1220629)) (node (lf 1531963) (lf 8191147077034557440008) (lf 1531963) (lf 1531963)) (lf 1585337444088922204) (lf 70927023611969)) (node (node (lf 51129237069845) (lf 131955624009812) (lf 51129237069845) (lf 51129237069845)) (node (lf 12953526449) (lf 130851279847436) (lf 12953526449) (lf 12953526449)) (lf 132506789404873) (lf 3195173)) (node (node (lf 57727649128457) (lf 6862900449926877265948) (lf 57727649128457) (lf 57727649128457)) (node (lf 15906480269) (lf 130851816718356) (lf 15906480269) (lf 15906480269)) (lf 140203773485231) (lf 3539291)))) (node (node (node (node (lf 286727) (lf 3539307) (lf 286727) (lf 286727)) (node (lf 128655344107682) (lf 9371954881531346681884) (lf 128655344107682) (lf 128655344107682)) (node (lf 2752590) (lf 120956614574106) (lf 2752590) (lf 2752590)) (lf 1085498367919587504)) (node (node (lf 7379454317793767399556) (lf 954870333587488792) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 132503030800529) (lf 1080987068756918336) (lf 132503030800529) (lf 132503030800529)) (node (lf 12839492374438441861204) (lf 8191246189211708604484) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 16846119099)) (node (node (lf 1237015) (lf 1116999921649516590) (lf 1237015) (lf 1237015)) (node (lf 12953493661) (lf 9445732839631948070920) (lf 12953493661) (lf 12953493661)) (lf 7315693637) (lf 141303419248833)) (node (node (lf 10551960982613777399830) (lf 131956831969382) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 125908377247941) (lf 96766553096206) (lf 125908377247941) (lf 125908377247941)) (lf 8255283307) (lf 3424567))) (node (node (node (lf 872488965) (lf 3375481) (lf 872488965) (lf 872488965)) (node (lf 15906218125) (lf 6862972514117985091624) (lf 15906218125) (lf 15906218125)) (node (lf 12544308434414017740820) (lf 108864805060676) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 8389599349)) (node (node (lf 1171471) (lf 1008913529384468508) (lf 1171471) (lf 1171471)) (node (lf 1564857) (lf 7231763262812585050120) (lf 1564857) (lf 1564857)) (node (lf 53332690001951) (lf 127556637229126) (lf 53332690001951) (lf 53332690001951)) (lf 17249050845)) (node (node (lf 10330428896601853558792) (lf 1035935129162006586) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4362592315) (lf 8559955859918876213260) (lf 4362592315) (lf 4362592315)) (lf 57731273482279) (lf 3178761)) (node (node (lf 6778331171) (lf 837761899331797032) (lf 6778331171) (lf 6778331171)) (node (lf 110514274869385) (lf 8117450176030667472910) (lf 110514274869385) (lf 110514274869385)) (lf 13429788191944845590572) (lf 3178821))) (node (node (node (lf 1105927) (lf 3408255) (lf 1105927) (lf 1105927)) (node (lf 131404458762415) (lf 1080987067146305576) (lf 131404458762415) (lf 131404458762415)) (node (lf 1540282755446358038) (lf 1900648) (lf 1540282755446358038) (lf 1540282755446358038)) (lf 16443547829)) (node (node (lf 79724123619464) (lf 1144021518340046878) (lf 79724123619464) (lf 79724123619464)) (node (lf 8120639529) (lf 107761266884616) (lf 8120639529) (lf 8120639529)) (node (lf 140202699612319) (lf 129757942218856) (lf 140202699612319) (lf 140202699612319)) (lf 140204578824415)) (node (node (lf 85232590957988797898440714) (lf 117661167542358) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 17114325179) (lf 8560081960708442816524) (lf 17114325179) (lf 17114325179)) (lf 1908841) (lf 3227925)) (node (node (lf 15503581351) (lf 6346436649659320827928) (lf 15503581351) (lf 15503581351)) (node (lf 1695939) (lf 8707908115977032499214) (lf 1695939) (lf 1695939)) (lf 61030076833839) (lf 3260753))) (node (node (node (lf 1122313) (lf 117660831580246) (lf 1122313) (lf 1122313)) (node (lf 1369129474381414440) (lf 9150422825756193669166) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 14832853203) (lf 7305793455477668479024) (lf 14832853203) (lf 14832853203)) (lf 2056315)) (node (node (lf 29138736029701) (lf 878300894926897196) (lf 29138736029701) (lf 29138736029701)) (node (lf 16845889723) (lf 8191237149027105013768) (lf 16845889723) (lf 16845889723)) (lf 140752589668572) (lf 70926620958785)) (node (node (lf 1279072873654468620) (lf 131955758227542) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 1153027620231119024) (lf 8560289126291302236172) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 136905372803301) (lf 3522857)) (node (node (lf 128104984289447) (lf 7822176177757792567324) (lf 128104984289447) (lf 128104984289447)) (node (lf 909391) (lf 8560081965106489327636) (lf 909391) (lf 909391)) (lf 9372026984762366017710) (lf 3277149)))) (node (node (node (node (lf 1106053) (lf 3309933) (lf 1106053) (lf 1106053)) (node (lf 7315267629) (lf 6862999530218191224862) (lf 7315267629) (lf 7315267629)) (node (lf 6107619411) (lf 8191246166121964421146) (lf 6107619411) (lf 6107619411)) (lf 958547)) (node (node (lf 1155085) (lf 1116999920173121560) (lf 1155085) (lf 1155085)) (node (lf 8855234388183685070992) (lf 1117019164847833190) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 12839492374438441811996) (lf 122058944790596) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 68727732019293)) (node (node (lf 10268893331) (lf 109964250480692) (lf 10268893331) (lf 10268893331)) (node (lf 16980123805) (lf 7231763265011608305676) (lf 16980123805) (lf 16980123805)) (lf 130307497681093) (lf 9482770506746634698944)) (node (node (lf 122606218076303) (lf 136355549569144) (lf 122606218076303) (lf 122606218076303)) (node (lf 8412670170696942895236) (lf 120955809267726) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16846266603) (lf 3359035))) (node (node (node (lf 1409392645) (lf 3473785) (lf 1409392645) (lf 1409392645)) (node (lf 61026049777679) (lf 7896044225443127574568) (lf 61026049777679) (lf 61026049777679)) (node (lf 134705007206597) (lf 127556503011396) (lf 134705007206597) (lf 134705007206597)) (lf 8389566565)) (node (node (lf 87420906365063) (lf 1116999920441557020) (lf 87420906365063) (lf 87420906365063)) (node (lf 1564823) (lf 9445372551661757775880) (lf 1564823) (lf 1564823)) (node (lf 69825364418591) (lf 8560289158177139441734) (lf 69825364418591) (lf 69825364418591)) (lf 16980484317)) (node (node (lf 828746454143238280) (lf 1144021520219095098) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4228341807) (lf 9445426597056309575692) (lf 4228341807) (lf 4228341807)) (lf 131407277777123) (lf 3178765)) (node (node (lf 6778429481) (lf 1134999474738790440) (lf 6778429481) (lf 6778429481)) (node (lf 110514207752328) (lf 108861181181966) (lf 110514207752328) (lf 110514207752328)) (lf 139104396091621) (lf 3293509))) (node (node (node (lf 4764803079) (lf 107212853870620) (lf 4764803079) (lf 4764803079)) (node (lf 16040452239) (lf 9298275998224501112872) (lf 16040452239) (lf 16040452239)) (node (lf 122060220809414) (lf 122060555403356) (lf 122060220809414) (lf 122060220809414)) (lf 70926621024313)) (node (node (lf 96766755176584) (lf 878304193193394216) (lf 96766755176584) (lf 96766755176584)) (node (lf 12416622745) (lf 122054918258696) (lf 12416622745) (lf 12416622745)) (node (lf 8265145767599913156766) (lf 8707863122861712195676) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 1153061708313116862)) (node (node (lf 102815008776339) (lf 16107765955) (lf 102815008776339) (lf 102815008776339)) (node (lf 1581121) (lf 8560172032700990390284) (lf 1581121) (lf 1581121)) (lf 66527500738601) (lf 3522841)) (node (node (lf 3288670247) (lf 6862999526919656341528) (lf 3288670247) (lf 3288670247)) (node (lf 1925315) (lf 96766955749396) (lf 1925315) (lf 1925315)) (lf 13503516619794991923246) (lf 3391829))) (node (node (node (lf 1188972293469052932) (lf 16107307075) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 97318524493969) (lf 7896044232040197341236) (lf 97318524493969) (lf 97318524493969)) (node (lf 16846151899) (lf 8560172052492199690288) (lf 16846151899) (lf 16846151899)) (lf 8389615675)) (node (node (lf 117108257235091) (lf 1008913530458210348) (lf 117108257235091) (lf 117108257235091)) (node (lf 16845856923) (lf 108860778528776) (lf 16845856923) (lf 16845856923)) (lf 7181492323) (lf 141304358969585)) (node (node (lf 10537361549) (lf 1035951072684589152) (lf 10537361549) (lf 10537361549)) (node (lf 680003) (lf 8781695091172493295628) (lf 680003) (lf 680003)) (lf 136904835899561) (lf 3457327)) (node (node (lf 128104984289417) (lf 6862972507520915324956) (lf 128104984289417) (lf 128104984289417)) (node (lf 5302181903) (lf 8117459186528457113620) (lf 5302181903) (lf 5302181903)) (lf 9372022478413690945710) (lf 3318163)))) (node (node (node (node (lf 1204359) (lf 3285391) (lf 1204359) (lf 1204359)) (node (lf 11879686285) (lf 9297996769550045495326) (lf 11879686285) (lf 11879686285)) (node (lf 14698602707) (lf 107763951239216) (lf 14698602707) (lf 14698602707)) (lf 2056437)) (node (node (lf 9887652997285959254020) (lf 878296495806578716) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1387172460663054356) (lf 1144046261780856928) (lf 1387172460663054356) (lf 1387172460663054356)) (node (lf 139103322218653) (lf 8560280149878373056580) (lf 139103322218653) (lf 139103322218653)) (lf 14020088513050675347548)) (node (node (lf 10671546515) (lf 1035935128759353396) (lf 10671546515) (lf 10671546515)) (node (lf 16979959965) (lf 8190993956846249820172) (lf 16979959965) (lf 16979959965)) (lf 134706081079493) (lf 3227907)) (node (node (lf 999886538786652302) (lf 1144050657881211000) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12027736546106338197510) (lf 130851414065166) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 1958123) (lf 3506491))) (node (node (node (lf 4630683653) (lf 3219847) (lf 4630683653) (lf 4630683653)) (node (lf 91277957943850287122137102) (lf 9297996775047603634216) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1098999269653364932) (lf 1622086) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 16980582645)) (node (node (lf 927828394321764486) (lf 878300893987373086) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 4362543157) (lf 81372987424776) (lf 4362543157) (lf 4362543157)) (node (lf 105785658228184424395685918) (lf 127558113624156) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 69826438225983)) (node (node (lf 101165338624136) (lf 1008913531800387648) (lf 101165338624136) (lf 101165338624136)) (node (lf 8523341871) (lf 120955675049996) (lf 8523341871) (lf 8523341871)) (lf 128108608413863) (lf 3293453)) (node (node (lf 10773348927599102148612) (lf 131953878761530) (lf 10773348927599102148612) (lf 10773348927599102148612)) (node (lf 745551) (lf 122055320911886) (lf 745551) (lf 745551)) (lf 139104127590573) (lf 3227975))) (node (node (node (lf 9597689991) (lf 94567664214060) (lf 9597689991) (lf 9597689991)) (node (lf 1450033) (lf 9298023798844391161900) (lf 1450033) (lf 1450033)) (node (lf 999917328870719638) (lf 127558247841886) (lf 999917328870719638) (lf 999917328870719638)) (lf 1693419988130267192)) (node (node (lf 10134659219) (lf 963877533915988008) (lf 10134659219) (lf 10134659219)) (node (lf 16711688377) (lf 140746616209416) (lf 16711688377) (lf 16711688377)) (lf 6510338141) (lf 70927023841377)) (node (node (lf 981886983818403986) (lf 1008922877850550356) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1441222253865320504) (lf 120955675049996) (lf 1441222253865320504) (lf 1441222253865320504)) (lf 136904835916005) (lf 3490077)) (node (node (lf 3288670217) (lf 8412553050711841521688) (lf 3288670217) (lf 3288670217)) (node (lf 15906480325) (lf 120956211920916) (lf 15906480325) (lf 15906480325)) (lf 140203907735783) (lf 3424599))) (node (node (node (lf 110511187435657) (lf 138551552508028) (lf 110511187435657) (lf 110511187435657)) (node (lf 132503030849681) (lf 9297996781644673400884) (lf 132503030849681) (lf 132503030849681)) (node (lf 9224371956933029675162) (lf 127555160834096) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 17114833147)) (node (node (lf 117110136316053) (lf 1116999921515298860) (lf 117110136316053) (lf 117110136316053)) (node (lf 16980123835) (lf 127552476479496) (lf 16980123835) (lf 16980123835)) (lf 15504007331) (lf 141304358772929)) (node (node (lf 121506572181645) (lf 1117015865977405536) (lf 121506572181645) (lf 121506572181645)) (node (lf 1728707) (lf 81373390077966) (lf 1728707) (lf 1728707)) (lf 132506789159081) (lf 3326257)) (node (node (lf 1044936280432255112) (lf 7896044218846057807900) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 14966972615) (lf 127553281785876) (lf 14966972615) (lf 14966972615)) (lf 141303419363561) (lf 3514795))))) (node (node (node (node (node (lf 548869) (lf 3539303) (lf 548869) (lf 548869)) (node (lf 102266259734690) (lf 9297996768450533867548) (lf 102266259734690) (lf 102266259734690)) (node (lf 16040714383) (lf 107762474844186) (lf 16040714383) (lf 16040714383)) (lf 141303419347121)) (node (node (lf 7379454313395251101828) (lf 878304192119652376) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 132503030833297) (lf 9150611983537613340730) (lf 132503030833297) (lf 132503030833297)) (node (lf 53332555767837) (lf 8560289146082511536176) (lf 53332555767837) (lf 53332555767837)) (lf 17114816731)) (node (node (lf 7822230218758660702340) (lf 109964250431534) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16980074669) (lf 8560280116893024223240) (lf 16980074669) (lf 16980074669)) (lf 7315726437) (lf 141303956250849)) (node (node (lf 52228882915343) (lf 1117018065000661092) (lf 52228882915343) (lf 52228882915343)) (node (lf 11953940565910645915652) (lf 84671925010446) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 9150666052578913616040) (lf 3522869))) (node (node (node (lf 1597603) (lf 3391859) (lf 1597603) (lf 1597603)) (node (lf 11879686285) (lf 1080958479843557416) (lf 11879686285) (lf 11879686285)) (node (lf 51132995510293) (lf 127555160834096) (lf 51132995510293) (lf 51132995510293)) (lf 1859795)) (node (node (lf 918828891648401540) (lf 109964250284060) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 466967) (lf 8190984947447971807240) (lf 466967) (lf 466967)) (node (lf 1826911) (lf 9445777908613570691140) (lf 1826911) (lf 1826911)) (lf 17249050869)) (node (node (lf 7895918115861830975622) (lf 878307492936286266) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1135009372759752860) (lf 7231790286609372577804) (lf 1135009372759752860) (lf 1135009372759752860)) (lf 1099008066820260036) (lf 3514795)) (node (node (lf 1368227) (lf 774711504548495400) (lf 1368227) (lf 1368227)) (node (lf 8486466154191170060422) (lf 8191147080333092323342) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1639378441399517284) (lf 3440961))) (node (node (node (lf 10000375941) (lf 3539325) (lf 10000375941) (lf 10000375941)) (node (lf 16040468655) (lf 8265096200508301541416) (lf 16040468655) (lf 16040468655)) (node (lf 1098999269653250196) (lf 140750776959046) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 16980549845)) (node (node (lf 97316511015053) (lf 131954482855966) (lf 97316511015053) (lf 97316511015053)) (node (lf 4362543129) (lf 84671522357256) (lf 4362543129) (lf 4362543129)) (node (lf 140202833862815) (lf 129757271130206) (lf 140202833862815) (lf 140202833862815)) (lf 141304358887647)) (node (node (lf 85231410240267290920763402) (lf 1135014321366990912) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 17114341567) (lf 140746884644876) (lf 17114341567) (lf 17114341567)) (lf 1044962122311188646) (lf 3293455)) (node (node (lf 11745435815) (lf 136355549151352) (lf 11745435815) (lf 11745435815)) (node (lf 1679555) (lf 8560280120191559106574) (lf 1679555) (lf 1679555)) (lf 9298226494919463764140) (lf 3178833))) (node (node (node (lf 13355835527) (lf 107215269789760) (lf 13355835527) (lf 13355835527)) (node (lf 1369121227842879528) (lf 9372080991117006307372) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 6376087579) (lf 130857453863016) (lf 6376087579) (lf 6376087579)) (lf 140754200461496)) (node (node (lf 46730922074131) (lf 1116999921246863400) (lf 46730922074131) (lf 46730922074131)) (node (lf 172631513350203) (lf 8560081958509419560968) (lf 172631513350203) (lf 172631513350203)) (lf 141302345490653) (lf 70926889590881)) (node (node (lf 51129237069837) (lf 1117009268907638868) (lf 51129237069837) (lf 51129237069837)) (node (lf 17248559289) (lf 140746884644876) (lf 17248559289) (lf 17248559289)) (lf 132506789404841) (lf 3227941)) (node (node (lf 57728185999369) (lf 6420223628153316507676) (lf 57728185999369) (lf 57728185999369)) (node (lf 1695823) (lf 140747421515796) (lf 1695823) (lf 1695823)) (lf 140203773452463) (lf 3178845)))) (node (node (node (node (lf 548871) (lf 3178861) (lf 548871) (lf 548871)) (node (lf 128655344124066) (lf 9150611967044938924060) (lf 128655344124066) (lf 128655344124066)) (node (lf 22549364814) (lf 127553684439066) (lf 22549364814) (lf 22549364814)) (lf 1153054011731837104)) (node (node (lf 106507) (lf 1026927927625547800) (lf 106507) (lf 106507)) (node (lf 132504104607889) (lf 131956429357152) (lf 132504104607889) (lf 132504104607889)) (node (lf 12839366271999406669852) (lf 8560181070686570725444) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 9372081034554964132026)) (node (node (lf 2080579607) (lf 1135014320159031342) (lf 2080579607) (lf 2080579607)) (node (lf 16980123829) (lf 8781695088973470040072) (lf 16980123829) (lf 16980123829)) (lf 107598678076773038304280644) (lf 9482770506747171700960)) (node (node (lf 10551960982613777367054) (lf 1117019164512288870) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 8412670172896167502018) (lf 107761669537806) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 13355992209000642732130) (lf 3473719))) (node (node (node (lf 1409359877) (lf 3408249) (lf 1409359877) (lf 1409359877)) (node (lf 1433647) (lf 6862999535715749363752) (lf 1433647) (lf 1433647)) (node (lf 121510330785989) (lf 1605700) (lf 121510330785989) (lf 121510330785989)) (lf 8121131109)) (node (node (lf 9961593097067773902854) (lf 1026927927893983260) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 1515687) (lf 78074452492296) (lf 1515687) (lf 1515687)) (node (lf 69825498701855) (lf 129755660517446) (lf 69825498701855) (lf 69825498701855)) (lf 139104664527069)) (node (node (lf 1261038683667218440) (lf 131954483085370) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 4362592303) (lf 84671790792716) (lf 4362592303) (lf 4362592303)) (lf 61029942616135) (lf 3211529)) (node (node (lf 6778363939) (lf 864783497096069160) (lf 6778363939) (lf 6778363939)) (node (lf 128106595147913) (lf 8560172033800502018062) (lf 128106595147913) (lf 128106595147913)) (lf 1639378441399468076) (lf 3195205))) (node (node (node (lf 1006706695) (lf 3441023) (lf 1006706695) (lf 1006706695)) (node (lf 131403519221903) (lf 9150593959243499175976) (lf 131403519221903) (lf 131403519221903)) (node (lf 1540282755446259734) (lf 1933420) (lf 1540282755446259734) (lf 1540282755446259734)) (lf 16443416757)) (node (node (lf 792713258540826760) (lf 878296496611885096) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 8120639513) (lf 108860778528776) (lf 8120639513) (lf 8120639513)) (node (lf 140202699579551) (lf 130857453863016) (lf 140202699579551) (lf 140202699579551)) (lf 1153061709118554334)) (node (node (lf 85232590957989897410068490) (lf 123158725681248) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12819226783) (lf 7305793435686459179020) (lf 12819226783) (lf 12819226783)) (lf 66527500755045) (lf 3375385)) (node (node (lf 15503515783) (lf 6862945483724127797272) (lf 15503515783) (lf 15503515783)) (node (lf 1794255) (lf 9445777878926756741134) (lf 1794255) (lf 1794255)) (lf 69826438324271) (lf 3293521))) (node (node (node (lf 1188963496369373188) (lf 123158389719136) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 97318524526737) (lf 8486511175887282241582) (lf 97318524526737) (lf 97318524526737)) (node (lf 16846135515) (lf 107763951239216) (lf 16846135515) (lf 16846135515)) (lf 8523849851)) (node (node (lf 46732801155093) (lf 878307491996762156) (lf 46732801155093) (lf 46732801155093)) (node (lf 1532059) (lf 8560172030501967134728) (lf 1532059) (lf 1532059)) (lf 17181712606) (lf 141304359002353)) (node (node (lf 86322065875085) (lf 1117010368419266646) (lf 86322065875085) (lf 86322065875085)) (node (lf 1597507) (lf 8707863078881247084556) (lf 1597507) (lf 1597507)) (lf 132506789388489) (lf 3359023)) (node (node (lf 128104447402121) (lf 8264898035527627112476) (lf 128104447402121) (lf 128104447402121)) (node (lf 647183) (lf 107762072190996) (lf 647183) (lf 647183)) (lf 8855513644349823500462) (lf 3342685)))) (node (node (node (node (lf 1204357) (lf 3342701) (lf 1204357) (lf 1204357)) (node (lf 59926672416781) (lf 8264979101420431556638) (lf 59926672416781) (lf 59926672416781)) (node (lf 14430150867) (lf 127553684439066) (lf 14430150867) (lf 14430150867)) (lf 1007715)) (node (node (lf 1206980094170578948) (lf 1135014318682636312) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 8855301943827497320592) (lf 9371981940512506298464) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 123709890928845) (lf 127556503011396) (lf 123709890928845) (lf 123709890928845)) (lf 70926889492573)) (node (node (lf 10671562903) (lf 954870335466537012) (lf 10671562903) (lf 10671562903)) (node (lf 12148121757) (lf 7305550241306580729868) (lf 12148121757) (lf 12148121757)) (lf 134706081112293) (lf 9482761497348356702400)) (node (node (lf 122606218043535) (lf 138554572824700) (lf 122606218043535) (lf 122606218043535)) (node (lf 8412670172895966150788) (lf 122055320911886) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1941739) (lf 3391803))) (node (node (node (lf 106501) (lf 3506553) (lf 106501) (lf 106501)) (node (lf 61027123585039) (lf 8264979106917989695528) (lf 61027123585039) (lf 61027123585039)) (node (lf 121510330671253) (lf 129755526299716) (lf 121510330671253) (lf 121510330671253)) (lf 8389566549)) (node (node (lf 96217938927759) (lf 1135014318951071772) (lf 96217938927759) (lf 96217938927759)) (node (lf 1368215) (lf 81372987424776) (lf 1368215) (lf 1368215)) (node (lf 105785658228184424664186958) (lf 8781650087062056714310) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 9445872513900345131228)) (node (node (lf 84122707067016) (lf 109964250579008) (lf 84122707067016) (lf 84122707067016)) (node (lf 4228341791) (lf 107761535320076) (lf 4228341791) (lf 4228341791)) (lf 128108608643271) (lf 3195149)) (node (node (lf 6778429485) (lf 1144006673993547816) (lf 6778429485) (lf 6778429485)) (node (lf 1044945627757707400) (lf 8191246159524894654478) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 132507057823917) (lf 3342661))) (node (node (node (lf 1543626759) (lf 107212988088350) (lf 1543626759) (lf 1543626759)) (node (lf 131403384938639) (lf 9372080988917983051816) (lf 131403384938639) (lf 131403384938639)) (node (lf 122060220809366) (lf 127558113624156) (lf 122060220809366) (lf 122060220809366)) (lf 1693423836756607080)) (node (node (lf 1204243) (lf 878307491728326696) (lf 1204243) (lf 1204243)) (node (lf 16711622837) (lf 127552476479496) (lf 16711622837) (lf 16711622837)) (node (lf 9371954918371161129118) (lf 8781713150650979549278) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 1148555359906676926)) (node (node (lf 837756402579759250) (lf 136352865214584) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 70922862583857) (lf 108861046964236) (lf 70922862583857) (lf 70922862583857)) (lf 1621353597059760168) (lf 3162395)) (node (node (lf 2751782921) (lf 9371756720948718764056) (lf 2751782921) (lf 2751782921)) (node (lf 1925339) (lf 107762072190996) (lf 1925339) (lf 1925339)) (lf 13503584176538449985582) (lf 3490133))) (node (node (node (lf 84122371432583) (lf 16107724944) (lf 84122371432583) (lf 84122371432583)) (node (lf 132503030849705) (lf 8264979113515059462196) (lf 132503030849705) (lf 132503030849705)) (node (lf 14967070875) (lf 8191246178216592326704) (lf 14967070875) (lf 14967070875)) (lf 8523833435)) (node (node (lf 99516339658901) (lf 1026927928967725100) (lf 99516339658901) (lf 99516339658901)) (node (lf 12953542837) (lf 8191246156226359771144) (lf 12953542837) (lf 12953542837)) (lf 15504023779) (lf 141304358969537)) (node (node (lf 121506572230797) (lf 131956428505099) (lf 121506572230797) (lf 121506572230797)) (node (lf 811075) (lf 9445777877827245113356) (lf 811075) (lf 811075)) (lf 128108474212521) (lf 3178801)) (node (node (lf 128105521160329) (lf 8264925057125391384604) (lf 128105521160329) (lf 128105521160329)) (node (lf 7449862223) (lf 8191246162823429537812) (lf 7449862223) (lf 7449862223)) (lf 132507192107241) (lf 3342687)))) (node (node (node (node (lf 1335431) (lf 3309935) (lf 1335431) (lf 1335431)) (node (lf 15906250925) (lf 1080987066475216926) (lf 15906250925) (lf 15906250925)) (node (lf 14430134419) (lf 108863462883376) (lf 14430134419) (lf 14430134419)) (lf 2007267)) (node (node (lf 95118293082253) (lf 878297595318222876) (lf 95118293082253) (lf 95118293082253)) (node (lf 12416622741) (lf 5682227753418909384712) (lf 12416622741) (lf 12416622741)) (node (lf 9298167940976811344076) (lf 8707854102468317904964) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 17249050875)) (node (node (lf 14429642899) (lf 131954483036212) (lf 14429642899) (lf 14429642899)) (node (lf 864793395117523100) (lf 8559928838321111941132) (lf 864793395117523100) (lf 864793395117523100)) (lf 9003074085041039229124) (lf 3252619)) (node (node (lf 999903581552459926) (lf 1144052856904466556) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 127008023044231) (lf 140747018862606) (lf 127008023044231) (lf 127008023044231)) (lf 1925347) (lf 3522875))) (node (node (node (lf 565253) (lf 3375485) (lf 565253) (lf 565253)) (node (lf 11142328850567594819598) (lf 1008916278968844328) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 990909030104334484) (lf 120959567364166) (lf 990909030104334484) (lf 990909030104334484)) (lf 16712114405)) (node (node (lf 927837190414786694) (lf 878304192522305566) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 3825639465) (lf 8191020976244990836744) (lf 3825639465) (lf 3825639465)) (node (lf 140202833862875) (lf 129757136912476) (lf 140202833862875) (lf 140202833862875)) (lf 14093889002893577404510)) (node (node (lf 1269787) (lf 1026927930309902400) (lf 1269787) (lf 1269787)) (node (lf 8523341855) (lf 122055186694156) (lf 8523341855) (lf 8523341855)) (lf 131407143526599) (lf 3326221)) (node (node (lf 1368103) (lf 125357748519012) (lf 1368103) (lf 1368103)) (node (lf 876623) (lf 127552879132686) (lf 876623) (lf 876623)) (lf 9298240007368016167116) (lf 3342663))) (node (node (node (lf 10134560903) (lf 107213927612460) (lf 10134560903) (lf 10134560903)) (node (lf 26941189365801) (lf 9371810775139363586092) (lf 26941189365801) (lf 26941189365801)) (node (lf 1794139) (lf 129757271130206) (lf 1794139) (lf 1794139)) (lf 141303956283625)) (node (node (lf 10403094675) (lf 1008913530189774888) (lf 10403094675) (lf 10403094675)) (node (lf 12416524441) (lf 7231916385199915925512) (lf 12416524441) (lf 12416524441)) (lf 70925010329693) (lf 70927023841345)) (node (node (lf 981886983952621714) (lf 1026937269984591883) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1441222253865320496) (lf 122055186694156) (lf 1441222253865320496) (lf 1441222253865320496)) (lf 128108608659657) (lf 3359007)) (node (node (lf 7046832169) (lf 8486340027006813945880) (lf 7046832169) (lf 7046832169)) (node (lf 13758931085) (lf 122055723565076) (lf 13758931085) (lf 13758931085)) (lf 132507192058031) (lf 3473751))) (node (node (node (lf 110512261177481) (lf 139651064135806) (lf 110512261177481) (lf 110512261177481)) (node (lf 97318390276241) (lf 8486466146488078221370) (lf 97318390276241) (lf 97318390276241)) (node (lf 1810525) (lf 129754184122416) (lf 1810525) (lf 1810525)) (lf 16980599019)) (node (node (lf 117110136348821) (lf 1135014320024813612) (lf 117110136348821) (lf 117110136348821)) (node (lf 12550840493) (lf 129751499767816) (lf 12550840493) (lf 12550840493)) (lf 8634112179769926238370) (lf 141304224751857)) (node (node (lf 14832345237) (lf 1135030264486920288) (lf 14832345237) (lf 14832345237)) (node (lf 1859779) (lf 8559955861018387841038) (lf 1859779) (lf 1859779)) (lf 136904835670185) (lf 3375413)) (node (node (lf 11745468579) (lf 8264979100320919928860) (lf 11745468579) (lf 11745468579)) (node (lf 16040714439) (lf 129752305074196) (lf 16040714439) (lf 16040714439)) (lf 132507192074417) (lf 3457381))))) (node (node (node (node (node (lf 90119) (lf 3211625) (lf 90119) (lf 90119)) (node (lf 128654538801314) (lf 8486511165991677591580) (lf 128654538801314) (lf 128654538801314)) (node (lf 22549364814) (lf 108861986488346) (lf 22549364814) (lf 22549364814)) (lf 141303419314353)) (node (node (lf 7379454317793297612932) (lf 878307490654584856) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 106114751733905) (lf 9150620990736868098106) (lf 106114751733905) (lf 106114751733905)) (node (lf 68725987057693) (lf 8781650074967428808752) (lf 68725987057693) (lf 68725987057693)) (lf 17114816699)) (node (node (lf 7822230220957683957892) (lf 1026927929101942830) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16980074653) (lf 9445723832432693313544) (lf 16980074653) (lf 16980074653)) (lf 7047258181) (lf 141303956250817)) (node (node (lf 52228882882575) (lf 1135032463510175844) (lf 52228882882575) (lf 52228882882575)) (node (lf 117111747322053) (lf 8707556835206096961550) (lf 117111747322053) (lf 117111747322053)) (lf 1925227) (lf 3359031))) (node (node (node (lf 873787397950718084) (lf 3539315) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 15906250925) (lf 9297933724652820332584) (lf 15906250925) (lf 15906250925)) (node (lf 12544308438262509879364) (lf 129754184122416) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 137455329886418)) (node (node (lf 918828892453732493) (lf 954870333855924252) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 516119) (lf 8559919828922833928200) (lf 516119) (lf 516119)) (node (lf 53332690034719) (lf 120959567364166) (lf 53332690034719) (lf 53332690034719)) (lf 141304224653533)) (node (node (lf 1253401) (lf 109964250529850) (lf 1253401) (lf 1253401)) (node (lf 1135012671294636188) (lf 81373255860236) (lf 1135012671294636188) (lf 1135012671294636188)) (lf 1099008067021611204) (lf 3547567)) (node (node (lf 1859747) (lf 783718703803252776) (lf 1859747) (lf 1859747)) (node (lf 8486466157489704943750) (lf 7305793436785970806798) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1639370194860933164) (lf 3522881))) (node (node (node (lf 13221601413) (lf 3359103) (lf 13221601413) (lf 13221601413)) (node (lf 97318524477583) (lf 9298113868637915480104) (lf 97318524477583) (lf 97318524477583)) (node (lf 1761367) (lf 1802332) (lf 1761367) (lf 1761367)) (lf 16980549813)) (node (node (lf 97316511015049) (lf 1116999920575774750) (lf 97316511015049) (lf 97316511015049)) (node (lf 8120705081) (lf 8191047997842755108872) (lf 8120705081) (lf 8120705081)) (node (lf 140202699612375) (lf 130856782774366) (lf 140202699612375) (lf 140202699612375)) (lf 141304358887615)) (node (node (lf 85232590831888008332066826) (lf 1144021520621748288) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12819325103) (lf 7231916387398939181068) (lf 12819325103) (lf 12819325103)) (lf 1071984270166769830) (lf 3326223)) (node (node (lf 15503532199) (lf 6862891440528599253016) (lf 15503532199) (lf 15503532199)) (node (lf 1794253) (lf 8781641049076476379150) (lf 1794253) (lf 1794253)) (lf 9298240007367613317292) (lf 3211601))) (node (node (node (lf 13355901063) (lf 13423370384) (lf 13355901063) (lf 13355901063)) (node (lf 1369129474381430828) (lf 6862999539014284247086) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 104576584825608357357961242) (lf 140753058660456) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 136905574121656)) (node (node (lf 29139004497941) (lf 1135014319756378152) (lf 29139004497941) (lf 29139004497941)) (node (lf 1414197357364863002) (lf 7305793433487435923464) (lf 1414197357364863002) (lf 1414197357364863002)) (lf 140752589668572) (lf 70926889590849)) (node (node (lf 51129237020685) (lf 1135023667417153620) (lf 51129237020685) (lf 51129237020685)) (node (lf 17248559281) (lf 8560280119092047478796) (lf 17248559281) (lf 17248559281)) (lf 136904835915977) (lf 3309861)) (node (node (lf 89464347826477860678582280) (lf 6862945485923151052828) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 647239) (lf 96766955749396) (lf 647239) (lf 647239)) (lf 140203773255855) (lf 3195229)))) (node (node (node (node (lf 548883) (lf 3195245) (lf 548883) (lf 548883)) (node (lf 1417261) (lf 9298275991627431346204) (lf 1417261) (lf 1417261)) (node (lf 2752608) (lf 129752707727386) (lf 2752608) (lf 2752608)) (lf 1153054011731804336)) (node (node (lf 122891) (lf 1035935126880305176) (lf 122891) (lf 122891)) (node (lf 7084346957107568115856) (lf 1035953272043389028) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 12839492374438441861148) (lf 9445624786226239815748) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 2072701)) (node (node (lf 5838675991) (lf 878304193998700596) (lf 5838675991) (lf 5838675991)) (node (lf 12953428125) (lf 9445777875628221857800) (lf 12953428125) (lf 12953428125)) (lf 130307766132963) (lf 9482770506747171700928)) (node (node (lf 87421577519247) (lf 1135033563021803622) (lf 87421577519247) (lf 87421577519247)) (node (lf 7822338331541218279556) (lf 108861181181966) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 16040960235) (lf 3506487))) (node (node (node (lf 73733) (lf 3424633) (lf 73733) (lf 73733)) (node (lf 26941189316623) (lf 900818892795314216) (lf 26941189316623) (lf 26941189316623)) (node (lf 121510330785941) (lf 120959433146436) (lf 121510330785941) (lf 121510330785941)) (lf 8121131093)) (node (node (lf 9961593105863866925062) (lf 1035935127148740636) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1515671) (lf 8117206978352254140424) (lf 1515671) (lf 1515671)) (node (lf 52232909938719) (lf 140750776959046) (lf 52232909938719) (lf 52232909938719)) (lf 16980549869)) (node (node (lf 84122774184073) (lf 1116999922454822970) (lf 84122774184073) (lf 84122774184073)) (node (lf 4362592287) (lf 7231817308207136849932) (lf 4362592287) (lf 4362592287)) (lf 13208364209916567371814) (lf 3227913)) (node (node (lf 3557138473) (lf 1008898685172187176) (lf 3557138473) (lf 3557138473)) (node (lf 128106595131529) (lf 8707745986390446866446) (lf 128106595131529) (lf 128106595131529)) (lf 139104396091627) (lf 3227973))) (node (node (node (lf 1543577607) (lf 3539327) (lf 1543577607) (lf 1543577607)) (node (lf 11745419407) (lf 9298167911833444024360) (lf 11745419407) (lf 11745419407)) (node (lf 122609976631495) (lf 1949806) (lf 122609976631495) (lf 122609976631495)) (lf 9298276040562678857908)) (node (node (lf 96766755192972) (lf 878297596123529256) (lf 96766755192972) (lf 96766755192972)) (node (lf 12953526453) (lf 1114120) (lf 12953526453) (lf 12953526453)) (node (lf 140202699514015) (lf 130857722298476) (lf 140202699514015) (lf 140202699514015)) (lf 1153061709118554302)) (node (node (lf 102815008792731) (lf 125357748936804) (lf 102815008792731) (lf 102815008792731)) (node (lf 17114325167) (lf 107761535320076) (lf 17114325167) (lf 17114325167)) (lf 57731273498665) (lf 3408153)) (node (node (lf 8486285992611741450374) (lf 8264898033328603856920) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1925327) (lf 84672327663636) (lf 1925327) (lf 1925327)) (lf 69826438291503) (lf 3342673))) (node (node (node (lf 1188972292462395396) (lf 125357412974692) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 132503030849709) (lf 900822192135553076) (lf 132503030849709) (lf 132503030849709)) (node (lf 14832853147) (lf 8117450194722365145136) (lf 14832853147) (lf 14832853147)) (lf 8389615723)) (node (node (lf 46732801187861) (lf 109964250415148) (lf 46732801187861) (lf 46732801187861)) (node (lf 2056379) (lf 8781532959386884407304) (lf 2056379) (lf 2056379)) (lf 17181712604) (lf 141304359002337)) (node (node (lf 10537361557) (lf 1135024766928781398) (lf 10537361557) (lf 10537361557)) (node (lf 565315) (lf 8781650055176219508748) (lf 565315) (lf 565315)) (lf 132506789388457) (lf 3408175)) (node (node (lf 101716705222793) (lf 9150341751067296202780) (lf 101716705222793) (lf 101716705222793)) (node (lf 6375989319) (lf 8117450179329202356244) (lf 6375989319) (lf 6375989319)) (lf 9372026984762365821102) (lf 3162463)))) (node (node (node (node (lf 1335429) (lf 3162479) (lf 1335429) (lf 1335429)) (node (lf 7315234829) (lf 8486340030305348829214) (lf 7315234829) (lf 7315234829)) (node (lf 14698586323) (lf 129752707727386) (lf 14698586323) (lf 14698586323)) (lf 1007699)) (node (node (lf 1206988890263601156) (lf 1144021517937393688) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 8855301943827363070096) (lf 1117024664016584800) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 139103322218709) (lf 129755526299716) (lf 139103322218709) (lf 139103322218709)) (lf 14020102025499227619436)) (node (node (lf 10268893319) (lf 1008913530995081268) (lf 10268893319) (lf 10268893319)) (node (lf 16980025517) (lf 78074720927756) (lf 16980025517) (lf 16980025517)) (lf 130307766132933) (lf 3162371)) (node (node (lf 122608365592719) (lf 139654084452478) (lf 122608365592719) (lf 122608365592719)) (node (lf 1630279) (lf 127552879132686) (lf 1630279) (lf 1630279)) (lf 16040943843) (lf 3440955))) (node (node (node (lf 4630618117) (lf 3539321) (lf 4630618117) (lf 4630618117)) (node (lf 11142112670088899641358) (lf 8486340035802906968104) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 134705007206549) (lf 130855037943876) (lf 134705007206549) (lf 134705007206549)) (lf 8389566517)) (node (node (lf 113810124972175) (lf 1144021518205829148) (lf 113810124972175) (lf 113810124972175)) (node (lf 104465954029718) (lf 6493920521460625080328) (lf 104465954029718) (lf 104465954029718)) (node (lf 105784551419033653416149022) (lf 9445732873716808532038) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 2089087)) (node (node (lf 101165338640532) (lf 954870336271843392) (lf 101165338640532) (lf 101165338640532)) (node (lf 8523341883) (lf 108861046964236) (lf 8523341883) (lf 8523341883)) (lf 131407277777095) (lf 3244301)) (node (node (lf 10773132750418941853700) (lf 131952939237420) (lf 10773132750418941853700) (lf 10773132750418941853700)) (node (lf 127556839325832) (lf 8560181040999756775438) (lf 127556839325832) (lf 127556839325832)) (lf 139104396091565) (lf 3162439))) (node (node (node (lf 2617368583) (lf 92368640958504) (lf 2617368583) (lf 2617368583)) (node (lf 131404458745999) (lf 1080959579623637036) (lf 131404458745999) (lf 131404458745999)) (node (lf 118211594469526) (lf 129757136912476) (lf 118211594469526) (lf 118211594469526)) (lf 13872528070710125199416)) (node (node (lf 1812111379) (lf 109964250382376) (lf 1812111379) (lf 1812111379)) (node (lf 12953526441) (lf 129751499767816) (lf 12953526441) (lf 12953526441)) (node (lf 9371950412022486253726) (lf 9445795937305731367006) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 2105473)) (node (node (lf 981871590655615122) (lf 138551888470140) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1441187619047669808) (lf 8560181039900245147660) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 13282196222757368004648) (lf 3195163)) (node (node (lf 57727112241161) (lf 7822257240352062128152) (lf 57727112241161) (lf 57727112241161)) (node (lf 1053962173398220994) (lf 108861583835156) (lf 1053962173398220994) (lf 1053962173398220994)) (lf 13503584176538181550126) (lf 3359063))) (node (node (node (lf 110512261111941) (lf 136349106503747) (lf 110512261111941) (lf 110512261111941)) (node (lf 106114751783057) (lf 8486340042399976734772) (lf 106114751783057) (lf 106114751783057)) (node (lf 14698569883) (lf 8560181059691454447664) (lf 14698569883) (lf 14698569883)) (lf 8523833403)) (node (node (lf 117108525703317) (lf 1035935128222482476) (lf 117108525703317) (lf 117108525703317)) (node (lf 12953542829) (lf 120955406614536) (lf 12953542829) (lf 12953542829)) (lf 15369789603) (lf 141304358904033)) (node (node (lf 14832345243) (lf 131956428505155) (lf 14832345243) (lf 14832345243)) (node (lf 1614019) (lf 81373390077966) (lf 1614019) (lf 1614019)) (lf 136905372803273) (lf 3211569)) (node (node (lf 1044936280432255142) (lf 6862999529118679597084) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 6375989263) (lf 8560181044298291658772) (lf 6375989263) (lf 6375989263)) (lf 141303419363565) (lf 3440993)))) (node (node (node (node (lf 1597575) (lf 3342703) (lf 1597575) (lf 1597575)) (node (lf 1417357) (lf 6420241649148895789096) (lf 1417357) (lf 1417357)) (node (lf 8043744303020015894674) (lf 1441840) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 2007251)) (node (node (lf 112711552868493) (lf 878300893853155356) (lf 112711552868493) (lf 112711552868493)) (node (lf 16443154581) (lf 6493884492663606050824) (lf 16443154581) (lf 16443154581)) (node (lf 8265136760400524181660) (lf 9445723865418042146884) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 139105067180253)) (node (node (lf 10671546503) (lf 1116999922052169780) (lf 10671546503) (lf 10671546503)) (node (lf 1135012671697354924) (lf 8707502790911056789516) (lf 1135012671697354924) (lf 1135012671697354924)) (lf 1099008067021611234) (lf 3318163)) (node (node (lf 999903581552459918) (lf 756690508969213980) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 8486466157489772093634) (lf 7231916388498450808846) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 2056427) (lf 3350935))) (node (node (node (lf 9463472261) (lf 3391869) (lf 9463472261) (lf 9463472261)) (node (lf 11879702695) (lf 1026930677478359080) (lf 11879702695) (lf 11879702695)) (node (lf 1098999269653364884) (lf 122059079008326) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 16712114389)) (node (node (lf 927837191354318991) (lf 878307491057238046) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 3825639449) (lf 8559955857719852957704) (lf 3825639449) (lf 3825639449)) (node (lf 140202833862871) (lf 130856648556636) (lf 140202833862871) (lf 140202833862871)) (lf 14093889002893577404478)) (node (node (lf 17044376608787) (lf 1035935129564659776) (lf 17044376608787) (lf 17044376608787)) (node (lf 12953575611) (lf 127552744914956) (lf 12953575611) (lf 12953575611)) (lf 131407143297191) (lf 3162383)) (node (node (lf 3154452519) (lf 131956428898400) (lf 3154452519) (lf 3154452519)) (node (lf 876635) (lf 129751902421006) (lf 876635) (lf 876635)) (lf 9298240007368016167084) (lf 3162443))) (node (node (node (lf 13355786375) (lf 107214061830190) (lf 13355786375) (lf 13355786375)) (node (lf 35737416622125) (lf 1080987067414741036) (lf 35737416622125) (lf 35737416622125)) (node (lf 6376104027) (lf 130856782774366) (lf 6376104027) (lf 6376104027)) (lf 141303956185273)) (node (node (lf 14161191059) (lf 1026927928699289640) (lf 14161191059) (lf 14161191059)) (node (lf 16711622825) (lf 96766150443016) (lf 16711622825) (lf 16711622825)) (lf 8657838175) (lf 70927023808609)) (node (node (lf 1286173) (lf 1026937276360065108) (lf 1286173) (lf 1286173)) (node (lf 1441222253865271344) (lf 127552744914956) (lf 1441222253865271344) (lf 1441222253865271344)) (lf 128108608659625) (lf 3440927)) (node (node (lf 3825541129) (lf 9150422813661565763608) (lf 3825541129) (lf 3825541129)) (node (lf 15906611405) (lf 127553281785876) (lf 15906611405) (lf 15906611405)) (lf 140203907735759) (lf 3490135))) (node (node (node (lf 110512261243017) (lf 878287699444989976) (lf 110512261243017) (lf 110512261243017)) (node (lf 132503030833321) (lf 9150548933142830039098) (lf 132503030833321) (lf 132503030833321)) (node (lf 68725987057755) (lf 130853695766576) (lf 68725987057755) (lf 68725987057755)) (lf 16980599003)) (node (node (lf 6641530511650192507012) (lf 1144021519279570988) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12550840477) (lf 130851011411976) (lf 12550840477) (lf 12550840477)) (lf 1876069) (lf 141304224751809)) (node (node (lf 14832345229) (lf 1144037463741677664) (lf 14832345229) (lf 14832345229)) (node (lf 1613893) (lf 8781316789903305113614) (lf 1613893) (lf 1613893)) (lf 9150666052579048063144) (lf 3391797)) (node (node (lf 12550791341) (lf 8412553052910864777244) (lf 12550791341) (lf 12550791341)) (node (lf 13893165199) (lf 8707854076080038838292) (lf 13893165199) (lf 13893165199)) (lf 141303419363505) (lf 3359079))))))
set_option maxRecDepth 524288 in
private def p24705 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf0c1e6849e903b091c15b47f38fe62072725c5110a32189a724c377076e0e42723c6b90ba937de2028df68e3b00dc10b850b0e39022e046808a8ee30aa43c588310ee208e2722c8110b4d390e01f80a2811700ac04547318f3e1cc2045c40b0f8e1cd404a40898112004c0454e418b3609141034e3f80a637d2682c2a90c3234143c4425580c6095405e4e3d831e0ada71dc46b0c4d07d60fa82b68f230aa43d487908eaf20ec3ab4e198b3a386271cc72d0e6b20ec39a4e3786f60f5a3f5c93b128e1b7c4a147b18fd6206c3d84df98d0a1b423bbc02b03c6025c3bb826a94ab00ac6fc4a5394a6293c36f8a549c6b016c02080809c67094c6744e318c4216642a285f29c5f167c3134e2d8b3608223bdc79f0ef538ae20a8626904b209430c4e29808a05b406e81069a97006c0ae482384a6166c41147618ff61d8211ec2a91a9608f2712ce250c4d389e08a8dd09c031234407c7e70f8d01ce0c98e0080e3203c41d87c6800301cc00080708e9720a43a547f7905e1fda3aac75510721eaa3edc8310fb538961be859d07ad388e2cf859d0c4d388602d80c30179387e1298e0c8b2f0f5c2cc85970c4d208e106801d01811f4e41187d29c3b078c0374e1b85c6082a70cc1a70419385e36285ee9c2b0df43134e1388d2382a708c01502b51cf63cf873c8fcf20ec3f34e0f83b601ba706c59b0bdd382e2cd83d69c13016c0694e0780b6030c05d4e05805637ea701c59b0419380606e847502ad37fe01580969bfb1de43e64dfb877a3792404c809070537e604a87330e6a20e441d87550e5a051c004806e9bef093405e4df5805601ba6f9c2ed02b137c6080830b020937be2ff85ee9bdb010c043469d8d3a1a943134deb80be0eac1d14de983ba34ca6f3c1db04c9379604b8cf70b51378e10a8d309bc30fb45dd4d318056078c6984ddf8a6e0ea41d14ddd8e2a17843884ddb84a602f23bcc7f30ef1368e01b8da29bb300546ebc3e3015137560fa8131010d374e02483d9086a0e3a691c3df1a453746042808305ba04da6e7c1c119b1204e3f988129b9b0f740544dcb8bbe17641eb4dc9823a11526b9c34b1ae51cfe036873f10721caa6e3c7ad0f8d371601b8dc3812e37062048dbf8e7a1e7c3e74dbd812e1cdc037872f90521cba6ddc2db0aee19a26dcc7411b6f20ec4074db18af236c26dac3450df20daa6d9c14105cd211e42488469b630b7c3314daf88ca06140a34dad85660daa6d5cda1012d1eb641d87ac9b5333ec3994da39b4602526d3c57d1a89369620a84569b470e046d0c73d0f3e1ed26cfc7bb10521d0a3c0c8310f013676076829a8f2721243c94bd182ca2f426cdc565038d1c8e3c082e50e461e5a560c1651581071e0e385449b33143c313419f833e0a6a6cbc2df1add36560738d779aee0a6a6c9c5730cc5364632185b30d69361e1a785ec8faf18bc677865b0f0b361c3eb47278e4e1e126c7c67b0d99363642087d29b17058c6024d899b0604aa3c3c2a90cb61e1c6c3c84910551da616587689b0b1e94417c831105d360e39288349b0315b4308476983ce196c3b488211065067e3bf882c8337066c159819e9aff0a143084d7d82c62cb23d3c7270f4d1f763ee88039042200a6bdc63d1aea0ab43314d798c820b543314d779aee04a2411c8410e9d1ca639488230c3135de3bf874e9aeb13d42a2477f90821dfa6b9c6870da135c6394878705511ffe42487fe9a0704a41548d030e9935be31d86629adb192c15047a18f420d5a3a8c16517b51c9639287509ad71a1c3134d698666359e33982e49acb1ffc424874c9ac721243eb4d618cf61b3a6afc46f02ad357608c8d5b882a11526a1c63d1a85149e0e484fb0a85148630d8623087d04ee290861d0a4d04d609d82af0269356616f863f0ccd355e06e81569aab011c051436186d20d8415b48098f66155438fc71f1011204640887af90521eba6a9c3e1008a05ec0514d5185b619a2673c04719cd353e11d8d4d8552352e3b888310f150e8e1bc83a29a93011c1ee80a49a8b0b7c33444459a8a0acc369443d887a187c2224d478c36188c21d477390421dca09cc1190271351622a86230d9907ee0e3854683f307e415681fa9a870b7c3334d4181f6110269fc2e10cd134f617086668397072c69dc4f50a8534e631e86609a6f048426683511a6b115431186d09a6700d41088d31812e09943bbc73510761dda697c0bb017a02140418121069a0b746754d2d848a17b238ec0970e6e1c743d783829a571ce4694c81b0fd5349e1b7850b007a0e0a692c02f03c201ba691c59507ad34862c783d69a3f069c3134d1d844617023b3c7f30ecd346e23886269a33016468bc231015d345623a83d68ecb00d43b28097811a025a689c05300dd344631d8664815f023c0574d0f848602f2686c01d002e342e0f980849a130b740fb4d0785b20daa682c84110491ede41c87b69a0721243c34d01804a007429b83a299ff01640574ced86a219ec6764cfd90721cfa67dc8390ea933e63ab883b0e8133de40987f30e751d960dc873710521d9267ac5050b4d33ce24186350d311fe63fd87f899e30cac1724cef8822112a676c4c50dde1b42675c1c7056d33a620280c099cf0f741c84ce58bca338e0e5854899c3071c2a14cdf8232115266ec1f103d60ada66dc32b065a29aa66cc4f10a5d) (q (ReplayFast.packedGroup 6 0xe8c1fd8dc889cb13942504f3d87f635722cbc3790b2d3cee29d82b69e730fec1d14f3788ea068279ac58f0bdd3cce1c187b30f6a1d9c39881b9001601ba798c4ff1e5f1a3c2e2478d84261e32753c3e31d4d1e362c4878d1e013ca60628f289e5b0ccc6a74f2984363ca2795c73100dd207640e8195832a02ea794c243014a02f41e4801d040d3c262398f089e4f11cc2388f0a9e4b169c3c6c8130f193c8e3c888369e4300f428583849e3f01641f980ac9e3b1e4c1724ee1875e3b822cbc3fd0b2d3c6e11880b0904b0ffc02f83a3104a0e82781c03f1e05345e1fc8d169e330b0432b4f178a860e9a78ac6871e270d2c3674ea180763a82788c7c10d2d3c3e0648f0d8452029223bc47908ee3c2e289851b0c4d3c262cf83d69c4f389c0414f07843602a2782c04707ba3c0e064821b01493c0628581f49dff0eac6e94ef780b6031c40e81e91ded3bf61ef85c09df702e40c8c18f032207a477cc2b71def04c471a41f58b12169a078c05b01e107b60f681f49deb11a46914ef387ea1e2a40ec0bb103a02f2687c195032e0ada40ec34d103903c60638d0e80130024078417182e203740ad4ef181be107e227841e9ddf1cdc72a46198f3a1862031c06100c60ada72cc3f11cb138f60c88e3c9da73b4c1eb4d8d8822112c2148d8d0fb13af61bc8ebc9ddb01a415b4d158b1e3452689c1e11a253bae026806c9daf3b5c04a483987fa20e226ec4dd09153ba61f18223015136866d08e609dcf14ec1d24ee58422025a771c1a709f90b5632082d49dc30f6c28b8e529dab3b5467f423f847e081a76fc3f7030a02c276ec0ff0c9a040276dc0370422141c76cc0971daf36841c14ed58e821cd404b4ed38b263b462c886269d830f7c7604ecf8c0a3b3635385c29d970e6c11685290bd93b2671d86270b260f5a763c25304193b1627f83829d870ddc1ed83d69d8317042e286a70c1d347e1f88d1e9aeb35d42f64ebf843a17026edc58f07fa17d46ed42d585aa199275ec58f1c9d04261cd8d9f19fd040e084801502053aee10881db1d7337fc71c8df49d6f165410e82069d6b002c3b24eb3805607847478e511be916c61ed85130a360e2471d84a30b620f5a758c4770c4d3abe1ef85bd1c6f1ab434f8e3b1c6e189a756c1ab07053aae0c18e8382c23a0a754c167084a2082746c7ad0e5e3a346ff4e898b2a08747444ea784460292743c0431d0d3a961ef8ea38d4e16f2750c42507013a7e1a586870da9366628a8d989d3b0f0c1e785c09d37200c3c44e99845a099274bc58f0bf21702738c3f91ce13a562c785f50b813a4e72883809d231cf404a4d1f8a0e347a747c50707053a3601b8e3f03620e0a68fc3830a5a1eac3db839a82a3054423b84791a3e082a745c3db0a36171432283949d130f6c30185170b813a1e1d5805f0105051e06b8163028d3a1667e80ac9d07035c0a34e818d2a16b273fc21b1c8139f629b839e9a2b100468a4e7b871e39e6324851e9cef35741d04e1b81ae118c047814b045a02bc3a087570022396c0d18e1a8297081c10481a305c61c6c3ac814a9ceb39441c1412d8e4a04b26aac3dd1aa939ce10d8d489ce3013468b4e6f82ca0262736c7c3100139ae3cf83a900260e4a0a4c463029139a621886269ccf1e744274e6587520e3a731c017040d398621283848ab718f42ad84f50a3d397e021805f07560212007ccfb08c6003c0a34e5d99f6118c0a5800f801e1e2a72dc46301ae052a72cc52d0735395e3ce82e49cab00ac04a4e1f87b2012421a83949bbf0ff46edc5370bd9375602680ac9b5f08546ff4da387fa0e826a0c04d015d34be1e7820690930ffc0328dda90830ffc03280c0907f08c467f47fb830a1fec00480ac9077162411885d4907314dc1d1483180ca1e7a0f4c1e903de0ada414c3ff00ca02ea413c3d91ca5208e202882290130dbc404482580b634ba410c08d1b45205e1f3808a90170f9c205471d86de1c723fec0411ba91fee0488dae8ea305843a847ef8c9a35021c0c36f07010e161b7838487070dbc1c1414d812205320a2c0910289052e048814a829302440a4439b86e20e6a0a3c091028d02c604780b0815b023c056439986e20e6204ac08d0129026604680988137023404d47a9880a387a3cfc3fd1bbd1e763d4879c8ed71ea43b547538f521d4a3a4c8310e911c863cf87208e8f1e7c3a343c190760f02008c83b00211d8e41d87628fbf1fec3ef47d58ff61f523adc7fb0eb51f8e41087fc8f87210441240d9908203623e0c841107d1e5642087948edb21243b6475d90921d7238dc8290e351eee41487ba8f1720e43c5471790721c5a3dfc839102d1e3e41c87ee8c33209c30c458d90161632233c7e308cd0f063e083c08f1b1f0c1e0478b8f7e0f02154c78f05511e263c682a88e931e2c15447198f120aa206cc74901b1004638c80108e431c84008471b8e36004238bc717002133fe1f9808f19fd394e02183909b771c1c6dd4dc9883a37226c9c2df1b2535ee2ad8d7a874f0de41d3439f86f20e7a20fc37b083d0e3e1bb838e874b0de41d243a186f20e8227ec37d09f90e361bb838c872b0ddc1ca439386ee0e4a1c8c377072134061fe8d0084ab101412a4dd386ee374a6a1c5731a85339e1bb8ce6903701941ff8d0e8fe3206c3f84e518f5a1cb2727c3fd07ad38ee2368e3a9c9b) (ReplayFast.packedGroup 6 0x42061658656a0ff043c094449b89360c7283ec637053535163d3835a9a2315e46a246ff8dfe0b6c688507b893613ba83cc631203541de31d8660a0eb19cc1735073869e1b4a838c6dd20df19b4360506d8cb241ae34c87c110591d161fc87449b0b18ac6c24eef8cee1b0238dc2d11ad9015e38d8eee80ab015402b87489d970fcc7655069981205946235067981205845ec50658c0a1aa42e1436186c21c3a831cb91030a3122713c6b30b85367e1bc837b200d21b64368026823f0d340418085023e389c09881c5056d34f631f8d3c8feb367c72c47478e8e1fd23a7c2530e9d418626c84d49edb3db4405505f84ca0b0c133505d843e3fc2772c0351dc9416e1f6804d03c637d282cc46f1e1d415e35886269be711bc0bb8df284d7076c108826aa0ab0bb40aa4f9f82de3e7a829c82d0cb5414673882310ee93fee1fb8ffa9c270de470947758eea0992821c719081d40f602990431015174603287cd207a1fcc1df85d08e8b1d14057504f80be0212826c80f091d412e2b6813a9cc7086c73147458e8a1fcc2ea5049803a149c1d14d13805e344a823c2050042056a822c3ed009a102c821c71900dd37d620587191be9410640587191c7d40fe0b78072a07b0ffc3e687c50fe61e3c25c84b50306111c06083a7045a14a42eb503b89b60fa42064ca387d60fa46514f5f878e3d7a81cc043072540de1f58ea11b8e3d9281ac3350f2140ce0e084f10a6140c61f5840ca05f0bb4104439987e60e62816c58f07be3ddc6fc83d69fc721343604f299f9a3f8a765c05919fa1edc76580ae9cc703141218e63014a004c00b8d2f0179398e12183c30792398c794502b87c608ac0534e6d80e2169a2c5c0310701140e1d78e5289a713c4281858b1cda33621ccc7b719fa01641cc80ad088e134a814c04d1d6516be1ef83d50b5e128a813c0530735409610a80969bf708546fd4e91824211523f6c48f1d221fb2811c645087d40861b18290a03f1aa42df4a43857e290a80ec11119dd1af633686bca0370b0432c4ee780d23b9a776c0671dd940661ee838e826700cc04a8dbf101501e603c82dd0265405e41b865a9fd701ec09a4d03809a0fb4399873719fa1cbc05780ad00de3fac0868339037e0b246815015808e0e52809c021002e0412808c7cb0811403e6e080949c9f0de4727500d8e6a1f1c207500b89e23412804c06507fe0e8273ec3fd1cf9401e08c8456a00b0e841fd84eca007060c674500186563c8a7ffc3f307313ff61f684089ff706146ea4ff987b20e327fbc17d02053fd624b86450d693fce26283510da52ebe5d785070a162f2a5d7cbaf0a0a2eb27f8c3e102fe02a279cc4571e72115207cc2cd021a1d22079c0f901e6009a1dbc07f0af60eda742c04d1d0a01ba7f7c0311cea3faa7eac0fb1fa93fb610f8326822f087c0544113822e044c0134feb806201b27f4c037012d3f9e1f680ae8e7f013439f80ae9fcb1f1420647fb99f633f41fb87fa9fc7140c1c14fe18bee3dea78ec673066a3c744154fdf83ba076c55f4fdd8a1e38ea76bc0371dad3f6e0d38e3a9fb314f41d34fd78236009a7eac64d05413f4e2548cee9fa30fb40584fcf87da102a7e6cdc708153e96205803b1f493c663188f189f9700dc6d583809f9300bc7e3c04d00dd3f161ea83c70152005c1054fc380ce0e8a7e0c04d1efd3efe2c483eb0f1537be3628dee8977060c22384ba9f7b08542d444d38306134a695c1671f5234ac2464fbb88c6123a7dcc45f07d20f027dbc0590735047e08f81150105358e01f8d629f6b1ae425c439980b20e627d9c043075620920a3c463028d3ec63d8848c853b04c414e80fe9f5f0f241e382ed1f5b056c7d5c02104153ea6019816701293e9e02983989f4b371c1c04fa382ca00dc04a4fa18106021408a81e89f3f0374787c2ed02b5358e1f18f0e8e9f101471045c78da61b34155861b0cc916fe2df83c90b8d184e08782bf02521d343a78d630efe112c309829a8cfb19f433f83d69f3b02d40d04f9b86761afa7ccc54d19b13e5e60f80c7159d3e561d6805f10713e4e1bb83d907ad35666a18d59072533de01a850519ed3e4633d86ef0d693e3e318865a9f1b01941ff80bc9f1719b435f4f89985e3e1e34a8c349ac31bb41a785e11ac13e1636e8e6986620d6a159c61b0c3e12fc22a82b30da12a4e2ed86d295230cbc1ad4a8f9cd21962521c0ed025129065478a431482153451f4a8f9522154c2a88a8e95232a4c2a78a909f070cbc6c2c6e7058e19646c2835a9f030ef43e4840a9eff0fb42058f7d9ea602ba7bdc58f0b853de633d86d09eef11a420083d69eeb00d47b9c217012d3dc62fc84050bd93dbe1f5840a9edb3d4c67f4f6b80a63da672c8f679aea202a36ac3510da93d9627084069ec7161c34785c29ec311fc2d24f5f87aa1702734cd8506b105ee022817b015110e621c8e689ebb11bc0ad4e859d0a1caa768c5c70b8219f47684f5b8a2e3a527acc7c708113d5e2c98591086610b43134f559026169a7a7c3ed1e9e10227a9c7470f9d3d463c587c49e9f1f1467e8dd49e9b00bc7a5cd1310161c6639887ce81b3004406c87189aeb1eec3e442558b1e17e4126840504aa35d42e04f499b7e02527a3c02b19ef169c67b80969e8b202c7a1cdbf012d3d0601980968eeb33f43ba4f3f86f213dc27a8027074a))) (q (ReplayFast.packedGroup 6 0x45928b4cf9f07aa40ba8b3c24310811b0642386c0a2cb0d9c148429586ce0a528b1c7b71f4d458610b8e4ca2bf137c2034d358a6e39f47e185e919c234d28aec6950b513d5639d85891ea90e9602f83a48b3b14d42ce515b89c2450a8acc5890b493ebe7d78f6ea2af005c0835155806e3d8276cc4ff1db13d861f68f428b0716248188f611f7d092e30383fd0a6e160c7e1824b19b9160e3038582a09f43bc0ae4839875a413a363cfc1045a0a440e890448b070ff429b88390b063f0c034865f056e092e12586c70bd534b61fe85371a59454e03283a09c5f083470c8e2ea2a3058404a4e4d87d63d0a71cc1db1c723b92355c3c3079a100c72686ab0945453e0ed822d1a65352e23a8d4aa1e3141c66546ab8d5613b2710c0d31091036e06d90f081cb039403643ef87de38828a6ce3d1081452e32185248ba70fac2e951498f6e409a8a3c2cf056d45162b2860a8b0b13fc2c245e58bc217942bf4e9983b63a647c651439d421ec4231842502c612328a0c45709ad44fe270840e9acb373c6b2901aa27b07140fb4811870620442d5513b8b120fc43c551398b120fc41e051378fbe112a89ac3450da544ce8968c1ea26308b42f5512f8f5e1f24405512d9f023132895c425188d44a61dc83a2a1e303740ce47a9880a094c3d490f1018104e66e4810702020b4c09c50038096400a88fc091223d449e26d8ad289cb11a427245a98b1216a2072c0e50e2d20ce4018832a24b1f0c4008dcea2471ffc415865aa2431adc2f9511f88c63efa79dc03d0a163cea722c03d0a16084c7224e4380763ca26fec17f1c8509962058dfd04c944760bc80a0a237016c7194dc79b8e432a682c6711a0944461f39111081544660b7815a824b04bc06d8124a22f02f41e583cf0806009c10680b902a7046c0a9511580760e0a889c7ad1a4d44466e38d269f03349c01e850b04261ebc7c08e449e771624722411f875a047a3fec3ad0ffa3cec1d150f988160fa45ae50e19b92009a12bc257032e33a23c6c36f0f19418600b8e029f5f3efc3e248198b121f1c40c90310baa1adc8304e11843e0bb40b98faf1f8a3844054415982ea11bc0ac4e21812243e2703c47521c1047e1ff811f1671054e1a481530339047e02d80c3007e381c08f8e209ee3163c7b8417188de05c2886c249017e0d0c14a47518ea24434887c167181544363a88bce832b01840ca510b88c605942474d4b8326352c674510986f20ed44335107878e0f542e145af87be16fc2d785c49f6310947d88ea0a20b105421d47559d421d540a34b0b89b613845854af587ce0fa457a5103844e3bf2880c0371e873d0c2054adb95b613845684ebf8b2a3afa621c3eb07ce310a7ebc4db09c2318203bc077018e3e3412483ff1c6a3bda03bc0c71f1a092441483ff00b607bc7eb807707460e840908cea9faf07bc0f980c71f1a0924123882907fe0de43c2805b104a436c1d385271fad43fe1d88084a1fb089c7134ec987be3b22864c3c3219143ee3028403049a163c70b50f988ca1e2a40ec40300b6031c40e50f78b2a090c10450f5891e0eec20450f38b2a090c81750f183061adc25c50ef88f23ac2876c73521c943ae1c090e99b8e103a7d5c5951f55439e1e383d50b8943963e3903aa1c7100c06050e181ba057286fc61b0c42148a86ec7c92075436e09082b6a1b31aa47bc4f718a6e3dc286bc7170e5505160b081449c8f0fd47234fd780b607a403b8fd6a1ab190c2914e35825e38d285fc037217e202a869c38321a3371c81d50b98a0e42e2867c115026d05461ea81509cbb024472e400f8122003a226c63108993e0e3158f8299ef085c67b50cd87d63d9268fc03d1a3d0a76020829c9ee309347b84f9d869a3e72865c03d1d1d41c60178e8e9d530dbc7544e618076398268cc2211a3140ce19890709f6f0fcc7db4eef866e3bba80cc54f20653f661fe8fd89f1f0b047c74e5b82c6396a6e7c54f1b9d3916722838282f70f840bd5015808e4062771c3dd202916762ce8ee29fab0b4c7ea4da5823236926c9c63d1b2543261e785c2a18f0e0c862cdc71f9d430e26c84a0829b33e40a650c1a17e102a713c3df1c4d42fe6e38382a17b0fec1bc8ef4a1770d0412c50b9870642de6e38f6ea16b16542e144b788be12da2e9c5890ba53eae1768fab02a942ce3c784b8a0ab060c82a50b18c961472720c20f1c8142be7e683809b0f09148174ce19b0e17a22afc4f50abe338282ac0dd20a9368601b8da11f5137360238dcca15b0eac72950ab88da3c2a813c3e7204d3c061098f00840b08641748241040934662ca82e904111fd602c83f30fea3462854c2311a65429e1708664a14b14b44044d0b80860ebc68550a389fe3a5a850c025040d427e01f821b0192028271cce3900013bf62ca8efc9c2b0dec70a509d818a37da736ce6d1015426e01781db2079426631f86608373002c0dc4d2d8b3617f469650978bda17ac1a88599212b13143684e4980923922808c48d07d234a480850938b2a081a848c04307560e3a847c1e1211b00bc822508b83b64112844c20f040d406e75081289e570fdc0564ef39e561ed2733c45f1de51e1602d80c71bed1136087901b0f0a11321c3c495070e10f22f8c3370cee0b9473386be8bd717c41e785eaa10f046409b45e38bc6179c1eb50858ce61a62841c62d0aa6) (q (ReplayFast.packedGroup 6 0xe0c0c184ff1d2603020cac6b302fa089c1ef860322f243f488390c90a1e14541e984a3085e3b220c8c1931c0d051606e911881e301dc57440c78d2a456205cc46f02ee411a041c2ed00fd01de3c28c4f1cc601da03fc21d21ed01de03f808300ee30ea041c07f0172020c62440b9818e100c0ca881d05563bda041c1910106031c02d8d0b07e201fc0208785094a03c412191170172149c0c18c4b0a5a302423281e909d2311c26d903b028a29b43e285cd216507a621a86aa8323020c02d837700fe010406e802700b6031c12181a51df5020e04190a4828b0dc40a29030810701fc02d80c7048602e40209117034a064407883cf01060d24104820f07e242e20c8c0c7032105161f787c48107031c02d8083017a100c05c804100ee3e840ce83b103e638d2041c04100ee016c06382470492206c0f981e90762020a03fce631672151c107803500fe016c063824301723e344de8017034a0a3c0f78e3d1ede45c47a4407f9e6e151c0fa90570486031c02d80bd08060f3c05c852d072e083c03f87851a32010c0fd8c4d189208240a28e9f18a213b426f86b9152934661d88d1918693cde82b8c4a8a8f431c59c41fb83f6151c04082ad219d3b3e1e783c31d9d07d60fa821716710a3e0408f37051d07d682b805b018e43542828243017a0f9420181f510261f3485c90f8a1ab031c02d8243017a0f9485c8b5ea18f0fac85cc0351e8523d647581b311e9429603f8b4ea0af031c02d8d0b00fe30b2809c03500722c9277cc07103e93b16112911c80ff398c03f4d2f807a42e2686d0b71a4d01fe03f8b389883090c75b4c1186fa0f141e985c321aa1702603c4db16792dbe1f583e916dd206e71a8ef88eb3164c367475582420e9a14ad12b17b105161138605052904be39b8ec50b7901fe097837f00b6031c3c280f10486206c1e183cf080602e4686820f137a008400b81a720ae07440f9807f028a404c121820f04121c7401b8c070eaa141c3ac4c07841e318c3aacd2f0b890516063805b048603c41e784030172343410789bd002e415c0e8881b0f0a1d54121820f04120b8c0c18c41006e141c86587ab19f6301c0a28be3214a2f5a603cc07214a3042620c20f205d051606b81448eb331a48528c408eab031c02d824301e20f3c20180b91a1a083c4de8017034a415c0f981ef218e060c01b8bdf18b645ec23287551d0631545c08ec50eb1415e10782090692020408a902f0339404e291864b0c92404a697c301060e03fa686c0f107ca44024dec0f1048634ba097c2431379020e0978082937b415c0638d0d0e3a0dfc09d90f1137945ee71e8c0c9a1b090c0638d0ca0af016c06380b9043a43dc849834920ad346611390931a32415e00b8fa08d471a8c82b4d0d80b6343405e83cf21e945c6603816117ad43d610c82069e6f045416c813697f73cdc0ad4ac1a18a432a081c10321ea2b045fd8ea919752b068b8917b006e3d847e7820f0f8e1cd404a815f158145ee87a8bbca2e3431c87ac10321ea2f647548c46a2af0f9c20450f58e7e208286bc38303623f1a746c7c70f921cd4746504785da411a585c60321ad040e87a810322a92c1e5858b0309be2c1a768c2270b7e1abc76850f5977a040c01b80970e6a1f1c87a880b176543d601b80970e6a1f1c6968f6f1781407e113901e97930fac5e450e984fe09d41034d039bfe00dc68150d789fe3afa863c71d1995415662b8165181d2b0601b905509fe431a517c301020d06b61d683a082072b040d68103189509061208d1893d311d47cf410383e6083c410860313d23b5c27f85bf145e0c4c0818296945f3b5c0f98603020606c44cf49e9841e2084301859521fa311c0af83ed006e059486b8a2f045a27a286bc74119fa1eb43e28381090a3ff2517c0b103063eac60449e9a2d241a2410c71d1899040e107836f1dae208427f81b5036210842df859502060c641838a2f041601ec8094103820601ec4f44ac195822ef2861d0e907052b06107871d15821c7401b8ed7012a13fc39c87351a521f1c5df860322f216fc5c9868f0d5243d474ec4e117392b061078bbf0c062b023b6c1290e9a1db411c41ad806e06b45de90c715aa06c474e50558d660f7c5c085af07aa108486190ea9d3b00dc8224b818d660f7c2e241ad835a2e0401b90c697033a74301820f1dae2b062ca90fd22f62e4c7af910702ca143c28a86a11d622e0239fc6030b2a43f20d6d157035a00dc8b841ada2ae083c27f905522f2180c7af85bf02be3e7c0d681b107da1cfc5608ad08e7f00dc39f505582be1c7401b836f011a06b40d88ad707da435c7429055181d455e8ab8e9d155213fc301820f0b7e1aa434791791ebe3e7c5c08b93173a395427087391a52442a8abc4ff1d3a083c301917922f93a7638e8bbe9d27180c74e473f809a1cfc03784211d251cfe08181270b2a00dc1b7808d009a3bac39f872d045a0044104820701aa0c048ab517d9ebe45ee7cf917c820716540818301041600848bd517d977205945c24fb587f211940c28fb4a1af0134742806f027e435a8bdc017020145e63018efc8b5f1acc2d751318a5244c2355c17d0d5545961169164a2ef126421e51758e6a45ce3e38fcea2e33d247e7505982ee41628b7ccdd052536360878d8ca2db1b14706c2451c1945ae1f68f289d8b1ebc76251658c0e) (ReplayFast.packedGroup 6 0x1f2478f8fff095610228bdcd730bd545e61228e2c9eab1a0c3664d2b884a34aa6a6c1c504b108de6a682369a43101469040999eaa02628b8d063181145be6b98351033606846fc811b02b53c463188f1919073c444164b058b2a0822570cae11906076c5824ae183ba07845704c9b8a16141464d516d8a0a3252312c6250c4211ea8b1c6250c3a10ea22cc115073b13140ce41239b92009c1ce812308b145860bc8fcca2b3088c0bd5153830a3a12769c3771e4e3b4a8a8cf271ebd1b260bc86c8a27b3c7c7a991569c270fec709513b8b1e1004761512f87b64242895c0491e160e42892c0491819130e3c984c2a23b35d47e74ef99df240c2717c3d51d951cb67e3872d0f5a41c21afc3351acd0d761af82a306b90bce1798e2ea23318c40cf8f18a22f017c1d580431d0e02146ae855f074936a60218da8a17f088c0688d48a03f034c7c64e6d87b639b27d5c0430756017c0434c1186ee304241dc2211f550fe61fc883a9e570b6c79544c3866e130a7b0c3e31ec13bc62388ef0824b181480f405d80ba04926c3c59b1b0d3e7608a8f9c9c37048485f450982c6386a0a5c0910295134e28484d294ab024452a45d187ea1742886c0590d8a1004084c5ef0bd208b42948108a20f12ac8b147fd80be1ff2881c371227537be2008deea1f308742ca83df1d9943de01b8f449cef42b481c83c31ced371e6e3840a9c1f00bc70749bd8a1e26f2879c2230b8943c60238c0ca1cb1d7c0c550e3818a44ca7e4c1db1f913bae20587191dd5092e1d4824a80c337dc030824d0bfa44348b750e18f8e11fc81842559bee019412a50d780621cbc3d790d6a1ab13fc68e50cf8f3e004c606451f8c4a147a864c5e919c237e2249c15f09253ef62c48fbca18f08c46f44fc38c4a187421f4f1b87f23c6a6adcfc31ab542fe2608d5a9b0f08646c350b385aa03fa855c30f214b0be410550578bc20d3c3675047842e325a814c50b21e140461a682589d07325c1098b468eeb1dd40574e7984ea44f267cc185028e33e478f46c9843e373223cc4790d9136a685683ab00be3cfc73c403380663a0c6d491508f97136c22f901081cb1f2c81d402d805a0392809d10709410f3e2c983cf00be42447368fe1882a0e827eec22b1fe13f360228ee89f470fec7d0c05f0746157c0424f73880245b27b3c2e31cb53d8611586a91fc139e68568e7921213d260b28e548d2f211434b4f3b80b6438a27dc1c909f6151279bc07702053cae383856b0cc53c3616d863d0e12199277dc4f122493bde26f8cb89993137c26d8cc0997333242708cb89d8b094c6ed4ead8f8e1cd47724e6d9e1642b271fc37707b23dda33bc0bd069a02ea261c67705c912f626184bd07ad10761ef86a71fc104760b2809481c3107408e80e09c7b01347954e358c7e1992704c0351ec1381e7b390269ba700d410b8cf7077a3d0a6dec06507fe0e8a68fcf6f1ea639c268cc1db1a65342e2c783df1eed303e03b9132981b0f6c28b83a9072102fe2028ce91c1202fa605c3db0a2e16f2602c02b1e852f3e1128dcc965b0f847814a95a052040a0fac3db075207d2536c3df1d79295e12684050b1e17e42f64a2f8066403a4dec5151d91207610b8f551ee9206e03283ff06f2454c82490e08b6316c48184713800e00347df46c981ba0bc488c44f98d3a1c54389865f0d920ada217c82904f621021f8c02b1ee506560f0800082fb13e42a140df8c96189a02bce6300ee2b3c02b819501be206c1478f6b041e05f4631842f18aa43cc1f88c0c9037037c7b58b3e81bf065402b8b39051e083c06f817d04863a248b49055102d037e107824301bd1e162d488130f9a202a0cac19503d33dac625419580ae1e140ca881b041e2074121916903d230bc60283f182ca205a0f4c20f048645a401583f1137a180c03f8c410042005c7e681e8937b315c60790551f463b5c39b81b10e5e38fa40ec81b041e2d0459a8603006201fc6208021002e44bc0f4481b87e20dc41478b41166a2cec30182270062090c879807f18822cb401080170122118c0f487ab0f6e1e2c81385cb14ad06563c280571036065461a90b7051e00ac1c181b12079206e0ca8b408f0b1e1410b8d0d16691e161478f3b16691aae88f87c48b9b3dbc2d8c7c70e6a3dd2233c79108cd151e28390be8a5b14547ee44358b1239b20bec02b22c1037e024817d1ba610d470f83d90ada144428c85751c760a44251830d0d46037c083442f87b60ddc0be86b31ba610d470f85b1079a128a1a4cd0d16c107ee0228ec483473ee487240579cc6015a0a4c193018103c6347849280af2ce40788077159e1c7401e80531a3e0524626805718950526029808d007a0dc46de8fcb012e1ccc39b872f0f5e2f6475680e480af083c3018057048601fc620859521e60b8c00e90fd179e1d445ed81491ca9015e02983711d52015c88184ff217d015e107808d188243cc0d18c0b0ea2015a078c0f1069207ea02bc0d700ad0fbe23590aa86930fbc59c82171ed60d221f7c28f16710d266258e8918990a3e0178e4c84931654761424788063bd20fdc077159d07d628b838c81e307d40788b4f17aa07ec6178167102d07ee7b5873f186507d68098b35186a085c7a241ef87c63c320f4c38303d213fc18385be83d30e0c1c084ff084228bc2df41498e661cdc67d87af0292)))) (q (q (ReplayFast.packedGroup 6 0x285a094c10d141a28b453d862b025229dc2a88753202d04a6487812901c603a45388a6f070e12f427649ff93ee271c50089e313ce07042a886310cb620ac0d991a313fe27cc2da89f98bc21832096c6830d0a19ac3108311061e0bdc14683450df20c241b582ad05ae47dc50a89c9025a28024e4ca1b139227e44ee4a15851a0d1437c82f70d061884342836b055a47dc16b8a1514762a0250dccc9143629ec0868a0d8c623652096c66b0ca20c4418782f7051a1be41848a0d147627e44fb8a05138e279c31886e5021a15446408657106a076c09649f993f227344e989e10aa218c4372848720d6195a4fcc10d13f229ec664c6e5090e41b251dc30f05ee0c2453a89fd146a27640738551021a360a506d1a9142127e607391bb1b061b942a88a3a93df27bc50681b313f127960e081c313c927ae47388dd13d633228fbc5db152615241bc83fb23eb0f5c2dc860c9b073e3c6c18128a353284c50c89e31392067e2a8819ea25700f4857419f8c62039c0cf8f8e9d033c8c7c74e258ada0ec26bacf091c4932761ed912a95331a542708a989937163c2fa85e894bb326c64e4a5994b229723f8c4e123523a021cdc24521e9039626d845f07d2093420280e50972060c060804b073635d481d40e58fe203928f9c3df1c2a38ec69051f1a3ce34826fdc3ed1b852a666fd8dc0952f2a5c54c86e715153cfe1ec9091085a10cc856805f0756010c2368f3f0c4d47be2ed8710a04b08547a14dc19b8240928f6c5f51ef50e162108384a3d73ab420651e999fa16243c5800d1a2d443e2ca82211c4d0fbe1f790e694cb08c468c438d87b211ac2368e4b071a10cc1e683d51c7614d427e801d074505860b08c0894c717e47bd4a6182c2443a52dc0ef053529665308a5b0db22962530c6e10dba298252eca6514ba1b9c53151e788d60f344de513b9e4e44ea8f2d0a50151478e1a0820ca3c347742e142ff85fe082a88cc2c12231477e322843aa3bb1a843578e1489bb117c34a84dc9e6700c479951db834a093c84945af82fe16ba5e7c173179d476627f90c29db300dc3598e270b7a083c76c4e9189923a428ebc3a9085a3fe23b0c7610f3547561a181a09b0b0cb46c24f638fce0f047b1848ea3a708a46eb51d187ba36a2717c4010f5638bc1cc4dc5842237128e7c4b9045a1adc2f751cd87b236a27bcc0431ef1472e109905183b641428e4c2111e85471e018908aa38b05b47e6517d9ea6202a86bc59507c60f5a37ac6f50d9d1d0e3398db287331eac3d783990f9213648ab414585da082c0d381448baf013486b87431fcd0fde1fb82310d72175a33bc677033939d60188e751f8d01a6034853f0745380670084069d9b088c849481588fe3ef2406c6011d991efe1f1822322f90156118880d102a204c02a87bf0ef61f341fc82670dc640c2089c113026d470e8228f7f081627b40ea81df0f8a33f40568771867204343b84061880a01828e0c58f0bf243f2769c3db00920e547788ed2a37f2e741258b96a37b0ee48044e178b1e13a427784010bee385a8ddc0e70252360c83c4429890e03bc214506d859a18ac836470985b61c2471a475987be342c3ac84bc80eb01d40694f398c5e10443e147d58c7e429a393c10f0255185e20a8f38885318d414d87830e4e1f5442284290c2e1a627aacf551b1e170a8dcc60718a120e60f98838a02708ac0bf86b3202540ae0bf902a870b13fc1c251b7892e10ea8dac06507fe44a282fc3ff00ca40242b183a69fc703146a44f4789fe3d1a3b5c6d9128d19d63b58837210102c667e87c51edd01561f5880d0f7e20543bd8cfd04620fe468b80b104ce417c19887130962015433a8fe2a367121c34c51b190fa1b8443c51af87da30128d6c43f1dc546ae1168cfd1fcd46a6038840ca34f13341a881210da2188c22d45998f3e004c1d48e7d079216641c78391082a392a8d2c031036241128d1c339021a35c2769c51b1da53fbe0268feea34317b4367519b9846136c6104dab86ee0df41e985230a4a18048cd4385806e36ac1c2519f86f60ddc1e284a1088546763468e14a3370ddc1e285c30a4946661a0827706d5465e1a0827906d53bae19982e49d630d143684d7d868a1bd41b54b51948a2cd23a8c7511af92c965978b5102c62c926c5cd8b17a92da601f80a0948f1c2c3084a45985e059c5ea49f181a6303c06749ed87da3baa4f5c9f113da121c24189ea93e3291c527848513e111e6108821316d105160a284791d6127b652289eca32b00fc6eb4075819e01d40604c1598aa30540b28b3e953f2a7c0f08b4a9afb2c9c6be8b5aa3270f141e985c4872b0f6c1ca51918e160daa6d9c3351b65463e4178658895b12b419e906e8fef1fdc271518d914a009a507c62f0c6a283a8c5c3e30b7929165228489149d33263728cc09973332465c518980ee2c7479b8baca30f015c5664b379686015c59b518587860e8a8c1c3a507420ff42935181894613ba8a3c345228d05560aa8198a22f445c4c94bfb8db229420aacbfb02a944761e980250419445e2a988e292b71224243895aa023071405a90108edf1e543b74fb381863eca7d1c465006534ae22f84db1a553de67d191169cb3016488e8e589a7333847bc410980b20fcc08446618cc234e431d85bca2ff084c6f3517d807e030c05244ab87da1eac3d78cfd0f6e) (q (ReplayFast.packedGroup 6 0x29662f08206948721ec43c86e710c928de4868a331b2631442a583770b6616d41e98025040e08b412985e11cf20b5c51b8f6d173d28de52c854b03f20ddc00c8a371d4e28ee03e8a3992aa255c36c8958946f08447b68b129467152c486860e945b17644814a2b9406239a4f1c9e310b1286e1be837713bd153e2a783b1129d153e1bb83790a9e0ec446b4a198a9a255250bc993131628562a888e293fb0f4c1e28d6f0cc618f42de490d93fa0f4c012890d21d22852500ca01131d285611383d3078a47742e2837706fa148c325837907622842509c8fb11ee15444664a1191de235c502c1af1225280e46a86e711c928064c686e7127d27fe49a89550dce255a4fec603121927ee140887493ef238c4f9c1b3123927be2708c2e93d726544c986e71281279e4bc89950dca264a4f2c9970dba26523acc3d10eb1278e2a8887893c30f441e58d9f09ad277e31e852293bb0c1c10549db893203dc21e49d98362235a3cec3d30f39275e1e28019014a0c3c05149d390c221bc0d9885893a30f1400c8116939b00c439649c989fe43024e3c3ed125700dc487c507218124361e983c5044e478245ec64d088122be2128fa4915b084487b412f86f20ddc1d8409b806e057c1e983c5041e0c6c097809a8e5b078439648a9808203240b680a0913b043c1668d890cb122161578dac835b017c0d6483388de29b23e9c46906ee10cc2168d748f3b009410547598046055c181815c8ea70bb41108fac816302c441f472787d2457a34bca6117a22fba341d13b07b60e42318c3a91cf9184e315866d236503ae07680ea8bbf0b5c1448db48bb32434373890a8b2f31ec5de807715f512561c486491c4a10ec24a859682e304541a884c5033a35cc0b884ea8b7318bc32d44cf821a0cbc6b8442b88221c9c3e9842a889b18ac372865884e30d04138836a87170afc07386371aed067e0878a4282d71e7434b41698c7a3caa099c469094104b683a81690eb61e6a094c16902c205aa031c063018103ae15f907c817f03bc0748882813f087c04f40b38252226204fc28d0df2027c06787f70bc202fa04fc30f05ee1be41a2828d06d60abc09680b302aa475401184cb1b96027c06740b3825a177c2f085db068a0a3437c836b05ae0ae415780eb1a0e0c4418782f7061202cc0cf86d1099613142668d4b074e0e2c226809f0b72184406989f120c2021c09983af1c06008407f838682670b5c04383af1c06008407f8b4f17da04cc644444d8bc2176c6e584a1004600641bb80ff085222bc44c88a910fe22744f2889f0aa2043c1998e8088531d4411590e31b1630ba1c5c3450df20a3418482f7061e341c1b582af025a067c36884cd0996129416d838b1b96247c44988b312da039c309438b825a02cc1a286f9051a0c2417b830f1a0e0dac157819f0da217846a5809f0b72184406989f120c20b6c16b80870ada0ebc701802101fe27bc1c3d067169d067e2f086850d96067a096c345051a1be41b582db05ae341c188830f05ee0c2489a86cf1fe60e1c25284cb099a186c0118019078a056c07f84a1233e04b448f8893116626644b6896501ce18dc4ad8d8c825b27ac30685b504561d44094c89f036622b2075c6f9068a0a34094836b055a03ac2f080b504b103ae2678129068a0a3437c836b05ae0ae41578d0706220c3c17b830901d61a140969135033f06740ad80211c0504b614683450df204a41b582ad0c421a1434191f7099e0b5c15c8d07061e0bdc18486cb070e234c4958885121e067c45040eb8da21b3c26584c5099a03ac4e98885138e27844e689d91b961b942dc84290366275c4ed8e190c920e2c29240eb894a03ac4fb8a73021e04b2075c5db094a083c2ec8a0513fa22844fd86e51b96184c226809f01d63d145a245d98c62039c14d87830e4a41fc519819f14f9133e1a2828d0df204a41b582db1a0e0c3c17b830914f2277c50180e7099e1b4425284cd0c2629fa267c345051a1be4094836b05720b6c18482f714f20c4454486371a0e277c1878a0301ce0a6c3be87ff125e0b5c51c82ad055e1884342868323ee2a1c1c385c90d96372c6e781a1033a027c2dc8a850166056c0698d81002a021a1c3c6830d0a0a3437c9135099e47d2094c311061e0bdc14683450df20c2409485d9070e29e450c8a0315120afc073907d0efa1d4c31086850d0620cc5358759150e47dc1568db490671be414685e10fef08843064753a0ae1b3c53585db0eb22a1a1c3c28d070d1856073907c8bb30bdc14683450df2341c09489df070f0b6c6da412d859a283453d8a750c561b9424387f70cb104a61a286f9051a341c09686cf0bb2176c82b86d106220c3c17b830906d60ae416b86150ea627fc1c3812911791d4e3a98a2d142629ec5338a7714ea043431581bf067215443728f230cad1d4e3a98a051402278c4fe89e713e627942a886e5234620ac78c47538c62039c14d877d0ea628dc5088a2b0eb3070c8d147538c62039c14d877d033e285c53481bf234518562ed85c913a622144e389e113a227744e681bf0aa20e1c4ec89c90dca185478c84bd906614ba1c3c5d9097a027c05f80ce825b0bdc184812d05820b344e9412d8d061a143108311061e0bdc14683450df20c24096836b055a0b5c8fb89ff070e221427784ed0eb21b2c30643878d0604a45098a11033e) (ReplayFast.packedGroup 6 0x23ce1e2801901460a040544653838e194c187830905ee23cc1b582d91162006401180ff06ee224448e80e717a923ce1e9802523c5194e1e980250ca60dac1a082068ca7006401282cf05b2071c1e983c523ca0f4c1bb80250032008c10582f905da194a0e3c3d3078a009400c81c723ca087c0e34279828230220e3c1c706ee31441e88019004609e4479919705b20b3c4c8830f05ee0c440ad80ff070e22d445986d9116e027c50c499191e6465c16782d901ea071c13c8c51132223ec53488fd0db227e447f4a6986fa0ddc00c837b004629ba479c0f5038e09e41be837700320dec00f83cb004629a4060834306d6341c1678a6b132223ec47988fd14df0c4c351889b01fe2d42479cc510dca1b6447988ff098a13b2535c3d3004a0bdc1064a69838e09e462883d10046299c187830905ee0c440ad80cf1431071e1e9802505b6465c0e38283040d071e16d919707a600940e3836a93230ddc4c84a6787a64282530c5e10419290e45a88b30dca22aa50cc3770032008c43c887b10a61b641c3887d01fe0b646da4a17898a35ca4c8d0471d0509e614183d3004a09e410341c586fa0de40e2497391ce261c486c1b31241240e88b89828a8b0df41bc82ad05ae151450b42fb98a20f4c0128207041646642f082fb05b61daa34bc697164905a61e98025215503d61bb816901ea30ca12ed0ff221103d612e80f506f6240c17b919305de3662481c3d3004a0884105476b8ed6240c4bf86d912f9240e36f86e513391dae4cc899b0db625ea286c2f504150c361bb83790765097612e80f50a1a16dc2d9830d11a509761e983c504ba08842e1465381fe0e1c458425d84ba03d4186850d11f206bc48e425d862203d6110865301ea14344868c5111da097448189410ed647748c989451436250c36c8991128d1dae476894107a60094105876b036224f23b5c37d06f615ac2d98515128625146b5876a91eb0df41bc85dd19c5234e47a81af03622462329c90d12e50b4e49a82d30ae227aa07ac90d01ea25ca2a0ca1905a715b42b589fe81eb47741a9850d03a231441be837700320dec00f82630a82234c32985151ad6076c56580f513d615c4853808681eb145400c801f0ada16d4043831f06460b4c07a82a091a7279446989610ad6194a519ca33133a1b8c4be4a338dd21b744bf4a1993d615c44a94a1583660b5449049fd8dd21bac4cc48f791ee2664375897c93bf0f4c1e2837d06ee277c2de49918bc2183a469c6e111a623fa4b9c37718d914368ee850c92d335ac10548e18af624d22b9c645236d1436286854118a223842b989eb0af627fa4b0c99b0dba2662470c50d0a82314451588e30aee235a469c6e70dc226742db89969173314447b86e70dba3fcc4cd489998a225144a186d90dca251c7f9893a8ae70f4c1e285790ae616f2421c0cd148514362a0850d0fc608841e983c50b8615bc8c947e387a6009417d83110415143628688e30b6e16cc46688df061a06d4468456181020eca286c54102d2243462888e711c617d428688e50db21b9447488dd068a1b3c7f986871172234c6da82cf11a23c747c7450d8a82238c47381690b420f4c1e285610ad623842e288df09e218cc28687e310860b6c18782f71132234c339869b091238d446c493f91c60b5c4a0491b8dca24ea47bc6e70dd225ea334c8930dce221a2a0c16908570ddc64a41c7867e08320b4d1dd02d107162ed854082d305a421581c50a962434628837d06f2071c33485410a8a176c47b891b0aa6261c36c898892370ac41568c511332266c36e836b128523de1e9802506f2152c1be81c5085605a40e386690a8217742da82068cd30ddc1bc898d0aa626047128950838f05a421581c50a96243462881c7131a28044c788e10db20b5c6da8990838f0df41bc854106fa0de40e385db11ca239c36c88e882d3152c1be837902d215141568668911f239c36e88e882d3152c6bc842b038a246c0b485b71b2e23dc0d788e082d3152c0e28c51131e05a44c886dd1aa224fa0b4c1c5131e10ac2a583d3078a223c49f81690b8a027c438488f9af2246c31b8c5106f60de415d86e912e634fc84c888f12c236743c18725033e25a4330c4bf08a510ae2a581c5121a0df41bc898b038e151415682b113fa445c519836b12810716215866114ce29842a5842b0cc2299c50a8529121a260c4c9894105ae286462883d306ee0f2c4ca86d921be07dc4cb82b1038a468250aca151325299e2a589fd05b62502330c42b0a960f4c1e28661085628cc530c54d132528ce1a98c511466152c4f58a19130928ce1a9854b18a219444f58983143316ec6084a138cf63852508c9430a9a24f2329c3d3078a47742a7c2210b8910ae486854b0a9e07e42158653110201f4437854d10f1278e1e983cb0bbe0b5c8cb85f2910328644a746539a22153e215854b06ee0de42a7442b8a9628cc50d89e30b6a14a4519854b1436284c2d9837d06ee148c86f86290c9619242158551035e247a215c54b18a20ddc1bc88e711ca28ac46888d90db21b9432988e911ba28441a286d1097e0ed403d88db00d62204076842a94b315444aa4a3b890622aa51bc37706f201f41da4a339466364c2d985b50a96243462883d306ee00941bc81f9146e31ac52c837706f2074429483d3078a00641e585f3045a34cc5a68a3b0149))) (q (q (ReplayFast.packedGroup 6 0x230c34b4843838e1fac4a18c51128e1b6450c8944898731440e387eb1286251c36c84c31289028e13f815f01ea0f1400c80a91afe028a3f5cc5111c21ac650c84c3118622aa24fc27f02be071c07a8c510032008c24f85d90d62238434083011fea041c45546b198a2071c24f89431282251c36c89450d020c044888a191b220c1449e81b511d917664bd87ea893f071c628837d06f635ac2ec849f11ee250c48d8944893f09fc0af83d1078a0ddc00c802306021914083849f060a02a45a845d986f60df46b5868704fe057c07a83c506ee006401181570bb20c047fa86b1060a041c05486968bb30f4c012868706961b3c1cd8117038e03d4628861113d5045e0e38c5107a6009400f842713d6045c4a189450db21b944a3893b0bb20d2c3438a170d9e415c10390f51c66087c06788648bb309fc0af81c7022e3144213894512861b9449d86d9128e055c07a837713d6325c34a869107a600941c388bf14c222621c3c925028236cc3cd875b0251045e13f815f078a006408b827f02be314421388f711c2055c4fe81c713d60df41bb837b003e236c4cd834b0d0e35ac50b86cf20ae0c9c10c82b31c6617641078843070e28ac1308b9f168e00d46fd438786ee07b402e83869337236c213827f02be071c19048db84fe057c628842711ee23840ab81c713d603d446d829f064627e447088db053e44724b0c3d3004a298214fc37d06f60a7c6b5415787a2008c0ad8a1702ad23864b086e70dc2267246dc15f07a20f141bb837b0d2e22f645e84a2884f109c24bc4c304fe057c0e38c510032008c45581070c8a230c24b88db142625ea46dc93b0dbe284c4a348c384fe057c00c8023020e19141bb837b087522ae50c827f02be0f141bb8019115609fc0af83d100463c3a45dc37702be0f1400c88ab822e1a5a43fc8bb01de230a213c37d06f61a8c21344c386020f4c012887e884f0ddc1bd91df132609fc1e9802509861a04213887f862e082a213c96502be0064011891f020e03bc21344c392ca03d413f815f0032008c35a8d910c8e261448f810701de109c18281b511f5109e1bb8bef02be0f44011815b1b150bfe1be8377216109fe13f84c307a6009417f427f91c221fc26181c701ea31441be837706f6280c27f842711b627ac47b8c970932193c4cd8999123e25842d18d6b11f622ac53981b314560f4c012827e9337109c50184ff11b6130c43f8c5111c223dc24c864f038e0df41bd86e70dc226746b58a6f063d09fe13f8a7b041925fe4bc86eb132525ee4cd897f0dc225ea4cdc6eb0dc6266a213c8db084d245e4cb86e312f1236e50c887e884f280c27f84270fa329c44b944279406109c3e889f2911f06cc48b47d181ea0ddc64b8a030b46130c0d988eb11562182213c9dd140618cc4708c510dd221fc23e84c301ea0ddc64b86911a22237444784990cc2236446d8411084e1f4428087289407238443f81c701ea314450c8a0314fa29a44c18a7f94ba253a53ec37713d628ac53e89870dce261253ec56f0275280e26180f51406260c43788ab11a529761bb83790aee0ec2501c4c3038e03d46288a6913d6280c48f81af11f622ac43c4a0398a203d44708a6909861b9c4908a6f035e23f2470c1c701ea31441be837711c2149409d864305a5238643f81c706fa0dec49e88e10d462512470c0f506ee238464b84c3038e31442d188ed14ba250c36c86e5128e24ec53e8a0311a929f626180f507a6009413f8303115608345398a7b869e17846a64a5d838e03d447084c31406344446a4a0386ee29f464b48e1838e250243fc4c310fe0f4c0e388e106362512470c1c701ea31441bb88e1027624f47c38a5c91c303d40e388e114d224f450188d5036606c453d4a038af22502470cc510d1e071c4f588e1038e314407a83770d1e325c5018a7d05a624f253ec5a3036629ee476831512210bfe18a82fe90ff21fc62880f506ee3e2253ac983123a06cc4eec8e31b4e254a330c37b06f2198243fc3d310fe130c18dc31b004a277243fc87f098631444cc86e1133a071c4f583d3004a29bc53a820694f30df41bb81af036224844c38a778c96149253ac3d3004a415c343820a93f309bc4fc4a73803e0f2c05d80bd0bc23fca455c3d3004a22aa537cc51038e27ac07a83d3004a21ec455c09d050a033c30683031d8d21fe261887f11560c545378a719b4e255a537c92101ea29a44c381b311cd29ae31f843a94d30df41bb8a6a9157130c07a837d06ee29a44558a6b8c7a1492534c3d3004a0bfa455c87f130e23f40da892090ff130c07a83d3004a18ec35a86810636082a261c1c701ea31444518a6914d622cc26186e90dc622d445b863b0cf61ad2261c4c3113e29ac16a88b2898722ac53588b314d2071c45180f506ee00641bd802305320aec537887f01fe29c445a863b08861ad47c888a70d0222dc31c8d9d1142130c3be4a71853229ac4598a69038e228c07a8c5106fa0ddc1bd868f0dba22dc1908c971ad61a5431f8bef01da229a537ca6b116634fc853863d116215e40594a6b94d2071c4518c510dd613bc4554a69838e228c4fd8a1986fa0dec35149fb98a20f441e2837700320dec01188b509461b9c45987d505aa18fc07f84409323264c4cb86d91329194e36f8992838f0f4c0128991040e071c329827710e9264632981c713f5) (ReplayFast.packedGroup 6 0x253c444894b124e254416181c10c6a043c208832b2015063611d818d130508ee628835306fa0dec1bc8d930c7a35ec853823913ca258c4718891131619846b58635058607044b5892d021e0cac6b8877d1b3a24742a08d7882e303d403a8c5102e208ec096825f04de279452e895884df0f4c1e583790cc23fcc09b866b04fe09bc6bd82390bd909fe1e5812f14ba159c84b426f8b92254c46b8949129e252c2ed863508223bec4a8425f9b4e256409b861b1b62254a11dcc510dd2097a0cfc23b033d097e08b8d1104be067e0cf823912e1097e6288117047715dc4a6419f91ba35e4447417181ea01d40cf8d1101ea01d40cf8171047229744ec88df035e0b5448c412d86ee0dec31f812d13f610ea11cc56b1435067e03a8909118a0cb40c689831b2618f447190a7058606fc1308891099e1e820c6c9531b4e238c16a89f282e303d403a8a5d114a03d403a8a5d003e0f2c06088ef02e2219a096c37706f61264535410186fa0de44a88d9b11ad01d662886e706a6007c1e588b313d623840808075125e1a1c82b80c1025a23ec43c8171850a0274067412d87a600948444075820231441a986e707a600941718673025a19a403a82bb123e0c54105407598a205c4171835313d601d40c688fb04de1fda0c6c3d3004a083c1054075918e0cbc1a989eb079628b443c807511f6097c77587950f460d5a0b8c8c7065e23841a989eb079617242ed85e1140228b40e1887900ea23ec12f8eeb0ede08e203ac285013a01d2096c67306a6314437388e10202231c19789eb058a04340968749027b04f42ed85e11402070c516413d837a31444f5837d06f2152450081c3038228b4515834f20e609d42528259015606343b082e4825b31443738101118e0cbc3cb8d668203314447088f706a627ac373837906a222e450b84c5234e2a4c2e485e1125e25b45008a2d19b619cc0e1812d020231441a989eb11ee23842628351152628040e181c7022a04f40d082e7015629cc3cc80790ee628ac130823a825b31443738a17125e22e42f08cdb06f2469c4b6817118a21b9c0e1810191260b1408782dc81eb314437383530032008c0af80f501c60bfc4f588f711c209fc07f8edd02020a7c497832b025a231c1a884c51526067a096c37706f60504096847d087509fe0af8c5105fe23dc470815706a627ac07186e706f2071c4638327065e03ec6d2891f04fe25b415d907d125e04443be877f0d0e35cc6b8875d0f46415c252818d06ae08bc516432781c6057c00c8023020e259414f8489125e0cac0a0812c85ff057c00c802305fe1f5416a810685ff057c00c80232165067e500819f02be314447b88e102ae0d4c4f580e30dce0df41bd847d086e35ac497832b04fe03ec44982c5025a050446388b91c3617844b68a2d021e070c16ec7490f2e35a213fc0e302be0064011891f01fe0aec83e877d0f261d0c46381c786a211620cfcc5111c223dc1a989eb0dce0ddc1bd843b1a8e19341599057123e25b451682bb20fa0cb40e1877d1ae20444463813786a2425207acc5106a60ddc1bc81c7033e03d417f83b113fd03d662886e701ea04dc13f891e826f3144470835313d61b9c1be837706f60de415d907d0efa0c9c33484410c36192482b8985145a0cb40d98a2b1b360b745008137038635c2193cc510dce23dc470837706f61104159896d021e0e2a17fc15f18a21b9c1e883c50946259424489d116520de45f98c5106a627ac05182ff17fe180c4568be885ff1c74051419f838e0b54193819f05fe15c42bb857d070f27dc4c142ff85aa057c17f80f506a6254c2bc856b070e3fb4594419f838e0b540af82ff01ea04bc0cf4327838e0b540af82ff01ea0ddc1bc83270762067e62886e9129a244c4a489591a7e0aec83e866111121e0c4a58725033d0c9e0e382d502be0bfc07a83270912258c2bb8948864f057c17f835301460de45f98327041e43da0e3c1c705aa314447b827f09dd10ae326844284ff057c1e883c506ee0dec45e41c782be3144373835301460f441e2837d06ee0dec1bc81c708fa128c17f89eb11c2247c15d863701ce19a4220861b0c92415c4c28a2d065a06cc5158d9b05ba28040e181371ae21e4441e88050a16141c34d8cd90ce61724789892e826f042c09b41c798a209fc07a842b038d0e1e2448386885702fc52e90a70c7a34441c380ef12250e1e4af89150366236213fc6e706ee247c077843d12c902fe05f891501ce222a0e3c96301de247207ac3770879028e05186b104fe057c1c382ff01ea071c19082ed1175109e48b8940870f03d4051827f02be006401181070faa03fa17fc3d1078a0ddc1bd84a30c7e110208bc9950dd225e207ac2d5014709fc0e380f518a20ddc08b849f0146109c4f58999192e0e1c17f89850b4623ec6bf8878870f057c19040a3884e0e1c62886e70146045c0e3837706f227ac0e28a01085615344c38e2513fd10ae08b842a870f028c011827f02be0f4424f815b022e071c07a8c5106fa0ddc1bc8943092e27ac4a28c97038a18ac34886950dca280449d8387117e22641a891a7098a17242f089390da228b430d81c30a3a24f450884f119b23234650880108921f0a24bc1c7092e250a261c6451425028e011827f02be0f4424f815b022e071c62883770fd6250c4a089470db2251405184c31086)) (q (ReplayFast.packedGroup 6 0x1d6445b8279126504b6051818301d603d4096830f013e0bdc3ac886304f2214a096c0f501d604dc096817114cd04b62ef83770032007c1bc81c6814704dc07580f506ee006400f8379014604b42ef8141038f0a342b0414182ae05c417c911c825b028c09b80eb01ea0634465819f06860dac16b82cf11d2248c0a0812d148e15b40d98988825b063400c812d1dd2033c43e4141832613b2051c0eb01ea063405180190046050444b88cb0686067c1b59133025a0b3c77488b7124603fc0739067164d04b60c680f506d60b5c474830b12460c3c096419f851a21f20a0c13701d603d41bb8019003e0de42ef8141033e05c488e4141851a02041da88550bfa3fca075c0f5031a007c4cb866104be25ac137825b01d6247417a830b125a22c40ab88f302822244166810f04f223147f984c50b9245bc0558df7049a0a1c48488e3037e3cb20a0c3d1078a08ec0e384a3118a41a40a08b3081d704dc1bb8379076603ac448813700f621d2075c25f058204dc075877f105a3e3c2a5812e81d70ddc83e80eb01c6039c4b19177116109be07a818d0252265c1a2807506d60ae416c82cf127e224448e826f035e3e3c47c882d061e1dfc30a88b084df152c2a2425f8252264a0e2c3d3004a05761408206826f254c07a818d07a20dec00f83cb00460de409b82d70512177c138888506d60d0c19f88cb018205748a09170826f03d409b88d710ce0a3404f8db511de0b3c50241719b6a0ab41e9802520ae178434390bb0416027c5394137825228e4628412d835e23fa094c0f5031a0b6c0948a5d12b236d41468866825303d416d818d07a60094332861b132e0d146be839b0de9042e46988df11a206d446640f985ea467207ac0f501f103f60c28c0881f301d407c8c5112861b94276893a81f301d462889430dca24ec07c8911058218dc0c68947094a12fc2628939117e044409489250ce603f4085888713fe04b46778937093213ba096cc5113d601d44a182c101460f441bd87d90fc21f7c3bf9035106a36740968f8f0a0e24dc24a893c8253044403a894318a227ac0c6894706fa0dec3438d6b1e2a415c2e485db145a280419c81c30f120aa440187df1f3233bc49e8649126d042e03a818d128e31444a186e5127612fc49c84c5117e044425280f912220b044f5837701fa276c49b8cef0fae1f643f0854b1e7240d40e2852b140103f6171832101f3063403a894718a20df41bd82d5128618ac372893b01fa04a46b5810b098a03e2085c07506f60df40c68947025235ac49282d5128618ac62886e5127603f470a866b02ae27ac0518137117e22641a881c7033617242f085db033a221c0558a2d1402042c166833303861e442758d4f108a11f412d869b027b1684899413786f60df40c68075128e04a46b582d5128618ac62886e5127603f40c180f8825301d416a89430c563144372893b01fa0f441e2864d230103f603a8c51031a251c1bb837901fa24dc4ff8661127204a430d864b026e24f445f8111076201d44a18c5113d606344a3854b0af628ac165865b0fae20ac25287ff02e21b32094c94313fe198449c89eb1c2a19ac097854b05a615ec2b1893d1456280427882cb1e72414a07ec37706f603f424c842a81f3008c1e8815d00ea22fc492867306ee228c6d981410f2e1e6c3c0875b025211f4244893701f2221c11d8911087a0b04071907c81f30cd40c68075128e31444f5810d027a03e20cfc3d3004a1a1c17b9057040d063603a8c510d6e06343b58991033e1b644a1826f18a21b6412f827f067e247c1b582f704ea23ea13fcc510db2247c33683d307a20094011892f066e097c3ce830f1166056c13f88e505ae465c106427f910a0af414f890b037e09fc1b5834304f2231a13fc2ab05b2224c073907d0efa468c13f8d70853f0af41a088f5232e263416c81c11126039c83e877d0f2635c46d9827f821e231c4b684c1033909d616b81af11c909be0c6807518a2067c36c89430d6e26441e98025059e465c17a820c84bf0a3443c419f80ea25140cf830b18a2063435b876b04be0f441e2918084bf063403a894518a21adc4c8825f051a21ea12fc6b700ea25140cf864d04be0b3c1b5425f87a60f4419f919c84770ddc1bd87ee837b0ac4156828d06d5067e628818d0d6e26441bb8379033e255c2bd83b0833f31440c686b713220ddc1bc89731c4a28e20c6c2d518a206340cf80f51e1a29d20cfc9950db625e20c6c23914fe03d46dd80f51aa215e446b82d5022f06cc48940f580ea250452e893480eb314403a86b70dba23844f28a5d12ad01d61a98c5100ea267407a89eb1332045c4c3818d0a9615340e28a00831b01d44ce8c5101ea0d4c4cc82c7022e261c316818d224605c20c6c075133a314407a88f706a626641638117130e27fc330896f0c5a3fcc464832f02221e1c096cc5113d60df41bc81bd025a15245158a010af6070c3078275145905c64f585c90bc2176c5168a010386336208bc0f518a20d4c08b89fe825b27ac0e081bf140223d4516411781ea31441a989eb06ee0de471240f580ea03d411c899481eb01d44ca8075130e03d42bc8a1511cd03d603a8d790fa101d662886e901ea01d40b8812d1466045c82b861b1b62067a096c17101ea01d4096823b031a297447a89590cc2415c30d866b0d0e429c6d888d71292) (ReplayFast.packedGroup 6 0x79e3718c510dfa255c0f3884f0f4e212c3e0866d19e625247c282c3058a235c44485791a79079e8198271094a12a446083151295040608081e712a6020404f8a1311de190c323894f036a244a0f3c101022e25344ac89530e06314436f86ff12a9071605489f0836706cc040415d84ee05720d9c277036504064ab80a302021be44a941b3838a0202080c95701461b5c08b808107a2006400f83cb12b219b408088d7066613444a581e712a208e44aa870d14b218ac14686551056211c17381b3120a23047ce80b5010e03420f3c33312ae028c0f382398e0e254a0f3c959129a252c25489570cda028c36b89550e1a0b2c47a844d120a20ac19d86c08203255c4ac80a3022e25340e889530e0e040419989550c56028c36b894b0952079c426882f0fb6113432a907905fe0a94440891311123f4c38d80fb1291079e33680a30dae020417381b30d7a241446085c90475045e08b895283670cf4259906e82ab0af446b4117822e235c080825d12aa055436b870b0e021bdc49a895712b20b1c336823905ce079c4824155822e235c12e8955020231440518957036605544a78881126a18b416386e112b233b46b08a1311822414159832f0386252c088878684bb1c14688423981461b5c315918f1099079e198866d01461b5c040837b06f240cc35f84a50b92114c11d894b096623020aac70106fa0de46cd8081051613bc4f186b30c19045e08b895502aa096c0f3823912ae1c0427786b3226508e608b8955129e18b41bd837901461b5c38586f7210624d44ac882b04c219b43ff8847120a40cc47a84a512a2114c27890191296112439441e78366255c051862b0dae1c2c37b893512b20984131866d0662241447788f50b6a254419f855112264204788882b1c8a211c2c486be82ab045c4aa82cb02aa06cc4ab80a30c561b5c38586f7126a25641988a8e8367190c0f34155822e25544a785530c5a0b2c32d88370f4e05544ab80a30dae1c2c37b893512b20cc41ac41558e0204de1be837b0d4613ba08bc70504720b5408b894e810321d40aa81370102219a09bc25d05f5020643a837706f20ec41d9806b0af6152c09b887910d20d5c42c862f01020b4c13087688103020443a8a130c8e35841bb8379076215ec7128901120e06cc4674357826e0d5c8d88c508717191c31341e786fa0ddc0f3434192fe250218dc3d3063504de09b886485f700940118019003e21b417d834118a20d5e040834386fa0dec34e4341826e219404086e3142621f217dc13710ca0204352863b18a21bac43c42db8ca625e216bc63b14250976040837706f615ca0f3c5b30a49055652e8866826f1f8c04040f5868604540aa4081810221d416d8019003e0b5c04282fb0aee21e2040c87505b6006400f82d7010a03d41ab813710f61b5c035825d06ee18ac040834103ce31b463e812f0ada142c4c0435786ee0de42b183b083cf0b2c0e085510cea079a040c87505b6006400f82d7010a03d409b808110b104de1bb83790c020ec2040c3570736194407a83530e220b4c16d887504c2217c47a82d7004a008c00c801f10da21ec0408d9f10d621c404283d1078a0ddc1bd904b10de274c3f78869093a04da1abc65110ca0bec2a5887b01ea21d41ab838b10bd04de2418411197a324409b8e4487370b6c00c801f05ae03d4042887506ee0de438583b10a960d0443280f510f60b2c43a86d70c56195c41b87a70dee39a443e43578dae21e443d862b05b6216416586571056211c43a80250032007c01186f90e1621f4436827110aa0d5c777886303fe217431582cb0cae20b43e081af0c262184185885287171b5c0128019003e008c13088650df21c2c383887d10da21e419d82cb0c561964415884704e241bc42a8357894a12a418a886a869f0ddc1bd864d08750d0616d8858841b3394106433f86fa0ddc53b40df86fa0dec06f4327932625ac448891d064e258a16dc2db10e90cce1e8837b07960de4229845702421352193c0ed11390c561bd83790242116a17fc2cd0cb10b6e16d82fb86f20ddc1d8886685cf173c7cd42e581c61d4216ec67319e10b6e2bd886680eb01d40518944831b028c0c6899c84bb097443a83d3004a43a212ec3770032007c1bc887b014621d4303825c85af0ddc1bc83b310cd0b4e1be8379037e070442f8ce510e10af64a781b111dd0ae62ca8752853f08ac2d742898c72296a141c22720c909fe02f918284eb1b5c77b41bd8e1606f2138c6db095909be16685b884bf0b6c6be423b84e640420e7c3db1eb5071e20d8e9080d30ff403440a38d1e028a0cfc0171d4d05c61f9910c82830ff469a41378b12134a096c3c9079d04a61b8913881eb21ec051c12d18a204a405189e70ed603d41e98025026e0bec78a820a826f314409480a3004a006400f802310f21b94436412d81ea314409480a30ed6279c1e883c50032008c141830f013e0c246da8a430942275c16c82f701fe03ae0ad8750814703d407580a305b213b409682831b6a46441a189e0825b03ac07a80a305b2465c09b8379076e007c01283770762158c0e783b300f613b4712837b200e063443e83451b6a131415b85fd00ba1b3c30d82a111a62162051c0eb01ea0634051812d033e050447f8171067e0bd41b5892305ae06bc4744171831a03d4051812d0f3a05060c1830f05ee))))) (q (q (q (ReplayFast.packedGroup 6 0x24c4163862f05fe043c0e09000804701e400c807501ee007c2b887150e1e01ec330802306fa0dec6b586290dae0ddc1bc812f0765008e03c801901020f4c0128023063e0c8404e89f104da43d2011c07907a60f142e1801904560c8404d8b38803301e403e801f013e0f441e283770032008c0518169094210f403d80fe81470f441e2830b09420d3a03ec07901020ddc1bc801f07660ec403e80a901020a3438581bd0ada2214051818d130e451c48688e68153027c384899300f2027c00f807b06ee0de41d8854b022e063436b83b300d61364054862b0caa20ac4168835108e1dfc39280b301d202fc458889101ce2472074c079013e045c32683d307a203e205fc07907a60f141bb801906f6008c1bc80ff08822fc432491570b7a1f1c8898bfc8167063436b83770616126421e84e901c6129405982a3059a0b0483789d4816741f4491888320de0a9c09540a980f2265204fc35300f203ac1a2809f036602a437d811506d6028c47e82cf127e06bc49040a98216027c07b854b00f2279c0b48105015202cc4b389650c56195441687c1210a0bd449440b3813e01e41e883c5093a041c0598169020a2fe445880e9112102a607b809f021606cc03c83d1078a12744f3810702d202a4059854b17f202fc45388b3141e03d444f40a98a9601e41e983c50032170c05480ef16b632f410a8c78825f01ac193410787a6009400c8023025e04dc0aa850d020d05561e9812f026e009485241378032008c184830f020d04be00f8feb0101042e075808107a600940ae825e813f03dc07580810df2027c051807907a60f1400f857b0ada17140854105820a259c45a848512f904164ad8a3b114d03de097801e81d703dc0408079031a1c2c0758105036627c409b83d3078a009400c91e4826f0274458410b91ce29e447e410580f206341b3808102be03ac4e889f081d703dc03c818d003e01ec38583d307a20f1400c80230b860c24082830f094622c477482f701d503de00f807907a203dc040818d0e1a0a341e9810b1c2a1a3403c808107a60f1417b815513e236ac2e2410b810201e40c683c501ee1c3414683d30032042c325830b061202a42e289f0821701e407b837706f206343868e250c9d03de03c818d06ee0de407b865d076103de03c818d061a1c1c040807d01ee042c1e983d1026e27c48ce8155878a00640ad413787a60f144ef85710b79042e03c808107a60f1414085c314d2042a07bc3d307a2190407c40b38032008c6f8407986360d0c05980f700f231440ff86ff084d02ce8ee8079003e02041e58379026e18ec2bb86fd0166198c3048611055a09ec7184137a3ba03dc03c8081078a00641a18c510bb20c4414681c481ef0df41bd869d026d02ce31d8e1480f302041e280190cf6055c11d820d01660c4c054807913e20a1c08540b3803e03dc16b86ef047619ec10680b302ae02041e98377004a0de40aa864304ba0c7478a8207076601f42f2425d81ee1bbc83d41558cf6055c1be837b1ad6126c7c840f7803e02cc0aa857d010203dc11d837d06f644cc14383410d3a31420aac2d7041a08ec12e80f701660f4c1be802506f205542bf425d86fa0ddc8a540f781ee083611d8081041a1bb4142860d060a2582106c34305ae08ec059867b003e02041e9837d004a0de412e807d060a286435a8643041a15fa11dc01f01020ddc1bc823b00fa0eca12ec30d003d01ee040837706f201ec1d9423b81660f4c1be802506f608ec28a85bb12d108ee33d8157021616dc1c340b381020f4c01280b30dda358410385b71afd02ce011867b02ae007c040837706f20ed403d8019146e0b5c261810500f21a3c481810b041e477460780b30a16349c11d895f111a24643d5852901da1edc5fb8fb716f902ce085820f004600640828081181e300c5e580bf22aa02cc04e8b70847700f4285881112be261446f888d13021624279826f038212f20f3c1731dd1056e17b81e681eb0c3c00c8023020e0f441e284a305ee056c040837722323c64160882b105a1e4c3bf87c104760a2405f84291252259c07a874310fd08ee45088a7116a109484240ef91e223ec475889b01de446211cc0371da907fe16d899683cf0be4054415786fa0dec1c5415599ca081a08bc6fb0146265208ac6fb014602041a28281061e0bdc44288b502ae24c413c839d1191040631582c71906195a07bc3d3004a358410340798c86284a00fc117129a040449a8953003e01e44aa86eb058e314411c86ed12ae0d743d2882f089901e649a807903ce256200fc9530202045c11c801f00f31bcc16b8074803f045c0808953047224d44a689550dd60b1c62886ed12ae113441b87a7003e2a44460401f822e2534080893512a608e44aa86eb18a21bb44ab815504760b1c1bc844d10561e4c41a87f9105a1f04315885107a20f141b680250032007c011807909424634243869909c630f4337867107d23d444054079822a020407b807911ae098c13088ef120a07fc16e89268477255c4a683d1078a08ea0aac955126a25343758c510dda255c1e883c502aa08ee4a4849d0906311a0aac94d12aa24d43758c510dda255c315888905fe20dc3d382c701020df41bd8f831b0a0d6c460890506563774493823b1ad607fc3248154847324d44a689590dc631440f38711129a2564371834318a1) (q (ReplayFast.packedGroup 6 0xbc1f38c651686078440b8e8502be05940c1883b1811056e61d8155031a2cdc40b816501063022084c1091899015e62b8057173245cc0e08735207639547d48c5d20aa27a45f04109835e042209bcc07167504260c686030a9604bc61d81370b92163c084820f028a070c0ad81c50392136c60381031861072659d8103185d071601783e71b863ff40c58b3a82b70f9c20081711d961ccc3e28dff08122cec2708b44828b0f9c52b8529204e1ee43dd87350f9237fc2048b3b180e138487d8b448213163c2e486030a9600bc1f3806b028a032c0e190c5021213fc1c18c2f031640ec2048c3113de0832084c58f0c0600bc02985bf1d263b2c084872b00de074414982970dfe17920a2c60300a609342028a571e6a14a429c90270f721ef43d6873100de0744148814502b616fa0a2c345080a0934378867b0da20d8c03141378a9604bc0c68c3b00d604dc06581c3043a180c01790c5038a13fc28a8383185e2cd48b987351caa3d242ca8c09028a29120e2c02f207a26dc0d889c283872c440818b8c826f04bc0c68c3b02022cdc61b8e8d101504be09b812f189a06ce0238fdc82d3423c625412f826e00bc61d8169025e0f84017818d187608a40d981c314c6163c2fc81cd1015070e1f381c28367063411483e10366298c74b86ad0a4613dc73f41b3987606f411d4169826e05a4626402d805e1f1c3e287c90f5a1cbc1c1838100de06ac016416980320634301822907c200bc61d83e7038a47b474b858f1a161074321869f09fe143c8f981c9081207a40b483831cea1eac0e881b31d96179c758829083d32e5426f8b9c839308a474b84ff0b1e47b430187c7039a1eb41c181fe838b30ec1f381bd1722070e088840a82b713fc0e44111811e00bc02983e706e21f1c3e287c90f5a33f43db872f19fe3c7c8138fa700de070c19c811103be0aa43c887df100a056c2e5878b082612bc225415b986e373c1c1413782b600bc0c68c3b026e07147a58c62838b0f7401782291fc607145318e970b1e17e40f48233039a40ec12e8d130e563b2c2008c4884bb44ec62d4233972e344c89d872f21ba2e520f4c5f90b1e3a5c531802f07ce31545c98d1303c244ec0e6872b1d0a314c8838408838b07a462741c1811e00bc1f383710f8e1f1467e87b719fe3c7c8138fa7207a08cc2e582350222077c1e08e67038904de0ad802f187604dc097cc3518c640a40978382826f056c017818d18760f9c11483e30382298c74b858f0bf2190c29184f514ae04dc0e6840a826f2e5c09b8b8c838330ec0aa81c1047607a40178c650e5a30da11dcb971ed62e6a0e0c18d187604040e0812f18c9062e047802f00a60f9c1b887c70f8a1f2467e87b70e5e33fc78f90271f4e01bc0e183390222077c3a487910ebe201429784f307823ee4231818a841b05c461c41cd8032014c3e287c91d9606cc39783cd0802178c33d806f03a207320ffc0611719056e61d815b031907261c18c2c83830f8c1148101018a30dc0528ea1008a2f8a0adc02f00a6381c405903d0f8e1f143e481d503be1eb4397806d0382056c6268229039d056e2fe85c907ce1edc7d3810f19fa074429481c902b630d411483e314ae47b42c78b8d19fe06cc765822d0cf610040e6c2910de23ac20e4cc2f18ae430411483e3214507061f3880b0f8a1edc7d380530f921cbc036810f19fa1f1c70383710382398c7448b9918ae31a40478cff1e3e172c11a8fb9078207163a4846321c907061f3880b0f8a1edc7d380530f921cbc036810f19fa1f1c3d68e07207a0dc473181c5038207241f186031d7e13fc8608b8d011e33fc2e5823507823ee41548461226d072661a8b99203633fc78f91a30e9907166178c5721820f8c58541c182b630da0dece63031906ce0298cfd0f6e3f9c8989026835f3a240c640639a1e018a0c6cc1f213630ea0b4cc3102bb137c61c415b9aca43020abc2111e89055662c8f6b18a903c6771842107c637342e2815f01e104de865812f9ca2344a095c7192075045e34a84e11c0a103208ac0190b1e10141ef91f11d5d042e02683ed005e470a083c1830326051c6044105a38a3f34604815f1f75018606280608203015c61d40f980ee461c56c40f780320374024802681eb193416882a081df01dc5d440eb9cf6394a074c5911d86458a073d105082a0f6c1c88049087d037e1088fe8817f192471540b3843e3522054c80f0915028e00c8f151a1635ca04fc01903920734013409d83ba2bea04dc08d102a3efa040c1dd161901f68f7871480f70eac804407983b6078464240558b1201542d3407587d61cd440c40239c22302200cc377003230b200fc4db2279006600f8079078a0f4c01180190b7a313200fc50b0046260c00cc37706f2007c1d88079003201d43038601226500963e2880a804703dc011856d003d008e07b837706f6008c324844100fa038c0128079132a006403a86d706ee0de400f8715132601ec33083b30c5622444b5806b113901f607b8079003201d438780258ae2007a011c079003201d407b837d06f6007c2ba85710aba1c54387807b0cc2008c32580df1ad619ac0128993067e168407b8079003e15d42a5801900ea1b5c03e810111a901f6315833f0b4201e407b854b003201d436b8c832101009603c801900ea1b5c4a28967112a239c4cc896f131e) (ReplayFast.packedGroup 6 0x31646868c56804730ec012818d0216008c0488c1a804700940cf818d021601740a2802300b2044410f8b6902f204a2012c10b00ae04140808024820b0414610419f821600fc02e8ea68317062c8888ad683170f8411485f91d2e05ec0aa84ff222a2ad20b6c5950c0627242e0405d80ba032408541559c5e12ac569405d80ba015c0688147807e417209fc2311efd017602b80d100ba30745c58c2106e20f9c02c80250122306c011859b043e1b240e08bd2812302448888c2681230064610803f07c645841158ee90b1e3d845e98173190230242708cf9184610041eb847108e6450c60d8e8b2276189c7e18394804b015c5c58c1d185202446138c29004a3072048c0591ed230941f391611dc22f4c4578c1a80bb015c0688091020201740c68c3b188e3844604821f0d92166c1f6837100b207045ec405d987638440a28c0902aa044410f8c0900b20174094c3ed08163dfc3e3822d0eae38b41718e5b1f022f5202ec21f02f2166c02c83ed08163dfc3e2822d19fa1edc71682071e3e3ffc1748021034a060c223829d00ba0ada088c3ed0b9230d40d8801f1016152c3e28cfd0f6e00f48958f1f19fe3edc7ff90c1203a08bc3ee8cd8820302440808c3b0046044409f8059011e310c2318147043e1b240b6883f1ed21d040948c6282db118c02c8371011e202c3e383c10b0e067a0a3c46300b20dc404783dd0a0613fc0a3883f0e820f040948587043e1b240e08be0828f118c02c8371011e31a4109821f0d92067c2c38f24827f015c5c78b9b173200960118371223e0092080c091020230ec8be813e8203310c02b8b8f17362e641b8840b02021f12088c0570209024601f805722c208ac774815f02e630240c581110b1e3d846238091171e31141f684e1081a1f1c3e287e70ff605b407840918b9216845c881bd07ce102c1b8846301221f1c3e2875707821edc72d81471f6e0cd433c84f31cae16320dec3e708c62f94270880b1c021f1421087fb1dc644ec5ee4111831600fc77481730456458461d80571dc204446218c0906e216545c88059033e3da40e08bde833f07045f14111822230f20c5c03f1dd205cc604809102be08ac8b083e300ae062c2c78f610386118c0cf8c2b171e2f5c62283ed037a13847ac419f838a0f9c20587c70f8a1d5c3d68cfd0ff633fc116819f1cb60b8c716419f87ce163c5ea8bdd0802067c2fa8eca838b2e345bb915b1739070e61e8c2f17262f6c1f3803b081643043e284ff19fa171467f8307045a2c120c5c057020a062c61d41bd884a0dbc3f387ad0782124473085871e61062e02b9161037a310c0c541c1807214220c5c18b081506f66218b8d115e2dda0d8c3ed186a371c631415580ae05520d7c21300a904fe41f813e83531094246419f9d42371c5ef418d80ae2e420c5c7c70f8a1eb467e883f186e05c67508be2820b310c0828c3c82db44ec61f4155971a3e045cc4145985e3e0462b41439b8e312a00fc185003d04fe61b8f8118d104465c98c590fea3152082cb9318b220fc7a9840a80af398c02b811101650356023905c80af04143a78057020a004456580d52265015e082801101862b3456583e7226604fc02b8dc715a904fe00880c3159a2b2c1f38ad1027e302456891611ec22ad456d9142827f00642c783e31a2a2b4c81d87c70f5a3a8455a804502da375c01e8dc707020e0c56a842109fe17d471483172315041608880b3020a16848998c2c820b044405981050f7e303c61a41059886004456b8105159504be3008ea48223030c085c011159d04162ca822307c600f46e3840b2256430456a87c7084213fc3f385c50b821a3c300829f15a22b6c212810515690356129819f1d99015e00c858f07c634842fa84051a1604548f3853323163a9469c8c9a802330ec7a68c4b00ae00bc61d83e700222ce4029c2171e8500460c680110bfa015c0178c3b037a014c1128dcd172245e417c86c680a730b401783e70a164302008c057005e063461d805307ce0dc4008847d037a03546278f6f0f0a10d481e87c70f8a1f240d581d503be33f43db872f1f4e01b40878b91011e3dfc78f81290e2e08d42098143095e19c42334109844a3fc206ac20f01aa34347b78ff1008e04445c6401180ae00bc0c68c3b00a60f9c0de8011189e3dbc3c28435207a1f1c3e287c90c6614040ea81df0f6e1cbc7d3806d021e04240478f7f025208d42098d0482130dc40804011805e014c1f3837101aa16247b7903d0f8e1f143e481d503be06c40d48db719fa1edc39785a51f4e01b40878101011e3dfc78f8129002208d42098143095e19c40e0846682032e4c88f802281ab096c0858b9a80af30ec097810900ae2d040e18c6280af042402b812f031a30ec0808b39238208ec8b987351bfe035472a4101821204bc0c68c3b020204fc0a28a5709f631020a2c1c318c904fe59f8b431a26295c3958529229104260848c4c81ab0234017805306e2202c81e87c50f9e06a467e87211e3e035409f90591811042602b873f0319015e097818d187604240a28b4100ae205c6348d8720a905160c68c3b02aa163c2fc8145035e071484785c907ce31540c584092076138462d817118cd07165cb81c383c241020d7cb3f02b7423c588414582aa063461d8a57028a13ec7204155987605540ad823b035e07047b741af82aa))) (q (q (ReplayFast.packedGroup 6 0xfa412685f90256012c81d8df719d209e43e24189830a136c7a740d986de00bc026808f09b640ec7a787c70f9200b40c381890f5a1cbc2c583831f8e108c0ef81d503560362095c12b1a49008e01187bf05ae2ce401a801105fe3b9439b87af1d1e0c2205dc67701750c267ca8c4a85ff0bd401142fb806a141c40442f580ee307a16bc011061a0bfa168d0ed1dc9067e1fe819f05cd079e7ca82d080472e440088f9518960fb46e380110046079c16b8ba883cf00440f3802285af00fc18582d683cf00fc17a803f1dd2057c7b081e718120bec61882db18710bd61858c2c85af163c1f18e4f1ac63e5402f90910756105c16b8da2804700447ca82f50612008c1878037172e3a3c3da873d1dca47045c5430f96220c26184802300223e544e38c4a8613008c0088f9507da371c59f402385ea00441fe81290046004417a8833181230b462490631dfe11940198bd885eb0c245c8403d97262e5c5ca803d05e90a8e02082a28047008c5a7430980223e54184814387da050a011c0111f2a017c1ed9091215a0eac2898da300d202fc01180cf1d0e342472f430986120044186cc2d00860c2e1d586828613311c17f80111f2a00f462582f518910bfe0088c2d05f73e5402f83db212242b41d585131b4601a420a80bf00460b5217ad0d11d1d06a673087b103510ba60ff90c085cf17e410e91791ae6383216ec03919510b6e1f684df0ff63f9216bc06905ab35740fbcfab03ee0abc22a42d3846a2d52168c3ab1d0e397c0348d08859b0fa41f68bb485970f7c237816c858f01746cc8e94814710142c782530be617b42fb80a3022a0d4441142c38456389a15ec3df0b7a0e1424e42798f1e09e20f3c03f03cd09e62028183016a09e425c42b3823a3022154c5f713610a9e86f862508f6187c29142a58c4a0292151c0dd004d0a7e23b80a481b7036c013429d83b62a7a14bc0311de60e0a0b0c161145d07a61ef85f703d108be2c9822e85271654110902e848b00e45ae420387be163c2fc8245043a3afc8498a63083a190c27d81a7052506460c882031e7507ae0f58bb8852709148bc81c522f50a362938c408513060c00742859d1232f20f5c07715ed018e20181eb03e2018a106c20d1df90a062e68bc084f7173466342798d6e3cd213bc037239109c628b81fa84df084485c426d842200d4131c4e11bf5098601a82111bf5097e7568fce84bb0344815425588be136c826903a837b163c7ee822b0379091e2e286a90c1d08ee26f81c8808b05e41ee80451e0d08d61cb80108467136c5dd422f88e602920a4c4030291083629680b083df11bc0f741ff89fe07ee2ca8221170107be0bb82b883d3163c75141cd8c0607020e4d0431c1d05ce5e7817301a23552059c0d1016507162008101036101861f18229018a018412a41c38b2a0a0a0e0c3e30b2a34720dec01704a6081a0d8c4011a3602920d2c61906bd042e7088ac281231aa430085c280e30344753405d88020392008c0111875008e2fc8090803f085c67a40118046007c59c80111896374c626401180220174085802300e217e42c783db043a091475b8b051ef613ec2f585ed0696100486c419f843a1072048c2270d423dea038c0771722312c72c8c4e80470174038801102163b8403b8023189a166c0488e3f1eea1ccc67e8b911e3e361c8b84091848a166c01a8f750e6a311c3e380911b0e41a2048c3e7031a40ec6248def18a101c6008810b004601c41d78091104e13fc40e8c4e8123313c0488c46831b138480741138802044200cc0190225062e00c90d682db006469041238032048a0abc0191a29055600c8246829700644de414580323b22079c01901e504a600c8ef4822b006481641118032382a080c0190cf903e600c8f7681cb006478440b18032348a052c01907ad009e00c8026812316240468035042e3dd46f287330e6a4384881405d80ba008a038cee11899017660f803502ad01663e2903a80af0ba41288208804b457403890cc80230044011871d185900460118011104230d2008cc2d00460164012801100ae17e402e8aa902060554865405d8bf2163c87e8ad11d522ad401b8a57049a101429485ef0d6e039456990fb207e2b6c60491571b7e047202cc023185a00dc0ab8c1e80af004407c8ad915523964081403b803217d42c783df1a4204548f3861d0a663f6c27e40398032342a012c5471e6d008e59c801f80ba008c739801f00ba008c1f08057002200947818acc804b0f846a98f0307ce0f845548ab51596016401d818b15b234347b48ad715aa08a40b64023803e008c02e817f1aa9008e02e801f07c237f400c805d003e354c1f0805700222aa45668ab515922b2c1f6803b01622b648888ad71a16163c5698dc709562b541c185f521a9007e02e80b31876009402e810b007e008c0f7818d06e2016411281fb16d202940af817307860f1c1e48c090202118c00f8bd501ae091401c814a803f007c8888090820b17fc7b94101985e444462b402580ba042c011818d004a30ea048cbe118ba0e647504025985a00fc0f78025012200fc0f781011e060f1c1e18d271a1a12ac1cc8c5e8203086c84f8f031152057c1e183c717c2109475087cb07323172048c03f03de00941b88c09003e31340488c5f007e07bc6268f0307860f1c1cc8d2681231aac7b74025985e) (ReplayFast.packedGroup 6 0xf4419803b07be008c0b6809700721174236846b006601e41f4826f15ba3c2c0f48e1f19022adc26f816080f300f40118097007620cc01c83df02da1174236846b00660fa401a826f121e2b92019cae3158e2c246f48edb045a2bac4208f0b0306387c0198abc807708d401d8b55007a163c1fe811500f20fa401e8833007600bc01180a3023a051414e819f07d220cc01781b7039e137c5a481c90407013458b414580f2051401e41cf9646454c59941b783d2146c2898e3b14d9067e5899153165d047601e8023012e0472051c07907d200ec01e802301460516252819e81470a746e3802f0b1e2d2c051820f083a2dd45c084df23b1028e1f4802f1e6613fc0f48b7509be1c9c85781c90f8e1f24210800b0ec61cbc0db8001053203b40938ff7165501e601d8245007900ee01e8235028a01e401d80a30b1e17d410183e9005e47041198c0b039e1a9c1078dc309be32ba119cba704f231aa101c3df1db1028e11a803d028a0b7203cc145007a0f7c11a807907d2028c101823302da09b4137908f174108ce602826f041e31ac095c6b307dd028e1f4802f0256080c8e48c7680f3051401e8023046a01e4051823304da00e45da905b18e909b663b8279176d08ce1ef823502da0b2c01c845d08da11ac6098c751966322c7858ee51bd23aec7248733045a012c5fa8cfb1d5633a2051c145040600f203cc145007a080c11980a3007201e20a2c03d0b1e0ff40ad826d050e04541f483fd07be163c1548145180a09bc10780a50d66423c1f78b9e828b20cc0a28a6c84f3013475d414588d611b42c7827908d611b41f4802f1bfe05146e1873303d2137c67e8bcd1ff63062143c03d07fa163c14381158bea14dc64d8ce10b1e0f7c05281150a5a07a2143c03d02b609b41fe83df0b1e08cc052803908da11ac1438de1180908ce017803904661cb476d8ba4846701e4119426d807a056c13683e907be05b4154826f180a083c35983ef183509e6107821104f231ca0a2c4ff1e1605140ed8c7285530fa4017858f0552083c4e48b8085530fa4880426d807a0f7c0b6846b08da00e401d815b0b1e01e4051826d050f083c1088c7104f33c2c5c0426d807a056c01d803900f207fc0a240a3807208cc051852905f508ce0178c851dca084471c8ebb0e763f2c093800b0ece10840db829901da3fdc600415b8072067a0a2ceb51d71025e1fe858f0bf220cc1ef8a57049a3dc404b816d0a7a210479a846b028a3abc1a8851b033a04848de40978bf20ff404b403d807a311a095c3e9125504761878010812f09340b6884109963cd201ec15b004604ac01e80970a96047406681f9155a2b7c0ee826d136217dc580418984de2b7a08ec097007a056c00883fd004617e40c4823308be136c2c7803520761f1c3e287350612047404a818302be20ec56242338bf209e411984e11ee62c02119c0351ffa1f1c39a811d1f522b1423a823284f3271c2c78aeb07b609e41418b0684f300d47fe87c70e6a361c08e8ac684673e7c55a4189807a04ac0118aac812f00f4095815b0022008c04b8aad06220ff457d853719362b7c1368af90d8a2c0204bc011007a008c6968afa807b04ac0ad8023031200f4066908f03c2008c2a581f9012e13841548bc2812f09e45d1403d8312423c0c4815b0256004401e809709c217e41438232812f2ea41ed83fd0b1e00d418a811d012e083c74b829f17090c561ed83fd0b1e078439b87390e5e34a4692800b062a083c5318e970d1e0a7c8858b84862b1d9427f82271d2d0c4e89f8bb0807b06242a5812b20e21ebc3e4913f0bf200f4143cf73173906260ad812b0022312c8678c2d1bb608b47548b910bae340a095c15b0022008c0c4812b050e0c461688ade850f019412d8f971bed04ae0c4801100460a1c0958e20850f00441878f7118950626008815b03120a1c187c2530046407a143cf71050e138462d90fb18cd0a1e12688411ee200d46618193201a0aca0c4c15b0022008c0c482871c410b7e116901e850f2b4c126884107fa17e479a80350b1e43ec26581931d860acc39b87350f5e1f1c865913f15e10626008815b00460a1c27081891c410afe0b2846314a906261fe858f0bf2093452b8f35108214a40c48c4921f6132c7618c38850f00440118e2107fa163c2fc824d1e6a21041a8828707b63b0c26582831bf10a1e1fe824d0bf23cd4420835114ae14fc0328df703c2152c01183b91c2e402451e8d3721b60a1c16f86a90e2906260f0803520e2141c75987b30f6a3b5c005804f0ece1c7c39881bb0aae0afc0ca415b96b600440ad81891d8a2d7a185c447096906260ad801100460bfc71083fd0b1e17e4126812b108217bc0c4854b077240242668b5c83133b0c2658b5c82b700440c482ff162e056c2c7804d06160c4418785f506250c3e5a58b75061b13840e4430b82b60c2c06c8b4e8313004417f830d169e062418783151a5a2c7218ac30f0b1e17e41888313809a0fb45af8b651bbe13841168f7d08110c461fe8b5d16be1b1429b8c9a861f00bc2fc872d20e22c6c3d7830e83130bfc1868b4f162e03660c480d8861b0bfc1868010861f1f2489f8f7316450c360ad830ba19e2d7a15fc2bf14190c261f68cfd0f1e473c7e842ff80462a8216bc235194d09e68068ee48357089c81040bd81a602f2095c45f09b6)) (q (ReplayFast.packedGroup 6 0x17c2062d049024502de10f8a24814f449481181f480f30f6c85680f1225d018601890c080430084624403d82ea11bc1ef9195014e37640688d5f016e062a010c03d0d72008426f86d7001613b41f186d700f100f601084df0dae002c61b803d001631641f4840d0f8e1eb4750916117c50086887802104b6137c36b800b09d606ec26f8011018a018481840c587d2137c8f58b42807b13b401e4021a21e008201ec3df2025008601e86d7001613ac01080c50016037461440c589be1b5c06c80c480f32a6c1158f548043137c36b802100f2036635c819e80f330a45a18c591736358c06c8ad88043137c36b8c370d722a6c3698e9f0d9a41cc1a8861b0c42287403c904f00420582062c4df16c603144df406187fe019435c83e909be018206ec6b907d2137c008806507fe1034030c7c5036217443c7822d0a52210425d83a6807b443c26f86d7001613ac0db86b915361b4c74f91350d9a363c8398351152e058c01e8841002100f62a584df0d722a6c1a88a1d012606ec01e810300c100f6310861b0556413c06e8227054200f20dbc00b193231fc26f800b044e00dc1f48c590812434c0db87c709fe1cd47af8f9f056506ee06789be836f2f8c6958c58836b0fac13b41b187fe019426f83f50d721f343e285d10fe61e3c2948e47074e0efc185419f833e2a6c1a98d8f0b8e2a5a0c3c23107ea1ae46f482111dca42a411c873b0e6607640e987790fe633f413383f70baa3c6c1aa84f30a62061c74d41a980162f020cfca9b226a2a2a0cac21d041906363a38fb48313089c85a416d8fda0eec0c641638da61b34155861b0cc502060ed808082c3188c179415b87be20320abc471083d052e1ef8e36828b023c8f4412d87b21f4a08ec00b1d8104561d4838c81e30e247bc40ed8a1645b2070c3ab025901e6618806181fa2e3201ec6a105d60c7a01cc0e1004d00ce5298bfb1499008e1928323059e35b2005c03d0066002c01c8023046a163c1158ff1170200a402384ff00c22bd48608ae680c3163c1158b8109fe3fc4023802923823d8401c81bd059a03c48608c6b174e01e4647403d8066002c01c83e307fa3af42358061007a052c0f44061804600cc005858f07fa08ac7f882c30026005c0238ecd0bba44a2005c00b002100ee35786268017002c0118af7004600cc115803b028a03b400580611ec2458408a80710052047457485072182430c1f684e11565047655f8b0f15da109427090ea822b008c019803b01da002c030822b028a0f8c2c78401014a11c422e805d1ec245848da8adb0a5214f408a86270d5e439c27f840f0f8e1f343f387ad0e3e04740ee855480c308ac0a283e30b1e1004052845d1ec217e40308a630d1e1abc0e2853d0bda17a411684c7074e004c02591d302be2b4456a8adb091e1f943f48cfd0f5e3f9c8658aaa801700ec07680330456002c0a2c3e30b1e10040528471058d03b601983e30b1e1004052847100ba08ac8b080471d163c2c8d6400b8066008c00580ed19760514038801702ae31bc5d5804d1f921cac8d58ecc82af00bc3968bb8828b00cc1f1822b1ec200ec00580ed00462b8465d858f08020294238805d236a14a429e86270d5e439c27f8555100e1c7c3d687cd20e2103c4f78c9e81db00cc1f1858f00761004052805d0456008c2fc8a630d5e06c429e85e9098e0ee41cf400b805e00cc1f1858f00761004052845d02ae3d841159161004605140ad816103c241140b68bb1173e2de45c184e1039244fc0b1800b0f8e1f243f387630e5e123424781950d1e03b487384ff037505b601781e1208a141c74e90c282c305846398bad194a0134186416182c23a843d787c9218a44fc5e64161805e2df45f58fdf2089056e011803300760f8c2c78401014a11c402e822b00ca46d429e86270d5e170c2ee884109920ee46d1414587c6163c20080a508e2117402e8f61045645842fc80611d2e298c27f86af0c4e14f42f685e9045a131c7ec80130096474c0af814503c2349414b872b0e5e33f43e48fe7062505166338c3317be13840d4403b804600ec567411d95da2afc730842509fe3cbc24540f1823a2ed201dc01100663d841f180231d7a051401e81f9007613ac6238f6107c63af401e845d045645842c7815b03b63f5c6e6815f1a9200bc51e8feb139e312c20787c70f921f9c3b1872f01e2123469284ff001606ec0768bd882b73d841f18ebd007a051422e822b22c2163c6408fd71b9a057c0178c2503c244fc3e387c90fce1d8c39780f1091a065469284ff001606ec0768be6807700cc7b083e31d7a00f401d8c2f18a60fa46e38c54807700cc7b083e31d7a00f401184eb007500f61fe858f0bea14dc864403b9ec23f5c0a283e31d7a163c0fc803d007605b41158a2307c6171452481b514620c640b0403d9ec23f5c0a283e31d7a00bc8b0858f02b6076c01e816d9c220a9a01ec22b1fae288c22e916107c61714524868f036a00f4518815f02c30c047e2415ba18643ac283842517d505161fe8f6105cd0476017908b18e904560118ac88147410c69240979892136c6234079809a08ea01ecfd704aa430c7d88507180100ee0ed81e118e500ce011823500762bcc019803b05fd00ce1fe803d0b1e045401e803b004600cc03c80a30072025a051c3e90311025e571825f156101e60ad803c8067) (ReplayFast.packedGroup 6 0x40fc013858918122ce4015816505661ccc1449166804f004400e800307fe11f401384e1189a31441ed80bf07aa0a0a013c011003a000c1ff8c4d08fa089c76980bf0842117479390e70d1e02a47b74003802200741ff806501560fac23e8097004e162402491672062060c3e387cd0f8a1f2439a87f30f1e1cbc02281d708be000c25c84470e261aec1d3806f00da14a4164810f0ba606fc11b404988fa025c2e490310f8e1cd48b3807318123d2459c4027802200741f585c9004e313423e83db015a020c3a88181016a10bc065404596ba3ea45ee402788fa03a407b916700920ffc0328219004e40241d383a90a4e081406d40278306012423e809707fe01940908dc9033a1154033802700ae10540af83c91cca011207bc07322cd03a61ff806507b602b40749167027209040ce40e9844e05bc0398d57085e11dc7af40bb827202ea039c16f031e0ffc032807301ee019c80483a70752149a05ac3ff00ca172404b84e9134202d44fa8139033a0ac41a88a0b0b9e03a45034139856a04841d380e98a8605f415240cb88fa025c2748a08817f0f6c1178ed301d210e2033c049027210c422a40458a4e0e9c20484470f8e1f1439a878f1caa12dc5b6401d9722032c008824d02d205cc1128dcd02be01141d4901519ce144428c84210f96162402685c908fa148421f80bf082e31241fd839f0742157c2ac801d00ce0814776819906c6135c14886b7045a1d12126c16921e23132125d08f18c507968478bde83c310c477840cb8196079459c85890496078467b8b9683c30864015808d0b12085c1f88dfb1bca216c0f087328497092c10c8217004a26dc3038b9c84970864015821704c646e44db41e58022079458b824b211e2cfa125c0ad16c107965c8802b07d6313420587c70f8a1cd467e82b3052635020f0c47f1f7d02b630183a907b607d46068517044e004c7498fe11da1027e8478b56803f313c616801f013e00440568065213a2ce2056c02b049a210441881e104960acc60487370e5e31240158165015a09340f2810518cd092e0c98c4883c343b47ba409f8016027c032909d16c2093404f800b049643b4420818310620aa400582c3057e078463142a99082002c0c98cc4849700ac6ff8fa905662f841079168813f002c04f41e583c2349480182be83af0fa426d84b6803f007c616416d88ee439a08bc1170bfa10041d486310a6e114422785990bd233843658cdd1c9616020a0cbbd1766045e2fe83a904960502056c4e10d2a05b200fc2a9189e0044163801f022e2ce4056810d9a5a312a056c02b009a0fb47e78fc11bea1f144f681e503ae33f40568339021a1db208bcb3922ea3ea200fcb9b00220b1c1658b111e921cec39a88130f8e085c08b801f237d0b2e5cd8d871811007e60283bd003d0b1e5c88c4f002201740b442c38016305a155cb8900162e1a154cc4f0547002c62642a180162efa02ec3a919ce144480a83dd0c62071402e80be851b0a348da429d843a2c12149c22d05250a660058c98812308842ca8090852f0f8c1108595038217143548166850f3c046dc8f1a839f059c27581ce84df1b5c0c8c5fb03a5016e02d819303220a8a0f4c3ab00be37ac1d2861703d109b61fd80e484cf15942b78deb078642b2106c3e9041905161f6903b08be05143e2425f978e34bc5e2418d831a3b7a0b3c6110016183a004c167001109562708cbc848b138426f8cd2847b0fb41f48b1a810f010c04340398742412401c4087810e356211dc235195508e61ed80431dc20eac84890ad0a3607dc21f4233856a0b52106c3ed1791074e0408c1e82c73a1c02f83ab00863e540b183c304720e820ddd051175106be10a8f40810344cc0408c2c834708d458a40dd81ba051204fc235195902066268011013e035404f83dd010242b427f8fb3075631240d18f95035e13a454641af89b631640d78b928347027c8e8808181020042001c003000a068a040c09f01aa020206ec3f909623c6a040c081037503668478cba8103027c62481b100ca0fa40fc809709d225d44bb840714961f1c3e28ae11f721e3c22f85890f52020204fc1d305a6083406c80cf01ba0f640b1809e81b3083411e820d0756010c03d8213013e3e5406c41d38022083402f83ab0476033c74381e703a603c4119423b841a08ec11ec3d902c236a211dcc4905a2311a119cd5d046642b211ccfa1039108ce1e183a0841b2ce4624820d159d05062cc81408373084c017850503723492106c3e900564092100c589034507f626d8af683ef017c20c841504fe009a0cdc19b134507a61e19090813f0eac02f80431b520f0c1d08deb1b92027c0f4841503b240e20f4ccdf03ed076630f851e83a742441e1804307560e4c0f38fa0839f32e44df40f58242446a043c05f075e350c2b491850a0501467ea80f5010d013e0278051065a08f20e4cd5d207107161d4853707fa356c31841bd8752339c80a90090a22148405f40558426142c02a41bb81a213a404b89be836f2e540d78c5e818700fc1d680c3104906c61ff83a9202a339c03283a30a6a402405f86c90a41067e1098ef882c7140c7ca80f1212105861ec83af00860e3c21685030a323cfc1ff81239c463e4a06ec4e9012e06ea06ccdbd09d2025c0918a5f03fa08044208a830242115431184150daa0e4c54d84ff1df2)))) (q (q (ReplayFast.packedGroup 6 0x2d48b0820f001616840ed908d16fe3a842ca8e1104161eac04c82aa806302fc0108d1f177200841f58031215e347c05f84250172008468f80bf01062c5a05fc0a900420fac03084ff04b6028c0418b3881170084005808b017e02d4041809f22c2002c0d490c502e102fe04580211a3e2ee401083eb006242bc68f808b0106109458b80b9a2c22dea05ad1c7178d02be041809e8117022c054c00b189d022e01083eb00c213fc12d80a300423dbc3e687790115028e2ca822107fe0f8c14b818b038217142ce905f0cfe106c01d408b84b6034c74c40838042002c627803100ff0844726406380422b3a029d12700a500b636285fb0bd1008660f80211cc60084031802d002202e40058082805b000c626871d167100865c880a300fe018c001808b045205ec010804d07da023c1b7802d081500861bf81e50c0602d40108ecf17c9022e001808b07da00c46268c4f00223ca408640a380c6028c001807f0116018c23483e10226313a045cd0d189901fe001808b00fe2084005820d0206141c030407f962e022c031800300fe02a4026823d06fe0ee4057908d00c2102c0e884ff0f8a33f47f3822d07be002c10e85951d6e1714293907714822d7a057c3df015d02a61bf860300422d9430190f880ff000c054803100fe2d82054c00306920b4c6968b628117018c001808b1042028e85e8010811702fc031808b0146068a045c0bf00c602a4045409f80162d8a045c2350116027a054c0bf00c6000c06c80a90c060f7c1f6803113923afa06cc08b00c502fe00180310e3a01fc001871d046a036458a80bf1a5a2c8206cc003017e01341f6850b1a4e39d47f787ab03aa077c67e8dd50ee23f9a05fcd0d0005018e0318e63017d032e34a8f65077a169205fc0d9019602fc005800306fe03a407b8baf0062434c5ca40f7800600c41bf800b175e0e0c3d787c9227e04145ce40e99a5a004206cc0bf0016313406c8002819702fc0018bb90016036465e40bf9722313c0018063017e032c07489cd01ee092c1f181e5206e070c63340f7a2c2092a074c00300c602fc85b8031070613fc06581cd1899032e0658c4e81b3431469340cb87da023c018836f1ede3ebc85780610f8e12046db91a50b5102fe0018063017e097c4e68c54817f032c05f806109fe073462b40cb9a1a32fa05fc3ed07d62f1a031c00300c62ce4005882080ff2d7c8b58b1680c7032c05f800306fe2ce406c8c4d00c60a3400840638c063aa41bf801100c6008407486030486459c03f8c41043a476c8a6814f02a6005c0f8829105b20da416780ff17c903a601882b318121cd40b287c71dae40ec27f812518c1036e81d8cc481b332f462c82d701b20fac031837f0c060084018809708121f1c3d6838309fe049466040638c06090c8b3821d23b6065c6878063035503661bf828c8197000c06580d9152a2f0206ccb630197000c59c8d2f020502fe001871d1a1a2d8a05dc115024502b61ec8599022a393a001c003183d020e85e80828007000c567405383fa2c0a001c053000630b40238109188d006e80a83dd02ea056409984e51eba386c00d900480a730b400880530546014c0568b391062374c62540ad81762ea40298b390176002c0568c968177000c0298b39017608d45d9805300062ce405d8235001602b465640bb801602ec5df800b022e092a05dc117017e02ec6e982350282085c70440bf801632f46e98cba81770f64709405380a630b2041c3ff00ca459c62080830482149c3aa819c81730ffc05ac603032902be35386050311014e0298010815308d45ac405380a6000c62380a9189a0ffc058821d025502a662380a9167217346e98ccc8153005459c85a107fe04547c98587075236f429d900907b2459c2cf81210daa115421691d709fe156c2ac82171bfe1cec40985ab0d1e12741b084ec80a700440298003015202bc5dc90bd189902be0018053015202bc85e8015049502be054828501b102a60548281015202b610b91ae81532c5c5ad80a9211e00545b940a9802a02a47b7401587520f641fd812d01ca0e3c7fc801502ae392a051d0bd163d022e1fd812916c1014e001808b16720a0459c805304f60834627804d00563dbc7a18f7f0f8a083c1168cfd017202ba029cb5b00560834029408b8146313410c820d07b6165414180ad005602d435980bf09b202ec0af808a81770f6c05d40bfa01e057c1ed84ed01770fbc25040b5997241a480740ad87b616541418e89015a02d2051c219014600ac05d8c571be6416405c834d0236068205dc2ed043208341ed81ef0b2a0a0c1058017034e3a2c65c900f02be43bc15c40a396c207bc74480a2816b103c3e287c919fa1cbc05a8b6b1636013469240b5962e02be07e8e3c814704dc05140ad967a137c5a240a396ce2c6402680a281531f243978b5f0406349204cccfb1ecd01ce2c480991bca18cc34981a480db03947254067808e3ba4111859503163a2c0a840598c16074c36b81ce80af0f6c2ca8221049245447938246809320a47c683ff00ca09241278625038e3c5a001c003183d01161f684db08be016400fccfd0f1e02bc25a822d2241000e0018ace803b002c57f4003985a007c00e8e630005009e41483ff00ca02ea001cc2d003e009c0018011003a2f6459c8fa90e66459c67d8106804f000c008801d07d6) (q (ReplayFast.packedGroup 6 0x183465c84e7088a074c54d8b5d0d722d8a006c02d00460032016c011008e41741d49015003a07141d48023003a00b480a842119ce13fc0108003000e096c06880971a923554107815f1df21f2c65f402d99ce13fc0108003036e001a011c03301aa00cc0d88010803b00cc008804d015a00740198011009a1e7c02583a91a0218c429b80210006096c01180cd07f6004c0038b1716b60fb410981db0b321dd4016822d16ca380c2f982070d2a138425f83051381013600e802300260084001800716c6009e8e58b168047004400e80330752004c010800304b6407c4188dbd045a14a40108003000e2d8c2e98213004d00760198011002a0044011805d003a0032024c0211751008e00e80490042000c003802300c5012600e80210006096c059401d806600441fd804707ba06f41d4839103c201b200bc0210006096c00385a104ea064465c4013812600440038021000600cc00980171b5e1cec40982150056313c0e28e6b0b3202b427f85a7077a34646e0822d197217ec6ef4017802e008400180071b5e1ccc67e8e711721004e010800304b6005c06680070066007410a802b189e14dc00980490b3200b4623826318a1004e3cf801307520f6407c83910b0e3d1a024c5371772166454c802d178500760108003000e36bc39a87c720621cec4098fbd0e6633f4738877903b6346413580151772026c6c2887310ae15e443b4017800e0084001801d0042000c12d901f045a00cc4188016806700846164027903e1dec6f34023842606ea00ec213051d001e008801d000e2bf200ec027000e012400e80210006096c85f8021155642f45758021000600cc12d800b15de08c42ca822322b2047455c817f0d66042c0118edf08ca061406b82e3029900ce010800300162bbc11885950446056c57884df031a042a00ec007003a001c01380490042000c556803304b609c40fc81ef0042000c11890bd04b603340268053154e2a740ee81850335014e0108003046237a457d404d8042000c5528de916110126013800700920084001825b217e00ca024c007004e01240108003009a2abc551805304c1013600380270092009c005820d0042000c003912723d62a82024c00b0042000c0248aad15422bec8638afe809300cc1d483fb181a004c1d0844f014e145c1ed85950a9d009e0038afd0092001c02681b3001643c402383e300ca0ffc010800304b61654111818b00ce009c8ed8e8b00a613a43128543074e103c20d81c70f9a115423d80c10ef20abc0808685045a199c2e1860f0e220d4c04e8268809b001c0194049800e2bf401983ff049201840058033009a0ffc12480210006096c02b822101a6073c02486a902d9015e0058033009a0ffc010800304b6015a026c3ff04920ea4892851703ea402420a90230442439a019c02115d100c6010800304b6034c2748097135d005e68c8b62800f313400b80070042000c12d90bf001b0084001802f03b600848228ba8800f005c111800b0042000c12d83ff23b6062c0038071036614b404c4007802e0ffc0c5822323b601941f1859500160084001825b000e076c0fc800d00ce011c74580270c4a13a404b8543074e106c22a847b055e19ac080868b0d0a199c5278a3514a200cc52683371ace18ac0b5402787fe002c02b400d800e0084001825b004e0ffc0c58e11054e028a003d0f10042324411183e307fe062c87880310042000c026800b1946117412d840b0f8e1f243978e1101464584048802f1b1632e40378007001a3d8c2b685591b79013601081db000500c687880278042027c0014017802e009c5b040178042000c0188027002e2efc82d8cca8077096c0ed81f91361009e0138021000609e4005804d027e2d8a013c017007601fc58b859507fe3b0c03083ff0042000c00583db0b2a096c013407f80620084001800b042200ac7268bc080c311b42358f0b03f5009e110805701a6073c01386a9053e171201dc03b00422d3a01dc00b004230dc015802100fe000a00bc021000600ec00b8c9716c201840568a65199d018603080af197a0fb48f5825b048a136c0408cd50bf6335a057c061009a345c67e87c501b632f2030c211005637fc3998cfd1ce200546fd8ccf0a6e166c016825519a1005e055825b0016165403083a9181a145c0fa83db002e08840fd85c52126082c35780ae80c32d3c0058a65193100ee01080b900762efc01d803116c100ee010800304b61654110803b00c20ea4606851703ea0f6c00b859d03f61714849820b0d5e02d4057c34701ce3b9c12c406180422d3c01d8021000600ac10880ae807708842ca83fb00c2145c1ed8ec30b3a09b42e28471007502e60058c9710620a8205ac64507b60ffc8048ec302021054877847a815f328c7a1406380423262030c021169e2ea4018c0210006096c8a7901e805b10040164021804244b4031402987d22eea010c06107d600840188fdd00520ba204fc25b04560f8c1fd822f0016028c0c591db08e2366404ccd3b236900860108af70062458401083eb08161f1c3d68ea1157500c6018806180420072018c03100422a82018c1b500c50086008802104b600c405f825d00c1022e2ca90f281070fa462f4061815e00c41f581ff00c101c61ff83df0b2a088c08e85c50b3a052a018c0830042096c005808b017e00c404f8071002e) (ReplayFast.packedGroup 6 0x10c0078007210e0464156854303d1001e1d280071a75003600280d5001a00540028cad003e173400d850516ad007e00083d90a0613fc656801b903a2d5200cc3d907f6040401c80a50d12006a00bc3ff002e206a00ac001000a0f6484890ad01e2010c8e6816120ba033a006c00d195a0034002800107b217347818b54801b00040028029239a00041ec90ad212210b41d5805f1dfe01dc02185111c96014400c8b9916822f8400a800d18ba302407e8fa2803300041ec90ad09fe207459c400fa0923cf413f400d8d4608640bb82f106490016008800100860eac00680051dc2206c002800100f2003c06791610471003e000800d000a0eac1ed8e530a36144c03c912f00be03847708043043a07dc0128627074a35746f6827305160a743408188800b0014626400d80020eac02f83fb0742113c0028c4d07b608e41178c9c800f0ab400c4005801a001c10680050b4200848cd840d0f8e1f9c6db801f019e30842d0800f03a600041d590150842008c26e8c86803f007c00040238b4200041d58ce7001e13fc06381d28043009c62c802b000e1684000802300020eac02f81f31bda008427f881c8057009c00080291675009e6278001000e1684013802300020eac02f81f31bda008427f8217012e3be2014c3ab0192339c0789014804f001c00685a10002008c000805f0756058c0f980c91bda2cf46038b110042117c81d84ff0f8e1f1477c8db719fa1c4c10780c71fce45945a240258a4e08fc69d402380be0eac0218da9078637ac06283a08043017c1d58e76800f313c6238021000e085c012858900020eac02f83fb0742113c2288deb0b6213646288cf706ce312c29d85350c0e13e2003c001000e2ce2010c005183d007600987fc801b001417a8000800b1684000825b000a0034010825b003a00142d080010756339c00784ff03a609d40cf401d801a001412d85a100020074010c0cf003f058c02c401d800a0034106825b0b4200041d58ce7202a13fc210800f03a609d462c87f10d2a3d9410787c71b9a1f9c249400f80020eac80a8ce700be182c13385591bda35741d2400d800a00341f58082801b00142d0825b001e074c13a91eb000a00047d9800d1675003e00083ab1b7a01ec02f860b228a003a006c21300023ecc603825b075636f403d85a100be00740128ef903a613fc8a2800c803b00047d98b42801f1564006c1c91bd90016000825b000e168400780cf001a0012009c19704a22102007c00100860eac1fd805f074211446f58e871cbe3e846e88131010e451481c89c301c633ac4e280f301f60ca431681a7137210e4160866b05de0a6c39189ba800b084c00083fb000e017c59c8c470002313c002805b08ea064c0a48bd9045a01d40d740058b12023460490691cde118c3998fbf001e3974002837506e601ca006c3eb189d001e1d5805f07f60e842278deb07ba339c80a84f50c92039431340038f9a1f143f98cfd01b9000656780070042000c12d8235001a004c00e8001169a323410a81e3180a416c6988eb907ca2e9c116804b017900060108003000e007c10a802b1b5e1cdc39a872f0f8e008c0f1877720b634c470e8f6f00020b14027401f803a004c006802116a6009c8478b12803b001c0148dd3003e0072014c01f00260b4a00fc02f005a00840018023000e007c10a8c0520b600a200fc013005e008c0108003000e00b411e801e805f004c010800304b600b40668023001a001c2d0803b0c16166c71f802f045a3f046f18b16805f004c010800304b6033400681f903c6001c2d0803b0c16059c36289b50dae172425289a706761b0c425877f001a0084001825b000e00ec0b386d70b42182c2e4801303f2078c0178213134900be2f889ab060a0bf418182f705da26cc4d4899f135a0aec31b82e5053500b601180071ba6009e01180270042000c12d80131c41009e00980210006096c80f822d0042000c00382130042000c0f1801304ca0fac5b1402380260084001825b01a6003400385a10076182c4248022803f009c20540138022004c847802d003d004e0098049005b0084001825b002602ca011c1db005e41145de40138026008c003800d0042000c0f1825b03f2168409d83b901da28fa013c7c90e5e1f1c3b181e30371008e009801f801a008464a4013800e0084001800d042616840ed825b03f20f74032801307fa17242cd8253022238cc364821f0412071c09a8dcd144a287c17c8307074e272c30885db1442289c16286d714520cb47c58d45109d0076006823a802f36f401c81cb0291004e00385a1001a008400181db04b607e43058213016d0036009800d0066008c00b80ad05a5005e009800d046a2d54003802100060074009800d004e08f40118017081a1f1c6db87c50066168429b83fd0f3e18c40e2804b088e39ac2cc84ff16ba2c5c00f8045077e11e42d34027846a004c0068023006620c45aa4023800e00840018013001a008c013800d00262d8a011c013001a08d45aa800d00660ea46de83ff003a004c010800304b6001c2d08023005a2d7426f81d30ab23fe48eb8433017500b60068013003a2dbc0108003000e096c20687cd0ef20b7c8bf402380660ea46de80210006096c00385a1003a402401186d703a645140108003001a00740ed80308047003400e8013000e0084001825b0b42))) (q (q (ReplayFast.packedGroup 5 0x22467e874b188e01040938d17052a00245ec401f828600440018c1f0422098411880df0b2a42f426c8733189233f40c38edf18a2302430086a708de0af200ec019001e00dc1f680ab121e040a00dc0050532000a00cc01b1672006404b800f1892000401f83ed00063ba40af840d0f8a1fec60491c5052a1f2c62340198036007459c80191892000c000803f0b2a088c774803d02b6057c60482db18a1007600080031ac62ce200dc0030002004402f83fb00320eb40d683a3089e14d459c83e3045e189c00183e3045e3664357808a8033050c00740038006313200bc45100390056002800101de306a001c0030e3a003a001cb390032000c000801101862e42003c0051751000e00b8b390032001c00a808f000200140088f95003e000c62c8c372076142c10987c70f8a36dc3d68e110b5a3c8460484890ff5000e1f6800500060514818801b185d007e0028c1b185230841b782008037023c14384a70f19001e00380170032000400d80211f2a007a00ac0151671008600380191672005c00d83ed000200fc11a8c750a1601541098cb504de417465b87f11961007e611805518bd005e59c80190002032401f80168033003c6258001181e006200dc0051925001e003813d001d00665608b90800f000459c80c9007e001c00bc8390021001e002813b001e142c59c8007002e0894000803f019202840bc8005087a0a54790895d0f661eac3d788130f920dbc065858318a2041462740178002032401f821b014205e4000806b03d60fb465d8e4317f1001e0038015828e0002007c0051859001e0079133000d003e0008b2d167100360038d2f16bd001e5a78005800a002c6268001002200140058015000e017c1d58da31f2a005c00c40078036000400880051f2a001c006801f189500360068c1e800f001c0008011000a3e5402f83ab1b461144034801504ae0adc007844f07fa37ac29e84d909c2314434e836500f9007e67b83bd23d5001e0008011000a002c0038c46801f0eac0218d59001d006e0008011002a3ecc59c401981ea115200bc3ab008607640fb9038802b0044002800107fa37ac29e8f9507560034005804303ce03ac1ee80ce801b0014151800d000201dc002800b1b0e005c0088f95239a2e5c0008f950126305401a80950e66085c62a82631812319c3fd8014802f374c0064015820a316a007c2e11f5500360008f051671001e7ca91cc800b313c11a800d00220004770800507b2010c1d5805f1dfe3cfc84890ad00f2005c7ab842d0a2639b434f800f019e00640038fab0abe0e9411981e8801f42b4289807921223b840038fab051609f42e140078756) (ReplayFast.packedGroup 3 0xfac00380090006001400a801107fe16540aa80b1186214b48f5812f02b90036003800107fe005c0d6400b8002007c003811f0021001e001800b000e3334003801d001a006c001800b000201dc76d8c7e8037001c00d401d800e0034001800b003a2d8a006c007001206a4001400787d6001c00782770002003400fc0091721003600187bf0019001e0038009000201ac6978596800f00140038c6c803b000c3df8000800f001c00080031ac600240028d2f2311001e00080770012001a00cc0a90005002600c80030016003c00e8c4f000200440a183ad0156024c067803700be007c60f90a901be07443998737010a)) (q (ReplayFast.packedGroup 1 0x1dc1f58003183e037c6e28735012e1f1c00684510026311c7b28bd903da0adc6288da10cbe18042c240058016001401b83eb05d2000a002c01f0016) (ReplayFast.packedGroup 0 0x64005800f000e004400083ad003e36f429d9009000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24705 : (runProg 6 (evenMask 217) (s24705,get4 s24705 0) p24705).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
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
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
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
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [35] [4, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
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
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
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
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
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
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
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
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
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
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [24] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [58] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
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
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  intro h8 h16 h18 h36 h38 h44 h56 h80 h82 h85 h94 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6321 u16 16) u44 44) u80 80) u108 108)
  have u89 := (R (R (R (R Z6322 u16 16) u44 44) u80 80) u108 108)
  have u59 := (R (R (R (R Z6323 u16 16) u44 44) u80 80) u108 108)
  have u123 := (R (R (R (R Z6324 u16 16) u44 44) u80 80) u108 108)
  have u40 := (R (R (R (R (R Z7461 u16 16) u44 44) u80 80) u104 104) u108 108)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s24705 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3786,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u85 Z1073 85),Z5133,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u101 Z1998 101),Z7283,(R u101 Z1998 101),(R u101 Z1998 101)⟩,Z2896⟩,⟨⟨Z188,Z4060,Z188,Z188⟩,⟨Z1241,Z5688,Z1241,Z1241⟩,⟨Z2335,(R (R Z7672 u44 44) u108 108),Z2335,Z2335⟩,(R u121 Z3138 121)⟩,⟨⟨Z507,Z4372,Z507,Z507⟩,⟨(R u94 Z1533 94),(R (R Z6868 u44 44) u108 108),(R u94 Z1533 94),(R u94 Z1533 94)⟩,(R u18 Z2548 18),Z3304⟩,⟨⟨(R Z719 u80 80),Z4676,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z7053 u16 16) u80 80),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,Z2696,Z3566⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3830,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u94 (R u85 Z1130 85) 94),Z5316,(R u94 (R u85 Z1130 85) 94),(R u94 (R u85 Z1130 85) 94)⟩,⟨Z2117,(R (R Z7428 u16 16) u80 80),Z2117,Z2117⟩,(R u121 Z2939 121)⟩,⟨⟨(R Z294 u69 69),Z4144,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R (R Z1357 u82 82) u89 89),(R (R Z6724 u44 44) u108 108),(R (R Z1357 u82 82) u89 89),(R (R Z1357 u82 82) u89 89)⟩,⟨Z2379,Z7759,Z2379,Z2379⟩,(R u94 Z3193 94)⟩,⟨⟨(R u91 Z557 91),Z4464,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u94 Z1549 94),Z6899,(R u94 Z1549 94),(R u94 Z1549 94)⟩,(R Z2590 u82 82),Z3327⟩,⟨⟨(R Z775 u80 80),(R Z4761 u8 8),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1813,Z7109,Z1813,Z1813⟩,Z2753,Z3614⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3875,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u85 Z1176 85),(R Z5377 u36 36),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R Z2167 u108 108),(R (R Z7458 u16 16) u80 80),(R Z2167 u108 108),(R Z2167 u108 108)⟩,(R u121 Z2976 121)⟩,⟨⟨(R Z352 u69 69),(R Z4216 u36 36),(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u27 Z1398 27),(R (R Z6764 u16 16) u80 80),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2415,(R (R Z7822 u44 44) u108 108),Z2415,Z2415⟩,(R Z3234 u59 59)⟩,⟨⟨Z621,(R Z4540 u56 56),Z621,Z621⟩,⟨(R u91 Z1584 91),(R (R Z6943 u16 16) u80 80),(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R Z2641 u123 123),Z3384⟩,⟨⟨(R u27 Z945 27),(R Z4887 u8 8),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R (R u37 Z1888 37) u38 38),(R (R Z7156 u44 44) u108 108),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,Z2802,Z3663⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4000 u8 8),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1206,Z5506,Z1206,Z1206⟩,⟨(R u37 Z2281 37),(R (R Z7482 u16 16) u80 80),(R u37 Z2281 37),(R u37 Z2281 37)⟩,(R (R Z3099 u108 108) u123 123)⟩,⟨⟨(R Z455 u89 89),Z4296,(R Z455 u89 89),(R Z455 u89 89)⟩,⟨(R u91 Z1430 91),Z6823,(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R u40 Z2449 40),Z3271⟩,⟨⟨Z676,Z4604,Z676,Z676⟩,⟨Z1641,(R (R Z7019 u44 44) u108 108),Z1641,Z1641⟩,Z2678,Z3465⟩,⟨⟨(R u18 Z1005 18),Z5000,(R u18 Z1005 18),(R u18 Z1005 18)⟩,⟨(R u101 Z1940 101),(R (R Z7199 u16 16) u80 80),(R u101 Z1940 101),(R u101 Z1940 101)⟩,Z2841,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3799,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u85 (R Z1092 u69 69) 85),(R Z5174 u56 56),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u40 (R (R (R Z2033 u8 8) u36 36) u38 38) 40),(R (R (R (R Z7300 u16 16) u44 44) u80 80) u108 108),(R u40 (R (R (R Z2033 u8 8) u36 36) u38 38) 40),(R u40 (R (R (R Z2033 u8 8) u36 36) u38 38) 40)⟩,(R Z2906 u104 104)⟩,⟨⟨Z192,(R Z4084 u36 36),Z192,Z192⟩,⟨Z1245,Z5705,Z1245,Z1245⟩,⟨Z2348,(R (R Z7734 u44 44) u108 108),Z2348,Z2348⟩,(R u121 Z3149 121)⟩,⟨⟨Z511,(R Z4408 u56 56),Z511,Z511⟩,⟨(R u94 Z1537 94),Z6874,(R u94 Z1537 94),(R u94 Z1537 94)⟩,Z2558,Z3309⟩,⟨⟨Z744,Z4692,Z744,Z744⟩,⟨Z1752,Z7066,Z1752,Z1752⟩,(R u37 Z2703 37),Z3574⟩⟩,⟨⟨⟨Z35,Z3854,Z35,Z35⟩,⟨Z1137,Z5326,Z1137,Z1137⟩,⟨(R Z2140 u44 44),(R (R Z7432 u16 16) u80 80),(R Z2140 u44 44),(R Z2140 u44 44)⟩,Z2946⟩,⟨⟨(R Z298 u69 69),Z4160,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R Z6733 u16 16) u80 80),(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨Z2388,(R (R Z7777 u44 44) u108 108),Z2388,Z2388⟩,(R u94 Z3199 94)⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4480,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨Z1553,Z6911,Z1553,Z1553⟩,Z2594,Z3341⟩,⟨⟨(R u18 Z884 18),(R Z4786 u8 8),(R u18 Z884 18),(R u18 Z884 18)⟩,⟨Z1847,(R (R Z7130 u44 44) u108 108),Z1847,Z1847⟩,(R (R Z2777 u38 38) u56 56),Z3620⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3881,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1182,Z5397,Z1182,Z1182⟩,⟨Z2181,(R (R (R (R Z7469 u16 16) u44 44) u80 80) u108 108),Z2181,Z2181⟩,(R u121 Z2980 121)⟩,⟨⟨Z391,Z4248,Z391,Z391⟩,⟨(R u27 Z1402 27),(R (R Z6781 u16 16) u80 80),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2421,(R (R Z7826 u44 44) u108 108),Z2421,Z2421⟩,Z3247⟩,⟨⟨Z642,(R Z4556 u36 36),Z642,Z642⟩,⟨(R u91 Z1591 91),(R (R Z6975 u44 44) u108 108),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R Z2646 u123 123),Z3403⟩,⟨⟨(R u91 Z977 91),Z4925,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1892 101),Z7165,(R u101 Z1892 101),(R u101 Z1892 101)⟩,Z2806,Z3691⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4016 u8 8),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1226 u8 8) u56 56),Z5527,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u101 Z2304 101),(R (R Z7486 u16 16) u80 80),(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R (R Z3103 u108 108) u123 123)⟩,⟨⟨Z472,Z4312,Z472,Z472⟩,⟨(R u94 (R u85 Z1475 85) 94),(R (R Z6841 u44 44) u108 108),(R u94 (R u85 Z1475 85) 94),(R u94 (R u85 Z1475 85) 94)⟩,(R (R (R Z2483 u80 80) u104 104) u108 108),Z3280⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z4632,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1650,Z7024,Z1650,Z1650⟩,Z2682,Z3512⟩,⟨⟨Z1021,(R Z5078 u36 36),Z1021,Z1021⟩,⟨(R u40 (R u37 Z1960 37) 40),Z7232,(R u40 (R u37 Z1960 37) 40),(R u40 (R u37 Z1960 37) 40)⟩,Z2853,Z3745⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3813,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u18 Z1107 18),Z5196,(R u18 Z1107 18),(R u18 Z1107 18)⟩,⟨(R u57 Z2067 57),(R (R Z7305 u16 16) u80 80),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R Z2911 u104 104)⟩,⟨⟨(R u37 (R u1 Z212 1) 37),(R Z4108 u56 56),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1249,(R Z5776 u36 36),Z1249,Z1249⟩,⟨(R Z2354 u38 38),(R (R Z7748 u44 44) u108 108),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3160⟩,⟨⟨(R u27 Z531 27),Z4428,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u94 Z1541 94),(R (R Z6886 u16 16) u80 80),(R u94 Z1541 94),(R u94 Z1541 94)⟩,Z2570,Z3313⟩,⟨⟨Z764,Z4708,Z764,Z764⟩,⟨Z1761,(R (R (R (R Z7075 u16 16) u44 44) u80 80) u108 108),Z1761,Z1761⟩,(R u101 Z2732 101),Z3579⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3861,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1158,Z5345,Z1158,Z1158⟩,⟨Z2152,(R (R Z7448 u16 16) u80 80),Z2152,Z2152⟩,(R u57 Z2950 57)⟩,⟨⟨(R Z324 u8 8),(R Z4176 u56 56),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u91 Z1387 91),Z6743,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2398,Z7782,Z2398,Z2398⟩,(R u94 Z3203 94)⟩,⟨⟨Z605,Z4508,Z605,Z605⟩,⟨(R u27 Z1560 27),(R (R Z6925 u44 44) u108 108),(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R Z2618 u59 59),Z3359⟩,⟨⟨(R u18 Z896 18),(R (R Z4795 u8 8) u56 56),(R u18 Z896 18),(R u18 Z896 18)⟩,⟨(R (R Z1865 u104 104) u108 108),Z7136,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,Z2784,Z3637⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3934 u36 36),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u85 Z1188 85),Z5402,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z2214,(R (R (R (R Z7473 u16 16) u44 44) u80 80) u108 108),Z2214,Z2214⟩,Z3052⟩,⟨⟨(R (R Z404 u80 80) u104 104),Z4264,(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨(R u91 Z1422 91),(R (R Z6787 u16 16) u80 80),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2429,(R (R Z7831 u44 44) u108 108),Z2429,Z2429⟩,(R Z3260 u123 123)⟩,⟨⟨Z654,(R Z4572 u36 36),Z654,Z654⟩,⟨(R u91 Z1598 91),Z6995,(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2656,Z3437⟩,⟨⟨Z989,Z4967,Z989,Z989⟩,⟨(R u101 Z1898 101),Z7178,(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R Z2827 u56 56),Z3707⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),(R Z4032 u8 8),(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨Z1232,Z5589,Z1232,Z1232⟩,⟨(R u101 Z2313 101),Z7647,(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u57 Z3111 57)⟩,⟨⟨Z481,Z4336,Z481,Z481⟩,⟨(R u94 Z1483 94),Z6847,(R u94 Z1483 94),(R u94 Z1483 94)⟩,(R u57 Z2490 57),Z3294⟩,⟨⟨Z704,Z4652,Z704,Z704⟩,⟨(R u37 (R u1 Z1672 1) 37),Z7031,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2687,Z3539⟩,⟨⟨Z1033,Z5086,Z1033,Z1033⟩,⟨(R u37 Z1970 37),(R (R Z7258 u44 44) u108 108),(R u37 Z1970 37),(R u37 Z1970 37)⟩,Z2857,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3820,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u94 (R u85 Z1123 85) 94),Z5255,(R u94 (R u85 Z1123 85) 94),(R u94 (R u85 Z1123 85) 94)⟩,⟨(R u121 Z2100 121),Z7394,(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z4128,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1307,(R Z5848 u56 56),Z1307,Z1307⟩,⟨Z2368,(R (R Z7752 u44 44) u108 108),Z2368,Z2368⟩,(R Z3181 u30 30)⟩,⟨⟨(R u91 Z548 91),Z4448,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u94 Z1545 94),Z6895,(R u94 Z1545 94),(R u94 Z1545 94)⟩,Z2581,Z3319⟩,⟨⟨(R Z771 u80 80),Z4724,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1787 u36 36),(R (R Z7079 u16 16) u80 80),(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u101 Z2740 101),Z3594⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3866,(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨(R Z1170 u21 21),Z5360,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨Z2163,(R (R Z7452 u16 16) u80 80),Z2163,Z2163⟩,(R u57 Z2956 57)⟩,⟨⟨(R Z347 u69 69),Z4192,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1394,Z6754,Z1394,Z1394⟩,⟨Z2406,(R (R Z7818 u44 44) u108 108),Z2406,Z2406⟩,Z3219⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4524,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u27 Z1570 27),(R (R (R (R Z6939 u16 16) u44 44) u80 80) u108 108),(R u27 Z1570 27),(R u27 Z1570 27)⟩,Z2627,Z3376⟩,⟨⟨(R u18 Z906 18),(R (R Z4834 u8 8) u56 56),(R u18 Z906 18),(R u18 Z906 18)⟩,⟨(R (R Z1870 u104 104) u108 108),(R (R Z7152 u44 44) u108 108),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,Z2795,Z3644⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z3988 u8 8),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1199,Z5461,Z1199,Z1199⟩,⟨(R (R Z2221 u108 108) u123 123),(R (R Z7477 u16 16) u80 80),(R (R Z2221 u108 108) u123 123),(R (R Z2221 u108 108) u123 123)⟩,(R (R Z3075 u44 44) u59 59)⟩,⟨⟨(R Z429 u25 25),Z4280,(R Z429 u25 25),(R Z429 u25 25)⟩,⟨(R u91 Z1426 91),(R (R Z6791 u16 16) u80 80),(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2435,Z3265⟩,⟨⟨(R Z668 u69 69),(R Z4588 u36 36),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R Z1628 u30 30),Z7006,(R Z1628 u30 30),(R Z1628 u30 30)⟩,Z2674,Z3445⟩,⟨⟨(R u18 Z1000 18),Z4995,(R u18 Z1000 18),(R u18 Z1000 18)⟩,⟨(R u101 Z1936 101),(R (R (R (R Z7195 u16 16) u44 44) u80 80) u108 108),(R u101 Z1936 101),(R u101 Z1936 101)⟩,Z2834,Z3718⟩⟩,⟨⟨⟨Z184,(R Z4040 u8 8),Z184,Z184⟩,⟨Z1236,Z5595,Z1236,Z1236⟩,⟨(R u101 Z2322 101),(R (R Z7667 u44 44) u108 108),(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u57 Z3123 57)⟩,⟨⟨Z500,(R Z4356 u56 56),Z500,Z500⟩,⟨(R u94 Z1529 94),(R (R Z6864 u44 44) u108 108),(R u94 Z1529 94),(R u94 Z1529 94)⟩,(R u121 Z2525 121),Z3299⟩,⟨⟨(R u94 Z714 94),(R Z4660 u56 56),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z7043,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,Z2691,Z3550⟩,⟨⟨(R Z1038 u82 82),Z5124,(R Z1038 u82 82),(R Z1038 u82 82)⟩,⟨(R u37 Z1974 37),(R (R Z7272 u44 44) u108 108),(R u37 Z1974 37),(R u37 Z1974 37)⟩,Z2889,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3789,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u85 Z1079 85),Z5135,(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨(R u101 Z1999 101),Z7287,(R u101 Z1999 101),(R u101 Z1999 101)⟩,Z2898⟩,⟨⟨Z189,Z4072,Z189,Z189⟩,⟨Z1242,(R Z5689 u56 56),Z1242,Z1242⟩,⟨Z2341,Z7674,Z2341,Z2341⟩,(R u121 Z3142 121)⟩,⟨⟨Z508,Z4380,Z508,Z508⟩,⟨(R u94 Z1534 94),Z6869,(R u94 Z1534 94),(R u94 Z1534 94)⟩,Z2553,Z3305⟩,⟨⟨Z724,(R Z4680 u56 56),Z724,Z724⟩,⟨(R (R Z1735 u36 36) u38 38),Z7058,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,Z2698,Z3569⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3833,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u85 Z1131 85),Z5320,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨Z2122,(R (R Z7429 u16 16) u80 80),Z2122,Z2122⟩,(R u121 Z2940 121)⟩,⟨⟨(R Z295 u69 69),Z4148,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u27 Z1363 27),Z6725,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2380,Z7761,Z2380,Z2380⟩,(R u94 Z3194 94)⟩,⟨⟨(R u91 Z558 91),Z4468,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u94 Z1550 94),Z6900,(R u94 Z1550 94),(R u94 Z1550 94)⟩,(R Z2591 u82 82),Z3333⟩,⟨⟨Z830,(R Z4768 u8 8),Z830,Z830⟩,⟨Z1814,(R (R Z7111 u44 44) u108 108),Z1814,Z1814⟩,Z2771,Z3615⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3877,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u85 Z1177 85),(R Z5379 u36 36),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z2168,(R (R Z7459 u16 16) u80 80),Z2168,Z2168⟩,(R u121 Z2977 121)⟩,⟨⟨Z380,Z4220,Z380,Z380⟩,⟨(R u27 Z1399 27),Z6769,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2416,(R (R Z7823 u44 44) u108 108),Z2416,Z2416⟩,(R Z3236 u59 59)⟩,⟨⟨Z631,Z4544,Z631,Z631⟩,⟨(R u91 Z1585 91),(R (R Z6944 u16 16) u80 80),(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R Z2642 u123 123),Z3385⟩,⟨⟨(R u27 Z954 27),(R (R Z4890 u8 8) u56 56),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1889 101),(R (R Z7157 u44 44) u108 108),(R u101 Z1889 101),(R u101 Z1889 101)⟩,Z2803,Z3668⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4004 u8 8),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1212,Z5507,Z1212,Z1212⟩,⟨(R u37 Z2285 37),(R (R Z7483 u16 16) u80 80),(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R Z3100 u123 123)⟩,⟨⟨Z459,(R Z4300 u56 56),Z459,Z459⟩,⟨Z1447,Z6824,Z1447,Z1447⟩,(R (R Z2458 u16 16) u44 44),Z3274⟩,⟨⟨Z678,(R Z4608 u56 56),Z678,Z678⟩,⟨(R u94 Z1643 94),(R (R Z7020 u44 44) u108 108),(R u94 Z1643 94),(R u94 Z1643 94)⟩,Z2679,Z3489⟩,⟨⟨Z1008,Z5061,Z1008,Z1008⟩,⟨(R u101 Z1941 101),(R (R Z7200 u16 16) u80 80),(R u101 Z1941 101),(R u101 Z1941 101)⟩,Z2847,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3809,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z5177,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R (R u40 (R (R (R Z2034 u8 8) u36 36) u38 38) 40) u56 56),(R (R Z7301 u16 16) u80 80),(R (R u40 (R (R (R Z2034 u8 8) u36 36) u38 38) 40) u56 56),(R (R u40 (R (R (R Z2034 u8 8) u36 36) u38 38) 40) u56 56)⟩,(R Z2908 u104 104)⟩,⟨⟨Z193,Z4088,Z193,Z193⟩,⟨Z1246,(R Z5734 u56 56),Z1246,Z1246⟩,⟨(R Z2350 u38 38),Z7736,(R Z2350 u38 38),(R Z2350 u38 38)⟩,(R u121 Z3150 121)⟩,⟨⟨Z512,Z4412,Z512,Z512⟩,⟨(R u94 Z1538 94),Z6877,(R u94 Z1538 94),(R u94 Z1538 94)⟩,(R u18 Z2560 18),Z3310⟩,⟨⟨(R Z747 u16 16),(R Z4696 u56 56),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1755,(R (R Z7070 u16 16) u80 80),Z1755,Z1755⟩,(R u37 Z2708 37),Z3575⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3858,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u94 Z1141 94),Z5328,(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨(R Z2141 u44 44),(R (R Z7444 u16 16) u80 80),(R Z2141 u44 44),(R Z2141 u44 44)⟩,(R u57 Z2947 57)⟩,⟨⟨Z300,Z4164,Z300,Z300⟩,⟨(R u91 Z1379 91),Z6738,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2389,(R (R Z7778 u44 44) u108 108),Z2389,Z2389⟩,(R u94 Z3200 94)⟩,⟨⟨(R Z589 u44 44),Z4496,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u27 Z1554 27),Z6913,(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z2598,Z3351⟩,⟨⟨(R u18 Z887 18),(R Z4787 u8 8),(R u18 Z887 18),(R u18 Z887 18)⟩,⟨Z1848,Z7131,Z1848,Z1848⟩,(R Z2778 u38 38),Z3632⟩⟩,⟨⟨⟨Z88,Z3882,Z88,Z88⟩,⟨Z1183,(R Z5399 u56 56),Z1183,Z1183⟩,⟨(R (R Z2193 u44 44) u59 59),(R (R (R (R Z7470 u16 16) u44 44) u80 80) u108 108),(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩,(R u121 Z2981 121)⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4252,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u27 Z1403 27),(R (R Z6783 u16 16) u80 80),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2424,(R (R Z7827 u44 44) u108 108),Z2424,Z2424⟩,Z3251⟩,⟨⟨Z643,(R Z4560 u36 36),Z643,Z643⟩,⟨(R u91 Z1592 91),Z6978,(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2647,Z3415⟩,⟨⟨(R u91 Z980 91),Z4937,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1894 101),Z7167,(R u101 Z1894 101),(R u101 Z1894 101)⟩,Z2819,Z3692⟩⟩,⟨⟨⟨Z141,(R Z4020 u8 8),Z141,Z141⟩,⟨(R (R Z1227 u8 8) u56 56),Z5529,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u101 Z2307 101),Z7643,(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3105⟩,⟨⟨Z473,Z4320,Z473,Z473⟩,⟨(R u94 Z1477 94),Z6843,(R u94 Z1477 94),(R u94 Z1477 94)⟩,(R (R Z2485 u80 80) u104 104),Z3283⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R Z4636 u56 56),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R Z1657 u80 80),Z7027,(R Z1657 u80 80),(R Z1657 u80 80)⟩,Z2684,Z3515⟩,⟨⟨Z1022,Z5079,Z1022,Z1022⟩,⟨(R u40 (R u37 Z1961 37) 40),Z7234,(R u40 (R u37 Z1961 37) 40),(R u40 (R u37 Z1961 37) 40)⟩,Z2854,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3816,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u18 Z1108 18),Z5235,(R u18 Z1108 18),(R u18 Z1108 18)⟩,⟨(R u57 Z2076 57),Z7365,(R u57 Z2076 57),(R u57 Z2076 57)⟩,(R u57 Z2917 57)⟩,⟨⟨Z247,Z4112,Z247,Z247⟩,⟨Z1250,(R Z5780 u36 36),Z1250,Z1250⟩,⟨(R Z2355 u38 38),(R (R Z7749 u44 44) u108 108),(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3166⟩,⟨⟨(R u91 Z541 91),(R Z4432 u36 36),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u94 Z1542 94),Z6891,(R u94 Z1542 94),(R u94 Z1542 94)⟩,Z2573,Z3314⟩,⟨⟨Z765,(R Z4712 u56 56),Z765,Z765⟩,⟨Z1762,(R (R Z7076 u16 16) u80 80),Z1762,Z1762⟩,(R u101 Z2734 101),Z3589⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3862,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1167,Z5355,Z1167,Z1167⟩,⟨Z2160,(R (R Z7449 u16 16) u80 80),Z2160,Z2160⟩,(R u57 Z2951 57)⟩,⟨⟨Z331,Z4180,Z331,Z331⟩,⟨(R u91 Z1388 91),Z6747,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2401,Z7787,Z2401,Z2401⟩,(R u94 Z3204 94)⟩,⟨⟨(R Z612 u80 80),Z4512,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u27 Z1564 27),Z6931,(R u27 Z1564 27),(R u27 Z1564 27)⟩,Z2621,Z3372⟩,⟨⟨(R u18 Z898 18),(R Z4797 u8 8),(R u18 Z898 18),(R u18 Z898 18)⟩,⟨(R (R Z1866 u104 104) u108 108),(R (R Z7138 u44 44) u108 108),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,Z2790,Z3639⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3980 u8 8),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u85 Z1190 85),Z5415,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R (R Z2217 u108 108) u123 123),(R (R Z7474 u16 16) u80 80),(R (R Z2217 u108 108) u123 123),(R (R Z2217 u108 108) u123 123)⟩,Z3070⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z4268,(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨(R u91 Z1423 91),(R (R Z6788 u16 16) u80 80),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2430,Z7834,Z2430,Z2430⟩,(R Z3262 u123 123)⟩,⟨⟨Z656,(R (R Z4576 u36 36) u56 56),Z656,Z656⟩,⟨Z1606,Z6997,Z1606,Z1606⟩,Z2662,Z3439⟩,⟨⟨(R u18 Z990 18),Z4979,(R u18 Z990 18),(R u18 Z990 18)⟩,⟨(R u101 Z1899 101),(R (R Z7190 u16 16) u80 80),(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R Z2829 u56 56),Z3708⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R (R Z4035 u8 8) u56 56),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1233,Z5590,Z1233,Z1233⟩,⟨(R u101 Z2316 101),Z7648,(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u57 Z3112 57)⟩,⟨⟨Z489,Z4344,Z489,Z489⟩,⟨(R u85 Z1493 85),(R (R Z6849 u44 44) u108 108),(R u85 Z1493 85),(R u85 Z1493 85)⟩,(R u57 Z2499 57),Z3295⟩,⟨⟨(R u94 Z705 94),Z4656,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z7032,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,Z2688,Z3540⟩,⟨⟨Z1034,Z5103,Z1034,Z1034⟩,⟨(R u37 Z1971 37),Z7259,(R u37 Z1971 37),(R u37 Z1971 37)⟩,Z2858,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3823,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u85 Z1124 85),Z5256,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u121 Z2102 121),(R (R Z7424 u16 16) u80 80),(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u121 Z2931 121)⟩,⟨⟨(R Z272 u38 38),Z4132,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R (R Z1330 u25 25) u30 30),(R Z5849 u56 56),(R (R Z1330 u25 25) u30 30),(R (R Z1330 u25 25) u30 30)⟩,⟨Z2371,Z7755,Z2371,Z2371⟩,(R Z3183 u30 30)⟩,⟨⟨(R u91 Z550 91),Z4452,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u94 Z1546 94),Z6896,(R u94 Z1546 94),(R u94 Z1546 94)⟩,Z2584,Z3321⟩,⟨⟨(R Z772 u80 80),Z4728,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1788 u36 36),(R (R Z7080 u16 16) u80 80),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u101 (R u85 Z2742 85) 101),Z3595⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3868,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1173,Z5361,Z1173,Z1173⟩,⟨(R Z2164 u108 108),(R (R (R (R Z7454 u16 16) u44 44) u80 80) u108 108),(R Z2164 u108 108),(R Z2164 u108 108)⟩,(R u121 Z2973 121)⟩,⟨⟨(R Z348 u69 69),Z4204,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u27 Z1395 27),(R (R Z6757 u44 44) u108 108),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2407,(R (R Z7819 u44 44) u108 108),Z2407,Z2407⟩,Z3231⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4528,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u27 Z1571 27),(R (R Z6940 u16 16) u80 80),(R u27 Z1571 27),(R u27 Z1571 27)⟩,Z2630,Z3378⟩,⟨⟨(R u18 Z907 18),(R (R Z4845 u8 8) u56 56),(R u18 Z907 18),(R u18 Z907 18)⟩,⟨(R u37 Z1879 37),(R (R Z7153 u44 44) u108 108),(R u37 Z1879 37),(R u37 Z1879 37)⟩,Z2797,Z3645⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3991 u8 8),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1201,Z5462,Z1201,Z1201⟩,⟨(R Z2222 u123 123),(R (R Z7479 u16 16) u80 80),(R Z2222 u123 123),(R Z2222 u123 123)⟩,(R (R Z3076 u44 44) u59 59)⟩,⟨⟨(R u65 Z434 65),Z4284,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 Z1427 91),(R (R Z6792 u16 16) u80 80),(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R u40 Z2437 40),Z3267⟩,⟨⟨(R Z669 u69 69),Z4596,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R (R Z1629 u16 16) u30 30),(R (R Z7016 u44 44) u108 108),(R (R Z1629 u16 16) u30 30),(R (R Z1629 u16 16) u30 30)⟩,Z2675,Z3456⟩,⟨⟨(R u18 Z1001 18),Z4996,(R u18 Z1001 18),(R u18 Z1001 18)⟩,⟨(R u101 Z1937 101),(R (R Z7196 u16 16) u80 80),(R u101 Z1937 101),(R u101 Z1937 101)⟩,Z2837,Z3719⟩⟩,⟨⟨⟨Z185,(R Z4044 u8 8),Z185,Z185⟩,⟨Z1237,Z5596,Z1237,Z1237⟩,⟨Z2325,(R (R Z7669 u44 44) u108 108),Z2325,Z2325⟩,(R u121 Z3132 121)⟩,⟨⟨Z501,Z4360,Z501,Z501⟩,⟨(R u94 Z1530 94),(R (R Z6865 u44 44) u108 108),(R u94 Z1530 94),(R u94 Z1530 94)⟩,(R u121 Z2529 121),Z3300⟩,⟨⟨Z715,Z4664,Z715,Z715⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z7046 u44 44) u108 108),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,Z2692,Z3551⟩,⟨⟨(R Z1041 u82 82),Z5130,(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨(R u101 Z1995 101),(R (R Z7274 u44 44) u108 108),(R u101 Z1995 101),(R u101 Z1995 101)⟩,Z2890,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3792,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5136,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u101 Z2000 101),(R (R Z7297 u16 16) u80 80),(R u101 Z2000 101),(R u101 Z2000 101)⟩,Z2900⟩,⟨⟨Z190,Z4076,Z190,Z190⟩,⟨Z1243,Z5695,Z1243,Z1243⟩,⟨Z2342,Z7678,Z2342,Z2342⟩,(R u121 Z3143 121)⟩,⟨⟨Z509,(R Z4384 u36 36),Z509,Z509⟩,⟨(R u94 Z1535 94),Z6870,(R u94 Z1535 94),(R u94 Z1535 94)⟩,(R u18 Z2554 18),Z3307⟩,⟨⟨Z739,Z4684,Z739,Z739⟩,⟨(R Z1737 u38 38),(R (R Z7061 u44 44) u108 108),(R Z1737 u38 38),(R Z1737 u38 38)⟩,Z2699,Z3570⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3835,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u94 Z1135 94),(R Z5323 u56 56),(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨Z2135,(R (R Z7430 u16 16) u80 80),Z2135,Z2135⟩,(R u121 Z2942 121)⟩,⟨⟨(R Z296 u69 69),(R Z4152 u36 36),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u27 Z1365 27),Z6726,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2382,Z7765,Z2382,Z2382⟩,(R u94 Z3197 94)⟩,⟨⟨Z560,Z4472,Z560,Z560⟩,⟨(R u94 Z1551 94),Z6907,(R u94 Z1551 94),(R u94 Z1551 94)⟩,(R Z2592 u82 82),Z3337⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R Z4784 u8 8),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1815,Z7113,Z1815,Z1815⟩,(R (R Z2774 u38 38) u56 56),Z3616⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3879,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u85 Z1178 85),Z5383,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R Z2169 u108 108),(R (R Z7460 u16 16) u80 80),(R Z2169 u108 108),(R Z2169 u108 108)⟩,(R u121 Z2978 121)⟩,⟨⟨Z382,(R Z4240 u56 56),Z382,Z382⟩,⟨(R u27 Z1400 27),(R (R Z6772 u44 44) u108 108),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2418,(R (R Z7824 u44 44) u108 108),Z2418,Z2418⟩,Z3245⟩,⟨⟨Z639,Z4548,Z639,Z639⟩,⟨(R u91 Z1586 91),(R (R Z6945 u16 16) u80 80),(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R Z2644 u123 123),Z3388⟩,⟨⟨(R u91 Z967 91),(R (R Z4898 u8 8) u56 56),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1890 101),Z7159,(R u101 Z1890 101),(R u101 Z1890 101)⟩,Z2804,Z3689⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4008 u8 8),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1224 u8 8) u56 56),Z5508,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u37 Z2291 37),(R (R Z7484 u16 16) u80 80),(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R (R Z3101 u108 108) u123 123)⟩,⟨⟨Z463,Z4304,Z463,Z463⟩,⟨(R (R (R Z1469 u21 21) u25 25) u30 30),Z6825,(R (R (R Z1469 u21 21) u25 25) u30 30),(R (R (R Z1469 u21 21) u25 25) u30 30)⟩,Z2464,Z3276⟩,⟨⟨Z680,Z4612,Z680,Z680⟩,⟨(R u94 Z1645 94),(R (R Z7021 u44 44) u108 108),(R u94 Z1645 94),(R u94 Z1645 94)⟩,Z2680,Z3491⟩,⟨⟨Z1009,Z5074,Z1009,Z1009⟩,⟨Z1958,(R (R Z7201 u16 16) u80 80),Z1958,Z1958⟩,Z2850,Z3742⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3810,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z5180,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R (R u40 (R (R Z2035 u8 8) u38 38) 40) u56 56),(R (R Z7303 u16 16) u80 80),(R (R u40 (R (R Z2035 u8 8) u38 38) 40) u56 56),(R (R u40 (R (R Z2035 u8 8) u38 38) 40) u56 56)⟩,(R Z2909 u104 104)⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z4100,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1247,(R (R Z5770 u36 36) u56 56),Z1247,Z1247⟩,⟨(R Z2351 u38 38),Z7737,(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3155⟩,⟨⟨(R u27 Z518 27),Z4416,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u94 Z1539 94),Z6879,(R u94 Z1539 94),(R u94 Z1539 94)⟩,Z2562,Z3311⟩,⟨⟨(R Z749 u16 16),Z4700,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1759,(R (R Z7072 u16 16) u80 80),Z1759,Z1759⟩,(R Z2722 u21 21),Z3577⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3859,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1148,Z5340,Z1148,Z1148⟩,⟨Z2148,(R (R (R (R Z7446 u16 16) u44 44) u80 80) u108 108),Z2148,Z2148⟩,(R u57 Z2948 57)⟩,⟨⟨(R Z322 u8 8),Z4168,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u91 Z1380 91),(R (R Z6741 u44 44) u108 108),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2392,(R (R Z7779 u44 44) u108 108),Z2392,Z2392⟩,Z3201⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R Z4500 u56 56),(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u27 Z1558 27),(R (R Z6917 u16 16) u80 80),(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z2600,Z3352⟩,⟨⟨(R u18 Z890 18),(R Z4788 u8 8),(R u18 Z890 18),(R u18 Z890 18)⟩,⟨Z1854,Z7133,Z1854,Z1854⟩,(R (R Z2779 u38 38) u56 56),Z3633⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3883,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1184,Z5400,Z1184,Z1184⟩,⟨(R (R Z2195 u44 44) u59 59),(R (R (R (R Z7471 u16 16) u44 44) u80 80) u108 108),(R (R Z2195 u44 44) u59 59),(R (R Z2195 u44 44) u59 59)⟩,(R u121 Z2982 121)⟩,⟨⟨(R Z402 u104 104),Z4256,(R Z402 u104 104),(R Z402 u104 104)⟩,⟨(R u27 Z1404 27),(R (R Z6784 u16 16) u80 80),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2427,(R (R Z7828 u44 44) u108 108),Z2427,Z2427⟩,(R Z3258 u123 123)⟩,⟨⟨Z644,(R Z4564 u36 36),Z644,Z644⟩,⟨(R u91 Z1596 91),Z6992,(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2649,Z3432⟩,⟨⟨(R u91 Z982 91),Z4940,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1895 101),Z7169,(R u101 Z1895 101),(R u101 Z1895 101)⟩,Z2821,Z3694⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R Z4024 u8 8),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1230,Z5567,Z1230,Z1230⟩,⟨(R u101 Z2310 101),(R (R Z7645 u44 44) u108 108),(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u57 Z3106 57)⟩,⟨⟨Z475,Z4328,Z475,Z475⟩,⟨(R u94 (R u85 Z1481 85) 94),Z6844,(R u94 (R u85 Z1481 85) 94),(R u94 (R u85 Z1481 85) 94)⟩,(R (R (R Z2486 u80 80) u104 104) u108 108),Z3292⟩,⟨⟨Z702,Z4640,Z702,Z702⟩,⟨Z1659,Z7028,Z1659,Z1659⟩,Z2685,Z3536⟩,⟨⟨Z1025,Z5081,Z1025,Z1025⟩,⟨(R u40 (R u37 Z1962 37) 40),(R (R Z7250 u44 44) u108 108),(R u40 (R u37 Z1962 37) 40),(R u40 (R u37 Z1962 37) 40)⟩,Z2855,Z3749⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3817,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1111,Z5251,Z1111,Z1111⟩,⟨(R u121 Z2093 121),(R (R Z7379 u44 44) u108 108),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u57 Z2923 57)⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z4116,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1251,Z5846,Z1251,Z1251⟩,⟨Z2366,(R (R Z7750 u44 44) u108 108),Z2366,Z2366⟩,Z3172⟩,⟨⟨(R u91 Z544 91),Z4436,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u94 Z1543 94),Z6892,(R u94 Z1543 94),(R u94 Z1543 94)⟩,Z2578,Z3316⟩,⟨⟨Z768,(R Z4716 u56 56),Z768,Z768⟩,⟨Z1763,(R (R Z7077 u16 16) u80 80),Z1763,Z1763⟩,(R u101 (R u85 Z2736 85) 101),Z3591⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3863,(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨Z1168,Z5356,Z1168,Z1168⟩,⟨Z2161,(R (R Z7450 u16 16) u80 80),Z2161,Z2161⟩,(R u57 Z2952 57)⟩,⟨⟨Z334,Z4184,Z334,Z334⟩,⟨(R u91 Z1390 91),(R (R Z6749 u16 16) u80 80),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2403,Z7789,Z2403,Z2403⟩,Z3205⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R Z4516 u36 36),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u27 Z1565 27),(R (R Z6936 u16 16) u80 80),(R u27 Z1565 27),(R u27 Z1565 27)⟩,Z2623,Z3373⟩,⟨⟨(R u18 Z901 18),(R Z4798 u8 8),(R u18 Z901 18),(R u18 Z901 18)⟩,⟨(R Z1867 u104 104),Z7140,(R Z1867 u104 104),(R Z1867 u104 104)⟩,Z2792,Z3641⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z3984 u8 8),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1193,Z5417,Z1193,Z1193⟩,⟨(R (R Z2219 u108 108) u123 123),(R (R Z7475 u16 16) u80 80),(R (R Z2219 u108 108) u123 123),(R (R Z2219 u108 108) u123 123)⟩,(R (R Z3073 u44 44) u59 59)⟩,⟨⟨Z406,Z4272,Z406,Z406⟩,⟨(R u91 Z1424 91),(R (R Z6789 u16 16) u80 80),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2432,Z7846,Z2432,Z2432⟩,(R Z3263 u123 123)⟩,⟨⟨(R Z665 u69 69),(R Z4580 u36 36),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1615,(R (R Z7002 u44 44) u108 108),Z1615,Z1615⟩,(R (R Z2670 u36 36) u56 56),Z3441⟩,⟨⟨(R u18 Z992 18),Z4990,(R u18 Z992 18),(R u18 Z992 18)⟩,⟨(R u101 Z1901 101),(R (R Z7192 u16 16) u80 80),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R Z2830 u56 56),Z3713⟩⟩,⟨⟨⟨Z172,(R (R Z4036 u8 8) u56 56),Z172,Z172⟩,⟨Z1234,Z5591,Z1234,Z1234⟩,⟨(R u101 Z2317 101),Z7655,(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u57 Z3117 57)⟩,⟨⟨Z497,Z4348,Z497,Z497⟩,⟨(R u94 Z1527 94),Z6851,(R u94 Z1527 94),(R u94 Z1527 94)⟩,(R u121 Z2516 121),Z3297⟩,⟨⟨Z706,(R Z4657 u56 56),Z706,Z706⟩,⟨(R u37 (R u1 Z1678 1) 37),Z7033,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,Z2689,Z3545⟩,⟨⟨Z1035,Z5108,Z1035,Z1035⟩,⟨(R u37 Z1972 37),Z7260,(R u37 Z1972 37),(R u37 Z1972 37)⟩,Z2886,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3824,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u85 Z1125 85),(R Z5294 u56 56),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u121 Z2106 121),(R (R Z7425 u16 16) u80 80),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 Z2932 121)⟩,⟨⟨Z287,Z4136,Z287,Z287⟩,⟨(R u94 Z1345 94),Z6715,(R u94 Z1345 94),(R u94 Z1345 94)⟩,⟨Z2376,Z7756,Z2376,Z2376⟩,(R u94 Z3188 94)⟩,⟨⟨(R u91 Z554 91),(R Z4456 u56 56),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u94 Z1547 94),Z6897,(R u94 Z1547 94),(R u94 Z1547 94)⟩,Z2588,Z3322⟩,⟨⟨(R Z773 u80 80),Z4732,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1811,(R (R Z7081 u16 16) u80 80),Z1811,Z1811⟩,(R u101 (R u85 Z2745 85) 101),Z3596⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3873,(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨(R Z1174 u21 21),(R Z5375 u36 36),(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R Z2165 u108 108),(R (R Z7455 u16 16) u80 80),(R Z2165 u108 108),(R Z2165 u108 108)⟩,(R u121 Z2974 121)⟩,⟨⟨(R Z349 u69 69),Z4208,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u27 Z1396 27),Z6759,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2411,(R (R Z7820 u44 44) u108 108),Z2411,Z2411⟩,(R Z3232 u59 59)⟩,⟨⟨Z618,Z4532,Z618,Z618⟩,⟨(R u27 Z1572 27),(R (R Z6941 u16 16) u80 80),(R u27 Z1572 27),(R u27 Z1572 27)⟩,Z2632,Z3380⟩,⟨⟨Z936,(R (R Z4862 u8 8) u36 36),Z936,Z936⟩,⟨(R u37 Z1880 37),(R (R Z7154 u44 44) u108 108),(R u37 Z1880 37),(R u37 Z1880 37)⟩,Z2800,Z3651⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3992 u8 8),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1202,Z5463,Z1202,Z1202⟩,⟨Z2276,(R (R Z7480 u16 16) u80 80),Z2276,Z2276⟩,Z3089⟩,⟨⟨(R u65 Z437 65),Z4288,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u91 Z1428 91),Z6819,(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2438,Z3268⟩,⟨⟨(R Z670 u69 69),Z4597,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R (R Z1630 u16 16) u30 30),(R (R Z7017 u44 44) u108 108),(R (R Z1630 u16 16) u30 30),(R (R Z1630 u16 16) u30 30)⟩,Z2676,Z3460⟩,⟨⟨(R u18 Z1002 18),Z4997,(R u18 Z1002 18),(R u18 Z1002 18)⟩,⟨(R u101 Z1938 101),(R (R Z7197 u16 16) u80 80),(R u101 Z1938 101),(R u101 Z1938 101)⟩,Z2839,Z3721⟩⟩,⟨⟨⟨Z186,(R Z4048 u8 8),Z186,Z186⟩,⟨Z1239,Z5682,Z1239,Z1239⟩,⟨Z2329,(R (R Z7670 u44 44) u108 108),Z2329,Z2329⟩,(R u121 Z3136 121)⟩,⟨⟨Z504,Z4364,Z504,Z504⟩,⟨(R u94 Z1531 94),(R (R Z6866 u44 44) u108 108),(R u94 Z1531 94),(R u94 Z1531 94)⟩,Z2537,Z3301⟩,⟨⟨(R u94 Z716 94),Z4668,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z7049,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,Z2693,Z3563⟩,⟨⟨(R u85 Z1069 85),Z5131,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R u101 Z1996 101),(R (R Z7275 u44 44) u108 108),(R u101 Z1996 101),(R u101 Z1996 101)⟩,Z2892,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3794,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z5173,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R (R u40 (R (R Z2032 u36 36) u38 38) 40) u56 56),(R (R Z7298 u16 16) u80 80),(R (R u40 (R (R Z2032 u36 36) u38 38) 40) u56 56),(R (R u40 (R (R Z2032 u36 36) u38 38) 40) u56 56)⟩,Z2903⟩,⟨⟨Z191,Z4080,Z191,Z191⟩,⟨Z1244,Z5699,Z1244,Z1244⟩,⟨Z2345,Z7680,Z2345,Z2345⟩,(R u121 Z3144 121)⟩,⟨⟨Z510,Z4400,Z510,Z510⟩,⟨(R u94 Z1536 94),Z6873,(R u94 Z1536 94),(R u94 Z1536 94)⟩,(R u18 Z2557 18),Z3308⟩,⟨⟨Z742,Z4688,Z742,Z742⟩,⟨Z1749,Z7065,Z1749,Z1749⟩,Z2700,Z3572⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3841,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u94 Z1136 94),Z5325,(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨(R Z2138 u44 44),(R (R Z7431 u16 16) u80 80),(R Z2138 u44 44),(R Z2138 u44 44)⟩,(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩,⟨⟨(R Z297 u69 69),Z4156,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u27 Z1372 27),Z6727,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2386,(R (R Z7776 u44 44) u108 108),Z2386,Z2386⟩,Z3198⟩,⟨⟨Z565,(R Z4476 u36 36),Z565,Z565⟩,⟨(R u94 Z1552 94),(R (R Z6910 u44 44) u108 108),(R u94 Z1552 94),(R u94 Z1552 94)⟩,(R Z2593 u82 82),Z3339⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R Z4785 u8 8),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1817,Z7128,Z1817,Z1817⟩,(R (R Z2776 u38 38) u56 56),Z3619⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3880,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1180,Z5388,Z1180,Z1180⟩,⟨Z2170,(R (R (R (R Z7468 u16 16) u44 44) u80 80) u108 108),Z2170,Z2170⟩,(R u121 Z2979 121)⟩,⟨⟨Z385,Z4244,Z385,Z385⟩,⟨(R u27 Z1401 27),Z6774,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2420,(R (R Z7825 u44 44) u108 108),Z2420,Z2420⟩,Z3246⟩,⟨⟨Z640,Z4552,Z640,Z640⟩,⟨(R u91 Z1590 91),Z6972,(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R Z2645 u123 123),Z3390⟩,⟨⟨(R u91 Z971 91),Z4909,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1891 101),Z7161,(R u101 Z1891 101),(R u101 Z1891 101)⟩,Z2805,Z3690⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4012 u8 8) u36 36),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1225 u8 8) u56 56),Z5509,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨Z2299,(R (R Z7485 u16 16) u80 80),Z2299,Z2299⟩,(R (R Z3102 u108 108) u123 123)⟩,⟨⟨Z471,Z4308,Z471,Z471⟩,⟨(R (R Z1470 u25 25) u30 30),Z6839,(R (R Z1470 u25 25) u30 30),(R (R Z1470 u25 25) u30 30)⟩,(R (R Z2482 u104 104) u108 108),Z3277⟩,⟨⟨Z689,Z4616,Z689,Z689⟩,⟨(R u94 Z1647 94),Z7023,(R u94 Z1647 94),(R u94 Z1647 94)⟩,Z2681,Z3495⟩,⟨⟨Z1014,Z5076,Z1014,Z1014⟩,⟨(R u40 (R u37 Z1959 37) 40),(R (R Z7231 u44 44) u108 108),(R u40 (R u37 Z1959 37) 40),(R u40 (R u37 Z1959 37) 40)⟩,Z2852,Z3743⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3811,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1095,Z5190,Z1095,Z1095⟩,⟨(R (R u40 (R (R (R Z2037 u8 8) u36 36) u38 38) 40) u56 56),(R (R Z7304 u16 16) u80 80),(R (R u40 (R (R (R Z2037 u8 8) u36 36) u38 38) 40) u56 56),(R (R u40 (R (R (R Z2037 u8 8) u36 36) u38 38) 40) u56 56)⟩,(R Z2910 u104 104)⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z4104,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1248,(R Z5774 u36 36),Z1248,Z1248⟩,⟨(R Z2353 u38 38),Z7740,(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3158⟩,⟨⟨(R u27 Z522 27),Z4424,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u94 Z1540 94),Z6880,(R u94 Z1540 94),(R u94 Z1540 94)⟩,Z2568,Z3312⟩,⟨⟨Z761,Z4704,Z761,Z761⟩,⟨Z1760,(R (R Z7073 u16 16) u80 80),Z1760,Z1760⟩,(R u101 Z2729 101),Z3578⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3860,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨Z1154,(R Z5342 u36 36),Z1154,Z1154⟩,⟨Z2150,(R (R Z7447 u16 16) u80 80),Z2150,Z2150⟩,(R u57 Z2949 57)⟩,⟨⟨(R Z323 u8 8),Z4172,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u91 Z1381 91),Z6742,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2395,(R (R Z7781 u44 44) u108 108),Z2395,Z2395⟩,(R u94 Z3202 94)⟩,⟨⟨Z593,Z4504,Z593,Z593⟩,⟨(R u27 Z1559 27),Z6922,(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R Z2616 u59 59),Z3353⟩,⟨⟨(R u18 Z894 18),(R Z4792 u8 8),(R u18 Z894 18),(R u18 Z894 18)⟩,⟨Z1860,Z7134,Z1860,Z1860⟩,Z2781,Z3635⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3886,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u85 Z1186 85),Z5401,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z2207,(R (R (R (R Z7472 u16 16) u44 44) u80 80) u108 108),Z2207,Z2207⟩,Z2998⟩,⟨⟨(R (R Z403 u80 80) u104 104),Z4260,(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨(R u91 Z1421 91),(R (R (R (R Z6786 u16 16) u44 44) u80 80) u108 108),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2428,(R (R Z7830 u44 44) u108 108),Z2428,Z2428⟩,(R Z3259 u123 123)⟩,⟨⟨Z647,(R Z4568 u36 36),Z647,Z647⟩,⟨(R u91 Z1597 91),(R (R Z6994 u44 44) u108 108),(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2651,Z3433⟩,⟨⟨Z985,Z4945,Z985,Z985⟩,⟨(R u101 Z1896 101),(R (R Z7173 u16 16) u80 80),(R u101 Z1896 101),(R u101 Z1896 101)⟩,Z2824,Z3696⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R Z4028 u8 8),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1231,(R Z5588 u36 36),Z1231,Z1231⟩,⟨(R u101 Z2311 101),Z7646,(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u57 Z3110 57)⟩,⟨⟨Z478,(R Z4332 u36 36),Z478,Z478⟩,⟨(R u94 (R u85 Z1482 85) 94),Z6846,(R u94 (R u85 Z1482 85) 94),(R u94 (R u85 Z1482 85) 94)⟩,(R (R (R Z2487 u80 80) u104 104) u108 108),Z3293⟩,⟨⟨(R u94 Z703 94),Z4644,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z7029,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,Z2686,Z3538⟩,⟨⟨Z1032,Z5085,Z1032,Z1032⟩,⟨(R u37 Z1969 37),Z7251,(R u37 Z1969 37),(R u37 Z1969 37)⟩,Z2856,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3818,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u18 Z1114 18),Z5253,(R u18 Z1114 18),(R u18 Z1114 18)⟩,⟨(R u121 Z2096 121),(R (R Z7380 u44 44) u108 108),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u57 Z2924 57)⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z4120,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1253,(R Z5847 u56 56),Z1253,Z1253⟩,⟨Z2367,(R (R Z7751 u44 44) u108 108),Z2367,Z2367⟩,(R Z3180 u30 30)⟩,⟨⟨(R u91 Z546 91),Z4444,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u94 Z1544 94),(R (R Z6894 u44 44) u108 108),(R u94 Z1544 94),(R u94 Z1544 94)⟩,Z2579,Z3317⟩,⟨⟨Z770,(R Z4720 u56 56),Z770,Z770⟩,⟨Z1765,(R (R Z7078 u16 16) u80 80),Z1765,Z1765⟩,(R u101 Z2738 101),Z3593⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3864,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1169 u21 21),Z5358,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨Z2162,(R (R Z7451 u16 16) u80 80),Z2162,Z2162⟩,(R u57 Z2953 57)⟩,⟨⟨Z335,Z4188,Z335,Z335⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z6752,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨Z2404,Z7790,Z2404,Z2404⟩,Z3211⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4520,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u27 Z1566 27),(R (R Z6937 u16 16) u80 80),(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2626,Z3375⟩,⟨⟨(R u18 Z904 18),(R (R Z4809 u8 8) u56 56),(R u18 Z904 18),(R u18 Z904 18)⟩,⟨(R (R Z1869 u104 104) u108 108),Z7141,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,Z2794,Z3642⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z3987 u8 8),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1194,(R Z5427 u56 56),Z1194,Z1194⟩,⟨(R (R Z2220 u108 108) u123 123),(R (R Z7476 u16 16) u80 80),(R (R Z2220 u108 108) u123 123),(R (R Z2220 u108 108) u123 123)⟩,(R Z3074 u59 59)⟩,⟨⟨(R u1 Z411 1),(R Z4276 u36 36),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u91 Z1425 91),(R (R Z6790 u16 16) u80 80),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2434,Z7847,Z2434,Z2434⟩,Z3264⟩,⟨⟨(R Z666 u69 69),(R Z4584 u36 36),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R (R Z1627 u16 16) u30 30),Z7005,(R (R Z1627 u16 16) u30 30),(R (R Z1627 u16 16) u30 30)⟩,(R Z2671 u36 36),Z3443⟩,⟨⟨Z999,Z4993,Z999,Z999⟩,⟨(R u101 (R Z1904 u69 69) 101),(R (R Z7193 u16 16) u80 80),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,(R Z2831 u56 56),Z3716⟩⟩,⟨⟨⟨Z183,(R Z4039 u8 8),Z183,Z183⟩,⟨Z1235,Z5593,Z1235,Z1235⟩,⟨(R u101 Z2320 101),Z7656,(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u57 Z3118 57)⟩,⟨⟨Z498,Z4352,Z498,Z498⟩,⟨(R u94 Z1528 94),(R (R Z6863 u44 44) u108 108),(R u94 Z1528 94),(R u94 Z1528 94)⟩,(R u121 Z2523 121),Z3298⟩,⟨⟨(R u94 Z707 94),(R Z4659 u56 56),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z7038 u16 16) u80 80),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,Z2690,Z3546⟩,⟨⟨(R Z1037 u82 82),Z5115,(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨(R u37 Z1973 37),Z7261,(R u37 Z1973 37),(R u37 Z1973 37)⟩,Z2887,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3825,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u94 (R u85 Z1129 85) 94),Z5313,(R u94 (R u85 Z1129 85) 94),(R u94 (R u85 Z1129 85) 94)⟩,⟨Z2112,(R (R (R (R Z7427 u16 16) u44 44) u80 80) u108 108),Z2112,Z2112⟩,(R u121 Z2933 121)⟩,⟨⟨Z289,Z4140,Z289,Z289⟩,⟨(R u94 Z1352 94),Z6719,(R u94 Z1352 94),(R u94 Z1352 94)⟩,⟨Z2377,Z7758,Z2377,Z2377⟩,Z3192⟩,⟨⟨(R u91 Z555 91),Z4460,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u94 Z1548 94),Z6898,(R u94 Z1548 94),(R u94 Z1548 94)⟩,(R Z2589 u82 82),Z3326⟩,⟨⟨(R Z774 u80 80),(R Z4752 u8 8),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1812,Z7108,Z1812,Z1812⟩,(R u101 (R u85 Z2746 85) 101),Z3613⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3874,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u85 Z1175 85),(R Z5376 u36 36),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R Z2166 u108 108),(R (R Z7456 u16 16) u80 80),(R Z2166 u108 108),(R Z2166 u108 108)⟩,(R u121 Z2975 121)⟩,⟨⟨(R Z350 u69 69),Z4212,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u27 Z1397 27),Z6760,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2414,(R (R Z7821 u44 44) u108 108),Z2414,Z2414⟩,(R Z3233 u59 59)⟩,⟨⟨Z619,Z4536,Z619,Z619⟩,⟨(R u91 Z1580 91),(R (R Z6942 u16 16) u80 80),(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2639,Z3382⟩,⟨⟨(R u27 Z941 27),(R (R Z4885 u8 8) u56 56),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1885 37),(R (R Z7155 u44 44) u108 108),(R u37 Z1885 37),(R u37 Z1885 37)⟩,Z2801,Z3661⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3996 u8 8),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1203,(R Z5490 u56 56),Z1203,Z1203⟩,⟨(R u37 Z2278 37),(R (R Z7481 u16 16) u80 80),(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3096⟩,⟨⟨(R u65 Z441 65),Z4292,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u91 Z1429 91),(R (R Z6822 u44 44) u108 108),(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R u40 Z2443 40),Z3270⟩,⟨⟨Z671,Z4600,Z671,Z671⟩,⟨(R (R Z1632 u16 16) u30 30),(R (R Z7018 u44 44) u108 108),(R (R Z1632 u16 16) u30 30),(R (R Z1632 u16 16) u30 30)⟩,Z2677,Z3463⟩,⟨⟨(R u18 Z1003 18),Z4999,(R u18 Z1003 18),(R u18 Z1003 18)⟩,⟨(R u101 Z1939 101),(R (R Z7198 u16 16) u80 80),(R u101 Z1939 101),(R u101 Z1939 101)⟩,Z2840,Z3722⟩⟩,⟨⟨⟨Z187,Z4052,Z187,Z187⟩,⟨Z1240,Z5684,Z1240,Z1240⟩,⟨Z2332,(R (R Z7671 u44 44) u108 108),Z2332,Z2332⟩,(R u121 Z3137 121)⟩,⟨⟨Z506,Z4368,Z506,Z506⟩,⟨(R u94 Z1532 94),(R (R Z6867 u44 44) u108 108),(R u94 Z1532 94),(R u94 Z1532 94)⟩,Z2541,Z3303⟩,⟨⟨(R u94 Z717 94),Z4672,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨Z1712,Z7051,Z1712,Z1712⟩,Z2695,Z3564⟩,⟨⟨(R u85 Z1070 85),Z5132,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u101 Z1997 101),Z7280,(R u101 Z1997 101),(R u101 Z1997 101)⟩,Z2894,Z3784⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24705 ok24705)

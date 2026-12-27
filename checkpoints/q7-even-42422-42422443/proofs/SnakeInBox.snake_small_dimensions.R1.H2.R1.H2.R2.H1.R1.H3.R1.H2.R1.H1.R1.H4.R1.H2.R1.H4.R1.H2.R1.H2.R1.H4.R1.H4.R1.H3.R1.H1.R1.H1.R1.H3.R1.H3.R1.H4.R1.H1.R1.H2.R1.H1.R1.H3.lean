import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s27676 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457381) (lf 57349) (lf 57349)) (node (lf 8412526040113757855906) (lf 8855301930079440338968) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 17114325179) (lf 1062947930162167856) (lf 17114325179) (lf 17114325179)) (node (lf 140203907735787) (lf 8781713125362212110384) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1206980094170578948) (lf 1135014318951071772) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 11611185293) (lf 9297996775047603634216) (lf 11611185293) (lf 11611185293)) (node (lf 1827023) (lf 6936714436824497684488) (lf 1827023) (lf 1827023)) (lf 16980549861)) (node (node (lf 10268893321) (lf 1080981571400237142) (lf 10268893321) (lf 10268893321)) (node (lf 1482931) (lf 9298239982621621616704) (lf 1482931) (lf 1482931)) (node (lf 16980386011) (lf 8781532961585907662860) (lf 16980386011) (lf 16980386011)) (lf 9445881518900173848766)) (node (node (lf 105014032031887) (lf 126455112319016) (lf 105014032031887) (lf 105014032031887)) (node (lf 9224227824150620029082) (lf 792711603165724686) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 130307497435301) (lf 122056126218266) (lf 130307497435301) (lf 130307497435301)) (lf 3211535))) (node (node (node (lf 1089541) (lf 3391859) (lf 1089541) (lf 1089541)) (node (lf 15503515783) (lf 7895918118056491204636) (lf 15503515783) (lf 15503515783)) (node (lf 106115557171377) (lf 1112519962998456388) (lf 106115557171377) (lf 106115557171377)) (node (lf 70926084202545) (lf 8781713136357328388164) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 96217938911367) (lf 878307491996762156) (lf 96217938911367) (lf 96217938911367)) (node (lf 11879702695) (lf 9150666016837537234984) (lf 11879702695) (lf 11879702695)) (node (lf 5704933395) (lf 8707745983091911983112) (lf 5704933395) (lf 5704933395)) (lf 140754200477940)) (node (node (lf 102815008776339) (lf 1144046259834699888) (lf 102815008776339) (lf 102815008776339)) (node (lf 93696104730989123072213014) (lf 9150593984532266614870) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 53332690001951) (lf 8781343811501069385742) (lf 53332690001951) (lf 53332690001951)) (lf 70926889525345)) (node (node (lf 53330676293661) (lf 105565196386356) (lf 53330676293661) (lf 53330676293661)) (node (lf 68723839311901) (lf 738675009270349850) (lf 68723839311901) (lf 68723839311901)) (node (lf 7449976939) (lf 96767761055776) (lf 7449976939) (lf 7449976939)) (lf 3227941))) (node (node (node (lf 13221798021) (lf 13087473688) (lf 13221798021) (lf 13221798021)) (node (lf 828755251310133384) (lf 8412553052910864777244) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1728707) (lf 17181335680) (lf 1728707) (lf 1728707)) (lf 1007715)) (node (node (lf 12147990675) (lf 1135014320561684532) (lf 12147990675) (lf 12147990675)) (node (lf 62125695688749) (lf 7896161321232462676012) (lf 62125695688749) (lf 62125695688749)) (node (lf 2007253) (lf 8191048000041778364428) (lf 2007253) (lf 2007253)) (lf 17114816699)) (node (node (lf 10805813403) (lf 136349643374616) (lf 10805813403) (lf 10805813403)) (node (lf 1515577) (lf 1112466082901360648) (lf 1515577) (lf 1515577)) (node (lf 9371950412022486253726) (lf 122055320911886) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 141304224751841)) (node (node (lf 864779649745649816) (lf 15034024032) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 139100906021021) (lf 1112485875721568288) (lf 139100906021021) (lf 139100906021021)) (node (lf 62129722662957) (lf 8191147092427720228900) (lf 62129722662957) (lf 62129722662957)) (lf 3359035))) (node (node (node (lf 1188972293469052934) (lf 16913031292) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 1417261) (lf 9298239962830412316700) (lf 1417261) (lf 1417261)) (node (lf 876623) (lf 8781289765007005958152) (lf 876623) (lf 876623)) (lf 1728691)) (node (node (lf 5838675991) (lf 1116999922857476160) (lf 5838675991) (lf 5838675991)) (node (lf 132503030849705) (lf 7084387489496965791790) (lf 132503030849705) (lf 132503030849705)) (node (lf 8120967253) (lf 8707601870102859120652) (lf 8120967253) (lf 8120967253)) (lf 17249050813)) (node (node (lf 1302559) (lf 13423067166) (lf 1302559) (lf 1302559)) (node (lf 16711688377) (lf 806232303625043980) (lf 16711688377) (lf 16711688377)) (node (lf 6913040483) (lf 90170288537626) (lf 6913040483) (lf 6913040483)) (lf 3252619)) (node (node (lf 55528894308389) (lf 139653010145376) (lf 55528894308389) (lf 55528894308389)) (node (lf 1564735) (lf 882803944261713956) (lf 1564735) (lf 1564735)) (node (lf 139104127590573) (lf 140748495257636) (lf 139104127590573) (lf 139104127590573)) (lf 3227975)))) (node (node (node (node (lf 9518673074317735018500) (lf 3178861) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 8412526040113757855876) (lf 1008916277895102488) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1581121) (lf 12616958003) (lf 1581121) (lf 1581121)) (node (lf 140203907735759) (lf 122058407919676) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 95118293049477) (lf 1144021518340046878) (lf 95118293049477) (lf 95118293049477)) (node (lf 15906218125) (lf 1135017068535447592) (lf 15906218125) (lf 15906218125)) (node (lf 14966972559) (lf 8707601867903835865096) (lf 14966972559) (lf 14966972559)) (lf 16443547829)) (node (node (lf 828750302635278472) (lf 1117015865977405536) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1482805) (lf 1008923977697722454) (lf 1482805) (lf 1482805)) (node (lf 16980336797) (lf 8781650055176219508748) (lf 16980336797) (lf 16980336797)) (lf 70927023841393)) (node (node (lf 7010483411371519295630) (lf 98967589650476) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 35738222026781) (lf 999897533097164814) (lf 35738222026781) (lf 35738222026781)) (node (lf 1062975421309026468) (lf 129752707727386) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3326223))) (node (node (node (lf 2483134469) (lf 3408249) (lf 2483134469) (lf 2483134469)) (node (lf 10920724719606218145828) (lf 8412471988117571960860) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 141300197728417) (lf 16577708126) (lf 141300197728417) (lf 141300197728417)) (node (lf 141303419363565) (lf 140752387571806) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 113261375897743) (lf 878307492130979886) (lf 113261375897743) (lf 113261375897743)) (node (lf 97318524477583) (lf 8264952087519248678956) (lf 97318524477583) (lf 97318524477583)) (node (lf 14698602707) (lf 8707863076682223829000) (lf 14698602707) (lf 14698602707)) (lf 140754200477880)) (node (node (lf 981886983952629915) (lf 85772107743256) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1515671) (lf 9298240000213807661152) (lf 1515671) (lf 1515671)) (node (lf 105785658228184424664186958) (lf 87970459942926) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 70926621089857)) (node (node (lf 10625756967207516225564) (lf 138550948364346) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 95507501207548606221221916) (lf 846775146571595802) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 15906726115) (lf 8191237162221244547104) (lf 15906726115) (lf 15906726115)) (lf 3178801))) (node (node (node (lf 2617319431) (lf 13087653934) (lf 2617319431) (lf 2617319431)) (node (lf 15772016813) (lf 1135017067730141212) (lf 15772016813) (lf 15772016813)) (node (lf 178127595151364) (lf 6051162634893771505672) (lf 178127595151364) (lf 178127595151364)) (lf 2007267)) (node (node (lf 12147990681) (lf 954870335869190202) (lf 12147990681) (lf 12147990681)) (node (lf 35737416605737) (lf 8412724198492798189612) (lf 35737416605737) (lf 35737416605737)) (node (lf 6376054867) (lf 9445426597056309575692) (lf 6376054867) (lf 6376054867)) (lf 70926889607277)) (node (node (lf 10537361549) (lf 105563585773596) (lf 10537361549) (lf 10537361549)) (node (lf 8120639541) (lf 1112492471180820488) (lf 8120639541) (lf 8120639541)) (node (lf 70925010329633) (lf 129751902421006) (lf 70925010329633) (lf 70925010329633)) (lf 141304224555201)) (node (node (lf 1008911880453062808) (lf 17047289982) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 106115557073053) (lf 10737836064) (lf 106115557073053) (lf 106115557073053)) (node (lf 13429734148749317144620) (lf 7231970443788607258660) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3309885))) (node (node (node (lf 92919001325701) (lf 954870333587488792) (lf 92919001325701) (lf 92919001325701)) (node (lf 33538393350157) (lf 9371702681051725103134) (lf 33538393350157) (lf 33538393350157)) (node (lf 1925327) (lf 6936669400828223897608) (lf 1925327) (lf 1925327)) (lf 8121131109)) (node (node (lf 10671562903) (lf 117661167542358) (lf 10671562903) (lf 10671562903)) (node (lf 132504104607917) (lf 9298023803242437673012) (lf 132504104607917) (lf 132504104607917)) (node (lf 1794139) (lf 7231916387398939181068) (lf 1794139) (lf 1794139)) (lf 16980484285)) (node (node (lf 52228882915351) (lf 131951999451166) (lf 52228882915351) (lf 52228882915351)) (node (lf 9150449853405299277976) (lf 1112485874379390988) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 15504007331) (lf 7231916395095520575514) (lf 15504007331) (lf 15504007331)) (lf 3178761)) (node (node (lf 88255274414894044026257412) (lf 138554572243056) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8523358271) (lf 11006828580) (lf 8523358271) (lf 8523358271)) (node (lf 1135037413930598572) (lf 103365904662576) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3195211)))) (node (node (node (node (lf 1597573) (lf 3309933) (lf 1597573) (lf 1597573)) (node (lf 11342766243) (lf 8265096191712208519192) (lf 11342766243) (lf 11342766243)) (node (lf 70922862469153) (lf 1071960072789655603) (lf 70922862469153) (lf 70922862469153)) (node (lf 9372026984762366017710) (lf 140750105870396) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 11544002701) (lf 1008913530189774888) (lf 11544002701) (lf 11544002701)) (node (lf 130304812916909) (lf 8855392010868080934952) (lf 130304812916909) (lf 130304812916909)) (node (lf 16175079631) (lf 8191147077034557440008) (lf 16175079631) (lf 16175079631)) (lf 1040503)) (node (node (lf 50029859676187) (lf 1117018065000661092) (lf 50029859676187) (lf 50029859676187)) (node (lf 103916265447589) (lf 1117015866312949856) (lf 103916265447589) (lf 103916265447589)) (node (lf 16980287645) (lf 140746884644876) (lf 16980287645) (lf 16980287645)) (lf 70927023808609)) (node (node (lf 8191210140627843072142) (lf 117659287601196) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 68723570860085) (lf 16577052686) (lf 68723570860085) (lf 68723570860085)) (node (lf 1892455) (lf 9445795899922336022554) (lf 1892455) (lf 1892455)) (lf 3244315))) (node (node (node (lf 1122437) (lf 3219847) (lf 1122437) (lf 1122437)) (node (lf 97318121824393) (lf 7822194192156302082076) (lf 97318121824393) (lf 97318121824393)) (node (lf 141300197630113) (lf 15839158380) (lf 141300197630113) (lf 141300197630113)) (node (lf 141303419363505) (lf 140753327095916) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1269907) (lf 1144021519413788718) (lf 1269907) (lf 1269907)) (node (lf 16040452263) (lf 7084387488397454164012) (lf 16040452263) (lf 16040452263)) (node (lf 1744981) (lf 140746616209416) (lf 1744981) (lf 1744981)) (lf 8523833435)) (node (node (lf 18143888236557) (lf 95667712540696) (lf 18143888236557) (lf 18143888236557)) (node (lf 1466519) (lf 9298276037806919712880) (lf 1466519) (lf 1466519)) (node (lf 123710025162911) (lf 90169483231246) (lf 123710025162911) (lf 123710025162911)) (lf 141304359002361)) (node (node (lf 106113677910173) (lf 123158187999296) (lf 106113677910173) (lf 106113677910173)) (node (lf 95509714830349899516968988) (lf 16577151002) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 16846282987) (lf 9445615759235775758368) (lf 16846282987) (lf 16846282987)) (lf 3375413))) (node (node (node (lf 10134560903) (lf 1638595) (lf 10134560903) (lf 10134560903)) (node (lf 15772016803) (lf 9371909845535072895004) (lf 15772016803) (lf 15772016803)) (node (lf 954873085387358340) (lf 76974940848136) (lf 954873085387358340) (lf 954873085387358340)) (lf 2023651)) (node (node (lf 14295670941) (lf 1144021520219095098) (lf 14295670941) (lf 14295670941)) (node (lf 11215908654132681343016) (lf 8486529189186280128556) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 135254360342678) (lf 87970325725196) (lf 135254360342678) (lf 135254360342678)) (lf 17249050875)) (node (node (lf 1319069) (lf 123155772080156) (lf 1319069) (lf 1319069)) (node (lf 3825541145) (lf 1062947927477813256) (lf 3825541145) (lf 3825541145)) (node (lf 17248821471) (lf 9445795893325266255886) (lf 17248821471) (lf 17248821471)) (lf 141303419248833)) (node (node (lf 1368227) (lf 123159664394326) (lf 1368227) (lf 1368227)) (node (lf 139100905971869) (lf 1062947929088426016) (lf 139100905971869) (lf 139100905971869)) (node (lf 132507057873125) (lf 107763145932836) (lf 132507057873125) (lf 132507057873125)) (lf 3440961))) (node (node (node (lf 900812293645844612) (lf 1116999920173121560) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 59927477723173) (lf 8412490003615593103390) (lf 59927477723173) (lf 59927477723173)) (node (lf 128657491869890) (lf 8707556831907562078216) (lf 128657491869890) (lf 128657491869890)) (lf 8389566549)) (node (node (lf 14429642899) (lf 136352865214584) (lf 14429642899) (lf 14429642899)) (node (lf 1080969475564880044) (lf 963880284305670208) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 2056411) (lf 8781442889593360089100) (lf 2056411) (lf 2056411)) (lf 115457138711704186634747966)) (node (node (lf 88521357615247) (lf 94569274638376) (lf 88521357615247) (lf 88521357615247)) (node (lf 11585104751532957909018) (lf 1062947927746248716) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 13134604257418382426180) (lf 7231970438291049119770) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3326217)) (node (node (lf 125906229436579) (lf 139654889193596) (lf 125906229436579) (lf 125906229436579)) (node (lf 4228243487) (lf 846773490995847216) (lf 4228243487) (lf 4228243487)) (node (lf 69826572574823) (lf 8707746005082144538672) (lf 69826572574823) (lf 69826572574823)) (lf 3211615)))) (node (node (node (node (lf 1335443) (lf 3309935) (lf 1335443) (lf 1335443)) (node (lf 11745419427) (lf 8412679151501408124952) (lf 11745419427) (lf 11745419427)) (node (lf 141300197744829) (lf 13154803780) (lf 141300197744829) (lf 141300197744829)) (node (lf 9372022478413690945710) (lf 9445732872617296904260) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 9961593097067773902854) (lf 1116999921246863400) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 1433647) (lf 9150548923247225389096) (lf 1433647) (lf 1433647)) (node (lf 16107815112) (lf 103363220307976) (lf 16107815112) (lf 16107815112)) (lf 2089207)) (node (node (lf 85232590957989897477251082) (lf 1117019164512288870) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 134702859460773) (lf 9150548947436481200212) (lf 134702859460773) (lf 134702859460773)) (node (lf 138553096568988) (lf 7231817309306648477710) (lf 138553096568988) (lf 138553096568988)) (lf 70927023611969)) (node (node (lf 35736342749213) (lf 139649520484396) (lf 35736342749213) (lf 35736342749213)) (node (lf 35738221977629) (lf 720660606197432346) (lf 35738221977629) (lf 35738221977629)) (node (lf 135255434215590) (lf 8707601881097975398432) (lf 135255434215590) (lf 135255434215590)) (lf 3359007))) (node (node (node (lf 11074117765) (lf 3383707) (lf 11074117765) (lf 11074117765)) (node (lf 101716705222793) (lf 9371720694350722990108) (lf 101716705222793) (lf 101716705222793)) (node (lf 9445602264933595480224) (lf 15973376110) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 16175177905)) (node (node (lf 14161240211) (lf 1008913530995081268) (lf 14161240211) (lf 14161240211)) (node (lf 131403384938639) (lf 8855301941074556616748) (lf 131403384938639) (lf 131403384938639)) (node (lf 1745107) (lf 78074720927756) (lf 1745107) (lf 1745107)) (lf 16980599003)) (node (node (lf 1279055281669775386) (lf 116558433779736) (lf 1279055281669775386) (lf 1279055281669775386)) (node (lf 1368215) (lf 135800021213210) (lf 1368215) (lf 1368215)) (node (lf 8265145767599913156766) (lf 8191237152325639897102) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 141304358969585)) (node (node (lf 106113677893785) (lf 138551351017536) (lf 106113677893785) (lf 106113677893785)) (node (lf 103916399665325) (lf 1153057304628690970) (lf 103916399665325) (lf 103916399665325)) (node (lf 1941613) (lf 130852622024736) (lf 1941613) (lf 1941613)) (lf 3522869))) (node (node (node (lf 747680011046158471) (lf 15302418532) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 128654538801314) (lf 9371954881531346681884) (lf 128654538801314) (lf 128654538801314)) (node (lf 179227241070598) (lf 6493893499862860808200) (lf 179227241070598) (lf 179227241070598)) (lf 2056403)) (node (node (lf 954862087250788484) (lf 1008913531800387648) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 97318524526761) (lf 9150666019036560490540) (lf 97318524526761) (lf 97318524526761)) (node (lf 5839167513) (lf 6936714439023520940044) (lf 5839167513) (lf 5839167513)) (lf 141304224719085)) (node (node (lf 12684861581) (lf 138548935098396) (lf 12684861581) (lf 12684861581)) (node (lf 12416622745) (lf 1153019920025387016) (lf 12416622745) (lf 12416622745)) (node (lf 2105569) (lf 6493992588950267789338) (lf 2105569) (lf 2105569)) (lf 9482770504547611443392)) (node (node (lf 24741763391523) (lf 125359358771296) (lf 24741763391523) (lf 24741763391523)) (node (lf 9298023808194401697948) (lf 1153019921635999776) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 139104127639725) (lf 8707863092075386617892) (lf 139104127639725) (lf 139104127639725)) (lf 3293509))) (node (node (node (lf 106507) (lf 963877533110681628) (lf 106507) (lf 106507)) (node (lf 12685025453) (lf 9150359772062875484200) (lf 12685025453) (lf 12685025453)) (node (lf 647183) (lf 87970057289736) (lf 647183) (lf 647183)) (lf 16980582645)) (node (node (lf 7895918115861830975622) (lf 1008922877850550356) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 434227) (lf 9298167925027583557696) (lf 434227) (lf 434227)) (node (lf 14967070875) (lf 8781496932788888633356) (lf 14967070875) (lf 14967070875)) (lf 140204578824383)) (node (node (lf 122606352326807) (lf 13423149096) (lf 122606352326807) (lf 122606352326807)) (node (lf 16845873339) (lf 720654009127665678) (lf 16845873339) (lf 16845873339)) (node (lf 130307497681061) (lf 107762474844186) (lf 130307497681061) (lf 130307497681061)) (lf 3260685)) (node (node (lf 125905424130181) (lf 8855193843688383250456) (lf 125905424130181) (lf 125905424130181)) (node (lf 12953575583) (lf 11811577904) (lf 12953575583) (lf 12953575583)) (node (lf 110621361578709332567834702) (lf 8781650074967428808752) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (lf 3318163))))) (node (node (node (node (node (lf 155653) (lf 3539301) (lf 155653) (lf 155653)) (node (lf 8412490009117514285188) (lf 9150449835259330035736) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12819226783) (lf 1112518862144634928) (lf 12819226783) (lf 12819226783)) (node (lf 132507192090799) (lf 107764756545596) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1206988890263601156) (lf 878307491057238046) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 15906218149) (lf 8265006128515753967656) (lf 15906218149) (lf 15906218149)) (node (lf 1958095) (lf 7231862342004387381256) (lf 1958095) (lf 1958095)) (lf 16980549845)) (node (node (lf 10805780617) (lf 1117010368419266646) (lf 10805780617) (lf 10805780617)) (node (lf 1532083) (lf 9372026958916594040896) (lf 1532083) (lf 1532083)) (node (lf 15101288605) (lf 9445615748240659480588) (lf 15101288605) (lf 15101288605)) (lf 9408965512754617893054)) (node (node (lf 122606218076303) (lf 131952670539816) (lf 122606218076303) (lf 122606218076303)) (node (lf 1548349) (lf 846754799298174990) (lf 1548349) (lf 1548349)) (node (lf 134705543946405) (lf 8707863086577828479002) (lf 134705543946405) (lf 134705543946405)) (lf 3244303))) (node (node (node (lf 872488965) (lf 3473779) (lf 872488965) (lf 872488965)) (node (lf 8486285992611741450374) (lf 8264852999531353325596) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 106115557171361) (lf 1153029268759904324) (lf 106115557171361) (lf 106115557171361)) (node (lf 70926084186161) (lf 9445804930211334963268) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 95668115988614) (lf 1026927928967725100) (lf 95668115988614) (lf 95668115988614)) (node (lf 12819243183) (lf 8412499018511429255212) (lf 12819243183) (lf 12819243183)) (node (lf 14430150867) (lf 8781532959386884407304) (lf 14430150867) (lf 14430150867)) (lf 1153058410315284664)) (node (node (lf 120409073901723) (lf 1135043458626453624) (lf 120409073901723) (lf 120409073901723)) (node (lf 1515699) (lf 9371954913417183887446) (lf 1515699) (lf 1515699)) (node (lf 69825498701855) (lf 9445426598155821203470) (lf 69825498701855) (lf 69825498701855)) (lf 70926889525313)) (node (node (lf 53330676293657) (lf 13423247412) (lf 53330676293657) (lf 53330676293657)) (node (lf 68723570810925) (lf 792718200235491354) (lf 68723570810925) (lf 68723570810925)) (node (lf 7449960547) (lf 8707655924293503942688) (lf 7449960547) (lf 7449960547)) (lf 3309861))) (node (node (node (lf 1105927) (lf 13087506460) (lf 1105927) (lf 1105927)) (node (lf 828759099802173576) (lf 8855274910680699322396) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1859779) (lf 17180917879) (lf 1859779) (lf 1859779)) (lf 111830139851395718072385586)) (node (node (lf 14295474323) (lf 1144021519816441908) (lf 14295474323) (lf 14295474323)) (node (lf 35737416622121) (lf 9150539918246993887276) (lf 35737416622121) (lf 35737416622121)) (node (lf 16443416773) (lf 84671790792716) (lf 16443416773) (lf 16443416773)) (lf 16846119099)) (node (node (lf 10537361549) (lf 86871887822876) (lf 10537361549) (lf 10537361549)) (node (lf 4362543157) (lf 639585917299965960) (lf 4362543157) (lf 4362543157)) (node (lf 1843297) (lf 8707863079980758712334) (lf 1843297) (lf 1843297)) (lf 141304224751809)) (node (node (lf 1008894837821505688) (lf 15302459492) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 106115557138605) (lf 846764694902824992) (lf 106115557138605) (lf 106115557138605)) (node (lf 68727060930605) (lf 96768029491236) (lf 68727060930605) (lf 68727060930605)) (lf 3440955))) (node (node (node (lf 1188972293469052932) (lf 17047249022) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 33538393350181) (lf 9372026939125384740892) (lf 33538393350181) (lf 33538393350181)) (node (lf 1486246157188972554) (lf 9445372551661757775880) (lf 1486246157188972554) (lf 1486246157188972554)) (lf 9224480056518695862450)) (node (node (lf 2080563219) (lf 1135014321366990912) (lf 2080563219) (lf 2080563219)) (node (lf 132504104607919) (lf 9298023799943902789678) (lf 132504104607919) (lf 132504104607919)) (node (lf 6510256153) (lf 8781388846397831544844) (lf 6510256153) (lf 6510256153)) (lf 16980549869)) (node (node (lf 18144022454287) (lf 117658348077086) (lf 18144022454287) (lf 18144022454287)) (node (lf 12416524441) (lf 806234502648332300) (lf 12416524441) (lf 12416524441)) (node (lf 15504023779) (lf 8707601877799440515098) (lf 15504023779) (lf 15504023779)) (lf 3326211)) (node (node (lf 55528894341157) (lf 131956697071716) (lf 55528894341157) (lf 55528894341157)) (node (lf 4362592315) (lf 999889283538378788) (lf 4362592315) (lf 4362592315)) (node (lf 1135039063399416036) (lf 8781713118765142343716) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3260743)))) (node (node (node (node (lf 1106053) (lf 3195245) (lf 1106053) (lf 1106053)) (node (lf 3154452519) (lf 1080973871933161496) (lf 3154452519) (lf 3154452519)) (node (lf 35738221944865) (lf 12617932860) (lf 35738221944865) (lf 35738221944865)) (node (lf 140203907735727) (lf 8781650081564498575420) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 94568470126724) (lf 878300894658461736) (lf 94568470126724) (lf 94568470126724)) (node (lf 103915728511141) (lf 1144024267790204968) (lf 103915728511141) (lf 103915728511141)) (node (lf 16040714383) (lf 8781388844198808289288) (lf 16040714383) (lf 16040714383)) (lf 16443416757)) (node (node (lf 1269787) (lf 1135030264486920288) (lf 1269787) (lf 1269787)) (node (lf 11363464596172608782372) (lf 1080981571735781462) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 16980386005) (lf 9445732841830971326476) (lf 16980386005) (lf 16980386005)) (lf 70927023841377)) (node (node (lf 8191075032088930599054) (lf 105564659515436) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 68723839311931) (lf 1112511163281424398) (lf 68723839311931) (lf 68723839311931)) (node (lf 1099004218327990436) (lf 130852219371546) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3358995))) (node (node (node (lf 4630618117) (lf 3424633) (lf 4630618117) (lf 4630618117)) (node (lf 10920724715757726105608) (lf 9297915703657241051164) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 106115288670369) (lf 1062971565098647603) (lf 106115288670369) (lf 106115288670369)) (node (lf 16175194349) (lf 8781713150650979549278) (lf 16175194349) (lf 16175194349))) (node (node (lf 927837191354310790) (lf 1080971124630487086) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 105015240155279) (lf 9150395803058917769260) (lf 105015240155279) (lf 105015240155279)) (node (lf 14430134419) (lf 8781650052977196253192) (lf 14430134419) (lf 14430134419)) (lf 2056315)) (node (node (lf 981886983818403986) (lf 86871619387416) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 2023609) (lf 9372026976508780085344) (lf 2023609) (lf 2023609)) (node (lf 105784551419033653416149022) (lf 8707583856803861233678) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 70926620958785)) (node (node (lf 10625756967207516225560) (lf 13423345728) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 95509714830349899919687724) (lf 1112496870435356698) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 16846266603) (lf 107762877497376) (lf 16846266603) (lf 16846266603)) (lf 3211569))) (node (node (node (lf 73735) (lf 13087703092) (lf 73735) (lf 73735)) (node (lf 12550774947) (lf 8412670146501176623132) (lf 12550774947) (lf 12550774947)) (node (lf 1459221260487139332) (lf 6493884492663606050824) (lf 1459221260487139332) (lf 1459221260487139332)) (lf 2007251)) (node (node (lf 12147957893) (lf 1008913531397734458) (lf 12147957893) (lf 12147957893)) (node (lf 62125695672361) (lf 8855446056262632734764) (lf 62125695672361) (lf 62125695672361)) (node (lf 122609976631447) (lf 6493974566855176880140) (lf 122609976631447) (lf 122609976631447)) (lf 70926889492541)) (node (node (lf 12684861595) (lf 13423050780) (lf 12684861595) (lf 12684861595)) (node (lf 4362543145) (lf 1112511162878771208) (lf 4362543145) (lf 4362543145)) (node (lf 8657838113) (lf 130851414065166) (lf 8657838113) (lf 8657838113)) (lf 141303956250849)) (node (node (lf 11208532131) (lf 117661971955796) (lf 11208532131) (lf 11208532131)) (node (lf 139101174472877) (lf 12013797408) (lf 139101174472877) (lf 139101174472877)) (node (lf 13429788193594314407980) (lf 103365099356196) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3350935))) (node (node (node (lf 110512261243017) (lf 963877532842246168) (lf 110512261243017) (lf 110512261243017)) (node (lf 59927477755949) (lf 7084324430306089467934) (lf 59927477755949) (lf 59927477755949)) (node (lf 1794243) (lf 7231817306008113594376) (lf 1794243) (lf 1794243)) (lf 8121131093)) (node (node (lf 10268893319) (lf 125357748936804) (lf 10268893319) (lf 10268893319)) (node (lf 132504104607913) (lf 9298185932829023305780) (lf 132504104607913) (lf 132504104607913)) (node (lf 6376087579) (lf 8191147079233580695564) (lf 6376087579) (lf 6376087579)) (lf 9445872513900345131196)) (node (node (lf 52228882915343) (lf 136350046027806) (lf 52228882915343) (lf 52228882915343)) (node (lf 1531963) (lf 846775145632071692) (lf 1531963) (lf 1531963)) (node (lf 8634112179769926238370) (lf 8191147086930162090010) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3211529)) (node (node (lf 99517145063587) (lf 139654083887216) (lf 99517145063587) (lf 99517145063587)) (node (lf 4228341807) (lf 16577232932) (lf 4228341807) (lf 4228341807)) (node (lf 1135039063399366828) (lf 8707709976285125509168) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3244363)))) (node (node (node (node (lf 1204359) (lf 3342701) (lf 1204359) (lf 1204359)) (node (lf 11745435815) (lf 8412670144302153367576) (lf 11745435815) (lf 11745435815)) (node (lf 96716463925156082222497824) (lf 1112519962461585468) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 8855513644349823500462) (lf 122058944790596) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 94568470126724) (lf 1026927928699289640) (lf 94568470126724) (lf 94568470126724)) (node (lf 130304812884133) (lf 9150539916047970631720) (lf 130304812884133) (lf 130304812884133)) (node (lf 16175079625) (lf 96766150443016) (lf 16175079625) (lf 16175079625)) (lf 974951)) (node (node (lf 50031738707987) (lf 1135032463510175844) (lf 50031738707987) (lf 50031738707987)) (node (lf 12685090997) (lf 1117024662405972080) (lf 12685090997) (lf 12685090997)) (node (lf 138553499271380) (lf 8781713105571002810380) (lf 138553499271380) (lf 138553499271380)) (lf 70927023808577)) (node (node (lf 8191210140077751713934) (lf 123156845821996) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 68723570860077) (lf 1152999578522771470) (lf 68723570860077) (lf 68723570860077)) (node (lf 13208400242012121219110) (lf 9445804907121590779930) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3277083))) (node (node (node (lf 11074084997) (lf 3375485) (lf 11074084997) (lf 11074084997)) (node (lf 101716705222821) (lf 8855211860285916020764) (lf 101716705222821) (lf 101716705222821)) (node (lf 7121298999747529801888) (lf 15838666860) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 16175194289) (lf 140753461313646) (lf 16175194289) (lf 16175194289))) (node (node (lf 1728659) (lf 878307492533633076) (lf 1728659) (lf 1728659)) (node (lf 12819226767) (lf 8412553061706957799468) (lf 12819226767) (lf 12819226767)) (node (lf 5704933445) (lf 8781713103371979554824) (lf 5704933445) (lf 5704933445)) (lf 8523833403)) (node (node (lf 33537319477275) (lf 98966247473176) (lf 33537319477275) (lf 33537319477275)) (node (lf 1564839) (lf 9372063014101892137072) (lf 1564839) (lf 1564839)) (node (lf 140202833862815) (lf 9445471634152094990350) (lf 140202833862815) (lf 140202833862815)) (lf 141304359002353)) (node (node (lf 106113677910169) (lf 125357211287616) (lf 106113677910169) (lf 106113677910169)) (node (lf 106115557187765) (lf 1071941381091909658) (lf 106115557187765) (lf 106115557187765)) (node (lf 1958123) (lf 122056528871456) (lf 1958123) (lf 1958123)) (lf 3391797))) (node (node (node (lf 11208302727) (lf 14228676692) (lf 11208302727) (lf 11208302727)) (node (lf 15772115119) (lf 8855446047466539712540) (lf 15772115119) (lf 15772115119)) (node (lf 1026930679425286276) (lf 8707493781512778776584) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 2023635)) (node (node (lf 810733705035399300) (lf 109964250579008) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 11216124826914795126824) (lf 8855464070661142249516) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 135254830145686) (lf 8707583855704349605900) (lf 135254830145686) (lf 135254830145686)) (lf 16980599021)) (node (node (lf 103914654638221) (lf 125354795368476) (lf 103914654638221) (lf 103914654638221)) (node (lf 8120639529) (lf 1112518859460280328) (lf 8120639529) (lf 8120639529)) (node (lf 15101321377) (lf 9445804900524521013262) (lf 15101321377) (lf 15101321377)) (lf 9482770506747171700960)) (node (node (lf 15235080355) (lf 131955757547606) (lf 15235080355) (lf 15235080355)) (node (lf 139100905906333) (lf 1112518861070893088) (lf 139100905906333) (lf 139100905906333)) (node (lf 139104396091627) (lf 8707745998485074772004) (lf 139104396091627) (lf 139104396091627)) (lf 3178821))) (node (node (node (lf 7379454317793297612932) (lf 878304192388087836) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 59926403915789) (lf 1008916278297755678) (lf 59926403915789) (lf 59926403915789)) (node (lf 1695823) (lf 8781343808202534502408) (lf 1695823) (lf 1695823)) (lf 8389566517)) (node (node (lf 10671546503) (lf 138551888470140) (lf 10671546503) (lf 10671546503)) (node (lf 1080969475564880040) (lf 9371909865326282195008) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 1794203) (lf 7231970430594467725324) (lf 1794203) (lf 1794203)) (lf 115457138711704186634616894)) (node (node (lf 105014166282395) (lf 98967321215016) (lf 105014166282395) (lf 105014166282395)) (node (lf 12819341499) (lf 1153019920293822476) (lf 12819341499) (lf 12819341499)) (node (lf 13134604257418382426148) (lf 103364428267546) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3178765)) (node (node (lf 99517413531813) (lf 7822176175558769311768) (lf 99517413531813) (lf 99517413531813)) (node (lf 8523341871) (lf 1112496871911751728) (lf 8523341871) (lf 8523341871)) (node (lf 62129856897071) (lf 8781532981377116962864) (lf 62129856897071) (lf 62129856897071)) (lf 3244383)))) (node (node (node (node (lf 1597587) (lf 3457393) (lf 1597587) (lf 1597587)) (node (lf 15503515811) (lf 9150548914451132366872) (lf 15503515811) (lf 15503515811)) (node (lf 106115691323553) (lf 16577495108) (lf 106115691323553) (lf 106115691323553)) (node (lf 1974385) (lf 129755526299716) (lf 1974385) (lf 1974385))) (node (node (lf 9961593105863866925062) (lf 1135014319756378152) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 26941189316623) (lf 9150593959243499175976) (lf 26941189316623) (lf 26941189316623)) (node (lf 16107962574) (lf 8781496930589865377800) (lf 16107962574) (lf 16107962574)) (lf 2023655)) (node (node (lf 85232590957988797898440714) (lf 1135033563021803622) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 16443220149) (lf 8412724220483030745172) (lf 16443220149) (lf 16443220149)) (node (lf 138553499222172) (lf 8191048001141289992206) (lf 138553499222172) (lf 138553499222172)) (lf 70926889590897)) (node (node (lf 35736342749209) (lf 98967723868206) (lf 35736342749209) (lf 35736342749209)) (node (lf 68723839311925) (lf 806232304564568090) (lf 68723839311925) (lf 68723839311925)) (node (lf 135255904018598) (lf 8781388857392947822624) (lf 135255904018598) (lf 135255904018598)) (lf 3178785))) (node (node (node (lf 13221601413) (lf 3441023) (lf 13221601413) (lf 13221601413)) (node (lf 6789194545579406164104) (lf 6862972507520915324956) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 9445602264933327044768) (lf 15972884590) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 17248952497)) (node (node (lf 10537345171) (lf 1026927929504596020) (lf 10537345171) (lf 10537345171)) (node (lf 8781505959783715618958) (lf 9298023798844391161900) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14295916741) (lf 9445372553860781031436) (lf 14295916741) (lf 14295916741)) (lf 16980598971)) (node (node (lf 10805813403) (lf 117657945423896) (lf 10805813403) (lf 10805813403)) (node (lf 2023591) (lf 135800423866400) (lf 2023591) (lf 2023591)) (node (lf 9371954918371161194654) (lf 107761669537806) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 141304358904001)) (node (node (lf 123705863938201) (lf 139650862661696) (lf 123705863938201) (lf 123705863938201)) (node (lf 139100906021045) (lf 738678303241830432) (lf 139100906021045) (lf 139100906021045)) (node (lf 68726792478821) (lf 140748226822176) (lf 68726792478821) (lf 68726792478821)) (lf 3359031))) (node (node (node (lf 1122313) (lf 15436636262) (lf 1122313) (lf 1122313)) (node (lf 128655344124076) (lf 9150611967044938924060) (lf 128655344124076) (lf 128655344124076)) (node (lf 13490495625) (lf 8190993954647226564616) (lf 13490495625) (lf 13490495625)) (lf 2056371)) (node (node (lf 954862087519223940) (lf 1026927930309902400) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 106114751783085) (lf 9372026947921477763116) (lf 106114751783085) (lf 106114751783085)) (node (lf 8120967255) (lf 7231862344203410636812) (lf 8120967255) (lf 8120967255)) (lf 17249050869)) (node (node (lf 1286285) (lf 139648446742556) (lf 1286285) (lf 1286285)) (node (lf 16711622837) (lf 1153057303420731400) (lf 16711622837) (lf 16711622837)) (node (lf 1843361) (lf 6936714446720102334490) (lf 1843361) (lf 1843361)) (lf 3162371)) (node (node (lf 55528357404707) (lf 131956428636256) (lf 55528357404707) (lf 55528357404707)) (node (lf 9298023808194401632412) (lf 806241101328810020) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 139104396091621) (lf 8781650068370359042084) (lf 139104396091621) (lf 139104396091621)) (lf 3342661))) (node (node (node (lf 122891) (lf 1008913529384468508) (lf 122891) (lf 122891)) (node (lf 11879686285) (lf 9371720700947792756776) (lf 11879686285) (lf 11879686285)) (node (lf 7449862223) (lf 8707583853505326350344) (lf 7449862223) (lf 7449862223)) (lf 16712114405)) (node (node (lf 1253401) (lf 1080980471888609364) (lf 1253401) (lf 1253401)) (node (lf 483379) (lf 9371954901322555981888) (lf 483379) (lf 483379)) (node (lf 14698569883) (lf 8191237151226128269324) (lf 14698569883) (lf 14698569883)) (lf 9445881521099734106334)) (node (node (lf 105014166282383) (lf 116559507521576) (lf 105014166282383) (lf 105014166282383)) (node (lf 138001394393243) (lf 1112477078420455438) (lf 138001394393243) (lf 138001394393243)) (node (lf 125909316706469) (lf 8707745992987516633114) (lf 125909316706469) (lf 125909316706469)) (lf 3293453)) (node (node (lf 125906229502117) (lf 7822194189957278826520) (lf 125906229502117) (lf 125906229502117)) (node (lf 17114341567) (lf 12013928496) (lf 17114341567) (lf 17114341567)) (node (lf 110620845065368920025317422) (lf 129754184122416) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3342687))))) (node (node (node (node (node (lf 155655) (lf 3359079) (lf 155655) (lf 155655)) (node (lf 8412526037914533249156) (lf 9371810764144247308312) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 17114325167) (lf 1153018270220443696) (lf 17114325167) (lf 17114325167)) (node (lf 140203907735783) (lf 8707746011679214305340) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1206988891270258698) (lf 1080971123556745246) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 12684992653) (lf 9371810772940340330536) (lf 12684992653) (lf 12684992653)) (node (lf 1695887) (lf 8191093033839028895752) (lf 1695887) (lf 1695887)) (lf 16980549813)) (node (node (lf 12416458905) (lf 1026943873429831776) (lf 12416458905) (lf 12416458905)) (node (lf 1466531) (lf 9298276011418640646208) (lf 1466531) (lf 1466531)) (node (lf 16980336853) (lf 122055186694156) (lf 16980336853) (lf 16980336853)) (lf 2105473)) (node (node (lf 122606218043535) (lf 136350717116456) (lf 122606218043535) (lf 122606218043535)) (node (lf 35738222026805) (lf 846775145766289422) (lf 35738222026805) (lf 35738222026805)) (node (lf 1099008066820260036) (lf 8781650062872800903194) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3260687))) (node (node (node (lf 2483101701) (lf 3252619) (lf 2483101701) (lf 2483101701)) (node (lf 1384489) (lf 8412426952121298173980) (lf 1384489) (lf 1384489)) (node (lf 141300197728441) (lf 1153057307447263300) (lf 141300197728441) (lf 141300197728441)) (node (lf 1657395039200723052) (lf 129757271130206) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 113260302033030) (lf 1116999921515298860) (lf 113260302033030) (lf 113260302033030)) (node (lf 11879702671) (lf 6862999537914772619308) (lf 11879702671) (lf 11879702671)) (node (lf 14698586323) (lf 9445615746041636225032) (lf 14698586323) (lf 14698586323)) (lf 1153058410315284664)) (node (node (lf 837756402579759250) (lf 1144050657881211000) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1564857) (lf 9372026971011221946454) (lf 1564857) (lf 1564857)) (node (lf 69825364451359) (lf 6493974567954688507918) (lf 69825364451359) (lf 69825364451359)) (lf 70926889394241)) (node (node (lf 10625612834976808796184) (lf 138550545711156) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 68723570810909) (lf 1112485875318915098) (lf 68723570810909) (lf 68723570810909)) (node (lf 8255299691) (lf 7231970441589584003104) (lf 8255299691) (lf 8255299691)) (lf 3375401))) (node (node (node (lf 1006706695) (lf 13087604776) (lf 1006706695) (lf 1006706695)) (node (lf 828759099802157192) (lf 9297996768450533867548) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 1613893) (lf 17181892736) (lf 1613893) (lf 1613893)) (lf 2023669)) (node (node (lf 14295670931) (lf 878307492936286266) (lf 14295670931) (lf 14295670931)) (node (lf 62125695688745) (lf 8412679162496524402732) (lf 62125695688745) (lf 62125695688745)) (node (lf 1761367) (lf 8707556834106585333772) (lf 1761367) (lf 1761367)) (lf 9372081034554964132026)) (node (node (lf 12684861595) (lf 94568469331996) (lf 12684861595) (lf 12684861595)) (node (lf 3825639465) (lf 1112485874110955528) (lf 3825639465) (lf 3825639465)) (node (lf 8657838175) (lf 8781650056275731136526) (lf 8657838175) (lf 8657838175)) (lf 141304224686305)) (node (node (lf 1008911880453079196) (lf 15436677222) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 106115557138589) (lf 846775146974248992) (lf 106115557138589) (lf 106115557138589)) (node (lf 68726792429613) (lf 8707655926492527198244) (lf 68726792429613) (lf 68726792429613)) (lf 3506491))) (node (node (node (lf 92919001325703) (lf 878307490654584856) (lf 92919001325703) (lf 92919001325703)) (node (lf 26941055082509) (lf 9298275991627431346204) (lf 26941055082509) (lf 26941055082509)) (node (lf 1695939) (lf 6051225685288554807304) (lf 1695939) (lf 1695939)) (lf 2007157)) (node (node (lf 5838725143) (lf 1144021520621748288) (lf 5838725143) (lf 5838725143)) (node (lf 106114751766697) (lf 7084387492795500675124) (lf 106114751766697) (lf 106114751766697)) (node (lf 8120868889) (lf 9445471633052583362572) (lf 8120868889) (lf 8120868889)) (lf 139104664527037)) (node (node (lf 52229017165851) (lf 123155906297886) (lf 52229017165851) (lf 52229017165851)) (node (lf 16711622825) (lf 1112479277309526028) (lf 16711622825) (lf 16711622825)) (node (lf 15772459235) (lf 8781388854094412939290) (lf 15772459235) (lf 15772459235)) (lf 3547567)) (node (node (lf 88253503491431971867082756) (lf 136354743648356) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4362592303) (lf 11006271524) (lf 4362592303) (lf 4362592303)) (node (lf 1080994218402152620) (lf 9445804912619148918820) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3342663)))) (node (node (node (node (lf 1204357) (lf 3244397) (lf 1204357) (lf 1204357)) (node (lf 6912548903) (lf 1117002668952191000) (lf 6912548903) (lf 6912548903)) (node (lf 70922862567473) (lf 12617441340) (lf 70922862567473) (lf 70922862567473)) (node (lf 140203773452463) (lf 129754989428796) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10470137988) (lf 878307491728326696) (lf 10470137988) (lf 10470137988)) (node (lf 97318390243469) (lf 7896161319033439420456) (lf 97318390243469) (lf 97318390243469)) (node (lf 15101190345) (lf 9445471630853560107016) (lf 15101190345) (lf 15101190345)) (lf 9298276040562678857908)) (node (node (lf 17044376608787) (lf 1144037463741677664) (lf 17044376608787) (lf 17044376608787)) (node (lf 93091568025198314593337380) (lf 1117010368754810966) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 15101239453) (lf 129751768203276) (lf 15101239453) (lf 15101239453)) (lf 70927023841345)) (node (node (lf 8191210140627843104918) (lf 13423181868) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 33539064504365) (lf 9529876494) (lf 33539064504365) (lf 33539064504365)) (node (lf 9003074083391570215076) (lf 140747824168986) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3162395))) (node (node (node (lf 4630814725) (lf 3449251) (lf 4630814725) (lf 4630814725)) (node (lf 97318121824421) (lf 6420241642551826022428) (lf 97318121824421) (lf 97318121824421)) (node (lf 141300197695665) (lf 1062971569863491678) (lf 141300197695665) (lf 141300197695665)) (node (lf 132507192107185) (lf 9445804944504986124382) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10109185075051814371347) (lf 1116999921649516590) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 131403519221903) (lf 9297969755648862617644) (lf 131403519221903) (lf 131403519221903)) (node (lf 14698569875) (lf 129751499767816) (lf 14698569875) (lf 14698569875)) (lf 8523849851)) (node (node (lf 981886983952621714) (lf 92369177608216) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1564851) (lf 9298276029010826690656) (lf 1564851) (lf 1564851)) (node (lf 105785658228184424395685918) (lf 8781370833098833657870) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 70926084087873)) (node (node (lf 10625756967207516209176) (lf 116561118134336) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 95509714830349899919687708) (lf 999883785980239898) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 1941739) (lf 8707745996286051516448) (lf 1941739) (lf 1941739)) (lf 3244337))) (node (node (node (lf 122887) (lf 13087752250) (lf 122887) (lf 122887)) (node (lf 15772115117) (lf 9298113862040845713436) (lf 15772115117) (lf 15772115117)) (node (lf 125908377215173) (lf 6936606350433440595976) (lf 125908377215173) (lf 125908377215173)) (lf 2007219)) (node (node (lf 14295441541) (lf 1080971125435793466) (lf 14295441541) (lf 14295441541)) (node (lf 62126769446957) (lf 9150593961442522431532) (lf 62126769446957) (lf 62126769446957)) (node (lf 135254830145746) (lf 7231844329804901122060) (lf 135254830145746) (lf 135254830145746)) (lf 14020102025499227619388)) (node (node (lf 10805813389) (lf 116558702215196) (lf 10805813389) (lf 10805813389)) (node (lf 4362543129) (lf 12013600776) (lf 4362543129) (lf 4362543129)) (node (lf 1585337444088922144) (lf 140747018862606) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 141303956250817)) (node (node (lf 1351843) (lf 123159530176596) (lf 1351843) (lf 1351843)) (node (lf 103915996946589) (lf 10738393120) (lf 103915996946589) (lf 103915996946589)) (node (lf 13429788191944845590572) (lf 8707709969688055742500) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3375425))) (node (node (node (lf 756688309476966532) (lf 1008913529116033048) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 59926672416781) (lf 900814494077648926) (lf 59926672416781) (lf 59926672416781)) (node (lf 1925315) (lf 8191047997842755108872) (lf 1925315) (lf 1925315)) (lf 8121131061)) (node (node (lf 14429659287) (lf 126457260564582) (lf 14429659287) (lf 14429659287)) (node (lf 864788446912544936) (lf 9298023806540972556346) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1827035) (lf 96766418878476) (lf 1827035) (lf 1827035)) (lf 2089087)) (node (node (lf 86441664369572614550765582) (lf 138549069316126) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 11585104751533025091634) (lf 12013633548) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 1876069) (lf 96767358402586) (lf 1876069) (lf 1876069)) (lf 3227913)) (node (node (lf 125905424130211) (lf 138555109113976) (lf 125905424130211) (lf 125905424130211)) (node (lf 4228341791) (lf 1062947929356861476) (lf 4228341791) (lf 4228341791)) (node (lf 1957999) (lf 8191237171017337569328) (lf 1957999) (lf 1957999)) (lf 3342667)))) (node (node (node (node (lf 1335431) (lf 3211631) (lf 1335431) (lf 1335431)) (node (lf 11342766215) (lf 9150539907251877609496) (lf 11342766215) (lf 11342766215)) (node (lf 96718788228421268288241712) (lf 999906881429028932) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 9372026984762365821102) (lf 8707863109667572662340) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1171471) (lf 1035935127954047016) (lf 1171471) (lf 1171471)) (node (lf 130304812884109) (lf 8265105207707556298792) (lf 130304812884109) (lf 130304812884109)) (node (lf 131956429406408) (lf 8707655911099364409352) (lf 131956429406408) (lf 131956429406408)) (lf 974935)) (node (node (lf 85231410240267290920763402) (lf 1144039662764933220) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12416622757) (lf 8265105231896812109908) (lf 12416622757) (lf 12416622757)) (node (lf 123159933780124) (lf 9445795892225754628108) (lf 123159933780124) (lf 123159933780124)) (lf 70927023743073)) (node (node (lf 1318945) (lf 131952938975276) (lf 1318945) (lf 1318945)) (node (lf 68723570860061) (lf 1153019920428040206) (lf 68723570860061) (lf 68723570860061)) (node (lf 135255904018658) (lf 7231862355198526914592) (lf 135255904018658) (lf 135255904018658)) (lf 3375389))) (node (node (node (lf 13221568645) (lf 3416479) (lf 13221568645) (lf 13221568645)) (node (lf 97318121808009) (lf 9150359765465805717532) (lf 97318121808009) (lf 97318121808009)) (node (lf 9445602264933595545776) (lf 16577822828) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 17248952557)) (node (node (lf 10403111059) (lf 109964250480692) (lf 10403111059) (lf 10403111059)) (node (lf 16040583343) (lf 9297996777246626889772) (lf 16040583343) (lf 16040583343)) (node (lf 7852433477) (lf 9445795890026731372552) (lf 7852433477) (lf 7852433477)) (lf 17114833147)) (node (node (lf 33537051025421) (lf 105563317338136) (lf 33537051025421) (lf 33537051025421)) (node (lf 1564823) (lf 9372081028500401651824) (lf 1564823) (lf 1564823)) (node (lf 140202699579551) (lf 96766553096206) (lf 140202699579551) (lf 140202699579551)) (lf 141304359002337)) (node (node (lf 123705863954585) (lf 131954281152576) (lf 123705863954585) (lf 123705863954585)) (node (lf 106115557187741) (lf 1153006175592538138) (lf 106115557187741) (lf 106115557187741)) (node (lf 1925347) (lf 8707863089876363362336) (lf 1925347) (lf 1925347)) (lf 3473717))) (node (node (node (lf 10134610055) (lf 14362894422) (lf 10134610055) (lf 10134610055)) (node (lf 15772115107) (lf 9150593952646429409308) (lf 15772115107) (lf 15772115107)) (node (lf 1026937276495052932) (lf 8781280757807751200776) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 2023603)) (node (node (lf 954848893111255172) (lf 954870336271843392) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 11216124835161333678124) (lf 9150611975841031946284) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 6510272597) (lf 9445453618654073847820) (lf 6510272597) (lf 6510272597)) (lf 139105067180221)) (node (node (lf 10805813389) (lf 131951865233436) (lf 10805813389) (lf 10805813389)) (node (lf 12953526453) (lf 1071955126732570632) (lf 12953526453) (lf 12953526453)) (node (lf 17248821471) (lf 7231844337501482516506) (lf 17248821471) (lf 17248821471)) (lf 9482770506747171569856)) (node (node (lf 1859747) (lf 136353804124246) (lf 1859747) (lf 1859747)) (node (lf 7084401006900703232156) (lf 1071955128343183392) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 132507057873069) (lf 8781532974780047196196) (lf 132507057873069) (lf 132507057873069)) (lf 3195205))) (node (node (node (lf 900812294652502150) (lf 878307490923020316) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 59927477723149) (lf 8264916056523206393896) (lf 59927477723149) (lf 59927477723149)) (node (lf 778319) (lf 6051252706886319079432) (lf 778319) (lf 778319)) (lf 7852564565)) (node (node (lf 14429708439) (lf 139651400097918) (lf 14429708439) (lf 14429708439)) (node (lf 1080969475564863656) (lf 8855446067257749012544) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 14967070931) (lf 103363488743436) (lf 14967070931) (lf 14967070931)) (lf 141304358887647)) (node (node (lf 122606352326811) (lf 102265856147496) (lf 122606352326811) (lf 122606352326811)) (node (lf 105016045559963) (lf 1153057303689166860) (lf 105016045559963) (lf 105016045559963)) (node (lf 13134604253569890156580) (lf 8781496940485470027802) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3195149)) (node (node (lf 125905692598437) (lf 7895963151853741735960) (lf 125905692598437) (lf 125905692598437)) (node (lf 12953575611) (lf 999895880608145456) (lf 12953575611) (lf 12953575611)) (node (lf 69826572574767) (lf 122057602613296) (lf 69826572574767) (lf 69826572574767)) (lf 3277151)))) (node (node (node (node (lf 1597603) (lf 3482023) (lf 1597603) (lf 1597603)) (node (lf 11745419399) (lf 8412724187497681911832) (lf 11745419399) (lf 11745419399)) (node (lf 141300197744817) (lf 1062957276212330564) (lf 141300197744817) (lf 141300197744817)) (node (lf 70926084202605) (lf 130855037943876) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 9961593105864873598986) (lf 1144021519011135528) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 61026184060943) (lf 9298167911833444024360) (lf 61026184060943) (lf 61026184060943)) (node (lf 16107962568) (lf 8191237149027105013768) (lf 16107962568) (lf 16107962568)) (lf 2023639)) (node (node (lf 85232590957989897410068490) (lf 1117024662070427760) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 16443154597) (lf 9150593983432754987092) (lf 16443154597) (lf 16443154597)) (node (lf 1826911) (lf 84671925010446) (lf 1826911) (lf 1826911)) (lf 70926889590881)) (node (node (lf 53328528793625) (lf 102266258800686) (lf 53328528793625) (lf 53328528793625)) (node (lf 35738221912093) (lf 738675004706947098) (lf 35738221912093) (lf 35738221912093)) (node (lf 1108016365720846502) (lf 7231916398394055458848) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3211553))) (node (node (node (lf 1351813) (lf 3473791) (lf 1351813) (lf 1351813)) (node (lf 828759099802173604) (lf 7084333436405832597532) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 9445602263833815416992) (lf 16577839214) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 1153054011731837104)) (node (node (lf 12147957907) (lf 1080971125033140276) (lf 12147957907) (lf 12147957907)) (node (lf 1450033) (lf 9371810775139363586092) (lf 1450033) (lf 1450033)) (node (lf 16443416773) (lf 6051225687487578062860) (lf 16443416773) (lf 16443416773)) (lf 17114816747)) (node (node (lf 88521223397517) (lf 123155503644696) (lf 88521223397517) (lf 88521223397517)) (node (lf 2023575) (lf 135802302988339) (lf 2023575) (lf 2023575)) (node (lf 9371954918371161129118) (lf 8781532962685419290638) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 141304358772929)) (node (node (lf 123708011454621) (lf 14228717652) (lf 123708011454621) (lf 123708011454621)) (node (lf 103916399599773) (lf 806234503990509600) (lf 103916399599773) (lf 103916399599773)) (node (lf 59930565189677) (lf 6936768495413189017636) (lf 59930565189677) (lf 59930565189677)) (lf 3408183))) (node (node (node (lf 1188963496369373188) (lf 16107724912) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 128655344107682) (lf 9298185919634883772444) (lf 128655344107682) (lf 128655344107682)) (node (lf 13490487432) (lf 78074452492296) (lf 13490487432) (lf 13490487432)) (lf 1859795)) (node (node (lf 954862087519273092) (lf 1035935129564659776) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 132503030849709) (lf 9372062976718496792620) (lf 132503030849709) (lf 132503030849709)) (node (lf 6510272537) (lf 8191093036038052151308) (lf 6510272537) (lf 6510272537)) (lf 17249050861)) (node (node (lf 1548445) (lf 94568603549726) (lf 1548445) (lf 1548445)) (node (lf 12953526441) (lf 806222408020246540) (lf 12953526441) (lf 12953526441)) (node (lf 17248821409) (lf 7231862351899992031258) (lf 17248821409) (lf 17248821409)) (lf 3195139)) (node (node (lf 29140078370853) (lf 136354475212896) (lf 29140078370853) (lf 29140078370853)) (node (lf 9298010295745849426076) (lf 846766893926080548) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 132507057823917) (lf 129753378816036) (lf 132507057823917) (lf 132507057823917)) (lf 3162439))) (node (node (node (lf 221195) (lf 1080971123422527516) (lf 221195) (lf 221195)) (node (lf 15906250925) (lf 6862999535715749363752) (lf 15906250925) (lf 15906250925)) (node (lf 6375989263) (lf 9445453616455050592264) (lf 6375989263) (lf 6375989263)) (lf 16712114389)) (node (node (lf 2214797321) (lf 1135023667417153620) (lf 2214797321) (lf 2214797321)) (node (lf 417827) (lf 9298185939426093072448) (lf 417827) (lf 417827)) (node (lf 16846119067) (lf 107761535320076) (lf 16846119067) (lf 16846119067)) (lf 9445881521099734106302)) (node (node (lf 122606352326799) (lf 117659019165736) (lf 122606352326799) (lf 122606352326799)) (node (lf 12819325083) (lf 738668407637180430) (lf 12819325083) (lf 12819325083)) (node (lf 134706081079493) (lf 8781532969282489057306) (lf 134706081079493) (lf 134706081079493)) (lf 3326221)) (node (node (lf 125906229436549) (lf 7895981166252251250712) (lf 125906229436549) (lf 125906229436549)) (node (lf 12819325103) (lf 11812134960) (lf 12819325103) (lf 12819325103)) (node (lf 110621361578709332567638062) (lf 130853695766576) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 3375457))))) (node (node (node (node (node (lf 286727) (lf 3408231) (lf 286727) (lf 286727)) (node (lf 8412526040113556504708) (lf 963880281621315608) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 17114325151) (lf 999902477677985843) (lf 17114325151) (lf 17114325151)) (node (lf 132507192058031) (lf 8781532987974186729532) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 9887652997285959254020) (lf 1116999920575774750) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 15906349229) (lf 1117002670025932840) (lf 15906349229) (lf 15906349229)) (node (lf 16040845519) (lf 90169080578056) (lf 16040845519) (lf 16040845519)) (lf 16443547861)) (node (node (lf 12416393353) (lf 1080987068958376032) (lf 12416393353) (lf 12416393353)) (node (lf 1466515) (lf 9372062987713613070400) (lf 1466515) (lf 1466515)) (node (lf 14698586269) (lf 8707863078881247084556) (lf 14698586269) (lf 14698586269)) (lf 70927023841401)) (node (node (lf 122608365592719) (lf 139649252048936) (lf 122608365592719) (lf 122608365592719)) (node (lf 35738222026797) (lf 999877188910473230) (lf 35738222026797) (lf 35738222026797)) (node (lf 1099008066820260004) (lf 9445732849527552720922) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3293455))) (node (node (node (lf 4630585349) (lf 3375481) (lf 4630585349) (lf 4630585349)) (node (lf 26940786647049) (lf 9371657643955939688476) (lf 26940786647049) (lf 26940786647049)) (node (lf 106115557105825) (lf 14899634270) (lf 106115557105825) (lf 106115557105825)) (node (lf 13577380161132323242032) (lf 130856782774366) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 113261375774854) (lf 1144021519279570988) (lf 113261375774854) (lf 113261375774854)) (node (lf 16040468655) (lf 7084360466799689891884) (lf 16040468655) (lf 16040468655)) (node (lf 14295916691) (lf 122054918258696) (lf 14295916691) (lf 14295916691)) (lf 136905708437688)) (node (node (lf 981871590655615122) (lf 1144052856904466556) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1515687) (lf 9150666047623862812768) (lf 1515687) (lf 1515687)) (node (lf 69825364418591) (lf 7231844330904412749838) (lf 69825364418591) (lf 69825364418591)) (lf 70926621089889)) (node (node (lf 10625756950164884652056) (lf 105565599039546) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 68723570745373) (lf 846761396367941658) (lf 68723570745373) (lf 68723570745373)) (node (lf 16040960235) (lf 103364830920736) (lf 16040960235) (lf 16040960235)) (lf 3457321))) (node (node (node (lf 1543577607) (lf 13087637548) (lf 1543577607) (lf 1543577607)) (node (lf 12550791341) (lf 1026930676673052700) (lf 12550791341) (lf 12550791341)) (node (lf 178126521409540) (lf 5682227753418909384712) (lf 178126521409540) (lf 178126521409540)) (lf 2056437)) (node (node (lf 10537345157) (lf 109964250529850) (lf 10537345157) (lf 10537345157)) (node (lf 62126769446959) (lf 9150548925446248644652) (lf 62126769446959) (lf 62126769446959)) (node (lf 778327) (lf 8781343810401557757964) (lf 778327) (lf 778327)) (lf 2072701)) (node (node (lf 1286299) (lf 95667980976156) (lf 1286299) (lf 1286299)) (node (lf 3825639449) (lf 846775145363636232) (lf 3825639449) (lf 3825639449)) (node (lf 6510338081) (lf 9445732842930482954254) (lf 6510338081) (lf 6510338081)) (lf 141304224686273)) (node (node (lf 1008911880453079192) (lf 16644636792) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 139101174472885) (lf 882803943993278496) (lf 139101174472885) (lf 139101174472885)) (node (lf 13429788193594314408036) (lf 8781442902787499622436) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3277117))) (node (node (node (lf 110511187370119) (lf 109964250251288) (lf 110511187370119) (lf 110511187370119)) (node (lf 59926672416805) (lf 9372080982320913285148) (lf 59926672416805) (lf 59926672416805)) (node (lf 1794255) (lf 6493947543058389352456) (lf 1794255) (lf 1794255)) (lf 8389599349)) (node (node (lf 10268893331) (lf 116561655914580) (lf 10268893331) (lf 10268893331)) (node (lf 132503030833321) (lf 9297996781644673400884) (lf 132503030833321) (lf 132503030833321)) (node (lf 8120967193) (lf 6936768482219049484300) (lf 8120967193) (lf 8120967193)) (lf 16980549821)) (node (node (lf 52229017165839) (lf 125354929586206) (lf 52229017165839) (lf 52229017165839)) (node (lf 16711622809) (lf 806241099718197260) (lf 16711622809) (lf 16711622809)) (node (lf 15369789603) (lf 9445471640749164757018) (lf 15369789603) (lf 15369789603)) (lf 3383707)) (node (node (lf 88255274378863047984037892) (lf 136355548954736) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4362592287) (lf 12013830180) (lf 4362592287) (lf 4362592287)) (node (lf 1135039063399415980) (lf 7231970450385677025328) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3162443)))) (node (node (node (node (lf 1335429) (lf 3260781) (lf 1335429) (lf 1335429)) (node (lf 6912598055) (lf 7896161310237346398232) (lf 6912598055) (lf 6912598055)) (node (lf 70922862567457) (lf 16577429564) (lf 70922862567457) (lf 70922862567457)) (node (lf 9372026984762366017742) (lf 130854501072956) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 11543879812) (lf 109964250382376) (lf 11543879812) (lf 11543879812)) (node (lf 130304007577765) (lf 8265096200508301541416) (lf 130304007577765) (lf 130304007577765)) (node (lf 16174932169) (lf 7231916385199915925512) (lf 16174932169) (lf 16174932169)) (lf 991351)) (node (node (lf 32437673631771) (lf 1080989267981631588) (lf 32437673631771) (lf 32437673631771)) (node (lf 11363716799950966136882) (lf 1144031966519083094) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 16980385949) (lf 130851279847436) (lf 16980385949) (lf 16980385949)) (lf 70927023808625)) (node (node (lf 8191210140627843104910) (lf 116559775957036) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 33539064504349) (lf 12013649934) (lf 33539064504349) (lf 33539064504349)) (node (lf 1099008066820014244) (lf 8781713113267584204826) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3195163))) (node (node (node (lf 9463472261) (lf 3187075) (lf 9463472261) (lf 9463472261)) (node (lf 92919941079177) (lf 6862963500321660567580) (lf 92919941079177) (lf 92919941079177)) (node (lf 141300197695649) (lf 15838576691) (lf 141300197695649) (lf 141300197695649)) (node (lf 17248952559) (lf 130857722298476) (lf 17248952559) (lf 17248952559))) (node (node (lf 1237139) (lf 1135014320159031342) (lf 1237139) (lf 1237139)) (node (lf 11745419407) (lf 9371756731943835041836) (lf 11745419407) (lf 11745419407)) (node (lf 8043744303020015894674) (lf 130851011411976) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 8389615675)) (node (node (lf 1286173) (lf 94568200896536) (lf 1286173) (lf 1286173)) (node (lf 1466535) (lf 9372063005305799114848) (lf 1466535) (lf 1466535)) (node (lf 140202833862871) (lf 9445453619753585475598) (lf 140202833862871) (lf 140202833862871)) (lf 116061638510497148122693696)) (node (node (lf 88521357631641) (lf 117660629778496) (lf 88521357631641) (lf 88521357631641)) (node (lf 95509714816837451367415836) (lf 12013748250) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 16040943843) (lf 8781532972581023940640) (lf 16040943843) (lf 16040943843)) (lf 3309873))) (node (node (node (lf 9597689991) (lf 13087801408) (lf 9597689991) (lf 9597689991)) (node (lf 12550791331) (lf 8265105201110486532124) (lf 12550791331) (lf 12550791331)) (node (lf 1026937276696404162) (lf 8190984947447971807240) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 2056439)) (node (node (lf 14295670937) (lf 1116999922454822970) (lf 14295670937) (lf 14295670937)) (node (lf 62126769446953) (lf 9371954890327439704108) (lf 62126769446953) (lf 62126769446953)) (node (lf 1108007568553951382) (lf 8191075021639542636556) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 141304224768237)) (node (node (lf 12684894365) (lf 117658213859356) (lf 12684894365) (lf 12684894365)) (node (lf 8120705081) (lf 16577003528) (lf 8120705081) (lf 8120705081)) (node (lf 1843423) (lf 8781713106670514438158) (lf 1843423) (lf 1843423)) (lf 141303956119745)) (node (node (lf 15235063971) (lf 136353669906516) (lf 15235063971) (lf 15235063971)) (node (lf 139100905971885) (lf 16577200160) (lf 139100905971885) (lf 139100905971885)) (node (lf 13429788193594314358828) (lf 8191237164420267802660) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3408193))) (node (node (node (lf 900803497552822404) (lf 1080971123154092056) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 33538124849165) (lf 8264916051025648255006) (lf 33538124849165) (lf 33538124849165)) (node (lf 1925339) (lf 84671522357256) (lf 1925339) (lf 1925339)) (lf 8389566565)) (node (node (lf 10671546515) (lf 131954818703472) (lf 10671546515) (lf 10671546515)) (node (lf 1080961229026328744) (lf 9298185936127558189114) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1794259) (lf 8707655913298387664908) (lf 1794259) (lf 1794259)) (lf 70927023726687)) (node (node (lf 88521357615255) (lf 139648580960286) (lf 88521357615255) (lf 88521357615255)) (node (lf 94905178124558541550665754) (lf 16577036300) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 59930162274341) (lf 8707655920994969059354) (lf 59930162274341) (lf 59930162274341)) (lf 3260681)) (node (node (lf 99517413499043) (lf 139654620758136) (lf 99517413499043) (lf 99517413499043)) (node (lf 8523341883) (lf 1153019921904435236) (lf 8523341883) (lf 8523341883)) (node (lf 62129856929839) (lf 107763951239216) (lf 62129856929839) (lf 62129856929839)) (lf 3162463)))) (node (node (node (node (lf 1597575) (lf 3285391) (lf 1597575) (lf 1597575)) (node (lf 15503532199) (lf 8265105198911463276568) (lf 15503532199) (lf 15503532199)) (node (lf 106115691421873) (lf 1112511166905303108) (lf 106115691421873) (lf 106115691421873)) (node (lf 9372026984762097385646) (lf 8781650085962545086532) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 9961448981879698046982) (lf 1080971124227833896) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 8707709976289488437388) (lf 8855401018067335692328) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15034073288) (lf 8781442887394336833544) (lf 15034073288) (lf 15034073288)) (lf 2040055)) (node (node (lf 85232590831888008332066826) (lf 1080990367493259366) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12685058213) (lf 8412679184486756958292) (lf 12685058213) (lf 12685058213)) (node (lf 138553499271324) (lf 9445804899425009385484) (lf 138553499271324) (lf 138553499271324)) (lf 70927023743041)) (node (node (lf 18144022470681) (lf 136350985551916) (lf 18144022470681) (lf 18144022470681)) (node (lf 35738221977645) (lf 1153057303823384590) (lf 35738221977645) (lf 35738221977645)) (node (lf 1108016365720846502) (lf 90170691190816) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3490077))) (node (node (node (lf 1155205) (lf 3359103) (lf 1155205) (lf 1155205)) (node (lf 101716168319113) (lf 9297933718055750565916) (lf 101716168319113) (lf 101716168319113)) (node (lf 9445602264933595545760) (lf 15972810803) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 141303419347121)) (node (node (lf 14161207443) (lf 954870335466537012) (lf 14161207443) (lf 14161207443)) (node (lf 16040452239) (lf 8412580083304722071596) (lf 16040452239) (lf 16040452239)) (node (lf 14295916741) (lf 9445804897225986129928) (lf 14295916741) (lf 14295916741)) (lf 16980599019)) (node (node (lf 33537319477261) (lf 13423018008) (lf 33537319477261) (lf 33537319477261)) (node (lf 2023615) (lf 135799215906830) (lf 2023615) (lf 2023615)) (node (lf 9371954918371161194702) (lf 103363622961166) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 141304359002305)) (node (node (lf 123708011454623) (lf 136352327729216) (lf 123708011454623) (lf 123708011454623)) (node (lf 139101174472891) (lf 1153019921233346586) (lf 139101174472891) (lf 139101174472891)) (node (lf 2056427) (lf 129753110380576) (lf 2056427) (lf 2056427)) (lf 3506485))) (node (node (node (lf 11208351879) (lf 15033983072) (lf 11208351879) (lf 11208351879)) (node (lf 102266259734690) (lf 9298167905236374257692) (lf 102266259734690) (lf 102266259734690)) (node (lf 179226167328774) (lf 9445363544462503018504) (lf 179226167328774) (lf 179226167328774)) (lf 2056419)) (node (node (lf 954862087519273106) (lf 963877535526600768) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 11216124835161333661736) (lf 9371972904725949218860) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 8120885333) (lf 6493992581253686394892) (lf 8120885333) (lf 8120885333)) (lf 16980598973)) (node (node (lf 12684894365) (lf 136349911810076) (lf 12684894365) (lf 12684894365)) (node (lf 12416622761) (lf 1112519958971924488) (lf 12416622761) (lf 12416622761)) (node (lf 15101321377) (lf 87971265249306) (lf 15101321377) (lf 15101321377)) (lf 9482770506746634698944)) (node (node (lf 1351717) (lf 139652339056726) (lf 1351717) (lf 1351717)) (node (lf 9298023808194401697964) (lf 1153009474127421472) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 139104127639781) (lf 122056797306916) (lf 139104127639781) (lf 139104127639781)) (lf 3227973))) (node (node (node (lf 900812294652502148) (lf 954870333855924252) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 11879686309) (lf 8855211866882985787432) (lf 11879686309) (lf 11879686309)) (node (lf 909391) (lf 6493974564656153624584) (lf 909391) (lf 909391)) (lf 7852564533)) (node (node (lf 14429642887) (lf 963886881576763476) (lf 14429642887) (lf 14429642887)) (node (lf 1466419) (lf 9150593972437638709312) (lf 1466419) (lf 1466419)) (node (lf 16846151899) (lf 8707709956493916209164) (lf 16846151899) (lf 16846151899)) (lf 141304358756543)) (node (node (lf 88521357582479) (lf 105564391079976) (lf 88521357582479) (lf 88521357582479)) (node (lf 12685107355) (lf 693632411363393550) (lf 12685107355) (lf 12685107355)) (node (lf 130307497681093) (lf 8191237158922709663770) (lf 130307497681093) (lf 130307497681093)) (lf 3244301)) (node (node (lf 125906229469349) (lf 8264898033328603856920) (lf 125906229469349) (lf 125906229469349)) (node (lf 12953575599) (lf 1112511165563125808) (lf 12953575599) (lf 12953575599)) (node (lf 69826438291503) (lf 8707863098672456384560) (lf 69826438291503) (lf 69826438291503)) (lf 3293535)))) (node (node (node (node (lf 873787397950718084) (lf 3359091) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 15503581351) (lf 9150593950447406153752) (lf 15503581351) (lf 15503581351)) (node (lf 141300197744801) (lf 1071964475467087940) (lf 141300197744801) (lf 141300197744801)) (node (lf 62129856946225) (lf 140750642741316) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 81605370723245044522893318) (lf 878300894926897196) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 61026049777679) (lf 9371954888128416448552) (lf 61026049777679) (lf 61026049777679)) (node (lf 5839167571) (lf 107761266884616) (lf 5839167571) (lf 5839167571)) (lf 13872528070710259515448)) (node (node (lf 102815008792731) (lf 1135039060579942512) (lf 102815008792731) (lf 102815008792731)) (node (lf 9002857885867424759972) (lf 8412724221582542372950) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 69825498701911) (lf 8707556835206096961550) (lf 69825498701911) (lf 69825498701911)) (lf 70926889590849)) (node (node (lf 35736342732825) (lf 102266661453876) (lf 35736342732825) (lf 35736342732825)) (node (lf 68723839311917) (lf 806234503587856410) (lf 68723839311917) (lf 68723839311917)) (node (lf 1925227) (lf 8191147090228696973344) (lf 1925227) (lf 1925227)) (lf 3277089))) (node (node (node (lf 1613957) (lf 3277185) (lf 1613957) (lf 1613957)) (node (lf 792726454291169416) (lf 9297942725255005323292) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1614019) (lf 17180917811) (lf 1614019) (lf 1614019)) (lf 1007733)) (node (node (lf 14295441555) (lf 1116999922052169780) (lf 14295441555) (lf 14295441555)) (node (lf 26941189365801) (lf 1144024268058640428) (lf 26941189365801) (lf 26941189365801)) (node (lf 1745093) (lf 6493947545257412608012) (lf 1745093) (lf 1745093)) (lf 17114816731)) (node (node (lf 103914654638235) (lf 131951596797976) (lf 103914654638235) (lf 103914654638235)) (node (lf 9076653869361316282518) (lf 806221308240166920) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 9371954918370892693662) (lf 9445615749340171108366) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 141304224751857)) (node (node (lf 123708011454617) (lf 14362935382) (lf 123708011454617) (lf 123708011454617)) (node (lf 139100906021037) (lf 792721498770374688) (lf 139100906021037) (lf 139100906021037)) (node (lf 68727060930661) (lf 7231916400593078714404) (lf 68727060930661) (lf 68727060930661)) (lf 3424567))) (node (node (node (lf 1188972292462395396) (lf 16644595832) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 128655344124066) (lf 9371972895929856196636) (lf 128655344124066) (lf 128655344124066)) (node (lf 745551) (lf 8707502788712033533960) (lf 745551) (lf 745551)) (lf 1859763)) (node (node (lf 2080579607) (lf 1080971125838446656) (lf 2080579607) (lf 2080579607)) (node (lf 106114751783081) (lf 7084360467899201519662) (lf 106114751783081) (lf 106114751783081)) (node (lf 8120885273) (lf 90169349013516) (lf 8120885273) (lf 8120885273)) (lf 141304224653501)) (node (node (lf 12684861581) (lf 105563719991326) (lf 12684861581) (lf 12684861581)) (node (lf 12953526425) (lf 1112473779751305228) (lf 12953526425) (lf 12953526425)) (node (lf 17248821409) (lf 8191093043734633545754) (lf 17248821409) (lf 17248821409)) (lf 3227907)) (node (node (lf 55528357437477) (lf 138553498501216) (lf 55528357437477) (lf 55528357437477)) (node (lf 9298023808193998979228) (lf 846775147242684452) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 139104396091565) (lf 130852890460196) (lf 139104396091565) (lf 139104396091565)) (lf 3211591))) (node (node (node (lf 1155085) (lf 1116999920441557020) (lf 1155085) (lf 1155085)) (node (lf 12684992677) (lf 9297969753449839362088) (lf 12684992677) (lf 12684992677)) (node (lf 7449731087) (lf 6493992579054663139336) (lf 7449731087) (lf 7449731087)) (lf 16712114357)) (node (node (lf 10805780631) (lf 1008923977362178134) (lf 10805780631) (lf 10805780631)) (node (lf 417811) (lf 9150666030031676768320) (lf 417811) (lf 417811)) (node (lf 15101288661) (lf 8707745985290935238668) (lf 15101288661) (lf 15101288661)) (lf 9445881521099733975230)) (node (node (lf 87421577519247) (lf 123156577386536) (lf 87421577519247) (lf 87421577519247)) (node (lf 16845856923) (lf 806234502782550030) (lf 16845856923) (lf 16845856923)) (node (lf 134706081079461) (lf 9445615755937240875034) (lf 134706081079461) (lf 134706081079461)) (lf 3162383)) (node (node (lf 6641602578041397330052) (lf 9150359763266782461976) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12819325087) (lf 16577331248) (lf 12819325087) (lf 12819325087)) (node (lf 110621361578709332299202606) (lf 140749300564016) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 3514795))))))
set_option maxRecDepth 524288 in
private def p27676 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a0c7c6438186060ffc1c04fa58aaa3bda7d1c9bb13621c444db4f5f814a02a400b8f5e9f430c0c1c044d18d3a13427cfc69d088213427cec1470a2d3e6e20582d49f331dd4418876b1f2f03f402e4f958b6e198a7c9c1cd04b93e4618a81fe9f1f16cc78948219042190a7b5c01504053cfe15b85b31ed5202e40588311e7d3e3625c8f8b9ef2198a7c4c43f08a93e1e2a581a89f0b26d424989aa9f0703f40304f2982ca151c07e81a680c7060c794406180c6000403047ad866a10ca3b6c2d70eda20943d64f81897e3dfe21f8f7e885b03a42164f7f807e115276ac69d1da93df629b869d01ea134279dc5410a7202942518f3a9ef707341024f79888616d42384f778b6e3dd62da86629ee70adc79e4ef189da3bc27b8cf6f08e13b4e34e8ed29edf16c42d786629edb102c0d44f6b84be00540554f6982a2145a7b3c4f70b6211c27b2c1510a293d8e2ad84969ec3075412f4f5f8c0611c27aec5531d253d0601c8f409eb7110c3314f5989da3ce27abc1cd04ad3d562a380fd03593d4e0e681fe9dfb130477e4a81827a023253fca81070a29fa7a8c35f08653d3e2af8ef69e9b040c0374f4b887e116c7834f4985023a127a3c55509353d160278e388f8f205c3e3477d8f961df27a1c4b101aa03ec02e4f418502024a3cfc8170f3d3cfe3d582d49e2b097c78a825a9e7b16cc30a4f3b80aa134279cc5b308e13cde276853c9e6b13b437a85510a793cce15b85b31d413cc634186ea9e5f02c474f4f2d809e0292790c0231e413cae2d9825e9e5302c4793c4f9024d3c960aa808c9e47008c0414f2188c23c422a0c69d0d32150278fc69d0d3214da2cbc32f0cbe165a78ec15703913c6e15680a69e33008c02f4f1786ee04a23c9c8170f253c560e682968c6318c430a4f13839a097a788cf0b01053c3e14582ec885f107c217833e9e1b0c1c182801e9e171e842e54f09856e029a3d7c7f90f5d3c1e01f84bf08a13c160bb817b067d3c0e1068e349e031e842e448118ff2204229fc363021114ee29f84670a751826234846f0a711806304860108e13bfe07884ce9d671a642008eb28dff1a6437f4efd8d761baa77dc36504853be635686910e1217d43784ef78c5e126a77ac05d0eff1dfc41787689de70ca419281929de3154c28b47ed8fda118a777c04501063bb63bb805f1dd720943b64e7d8d2e39f2354c6970d513b062588512906f3b0441b4ee99062202a352c3670d493b9e1fd873b08750dbe17d810f06dd3b9617d836e9dc720e441b46a38d2e0d943514ee189d605ac08b4edf837a10e276ececf01053b6e3c087d590621f5276cc78d0ee53b5e0158ed101013b5607a8ed389461342768c4471d9f1df43e587da9d9b1f8441287828f8320e43e04217842e1662765c18f061d3b2634b86a29d8f1a5c3524ec58d2e0d943524e45880a184a414c68110511ee61ae83fb05d610d23d2c229064239143d247658eca1ee2187c2f9061d3b0e34c86b50df53b0641c88268f4f20743d34ebf8fa220ae416882a9d7b370c6e5826919bd3aee35a86ea9053176c375418f8f6620a20c5c18b066a063a75cc77510621e7275bc6970cf63ad419386a2903f1a5c33f835b0d451d9e3b3881f0c853ad62b185988f6720d43d94eb38d821bfa3ddc7670f760c82402c83910093ac610f86070b35206e40e881a9d5f196c19f4ead8f9a104a755c3030d321b04331431f86020c7a1f5c3eb1d531abc1b6c2fb06d93a9e35a86fc9d4b16b47504ea382a20722750c1cd04b13a7e27981269d3b1a7407684a3099d3a6e34b867b14293a6632b858695271a5c74c458f8d2e2a4a2c4c69b043615a42cb443d8b1219242c74439887a0c9421c4e9986ca19f43534e9795f62cac3948b2e9d2b0c94199824096632bfc598870d16653a4e0a884bf0a2905d60ba8e918162049a747c03b01192b1656284db15913a3634385849d171cf41fd86fe9d130d8c121414d829a3a1e01b808c885b0d7c0d98108883b10b420e833e9d0b00e40474e83901a1f5e41287d69d030ccc21a4e7f806e056c0464e7d86c21aa250fc697143d39ee01d808e943f0d943544a1b851a023a122c2170b3508fe11f8327048928561b286a69423284450a8a1b09aa287a54cc3670d512a4e1b386a6942f285c54c8a9b09aa2a4a50bca17152a135c5474a1789b613845464a11941e285c26b8a10941f136c2708a0e9cf3155c29f4e778cf61a8273ac2d30eea20c43d54e73854e184a738c0830ec31ddc3b087d7089139be1aa84369cdb15bc01684489cd71a043314e698b5a11c2733c5a708e1399608180d29cc718e424d4e6183d21f643d1c7f90f450dd627a866282e70dd40b981249cbf0a7404d4e5d890a126272dc4f908e1079e01481e70105396612a8470810701e40414e57801e393a72ac02d044e012c02f46a58cf21a92729c00f0512023a04dc07b013539462428e4c9c9f09ec0474e4d854a029a725c83510411f7641787dc9c93187c2e44e4786421ec4722c8390f75390e026809a9c8318ac71fc4830931031e20386b5018d38f63b98e3b905e1dfa3c6c82f0f191e8640887f90ef5079e0f38777104a1e8271cc485014d1b3633886cc818f1a6429987350dfd02ee05d80c7003d07e620086c1070107b60f681f9003d183634c860d0b3b087c2ce4e3781da133a71ac5610b25) (q (ReplayFast.packedGroup 6 0x42d6192818ca16705942758116a163015c19f4fc783023f1a7ccc0451f3142be0838fd8a15b005410250ab896220b2854cfc10f79429e0b08098a14b1da471d90a388fa059c04c50a1809a11e484fc1630262427604c8e3d01013ea60e68fa8a1371b8c2608518a1330794331509786b2042284ac0fd1e9d424e3b080809cb716cc72d509184b2097410983fd0575423e1448092a11b1dfc02f508b84ca020a844c1d50ad542068408e42a10f0d7411e50858162034c0f5801e9e13122c78450838aba145a0e0c2df038142063c08fbf010516ae2d585a90cc541fe06980d520fb1a2c18f507b82063ffa83cc1d50b1541de22c82990b22184a83ac77d0fd941ce7e286630b5611c2838c3351d4d41be15b825ea0db1e2c3f8506b887e11c2834c4fd06fe04aa833c47d1e7d419613e85e4a09b11f482641e5816612ba06ec02304ca089c791877b0eee1e8c77587d71e320184223800701f612c40f2830901af037400680d6a0c70a0c101506189e213cc7d0505f84ca089c7918fc11e3141762d6827d04b1416e2bb857d089a3f1428c90598bae11c282bcfc1010541563718fbb8da63f147dd8662a0a705c4805505184ca3954827cfc11e4540be3c087831f7e1f54775902f1e4541360b58098a09716b42f250498b023e02823ce3d1c85411673c806ca0871b742f150418f023efc042503f808a017a81ec4010d821c0a321c5730fd6190a776ceed010d40ee78280a501520154155833ea073029402a833ea06f128c267500f88fe403a81ac2a51d4940ce3ed877d010140c63ee87d2a05f00ac72581df089140b614c8ea4a0570ff47d050298a56409e3fa87e2851b00e4146808aa04b1bd429b50238d860e02810c33f203f03bc079801ea03b38ec04c501b8d8e173280cc27b1f95396e2438e5aa02f131c3b487dd08ad40567ec806ca02709ec045501184f639ea807c0451cbd403621881c6a01704ec7485009854a02a2803c13b1fe9401625d86629e7704ec79d50038af6160c3314ff5807a3fd27ffc0331ffd4006112805e9fff08d40364fe388363f8a7fdc02301013eae0818faa9f4b00ac2234f8d808a02627b9c26d1e453d7e07f8105067d3d3e022805c9e7f011404d4f3b8162035279ac4ef09e215ec3314f21809a3c0e26384569dff0a74721481d82d62074770c00501313b5e2d0829d0bf939e61188239067d38d60268456941f01143b98e3b013520fe2458f3e86a3008c1a8483986063e3241ac4891e7520c62458f5e905f09b4790482d80f23b5a412c2771ff5208e2418f4e9043121c7d2481d80fa3b8240bc6931e0520062408e788fff139c50747f98d2638d22c9c6930b250dc617d83708d3f1a3c34f46f38d221bca378c6910de1047603e811c822b01f408a411b80fa046a08cc07d0231045e03e8116813b01ec04e430b85f20c2a186c2f90619025e03d8096813f01ec04f409980f60262040c0790101021603c8084810f01e404347ef89163dca3e5c4871e690c8641683208ec71f2c3b147898f961e223c5c8310f15002641880088f2f1ffc3cb47eb903a20023f4c835104102b641c80ac8f3320e43cc47c98ff21f223f3c817107d1d7e412875e8fc320943f0475d905e1d723adc82f0eb51efe41787ee8c87208c32144638fd6118a3c5c7e908c51d763f3846286431efc19040ad8f1602b2004c75d00111d8e3b180088ebf1d7c004475b8eb60022721c47900f6390a77cc03508a51a9634b86a49d6b1d3473e43f387e63be210bc69b042d3ac62558efe9d4f1a647534e8b8d363ac23dcc69b1d691cee39d87b89cef1a647454a998d2e2a6271bc6971ced285634b8a14848b1a6c12246fb8d321bea381c6990e051bf634c86fc895f110425746a78d2e1a9a350c6970d411c0634c87008b331a6c2cc459d8d3616722cac69b0b29166e34d859a8ad7110c2b5444f887e113a229c43f08a5195634e8e36899b1a7426644cf8d3a133a269c69d09a5115621f84548573122c15c45978caa165a796c4851e593ff639f8ec49d4b0a0c7524ffb854a05c405484691d413fe625885148feb205c3fa424b8032092c0954ff784ee3a827fac33f020a0c540694fa984ee080a3bac0830eea20c47d44455808212f42c184549f8b13c47e24ff384ee07fa7f8c567003d3fbe23385149fdb0aa419f48198ff220627f5c277054a073412b8ea108d216dc1c080a89fd31bbc2fe4f1b89163c6a7f2c12f1fc93f9e0a88fe5820607227eac1031fa93f8e2158fd89fc300f41014fdf805609cc2b78e709fbb1aec12e4fdb80f61dac3c0805d013203ec0b081c29fb30144029833e9fab3f5406a4fd782a225421a8cf1900ba0d443d24fd5802601b27e9c4491d0617227e8c02f01193f3e26c805c9e0f10fc78347718f961dc203bc1411d3d01d603a800b00ed3f3634086ea9f9716cc15382589f93156424d4e4b80963c623dec04b1f2d082619086431c961ef2100c209001e080215cc0570572029a7e3c17f067d3f1627786629f8700ac738478f90621e3a7b0c5b51ec1114621f84509f831dac7dfc8310ee93ef60fa823e9f7711042384fb984be07e618181f89f6f2364472871111c13ed627685149f67004c0524fb18d7e1bfa7d7c2b3067d1eb61af87ad02113eb60278fab806201b27d4c76b00b93e9e34e805509a53e3628b85150d76) (ReplayFast.packedGroup 6 0x13cc89c520b82ba145a904c6e70cc54236846900ea3ff13b424091fea40f04c40404f1789e6052c78b5205862e0802901c33f1f5e0dcc12b513b828a44ea900c5170a2a11c437386d709723d6a8ffc54f0a7947f68ef8f2aa30b11f48c242d3a2060b4a0acc1591d0d47ee2368618a3f3155c24b51f78e8e07228fac5b30c3147a68f4809aa3e707348f8c46d003d47be80e805ca3db040c03a51eb8a16036a7b5c00b1ed547a63c388190bf9479e13d910ca3cb00cc7d451e3892627728f0c5630b29477e7598618a3bb00bc04751db9cea021278ec4271e39476605a816f024d475e18b81fea3ab09fc75051d3829e10a41ef51d1845e072c0ff51cf815e040406c51cd846a0bd28e5c57f0af2198a8e4c1671569471e1bb825a9c6b11e471a51c58dd2156c0ab85e90a2e470e2bf85791f8947061418f928b4b16842d28642a0ef013471d87dd20ee026a14ac29501214396790804d21ca1f928dfc04b098e40a422b51bd850a023a8acc137010d38d63ee8e3b009a38d404c84c522b146ee0e6837704b946e623785d30a3146de2a78496a36b09b404151b38aee15f48d8cfc50a2546be0978ff8a35b128c07a84cea35702e425751a99db202028d3c0811db204628d2c481099d468e025805ca34311dc22b519f8032003c06c519d839a081a8cdc54b0a8a36d2104c56104114666098913ca32f0d7c21b519581da134219ac335064a04221d8c1df03c20ec28c9c957129a135c4a74775808a1dd28c8c95709c225428c7c03d01b2463600c8204a15b42b403650e9806243a4036518b806a3e228c4c4c5230f11e471a518582d63e328c1c26f010d460637486e70b0945fe0ae80d682bf14cc2038700819b34c469d856f1a91024e0af8092817f033405f801ea2db133c5084ce1a0062aee0208f88956b011480e805e956345b46704aad99ee33ba553c15707b52a965528abb155a0e1455a4aa5954a2ac41c88aa6954b0e2c1cd8aa48eeb008c3ba517d81d2064a073c0eb01ce007a8bdcfd9003d45e60a884bf007e036a8bbc02b01053bd60228ef501350ad615882b5067d45d60ab91738dc2146a8b8c5850506162a8b7c1510a3545b61368cf6903b1e3471d847d103945862b690938056424a6f5c0f1003d373618281d51f8937168b08ce69b7b09d41398dbc99ef33dc6f5826f1b8933de13482651b9933868b48cf71623098c6704b0d99be15bc6864097808a025a506c40307fe3caa504c67d0d4d281e5038b0d1412136c5064b0d89be13745884a079612281c2738b0ca2d709a48b2516984da099c1358cd8a2cf09b48b250e18cda43828b2c02b1dba111a8b1c69b0d32183a8b0c27119ad457e01e80d2964311ac58ec33100b23c3258cce3b1c85284650887ff162b2c5426e84d916392c5658c84e316411ffe27287ff09be2c528aec4c719d518c637a8630a2b709b430f85caa2b3058429c4ee19dc2045a22cc04d08b1455e8a18f228f570b543d587a91f7e38ec0418001012d4556098826d0109454e237812304bd454607980e900dd453e24284969e173c2c043514d8512452e2d6825ca29311d426390c2a28f041421581c8a08b040c018841b084e10ac83f8fd9015e41128a2c1710149450e01180451e7e026478c805d07e2037c15f820b06a14506095913f8032097289ec02b010144ee058913986ee04aa89bc81f03fd44d638086fb064a191c7644e778d6a14bc73b46b9803e3c3410c833e8d6f1adc35c8470a267002c00a8206a26305ec05447578eb21d5c33c8a14a25f16cc7fb512d8ab6126a895c3f51f4106f60de83c5086d44a639984050c163a9a893c6050e0143ee03d816b09d643ec04c512589da121c238512380523fae1398082904b20947f5512184ee073423784f309e23a8412e82a31f41447e2038702a23b12bc2d5511b8a2a146c27486c714371d7440485ca807300e450d460988d2182429b84070df944662d385e2a22f1e9c3da50d7a1ae3a4288ac14109e61452889c2991c8544462378514a21f1544812510d806e056c049500589864012812c4872049407680e876882eb04ec0ba510b8ebe1dda884c48902fa0292883c43105e9441601185c90f42020a881ce3b0f5144062a88516a1ff38ec87650fd89f2064287dc7890fd9438e34490e2a0df16cc8374007800e017a72ac0271ca943e635d8fa0a1ef009480b50f5803e030410350f3844a0bba0c2c185014943a600980d89cab43a472a50d389ee434a878c4f709ea4352877c02d0ade112a876c04d08f20262875c7e108c53d0e0138f43088d43a63b5856f0faa1122873c54702ce11f402684c70a561fec872c7892145438e0fd831e813b0a7404e4e5f88fe397a870c3490d3d437e28b85150d061adc33150dd8ec61f6c22450db8a2a4366258844688031b0420086fca1af0ffc09550d58aee15f433150d38b6e11c2868c56f1c91433e3eb8446a19b0cfc0838faca19703d42694e498b423922864c04f1c99431e3408586a18b13b473450c3826213ac0b2852b0fe21fcc3c787e1022e001422b4fed814a3fb405347618ec2021a860c4b90b55418e0e690629f5f0abc7d750bf89b2069a0c3c185030e0cfa7f6c4031fd912ae25584d0a17b051c058812aa02f1ef40258475202d42ee27685129ff71dac7df8ffa8997132c25750b98d6e1baa85bc1f1003d))) (q (q (ReplayFast.packedGroup 6 0x15b40f4848505ee04dc59e85ad17ba2e9c2bf84f3016211c4095837f1eb5046e1d68b39090a0bec17c802b209618d45cc80810ef61f2408d826924de0ea42068bd6823700ac04087730f1a0bfc17b82fb167a16b42f486d30dc63d6c23884e909e6046c5d34b9996862ce4825863508720eb4242928b17762e645e18bd709e609a420688a11cd12eee59c928b025e2d0c8258635087218ac1d68485026e2e9c2d68e11182213cc03185e9082211c46038ec30dde23921d6cb39168600ac5f88bbf026e02043bd87c90b5a458417d82f90bca17a431a86c7075a301259cc485168643742b692a71672424a59dc15d0a312ce62b686e903d24aec5dd85790afe0bdc59c813116763f148e08e6906f211048e54b398af215fc17b8b391f8a4704734837908821e8a5ddc02b17762e7409891a9010205943bb8be30fae153c2768ec108954a9e2b68bbf254e4aee279913aa57302c40a2803d062e036a955c2691ce14a9e9538ba2a05709748158258a0a70bfc17d816102fa04742758c0697eb09942d68bdd0bd23a948e086d3205521ce59e82f7241a2f749558ea4822b0bfc17d802b17e2414c5d1813501021dcc3c681150236058427484eb17ea12244395053821613cc82952ab840e0c547d7519d830649c20b9c5ad02e5414e8298ba28f8f09a493787c701052e3601e831723392d0e31c92ab0f2216b45c68b4305fe0bf401580790bca15b422487d300961d6a95bc48902fa02a28d4c2ff05f600ac09891a902294ad6344831ea567191c32b858aa0733c1481c52b18d3a03d419f52af87ae047c1ef43ad881e0eb2955c63925554ab617782f106ba0902955c5ad054a09640ea9035088a4aa62f2858b0d02179a953c13121254a963ad8768a54716b412e91c120f13fa623d8fe8a54304047d64b8d8f224a745c6529f8dde266294ec48521913cbe09d8f2ea1f711f487d5085807a4212861c47521850f6e76183daa37f11d48df50e588f243928e4c47d23914a6e0138f969daf187c76b418f8692063a790c4791e41456601191589b7b09b46de47ff81f61ffa590c32f16414a6631d8fc8837b0d540de40ad85fe02b2934c28724d1185e1fc8616a39f00c48e751d18066474222cc47908b1489e1f79226a37709fc8dd51758aba45d2917c3c7245d47062d691c0a11316d4844529781da3b4a758c69d1d614a5633d86a28f470bdc5ce8b3923951e462d68791050e1ba43d185e883d300ac0f4528f8c72179a4f8c9ef13761c7c4f85279884e0bd23c8cc090f2200ac03d82ff05fa013423c875b0ebe442c3b98783025e020c721809904de0a640b08f2f1d4a2e72925c0e903211e8e2b6802b00f60bfc17e87a28f2300ac03d82ff05f60bf493c81352496301c0b584eb023a1e44026875ea49749e409a8b3d025e4a3c17b84ed0aa63bc484d85150da612e4331844324954a4e2408e62a52312042ab8e6290e7154c17d90c50a7a07e40a88872a51f4a2c93c528d9db2045293cc07b24f14a2e098813517854a2627981410a2d4a1e3638518a50b104416a528387ee0aea86ec5ad21171ba42f447a3809a43720f4d08b04ca1dec3d181e8a50316b42f3417386ee44fc092416f816205cc213813b22760ddc13c846f247609741ea825b02de005400783130d7149be134926ea4ff1a242c2527d854e0bc293dc03102063cea93cc04d22170bfc17e802b221644f2722ce450c1d43be01990eea4ef13b493ac5530a29475e01e91d683d30bf417c802903d146be7d291af227949ce31a85e6a4e3051c7974ef988b63be2937c2fb05f204dc20583a8a1a3099c868526d89e6052c28c4173827e05ca935c27906e60a8c12b52698b5a0dcc12d48398902153c41c52678a8e131c23a852aa4cb153c24d4f4d80623d32931c3671d91498614491dc9f9f3f3c22b525f8fa61f6c71d877122853f6e0228fdaa4bb02f400f525b8a0211c292cc04521453d0e0a38f42a4af11c47adc4411eb549563ed87710f79429602290a51f2d494e33e86a0a4a341dc3b44983847e260a7b8c43f096e13fc7b850f3853243ca71fc6331c7d16c63098611080e16c4927c5330dfd05d627c8174a49b012c781524b89da1204734524980961dcc3ee8f02a48f16b412c50238c721262091c1232045491613d8090a48711f404c524189623e9291fc481093548f625184cca46318cc22d8e3e800f1ddc7758006a3f312048fc5151809e3cb48a88f448c2f06cc8cb46118c2e11a4308418fa462063c870523b8162049291cc13b02de3cba781c4751e050f6e3808eb307f60f6a897c2a7225d48de1a9869e9d531f0475452358a1e0f52919c673061d48c6336830ca45f0d54916c685063d47a63a183611d8d43be11a82029dcb19e435046f38d5e3b92356c6ad0de53fae23f91e89d9f00ac7f58ecf21dd48ae36991caa4531b8428b52278d661bca7fdc023008a3fec02f435b8cfe0d6a22fc45f022d0d6e1ad86a6a44b0d6c33f831ea0ef11e483b47c78f8e1de2911c6332259117e22f8098a4431b7c2f3521f8dd2179a90ec4412329486e42b801ea4331cc47635151880601bc0389151020e084c19f521788de44ea90ac54b10ad43a63508a1f103e19f487452138cfa163a3fdc7890ff5484650f8a9900d9483e1e48438862300cc188823703fd3816702826919fd4836014908aa273) (ReplayFast.packedGroup 6 0x323439589e487e3053c213827304c216f41f8847f1bbe18cc93e43f184e62f945f4802b00f2156c9938fe709620fc4643416fa27611ac0b753278ab614547f384e9190e1e2c7ed53258b72111406693251f85488e2419222a64b09cc69852a7862e4a9a991c76b0f02450a990d2f90f014c7e13b82eea23700ac03c861d0b42172c785880d025e1f5c86c911aa54f4a9c8eb531d84ee097298dc4ed1c694c660a88fd4a62f155c91f531584ee3daa989c61d23614c462ad912d02a23fba5f1c61d17c54c3e7918fc11e9d4c360e491e90a354c0e14f8f22a31f207c8c752e78d9604d4785500d884e4b9a738c56d1ce13f9698184310c76157c9828fe5201a098417a82f100d60a640e4812f261700ac8238080a01b4c142af863b086200ac806806b05e60a6484047598d2e1a643ac500d886200ac0e4900d025e0584043925fa1fe1dca7f2d3030c7610c47f2826104e647346984fe5a606157c21885b90056111492f80cd08921f6c3be8fe5010d497e981863b24bd027e0b0809ea40b0a2c902525f8862497a14fc47f008a1dcc3bb8e3b1dd6026404d829f00b94c1e98381c8a61303347e1530781d20712972c26125c94c1631d92fca6071114980c63b08ba4bf297fc44508b94bf62af849ca5f71e0c3f08f20a5cf0a2c17a525f84ee47321f8d25f088d0d463ea92e6853f037c1f8829f06a14be67df87d5235d4bde10e86b8a5eb119424d52f3826205940d44b378056144c28b84b1025e2cda2fcc6910d2617e2978c4f30296145a977c03122a12eb618b8bac9f9f012c7e752ed828e2eea7cac25f1ec23e5285dc54f217520fe0fc883ea5d7151c7b650bf89aa42fa974c0af01b54b9e22492e58ada2e32971c15d0a3545ce0ae9172a3eb02bc8fa52e18efa46d296fc443039e007a0d5c549082206aa942c62325094b76279812ca5b71a042c64837906e1bc273ace7523694b667998c7e8b4b055c28d45a38b46169296bc5b704b14b561aa833ea5a715b47e152d188f61d6a7fac1511fe9286e23d8a1a825346ec1bb813f08de04a2967c69d0d3214ea966c7371d4d4b2e1ef824707b14b26109823ca58f0fdc21a52c5800a3e5a961c0af003d4b063ee924ca57f058493852bd8f1e42ca955c3790cc54a9e00c915ea53f168423b875ca51b168423b878aa5171d4421c526f936a27ac90bc3fb0e0147d6058818ca38b056c28a51b982c206aa880c4ed220104660b08118a36316842e551a981b6006410350dd88d2029a40bc7e9100e205a85ed217237542de24586990d3641b615b91f4a003168430f9000a0cb01f48324ec1820e3b02832c4eb20da14aa829c3f9079210ca825c56f1b2d40ee2b78be2816b02d400f5001805a15bc1338fd29fdb0c0418282049f8f0c1c18080d89f670c04182864d0cbe16141024fad8062040405780d49f3702bc8af422f846e08bc19f4f91828a04aa7b6c4c70a553b46074833e9d830c548af4e9f84d63e6a608c1cd1821398600f80af1f5d04860778120982309fc8eb4c0782ca2f0a602c15d0a292fd613f8f3297e33f1c9384be38b423f4a08ec36b02392f7601982371f212f5e13f8b8c978704cc7b64bbf8246097a50dc5a10c3e286a0d4c4110a9206a25dac1cd17692eee2798518976b0ddc13f82568a570594275852a97671bbc5814bad816205148af475b80fa1d6a5d3d0df08e104861ff812103192e8e09b81a8973313cc85e4b93881e06a25c3c04f00663c325c1c04f08b907f60fe90b697030c04182820696fb010c8008f6a830b01540c24b79862e053c5bbc42707bd2d0e23785e690e700f45a182012266081c116823310e60c1481c4b4386020c5481d8339167b015c7f64b398bd646e42f44b379da2021a439c2ab02f6028a3e3c1031f591e8e14886e90bd51e462d690648ebf0a4490f475b89d61d72252c20122660b8405343ab89d6059408c43a98b5a0a9412d437f86020c0c1ee42fd860e0c0c09542f781de03a48af41e98b5a178a08ac37f022a1e442ad8b4317020bf45c18269166e0bdc01585ad01061dec3bb87c90fae0ea42f4856d03d2112c5be84b10afe15e48d843a985f60be436386dd075610345c942fd86fe2d0c3c8811517022cdc17b82fd05f200ac37481570ab6145c28d846f096247142f48b7d0ada0994730844a86ff2d0c3c8811517022de41bf8b830dd20ea45bb91a902ca2e1c1d6c54f09da482a1d4c791022a2de45a18b8106fe4aec5c1437f80561f1a17fc14102e23ecc74f411b839a40aa08acb4305fe0bf40158079090a046c1bf855b225a04541d4856d075a176c0f49093089204bc3e987db0a2e1e343ad877d09de13c402180830f46029413490528753046c242912d0c5618d45a1837f022a0bfc17d802b07524424052816102e205ec38084a50ebe09a409a928d01051d7e6038bf518224a7c70844a5974e2ed45d98bad04d24a7a1d6c56d03d20bfc17b82fd005601e40b880a50026010c3af910b0eee04bc0418127024a09a427d86c3167a472c5ee43a986fe0bfc17e802b00f2002c00a804300aa1d7c3bb808304d221ca1bfc11b090a2d0c17f82fb05fa00ac03c855b0dd2055c28d85170962129423784e909e613c422391650bd21f4c3c6875b008602940b0811d174609943d1411b96720eb408d856d212615b4015928b06fe4aac5e1437f825e)) (q (ReplayFast.packedGroup 6 0x4bc09882a5090a02a40e6825706063fdc2da846f1c72015c4f18c0f1ae620e45f882330241025e897827504c20af404b90930ada2e347fd85f9044a30447074b8d971a34da04bc35104ea09840988c37008a04c4097802b012e089402f91c90ed61f54224856d171a303c6b98e09224220e45cc4c379a6e4aec68e4097808a04c409781cd225e00ac01e91d71f5215b422487d30fb638ec3b890a31e9e065c7c6809708fe0a646098d751c16095c5d0c4f310712e761a8827504c23f7c5ce8485054a38e4054801500ae015412b830307fe2fac6e5833f104a0c4c2108d6105da04c41b1882d096245fa5cec35104ea09847ef82bd0056372c6988b9d1bbe120c15385b31f96209412d801d1ac20dac79c813102c613a48d34b9d84ea3f7c01585a108fe17e40988b9d1ab649c40b08abe8bf316840228fdf005601e48858081212617042fc4b9d826211fc01592bb173a2e8414f802b00f22e745d093230faa1e2c27491af0a9e357c0b38abf81fa26ca1a8c27504c204442dc8c3706a22f2c55f8da686a330dc13a82611fbe04440158bcd1792369c694912f1b7211fc1a893228bf31dec40c829f08fe17e261bcfdf0222365a55fc2a51fee16d44f14ab9854e3cf20e7c03d062e48148eb8019039e3a3406d49e3839a111401e8bd7062e30442b68e8d0b0a08b411990930c8a480c09792e882ff45cc6f04121807a09dc7fb81cd04ae3ea460881ff08da16dc1ff8fa1024207f418a817f216121ce3ee8772904b44ec23791c6885703f42a58131034e3ae404043f182223f7c63a41c784ee0a947fb8f6b21b905ee0e6803d182207fc18a843682e31bb47d187130e322772088c11102e232347a24171888a0b640b88111005611140e38485191a4adc71c80a900ae05ec1f88449186e30e461e8e33085640e431d8c4287e31f4c3ee9301196e493471641c782e2044464684851c7202a402b81c707e208cc40a863b22590fc661f8110838f04440b8802b038e12142d083f1225910ae218842b102b31046228f048fb30c0c182825e87e3186c31d8c3b1fa5071e139826102e204446468e3900ae071c13083f0838f071c31d8de082e3044424290c9088a05c416cc45d1c7d071e17882ef085609020b8c7d902e204442428c39187a323471c80a900ae3c141198c3e82e320943ec8111090a05c471c80a90026015c02a817b038e0a2c16c86cb08ee278a16ccc0f18163fd20e3c70502221f644128171256e1214054817b0e0238e402b800b00562f8c2b684451ed62e04119903918521bbc22e8abe82e300ac5f1856d0222121438282ab038e1c040b882dd225905c630e82d902e2029216cc7051ed644cc17082df103e2ae456d871315b105c614c807902e221cc30e85a118522ec47f484eb251a20520e3c2ab05521214884817d0aae002c96781c704660b645c09038904b09843ec811107e316e422283f11049323615281108fb3044424287d90c3644b23eccc8d022212140158f01186e11247e987d90fb6167c408877d0b9e021c363812f054a38e4054801504b2097c13c812313c93c0601580790b42020c23b877b0ee61d7440884e92626156c777c6c7166d323613a827304c204442428ddf190e372c2d082a5084e4adc05482ed1bae05c41128d611c964b443b44c4384660bca16dc6cb2625071e242910902fa155c95b81850016005402b8f6b05563fb4102833f05b60d640e34c3f904a109c7874c3b8ade378261bc56f1bbd2de679185a116f1303613c8fca96f315bc78043f196f2053c213831707aa0c0c6088bd707e20dcc11986810b0a19442ad9307067d270e1dd825c901b08d48f245bb853e0202231cb4f169a0cfa1f8c22d05420bb2088c3f11fca0444406912f1f86270c0eb82bd005615b42318e33187e310c9818cb1046a4c5483d44638ada00ac03c8c0d0d8e16ec3658e0f08fe05442ad89e522de13a425890cf08c5303601e81cd04ee00ac10190ef044a30347778cae981b11fc4f1c55b2235270e969828b171920364e1811107e23f946a68d37101a44bc6a5480d8d9600ac2d093130c3a4b9c404880d1a3a1f743eb8175088e3504258927b249a31724e1c3f10706270a088c3f11fca09d464689e302223842604cfe31ffd16f60e4849300e9044613a802b00f207348978e0f0b4211fc30e81110ada11243ec87d310221d742e384e90d8e16f2088cc09181a098401e81d700f243bc1018c99044a4c8c7fd8ab50f16058408884e9201635ca4f1c3f1225e00ac1f88c8d25ca11243ec88110faa109c130814f062e0f541818b770d8e075c2dc844513c6171c30d900d05e208b41fe8bd70d021614328855b1ebe3c724f1c4610b4230ec61b932313c5323613a89c307e127962ad851693872e3c5c88d37039a30440a7831724d608cc1168f5f1f360cfa4d9c04523dd0fc67f2932507e226cc4e18fc28c231a6430849c3805615bc6f08dcb22ca020c36584b10ef6204498989c293670fc44d98fc293c732bc08189d98ab607224d9c14f084e0fc401580790ade459425889b31387377c31993109367168423f932687e309cc13a83f11b9516f62ad8f6887e300ac1f884490fb61dc40a7842704e609842dc8445087a26cc2de89c30c360bd450f89e50e5237824e1c5b9088a10f44e1849313c516f64d981c913b203ec0818f4f1532) (ReplayFast.packedGroup 6 0x16b475281cd225e1e4418185e705420a8c2b686bb089240ac3e987db1c761dc40568c79179a03046dc40ad816248e480380ad169d16ee1ce803d047200241c1826100562e3c5c891c10b5a073431c85e70f221a0435d856d23963d6c8158449016613ec3e9801f08e21f7402184811e0635021cec239001209bc69885bb190e0e7425043a78c721e421cec26f026e365c1378be717d604bc1d3839d026a41146b08fe71372142c93d45bb84de098431c87910ada424c09b80ad1b2d08e6004826f0706025c0158445057a30bc6198d491bba44bc01e8bdd1c5e32b423f80450b764c8c09a87d51b1249c45ce81612039030623f91428013002406082390c7234dc780804d181e18e4015812f026235cc5cc84f30f2220e42b68e0908923b6c85144a18c723c0211cc0c1012e3832071c47d1365030622280e3047218e47808639025e03042de42398012025c11c8d4886a304bc8b04239812e00ac95d90a11b11038e00482390c720d4478082610056111409781310b7a0c5c36887db0ee2038c2508c6e8da311242b687a28b7b0984210c6e90f461d7c5a185a92136162a1a8c2390c7200241a88f008473002404b802b195a352411c8225239240fc7fd8e250ed604bc09887d51b12111c279854f1ff108e604b82391ff6424c0ef856d240a377211cc09702624aec6c441c78a9e3ed2004c097088a00240e38da7006209840818e0d181e302c31c8795046a08e42d687910bce4acc340858b256a075481581db8162076609d80d2838f00240e380091b4d071e1308097193234dc7068639015b00ac988912d096211cc05684468013025c2228009038e053c0ec41c7838e08e411a803104c22f2c5e78db70c7216b43c885e725661a042c592a31eb607541b98fd9258639e20ecc103084e27620e3c26103b2053c0e341d984c22f2c5e78db70c720bd420b84211fb21b4471f41c78206109c2de927880130024097814f18f234a47fd9093044a15b40ef92051b2d0026086800882df11242b68790821b18e42d6875e8013098404b8445195a35240048ffb212608940ef81cf1bb9002604b8db7005601e40868225207e1dac3ea8449088e15b42588c3b2446377471781db08fe0022086c097186a0984015844500f2073c93c8ddd0c6638bc23f816f1b1201140e384490fa61f6c71d8771013240fc08681d90ec5071e0ef81db038d3c068b087909ce70eec06d4e5189b2461a61bc0310056040c177806d0532010c04d87811f7e1f540408447025e12c47ea4b39820240523cac06d1fc60bd2250cbad24e21ba421692ae86a304c461b40ad8fa61f6c71d87710159038e0158351044a40fa056d03f21e63cfa004c045015a017c3b587d50012128422340ad808a017c3b58009156a071c0718139015a1e520e3c045156a017c08692a4819b1ba459c4097819a4a7404b40cd812e3c047398e51038e16e401584451e0a04dc04387770fae1124066802b1ca2021c3bb87d71cda1dcc71d802b214243b495f8d609e0b3f7c6e54e739ca2025c0e381111ce6025c780c1c70b7211145eec27717b939ce5e78da70056412c22487db0efa021c09781351aae13cc9388b99016200c41ff883903220ca4080907e9ca3025c94e8e5097bb08d40198c8d101a07340ff8bdd0d12161432884430cae1594815825901620a8c8bd4e518056044404b81c704e609d46d38d371b9620342b69093089204c43e98d731c762ed271fc03100e242bc03a4d5b991a0bbc17a83f7083a465a22fc3fb0c29071e04b929d08be025c0e392d31019117e6ad8e3f1fbe117a71fc5b9088a071c9844e0b89d22cda6adc1c70222412c7e14c8d86020c140ff4c758912060c05241c7812e4a740e34bb5a4e2058487646d180620bb403681070202019c19f81d105423f2c12c82230b6a1652176c2a3082e0bb22f9c5b31ce5071e04b80c10222025c13981c71a62117e01592bb214235821f8c131257635820e3cd97018308d4608409787e2025c2dc8445018212141528277039a3a840548e3904ae16d4005805700aa0ffc22f81c724fe07fa22fc23308c50ebe152931e8613052c89c40c1812e2ed40608c5c8227390c2f984588183044404b8c7907e23f0c2b69165096230ec64c8137007a00ac04187730f1a38ec3bd87c910222d3c5a68079225e09dc0e69121195e081c2d0847f05b60c2418e875d1962156459b85150d8e1b440a380c1075e3d6c6378113003e058c021845e987700f4145831702ba46a25dac3f1012e04440158275187631e462e8c99176a310e8508c6e987730ec14c8275012e317464c930b02624aec6374c3b812e044463c43f187e2025c0158c3b04e6321a61dcc3b010e1ddc3eb8e6d190d30fe2d990769877025c08881371fbe30ec64043f1812e0fc261dcc7502624aec6324b8d88ba126204bcc3b171a00ac04b80830eee3bac7e1856d187e010c7284c3f9e3208940e34c3b812e2e3461d802b01061ddc7758fc30ada00f47c182251f5130ee0158fdf02220af45e68bc91a524c0c8978db8973b02c47a14b8d8056025c04187771dd63f7c08887bd1b2d2df618092d493c73bac94d45f9854e3caa04bc09717390d460159205062e475c2b680190892457c3ed80fb02431dc47a7409786a209d413081110b7200ac04b82a51c72048404090930eee15b47758b7c8243)))) (q (q (q (ReplayFast.packedGroup 6 0x176600b843f08d644246e88d310bb2155c71a45d98ee644f40a68cde8aa717646cb848709da3ce47bc815100223c9466f84410036154c2768beb17ce3bc428a88430dae1a0c6e58f5b026a41a46b045d98b6620846f0854f242a449223bc43f090e3d620c1c18308f234c21d5c4ed1811060e23b8ddf0bb218cc6e1862f1bc2186c23a8dd707563774239846109da153c41881831ac21e4c6438e7f19be20bc136802325ce1b1c9058dca8f27153c27681851e8a182c30185371f3e44922ecc4751bae11cc93243ab88e611d423b8dd71bbe18ac93242958c56126a0d4d0f120d5000e1d4920519be0a5400285d90eee3bac0d48dc30006375c14a920519be0ea42ec87770fae2fac5f383ab190e228c6e8844709621ba485d43ab852a481466f83a90bb21ddc77592c483534a747cb8c8680070ea49028cdf052a05941d590b3000617643bb87790fae1e7c0d48de117d62f9c72c85591ba243648b945d997d62f9c89e8e591ba10eae9028cdf052a2fac5f387930f1a1de43cd913d1ba2228c7948c868753481466f82951b9617646eb92391d7a0eac76c83a8a47317646eb920519be4a7464392038046405a2ecc4850a9e398c2ec8dcb240a337c14a84851d7a0eac3bc879f1b96370c2058195240610e44c545d99b96481466f829504c20eac3b9878d075217646eb43ab97d62f9c89e91591ba2228c64343a9852a481466f83ab21660dac00183a9010e370c3bc879f2413151c60345d9a40a098466f848517d62f9c2a784ed0bb2144c25884bf22ca3742902c2892219480e31a849b0a8615546038dd6852b04bc09981311b960a5466f45698046021a10dc21b0ad216628f7c16321d939ce0ae80b11ce62e62730c1cd1cc1479694e8008a05311f42639029230d445e3a68ec8965f1d3c764422b861a445c11548178d26158440b4b078b023be257dcafb160e2bdc38b8b2e960f1c543968b0695f71ca4393870f15f5472601e8317040d03ae07480eb014946fe38389b88b5305c44f0456b8b5215aa812c48525313b5627690251daa1f2a8d7c43f224946a6053840301490db6359836ca34f121424d5183808a490a8bdc67d1d914586182830304ee095a0ecc03106020c1c08181d89ccb00c4732514d8dd216920a9c153052905060a0905ca297169c89247d98b5a1f62837c2bd065e0c8c182830104c2099c5b18041048607fa034c305060641ba032c06900ca007a5d4c30302622e645d4514384c2446a89cc28722370c14181914a97370c0c09a8b991735442e205884ea1ff03f449650fd88162282879c28121df0cbc19683050606095c12e85b30575269e1818301134326844d3839113713a7e8818e9ea1d70c14181914ca1bb0c0c18392dc8bf30c1418185f8a19f0cb41988303060e049487e82fca19b0a3c7ea50c9860a0c0c13e914aa1630a647954fd5846a3f52316c2ad0916169c3168612a15f0594851c4eb237d3fd60278ff4a133052c82ec4f305f9406e06a835901b53e462b6901b0a250dee058837b1f211e9613a8f1085b709d416d41ada06e14620d3c1ad034e0d2c1f387a48b130a9413c8824848b09148f085890405415e05980da9cb310fc0ae86e91e0e12fc7c0905b08ce1462407c35f02111f9e00e8e588e5f1b2c16d872f0fce203a822c5ad20d5407624490c48a5311dc263924d0dde1f8c3fa8528a01b02c47c8500b8d8e4bb2803d0eb24993ffe0b090089ff7060c8044ff9804a1ef413990569d1f050c7474ff5887e00d4786452d88ee1bbc2a284c70a590ea613e83a8955300a48c148a3806a116c8a8489f913e07844514aa78cb21baa53acaa914ea078456440ed81da134a3f9c27504e6372208bc4c702ca14ac27581330fe21fcc3c787e1154e045a0c2c48903093f96152905c9fbb110c23692a89fab00cc6464fcb99ea04cc6684fc38a8e45227dac0e920fd176636986e30bb2495a7cdc4310aba07227c6d2a121992f4e5e88bd3067d1086148815d08413e1e074818c9eeb1b8497846d78dae4822757c27904b1193e3278eae9ed312e405980d498770c5c01e8c3a9ebf103c7c34f43888e12c43684f3da1fa04aa78cc3cd01b12b165628ad49e1f04542a787730fa646ba782c47913653c06119822d067d30ee22484470ada12c48d44c3789262842604c54f25f12e7687f87d2964702e40954aa7800a3c0a1a8c5eb16860d4428b49d990e63c8241cc4f302ae0ddc553812b0dae1b9c00c80b91eea09723cacfdd20551a9635291e903911e4684d85190da642623b1c27d0bcd08e622e849c801308e431c80088da313b40a892748b7b153c94944a1898e05be2a286ef16450026015800901061ddc3eb816e873b11bc28c4239801208e4250809700560e746db80830ee638ec85090ed257e36221cec097186230d40158103073a111c3e987db0fba1df4043812f0b7607242ab8f211c4916ee0818c0920890e7608184b1262205442ad839d05d60722250c0971a910e7601893188473002404b802b1a9232b49879165096203ec07e84e309ca36dc0a8855b261a27720bdd0e519510456240854f263503063ee8e50815b074412f4009801208e41ce80ad0b7608d41c182610c720bd417783f7053211e47218c370f0205ec7df87d5224215648d740ad873a08e400485bb094209bc1c181370c72098408a802b2382) (ReplayFast.packedGroup 6 0x2152702ce0504d609b4679433f867e09a413a8df6867f33ac1358d0683fb07f495a421586b20c0419f821504224976065925ca4af085492b527da1ca382293dc16123054716242912c81c7059c0715129897e471241ac1150ed105f62a784ed02fa3d7495b91ff106a44a485d4f0f89da3c3a93ac5ad050647040e685e50bce15fc2bc87950d763d6c33184fb08e118b60048cf4818f169c15c82ad0c5a1ee40548615018e178a933c6a11c6e19e42f15265890a398a92cc16701393fae0f98feaa4af084400f52438d7a1bea066c15d0199338610982ba8d1701040e68ff704ee4b5c2da900319c2198c34582069ccf122c733523989d24a7a7d3cfa7014948567598407031606447d880ef0255482e2d6825aa4031b0c81550319e4240c473651f588ea045a8dbcd8302ce347a8c4c54709d6059423a8f6d18ea1fc400292bca2b710fc22e4e998c8e3a62298c5312195412e8258db6a2af03a4299818ca22f059c0b18d80a1eb3ac400f80f709a543c640d883ca1bf078400150d98c761aa286bc333064a08ea813c14d1b75174e36985d30dc6495a805c4810aae05f40c280a90936402c81384d0a16713b47c084bf087e12042ec90bb20d61a0435b85d70dd542be0c58960a11f04c484750ab866a3e1a847c81d0ee64662841d25920d31e0c3f0924ca0b705646cb436d8f820db2829c3f90869411e2a390aea06f153c2408494823716b408d50339d663caa813c65909ea2cc429e500b8a7214ec27b8b309fd70d5c9164fdd86020d5c19f4ae587460e4c5724ecb8cda3b2c8704ebf882a3afc8704ae7870e0e7c1cb8ae699cf38348b48b0519cd3f5e21f857720e53d1e31a8f469f3f32647cbc22700053e4e2b78002852b120c14a4b15887e3f72176c27905d906c60d8905282e70a1c0b947ff8ffe2c5276bc47f1dad3e361b09116975302c486b43ef826e2ea21b6c3ef06d92e6e09b8b9a9ebb12049324cdb839a4c72255c0f519b503c607884aa9eb310fc82d4f3b807a43d2794c46f21bd3c0e35e847083cf1e047df920c800f001c0f34ef79d7244f276cc4f3007e12fc9388e93036a3cea766c54509d614a2318c4870c6139ce1ad916c9cb31e542f4465d8cba161a6f0c4831ded377e3078e451f6137763ef87e51f7e1dc43c4920d22ad375e13091649ba310447084dcb8b42456a6e1c29d208d36fe23485e29b7b38dc9298f7e9b2f121478485b3056e005400b84710152048c7954d61839a1e5204ec47f013934c601590a099ef008c55f4ce9a57e26ca66fc5db218d0bfe24282fe99b714c481b4c8784fe3e4a603ce1b1bde188c70f4bf1903e034a5f5c02901052fa6766918697cf05ac8144be587922cd61da825c9663182c20286fc96330d141154b059b7a33da580c40322f9278e00a800f00e1253e58c88088eb70b4c70d44fd87fa09721f8c9f10eb62cc41f884fc8eb71c3c38b870916090fc6394871307e113f6387870716010fc638f8b3487530b7c1ae92c685a709cc1368dbe834f00ac819844a8307386c674826719b5026e169809a82ff0b849644003800639fc66f405d93c61e0a024c4f325f1000e0018d310752375c79087e50f1243b40b0816b24e23582001c3a91bae13f46438023000637440248d97009649343f2877100ba03ec25f81510ab645bc06b922f0391012627e8c8700460ea480b8dd68007000c1f8844509fa011e242845d1ec5000e89e87730f1a13f464380230752375c0c190ab008e150c3e38d610eb6000c6cb8151129a145427184d509de24a432a894e8007150c3e38d61090a0ea46eb8549216637840018ddd0b423bdc6ef4047a27a1de43cf87771dd613f464383a91bae2f945f4817f0ab615646cb8de125363d5407e8f830092011c20881a682ff13f464390ab227a1de43cf87730f1a008c1d48dd70f8e35847eb8d9702fe42cc6e18003012e37720bfc3a91bae1f1c6b08c0725e605fc6e547c789e6051c28a44fd9e5a2fac5f38f450752375c27e85430a8e15146cb8de102ee1f1c7f38213085d13f61d48dd717d62f9c796929d1e8a013c01884c7219621546e18485235227442ad85591b2e47d46f090c3003e10446b08219135e2fc41ae8f8c86f713f41bd4c759e06409c9334c059ce649b23d2c6dd21051bb67f587830dda1f848c485368da313b47ae4553806e423a1d4c4ed075212c42a98d6109023de472c8dd11cfe337c5f58be70a9e130425c8663105a16dc09781352402372a1d4c4811cfe337c72c8dd100560ea42cf85ad1bba42ec93285d90d8e186c3d28dca8bb3153c60243a98aa635842408e7f19be11c41d48dcb0da2365c098815d10850ea600e80171ac2120472c8dd11cfe337c1c18135227a1dcc71d83a90bb2365a1d4cd61090239fc8f78d3121760ea40538795054a0a5a2a9c4811cb2374473f8cdf0aa6377c0ba913b1b2e372c09b913d0ee638ec76c84b11e5211c400b8c75001234c477f8dc29e5339fc66f8e591ba205d46cb8137227a1dec40884810056154c6ef859f0b5a377413a82db1bc2155424d861b20163c4276cce7f19be39646e881751b2e44ec6e5813710593af622d91f89cb3120401f843f097e3e24276847111461a0485d4c0988b620ba14fc7731c760a7a451c5ad106316d42c3429fa01e0a7a417c481236d0fc66cb813707e2372a3c9c12f1d0d)) (q (ReplayFast.packedGroup 6 0xc0433f922503de3b2421781090a42019c4a5416986da032428f82a907f206cc1d7808b024606fc29184390e0a1d3c4a38359019e0f84871839307e629045128a5f1496296c30b8169145207cc86b806b148d0fce1f9895482d31abc17d816887e70d6406783e121c60e4c1f9895a8b7f016c08443f38b7e17d41f9883d103618921c9ca4514ce28fc5268a5d14c2299435986750bea1bc441d882b246e28ac084806b14910db629f80c90a3e06cc1d7808b0246193c2b6836d0c8a0e4c35681bf0a4610e42f587050c4e28dc53085c10d99189e31385c50d9b3d5c5564627947228cc2fa83f30b7e43c431346ad819e146a1c9c1230366147c29f80c901160ebc1b68645019e1ab416083930a46146a1c9ca610726290a356c51f019225121b6c0cf0d5a21e451b8a31147228bc51a86af0e0e0db441986cc90f3482c7ab8ce68f2725644ad870712ad193e064851f0366048c32746ad9eae4892327c3591776254a322ca3b147e0e4c51646178cd619c4532453f8a3e022c067853f087206fc0dc8371929a207c8c8435389c2255a0b4c20b0d220d4c91b88270f823b8c3dd837102d21ab229fc0c91fa20c041548337085e425a293c4f30a25148e0df928a8a3f0d640678123011606cc28f81bf08721d443a48793025e0e7478a904321c6179a290c31d017a032c180925d25be11ac236921d0859147e09181b30a411076293841d12de147c4b14521825e033c88883590a363c4c916441d8a42148c4eb42a98366022c09180cf06b210cc5be81bf0372191418f81cd042b444412f41b38116033c1ac83f7086606fc0dc83f708664b1c28d8fef0e8e44b20bac1b3024b0fe40c640a387ee08745be408b824a028c24983590a7e0c7c32280bd01960494091830102ea028c17182e906b214fc18f864b019e4ad47bf80c91d0e022c0918617042a040c8cb825b24160fec234846f0a7a19541548e25066b384c04b8d04842b0d6429f80cf256a3dfc22e812481470d6429f831f0c8a02f4065812502460c040518175886210740848067054207448f8825e81470d6429f80cf256a3dfc917922501923a1c045887902ea0854051841b066a14ee70f91e51a21028e04580c90a7e4894917887902ea085405180950c2e0d6418f864b019e4ad47bf8e87232e06fc26882a90a76342c0048e1882eb0d6429f831f0c8e0fec37e86ff232e121c0ba421594461c6c3838a62814721e41ac853f063e191406792b51efe48bc91280c91d0e022c0518b7d0836085419a40a38c2e0ccc0519197037e21ec3278a530e3a2982327c71b0c9d21ee69f8009197521e629f92250192022c4ab453f8116032443d881f10f214fc4ab48798192022c067894c8a7f138429f808b0192254229fc87b103e0d64067808b01920c7443c8125037e08c429f806b24ba124c06580cf03de072c5278d5a90f70d64067808b01920c7443c8125086204240338b4290f321dc90e887909ae135443f8b2f10f52d0e0e6925c944f18ec24d4215a53a32e48f28d3a8117022c0918b9881172d0c097808b16860494528841b019602f4081915b144e08546078bb1026a2dba10ac35916fa085497b82ee944f2d0c091835905c6289c5ddcf572569289e17582e314a206fc06581b308362d0c0978125019e123c7bf80a9144e00245b78b7d177648bc28d4d55826e04d46aa408b8196022a5ddc1cb04052d0e09780cf05d22d0c0df8fef22592d0e5a18bbb025e033c1ac851b04623f445284bbb825e033c5dd4b4382462e640978359245a0a34528412586b22d0c091812505d20b8c7ab831e8c5b18b47014d7393c6095a5a1c0cf0d0a049417182e9024603241ce825a824b049424e4a8194b20422092c0c90196404c0df80c9017a048c1ac8109253a049491d8a511295296673c8e3e8a4f27844e8852712c9295e13b8f5694a329447e58cc294a329446b981371aad294609a81311b4d289e6bc8e03026a33f2511ca6114ca1c3c533464f94ca1c9c52b46498bce2d0c88e412587f20492318c51b105213c428a453f80ce08c2216c4af0d8a198a1d7c69907f62df2092c125031108c60df810884472aec22e4175837e126a092cf3d0249048e1fa812306b20c7c3228b7d0c8e074489580c9019648bc95a8175086610d40d98a811d2211ac237925d043a096414b86350bc505d61fa835902460c7c3228b7d0c8e0744150912b0c920c041d78175232e04241188fd924ba088c23686310b290ebe5be81d1054203241d781bf03663a44233846f04b20ba424d43af81920d6418081091fb24a7492e819108d63a42091c35907ea289c21981cd04ee048c32782a125ad048e1ac83f5144e10cc0e680c91446465c29f81f7085a048c3a88a51075e0642528c3f5144e465c21685510245293e34e9192885b0d641fa81cd063a032451183011eb649747ec842c8247033c1fa8a2706b210cc0648a2302463fbc8888f1f1fee0a940c8453f886609dc7f0880d0a7d288e527835907ea289c21981cd04ee0a8496b8a232255293e1ac83f50c9e49c48954a2386760c741808e9108d61b0c27d8a2324ba198c0fd82212111289e06781bf03664a82511c46b08de497410e8ea09443131c42a42a985522884527852714b12886291852114a10aa65118a210a3e289a051c0570552028a950d27122de1aec895529389aa) (ReplayFast.packedGroup 6 0xe601c9011011100e660c80890c7200e404d861b005a40ec6184039811200e4001409b80d230e2044c0890c6a2fec88d91390bbe032a044cc31011206c40e58bcb01122db45fd809b06a60cbc19683230662118c7b987730fba49340be8c2683972db40348559187216845fd80790136186c0e58c19005645948da8f1109621dcc36392390a25072e0ca864d064619841988ff50d4e134408484bf142106c6034863c811305648868e8701362fec1918f49090a0cb40448017036202a412484710396055421941cb8a120cbc04d8bfb075e0c8c11d81cb134e0e4c4bb41cb8a120cbc04d8bfb075e0c8c11d8c0b042a072a0d8c09b17f63d2419783af064608ec0d8821512ee0854181830112ea25cc1c28c0a8113022419783af064608ec786821510890ebe32f864d1fea013c8ee802f1e1a0a042c688590006074c618438f9e922f6a04dc09b17f50db679187a11c91026e034861b065e0cb4191833106da30e45c78463053a11fc807804501361e0410a8fbf1e4643cc5b6436d86da0cbc1968069057630e45c787d9053a000c32f864d0b0e30c477c8c19129e43421b6c36d065e0cb403482bb064600cc1d78c8d0bba0f1461c8b8f1f66302c14e845b08a20f841c791ed08650f86181830113360e144ce438f86060c0456f8ae107220e3c571851114790f161b6803304fe32321b6c61b00d208945fd8c3906da2e3a1d7c0331fd90eb618083071cc90e4e5ef8227168d0dc694f877286db01341a4c479053a026a18ec3491d95072e181830114fe0c0c180838b073629f2034c06921d617e40e541d38ade30620e5c62f00d22fec0ac864d0cb61bac065c2bd06460cb421a8c410196302a034c63317f6074c317863300d2186c1a981cb044a0db4191832f047a089418283031e560c7413f829923b62e6c1f78bc486db0c141818b7316ba2d8420882d70f523cac71d91128397186c034862b0c5e074c1a98c31060a0c041b6803303fe08142b68371060a0c0c795827f0532072c5ec8e111d3e390a0e5c1cb178a390c881928486e30c141818b951e5609fc14c81cb17090db6315862f03a630c4326865f0b0e3be41a9830506062db41b6877b0f5e31045e590b125090db68da8beb00562f821a9c301060e00c4081815101a5074e317862b00d2186c1a98c31171e074c182830316da3dcc3bd8773102238ec1b6846121623cfa1b6ce3b0b961b1c62086cb181642645d79185075a309a1a9c63317f50c7603490ee84632bf4575838515dd08567cb81d3865e0cb4191833108c5072e365840d1016173a0d6c9a5070a26a2065c40d134d022e29a840701ea1bfc32c84ce80cb019418e406793ba277c38389e080cb040c0678065011645cc03340a380563b74225406781160c5c049868901160f0c1d9835900ce0dbc05140bd8ba220c2051c8a304b5019e04583b306b2024c05e83c707861a2406780cb014606b403381cb0ace161c45185e683970f0c1d981ca835b105c18081ad067629620d6c68907860f141e3836d16f9028e21d88a306a5019604583c5078e033c28c81ad0126028c05e80cb06b2074c0fb80cf0d12022c235925708a21634328856716fa019420b90d6835b022c1e383c3037e0d6404981ad014607dc94082eb08760ccc11e40a386b206fc0d680a306de022c1e183b3042a124c6b940a381261a2404583c3078e0d6418b80a304620dc41bac45b08790dc62f3845b0aca162a051c08b062e06b40df80cf01261a241e183c5078e0d641b680a308760fdc1ba436d8ca20dc42c340a3811602f41808359037e0f1c1e180930d12033c18b84170726032c1b680a306e90e4e34e8a8086eb033c049808b07860f141d983c70d120c5c1b88f610b0d0dc61ce921e86df0fdc171843a83a701ac11841ad81160c5c39e8751083206fc06780930d120f0c1e283c706b20e742a88109243e06b43288586835b022c1e383c5073a02f406580930d120d6418081d31f8a06b2051c3f701461ae21b6c43f088619242c641f38d7e0dd20e5d1f104b906b6045831b017a032c1d983c706b20c040e980ed0859024e04583c3019e0f1c1e2839d076644fc0e5808b078a0f1c049854f0caa12a40d6409381160f0c18e8093078e072c067835903e60cdc8c581bf0ab210ec936929d179e306c5b78bb11a622e420f9c1cb019e022c1e283c703e60fec39e854f1f6214620f9c08b063607ca049c02f012507ce04583c7078a033c18e839d07860ecc1ac830103e6032c0e9835387ee096a0e9c44306022df47ec81d3003d0c760e58215837e425a0f9cfc50859072e04583c5078e1ab20dcc33b167905a623685e8824706fc3a8843a81170d6404581690246033c0f9922d019602f419984330372072c21a8743037e0854199833b043a486c35c88530553138442f41f386b2022c0b48333086606e40df86ac83df0fb41b741b388ca47ea0b4c35902d21a140d987431d9106ce045816903de06cc064851f019e2544270894c83df06fc3a484388367147c0648a550a3e03240678353129905a60f98123075e06cc154853f06da05a405e808b063a07bc0818297087218d43a9431d8192033c28f82a906b2042420f837083df0c740f780cf066e0c041c9825f1f2a11bc257439387f2465407684a90a7a11a478941f386b20db4064851f05520cdc1d78123019e))) (q (q (ReplayFast.packedGroup 6 0x8ae33b81e10455185675487b0843f183c10f86148bcb16042f24831a1a63e2a0bac21b0b32110c00f40e981d205d240dc51f099d1dfe3bf903e901707d47504035806a11423f6c45d092d0e3e109838e8fb3156c24e93110f5312fc22e42398c7208e23a9cf811d26115479a474f805646d2267cf81099e400a39ec4f10d6e1462372c4f10a311b7e18b827f23a51b6628f91ca8dab2c9c594871f15e91b3e2ae92288d9b38dc9298f888d5f16843ae459b8b363a2c1108e388d5b16b4143921e8cff3f145d3467d8dd21b8431e4675a25e3572339cfc5096e3dbc835466186520c940c8465f9e32035232ac03f097e30122a8c4ed0aa23b54289464f87ea0fdc795464986aa0d74102464588da00741fa83f704bd189e2fc85e68c4b17e414981688c2f1b3c36c8f5a8bf31b543728f5a83a3074415792468beb089c012841c8bd71adc79845d186660c9412145c180561ba490f85e304c239c2114c20b058608a20a4c14924890b7616e80a68b2f3c04179458784da392440488131c761df472f80012369159e0a384f324e22ea40c845538f2a179a29fc1430aa514a635781ee885f084c21782428a47118c1308cd30a4638341318e851b31148e231815919a5118e13684631b6d148660880af045d147e2db8379190d133e059803d02ba0c5c25c80da88c7118c13284cf000616046d54509890213d423844cf84c2118c13484cf0b5a369c28486df24e514262b690930b5a3a842bc812f088a304418b91810bce0f7c1ae836e899f0994001446384c209a423144a588de426c86044638b5a422c6d3421984320aea230d1c106f207347528bd723ae0c5c2b691cb0426424c0598e89025e457a229d1a90319112e25b8fd6885f0c9415d442d8ada410a20ec045211910661398f22882f12f47b843f39cae40621f6cfe5054a005471c40c7890618e4063926487c320647f443c5807a39821d7c2f907ce391c18643ab87ea1d241db84368727100c810438f88063b42186c67307360c321a9c67d24c503de07b8dea80cb039c0324305878243e213dd2431d86179a12bc5450a51072e5fd80cb036200e432d832d0cc20cc42ad8141225a488c8e28f5d234a1c0c0c9841d182906c612b81b117f6072c13d42578362074c5fd832f065a0c8c198830516a20024242825717a60d4c901854f18590d4e01c849a84af095c0044305a1922fea13dd0c916e106c65fd91e703622fea13cc4851719099e2d0847f0fd9074e0e980cb1831074e5fd91e523ce2db20e5d1e717f5032e7a581d317f6000c0e580ca83a72fec06581d3065e0cb4191833108c6095c5e58ff9219230c212bc039238908c671e9182842b04c40b1894283a740445b641cb854a45820c4c3ab0ed5026e197832304863eca034c1b7014900e601c82612236026c034803904c2197c326832f06460624600827317b6074c1218033170243bc7fa85848313026c034803904c20cbc1918305060609b4132825717d9026e034803904c20cbc19183050606026c0c481cb042a08c45b18257a1de09740e9846d170e090a118c03904d601a4130832f0646477412181d302b22f7a10ac069071e2d9a0e5c06900720984197832317da2dc40e991dd048506268a18038813700e4130911b00d200e404d8c0116e2098c0ac8e0c813701a401c827104ce37a40ac8b6680d300e431c91e700d22db41398c3080d318e401c8261060a0c0c034821517d901a601c82610c7218ec0e5809b00d20c8c3268ec9065a196c31986fd060a0cc418183012132095c17082e3054a074c1ea8b7f03122fbc5de8b9f0a1e058c0b8896e839718e401c8261060a0c0c0e5821586a6074e32f864d060a0c040ff8201008216120e5d1e7007209841828303060202241eb82e304ad0226044827304ea2f7a044cb6304e22daa034c42700d100e604480390c7230c204dc65b0c9a18e431d86ea80d30c0c180815707a900e604481cb04ee0c8c1978331065a022401c929d0396074c2318b6d004618ec620809b00d20ebc5f18c1880d316e40e581d30006193432f858716da00e404482dd0c763104191832f06620cb494e84631c72002c32d80690dfa026c7c484531da6124c7fc8bcb256e128461341d384f602220e5c5b90112197c32683050606072c2c3858500820e4a0e5c3230c9a022431d8ec90072121494e832f0602129412081d3039631020e9cad514f2437c55541cb811200e494e832f0646121418084a504820cb432d80690c761bf40e58ad7155e437c53d41cb811200e494e832f0646121418084a50482026c37787110602000c613854f14e900e604d808900d2197c32d864d065a0c8c01c86390c76165c37e8ec903963f548ee85871df2085462083af15a22b5c56a85f70e262a8c1718ab6839700e4044864d0c720c1418182dd039609ec12f827716e202f40048ef91839072e044864d0c7618e432d81cb04f21baa0e5c089039609e460541cb8072022431c864d0cbe072c2c38ef905d218ec18183011882000c36581d304610ebe0e9800282fb283c791403982fa00e40208089060a0c0c0e58393991a0d4e1708256839709dc0444039811218e401c81cb042b386c0048b708397022401c8c190363025c5b6417d811218e401c809b0c36032c197832d06460cc46188c1908c62db45bc8002819700fc21f832f1639) (ReplayFast.packedGroup 6 0x119493a487b887e306a43bc46d1d8e3b2433d85e28ebf1d7c48d46278c72189a420c88d0e3e22623afc9190e3e237232fc8d311e21c7c479462788da1d7a0ddc1bb123e247438f88de811f023c42e453b8a762424485871b120d1856440887d0e3621fa29dc53b123e1c9c491453b8e421c7448e453191721c64461431986321c5c394892488c3118438b8723124d1186490870d123d0c66472870f11c106ee0dd88e30e3623820ddc7290e46248a063c7291211028e046808f90be1c6c430408d887e387c0468d110a6200e40dd80a3018e37fc18c808f1b7632c46228e310c2a414423080028a63031c18c808f037611b46dd8c41188a38c43138614818f0c64047846d0886005c2328e31001218e42f38e392352031c42e8ea70b3a14c218cc319134a025c4eb4319814602340dd843f0cbe340c66a8c57004e0c642b6925508910c66046865f1bfe028c62b843f1a0639546728b7516e6023c00e8011040e14ec1358e110632210229dc08f003a02340dd8cd5239214ea420c51f1eb5197e6ff826d011e211a30ac9550a7737fc04781bb0c2a3842051c53b0145185621c90fc8a77023421f86150a7637fa30ac08f03762144423849310ba0b3416082cb109e2124422835d10f5028e051899d079b110442f84e709b621048ca8854877b439468540a3803a004400b801b2435023e047815d011a028c047844308822dd45b986d708d6145c2a784cd011a153c5108d0a8147023c05183bd096211ac008801b201a05141dc80da877b375c4eb411d8886110436b926c8147363413089d722ee1ddc3eb9241141e04c413089d7011e0e0c08e80a310ee0f4c1e683c9077a23f445b88d5119219bc1a1830f07c6185208ec9d7005609848bb87771dd6004400d808f0cbe03ec8d18a0f026211ac2218441023a2d6c5ac8a22823b004400d808f0cbe0474507826113ae45dc3bc879f088246547968161217e2152511c6d71675047608e89d7011e0a1c13f8d511fbe34ca08eca0f04c2275c8bb87731c7600ac04790a121da058408e828704fe36447ef8d66823b11ac08e4a0f837636ea4ebc43f1c3d14c616e8e32811f14c4046843f0a76456c04741138ee638ec3ee8112811f023c30d8465093126a6036915a934f008c77a49a5811a34424bac3fb0dfa1b0412f45319c2202340dd8dff0872269c04781bb087237fc7088261221606ec21f8db122ee1ddc77587731c76186c232849925ea213c16782c71c9645944228e4318fa287c6978f2d00d6217c2988974811f26946ff808f087e387c04680091a21269e8858cd4934b38440dd82bd0872213c2058dba811f023c42e42dd90b617c4431408f802e119416e408d934a06ec4d38011011a023c907884e934f26944d489a71c2126a600891bc934f37fc2059026934b004472746d98022023c1e4808c8c4b1b6431241bb8ab606ea3f6c5a11f263f4a0ddc1bb087e11943f641bb829a06ea4cec011002e48420ddc1bb1a210bf63408584837710fc70f82fd029e0bf44ce81bb0aae004400b806d143e1104266884110be137c42a499d88ca00ac17e812f0022110400b810300da287c4ce80a522124a740bb8955010e1ddc3eb8fa5096245b24cec02b003a004400b801b0012255404387770fae3e94154c2a924350bf6235801100360bf470889e50ab6040c06983c71fcd25d626b84e510d50bf6421801b08d604d44ce8383134a04ac17e843f08ca27942ad86bb0a2a12c43418f5b0dd630947318974934b11b42358443087e11946bf8bb9176e00ac4f2855b0a2a12c42608fa51f7600243ed8d9125c237fa4cec13508d610fc00b8465228a35fc5dc8bb713ca44b42ad85d30a2a3644258811112eb45ac6ff439590ea23141ca88e292af12247b3434986020d2495581fc8f2313b421f84bd096e20c2252c64b154d04b600e825c823b006c09383bd0259045e1bb8287228100165b78b6d0af215fc7e28005022e330c08e851702ba054467a8cd1094a34142d5c54723e9129608e8b6f0afe2db42bc8fc5000a144c25c85ab0f22145c0a8815d0902129431a8974894b334467a8ced0816344421c854b09491e46147928e894b2364238411d96da2dbc0028117198615e42bf8fc50bae1b7437486d31a2233d47ad91cb09723d94668854b23ea142468241178af215fc7e287c7028e12e49158516800b2dbc2bc857f16da3f142ac854f0ab634446828cd1098e00146618b9924e2051c75985310f22142c25c84a523960dec67a840f022e255c2f38d0f051e1bbc21c8af2822f18e4249843915e100162a78d0508ea156c66885430b0215e47b684eb02ca045c3f88c7519ea1e3c002815d062e0a4c8c0811d07b9266e28980d10a2d256631a895892eb15e42bf858122e24a024acc55f234d255e241894f843e1ee4307494d929a253c567870f1599255670882691bfd254e69a80091a75253e38a872715b9253656c8adb0e222b2a1c7c3330b3239121a4c4431fe1048692681210fc9000630f826d06920a740008e7486c70d8c1c747318d6a19e439886ea9297072c0d880cb178d0c460e6827f0621251e33d8584816b22bc38f88ac80a3014405a48a387f20fdc05440df81be0f9c3dd487b87ee0b7c21d4305823e0ffc1824879879e3faa219c355078610ca41ec67b1f1920ce27685168de71bcc09c87970f89)) (q (ReplayFast.packedGroup 6 0x11ac4f2406f812601a408e812d084e18f4211843f1cfa1b64046846d003a004400b88470246096464382b10c160ecc1db870b1ea6124c0df806f048504b608e846d003a2f94049811d08da007409682e31d5d04b6034843f012639f408e86d9011a11b40ef88470246321c1d983b70259077e1e183cb025b004400d885f10c21c1c43180d306be3b9a049c11d01260edc23681df0259024e23681df003a047459a8092830714cc759408f887e023a049c08d1cfa185429d811d0db210fc008801b01260ecc0c1409383be04741bf887b08da11ac1ee831b1eb61b1442e83fb087e01a408e8317087a21ec00884650036301c213849905b20354049810122b50b6623284990022110400b801b019e456c7ae929d00da485426680f91cf1077e73e811d0db2023421f801100360f0c1e483cb0a7618540c1c0d3037e023e0478cfc82471d6c0c1411d823a048c174846d003a0b8c12c416988862692091c069023a05a496381230022005c1af806d06aa1194303915b092d05a6034811d0246004400b846d08ca18f4221891b0b3218641fd843506be01b421f8e1b011a00747018def193e1b2c42288611f2e1ad441486488247110c10b81b305d618f208ec46d003a048c08e83a905ca096208ec08d00d210fc42e92f50246386c30e8e1d02d20a9c08e4169887e004400b81bf00da0b62091c069087e301c42e411d88da110c232838f0c26048c21b408f887e36ac60c8c1b026235e41bd811d09823d6a039c46d003a2f92034c069087e306460d85df061e0894313808d0c5601cc21c85f90b16023a091c3270b3101ce0088017052a39040df89a880d3077c21f8e1d00d201cc69d829d109101ce45680698bbe077c18782250c4e10fc008801700d2222c8e092c71f2e0d7c0368c9e80d301cc21f8c191836177c313846d003a005c232824700d217e43ca9145087101a612380730bbe189c046846d002e11942f38169107a048c21c8069228a07e4385412388da091c2f385df02d220f421f8c191836077c1878225011a00441d983791ea62cc47cb870b193e124c8a840738bbe0fdc21f8c191836077c18782250c4e02342368011002e0aec193891b0bf20a1c44588b70bce0ecc1bc883d1ea62cc47cb870b193e048c2498072911711b400e828704b91c2e385888b121a1c1c485488b8e221c74493470b92462494385890880d3005c23280688c0f004400d8edf01a5177e2ef884e8b3b110c303859c90fb043c6b841df887e189c6f741dd913e07740ef88ba8bbf189c21f85df1bdd21de43b89270e32242a43bc7250e1a24322efc08d08220c3c1618877081210fc6d585df10fa22a40dd84050c161c042ab83a5874a248c395890a8b1711b4221843f0bce178c149858a90fb2a6440f92530022006c06c45df811a0c3c16782c910ee004400d85df0eca207c9298a9901b121de313808d087e306c60c8def0bf2103470145df8e26177c4534875879e270a401c50b11f51d96492870d1245177e38f8713124e177c490466d880e3a9a312c08d074a1c7c386815f124915c604688e311c21c1c38e88e502be2362297c52f1bce10446d2452f881a103c6ce43a3886a0d5e1db83cb04b90c3e0468625061e22bc1d1840906c20d741ab88fd11350e8e04681bb1186225c446872311350d5e44b835d11bd0c3e45788b1061e05a41ab8391a52a21f21abc08d087e189443081690886110442083570682238445988a10e0e1c741d188e511b2380c1eb8eb31d5614bc343887686831c7c42f430f916218941a088dd0c4e10fc6f785b9011a17742b8836506ae1d7c1c8892311c6244c460866d081a158418743918c4a22c42ee857106ca02341c883a511c219be38e88d8874b1c7c39289088723023445886250bba15c41b283570c4e10fc6f7866f0886110420688e111661c1c1d2839111ca21d4462850d0d1a3aaa337c43f050e380a2b8c62506822374313843f1bde16e404688951082223444d8893103e10342b0866f11160c3e2b888030eca0c3a458c62506ba2112312c625115f10fc60c8c1b08ca110c236905490ef235426b88d68c8b11b400e92c712aa10d2312c08d08da189443b85e703761914313828708691896422862b0c4922b600b8465014d1896313843f1bde306460d808d088225d44568a0f13ae10343128e02915b189c21f8e1d12ea37bc046817f047e3d1450f8d3b053a22bc45887071159283e50783a91d49283e21f8c191836110431249d7811a239447187070d5223824bac627141e10fc70e8def13ae11b400e8974941f2cc40bf86c12381275e21f801708ca275c14e80a71a75275e04686a9115125561fa825e91bb110c10b8599064e255444d88dd011a225c43b88fd8e36226246ec8dd12aa10fc60c8c1b011a23f475b88b691bb110c2cc8333064e1644313843f1bde0234701843511b925562c88627087e37bc60c8c1b011a17e44aa8e0311bb103446e49a58c0a16524aac4430d3616642fc891b864e3a0246ec44311ba085c44648fd8886165422182170c0a226444d87071139232629784cc871f11b42218465071d230e1b288768e771a6435a8f5a861b0d0c18641b387521cec0d948b788da17e414385e8915302d445448419082226a43ec443087e007400891370b1719ec2c546278c72189c21f8c188c4f09f458a887b0c4e) (ReplayFast.packedGroup 6 0x97c04780d310e20354158819f119e0f8c0878887080e14cc89380c6811f04bc0468155074a078c12f840903760e8438f808f110e06640b483e7019e4a5c45f80b512060be41a19233119e1a5407287b10f661b0475987bb0f321f3c598851d02da104c14d88a882d306641d0812f0022006c06d82b1119e0f8c087c10f0de505560978011003605541a9881f01b50556097801100362fc2063c75f0d2604bc04683a503c6097c20481bb07421c7c221844109823aac46782fb07c602d40678871069a067c379810f110e1894255860b120622a4070820f06421f0c1f540b5874204bc008801b117e034c1a192330f621f042948887011f101c0da91568117101c927406f933a456a034c06f00d202d409780110036036c1a980d280e701cc48f872d121501ce3918725120d01be40f806990be0774034808d00de06ec1d284930cbd01a6047801b016a04bc2358073025601bc034808d088610fc47088c50d1e0bec06381bb11c60e5470d81690cce1b2438e875f11b2065c4418571080e022c29985ed0c16235c37f88a90c8e083c2c288db0ac21fe4709880709921fa2063c06f03ba2382047c06f018e0554470808d11ca1c1c471808f016a04bc008801b23d50556046806f018e2384472870702aa238a063c08d00de0c6405a8073087e078c063871311a224841c480391c06110c21f844118361b5a063c08d03c601bc04780b5025e004400d80c680e702d4097806f00d20234008801b00e6023c14281ef03c50a16046806f00e6023c05a812f00d2004400d88e111ca1c1c47181ef845247aa047c30f1f6d01ce037808d08861104755808f00e60e94470866f11c501ce05a812f00d2004400d822900e5023e05a812f0022006c12f81f9011e0eec8f5408f816a04bc12f81f908da00743608eb300de02340dd8b3104b2124c8fc8285011d065e462812f08d610fc08781ef1ae21f141ec85190f2e04e40cb80cf10c90a1614281f88563110c22081f906363aaa12fc46b003604ac0c1812683c71d9438f8713124d077612f815580d208a405a806f011a213c18086850e76006c097846b025610fc0088713061e2344285838901aa0d640aa8d7103c60c7c0ee888884bf02d4097806f011a004400d80db01a61a0c94b850b04be1cac394830f120e0a3634c86b500723d6a12fc8d709b623620f1c38910f9031e28580db011a02d403788e1018e142c0348229025e004400d81e301a908a634286bb07761baa0f1c3590d0a031c097846b087e006c09588cf0712055418f8d71021e221c0eec1b50a5e3694146813119e50556236801d079e0972063c12f0022006c18789090d321ad40f180391eb61a0c34280da816b05540ee80c703ae0dfc0378069011a11b4221843f0562161432386810376097c45f89230eca0d0c1868b310f6a02d43d382291016210212fc069087e023415884430b0a1a0412f42b182aa0774063837f108601bc046843f003a0044102820705620b640dd83a505ce37bc2ad84111b550b66394872b087e143c1e9890705ce0edc70142b182aa031c00e8011040e08140ee837f10860234236843f0562143c28883d3061e242435a81e316620b9c29791151f710ac622180c70022055400e8205042e077448c89110ac222fc33b81d706fe248c18687b50fd615d20aac37f03ba05520efc443087e251a0eec2d9018f210c06381dd02ba48920eec0c706fe05564218069011a217c38f8861011a143c1e886851d760c3a063c37f108601bc034808d088610fc22081df0ada077406381bb074a386c286868d0562248c45f87650b8a1b2c75588a505c605746e481e1108211b400e81548563031c046825f86fe1c7c430415585ce0e3c12f40c783ba0dfc421808d0a1e05540f180c7120d078e396872b12390556046837f03ba210c287830f0d3214440ef8069088610fc22080390dae0f1c39588bf079207840f182b1114a0b9c14b81550a5d0f26187843f1b92103c1c28d95119e44540fc43c791f2242427284d710da487447f43b7881a37ba187c30f121a1c4c484430f8e561c6449242b191221cac44c41dd86fe210c034808d0562143c33c81dd061e1cc435188910e322272187c6970886110436b83231d8d077615886791086143c0ef856d06fe01a4046843f061e196c5f086eb07a60772187c6790d2e110c21f84410dae3d6c39886bb0a6207846e4838511961c6446842b183be0ac446090df143e226a158c1df06fe210c034808d087e1c9415883b71c361b2c1e1830f11710f0e2498850861f10fc18743b78e4610fc45e839b061f07840ae8dc885630dfc0468723061e0dfc0468725143e2244249888e83bf0dfc4218069011a0edc221843f0a1e077c96d89050e5624420efc44308821a5c15889050e5a1c6448781df12290ede1bf808d076e244c3918725121e241424988ea876f10fc034843c871f10143058ce086ff01bc42743798376238438e88d90926234a1a0c34101190c3e50f889685d3110446442e58d121632171c01708ca0294053860b02bd0ac6221843f05610b660348443087e251c00e8011103e287c10242b18cf616320efc0390dae1cc20dfc08d08d6004400d88810a321c7c43f835317e104b626c8900824711b400e8356823b0f1c737409388da11941fb845e80e71a0c06d406f823a04b4039806f0796))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a6136801d853a006e0159080802f0d14115401190a2004424980168023006c046801100de213c42e801d0e52217c33c873b0646486200ec01b011a0044427885d0e2e218a00dc01700de11b4221844108ca1c143a2873500d201cc2c8860f02460d3c00d83010d0a01c442e886305ba0fa40478415187a185c33186ab0d761bc4426883b070e20ac423801d0125023e3e68ee30fa220ac03483e902460d3c039806f002e1d14382869f0c7e19ac37885f1100501c600d806900de005c3a2801101e9006e00b806f0e6a218c09180730b2201a400b806f0e6a1d1438283e9011e01c400d86b310ba212c16e81ba811f048c38281751096023c41d882b21c1023e03483e902460d3c0398591002e01bc39a87450e0a217416e884d0de2438475f8641104e0e5c40288470b26091c047417580d20fa4091870510960d3c1c28ebe8247005c037874110bd03d6102887900e101ce00b806f0e6a1d14039885a8127078c42c4017802e4bd200dc84d10ba091c1638848802f005c046806f0e7e06d200bc0110036213c00b8856803701bc33c801b10ad01c642382cd10b901a6008884e803b19a434f401b8022213c037872d0e3221741468862802f1cac42f4011812601bc038885300d2004400e80170036142c90d80f502460c9432240f5803a006c008801701ea01ba091c09300de01c4429868300d2023421a832306c21cec42f871110c5024e091806e80d301bc03487470e924bd2034c2bd00de01a40d880930d061cec431819b10ae01bc285809380e2214a039c44302ea1652038c07100de110c00e80110882005c00d8073011a024c34c86b507f606cc90d81e110ba067c39386630cf2217a0f0c06f0d6a1a6422184410072198c33c83cc836706cc1e1885c836701bc0498e7710aa0fec03986b50d3201c42218441033e198c33c84d710bd067e034806f064606c415e82cb086a0f2c423409380e602340378863033e21743878092833f01cc0cd83c310ad066e046806f0e22024e8f4885e80e701bc00e8011002e006c3a48743055101c6037801d0022005c00d884500e20384431807310ba024c07ac7490e86067a049c06f011a1c3c762885e80e701bc07088630e8e3ff4046885f10a21c44249885680e32114037846d0886007403882170e8e0d5c0d94071908a05d4049807106ba01bc236801d0e6e0e8a038c46d0886119417582df033501be430807301ea004400b81fb00da016c037921d041601c43a5874d03e60d6c2c78665043e4a4c44889051172236410681e1041d087e07a8011002e07ec03680712426214a107c39b163101c6038885e841701bc039885b088618bc2ca407180e203d40fd801d0036004400b921b00da487426d885480e303d4008801703f601c4249806e83f7456c42841e383f6078a104c02b0ec107ce33d8011002e07ca0bac46d0022005c232801b043e05d43074205908a2174167884e83e7163c03641e3888610fc17241df9c1a2c145888aac81eb03d4037c46510c23f2403741bb906e43820cdc2170c2503d6430844100de03d42498555099a01bc3a5819b10ce217c03787510e0a234c47484d711ce033c45a839b0639066e47884df11d103d6037819b03be06ec07a41df83c62a4c0f9886b03be21a20f9c1f303be137447c41f391fe138c47b41e383e6078c47f84e7120507ce436887109b621aa07ac46b0882119426684d101ea14f20cdc4650336125a0f7c05b08b9078e26f84dd1211077e26c84d510d907761fe91c0837f084c94141bb8e7206d600e8011002e006c0cfc3cd2435066e035915a833311bc3044197875a16ea08bc5ad022d060e0ab86ce82db110428441698d3207ca0afc485144d05561cf8ae4825b11d497540a38146032a087c4ed0bb103960158448806b116c01a40e187f64b32037c6c700dd037e011829e818f050441c40a384da41ba039c86100df02340378073003a004400b801b10be1c7490d407390a2124c039808d0e362172039c06f01462472037ce7d018e01cc03788d2818f02340398378816b05ac6ab408f841e2122045c35507ea0ecc21b4073811a01cc386886080e7023420480730cbe01cc04683a50812124c0dd407380e601bc4794073811a1c941a0808b011e21dc0398b310c8e1a8c072408f8116023c1a080df016a031c249859d11ea0ba459886470d561b0493186a3111e239c475886711d2231c476834b041a19c40708695093e0bec1f18208818f02d404687230886118447d890f05d218343388901122e287c34a849f0ac2225c40f88bd05f2078418687b10f6a1d9c3f586c90ae502d604687230cf6498c05a846111f621bc174812c8117023c1a0808d018e043c06f8a1f0116118424988f481170234391846d08ca0ba40c1815f01161aac03781551d6e02d430941558bda23bc44788e711d623a446386050ce2127c17d881711d9043e0468725021d031e1a0808d0e4a031c087c073143e03960728905016b02d41c840e58ada224400e8011103e081486f88b881bf14340df40c787860d0404687230886110423088ab110a0ba41f289010d2a0394063890f252a19ec44b92631d560d2c10582c310de23340cd82fb0716037c75640c7811a1c8c50f8897103e0d2c10588bd03c20eba05ac5dd03bd023e046871f0812004400d812f074205540dd83a503c6) (ReplayFast.packedGroup 6 0x4a9a312c27d2415186621e8966801b053c00643a18742021230bc6dd0aba185625f916e8c2709a41368e0c801b040c00646118946144a307c26d1b86020a306ce3d013906de3a291f6827f2a6487441299532207c50f8e372159031e13f815709e604a41bb813f2376031c2da81b71e51003618b800c8c133e447c44607a2ca12c48b743a1853a187c13487810f0e3ba43d78dcb07420b5229dc53b20c50826132801c83c31b7459b81e10411181692f80848bb3051c2ec4601804e42922fcc24d173117ae04285eb026235546b845eb999a35546d2446d831602d44b443c9879249c2099c5470265052e279814b08da49c22efc6e10dbd11b65d4924b17590f26279803d028e2ea41e4413388fa13ac099846d1785110619e84408bb33a445d48fad0321174e23a9006865f0cc4197805905b115d62ba900e8a6315d477f45258a623b5c292809c8b8b432c7d345bb89be2c2a2d4cf9718a1164e758859301b51676325865c8b2b03f43ba45939d3a034a2c6d2491ee5162e0b18bc28683130425c83408b0b12dc7bb45758f12099a1fdc10307f512a63778545095115ce2c092b489531c1459592171d8644d42544571a57e2e8a2aad2f31d7246622a9d2430df61afc142443f887e04dc77b4551a4863b0c2f1423184623c8a29ece3707e10e3657d838d0a7a1cac38c8b328a7b0e3457d8b030e222bfa09fc13f164514ee75281dd83ba3382299c14f02064a9a267c533099e279c38889ea8a6727844ee870f13b512b62338dde841f0a0c107417589da05d216fc3030959080671b8200843f11bc10f41b9865e06e20dfc2df037d02de27a80b680231a24008453180f61aba297c0390ba5099e03d826683730ce40dc4529a2c21a2a265d04b1b550c6e18d8192816f02dc265452186560cec121400d801a457a256c6c3095a198a05ac0b51a7236a40b18d76816b02d469381651a31132626485210e461ca44f64521936e1c6c4dc4201903e287c10041719f4605c42d4872b13dd14364f389eb0e0e27a2267c7270e2a27ba238c47113bd0e2e1c584cf0e521c5c4f7450989ca263a267c9e70e2627aa264c9e913ce1c7c4da44a98daa12a4596872915f112a639187210e362bda0ddc9f1037646fc4db449f8386414c0e4439b880e067a0d6c1ad1c2205c44f8438b936a26dc38789ba835b26840d6838b0736267a0f5c1eb003d0e3657d8e97164e1c4c57a4155893e2a940aa8ae9071a2bb224fc40915ce2a9224bcfc50535121e6e082691c1110fe0b38137087d11c64ed871b13b9114e22980a488db1e743cd878f1c763b82235c4bd0ce5119601883e688c310e4535445f88162e8a221c26f04ca37a2117c151020600cc27980b123b22ea4760822e861f0c3c11e409f9c76027a220c031167110fe2a48b92886b4bec87640b582ce02d2211c04d084510b6058813b20fd108e97d904c882b3e7c6f4441386460cbc1218c8c881b0ccc3dc8e4486f702c415e80cb00820a2c18b837b25be15ec899440384ea09b46f44363838a07241b182f0839f0a2c0e743fb862e053c8af437b86f6401495c43eb825e44f21f4c1cd003d0f9e058801e87cb03c4508437382c2058c9388cc0862312fc1a284ce856b13bc8e54293839a0c6a07cc293211503de18b803d039a16cc13f8c87062247548e88373056a0c647ec852101ce03dc07c438f8c520e3a1f1c4df138d0036006918c87bb12a426643d98b5a0a1c8e341f38f9607cc0b084c517d243b21e9c56d01c90f462788284879f44ec70643cd9abe209470443c9863606421e3c27304de38321e2c83f0fdd0d4e1a98d588787014c15d43bb8b664942107c1cd041d0ede14485ad1ca639621a7c34f1add07ee24381fa876708d46088bdc875f13e482243a589160b8a1d1d0e519b90e7e9388cbe872f49c4663411789e6045a1cac4f305350e4e2d682872115045e0a58116872313cc171438f8b4e410a1c4c4ed05c50e1e2d982c6870b12e42608f7686ff0d246ff840f1bd10de6276848905090d5e8728d0486a713a489d434f81623c9c6fb434988163742008c011069101460088050869b00444ab434b802241621a2c0110e790d0e00888308683004433f4321802217aa18fc01124b50c6e008901e863300441c940658022019207bc01101ed0c3e008925681cf0044073430d802249720fec01103f90bee0088e6685f3004487a42eb80224072174c01107890b9e0089072817f004405f42e580224312171c0111e710b760088e5a85b3004478642cf80221ada163c01122490b0e00886b88563004479d42a98022434a14fc01121090a6e0088e68851b004430041ed802207b2142c01108e102ee00880ba803f004400f425f86e60acc12d424b8022452a117c22f202908ae2758be6843f480412e421984ba100c10c42179e3600546068d96841f16b42a9420b8dc21542102c69b0c2107ee37a894e83e713b488741e38046009c66641e188de10b2093c46322ed00de0ad910d09e600440588037024e2ea40c8824b203d06ee386871313d906d6286850b07bd06ce3308fb50321067e0088fb11e061bfa0cdc16b0a8a40a2091c131024505d600884810a9e11c47bc8f1f1e51048e82091ee81eb3f7c6f74093838e12043c8408f9f2e37d2046c2591d4241e2039c0231dd901c630f8e0e80df38946fa8d411a0a)) (q (ReplayFast.packedGroup 6 0x65c23f82ed05220eac1de802300123f6c1278e1a877b008c0048fdb1ba63efc04187f3084e3c740e280fb02c20e9a148c55b02a2451c9488239052200c40818431038610b419e833703250eae1d582ed076b002464f43ab8ab605448a38031020610c47cd8f1d085a0cf434c817908350bb62ad8151097e3e047a58ed90da23fbc98892990c62109c78e81c522fa3a5417643a7804626ca1b9c4ff05350d0e40f925301ad044e2d082730832044c88240b981721b5a182c2730ee90b862508dec85473e5c20e42a19922108c633424f9f7e106211cc55b047108ce3238c8883ef183c70d41bf801236aa0dec275010d06ee73f8004823b479c0ad8195174a35a4300866b09da120433240e182c635aa02ec4ed0a9e44a2016c04500b900160cb802d000a32e2032c6351f9100160708065000a31441b980272092039e8728cfa81c319e4032c0651971032627983c90fce2e6202ec05d201d01960328357057a13b4240854f03750196032882f06ad02de1ad8e9b1ea50196002845d019633b40028195016e117402084550bda09dc0e682f900ca03242ac84930d9a154c07080e7037e3e040fb811d0b6e094c0de923507ad06f67e6815587e20554708411d84ee41ac18f91210a060f7a073c0e10466073413b804114ae3fdc17883f5011610dc1d58207076a11341ce40e184ee01047d48f5305de0bd422682a3023a022c0de839d19b5032602080c925321b3407082e1093503860e6827700823ea47a9844d1422039c84b40c9839a09dc22a8a571fee4b5c23792991f021134289851507821baa032c041039a0be42f68469091e123466d8ff7207a019450a81bf0eae0e346884065839a09dc0208fa91ea60bd4226835b00ca284205bc00508ba17b4049c54f090213b478f804108aa09dc0e683430f22024c05b8abb2176038415182a11e0201647a9801f06b603241f240e189020aa42a784ed1e3e295c18283c11e6e3f3437b80e10c76165a114c5591ee900160028cb88407059c2104005800a08a433c800504063d741144203800a080c114cced0d463412101c5ed0c7a15642768481037733b434f8d0c825307347a9927f040500160948005074d04a665c8f4b07ee17b4127863b006604a411a8033032a203413b86451ea6195c2b286fb19b608a404581bb0779093e11a803309da120412743f7857a074c11a803304ee07343228f5305ea0bbc328835500ca0fdc80a424f84ee1a3a016c197005a093a210c16319810dce07e847f01c60dcc4d9424f9972093c1d18c5101fa00940718d04849f000c6288025022a1da484a402d805a32e47a58cfd084233b4351824e8843000c67690011a19093e33c8d04805b00b465c408d89e61762016c02d032d01462a78832805b3d2c0168639084206542de863900623d2c13e83a70b5a18a495986e3011a4a8c151824f1f420144337402d805a34347a582bd03a633f40ae864904e22dbc2e3464982ba2d941d185c789da12042a7810f1ef20d02016cf4b005a3d2c6868f5d19fa0e8c138d0311a0900b630d85c7105e343467e83a30d2600b413887ec8b8f3434249848f0c76186c2f685a119fa2c342e383a30d2600b432445c789da0aa41428199098a461c3ef87d51cda336427684810a9e3d7494c82a9050a186c0cc84c5230e1f7c77485c90d0a171a190c54f038e0c8441946658cca071a1cfd24d08461f941cf878924f514e633685388d474bec77f469f8c3e168414e804d0dda3bfa34dc07d0d2b13ac2d085d28d2738248188cf28d23131c5874197832e39fc668468f9ef219120cbc14d032d15d665685f51a91065e0cb8cb919da2dbc5b681510ab61a3c62885f5000600f43a98cfd004e107411285751a1a00148314575804e403c3c087d50d2215d2347c1510ab617b47f38eff0f061f848c38f21098a341427684811de2038429b41979972065c347469189d2436a347c55b0fb218ec688868f08ba20bc4e085451a091a3e3688ed91a0a108c6614197857a065a346c63d00723cdc3c8873321751a2e2a289c08d1305440bac1c7097205d2342c2710d963392341c4ed09023d742978ef08cdb19b429b467f8c6a1e94233912c88630544218419782a2156c73f8fe719da2dbc0cb467989da120414d464984e23f4a0bcc54f090213b48ff853702f23b4c2688649094a42ea218c1971fcd106e0a88103253a3f9c0e1841b03250d8e21891070eb20d8a33bc2650612358a339c261187519c604a80088cdf0644938466b806e35aa334d1691b89073e0ae81ce862305741884533851614ca292ce3b0a490e5e684904d072d190e2d991fc89f313e4142460d857a3e5c4c145ff8026010c8538f2687d3010c1f445fda332058c30645fb826231ba2d1d1c11d4a0a6c1fe906085830b04165877f1e7d15862ff85a30f1617f42fd86b10ac2190a2ffc6910d2617fa148c15705221ba45bb8f1d019e4532333c15122de44446b04665897213041a1465f9bd2100c09b8da28cbb0aac898464b88720e32324c15724ed191e13a8c808b772c4c2dd8a0a8c6f1b7431b86288c8b3ea493f8f528c8312fc97145738b5a12fc2b9801920561e54372463f897e1f1a217c0411d4a160414181cd085e080a314c5ad0ec515ce01f8f7f203615cc06d41d583aa09622f2c27d0b5a01042c08ea50bca0b847d44627844a) (ReplayFast.packedGroup 6 0x3fca059c4810351027e04a81ba80df00f42d6828323823a940e6853b07fa07742bc857f016e0aec60881ff06720cec193821d061a07f41f380b3018a0b7c107842d22d901660a985ad0512394c73d8091248e097409e84fd1f424acc1db400d8ab601640ca809501ea00342f68151007a16b414191c11d4a073484883fd18223d4c15d85a3062a0ce419d821d1fde0314161405980b202540ca819700fe034411c800c80b302540ca819700b200ac07a800d08fe17b4063828f0c7208d493c82ef053241ec0218f6b0ada083c2248f2f013e1f4a02cc195012a065c0378059012a00340ca80f5205a04848349066824302540ca807f01a2327a037c195012a065c03f80f501a200342f6806f018f16b414191c11d4a073484883fd07863eaa03bcef3093d01be1478639219a473483d8c1b1fc501660ca8095032e01fc0ec400d829a00340ca809501ea075c02c806f032e11fc09080770d4602540048c950ab60544063841d1add031e022802b02d608c484e83a7156a098409a80fb044a4a9c7064077812a32a461581e7001237da037c2c100b2065404a80f5001a04840cb806f0d4602540e58c030ab63c843ef87d5020605441178fe71f4a070c1fc84b11f5a064a037c1211c4901660ca809501ea01bc02c800d012a06540cb802b00ee031c8da877b0ee6206425640c780ee02540ca81970b42324c02290fb03ae2ff45ff8bf901be35b4063822c80ef02540ca8197024211fc6fa829d04da10da037c095032a016407a800d024201bc04a8195032e01a40e5807b17fe08bc7908d6d0fbe13ac946406f812a01ba02cc00d032a02540888196801b05340ca809501a2386c0ca809501a2003409085ed032e0e840a7855b00b201dc31e8c07013632942598dfe813717b42544077832a02542ef80f480b3065404a80d1029e156c1d0843100b22e649448efd222901660a783a1012a06540cb80f501a20034218803d0136065404a80d1016204ec07a803d08ba157c201812109e601dc5cc9289222a476486586bb0db612e40e683e700b20cec19382210cc61a9c8448a070ada03ec2c38775191d053e1d08095032a065c07a80d1001a04842f6845d260a0b6c1458201007a053c18b824507b6164c0e08c9e85b7003422e930505b512d60118fda85b702540ca81971e421f7c16d8e110ab61a2a16dcee91f7e09d416d8f2319490e8604a819503b303440908e12801b05340ca809501a2386c0ca809501a203d40cb82c103b237bc2c380010ada089400641d9832a0254068819702420e840ca809501ea034421881d9183608ba218c43109d635e2218c5311bdd0e862018ded1c120a746e183a11c850b060ca809501ea08d42998195012a03d40688bdc8553156c2184121829a04820f3c02b053a11fc03d900f02fa0b043c087870faa206422481e71f49046e2d682a909f2046a259c02303ed0f0607d862682430f040ca809501a204821e0c19507810c862408320895b11fc292414180b61832063c141018d121e221848688830cc4220434395320d0a08dc283023511c615e8ab0885f11bc25641b9864e06e21fdc4fb235506b63aa81ac87ef0734213851f24d61bf40b843c187820af42f6832e8783252c344432f820605441fb83c0824311748fc40d181ea17b400280d10da210bc02081cd05f204840fa832f03ea0a7423f855b1f0212fc3a9856d0d2e161c3ff89a716a507d622d8ef91e9a040c009807507f607d4309898c824301040e682f912960482116c4031e4504862ad8f4b097e1d4c34b8b4517ee1ffc011812081a303d415e894b01a1070623f822c81b3284407880d881a311c40208277039a03442c180b70da20be40e0422d938a271c4df89c909be17dc4d341c18bca156c25f81511db21d4c2598a11066e109c25a40d1839a09dc0208fa91576081c11684bb018a033c068801f00b20cf407981c10a5112d68be81c48967054413b91210cce14642ae90b91ac110be583842e88e3116c11a91ec86c7157c31d836287cb0d0c1f280d4886f05f4653442d89220a12089c11300050dc631a92fc85db0dc404342e18afa130c7bf42a3899e3b0c23841e7896612d42b0411383ce3bfa07ac19701ea044c15180031b5608246d042a39e9631e401182a31b41093e6db860f1b41044e0cb8113037e18e415e894b0bda3c1c7c085770afa2f3c7e2829b0cf209f431b848d04f636f42678dba8227065c12781bf1f0215b400181131b6d093e0cb81bf1e9631e207ac1970ab6093c17682e1004603d41518def0cf210866fa83bd083b3c841fac4f325f21f7a07ac0030bea03d46fd42e185da0fd400182e10837324c132801d193d0b862ad81510bda00c40818fe71ed2070c33f840902c20d0c1fb84cd242e284425882e1053a09943d591650c42387a170cdff05c23e943e987bf0a5a37d21fbc55b09da120478f868287eb0bb4001802907ea324c3078cac87eb156c0a885ed02063f9c0e1840902c20f041fa829d04ca02743d587810c3e3efc8bb8e1a87eb37d46fd90311bdd0f067ae8ef1036e18f2176ced90da20bb401182a3077b37d41d5c4231ad90bb67a5803f0ab63a4c5908151097e44447f786150da23e0478385ed00060bb430b914d0bb617847ac92670aa6110c4a68b5a85db3d2c0018f810ada1b4476c82a10b0e15d2127c55b02a2))) (q (q (ReplayFast.packedGroup 6 0x1d40008df3192e006c32a807a80eb01d48978001012a031c6108152818f000404a80c700f62d5c0a9407b8002025407e877504ea304c0a94075803601a62418390805b00fc045401d854e0f3200dc001012a006c01f80cb0115006e6ea8ff91945003694d8fc12331001607e83048003000404a80f500ea17b40378001012a065c0168075001a001400e829d08c6006c6d5401d801a01d40008095032e00b40028d9d0056093a002cf4b18ee31ec2c3856d1f0100060349205000201ec04a80050bfa01a400e86790d46360200ec06900ea17b404a80e100d216b404a800500f6000403a800d0bda01bc06781130062007492c87811f7e44f41f7808a82270004034802d00ea044c2a3816724b21e043c28fbf0f3e483422f8c80822716b4067801d890e0072070c1450b5a0a1c1bb83d9043205ca03dc095000a01ec95d807517f601a400084450bda02542d6828700de1ba40ae8175072649cc71b92b31bfe1bec3c981311ad901ee04a800500f601a403a85ed022601bc034867900ea00040348de9026e00c4006811b088603846ff86350ab20782070c137227a1de43cf843f01c23d7a089c09500ea01a42f6806f00f601d40188bfb001a027604a808a80f701d4034802d0bda0254625807b00de31fa03dc02d00ea0004222841a80d30254089800100f6025400285fd00d204746c4927102c202743c08fbf22ee42f4309411d800201ec04a80050bfa01a408e82091ac5047693880b102c202743c08fbf22ee19dc3094069812a01a4089c07f037501a6000807b012a01a4002407b9cfe025400280010296153c276932100ea052c2768481050a01ec0898031012a0014000802b023a42846b7414b80f601d48728df680f701d45fd807b029604bc0ba414b80f602540028001227a048608a8772823b11fc5cc8147016209542ff801e80f7025400280010b42044c0188075001a11fc03d811d025e04c409b8de90242046c2b7827322463b3c3bd8773096220443ae85cd09d24a1a090c075001a02540a590e51ad5047604a8005000216840898075001a11fc03d913d0ee61f743ae84e9023a12c42ec8f21005642846b5411d80020254416800482372fec04a8dc1211e022c6ac4113805a01d40068095189632545a28113019a319a089cd310001033695d814702a637a42018297026e2512000ce7f000201d42f6809500de048401880cd0002044c04a8005001a047433c811a824303340008113012a001401680750bda106c0378c828227412404a81130009047604a8005019a003492c87810f0a3efc3fa920d17c2022c0968d5c823702546e78c151dfe00a413287811f7e021c098808b1aed027e0ad8fd08003027c066800d0236386c08e8095000a09b400082251836054c6088dc30bd5047604a8005000600a40fb411b812a00147c0856d0b0e3d2c0168cac813f01fc04f406f8b5a0a0c03781cd212212048eb811a819f120427c40cd80ea37bc7a58075005a324a045d2bb24e22e64058814706fa05d40d9402d805a022c03a800d1b4100b6067804525361dac3ea8fbf01fa00b40908075012a0334002853f023903363ba913d01ca3e9413081370ada12c40668de8824304840b5808b801a11fc04a829d0116065a0b5c121012a05ac03f819682d7033c006812100ea368c2d08bc1008a025407a8ccb02a6355c87d8f0f1b3d054e0e68b99028e2e841e44121819e011494d876b0faa3efc013847f01fa26cc0b181610ee218040168075001a0484938811d812a01d4067802d004e11fc07e89b302c62fec222811c8243009c04a8005227a3c8c09782610cbe0d3c61d8e6d06a6099a086c481075d033e04f800d021a36ac04a80f52092033a086c075004611fc07e909501c6269c4d9876b053a05840b18fbf021a37b46b486791e2e08b470d410d804611fc4d98161134e0a7408680750cf237d2086c0750bda0434276854f09023d742a0868c821b01d46fa40cf804601d4006824e8117118c0be40758116048403a809f012a0ed2045c08b021a0af4065812100ea033c2f680950bca024c0bd408b811604860a9809f00460114067847f012a0024090909f1af1054e2f68095021a01d415e80cb0bca024c06780fd013e11fc0909117074d048604f80cf01fa05aa086c121013e025408681a902a6002406780fd013e008c006847f012a26cc0b180b50cf235ea0dfc15d02e906a6067812101fa027c0b5c02308fe33a2086c12102a6033c07e809f004611fc2f689a701c626cc14c816102c649c46c485ad04fa18e431b86790bce18946de84011b0e043436985730a1e44ac1c64153813e033c09080fd060a000a03ac05b00ea0482045c1210b720af40658075019e02542f6809321ca329a03ac075001a00cc11a82771ea60ecc31c91c10c6e022c17a414f826e09d43658f0a827b42846364121801a027c0678003012a00240148095024213cc95d92710162051c5d4905d02ea492c330907f006200fc64f412182760484621413ba14235e2090c09508b6302488b90ae81bf439470a40d1878e08ca067c09f001a02540df809501ea179404f809501ea033c0eb82bd129600345e48bcf1b6e2f3406f8f2304ea206c6d340cf801a31e404a807501e9031e1bd8bad067a0cac08440c5927e02de49b8493127901d601e8235006a116c03a89e3019e) (ReplayFast.packedGroup 6 0x49c40188ba9090217642b38661249612e419e80f301a6004493e83b921150276279829b0009014600285a70906006e2798284800b39fc08e80050036014407a8123026e184c04287790f3e0484002840b023a04cc04a80f500a2006c000818b01162e8c04e8547195504ce00280f500a2006c08e8613024604dc099812182420212099c11d000a006c02880f5024604dc2058613000202143bc879f0ae2151c2ca8caa8247184c00085951935047600d801c81eb03d4028801b000a0074309811d026e102c0918133033a1812099c137010a1de43cf80010b16362a091c0850ef21e7c00081a502c6362a08ec0011c1d046e6ba8e09211e381a07ac11b012a051c07a411b8236014404a80310162051c9388567011a034c33080f320fa0a7c036411b812a040407bc1470ace03d6867817481a3116c49b405182b2006c0028095257601440c580f50002022c0ae894301a2046c10a8d8501ee364a08dcd091a2e03de2a3862301ed03d604a801b25760144000808b031605742ac89651286151c6c081311a1101460ae810f00a212e437084ed0a9e120429c80df20e23b4a073cd931c5a423c71140d19a2604c46c7408b82c6059c6c2403789e6051c0588ba9128a3d44219915f052d006e1c38e7f006e006c00282bd0116382419f859506ad027602d82bd12be1eb4068408ba10600de73f809d0036001415e8471052e00dc0738ca6806f3d2c04e80950116027c8728ca9193a321401b8c6d23de3b6c736408b813a006c00282bd08e20a5c04580e7189e32a464e8fdf1909039e04a816712ba01a40c5408b800a0af400d829708e2025401880f51c1a039c6838dd9185a04dc01486052142022c8db40e78036001404a80690316039a07ac005057a006c14b8471012a01a40c580e701ea04746c040f599ba33ec101856f14da0dd453840e7857a151c0b38a6f0ab20d24230409d81ce02747a5817a81cf006c24180e7013a001400d8e0d00d2046c0638d070246385204ec01b09060274073c281039a3d041718143043d031e0b18132816b0af4201826b1899027604e812f00d2001400d80b506ae445c30240b584d649f204ec0690036294407a401b82b202740028095016a19540ae84bf038e062c1ab82150236006c63740b59e96027604e800502ba01a40a280b5018e04f409d40b5812a062c05a894301ce04c4635814ba40635da09ec0c704da00ac2ca813d211e31ba0a2c45d105d04ee034815d09060e2404a818b042a360c3008c70813b02740ae80691a1a04ec60e8d7b23de1e143fa812d02ea385209dc06909060e24091c02b2142046e8728d82813b120c034809d0712151c0028d810236047613681228237150c2a585471bc2342a04ec387000a0274136835681ef2584071c0f712c90276018815d022601a408d8095031600140718163026225942ac809d12c2188c07bc49312d1038e00282bd012a03dc071818b12ca258c2ac834312d6135c8b28961180e124c236411b80d20574241838901e9044e26680ed1ed103de8728cc081eb02540c591171285038e0b38d8081c3152c06240df8a9e13b403acf7d23fd006e1368594800b39fc002801b00ea00041c38cf08037479c00d80050039033e00090e51a11006e1f984830712033c00d40c78406031c07e80271e09033e3198483019e111400280951eba0e440c5820301be341466185ab0c590276685809d1991037e22280df161a186206fc235039d033e8f380ce81a303f449540cf800a033c3198f4b1eba039a067c38700370014034801b018f313c623809d89d6439a00dd12f003501ee15385b31d5e086c2f9401b8c66120c1d18025003501d60028356803b0004687401b87761ef2002c005003600746f890e51e1e37da00ecf4b0036001464a80fd0046038c84a88351bed006e04a8009000a006c00e863324623d7406f401d8002388460490e51c55006e00280750262058c00d801d00f647bc872878519521e7c0f98cb51ebe3834049c4bf021d006e00d8ca080eb001400e863300ea328422e80fd0046038c81b8e1480eb001400e863300ea43947ae8ca880eb11dc01190950ed238ec07e80e3176a360a00ec001196603f401180e3212a20d4715401b88f233da002c005003643947878df4803719c4002c01b0126007400281d300ea02745f9812305a603dc201409d82c604c424180950c663d7424d818b08da250c287896d0b86048a03ac01d0126006c6b4912f1aba00a409d4005803a024c00d800500ea01ec6474075812644bc049801b003a0014098848300f6320c8918773103a0e2464e40059ad231ac0028674803b3d2c049801b097e00740988075013a16cc89791af0541027609880752142048c872802901a2321410590b2803b16cc8d7801d18ce480c6b5401da25e007463290e52246048404e401d81fa008c03a877501c604bc09b826104e6071c00e409d9abe3fe46364093803600040498d7d1be6000403d8ca3214200a41d98dd481273d2c0658001012a12fc04e827504e6031c87280cd021e024c6f440cd9b0a01ec65540c7991601ec6b2409d800216540918c7280f704c403ac0231f32020200dc095003601d47a5807b17e6054a03dcf4b076501d600d81d30062027200dc07f012a01d400d807b17e6033203dc07b21ca0b74648407b81fa1dd432a84028037)) (q (ReplayFast.packedGroup 6 0x33600880011e4237e2063cfe70e8e18f2060c0c7003a030407b801d01c60304002811101ea13b441980cd166d03d6002811101ea4a24008809522de054408180311fce13044f281c30c7a107c0c9831b067a3732071c0c1003a031c07180f78022001400092891e1e363c2118e2a81c7025400480e281eb00149448f0f0002004400280e501ce37e4136860681cf0eac924874e81cb00440008c73084632aa071c005225a119c59b89e5019b055c201401d80220072045c08b0fca3c82063c01100023872047c5e30906023a008c011052a03062ad8004813f120c31585a7011f253c206819e802300140a6801080a31b440024011802211dc0288e2508fa023c028809f018e30cc6178dfb1bba4932047c051019a3892028c09f018e01446fa80c11ee61dcc3bb84831c761f7477584790b663cfc22c8e4b20ee0a642c8808f0c5e477c7c740c180a2329c060801080a3027c028858d019b004404f805101c6033400140e3800a07d45a68b4f0ab61d4a066c9d9241901460638011000a072c5ff83bd0906156c02840c18182001204fcd050022001406080cd0022120c06380050ab6027c07180691f023a4c072854501ce3e5c11f897e81cf025402084550af62c847e2842316bd03962118cc881c700140e58b691bfe01442a2822b197d0336241800516822cfc2ad80510846311a060c48308b63d8a028d115003616bc2354011800a03040088e1b018e014400880cd1c2637bc64f80cf9e4221cc7b940cd802200142ad81510206070c0b084351c25031e911800480a333f4008c0111e1e0142016c1cb0d1100460168051019a004406380cf20a23762067c02708fa033c3c087830faa3bac3f08fcf1f49033e8c2918302c249c48288d62818f00142ad80c68023009c13680112369033604a8009000a156c210408b8efa0fac04540c7804e001401e815101161f6c7d284b10a2a13bc063877501f6035406b80af1ce5031e1308c3b0c25022e013877d0ee23c8c81f8f4f04c20f043094051870e00b404580511caa031c66e842300d232f2028cd07249a1f943c48050818f00b402d80050ab6031c3178d1108ba34142a284c7007a05440898b08818f00142ad802d0116009c241809f08f2031c2238449096215b461f8769207e3d3c7e7822501f6138c27287e50f12390c162918f164d031e61f87d2813f208c002408b811600b40028557004e120c2768e350fa63d0a045c02d000a031c04f92230115031e9118cee813f44bc1cf8cea80a346140348cc4805b014404f802d018e3c3c066920d13b23892066cdd900d2108c6b140c7800a488c6fd402d813e3e4c00281110056208c01680e50fb61df48da8003206237d204fcd0d000a027c060c821005b120c016912c813f09c4001408b99ae40c46754051813e014404580691e1e31c42118ca88117014404f8f0f0056022c8da87730fba3c84653408b800a04442418c9100d2208c1718c67011637fa04fc05118a1022e274819a80a3001404a81cd0066040c2d9855b02a201a47f381c3058e193c18d402d82f213b41464005800a00046dc838700d200146d980050846355a008d1650eea03043b940059cfe001433c801101ea00b4028800121ca0332028c02d01ea0142016cf4b000a19e40029205005a001400880f50002022c04a818b01c6027c002801101ea02540c5802d0002031c233811b019e03dc2b680e308de04842e0926701ce154c32540e38002022c2a185590a061404073834301c62582063c02d08ce001400880f50002022c04a818b0c72408c24d85590a86031c71b80e70a02038a08dc001011635f470b90ed0ff604b207bc001011600ac5ce8448805b39fc002801101ea000404580950316046c016809f8c6a027a016c00101ea00140088095031600b408d808b01ee048682184690935046e002811b09220a6a08dc00101ea00140088095031600b4045855901ef039c4b480f70aa225ba07bc70f0e1225ac772896c818f150c000808b0ab203dc07380c7023604dc207894312be143c73e8dbf01c6408a063ccc719f216ac684402d800a004407a80950316048401686350bba4434000808b013f039c2a58964805b048400880f50002022c04a818b018e027c22e802d092a03f42398a731366151c0138e16818f04842b68005002203d40008123019e031c2f086dd0dd209ec71b864b01cd031e00085130a2e12c4097815d034e046c6be8df3018e385a091c0010c6e38dc073854b0545048600080f50022022c04a818b024211744b04121800a498400080f50022022c04a818b12c2000400880f50a86022c04a818b000a12342ac8e3701ce0d2c07140e781ce345a08ec48305c5043622e8e4081eb00142d382c7000a120c2d380f5000a120c3158fc881eb03d414240f78c721e8a071c0e312da1c6c4b540f589e2120c31585a7013a178c2808294813b253c37f842f06661ee2008c0050a7e0042016c00121ca32aa008c011000a04340088005012a0274824802c813b0cc4196819121b901460008c5521063422008c0050cf249c40b0800100a20044002809d072a11cc07a8e172106328a07ac0010056439455f8caa813b000462a8d010c023422008c09509e600441c1809d0162051c93880311752120407b866124960cf40a9907e802313cc0028095013a11a405881471732) (ReplayFast.packedGroup 6 0x31bc0ca8cb10822005c4d583830871005e720859b090a065420889ab114610ec1aa835d18a204c48498979138a268c106801684eb4814656427198d2462470442679922319c2d58de884ab0bec242822b001f003c0b589592016329a007c16b090a14744ac91c50c56154c0078b5b16ae060e2a28182801f05ac24291c50c56166c01c855b04aa097423784f109de43547c4800f0ad641548b7425d890a14bc2894255897a12dc101908905cd093e28e8caf1962188437780f5898e03d20c1c6ef0c36060a10cc62b12b20ae410c4245890a3d8a11ac6ef030508ce1a8826122ee2cdc3bb846f0fae0f4c2f1423185c608ae15b8f090152005402a8a0d22a606320c1c9e11392124c4f54157890a154a060c41108760302041c1570ab618f433e8183220210a4278822b01060712115c1571d6a072454c921322e908867668d04843b10140cf421ba23e1c0c20280a884331664217421588b6059c8008002841f39fc0e0405f804a012c205876d00bd07ee0fd838e841718ac88c42098ab23782101c687089500060008952840300045c441ff8002348a0fec00118bd07de0008c6083eb000469541f3800231620f3c0011a3107860008d2083bf000468e41dd8002346a0ecc001172107560008d2e83a7000469241cf8002349a0e0c001197106ee0008d1e836700046a241a98002354a0d3c0011a5906960008d36833b000469f419b800234f20cbc0011a8106460008c5a8317000469c417d8002350a0bdc0011a8d05e60008d4e82e700046a5416b800231720b4c0011a99059e0008d3a82c70004694415b800235420a9c00118c5050e0008b8a827b00045bd413b80022e5a028c47b00a104ce09989fd158e13945604133826627ec26f8ac28267136426b89fe82471b748d9412189162fd41d285b31d3213b404e411b935a26dc26b89ae822b272c4ea84e5127503ee07d89cf09be24e207dc4d909ae250201bc147006e252207bc1371551034e009800b01a503d62a98b24813309b404c40e581ca186c24e80010c4215646a640e581ca039e0008d3481cb013c2428f2d1e8a20bc7b1914f0932058414c85590c3637fc072833d17ee114c296801b0fee167c1f040e583a64bba071c0151fc903462498b0e819f46c4741844680ef01dc0e140758cb213dc03a84f70d7a0a12066c23f00222a7c89a8ec3242e2a6c54e871f150502ce31a80b2818318845d940b38b5a0a1c91040ad9eee07543314099810a1e846e5408f863e023a04acf290035022e93789eb08123b0c89a84c88107447c3aa407b8c3e324a02cc0011a9101462a38165227a1dcc3bc87bf0f3e14ac85f882c809b09a48ac4049862e00fc28f8bd7182209fc2c1857b08261484331900520ad011616885ef05ad00d62418633157217cc2d982a700d200d40fc8f61015a166201ac633090601ea016c5630c85007633481de802316a467640058d5a3132000c01d006a01140168049004601640008f9700be1da43ee805100b608fc002847908ae13142ad84bf0c2e36f450b4001800200440288dfc806b00b402482e1003a0044002800100a2016401a8b5516ae322c64b8479009a00a413280830ee616b471d87dd21da115c22c8f2102c213142c88cab100212042ab80b31c6a42240b44035805a0124002845b006a3af40818371247a36f4068806f87c626fa02cc06f00a30014024802d0c723d2c3ec4049818200440008059011601440248dd51be6089c72587690fba04549268e168093011400880050002156c04a905f1e1e376c92684230fbe01246b24095808a00440008dc708f240bc7878099257e0ef2037c02d002202540374059805a0044002800100a2033402c8d00819b01440608045005a00440028001004e022c0a68ce319e2089c81f87690cf238ec684927b072d03060088005029a00040608c5519460144645802d012a0a4464b920d0ee61f747908f0f1955030604580050206004400080c10ab6054419781c31c2e058421a40c1803a00c40028103005a156c0a8867f0386038c1f2401d800a053400e408b800a01440168095052101460168011012a01bc0028051047200b2028c02d0022025403780050022000461e82a8805b022c0608051005903060088001018200b40028e2b08463b646c740c79eee006a060c01d018200b400280c70da2004400080cd1bfa033c71340cd80220332063c02d000a1b4406340cd800232ba063c02d003a03040638001000a004401f80950ab63c1c25f8f8102a23b643ec81130c2a123c88883450c761a947618fcd07ca1ffc2138775038a05c4130827316023a846f240c7805a030400e8005002200046558f210fbe3ba45ab82bd0396156c7c087d90c2a1d4c2b6861b0d8e322c13985ce81833d2c016c02d01170534002402d803a03040088001018e00b47108ca30046022c6f991b50ee61f7408a8f211c2d022e000801108f2008c60f80050ab6054425a8fbf0832020c6ea826104ea0d8c7038e230d4a0fda016c01100020254004802d1c0232cc78790511c56022c6f1402d800a05442ad802d0e9e09b43b991650fba12c40e3911501ca39443ba402d8002004404a80050012156c64b802d1bf203341fa80e6818f00440008e1d000a00740608011012a002407a855b018d03d6002855b02a2040c98881c301c712c40b08b9d1f49)))) (q (q (q (ReplayFast.packedGroup 6 0x83203dc021193e02ac0168c79257631bc02481311f86011c8498fdf0ada2f5c6424049800a39fc0598c52805b15648b94021800a32b4010804704aa00b40248c7918de04c4138807b22aa1de43cf920901a101ee023801704cd01260558f7f0ada00b40108255018201e424280050ab647140a88e9322de365c30d8039068a13a43638fcd0d0206dc2e78747020a03fc40481c5070200dc94f8b56806f13bc6e68faf1f2900b60558047002e00147bf815d009200dc2ad91c50b4a00b43288cde806f005c0ae80ab007e011c0898f071efe121400280370ab2124c0908c93049e329a01bc15d090a126c3208515045619f2016cf7f090a156c8e291750b4a3a4c04186e719be0adc6e6802c8043121405580471cfe0bfc03484f31ef200dc03d80a30caa02e40108b41167e021205cc48509e602ac0238017168a2fec042cf7f016249c4976828b219612ba010c2ff18f2121400d859f09e602ac0238017000a39fc05c88130efa46d40428021025e04dc1f78f89022614645a481e5051502e62e485cb0ada1b1c55d844f0a4e0a5c2498994806f31e42798017000a39fc6298c95079e1954134840b026e00da051c0ab002e39fc05180cd04da100c5a280b8819b02ac00b8e7f1682312c05c80b48183005c1368c92817349b405c830880f7005c08c807b192d02ae06080cd096212fc64f91670155031e7d287d300f2033c94f86c71c1503060608c791cfe07043d48244818339fc0608c55008e313c23d800518a616840e08485167e2d042a384c720ca130425c80c7188d03460238ca6819b12c400b8005192a030464b85a1008e324425f8c9f1cfe312c0f9848517f62d147d287d325a231bc1c2801a818312fc12a80c109620a3a060c017000a098406081fd192a3ccc1328c888183098400b826d04e64b640f940b3808e005c0028c951952155465a40479cfe314400b80ab008e09b42018bfb037d010e26280f12342010c8f9404782d6011c1bc85af104213b42a78481000a02cc01c828d0a6e037c140815d04e902ce02388210a9e120424a90b308b9011e00b8c930156011c85d81c70d8e04bc04c8cae808f12c48b28046815700146564017800a005c656409b801e3d72045c4851c9a005415280a904b63abc5df401782d60a940458633195e005c653809b196205ac04586ef002e026c31984850aa638e402a84c709a603440b7409ba04a05aa045c017194e05ac2429025002e022c2e2809b195e32c4377861d01e9026e242849b057a032c0dc9025055a3c6c10280a90016105c2d887b91f11022e0b59025042e39fc0b58c9f012e315c242801718aa1bbc30e85c501e9011e25f8c9e808b18fc2498f06802f3d7412a800f012e327a007c63b21650016002816b206a05ac24280050506446c023800f01662d3c93a400f808e05ac0028ea505660964086800f0cf2011463c801706562d6c5ab80c11695011e0028ea504b204340078679008a31e431a801706562d6c5ab8b4b06de1044014c6ef1375005e00b80050506446c0b585ad2386096a00bc005050616b40b584850bd21ba42d1400f800a19e481e91c0800b000c0868caf001e39fc00b8635000a05ac00b8635090a011463c800f0b5a0de400d85fb0d5a09c200bc04704b205ac0868485008a31e404d808b019a005c2d682650052006c14285fb18de021c3bd87730f5e1e340558411196102ae16a82990155005e63c82590baa0a4400b801b0bf503360078e7f189a0a1c73f800f189a011c12c816b021a121402285ad18f239fc62b841103ae004411f837900360a142a98c4f18de1bbc2a48165019a2a14534825f09fe10ec074835522fd022e0238259021a026c045800f008e1ab40eb823f1cfe3134221841514ed011e1f6816a808b011c0b5400f82d6121400780e31c99003e1758255008a327c0078c7904de04dc12c840b090a0e0c5a68b4f194e06442d686350ab2410c101812282a7121407bcb831c99011612a8153008a096407b844504710116023804483230434657851d090a154c21c8cb1002e1bbc55e415385d6329a07bc445008a096431c8278808b0af40868c79081603dc3bd87c90f5e1dcc09b826f00f21214849856d195e11ec2d6828509d21d7402283b10d8e178c2f48635002d011e0078046802f043404585d50cf232c463c819103ee32ac2428549050a054c24984f3002d0646086808b0cf232c40c88ca70dde154c4dd920f12b5064663c8485092206442a481539362483c4a8408b8116054c91f409b813632c2148c2870691054e2a7808a81371884657408b996204346578259013631e4208810d0c42022c242855302a6152c7c28af482a739f421c83cb0a19022e0a9808a8137043412c800f04f207dc31081910ab6026a147d165193d0a2e1678e6a821b04342d3837902d5095673f8c508467156436e8232821b05ac12a810c84b71214142425984b231e4007804703e509660f984850b5a39fc62582591922151c00d914918cd096617581f28233187c65740ab89d211bc12c825b002a0dac08c80aa851300ac0118c9e850313b42408f1f038e128c794427d84da3bbc788427b8d1200e498b4275894a18420a9c15303221bbc0fb40f98b5a168c14d851f056a03e2106cbf51891005e2dc80171e0e327a00bc0170c6a15648a781fc802f05ac13a8c93195a) (ReplayFast.packedGroup 6 0x3b8c9138ad70e7214d4562402d8ba23f72004c001001213b41d240218002122c319849a80130004004848b046100260008f090002122c7b1844517050006010802d000248140e08f5d006e390424e855b0ab201240b9800900f6001407280e2806f00dc2ad80211eba00b4222845d008e0234000920500f60702023c037091a0dcc0004037805a008402380371eba000414a808502d1011e00092050466070201bc021005a11140009205038200dc22e8233027d00de0108001093a12642ac846924cd00860009205038200842ad854f09220e5403d4021804212041728000804300840238051000218d409f803680a3134c1ee923d1336473a01bc051000200dc90281c1004204042b3807a80a300b40008037008e48140e08a1109623e943ed877d00a213cc03d4051800248140e083eb0a2d011e01b80010c6a18e437484391dca18ac761817102d100de0108031000218d431c827b02a2040c0298fe701661ba403b849f06aa076a010c0010c6a18ac0108173008e119c1ee8553006d011e000862b004205cc02381510c6a3d944f2923d1d8600da023c0050002481402481c0805b000401680390c56059c1708f4b1f023c1c25f9049000a00842bb8cdf0926185428980591f8900b60168167000248140e08f4b008e156c02840598002481404c81c0808f3c1c0008059008e126a02cc0011f0215dc7a581730042001402c82e10da61b743748dbd00d213a42778fc50146095c09d40698c7e3d2c0108e93010a01a2016c0010906169c8b1802d05c23e042bb8059092d01a60bd81ff03aa16ac7084059897e3d2c01f830706020cc41918fc722f20422016c0010b4e120c016912d039e152c2a3819d03f6062a016c4830002169c00d81e7005a092c0c5402d800248140e084c7218644b40e740018002083c7a58005005a008402480010ab63a4c27480011e9600b40b980590b42083c010800500f2174c0cb402d80b200b4034922301cd01a60168069015a00d40e940ad841e00047a58005004612fc90187bd0ed63efc040812f0262071c0ee402d841e00047a580051ee61dcc3ee807f249a00b40cb402984da0db2000c20f0002059c15e80cd0052156c0a8810300a63f9c0ec80b3016a421c91780d31f5500a610780cf005201a403d4029819e033410780c101a200a405f80c902f2069c0d981a9015a188c07140c9817e00a406880c1041e0af407280e3019207d40dd815b0aaa05f2064c0d1017e0af407280c9041d038e938808d0ace1984255917b020216ea064c5a10056058c0cb81690aaa053c0ef92bb034902fe014820f091a01640b9807b0192085205dc0bb017e1452068c5590053083c015805902e601ec30f84f30051030610780c1005601e430d80d10ab201640cb81730e9e168423d87731e224b443ae86c703be13a47ce40d1857a18f2067c3870a9e13b4107802b00b205cc30f8028819b083c060802b000a3c8c3b987770fba3bac06687bd02c50336002924d04f6065a060c26d00b102e69768d56816b156c7f381510206070c1fc83ad04f600c41178ef3032611047ec80af03d60bda059c55b1fce054408181c307f20eb413d803122de4a244f28ef30326119c220833d015e03cc1a092df210d02b60d4819b0aaa0782055c2a720662ae2051c2010286198a04cc143240604f2047c62b0b4e120c2ac808e810b133c76192170991001e1398023000e448a03ec19f07e1014e2ad827b00a60ccc19c815102063eac0e1821108ca064a03dc19702c63f0c0ef4051800a0084024c1972406058a023c4670a2611346df4037832e12840b44021804239fc002802d838209ec0b1854f00461ef43b58fbf012618fc52880808043008415e8001041d00862408173000a039c0b3820f0a9e13b4013849b0c360084014c5a104f9008633c8058802f480c002c16b006e32bc010802d002e09540028289195a0bfc12a85a1008e329c6378c9925a204d43b981bc802f00dc0168021090a011c00b80051cfe31e402485430ab2055c1bf843900a200a46298c4b18aa315c62680b50c3e1bbc39740298ab2014464f8017000a0a240148c9b1966325c65b85550c46053c637859f003500a600b8005005232546f48dff0b4218740a74029802e0dfc002807b005232d203dc61f1f0901460238017000a39fc6278ca9192238246558e290512168430f814e809300dc01680210156011c00b80051cfe012412d85150a2604bc3638051189e32a464880991955014605585130d8e145402887c718dd0146097859f18f2001403e84eb00f601441448613010e1dcc3bc92d10f3e0212028c0051cfe314c62a80b51435012663c8037005a008473f84e909e631bc024807b00a216ac626405198f200dc0168021193e001414481310c26021c3bc879f00a202169048c9a80a331e4098805080f701f400b80051cfe312c64a8de9192e0a2409885a108f641d40de404980fa011c00b80051cfe313c6548c9119560a24098861305d900de6cb802d890a02ac023815d068a00b4024855b238a16948888515007200dc34e8699216e2d5c5a584a116b500de27786e71b9a21d48bf810501fe00da024c0ab005a4aec0108c9f008e39fc63c8c6f009201ec6278c570a92021201bcfaf006e0efc0564085808e39fc6278475193e131c09690650fe216843ea8c551cda)) (q (ReplayFast.packedGroup 6 0x4242809704f601bc8a7855f010a3e0472e8e371e96001404185b900f6176c0088a8715162a243838d1080df003c04b827b1e9600140418f8100de027c67780870aee000410c82fa813f003c0008f811e960014041806f0022025c13d84850b8a1134686858100f615f44ac80770006027c01280be80ef01a424980c88023003c00885811a1901be04b855b000201bc04b8f811c6e09ec24285c5089a01dc8d3406f801e3d2c002808319da000404b855f234e208c7c08f4b000a020c037827b090a1714226856d1a1e3414263924d0fbe3ba472482c900ee20f44d7406f8002003c04b827b090a17147c0844d1e96001404180e500de022c77d8e8922ba0452064ca91152e136426b89f90b1e2a8204bce7f019901a650b867b0b1e01a404b80c9151d016600080590b8902f62288001229e3e043438485093202f427f825a819b3d2c0028cd10107020c066800104f612142e2805b1f0209142ad91c5089a00e403b806f0d2e38dc33d873f1f2e3cd4289407780ee27444e584e113a901be000800f04f612142e28f81019e038c4bc808b1d363a24037893681c70004007827b090a17147c0844d01ca022c74d8e8904860d7450880fb0236124c16689d2819f000413d84850b8a3e04067844d01c603964be897b09aa136426b897f125a26142af8a9881c7003c0458fbd1d363a2409940cf801e25e47de898c819b020c03f8f81019e16047cb80cc819f36dc06780831ee61ddc7758f971c95033e00080cf1f0215ec2c1804101063dcc3b987dd0ef620442318bcf179649346d9834d200a198c27a816d0b3e153c30440cf9f0215b404180291b71020e04180cb000212147c082b90f72033a041c00f1b42020c043c001001e021c4ac8dfa810f0004007827b090a17140438df50002003c242827b010a37fc2ad84a0810f003c6fe4083801e37f4000800f0b72008c7c0856d0b42471404182ff0c3637a420185c910261df404381351ad9034e0078df4819f09ec4118085019d03463dc80cfa0da0002066c00f1b4233447258463209d032e0078da08193136454a40c18ab6153c6d940bf80021214687861f0c4234346888f4712b2341480b8cd0816b003c5ff40b384ca25c2056c00f1f2e37ea04dc0011da6061491e409789c61374546401d801e0072045c00100ae084c71c406993e601a44fb408580020e6c10e80a880f3250449e84db1275015682d8000808b00047458e38806b003c6ce8463199900864cd8f7a801f00041f6800e802f140c0d78a10801f000415e8021039612140dc80b5018209ec01a800f0222011400b80bf2071005e000800f00f2005c94e8005182e308434a8baa808b0004010855b1d2611bc04540218002008415e80cb090a06e400b929d054a393404580a90016015402285c5015642ac0c6833707fe295c12080ad21b2021461b8450808b026c010c001204a030400780970002003c00b929d000a00846ab80b30295008600084851ffe0004060929d00420514000800f253a0014011807f1c5210ac0224021819a03242a18547004236ba066c001001e01e494e86950009030606080cd04f63892066c001253a00140078023019a1ddc77587bd1b6d033600080cd253a00140078023240e36da060c0351c5e0004007929d000a480c6db8001253a001406684eb04ae030471840cd802e3622064c001253a428c00240bf8ab605448a3400f8002003c06080bf23ce00d413d8017253a0014687822119850306000855f02bd02d600084850cb902b60008485002e02b2007d1e7016a003c7ae8d04816b000400782a5000214742428017253a38e40548055024a063417982f104ee3a52007c0010c6618ec242800f0aa6479c05a40bfa3ce344205acd051a1e060c688400f801e02ce0008153105d02b671c82f30152015409240ab865242d2046c7030d7a0f42042c4bd0b09014e494893d034224d2022c0ad1b69005e00090250002014c00b84850c663c6c00a80aa802f01140a48d1100020bfc6dd800100a638a494e8016808b023402280848113389c68792031b710216000808d05fe186c04480530e020214059919b1c5e08d471240b3800212140a4861b00a64a7405980b51a1e1bbc2e2845d0d2102d62a28097046a3872059c14900a60cd2056cccf012e36a2051cdad1c2a480c67f40a19cba0002046c001090a402404680a10146047c00082a514ad028e0008e5d090a006c042929d068a0e7411180010b123f32050c001090a3934000848503724a7405092ad0bf2006a04cd1a700010236000929d011a39742268f80811b09e40004089800212141558181015102161f6800080f7160411f4077892601dc8f184d5139d01de26b84db139901a626a89f480b306142684053800212247fd4051a33a0002024c001091219e4016882f0002111407b402d801239fc0168f5d007206fa016c001088a01241bc8489005a092405340498002153c5c1914e805b000422283790b6a012424484ed0a9e3c7c02881cd007a011c0948207009e015c02a802c80a3000422283790b6a01242cf827b099601440ba812f1eba186c029801d960a0072029c445099636dc2e488130efa44f4668405180722f540d88bd10112187c5694047839a00f45c0804680930bf474690ba808f0ac40ba40378e0a09ec21e84cb08e22acc564854d0ffa) (ReplayFast.packedGroup 6 0x2e205ac02b013e118c05e40978e7e3b92036c06d023901ae0a280f2808301d4037813325620292017c145008100ae2ad813d0c3602ec027806f014a025c033802f00f600c40a88f6903923ad4002808b00ea04cc1ae811f04f630d45b780b522da00ac13684b10242031c61e402f805e3c92033c06f0176013c099808f0ab60a5405f814d02de287c035808b04f604f404680a500ea05440e4815f06ba0ea407c8149185204942a28066817f02ec018807b000900ee037803b0412067a05ed165013f02ec66840758072026401c813d0cb61934196832306620c0c180806f0a9e156437f8ec901e6027c02780bd05b2056c01984f320ba4264007850f01ce01d204fc039027a1564196854f06460cc4079864d1d920c04183806f017e2f64039850f0a16027a05fc003007204f42ac832d0a9e196c37f80bf004e0c8c079864d1d920e2c80b8e28817f0c8c19885bf065a03cc3268ec9028600e45e38c2301fa10445028a010e1e280a05ec04f005e0b6204fc0d701b616fc018405780ae03ec04f408d8c16023203ec07d000902ee00181ef02dd016e1ae805a816736b430f8dae816305c40078603022902be0378394815b1b6c7bb409d870207e48ff40198032020e417800303dd00662768083009e023c2a7812902660144018809d010e02ec00c82c2813b3d74047816d007213b42a78051009e020c09980a5025200c4002808b1fba048c128817506ca007c06180d881270d7c2df408f80de013c053405b80b60342044c05b019d015602d80cc800b01540024087820e001203ec237000901ae035800480f7040c002402f805e0012018c031000900ce0198004809f013c002407788ce027203ac3d702a901ce382807c802f141c00b407181660032012c0b1004901b6233817280d3020c03a40659c0a0042003c5d7000d017e037806480bb148c086405980de3f2202ac04f00d901460418f1e809b03dc7c7404381ca49a2020c35d01e500fe0168010807701bc0bb85b70d7e05c2012c013015e056a006c00d1cfe021a006c00d02de004402d92fe801b004402580cb004a00340088027202e1ef40c48112804b032c037839500a200440138025202e04147fc80c8804b051c0288011004e405c3de81050ed63efc3ea91770ce6059a008c00301d1003e2d68170800f159417e40039e9600140088003000e003c080904701a5003e747800e800f001c001805d010d003e0038087000700ec7a58005001e3e5c0668011000e010401f800319ea009487b826300be02fc4108d0480830e0c7a58005001e3e5c0668011032a01bc02080eb101e04244bb836706b210444c2831d12e501060088f4b000a003c0668f9721fd00ee0ac8f4b001e03340028f97002201bc0208977081600ea020c195028a04dc87f403b9e96003c06680051f2e3e04902805500761134037859d00b238340388141092601a201fc195029e03d44bb403b807602f2007cf810b0215ec2c1804100223d2c002800700de39fc25f8b6d1a1a2dbc1888fc519ea0a14205826b007e341485990bb001e208414588091a1e07943ee8042807f03f492685470b561f8c661879f237249c2007c4bf1cfe001c7c0856d216642ec41086c71a1e187c2e7400780223d2c0028f810046001c0078f970b021ef43b58fbf1ee6013403d400f8286001c0088f4b000a01cc01f800f015a3fe4001407380223d2c002920300e5003e7c08581028600447a58005004601bc188800f022101ce03786530d32037c07f400fa152059a003c00f028600447a580051f0215b403780b500e604447c180070ed6000c7df831102cd01ce00780b5028600fe7c0858100de05e4039400f80223d2c002802300fe06547c0806f1e0e12fc01f8f830ed63efc02691b500f6003c2be806900ee153c2ac808f0112154c8f089810be2261a03dc0111e960014706920301263892039c4bf0aee15f47e281e505cd00fe25f803f1f0205e403982f901da07c48cf407382f2055c03d80f1097e00fc7a58005038e043c097861307d201ca0bccf8100de055c142856500f612fc2ce90c7217613320abc4ed07b901ee25f8f8100de0d2c85d8168801f003c03d402d801e00b2000c157000105de10d800082e708ac000417184b600020b7c245000105b61bc800082d7097400041698b8a00020b3c00f0459058e007830e82bf003c843415b88a600020a9c3c50001053e007837e829b2564000414b83a200020a4c00f0cf9051645180008287003c5fd413f9f4e000209ed1c5000104ee007833e826f003c7a841359b2e0002075c0eb000104ce8d48000825b0ba40004129830a0002092c8150001048e0c3800082433c24000411fa072000208dcb83000104668a7800080c7018c00040a7814e000208ac00f0c79044e0078d6a80af015c0004111801e37ea086c00f1b4504160078df68203003c6b640ff801e2fda07dc2af000103de15b800081eb003c21c40f3801e10ea074c00f1bdd039e007829681cb0acc00040e3801e08f2068c00f0485033e007823a809f013c00040cd801e08fa064c00f1b8102a60548000814b0294000409f9c72000204bc1770001021e0078cec81071224000406f890a0002008c097029a000404b827b1f021214037914f0abe021400882b901a1004600780010022025c037914f0abe18f472e4011801e))) (q (q (ReplayFast.packedGroup 6 0x4934002400b800e0014007806f0106009407585bf06b20cac03a801300362e641c2825301b6002c0534013800e0014007806f002e020c012801301d616fc195807502b6002c00a901b043e0e140b840178026003c002800700de03ac2df8359064a024c03a83d507be05d495d802502b63e1c00580a92036094c00b40138026003c002800700de03ac2df8359064a024c03a81752576019c7c38025001602a480d82492596005e28282848027003c002800700de03ac2df836706b20c9473f80930002039c0418013007a3e1c012803b0152406c1248247050a141427f81ac801f005c00280fd001e39fc003800519a201d4001801f04fe00740148daf02ea01b2014ccd1001a012403680dd1b350076002800d000e0004014801d01ba3662014c005001a000c00380011b5a132c014401f801e39fc003800519a2098403a800300de000407381350026355c0ba8025007a03542589165014636bc34d8da8803b02e4004401380de13cc00d824d049204ac00980a6802f000c00281ef126d003e002800d000e0004048800f002e24bc309809f003200742ac893d0a8e04ec704401d81ea053c49a4017801e0014003800d0122000400e8613002e26244a2801f005603d44c583991b4d00ae003800300de156402c81191326046c05284e7132e025c28b851b106613cc0558a08802f0014003800d0122000400e8613002e15644c9835b0059005e0028007001a0244000801d0c26007c001806f01ea0c8440f898b010a265c4cc87131b62139405a400f800a0244007801700560c4c017897101160c5c044402f862e00147cb800c805700140038091001e00740068017005e00ac0eb822700aa01c2017c55900b21b844c983df1d6a00b62738996805702440078017128a007c4c48383068e0c2c3db87970272042c01583df0dce00b4764899709ce264c0da8508805b01bc003802d12e20d944cb84df09ce26444c9854f015604fa016c2250d420da2015c06f000e01ac1b0899709ce137c27289931322263c2a791ad027d007e07e8004801f003c4974017800e001400b801d81fa334200bc005001a001c07e8462801f015c1c18091000a00340378007001e0b2c16482bf127e24d4498801f08c6007400b806a803b003416489350596089c00e401f927e0014006822700ae0e0c0038cd1002e0dbc00ec36106aa250449980e1031d005e0018559084a1d3408c811b008201e2007c92900ae0244002800d000e24b4007826d19a2005c2ac805b00a5005e668800d00de00bc49a82cd03420312007c92900020244002800d000e017400780610ede1e7c00b8cc500c608a478b8d071a2a05840d54017800a0004006807502ea341c0b28547035602dc02c8d14801f001c000805d000a003403a806f04ca04c495d8d63062e457c0ba8024800f02ec002c031000e09ec027806f027a156c04780a50266432c046800f003a007c00281c90eaa005c05840058006001c00e8005011600ac027806f02660b641ae8c1b023d007e00e800704f6013c03780a52196156c0078a11011e04f42828511036e02c200ec07b000d003e003804f00de02942ad813d012e003c90981af0a35003e003813d0ab63ad47514007809e000401c8e7f00de01d40478057014a001c007803302da13b40288123049201cc016801f037e007200fc993003e24ba016c07302be00b2019c00f009e01bc052804300bd007e0d1898a801f013c0378133014a00e400780431f0d003e027806f014a015c03a84ed00a2021c0914007800200e404c804f02420454047806f0266029403a80031cfe2f3c007800702d200dc0ad8f8701de00fc01984cb003d00ce0198292807f013c21e81ed0066001200fc06f00ea000408a8bcf003e00de293801b07f602b200fcf87003e2c7c58d84d91439007e00f8a1309ba2c5a00fc4e309aa2862003c0010132048408a806f014a000c28e816d217600fc12482530dc2001c0238036801f2f3c03a800f070a05b2007c031007202640278045000600040378075011e015c007843d211204cc052801f04a2006c7c380ab02fe001200fc01f0632129c06180950155003e0278033039a003a033c0a702b609240b6405f80be056a01cc08f0a9e01bc01c806680e700cc03e4067809e01bc09980a502b63e1c02fc0ab067a03bc0478075009e00c409681630009010e047806f0073006c1298b98801f009400f40018006000401c81ef00de20bc0b489bf0c6a046403385ad001e006c27f8503137a010c194815b0026002c80d40438d52135c4e3403980ce01cc143814b0726010c08b86790b5a013c000803900de05c4052815b09e213bc0558f87067a472c02f4073809e19e4057806f00ae029409985a301563e1c02fc0e3005b00c400240018d5a19e403b807300be053c0ca80f500de00b435480011c5205a426389ae80ef01cc0ca83290142000c037811b015e056a039c02d00e6026c037813d1eba017c04280f50a7a38a2039c0bd0132147405f400180de01cc1f880010df2169c08e8077041502fe09e855901ea01bc01685ad24ce006c03983f1080e054c00040bd8132156409e8dba813707a4016c0990a02003a004c0c1017a05b427680511eba0024016806900be05ac04d8198817b00ac6d940b98056049c3bd881108c6187c8d886c70b424594258877325a2) (ReplayFast.packedGroup 2 0x15a2004c15d0015001e00581470012000c0038e7f006a001466880011b5a003479187771dd61dcc3ee81e30016012c9268e4b20be36a41128d9502da13b42a7806902ba167c04e800f009a02ca007c03d000a3c8c3bd88110b923c442b686c7004100260038005004e002c0978e7f19a2020400487730fba)) (q (ReplayFast.packedGroup 1 0x64682400180160574003800500020044005812f000639fc00c8cf319f6102c7aa92c10f3500060038005001604bc001800100fe008c00480652152) (ReplayFast.packedGroup 0 0x1c002800b025e000473f80270f7a405c3b58fbf227a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27676 : (runProg 6 (evenMask 217) (s27676,get4 s27676 0) p27676).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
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
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1081 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1086 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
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
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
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
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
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
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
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
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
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
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [6] [24, 58] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [24, 58] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [24, 58] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6149 := (m.poolC false [6, 46] [24] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 63] [24] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6239 := (m.poolC false [12, 17] [58] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [58] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6479 := (m.poolC false [23, 51] [58] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6517 := (m.poolC false [29, 51] [24] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 51] [58] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6677 := (m.poolC false [46, 53] [24] 0 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6691 := (m.poolC false [51, 53] [58] 0 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6695 := (m.poolC false [51, 54] [58] 0 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6697 := (m.poolC false [51, 63] [24] 0 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6699 := (m.poolC false [51, 63] [58] 0 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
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
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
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
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h35 h36 h38 h44 h52 h72 h74 h85 h99 h102 h104 h108 h110 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u33 := (R u37 (R u35 (R u1 Z1672 1) 35) 37)
  have good : Claims4 f s27676 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3780,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z931,Z5008,Z931,Z931⟩,⟨(R u91 Z1592 91),Z6482,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2834,Z7685,Z2834,Z2834⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z4184,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u85 Z1127 85),Z5361,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u104 (R u101 Z1986 101) 104),Z6795,(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u74 Z593 74),Z4636,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5748,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u110 Z2358 110),Z6999,(R u110 Z2358 110),(R u110 Z2358 110)⟩,Z3262⟩,⟨⟨Z764,(R (R Z4794 u8 8) u72 72),Z764,Z764⟩,⟨Z1496,Z6121,Z1496,Z1496⟩,⟨Z2586,(R (R Z7388 u52 52) u116 116),Z2586,Z2586⟩,Z3384⟩⟩,⟨⟨⟨Z35,Z3835,Z35,Z35⟩,⟨(R u91 Z982 91),Z5065,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1643,Z6564,Z1643,Z1643⟩,⟨Z2868,Z7766,Z2868,Z2868⟩⟩,⟨⟨Z343,Z4328,Z343,Z343⟩,⟨(R u85 Z1175 85),Z5412,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u57 Z2074 57),Z6845,(R u57 Z2074 57),(R u57 Z2074 57)⟩,(R (R Z3099 u108 108) u116 116)⟩,⟨⟨Z656,Z4720,Z656,Z656⟩,⟨(R u27 Z1377 27),Z5820,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2389,Z7066,Z2389,Z2389⟩,Z3278⟩,⟨⟨Z793,(R (R Z4827 u8 8) u72 72),Z793,Z793⟩,⟨Z1516,Z6239,Z1516,Z1516⟩,⟨(R u37 Z2703 37),(R (R Z7430 u52 52) u116 116),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z3976 u8 8) u72 72),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1039 u116 116),Z5132,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z6698 u52 52) u116 116),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R u57 Z2923 57)⟩,⟨⟨(R u74 Z491 74),Z4464,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨Z1205,Z5473,Z1205,Z1205⟩,⟨(R u110 (R u74 Z2162 74) 110),Z6927,(R u110 (R u74 Z2162 74) 110),(R u110 (R u74 Z2162 74) 110)⟩,(R u121 Z3144 121)⟩,⟨⟨(R u110 Z701 110),(R (R Z4748 u8 8) u72 72),(R u110 Z701 110),(R u110 Z701 110)⟩,⟨Z1394,Z5956,Z1394,Z1394⟩,⟨Z2434,(R (R Z7163 u52 52) u116 116),Z2434,Z2434⟩,Z3302⟩,⟨⟨(R Z824 u72 72),(R (R (R Z4861 u8 8) u36 36) u72 72),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1536,Z6304,Z1536,Z1536⟩,⟨Z2766,Z7507,Z2766,Z2766⟩,Z3589⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),(R (R Z4044 u8 8) u72 72),(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨Z1095,Z5188,Z1095,Z1095⟩,⟨(R u37 Z1880 37),Z6746,(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u121 Z2944 121)⟩,⟨⟨(R u27 Z522 27),Z4544,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1234,Z5521,Z1234,Z1234⟩,⟨(R u44 Z2235 44),Z6956,(R u44 Z2235 44),(R u44 Z2235 44)⟩,(R u110 Z3200 110)⟩,⟨⟨Z724,(R (R (R Z4774 u8 8) u36 36) u72 72),Z724,Z724⟩,⟨(R u91 Z1427 91),Z6042,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u57 Z2490 57),(R (R Z7316 u52 52) u116 116),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3322⟩,⟨⟨Z898,(R (R Z4888 u8 8) u72 72),Z898,Z898⟩,⟨Z1553,Z6362,Z1553,Z1553⟩,⟨Z2797,(R (R Z7563 u52 52) u116 116),Z2797,Z2797⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3810,(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨Z935,(R Z5014 u36 36),Z935,Z935⟩,⟨Z1606,(R (R Z6517 u52 52) u116 116),Z1606,Z1606⟩,⟨Z2840,(R (R Z7723 u52 52) u116 116),Z2840,Z2840⟩⟩,⟨⟨Z290,Z4252,Z290,Z290⟩,⟨(R u85 Z1131 85),(R Z5380 u36 36),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u101 Z1999 101),Z6803,(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u121 Z2981 121)⟩,⟨⟨(R Z616 u108 108),Z4664,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1307,(R Z5761 u36 36),Z1307,Z1307⟩,⟨(R u110 Z2365 110),Z7029,(R u110 Z2365 110),(R u110 Z2365 110)⟩,Z3266⟩,⟨⟨Z771,(R (R Z4800 u8 8) u72 72),Z771,Z771⟩,⟨Z1503,Z6150,Z1503,Z1503⟩,⟨(R Z2590 u116 116),(R (R Z7392 u52 52) u116 116),(R Z2590 u116 116),(R Z2590 u116 116)⟩,Z3390⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3859,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1011 u52 52),Z5082,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1648,(R (R Z6676 u52 52) u116 116),Z1648,Z1648⟩,⟨Z2887,(R (R Z7845 u52 52) u116 116),Z2887,Z2887⟩⟩,⟨⟨(R (R Z350 u69 69) u72 72),Z4380,(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,⟨Z1180,Z5436,Z1180,Z1180⟩,⟨(R u121 Z2102 121),Z6875,(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R (R Z3103 u108 108) u116 116)⟩,⟨⟨(R Z668 u69 69),(R (R Z4733 u8 8) u72 72),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1381 91),Z5848,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2403,(R (R Z7078 u52 52) u116 116),Z2403,Z2403⟩,Z3282⟩,⟨⟨(R Z801 u8 8),(R (R Z4847 u8 8) u72 72),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1521,Z6250,Z1521,Z1521⟩,⟨(R u101 Z2732 101),Z7448,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z3996 u8 8) u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u85 Z1072 85),(R Z5155 u36 36),(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R (R (R Z1735 u33 33) u36 36) u38 38),Z6717,(R (R (R Z1735 u33 33) u36 36) u38 38),(R (R (R Z1735 u33 33) u36 36) u38 38)⟩,(R u121 Z2932 121)⟩,⟨⟨(R u74 Z497 74),Z4480,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1212,Z5488,Z1212,Z1212⟩,⟨(R u35 Z2181 35),Z6931,(R u35 Z2181 35),(R u35 Z2181 35)⟩,Z3160⟩,⟨⟨(R u110 Z706 110),(R (R Z4757 u8 8) u72 72),(R u110 Z706 110),(R u110 Z706 110)⟩,⟨(R u27 Z1398 27),Z5988,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2445,(R (R Z7167 u52 52) u116 116),Z2445,Z2445⟩,Z3306⟩,⟨⟨(R Z829 u72 72),(R (R (R Z4867 u8 8) u36 36) u72 72),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1540,(R (R Z6333 u52 52) u116 116),Z1540,Z1540⟩,⟨(R Z2776 u38 38),Z7512,(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3603⟩⟩,⟨⟨⟨Z181,Z4088,Z181,Z181⟩,⟨Z1109,Z5207,Z1109,Z1109⟩,⟨(R u101 Z1896 101),Z6768,(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u57 Z2948 57)⟩,⟨⟨(R u91 Z544 91),(R Z4560 u36 36),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1242,Z5606,Z1242,Z1242⟩,⟨Z2276,Z6972,Z2276,Z2276⟩,(R u110 Z3204 110)⟩,⟨⟨Z737,(R (R Z4780 u8 8) u72 72),Z737,Z737⟩,⟨Z1446,Z6056,Z1446,Z1446⟩,⟨(R u121 Z2529 121),Z7333,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3351⟩,⟨⟨Z908,(R (R Z4899 u8 8) u72 72),Z908,Z908⟩,⟨(R u27 Z1560 27),(R (R Z6387 u52 52) u116 116),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2804 u102 102),(R (R Z7639 u52 52) u116 116),(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3816,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u91 Z964 91),Z5022,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1626,Z6525,Z1626,Z1626⟩,⟨Z2854,(R (R Z7729 u52 52) u116 116),Z2854,Z2854⟩⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),Z4288,(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨Z1136,Z5386,Z1136,Z1136⟩,⟨(R u104 Z2045 104),Z6824,(R u104 Z2045 104),(R u104 Z2045 104)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z622,Z4684,Z622,Z622⟩,⟨Z1344,(R Z5771 u36 36),Z1344,Z1344⟩,⟨(R u110 Z2374 110),(R (R Z7033 u52 52) u116 116),(R u110 Z2374 110),(R u110 Z2374 110)⟩,Z3270⟩,⟨⟨Z775,(R (R Z4805 u8 8) u72 72),Z775,Z775⟩,⟨Z1507,(R (R Z6156 u52 52) u116 116),Z1507,Z1507⟩,⟨Z2594,Z7396,Z2594,Z2594⟩,Z3445⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3868,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1021,Z5093,Z1021,Z1021⟩,⟨Z1652,(R (R Z6690 u52 52) u116 116),Z1652,Z1652⟩,⟨Z2894,(R (R Z7850 u52 52) u116 116),Z2894,Z2894⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4420,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u85 Z1187 85),Z5443,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨Z2117,(R (R Z6880 u52 52) u116 116),Z2117,Z2117⟩,(R u57 Z3117 57)⟩,⟨⟨Z673,(R (R Z4737 u8 8) u72 72),Z673,Z673⟩,⟨(R u91 Z1385 91),Z5869,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2415,(R (R Z7091 u52 52) u116 116),Z2415,Z2415⟩,Z3291⟩,⟨⟨Z806,(R (R Z4852 u8 8) u72 72),Z806,Z806⟩,⟨Z1526,(R (R Z6280 u52 52) u116 116),Z1526,Z1526⟩,⟨(R u101 Z2740 101),Z7452,(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z4012 u8 8) u36 36) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u85 Z1081 85),Z5171,(R u85 Z1081 85),(R u85 Z1081 85)⟩,⟨(R Z1760 u102 102),(R (R Z6727 u52 52) u116 116),(R Z1760 u102 102),(R Z1760 u102 102)⟩,(R u121 Z2936 121)⟩,⟨⟨(R u74 Z504 74),Z4512,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R Z1222 u8 8),Z5494,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R (R Z2220 u99 99) u108 108),(R (R Z6942 u52 52) u116 116),(R (R Z2220 u99 99) u108 108),(R (R Z2220 u99 99) u108 108)⟩,(R u110 Z3187 110)⟩,⟨⟨(R u110 (R u74 Z710 74) 110),(R (R Z4761 u8 8) u72 72),(R u110 (R u74 Z710 74) 110),(R u110 (R u74 Z710 74) 110)⟩,⟨(R u27 Z1402 27),Z6018,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u110 Z2464 110),Z7171,(R u110 Z2464 110),(R u110 Z2464 110)⟩,Z3310⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R (R Z4876 u8 8) u72 72),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1545,Z6338,Z1545,Z1545⟩,⟨Z2780,(R (R Z7527 u52 52) u116 116),Z2780,Z2780⟩,Z3616⟩⟩,⟨⟨⟨(R Z190 u72 72),Z4112,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1113,Z5216,Z1113,Z1113⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u102 102),Z6776,(R (R u101 (R Z1904 u69 69) 101) u102 102),(R (R u101 (R Z1904 u69 69) 101) u102 102)⟩,(R u57 Z2952 57)⟩,⟨⟨(R u91 Z554 91),(R Z4580 u36 36),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R Z1251 u72 72),(R Z5709 u36 36),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u110 (R u101 Z2310 101) 110),Z6980,(R u110 (R u101 Z2310 101) 110),(R u110 (R u101 Z2310 101) 110)⟩,Z3233⟩,⟨⟨Z752,(R (R Z4784 u8 8) u72 72),Z752,Z752⟩,⟨(R Z1473 u21 21),Z6090,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨(R Z2562 u52 52),Z7343,(R Z2562 u52 52),(R Z2562 u52 52)⟩,Z3359⟩,⟨⟨Z918,(R (R Z4903 u8 8) u72 72),Z918,Z918⟩,⟨(R u27 Z1570 27),Z6449,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2811,Z7649,Z2811,Z2811⟩,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3824,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z973 91),Z5030,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1636,(R (R Z6554 u52 52) u116 116),Z1636,Z1636⟩,⟨Z2858,Z7762,Z2858,Z2858⟩⟩,⟨⟨(R Z322 u8 8),Z4304,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1148,Z5394,Z1148,Z1148⟩,⟨(R u104 (R (R Z2060 u72 72) u102 102) 104),(R (R Z6835 u52 52) u116 116),(R u104 (R (R Z2060 u72 72) u102 102) 104),(R u104 (R (R Z2060 u72 72) u102 102) 104)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z642,Z4700,Z642,Z642⟩,⟨Z1351,Z5793,Z1351,Z1351⟩,⟨(R u110 (R Z2380 u102 102) 110),Z7058,(R u110 (R Z2380 u102 102) 110),(R u110 (R Z2380 u102 102) 110)⟩,Z3274⟩,⟨⟨Z780,(R (R Z4812 u8 8) u72 72),Z780,Z780⟩,⟨Z1512,Z6233,Z1512,Z1512⟩,⟨(R (R Z2644 u99 99) u116 116),Z7408,(R (R Z2644 u99 99) u116 116),(R (R Z2644 u99 99) u116 116)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3881,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1032,Z5101,Z1032,Z1032⟩,⟨Z1656,(R (R Z6694 u52 52) u116 116),Z1656,Z1656⟩,(R u104 Z2901 104)⟩,⟨⟨(R u65 Z450 65),Z4444,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1193,Z5460,Z1193,Z1193⟩,⟨(R u110 (R u74 Z2150 74) 110),(R (R Z6897 u52 52) u116 116),(R u110 (R u74 Z2150 74) 110),(R u110 (R u74 Z2150 74) 110)⟩,(R u121 Z3137 121)⟩,⟨⟨(R (R Z694 u10 10) u46 46),(R (R Z4742 u8 8) u72 72),(R (R Z694 u10 10) u46 46),(R (R Z694 u10 10) u46 46)⟩,⟨(R u91 Z1390 91),Z5890,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2430,Z7132,Z2430,Z2430⟩,Z3295⟩,⟨⟨Z815,(R (R Z4857 u8 8) u72 72),Z815,Z815⟩,⟨Z1531,Z6292,Z1531,Z1531⟩,⟨Z2753,(R (R Z7484 u52 52) u116 116),Z2753,Z2753⟩,Z3570⟩⟩,⟨⟨⟨(R Z139 u99 99),(R (R Z4028 u8 8) u72 72),(R Z139 u99 99),(R Z139 u99 99)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z5177,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R (R u35 (R Z1788 u33 33) 35) u36 36),Z6736,(R (R u35 (R Z1788 u33 33) 35) u36 36),(R (R u35 (R Z1788 u33 33) 35) u36 36)⟩,(R u121 Z2940 121)⟩,⟨⟨(R u74 Z509 74),Z4528,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨Z1228,Z5503,Z1228,Z1228⟩,⟨(R u44 Z2227 44),Z6948,(R u44 Z2227 44),(R u44 Z2227 44)⟩,Z3195⟩,⟨⟨(R u74 Z714 74),(R (R Z4766 u8 8) u72 72),(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u91 Z1423 91),Z6026,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u110 (R u104 Z2475 104) 110),Z7308,(R u110 (R u104 Z2475 104) 110),(R u110 (R u104 Z2475 104) 110)⟩,Z3315⟩,⟨⟨Z884,(R (R Z4883 u8 8) u72 72),Z884,Z884⟩,⟨Z1549,Z6346,Z1549,Z1549⟩,⟨Z2788,Z7558,Z2788,Z2788⟩,Z3639⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z4160,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u85 Z1123 85),Z5324,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R u37 (R u35 Z1971 35) 37),(R (R Z6789 u52 52) u116 116),(R u37 (R u35 Z1971 35) 37),(R u37 (R u35 Z1971 35) 37)⟩,(R u121 Z2973 121)⟩,⟨⟨Z560,Z4596,Z560,Z560⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5736,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u101 Z2317 101),Z6990,(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3252⟩,⟨⟨Z757,(R (R (R Z4789 u8 8) u36 36) u72 72),Z757,Z757⟩,⟨(R u85 Z1482 85),Z6109,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2574,(R (R Z7358 u52 52) u116 116),Z2574,Z2574⟩,Z3376⟩,⟨⟨Z925,Z4948,Z925,Z925⟩,⟨(R u91 Z1585 91),(R (R Z6477 u52 52) u116 116),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2827,Z7680,Z2827,Z2827⟩,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3783,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z932,Z5009,Z932,Z932⟩,⟨(R u91 Z1596 91),Z6484,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2836,(R (R Z7693 u52 52) u116 116),Z2836,Z2836⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z4212,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u85 Z1128 85),Z5366,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u104 (R u101 Z1987 101) 104),Z6796,(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,(R u121 Z2978 121)⟩,⟨⟨(R u74 Z602 74),Z4640,(R u74 Z602 74),(R u74 Z602 74)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5749,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u110 Z2359 110),Z7000,(R u110 Z2359 110),(R u110 Z2359 110)⟩,Z3263⟩,⟨⟨Z765,(R (R Z4795 u8 8) u72 72),Z765,Z765⟩,⟨Z1500,Z6125,Z1500,Z1500⟩,⟨Z2587,Z7389,Z2587,Z2587⟩,Z3385⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3839,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z985,Z5066,Z985,Z985⟩,⟨Z1644,Z6566,Z1644,Z1644⟩,⟨Z2874,Z7768,Z2874,Z2874⟩⟩,⟨⟨(R (R Z347 u69 69) u72 72),Z4348,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨(R u85 Z1176 85),Z5425,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u121 Z2093 121),Z6846,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R Z3100 u116 116)⟩,⟨⟨Z660,Z4724,Z660,Z660⟩,⟨(R u91 Z1378 91),Z5822,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2392,Z7067,Z2392,Z2392⟩,Z3279⟩,⟨⟨Z796,(R (R (R Z4828 u8 8) u36 36) u72 72),Z796,Z796⟩,⟨Z1518,Z6245,Z1518,Z1518⟩,⟨(R u37 Z2712 37),Z7431,(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3495⟩⟩,⟨⟨⟨Z88,(R (R Z3980 u8 8) u72 72),Z88,Z88⟩,⟨(R Z1040 u116 116),Z5134,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z6699 u52 52) u116 116),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R u57 Z2929 57)⟩,⟨⟨(R u74 Z492 74),Z4468,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨Z1206,Z5478,Z1206,Z1206⟩,⟨(R u74 Z2163 74),(R (R Z6928 u52 52) u116 116),(R u74 Z2163 74),(R u74 Z2163 74)⟩,(R u121 Z3150 121)⟩,⟨⟨(R u74 Z702 74),(R (R Z4751 u8 8) u72 72),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u27 Z1395 27),Z5957,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2435,Z7164,Z2435,Z2435⟩,Z3303⟩,⟨⟨(R Z825 u72 72),(R (R (R Z4862 u8 8) u36 36) u72 72),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1537,Z6305,Z1537,Z1537⟩,⟨Z2768,(R (R Z7508 u52 52) u116 116),Z2768,Z2768⟩,Z3593⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R (R Z4048 u8 8) u72 72),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1106,Z5189,Z1106,Z1106⟩,⟨(R (R u37 (R Z1888 u33 33) 37) u38 38),Z6747,(R (R u37 (R Z1888 u33 33) 37) u38 38),(R (R u37 (R Z1888 u33 33) 37) u38 38)⟩,(R u121 Z2945 121)⟩,⟨⟨(R u27 Z524 27),Z4548,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨Z1236,Z5540,Z1236,Z1236⟩,⟨(R u44 Z2236 44),Z6957,(R u44 Z2236 44),(R u44 Z2236 44)⟩,(R u110 Z3201 110)⟩,⟨⟨Z726,(R (R Z4776 u8 8) u72 72),Z726,Z726⟩,⟨(R u91 Z1428 91),Z6046,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u121 Z2516 121),Z7317,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3327⟩,⟨⟨Z901,(R (R Z4890 u8 8) u72 72),Z901,Z901⟩,⟨(R u27 Z1554 27),Z6381,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2800 u102 102),Z7564,(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3811,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u27 Z941 27),(R Z5017 u36 36),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1620,(R (R Z6518 u52 52) u116 116),Z1620,Z1620⟩,⟨Z2841,Z7725,Z2841,Z2841⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z4264,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1132,(R Z5381 u36 36),Z1132,Z1132⟩,⟨(R u101 Z2000 101),Z6804,(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u121 Z2982 121)⟩,⟨⟨Z618,Z4668,Z618,Z618⟩,⟨(R Z1328 u10 10),(R Z5764 u36 36),(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R u110 Z2367 110),Z7030,(R u110 Z2367 110),(R u110 Z2367 110)⟩,Z3267⟩,⟨⟨Z772,(R (R Z4802 u8 8) u72 72),Z772,Z772⟩,⟨Z1504,Z6152,Z1504,Z1504⟩,⟨(R Z2591 u116 116),(R (R Z7393 u52 52) u116 116),(R Z2591 u116 116),(R Z2591 u116 116)⟩,Z3401⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3860,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1013 u52 52),Z5086,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨Z1649,Z6677,Z1649,Z1649⟩,⟨(R u104 Z2888 104),Z7846,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R Z352 u69 69),Z4408,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1182,Z5440,Z1182,Z1182⟩,⟨(R u121 Z2106 121),Z6876,(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z3105⟩,⟨⟨(R Z669 u69 69),(R (R Z4734 u8 8) u72 72),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1382 91),Z5849,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2404,Z7079,Z2404,Z2404⟩,Z3283⟩,⟨⟨(R Z802 u8 8),(R (R (R Z4849 u8 8) u36 36) u72 72),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1522,Z6256,Z1522,Z1522⟩,⟨(R u101 Z2734 101),(R (R Z7449 u52 52) u116 116),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3546⟩⟩,⟨⟨⟨(R u35 (R u1 Z92 1) 35),(R (R Z4000 u8 8) u72 72),(R u35 (R u1 Z92 1) 35),(R u35 (R u1 Z92 1) 35)⟩,⟨(R u85 Z1073 85),Z5159,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R (R Z1737 u33 33) u38 38),Z6719,(R (R Z1737 u33 33) u38 38),(R (R Z1737 u33 33) u38 38)⟩,(R u121 Z2933 121)⟩,⟨⟨(R u74 Z499 74),Z4488,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨Z1214,Z5490,Z1214,Z1214⟩,⟨Z2209,Z6934,Z2209,Z2209⟩,Z3173⟩,⟨⟨(R u110 Z707 110),(R (R (R Z4758 u8 8) u36 36) u72 72),(R u110 Z707 110),(R u110 Z707 110)⟩,⟨(R u27 Z1399 27),Z6012,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u44 Z2454 44),(R (R Z7168 u52 52) u116 116),(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3307⟩,⟨⟨(R u65 Z859 65),(R (R Z4868 u8 8) u72 72),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1541,(R (R Z6334 u52 52) u116 116),Z1541,Z1541⟩,⟨(R Z2777 u38 38),(R (R Z7518 u52 52) u116 116),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3613⟩⟩,⟨⟨⟨Z187,Z4092,Z187,Z187⟩,⟨Z1110,Z5211,Z1110,Z1110⟩,⟨(R u101 Z1898 101),Z6769,(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u57 Z2949 57)⟩,⟨⟨(R u91 Z546 91),(R Z4568 u36 36),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1245,Z5641,Z1245,Z1245⟩,⟨(R u37 Z2291 37),Z6977,(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3206⟩,⟨⟨Z739,(R (R Z4781 u8 8) u72 72),Z739,Z739⟩,⟨Z1447,Z6058,Z1447,Z1447⟩,⟨Z2537,Z7338,Z2537,Z2537⟩,Z3352⟩,⟨⟨Z911,(R (R Z4900 u8 8) u72 72),Z911,Z911⟩,⟨(R u27 Z1564 27),(R (R Z6388 u52 52) u116 116),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2805 u102 102),Z7640,(R Z2805 u102 102),(R Z2805 u102 102)⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3817,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z967 91),Z5023,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1627,Z6528,Z1627,Z1627⟩,⟨Z2855,(R (R Z7759 u52 52) u116 116),Z2855,Z2855⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),Z4292,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨Z1139,Z5387,Z1139,Z1139⟩,⟨(R u104 Z2054 104),(R (R Z6825 u52 52) u116 116),(R u104 Z2054 104),(R u104 Z2054 104)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z637,Z4688,Z637,Z637⟩,⟨(R u74 Z1345 74),(R Z5783 u36 36),(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R u110 (R Z2376 u102 102) 110),Z7034,(R u110 (R Z2376 u102 102) 110),(R u110 (R Z2376 u102 102) 110)⟩,Z3271⟩,⟨⟨Z776,(R (R Z4806 u8 8) u72 72),Z776,Z776⟩,⟨Z1509,Z6165,Z1509,Z1509⟩,⟨(R Z2616 u52 52),Z7397,(R Z2616 u52 52),(R Z2616 u52 52)⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3873,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1026,Z5098,Z1026,Z1026⟩,⟨Z1653,(R (R Z6691 u52 52) u116 116),Z1653,Z1653⟩,⟨(R u104 Z2895 104),(R (R Z7851 u52 52) u116 116),(R u104 Z2895 104),(R u104 Z2895 104)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4428,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u85 Z1188 85),Z5448,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u44 Z2119 44),Z6881,(R u44 Z2119 44),(R u44 Z2119 44)⟩,(R u57 Z3118 57)⟩,⟨⟨Z674,(R (R Z4738 u8 8) u72 72),Z674,Z674⟩,⟨(R u91 Z1387 91),Z5870,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2418,Z7094,Z2418,Z2418⟩,Z3292⟩,⟨⟨Z809,(R (R Z4853 u8 8) u72 72),Z809,Z809⟩,⟨Z1527,Z6285,Z1527,Z1527⟩,⟨(R u101 (R u85 Z2742 85) 101),(R (R Z7479 u52 52) u116 116),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4016 u8 8) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u85 Z1083 85),Z5174,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R Z1761 u102 102),Z6728,(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R u121 Z2937 121)⟩,⟨⟨(R u74 Z506 74),(R Z4516 u36 36),(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R Z1224 u8 8),Z5495,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R (R Z2221 u99 99) u108 108),Z6943,(R (R Z2221 u99 99) u108 108),(R (R Z2221 u99 99) u108 108)⟩,(R u110 Z3192 110)⟩,⟨⟨Z711,(R (R Z4762 u8 8) u72 72),Z711,Z711⟩,⟨(R u27 Z1403 27),Z6020,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u110 Z2465 110),Z7172,(R u110 Z2465 110),(R u110 Z2465 110)⟩,Z3311⟩,⟨⟨(R u65 Z872 65),(R (R Z4879 u8 8) u72 72),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1546,Z6340,Z1546,Z1546⟩,⟨Z2781,Z7528,Z2781,Z2781⟩,Z3632⟩⟩,⟨⟨⟨Z191,Z4144,Z191,Z191⟩,⟨Z1114,(R Z5270 u36 36),Z1114,Z1114⟩,⟨Z1958,Z6777,Z1958,Z1958⟩,(R u57 Z2953 57)⟩,⟨⟨(R u91 Z555 91),(R Z4584 u36 36),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R Z1252 u72 72),Z5731,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u110 (R u101 Z2311 101) 110),Z6982,(R u110 (R u101 Z2311 101) 110),(R u110 (R u101 Z2311 101) 110)⟩,Z3234⟩,⟨⟨Z753,(R (R Z4786 u8 8) u72 72),Z753,Z753⟩,⟨(R u85 Z1475 85),Z6098,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R Z2563 u52 52),(R (R Z7349 u52 52) u116 116),(R Z2563 u52 52),(R Z2563 u52 52)⟩,Z3372⟩,⟨⟨Z920,Z4943,Z920,Z920⟩,⟨(R u27 Z1571 27),Z6456,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2813,Z7650,Z2813,Z2813⟩,Z3753⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3829,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z977 91),Z5033,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1640,(R (R Z6556 u52 52) u116 116),Z1640,Z1640⟩,⟨Z2859,(R (R Z7763 u52 52) u116 116),Z2859,Z2859⟩⟩,⟨⟨(R Z323 u8 8),Z4308,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1154,Z5400,Z1154,Z1154⟩,⟨(R u104 (R (R Z2061 u72 72) u102 102) 104),Z6837,(R u104 (R (R Z2061 u72 72) u102 102) 104),(R u104 (R (R Z2061 u72 72) u102 102) 104)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z643,Z4704,Z643,Z643⟩,⟨(R u74 Z1352 74),Z5796,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u110 (R Z2381 u102 102) 110),Z7063,(R u110 (R Z2381 u102 102) 110),(R u110 (R Z2381 u102 102) 110)⟩,Z3275⟩,⟨⟨Z783,(R (R Z4813 u8 8) u72 72),Z783,Z783⟩,⟨Z1513,Z6234,Z1513,Z1513⟩,⟨(R (R Z2645 u99 99) u116 116),Z7409,(R (R Z2645 u99 99) u116 116),(R (R Z2645 u99 99) u116 116)⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3883,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1036,Z5103,Z1036,Z1036⟩,⟨Z1657,(R (R Z6695 u52 52) u116 116),Z1657,Z1657⟩,(R u104 Z2905 104)⟩,⟨⟨(R u74 Z486 74),Z4448,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨Z1199,Z5462,Z1199,Z1199⟩,⟨(R u74 Z2152 74),Z6900,(R u74 Z2152 74),(R u74 Z2152 74)⟩,(R u121 Z3138 121)⟩,⟨⟨(R u74 Z698 74),(R (R Z4743 u8 8) u72 72),(R u74 Z698 74),(R u74 Z698 74)⟩,⟨(R u91 Z1391 91),Z5894,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2431,(R (R Z7133 u52 52) u116 116),Z2431,Z2431⟩,Z3299⟩,⟨⟨Z816,(R (R Z4858 u8 8) u72 72),Z816,Z816⟩,⟨Z1533,Z6293,Z1533,Z1533⟩,⟨Z2758,(R (R Z7485 u52 52) u116 116),Z2758,Z2758⟩,Z3572⟩⟩,⟨⟨⟨Z141,(R (R Z4032 u8 8) u72 72),Z141,Z141⟩,⟨(R u85 (R Z1092 u69 69) 85),Z5180,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u104 Z1857 104),Z6743,(R u104 Z1857 104),(R u104 Z1857 104)⟩,(R u121 Z2941 121)⟩,⟨⟨(R u74 Z510 74),Z4532,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨Z1229,Z5505,Z1229,Z1229⟩,⟨(R u44 Z2229 44),Z6949,(R u44 Z2229 44),(R u44 Z2229 44)⟩,(R u110 Z3196 110)⟩,⟨⟨(R u110 (R u74 Z715 74) 110),(R (R Z4767 u8 8) u72 72),(R u110 (R u74 Z715 74) 110),(R u110 (R u74 Z715 74) 110)⟩,⟨(R u91 Z1424 91),Z6028,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u110 (R u104 Z2476 104) 110),Z7309,(R u110 (R u104 Z2476 104) 110),(R u110 (R u104 Z2476 104) 110)⟩,Z3317⟩,⟨⟨Z890,(R (R Z4885 u8 8) u72 72),Z890,Z890⟩,⟨Z1550,Z6354,Z1550,Z1550⟩,⟨Z2790,Z7559,Z2790,Z2790⟩,Z3641⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z4164,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u85 Z1124 85),Z5326,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u37 Z1972 37),Z6790,(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u121 Z2974 121)⟩,⟨⟨Z565,Z4608,Z565,Z565⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5737,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u101 Z2320 101),Z6996,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3258⟩,⟨⟨Z758,(R (R Z4790 u8 8) u72 72),Z758,Z758⟩,⟨Z1483,Z6112,Z1483,Z1483⟩,⟨Z2577,Z7359,Z2577,Z2577⟩,Z3378⟩,⟨⟨Z927,Z4957,Z927,Z927⟩,⟨(R u91 Z1586 91),(R (R Z6478 u52 52) u116 116),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2829,(R (R Z7682 u52 52) u116 116),Z2829,Z2829⟩,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3784,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z933,Z5011,Z933,Z933⟩,⟨(R u91 Z1597 91),Z6489,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2837,Z7694,Z2837,Z2837⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z4240,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u85 Z1129 85),Z5372,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u104 (R u101 Z1988 101) 104),Z6801,(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u74 Z603 74),Z4652,(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5750,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u110 Z2361 110),(R (R Z7027 u52 52) u116 116),(R u110 Z2361 110),(R u110 Z2361 110)⟩,Z3264⟩,⟨⟨Z768,(R (R Z4796 u8 8) u72 72),Z768,Z768⟩,⟨Z1501,Z6126,Z1501,Z1501⟩,⟨(R Z2588 u116 116),Z7390,(R Z2588 u116 116),(R Z2588 u116 116)⟩,Z3386⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3854,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z989,Z5067,Z989,Z989⟩,⟨Z1645,Z6568,Z1645,Z1645⟩,⟨(R (R Z2880 u40 40) u52 52),(R (R Z7843 u52 52) u116 116),(R (R Z2880 u40 40) u52 52),(R (R Z2880 u40 40) u52 52)⟩⟩,⟨⟨(R (R Z348 u69 69) u72 72),Z4360,(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,⟨(R u85 Z1177 85),Z5431,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u121 Z2096 121),Z6847,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R Z3101 u108 108)⟩,⟨⟨(R Z665 u69 69),Z4728,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1379 91),Z5834,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2398,Z7070,Z2398,Z2398⟩,Z3280⟩,⟨⟨(R Z798 u8 8),(R (R Z4836 u8 8) u72 72),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1519,Z6248,Z1519,Z1519⟩,⟨(R u37 Z2714 37),Z7434,(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3508⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z3988 u8 8) u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1041 u116 116),Z5136,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z1712,(R (R Z6700 u52 52) u116 116),Z1712,Z1712⟩,(R u121 Z2930 121)⟩,⟨⟨(R u74 Z495 74),Z4472,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨Z1208,Z5482,Z1208,Z1208⟩,⟨Z2170,Z6929,Z2170,Z2170⟩,Z3155⟩,⟨⟨(R u74 Z703 74),(R (R Z4753 u8 8) u72 72),(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u27 Z1396 27),Z5984,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u44 Z2441 44),Z7165,(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3304⟩,⟨⟨(R Z827 u72 72),(R (R (R Z4863 u8 8) u36 36) u72 72),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1538,Z6306,Z1538,Z1538⟩,⟨Z2771,Z7509,Z2771,Z2771⟩,Z3595⟩⟩,⟨⟨⟨Z175,Z4080,Z175,Z175⟩,⟨Z1107,Z5190,Z1107,Z1107⟩,⟨(R u101 Z1894 101),Z6765,(R u101 Z1894 101),(R u101 Z1894 101)⟩,Z2946⟩,⟨⟨(R u27 Z531 27),Z4552,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1238,Z5587,Z1238,Z1238⟩,⟨(R u44 Z2239 44),Z6958,(R u44 Z2239 44),(R u44 Z2239 44)⟩,Z3202⟩,⟨⟨Z728,(R (R Z4777 u8 8) u72 72),Z728,Z728⟩,⟨(R u91 Z1429 91),Z6048,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u121 Z2519 121),Z7318,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3339⟩,⟨⟨Z904,(R (R Z4891 u8 8) u72 72),Z904,Z904⟩,⟨(R u27 Z1558 27),(R (R Z6385 u52 52) u116 116),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2802 u102 102),Z7566,(R Z2802 u102 102),(R Z2802 u102 102)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3813,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u27 Z945 27),(R Z5018 u36 36),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1621,(R (R Z6519 u52 52) u116 116),Z1621,Z1621⟩,⟨Z2850,(R (R Z7727 u52 52) u116 116),Z2850,Z2850⟩⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),Z4272,(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨Z1133,Z5382,Z1133,Z1133⟩,⟨(R u104 Z2042 104),Z6805,(R u104 Z2042 104),(R u104 Z2042 104)⟩,Z2998⟩,⟨⟨Z619,Z4672,Z619,Z619⟩,⟨Z1329,(R Z5765 u36 36),Z1329,Z1329⟩,⟨(R u110 Z2368 110),(R (R Z7031 u52 52) u116 116),(R u110 Z2368 110),(R u110 Z2368 110)⟩,Z3268⟩,⟨⟨Z773,(R (R (R Z4803 u8 8) u36 36) u72 72),Z773,Z773⟩,⟨Z1505,(R (R Z6153 u52 52) u116 116),Z1505,Z1505⟩,⟨Z2592,(R (R Z7394 u52 52) u116 116),Z2592,Z2592⟩,Z3441⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3861,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1016,Z5088,Z1016,Z1016⟩,⟨Z1650,Z6678,Z1650,Z1650⟩,⟨Z2889,Z7848,Z2889,Z2889⟩⟩,⟨⟨(R Z429 u10 10),Z4412,(R Z429 u10 10),(R Z429 u10 10)⟩,⟨Z1184,Z5441,Z1184,Z1184⟩,⟨(R u121 Z2109 121),(R (R Z6878 u52 52) u116 116),(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u57 Z3106 57)⟩,⟨⟨(R Z670 u69 69),(R (R Z4735 u8 8) u72 72),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1383 91),Z5850,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2407,Z7080,Z2407,Z2407⟩,Z3284⟩,⟨⟨(R Z803 u8 8),(R (R Z4850 u8 8) u72 72),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1523,Z6273,Z1523,Z1523⟩,⟨(R u101 (R u85 Z2736 85) 101),Z7450,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩,Z3547⟩⟩,⟨⟨⟨(R u35 (R u1 Z101 1) 35),(R (R Z4004 u8 8) u72 72),(R u35 (R u1 Z101 1) 35),(R u35 (R u1 Z101 1) 35)⟩,⟨(R u85 Z1077 85),Z5163,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨Z1752,Z6720,Z1752,Z1752⟩,(R u121 Z2934 121)⟩,⟨⟨(R u74 Z500 74),Z4500,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨Z1216,Z5491,Z1216,Z1216⟩,⟨(R (R Z2217 u99 99) u108 108),Z6936,(R (R Z2217 u99 99) u108 108),(R (R Z2217 u99 99) u108 108)⟩,(R Z3181 u46 46)⟩,⟨⟨(R u74 Z708 74),(R (R Z4759 u8 8) u72 72),(R u74 Z708 74),(R u74 Z708 74)⟩,⟨(R u27 Z1400 27),(R (R Z6014 u52 52) u116 116),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R (R Z2459 u40 40) u46 46),(R (R Z7169 u52 52) u116 116),(R (R Z2459 u40 40) u46 46),(R (R Z2459 u40 40) u46 46)⟩,Z3308⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R (R Z4869 u8 8) u72 72),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1543,(R (R Z6335 u52 52) u116 116),Z1543,Z1543⟩,⟨(R Z2778 u38 38),Z7519,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3614⟩⟩,⟨⟨⟨(R Z188 u72 72),Z4096,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1111,(R Z5212 u36 36),Z1111,Z1111⟩,⟨(R u101 Z1899 101),Z6774,(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u57 Z2950 57)⟩,⟨⟨(R u91 Z548 91),(R Z4572 u36 36),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R Z1248 u72 72),Z5661,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u110 (R u101 Z2304 101) 110),(R (R Z6978 u52 52) u116 116),(R u110 (R u101 Z2304 101) 110),(R u110 (R u101 Z2304 101) 110)⟩,Z3211⟩,⟨⟨Z749,(R (R Z4782 u8 8) u72 72),Z749,Z749⟩,⟨(R Z1469 u21 21),(R (R Z6086 u52 52) u116 116),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2541,(R (R Z7339 u52 52) u116 116),Z2541,Z2541⟩,Z3353⟩,⟨⟨Z913,(R (R Z4901 u8 8) u72 72),Z913,Z913⟩,⟨(R u27 Z1565 27),Z6390,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2806,Z7647,Z2806,Z2806⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3820,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z970 91),Z5026,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1628,Z6550,Z1628,Z1628⟩,⟨Z2856,Z7760,Z2856,Z2856⟩⟩,⟨⟨Z300,Z4296,Z300,Z300⟩,⟨Z1141,Z5390,Z1141,Z1141⟩,⟨(R u104 (R Z2058 u102 102) 104),Z6826,(R u104 (R Z2058 u102 102) 104),(R u104 (R Z2058 u102 102) 104)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z639,Z4692,Z639,Z639⟩,⟨(R u74 Z1347 74),Z5789,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u110 (R Z2377 u102 102) 110),Z7035,(R u110 (R Z2377 u102 102) 110),(R u110 (R Z2377 u102 102) 110)⟩,Z3272⟩,⟨⟨Z777,(R (R Z4809 u8 8) u72 72),Z777,Z777⟩,⟨Z1510,Z6166,Z1510,Z1510⟩,⟨(R (R Z2641 u99 99) u116 116),Z7401,(R (R Z2641 u99 99) u116 116),(R (R Z2641 u99 99) u116 116)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3875,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1027,Z5099,Z1027,Z1027⟩,⟨Z1654,(R (R Z6692 u52 52) u116 116),Z1654,Z1654⟩,(R u104 Z2899 104)⟩,⟨⟨(R u65 Z443 65),(R Z4432 u36 36),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u85 Z1189 85),Z5452,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u44 Z2131 44),Z6882,(R u44 Z2131 44),(R u44 Z2131 44)⟩,(R u121 Z3132 121)⟩,⟨⟨Z679,(R (R Z4740 u8 8) u72 72),Z679,Z679⟩,⟨(R u91 Z1388 91),Z5871,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2427,(R (R Z7114 u52 52) u116 116),Z2427,Z2427⟩,Z3293⟩,⟨⟨Z810,(R (R Z4855 u8 8) u72 72),Z810,Z810⟩,⟨Z1529,Z6289,Z1529,Z1529⟩,⟨(R u101 (R u85 Z2745 85) 101),Z7480,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4020 u8 8) u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u85 Z1086 85),Z5175,(R u85 Z1086 85),(R u85 Z1086 85)⟩,⟨(R Z1763 u102 102),Z6729,(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R u121 Z2938 121)⟩,⟨⟨(R u74 Z507 74),Z4520,(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R Z1225 u8 8),Z5496,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u44 Z2224 44),Z6945,(R u44 Z2224 44),(R u44 Z2224 44)⟩,Z3193⟩,⟨⟨(R u110 Z712 110),(R (R Z4764 u8 8) u72 72),(R u110 Z712 110),(R u110 Z712 110)⟩,⟨(R u91 Z1421 91),Z6022,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u104 Z2469 104),Z7297,(R u104 Z2469 104),(R u104 Z2469 104)⟩,Z3313⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R (R Z4880 u8 8) u72 72),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1547,Z6342,Z1547,Z1547⟩,⟨Z2783,Z7529,Z2783,Z2783⟩,Z3633⟩⟩,⟨⟨⟨(R Z192 u72 72),Z4148,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1115,Z5320,Z1115,Z1115⟩,⟨(R u37 (R u35 Z1969 35) 37),Z6779,(R u37 (R u35 Z1969 35) 37),(R u37 (R u35 Z1969 35) 37)⟩,(R u57 Z2954 57)⟩,⟨⟨(R u91 Z557 91),(R Z4588 u36 36),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1253 u72 72),Z5734,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u101 Z2313 101),(R (R Z6988 u52 52) u116 116),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3245⟩,⟨⟨Z754,(R (R Z4787 u8 8) u72 72),Z754,Z754⟩,⟨Z1476,Z6100,Z1476,Z1476⟩,⟨(R Z2565 u52 52),Z7351,(R Z2565 u52 52),(R Z2565 u52 52)⟩,Z3373⟩,⟨⟨Z922,Z4944,Z922,Z922⟩,⟨(R u91 Z1580 91),Z6473,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2815,(R (R Z7678 u52 52) u116 116),Z2815,Z2815⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3830,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u91 Z979 91),Z5036,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1641,Z6558,Z1641,Z1641⟩,⟨Z2861,(R (R Z7764 u52 52) u116 116),Z2861,Z2861⟩⟩,⟨⟨(R Z324 u8 8),Z4312,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1158,Z5401,Z1158,Z1158⟩,⟨(R u104 (R (R Z2063 u72 72) u102 102) 104),Z6843,(R u104 (R (R Z2063 u72 72) u102 102) 104),(R u104 (R (R Z2063 u72 72) u102 102) 104)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z644,Z4712,Z644,Z644⟩,⟨(R u74 Z1353 74),Z5799,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2382,(R (R Z7064 u52 52) u116 116),Z2382,Z2382⟩,Z3276⟩,⟨⟨Z784,(R (R Z4814 u8 8) u72 72),Z784,Z784⟩,⟨Z1514,Z6237,Z1514,Z1514⟩,⟨(R Z2646 u99 99),Z7424,(R Z2646 u99 99),(R Z2646 u99 99)⟩,Z3470⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3884,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R Z1037 u116 116),Z5104,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z1658,(R (R Z6696 u52 52) u116 116),Z1658,Z1658⟩,(R Z2907 u116 116)⟩,⟨⟨(R u74 Z488 74),Z4456,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨Z1201,Z5463,Z1201,Z1201⟩,⟨(R u110 Z2160 110),Z6918,(R u110 Z2160 110),(R u110 Z2160 110)⟩,(R u121 Z3142 121)⟩,⟨⟨Z699,(R (R Z4744 u8 8) u72 72),Z699,Z699⟩,⟨(R u91 Z1392 91),Z5910,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2432,Z7135,Z2432,Z2432⟩,Z3300⟩,⟨⟨Z819,(R (R (R Z4859 u8 8) u36 36) u72 72),Z819,Z819⟩,⟨Z1534,Z6294,Z1534,Z1534⟩,⟨Z2760,Z7501,Z2760,Z2760⟩,Z3574⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R (R Z4036 u8 8) u72 72),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z5181,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R (R (R Z1868 u99 99) u108 108) u116 116),(R (R Z6744 u52 52) u116 116),(R (R (R Z1868 u99 99) u108 108) u116 116),(R (R (R Z1868 u99 99) u108 108) u116 116)⟩,(R u121 Z2942 121)⟩,⟨⟨(R u74 Z511 74),Z4536,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨Z1231,Z5507,Z1231,Z1231⟩,⟨(R u44 Z2230 44),Z6954,(R u44 Z2230 44),(R u44 Z2230 44)⟩,(R u110 Z3198 110)⟩,⟨⟨(R u110 (R u74 Z716 74) 110),(R (R Z4769 u8 8) u72 72),(R u110 (R u74 Z716 74) 110),(R u110 (R u74 Z716 74) 110)⟩,⟨(R u91 Z1425 91),Z6030,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u110 Z2477 110),Z7310,(R u110 Z2477 110),(R u110 Z2477 110)⟩,Z3319⟩,⟨⟨Z894,(R (R Z4886 u8 8) u72 72),Z894,Z894⟩,⟨Z1551,Z6357,Z1551,Z1551⟩,⟨Z2792,(R (R Z7561 u52 52) u116 116),Z2792,Z2792⟩,Z3642⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z4176,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u85 Z1125 85),Z5340,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u37 Z1973 37),Z6792,(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u121 Z2975 121)⟩,⟨⟨(R u44 Z583 44),Z4616,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5741,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u101 Z2322 101),(R (R Z6997 u52 52) u116 116),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3259⟩,⟨⟨Z759,(R (R Z4791 u8 8) u72 72),Z759,Z759⟩,⟨(R u85 Z1487 85),Z6113,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2584,Z7360,Z2584,Z2584⟩,Z3380⟩,⟨⟨Z929,Z4958,Z929,Z929⟩,⟨(R u91 Z1590 91),(R (R Z6479 u52 52) u116 116),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2830,(R (R Z7683 u52 52) u116 116),Z2830,Z2830⟩,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3786,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z934,(R Z5013 u36 36),Z934,Z934⟩,⟨(R u91 Z1598 91),Z6513,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2839,Z7695,Z2839,Z2839⟩⟩,⟨⟨(R Z272 u38 38),Z4244,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u85 Z1130 85),(R Z5379 u36 36),(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u101 Z1998 101),(R (R Z6802 u52 52) u116 116),(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u121 Z2980 121)⟩,⟨⟨(R u74 Z605 74),Z4660,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5751,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u110 Z2362 110),Z7028,(R u110 Z2362 110),(R u110 Z2362 110)⟩,Z3265⟩,⟨⟨Z770,(R (R Z4798 u8 8) u72 72),Z770,Z770⟩,⟨Z1502,Z6149,Z1502,Z1502⟩,⟨(R Z2589 u116 116),Z7391,(R Z2589 u116 116),(R Z2589 u116 116)⟩,Z3388⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3858,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1001,Z5072,Z1001,Z1001⟩,⟨Z1646,(R (R Z6674 u52 52) u116 116),Z1646,Z1646⟩,⟨(R Z2881 u52 52),(R (R Z7844 u52 52) u116 116),(R Z2881 u52 52),(R Z2881 u52 52)⟩⟩,⟨⟨(R (R Z349 u69 69) u72 72),Z4368,(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,⟨(R u85 Z1178 85),Z5432,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u121 Z2100 121),(R (R Z6874 u52 52) u116 116),(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R (R Z3102 u108 108) u116 116)⟩,⟨⟨(R Z666 u69 69),Z4732,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1380 91),Z5847,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2401,Z7072,Z2401,Z2401⟩,Z3281⟩,⟨⟨(R Z799 u8 8),(R (R Z4838 u8 8) u72 72),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1520,Z6249,Z1520,Z1520⟩,⟨(R u101 Z2729 101),(R (R Z7440 u52 52) u116 116),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3512⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z3992 u8 8) u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u85 Z1070 85),(R Z5151 u36 36),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R (R (R Z1734 u33 33) u36 36) u38 38),Z6715,(R (R (R Z1734 u33 33) u36 36) u38 38),(R (R (R Z1734 u33 33) u36 36) u38 38)⟩,(R u121 Z2931 121)⟩,⟨⟨(R u74 Z496 74),(R Z4476 u36 36),(R u74 Z496 74),(R u74 Z496 74)⟩,⟨Z1210,Z5485,Z1210,Z1210⟩,⟨(R u44 (R u35 Z2175 35) 44),Z6930,(R u44 (R u35 Z2175 35) 44),(R u44 (R u35 Z2175 35) 44)⟩,Z3158⟩,⟨⟨(R u110 (R u74 Z704 74) 110),(R (R Z4754 u8 8) u72 72),(R u110 (R u74 Z704 74) 110),(R u110 (R u74 Z704 74) 110)⟩,⟨(R u27 Z1397 27),Z5986,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u44 Z2442 44),Z7166,(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3305⟩,⟨⟨(R Z828 u72 72),(R (R (R Z4865 u8 8) u36 36) u72 72),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1539,Z6310,Z1539,Z1539⟩,⟨(R Z2774 u38 38),Z7510,(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3602⟩⟩,⟨⟨⟨Z176,(R Z4084 u36 36),Z176,Z176⟩,⟨Z1108,Z5192,Z1108,Z1108⟩,⟨(R u101 Z1895 101),Z6767,(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u91 Z541 91),(R Z4556 u36 36),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1240,Z5596,Z1240,Z1240⟩,⟨(R u44 Z2242 44),Z6971,(R u44 Z2242 44),(R u44 Z2242 44)⟩,(R u110 Z3203 110)⟩,⟨⟨Z733,(R (R Z4778 u8 8) u72 72),Z733,Z733⟩,⟨(R u91 Z1430 91),Z6054,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u121 Z2523 121),Z7319,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3341⟩,⟨⟨Z906,(R (R Z4898 u8 8) u72 72),Z906,Z906⟩,⟨(R u27 Z1559 27),(R (R Z6386 u52 52) u116 116),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R Z2803 u102 102),Z7633,(R Z2803 u102 102),(R Z2803 u102 102)⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3814,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u27 Z954 27),Z5021,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1622,(R (R Z6520 u52 52) u116 116),Z1622,Z1622⟩,⟨Z2853,(R (R Z7728 u52 52) u116 116),Z2853,Z2853⟩⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),(R Z4276 u36 36),(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨Z1134,Z5383,Z1134,Z1134⟩,⟨(R u104 Z2043 104),Z6819,(R u104 Z2043 104),(R u104 Z2043 104)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z621,Z4680,Z621,Z621⟩,⟨(R Z1330 u10 10),(R Z5767 u36 36),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u110 Z2371 110),(R (R Z7032 u52 52) u116 116),(R u110 Z2371 110),(R u110 Z2371 110)⟩,Z3269⟩,⟨⟨Z774,(R (R Z4804 u8 8) u72 72),Z774,Z774⟩,⟨Z1506,(R (R Z6154 u52 52) u116 116),Z1506,Z1506⟩,⟨(R Z2593 u116 116),Z7395,(R Z2593 u116 116),(R Z2593 u116 116)⟩,Z3443⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3866,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1018,Z5090,Z1018,Z1018⟩,⟨Z1651,(R (R Z6689 u52 52) u116 116),Z1651,Z1651⟩,⟨(R u104 Z2893 104),(R (R Z7849 u52 52) u116 116),(R u104 Z2893 104),(R u104 Z2893 104)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4416,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u85 Z1186 85),Z5442,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z2112,(R (R Z6879 u52 52) u116 116),Z2112,Z2112⟩,(R u57 Z3112 57)⟩,⟨⟨Z671,(R (R Z4736 u8 8) u72 72),Z671,Z671⟩,⟨(R u91 Z1384 91),Z5851,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2414,Z7081,Z2414,Z2414⟩,Z3288⟩,⟨⟨Z804,(R (R Z4851 u8 8) u72 72),Z804,Z804⟩,⟨Z1525,(R (R Z6278 u52 52) u116 116),Z1525,Z1525⟩,⟨(R u101 Z2738 101),Z7451,(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4008 u8 8) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u85 Z1079 85),Z5165,(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨(R Z1759 u102 102),Z6726,(R Z1759 u102 102),(R Z1759 u102 102)⟩,(R u121 Z2935 121)⟩,⟨⟨(R u74 Z501 74),Z4504,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1219,Z5493,Z1219,Z1219⟩,⟨(R Z2219 u108 108),Z6941,(R Z2219 u108 108),(R Z2219 u108 108)⟩,Z3186⟩,⟨⟨(R u74 Z709 74),(R (R Z4760 u8 8) u72 72),(R u74 Z709 74),(R u74 Z709 74)⟩,⟨(R u27 Z1401 27),(R (R Z6016 u52 52) u116 116),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u110 (R u104 Z2463 104) 110),Z7170,(R u110 (R u104 Z2463 104) 110),(R u110 (R u104 Z2463 104) 110)⟩,Z3309⟩,⟨⟨(R u65 Z866 65),(R (R Z4873 u8 8) u72 72),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1544,(R (R Z6336 u52 52) u116 116),Z1544,Z1544⟩,⟨(R Z2779 u38 38),Z7526,(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3615⟩⟩,⟨⟨⟨(R Z189 u72 72),Z4108,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1112,Z5215,Z1112,Z1112⟩,⟨(R u101 Z1901 101),(R (R Z6775 u52 52) u116 116),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u57 Z2951 57)⟩,⟨⟨(R u91 Z550 91),(R Z4576 u36 36),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R Z1250 u72 72),Z5696,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u110 (R u101 Z2307 101) 110),Z6979,(R u110 (R u101 Z2307 101) 110),(R u110 (R u101 Z2307 101) 110)⟩,Z3219⟩,⟨⟨Z751,(R (R Z4783 u8 8) u72 72),Z751,Z751⟩,⟨Z1470,(R (R Z6088 u52 52) u116 116),Z1470,Z1470⟩,⟨Z2560,Z7340,Z2560,Z2560⟩,Z3355⟩,⟨⟨Z914,(R (R Z4902 u8 8) u72 72),Z914,Z914⟩,⟨(R u27 Z1566 27),Z6398,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2810,(R (R Z7648 u52 52) u116 116),Z2810,Z2810⟩,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3823,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u91 Z971 91),Z5029,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1634,Z6552,Z1634,Z1634⟩,⟨Z2857,Z7761,Z2857,Z2857⟩⟩,⟨⟨(R Z321 u8 8),Z4300,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1147,Z5393,Z1147,Z1147⟩,⟨(R u104 (R (R Z2059 u72 72) u102 102) 104),Z6827,(R u104 (R (R Z2059 u72 72) u102 102) 104),(R u104 (R (R Z2059 u72 72) u102 102) 104)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z640,Z4696,Z640,Z640⟩,⟨(R u74 Z1350 74),Z5790,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u110 (R Z2379 u102 102) 110),Z7036,(R u110 (R Z2379 u102 102) 110),(R u110 (R Z2379 u102 102) 110)⟩,Z3273⟩,⟨⟨Z778,(R (R Z4810 u8 8) u72 72),Z778,Z778⟩,⟨Z1511,Z6168,Z1511,Z1511⟩,⟨(R Z2642 u116 116),(R (R Z7407 u52 52) u116 116),(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3456⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3880,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1029,Z5100,Z1029,Z1029⟩,⟨Z1655,(R (R Z6693 u52 52) u116 116),Z1655,Z1655⟩,Z2900⟩,⟨⟨(R u65 Z447 65),Z4436,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u85 Z1190 85),Z5458,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u110 Z2148 110),Z6883,(R u110 Z2148 110),(R u110 Z2148 110)⟩,(R u121 Z3136 121)⟩,⟨⟨Z685,(R (R (R Z4741 u8 8) u36 36) u72 72),Z685,Z685⟩,⟨(R u91 Z1389 91),Z5882,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2429,(R (R Z7124 u52 52) u116 116),Z2429,Z2429⟩,Z3294⟩,⟨⟨Z813,(R (R Z4856 u8 8) u72 72),Z813,Z813⟩,⟨Z1530,Z6290,Z1530,Z1530⟩,⟨(R u101 (R u85 Z2746 85) 101),(R (R Z7483 u52 52) u116 116),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4024 u8 8) u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5176,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R (R u35 (R Z1787 u33 33) 35) u36 36),Z6730,(R (R u35 (R Z1787 u33 33) 35) u36 36),(R (R u35 (R Z1787 u33 33) 35) u36 36)⟩,(R u121 Z2939 121)⟩,⟨⟨(R u74 Z508 74),Z4524,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R Z1227 u8 8),Z5498,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u44 Z2226 44),Z6947,(R u44 Z2226 44),(R u44 Z2226 44)⟩,(R u110 Z3194 110)⟩,⟨⟨(R u110 Z713 110),(R (R Z4765 u8 8) u72 72),(R u110 Z713 110),(R u110 Z713 110)⟩,⟨(R u91 Z1422 91),Z6024,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u104 Z2470 104),(R (R Z7303 u52 52) u116 116),(R u104 Z2470 104),(R u104 Z2470 104)⟩,Z3314⟩,⟨⟨Z883,(R (R Z4882 u8 8) u72 72),Z883,Z883⟩,⟨Z1548,Z6345,Z1548,Z1548⟩,⟨Z2784,(R (R Z7557 u52 52) u116 116),Z2784,Z2784⟩,Z3635⟩⟩,⟨⟨⟨(R Z193 u72 72),Z4156,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u85 Z1122 85),Z5323,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u37 (R u35 Z1970 35) 37),Z6781,(R u37 (R u35 Z1970 35) 37),(R u37 (R u35 Z1970 35) 37)⟩,(R u57 Z2955 57)⟩,⟨⟨(R u91 Z558 91),Z4592,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1254,Z5735,Z1254,Z1254⟩,⟨(R u101 Z2316 101),Z6989,(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3247⟩,⟨⟨Z755,(R (R Z4788 u8 8) u72 72),Z755,Z755⟩,⟨(R u85 Z1481 85),Z6105,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2573,Z7357,Z2573,Z2573⟩,Z3375⟩,⟨⟨Z924,Z4945,Z924,Z924⟩,⟨(R u91 Z1584 91),Z6476,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2824,Z7679,Z2824,Z2824⟩,Z3755⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3833,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u91 Z980 91),Z5039,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1642,Z6562,Z1642,Z1642⟩,⟨Z2863,(R (R Z7765 u52 52) u116 116),Z2863,Z2863⟩⟩,⟨⟨Z326,Z4320,Z326,Z326⟩,⟨Z1167,Z5402,Z1167,Z1167⟩,⟨(R u57 Z2067 57),(R (R Z6844 u52 52) u116 116),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R Z3074 u52 52)⟩,⟨⟨Z647,Z4716,Z647,Z647⟩,⟨Z1355,Z5817,Z1355,Z1355⟩,⟨Z2388,Z7065,Z2388,Z2388⟩,Z3277⟩,⟨⟨Z789,(R (R Z4826 u8 8) u72 72),Z789,Z789⟩,⟨Z1515,Z6238,Z1515,Z1515⟩,⟨Z2700,Z7429,Z2700,Z2700⟩,Z3472⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3890,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R Z1038 u116 116),Z5113,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z6697 u52 52) u116 116),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,(R u57 Z2915 57)⟩,⟨⟨(R u74 Z489 74),Z4460,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨Z1202,(R Z5472 u36 36),Z1202,Z1202⟩,⟨(R u110 (R u74 Z2161 74) 110),Z6920,(R u110 (R u74 Z2161 74) 110),(R u110 (R u74 Z2161 74) 110)⟩,(R u121 Z3143 121)⟩,⟨⟨Z700,(R (R Z4747 u8 8) u72 72),Z700,Z700⟩,⟨(R u91 Z1393 91),Z5954,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2433,Z7136,Z2433,Z2433⟩,Z3301⟩,⟨⟨Z822,(R (R (R Z4860 u8 8) u36 36) u72 72),Z822,Z822⟩,⟨Z1535,Z6301,Z1535,Z1535⟩,⟨Z2764,Z7502,Z2764,Z2764⟩,Z3575⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R (R Z4040 u8 8) u72 72),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z5182,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u37 Z1879 37),Z6745,(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u121 Z2943 121)⟩,⟨⟨(R u27 Z518 27),Z4540,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1232,Z5510,Z1232,Z1232⟩,⟨(R u44 Z2233 44),(R (R Z6955 u52 52) u116 116),(R u44 Z2233 44),(R u44 Z2233 44)⟩,Z3199⟩,⟨⟨(R u110 Z717 110),(R (R Z4773 u8 8) u72 72),(R u110 Z717 110),(R u110 Z717 110)⟩,⟨(R u91 Z1426 91),Z6040,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u104 Z2481 104),Z7315,(R u104 Z2481 104),(R u104 Z2481 104)⟩,Z3321⟩,⟨⟨Z896,(R (R Z4887 u8 8) u72 72),Z896,Z896⟩,⟨Z1552,Z6358,Z1552,Z1552⟩,⟨Z2794,(R (R Z7562 u52 52) u116 116),Z2794,Z2794⟩,Z3644⟩⟩,⟨⟨⟨Z247,Z4180,Z247,Z247⟩,⟨(R u85 Z1126 85),Z5350,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u37 Z1974 37),Z6794,(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u121 Z2976 121)⟩,⟨⟨(R u74 Z592 74),Z4624,(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5747,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u110 Z2356 110),Z6998,(R u110 Z2356 110),(R u110 Z2356 110)⟩,Z3260⟩,⟨⟨Z761,(R (R Z4792 u8 8) u72 72),Z761,Z761⟩,⟨(R u85 Z1493 85),Z6114,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2585,Z7361,Z2585,Z2585⟩,Z3382⟩,⟨⟨Z930,Z4963,Z930,Z930⟩,⟨(R u91 Z1591 91),(R (R Z6480 u52 52) u116 116),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2831,(R (R Z7684 u52 52) u116 116),Z2831,Z2831⟩,Z3763⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27676 ok27676)

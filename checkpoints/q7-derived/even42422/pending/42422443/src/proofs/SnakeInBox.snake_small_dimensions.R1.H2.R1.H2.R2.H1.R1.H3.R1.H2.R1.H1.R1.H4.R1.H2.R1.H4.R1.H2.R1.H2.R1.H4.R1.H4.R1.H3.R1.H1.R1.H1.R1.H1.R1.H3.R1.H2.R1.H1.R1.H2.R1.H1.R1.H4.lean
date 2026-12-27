import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s24890 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 16644636792) (lf 90119) (lf 90119)) (node (lf 12684992653) (lf 1112503468176310308) (lf 12684992653) (lf 12684992653)) (node (lf 6241869851) (lf 9445795893325266255886) (lf 6241869851) (lf 6241869851)) (lf 17114833147)) (node (node (lf 1155085) (lf 9298275991627431346204) (lf 1155085) (lf 1155085)) (node (lf 2023575) (lf 5239505895649074839560) (lf 2023575) (lf 2023575)) (node (lf 15101321437) (lf 8560289139485441769508) (lf 15101321437) (lf 15101321437)) (lf 70926889525345)) (node (node (lf 33537051025421) (lf 1135023667215827008) (lf 33537051025421) (lf 33537051025421)) (node (lf 4362592287) (lf 8191345235418162102280) (lf 4362592287) (lf 4362592287)) (node (lf 504460889471877160) (lf 9445732873716808532038) (lf 504460889471877160) (lf 504460889471877160)) (lf 13087752250)) (node (node (lf 450388552724029474) (lf 135804450734131) (lf 450388552724029474) (lf 450388552724029474)) (node (lf 1925259) (lf 8191291194421656813580) (lf 1925259) (lf 1925259)) (lf 62129856913489) (lf 14228676720))) (node (node (node (lf 1335443) (lf 17046683760) (lf 1335443) (lf 1335443)) (node (lf 131404458745999) (lf 16577593424) (lf 131404458745999) (lf 131404458745999)) (node (lf 52782799994908) (lf 140747824168986) (lf 52782799994908) (lf 52782799994908)) (lf 141304224768237)) (node (node (lf 783713206178758790) (lf 9150620980841263448104) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 12416524441) (lf 6936615357632695353352) (lf 12416524441) (lf 12416524441)) (node (lf 15772442787) (lf 140750105870396) (lf 15772442787) (lf 15772442787)) (lf 141303956119745)) (node (node (lf 121508719730829) (lf 139652205445246) (lf 121508719730829) (lf 121508719730829)) (node (lf 1581121) (lf 7674485122781442850828) (lf 1581121) (lf 1581121)) (node (lf 1925227) (lf 8560289170271767347292) (lf 1925227) (lf 1925227)) (lf 16913031292)) (node (node (lf 6641602578041397330052) (lf 936823497270362120) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 6375989263) (lf 9445777877827245113356) (lf 6375989263) (lf 6375989263)) (lf 2056439) (lf 1135043458626453624))) (node (node (node (lf 11208302727) (lf 8486258964412544385052) (lf 11208302727) (lf 11208302727)) (node (lf 417811) (lf 1044938474622779443) (lf 417811) (lf 417811)) (node (lf 1826911) (lf 8781641055673546145818) (lf 1826911) (lf 1826911)) (lf 9445872513899808129212)) (node (node (lf 3489890328) (lf 8412724198492798189612) (lf 3489890328) (lf 3489890328)) (node (lf 68723839311931) (lf 9445426594857286320136) (lf 68723839311931) (lf 68723839311931)) (node (lf 1099008067021611234) (lf 130856648556636) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 3522875)) (node (node (lf 122606218076303) (lf 117661972168790) (lf 122606218076303) (lf 122606218076303)) (node (lf 1630279) (lf 8781343810401557757964) (lf 1630279) (lf 1630279)) (lf 504463088763568172) (lf 1134992877333479452)) (node (node (lf 8486285992611741450374) (lf 1112510063635562508) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14430150867) (lf 9445471634152094990350) (lf 14430150867) (lf 14430150867)) (lf 16712114405) (lf 105564659515436))) (node (node (node (lf 92919001325701) (lf 1135017067730141212) (lf 92919001325701) (lf 92919001325701)) (node (lf 417831) (lf 1112516666074136668) (lf 417831) (lf 417831)) (node (lf 1144037465621479582) (lf 130852890460196) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 9445881521099733975230)) (node (node (lf 101165338640520) (lf 1008922876843917364) (lf 101165338640520) (lf 101165338640520)) (node (lf 68723570745373) (lf 129751499767816) (lf 68723570745373) (lf 68723570745373)) (node (lf 9076870068535266394310) (lf 8560280145480326545468) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3449251)) (node (node (lf 1008911880251736216) (lf 1144037459111051360) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 1044949476249747592) (lf 127552744914956) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 62129856929895) (lf 107215269527616)) (node (node (lf 101716168319113) (lf 1112479278249050138) (lf 101716168319113) (lf 101716168319113)) (node (lf 118211661586583) (lf 9445624756539425865742) (lf 118211661586583) (lf 118211661586583)) (lf 2039929) (lf 12483166266)))) (node (node (node (node (lf 18692905713670) (lf 15302557796) (lf 18692905713670) (lf 18692905713670)) (node (lf 130304812884133) (lf 1062947929356861476) (lf 130304812884133) (lf 130304812884133)) (node (lf 16846135515) (lf 8191093043734633545754) (lf 16846135515) (lf 16846135515)) (lf 17114816747)) (node (node (lf 774704907278172292) (lf 900818892795314216) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 4362543145) (lf 6936606350433440595976) (lf 4362543145) (lf 4362543145)) (node (lf 141302345474257) (lf 8781695104366632828964) (lf 141302345474257) (lf 141302345474257)) (lf 70926621089857)) (node (node (lf 6241361933) (lf 9298167925027583557696) (lf 6241361933) (lf 6241361933)) (node (lf 8523341871) (lf 9445723832432693313544) (lf 8523341871) (lf 8523341871)) (node (lf 128108608659625) (lf 9445795924111591833670) (lf 128108608659625) (lf 128108608659625)) (lf 1638595)) (node (node (lf 99517145063587) (lf 806221308240166920) (lf 99517145063587) (lf 99517145063587)) (node (lf 14027432077) (lf 9445669791436188024844) (lf 14027432077) (lf 14027432077)) (lf 70926084186193) (lf 138552693776508))) (node (node (node (lf 9463472261) (lf 954862087250018328) (lf 9463472261) (lf 9463472261)) (node (lf 12953444521) (lf 16577708126) (lf 12953444521) (lf 12953444521)) (node (lf 139103322218715) (lf 8781496940485470027802) (lf 139103322218715) (lf 139103322218715)) (lf 141304224719085)) (node (node (lf 783713206178758790) (lf 7084360466799689891884) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 11585104751533025091634) (lf 8559928836122088685576) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 59930430971941) (lf 129755660517446) (lf 59930430971941) (lf 59930430971941)) (lf 1157564758855778496)) (node (node (lf 52228882915343) (lf 1035953272043389028) (lf 52228882915343) (lf 52228882915343)) (node (lf 1581247) (lf 8707502790911056789516) (lf 1581247) (lf 1581247)) (node (lf 16040960235) (lf 8707908158857985982556) (lf 16040960235) (lf 16040960235)) (lf 756690508633669660)) (node (node (lf 8412526040113556504708) (lf 1071931485487259656) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 6443114574) (lf 84671925010446) (lf 6443114574) (lf 6443114574)) (lf 2056419) (lf 102265050841116))) (node (node (node (lf 13355835527) (lf 6862963500321660567580) (lf 13355835527) (lf 13355835527)) (node (lf 1466515) (lf 1062958375723958342) (lf 1466515) (lf 1466515)) (node (lf 69825364418591) (lf 9445732849527552720922) (lf 69825364418591) (lf 69825364418591)) (lf 70927023726687)) (node (node (lf 10268893319) (lf 7084387492795500675124) (lf 10268893319) (lf 10268893319)) (node (lf 33539064438813) (lf 7674584199774221926408) (lf 33539064438813) (lf 33539064438813)) (node (lf 1099008067021611172) (lf 130856782774366) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 3547567)) (node (node (lf 10671595673) (lf 123159530307680) (lf 10671595673) (lf 10671595673)) (node (lf 127008023060679) (lf 7305649320498383061004) (lf 127008023060679) (lf 127008023060679)) (lf 139104127639781) (lf 116561320149032)) (node (node (lf 10920940888539839889416) (lf 1112516660705427468) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 14430134419) (lf 120955809267726) (lf 14430134419) (lf 14430134419)) (lf 16980549845) (lf 13423247412))) (node (node (node (lf 756688309476966532) (lf 116558702444572) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1564857) (lf 1112519964609069148) (lf 1564857) (lf 1564857)) (node (lf 6510338141) (lf 8560136017098110894116) (lf 6510338141) (lf 6510338141)) (lf 70927023841401)) (node (node (lf 3320675158540593283082) (lf 9298023806540972556346) (lf 3320675158540593283082) (lf 3320675158540593283082)) (node (lf 139100906021021) (lf 8117414143935113560072) (lf 139100906021021) (lf 139100906021021)) (node (lf 9076870067985174806694) (lf 8781650081564498575420) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3539325)) (node (node (lf 2617548835) (lf 1117018059967430756) (lf 2617548835) (lf 2617548835)) (node (lf 745551) (lf 7305757406889440149516) (lf 745551) (lf 745551)) (lf 4649083970763082022958) (lf 123158725681248)) (node (node (lf 15637881001) (lf 990890334647713818) (lf 15637881001) (lf 15637881001)) (node (lf 1108003719927611542) (lf 8781587005880947834894) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 113643749955258445950943288) (lf 13423345728)))) (node (node (node (node (lf 1335429) (lf 138553498501216) (lf 1335429) (lf 1335429)) (node (lf 1433647) (lf 12617932860) (lf 1433647) (lf 1433647)) (node (lf 14967070875) (lf 103364428267546) (lf 14967070875) (lf 14967070875)) (lf 16846119099)) (node (node (lf 7527046286980775231620) (lf 1035937876733116456) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8120639513) (lf 8190984947447971807240) (lf 8120639513) (lf 8120639513)) (node (lf 1153045214564942032) (lf 9445804912619148918820) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 141304359002337)) (node (node (lf 12684861595) (lf 1135012667536048192) (lf 12684861595) (lf 12684861595)) (node (lf 12953575583) (lf 9445732839631948070920) (lf 12953575583) (lf 12953575583)) (node (lf 136904835899561) (lf 8781641085360360095824) (lf 136904835899561) (lf 136904835899561)) (lf 15033983072)) (node (node (lf 95119098552453) (lf 639585921863368712) (lf 95119098552453) (lf 95119098552453)) (node (lf 5436465223) (lf 8781641047976964751372) (lf 5436465223) (lf 5436465223)) (lf 958515) (lf 1135030264486920288))) (node (node (node (lf 1105927) (lf 1135017067461705752) (lf 1105927) (lf 1105927)) (node (lf 11678351528) (lf 15839158380) (lf 11678351528) (lf 11678351528)) (node (lf 139103053717661) (lf 8707755000186771390490) (lf 139103053717661) (lf 139103053717661)) (lf 141304224522429)) (node (node (lf 14161207443) (lf 900822191598682156) (lf 14161207443) (lf 14161207443)) (node (lf 1126004373065261234) (lf 84671522357256) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 107598678076773038304280612) (lf 122059750096976) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3408169)) (node (node (lf 14966579355) (lf 1117019164847833190) (lf 14966579355) (lf 14966579355)) (node (lf 17248559293) (lf 84671790792716) (lf 17248559293) (lf 17248559293)) (node (lf 16846282987) (lf 9445795936206219739228) (lf 16846282987) (lf 16846282987)) (lf 878304192388087836)) (node (node (lf 6912598055) (lf 1112473779751305228) (lf 6912598055) (lf 6912598055)) (node (lf 7516979281) (lf 8781343811501069385742) (lf 7516979281) (lf 7516979281)) (lf 1859763) (lf 102265856147496))) (node (node (node (lf 21991843241990) (lf 954862087518453788) (lf 21991843241990) (lf 21991843241990)) (node (lf 103916265447589) (lf 1112510068198965328) (lf 103916265447589) (lf 103916265447589)) (node (lf 140202833862875) (lf 9445804907121590779930) (lf 140202833862875) (lf 140202833862875)) (lf 141304358985951)) (node (node (lf 10671546503) (lf 9150422829054728552500) (lf 10671546503) (lf 10671546503)) (node (lf 35738221977629) (lf 8781388844198808289288) (lf 35738221977629) (lf 35738221977629)) (node (lf 108203214782563847118798886) (lf 140753058660456) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3441009)) (node (node (lf 15100797081) (lf 1117018066141511780) (lf 15100797081) (lf 15100797081)) (node (lf 1035937878814244998) (lf 8707601870102859120652) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 130307497500845) (lf 1144021519279570988)) (node (node (lf 92919941079177) (lf 1112519959240359948) (lf 92919941079177) (lf 92919941079177)) (node (lf 134155184283858) (lf 130851414065166) (lf 134155184283858) (lf 134155184283858)) (lf 16443416757) (lf 12080513076))) (node (node (node (lf 900812294652502150) (lf 9371909845535072895004) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 1564851) (lf 1062971569863491678) (lf 1564851) (lf 1564851)) (node (lf 8657838175) (lf 8560226089090658467876) (lf 8657838175) (lf 8657838175)) (lf 70927023808609)) (node (node (lf 8043492070650799079562) (lf 116561655889984) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 7084401006900703232156) (lf 8117459179931387346952) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 57731273498665) (lf 8191345269503022563398) (lf 57731273498665) (lf 57731273498665)) (lf 3473791)) (node (node (lf 15235080355) (lf 1135043453861691504) (lf 15235080355) (lf 15235080355)) (node (lf 1679555) (lf 7674737324360576057356) (lf 1679555) (lf 1679555)) (lf 131407344877742) (lf 13423370352)) (node (node (lf 1417261) (lf 1112518860668239898) (lf 1417261) (lf 1417261)) (node (lf 6510272537) (lf 8781641049076476379150) (lf 6510272537) (lf 6510272537)) (lf 1153058410315284712) (lf 138551351017536)))) (node (node (node (node (lf 1335431) (lf 136354743648356) (lf 1335431) (lf 1335431)) (node (lf 12819226767) (lf 13289021510) (lf 12819226767) (lf 12819226767)) (node (lf 1810525) (lf 122056126218266) (lf 1810525) (lf 1810525)) (lf 70926889361469)) (node (node (lf 351306060709052422) (lf 8486529186987256873000) (lf 351306060709052422) (lf 351306060709052422)) (node (lf 16711622837) (lf 9445363544462503018504) (lf 16711622837) (lf 16711622837)) (node (lf 15772459235) (lf 122058407919676) (lf 15772459235) (lf 15772459235)) (lf 141304358772929)) (node (node (lf 121508719730843) (lf 125358554284132) (lf 121508719730843) (lf 121508719730843)) (node (lf 17114325179) (lf 6051171644292049518604) (lf 17114325179) (lf 17114325179)) (node (lf 1049465172316979368) (lf 9445732879214366670928) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 1597552)) (node (node (lf 125905424130181) (lf 12013600776) (lf 125905424130181) (lf 125905424130181)) (node (lf 6375989319) (lf 8781650055176219508748) (lf 6375989319) (lf 6375989319)) (lf 2056437) (lf 136352529055856))) (node (node (node (lf 4764917767) (lf 1117009266021957656) (lf 4764917767) (lf 4764917767)) (node (lf 1466419) (lf 16577839214) (lf 1466419) (lf 1466419)) (node (lf 9298167940976811344028) (lf 8707800036183045177370) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 139104127525053)) (node (node (lf 3557007385) (lf 9150449846254446313516) (lf 3557007385) (lf 3557007385)) (node (lf 1548349) (lf 8117261021547782684680) (lf 1548349) (lf 1548349)) (node (lf 134706081112293) (lf 140751448047696) (lf 134706081112293) (lf 134706081112293)) (lf 3522863)) (node (node (lf 14966579343) (lf 1135043458961997944) (lf 14966579343) (lf 14966579343)) (node (lf 2105537) (lf 8117261023746805940236) (lf 2105537) (lf 2105537)) (node (lf 68726792478765) (lf 9445795937305731367006) (lf 68726792478765) (lf 68726792478765)) (lf 116561320050716)) (node (node (lf 15503515811) (lf 891811141905858572) (lf 15503515811) (lf 15503515811)) (node (lf 14027423944) (lf 7305649321597894688782) (lf 14027423944) (lf 14027423944)) (lf 8121131109) (lf 11275206696))) (node (node (node (lf 2684551177) (lf 954868684588318748) (lf 2684551177) (lf 2684551177)) (node (lf 1098979476296319140) (lf 1112518864292118608) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 122610245099679) (lf 120957285662756) (lf 122610245099679) (lf 122610245099679)) (lf 140204578824415)) (node (node (lf 1253401) (lf 9298023803242437673012) (lf 1253401) (lf 1253401)) (node (lf 68723839311901) (lf 114358336749576) (lf 68723839311901) (lf 68723839311901)) (node (lf 131407277777063) (lf 8117459208518689669180) (lf 131407277777063) (lf 131407277777063)) (lf 3539315)) (node (node (lf 15101075613) (lf 1144052858045317244) (lf 15101075613) (lf 15101075613)) (node (lf 128106595147913) (lf 108861046964236) (lf 128106595147913) (lf 128106595147913)) (lf 1135037413930401964) (lf 1144021519816441908)) (node (node (lf 128104447402121) (lf 12013649934) (lf 128104447402121) (lf 128104447402121)) (node (lf 1761367) (lf 8707709957593427836942) (lf 1761367) (lf 1761367)) (lf 2040055) (lf 105565599039546))) (node (node (node (lf 221195) (lf 1035913683719208988) (lf 221195) (lf 221195)) (node (lf 1564823) (lf 1112519965414375528) (lf 1564823) (lf 1564823)) (node (lf 70925010313297) (lf 8560280132286187012132) (lf 70925010313297) (lf 70925010313297)) (lf 70927023611969)) (node (node (lf 1286173) (lf 1144024269400817728) (lf 1286173) (lf 1286173)) (node (lf 9298010295745849426076) (lf 9445624753240890982408) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 66528037642341) (lf 9445723866517553774662) (lf 66528037642341) (lf 66528037642341)) (lf 13087604776)) (node (node (lf 29140078370853) (lf 135800021213210) (lf 29140078370853) (lf 29140078370853)) (node (lf 1794243) (lf 8707754992490189996044) (lf 1794243) (lf 1794243)) (lf 62129856946281) (lf 123159530528864)) (node (node (lf 59927477723149) (lf 12013830180) (lf 59927477723149) (lf 59927477723149)) (node (lf 6443155480) (lf 8707908115977032499214) (lf 6443155480) (lf 6443155480)) (lf 1153058410315186360) (lf 15034024032))))) (node (node (node (node (node (lf 155655) (lf 16913072252) (lf 155655) (lf 155655)) (node (lf 15906349229) (lf 999897534573559844) (lf 15906349229) (lf 15906349229)) (node (lf 6376087579) (lf 9445804900524521013262) (lf 6376087579) (lf 6376087579)) (lf 16980599019)) (node (node (lf 1879154698) (lf 109961766895646) (lf 1879154698) (lf 1879154698)) (node (lf 9076653869361316282518) (lf 5682227753418909384712) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 141302345490641) (lf 8707863092075386617892) (lf 141302345490641) (lf 141302345490641)) (lf 70926889525313)) (node (node (lf 51129237069837) (lf 1144030866470584384) (lf 51129237069837) (lf 51129237069837)) (node (lf 8523358271) (lf 8560280116893024223240) (lf 8523358271) (lf 8523358271)) (node (lf 540493534982864936) (lf 8781695123058330501190) (lf 540493534982864936) (lf 540493534982864936)) (lf 12886040640)) (node (node (lf 450388552992464930) (lf 135805658841139) (lf 450388552992464930) (lf 450388552992464930)) (node (lf 1053962173263921290) (lf 8560226075896518934540) (lf 1053962173263921290) (lf 1053962173263921290)) (lf 70926084202577) (lf 136353670062200))) (node (node (node (lf 1597587) (lf 138555109113976) (lf 1597587) (lf 1597587)) (node (lf 1071961176664227982) (lf 14764703795) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 558499136593936412) (lf 7305757414586021543962) (lf 558499136593936412) (lf 558499136593936412)) (lf 141304224768221)) (node (node (lf 86871016292486) (lf 1116985074618597416) (lf 86871016292486) (lf 86871016292486)) (node (lf 16711622825) (lf 7305550239107557474312) (lf 16711622825) (lf 16711622825)) (node (lf 8634112179769926238370) (lf 114362497499206) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 1157564759124410592)) (node (node (lf 990895282651873420) (lf 117661166862422) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 11806492703664705601592) (lf 8117206980551277395980) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7449976939) (lf 8707863122861712195676) (lf 7449976939) (lf 7449976939)) (lf 17047249022)) (node (node (lf 8412526040113757855906) (lf 990890333439754248) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 7449731087) (lf 8781713105571002810380) (lf 7449731087) (lf 7449731087)) (lf 2023651) (lf 1144050654123114616))) (node (node (node (lf 13355786375) (lf 756690506821730332) (lf 13355786375) (lf 13355786375)) (node (lf 1482931) (lf 936857586157355078) (lf 1482931) (lf 1482931)) (node (lf 69825498701911) (lf 9445723842328297963546) (lf 69825498701911) (lf 69825498701911)) (lf 9335178535360133824700)) (node (node (lf 2080579607) (lf 1116987273641852972) (lf 2080579607) (lf 2080579607)) (node (lf 33539064504365) (lf 90169080578056) (lf 33539064504365) (lf 33539064504365)) (node (lf 1062977070778040484) (lf 140752253354076) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3375425)) (node (node (lf 122606218043535) (lf 1117010369560117334) (lf 122606218043535) (lf 122606218043535)) (node (lf 56080865017927) (lf 9445426597056309575692) (lf 56080865017927) (lf 56080865017927)) (lf 558507933760831532) (lf 1135014318951071772)) (node (node (lf 1384489) (lf 999897532962947084) (lf 1384489) (lf 1384489)) (node (lf 14698586323) (lf 103363622961166) (lf 14698586323) (lf 14698586323)) (lf 16712114389) (lf 13423181868))) (node (node (node (lf 110511187370117) (lf 1008922875233304604) (lf 110511187370117) (lf 110511187370117)) (node (lf 516135) (lf 1062970470351863900) (lf 516135) (lf 516135)) (node (lf 1144037465621446814) (lf 140748495257636) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 9445881518900173848766)) (node (node (lf 32437673631771) (lf 9298167918430513791028) (lf 32437673631771) (lf 32437673631771)) (node (lf 139101174472891) (lf 130851011411976) (lf 139101174472891) (lf 139101174472891)) (node (lf 9076870068535266394278) (lf 8707854098070271393852) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3473785)) (node (node (lf 123158188507292) (lf 9298276029010826690656) (lf 123158188507292) (lf 123158188507292)) (node (lf 127556839325832) (lf 129751768203276) (lf 127556839325832) (lf 127556839325832)) (lf 69826572574823) (lf 1116999922857476160)) (node (node (lf 128105521160357) (lf 10335182874) (lf 128105521160357) (lf 128105521160357)) (node (lf 122609976533143) (lf 8117504219226196017166) (lf 122609976533143) (lf 122609976533143)) (lf 8121131113) (lf 136351925076026)))) (node (node (node (node (lf 1106053) (lf 1736816) (lf 1106053) (lf 1106053)) (node (lf 130303739076749) (lf 1071955128611618852) (lf 130303739076749) (lf 130303739076749)) (node (lf 14832853147) (lf 8560027925209495666714) (lf 14832853147) (lf 14832853147)) (lf 17114816731)) (node (node (lf 918820095354028164) (lf 900825489865179176) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 8120705081) (lf 7305541231908302716936) (lf 8120705081) (lf 8120705081)) (node (lf 15101305041) (lf 9445777891021384646692) (lf 15101305041) (lf 15101305041)) (lf 70926620958785)) (node (node (lf 6241624093) (lf 1026926275673751616) (lf 6241624093) (lf 6241624093)) (node (lf 8523341855) (lf 8560289124092278980616) (lf 8523341855) (lf 8523341855)) (node (lf 136904835915977) (lf 8191345275000580702288) (lf 136904835915977) (lf 136904835915977)) (lf 1736899)) (node (node (lf 125905424130211) (lf 630578722608611336) (lf 125905424130211) (lf 125905424130211)) (node (lf 15906611405) (lf 8191345237617185357836) (lf 15906611405) (lf 15906611405)) (lf 70926084153425) (lf 123154631360608))) (node (node (node (lf 11074084997) (lf 116561655562264) (lf 11074084997) (lf 11074084997)) (node (lf 12953428137) (lf 15570108467) (lf 12953428137) (lf 12953428137)) (node (lf 139103322218709) (lf 8117459189826991996954) (lf 139103322218709) (lf 139103322218709)) (lf 141304224719069)) (node (node (lf 1204243) (lf 900818893063749676) (lf 1204243) (lf 1204243)) (node (lf 105016045559963) (lf 8707502788712033533960) (lf 105016045559963) (lf 105016045559963)) (node (lf 7047258149) (lf 130855172161606) (lf 7047258149) (lf 7047258149)) (lf 1157563659344150720)) (node (node (lf 10671579287) (lf 125357748256868) (lf 10671579287) (lf 10671579287)) (node (lf 17248559295) (lf 8781289767206029213708) (lf 17248559295) (lf 17248559295)) (node (lf 15906726115) (lf 8781695135152958406748) (lf 15906726115) (lf 15906726115)) (lf 878296495806578716)) (node (node (lf 8412526040113757855876) (lf 1071931486091722760) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 7516856398) (lf 6936669404126758780942) (lf 7516856398) (lf 7516856398)) (lf 2056403) (lf 13423050780))) (node (node (node (lf 13355901063) (lf 7084324429206577840156) (lf 13355901063) (lf 13355901063)) (node (lf 1482805) (lf 1071965574978715718) (lf 1482805) (lf 1482805)) (node (lf 4649011904371877396558) (lf 9445777885523826507802) (lf 4649011904371877396558) (lf 4649011904371877396558)) (lf 115457138711704186634747966)) (node (node (lf 14429659287) (lf 8264979113515059462196) (lf 14429659287) (lf 14429659287)) (node (lf 68723570860077) (lf 8117306057544056471560) (lf 68723570860077) (lf 68723570860077)) (node (lf 1892455) (lf 140752387571806) (lf 1892455) (lf 1892455)) (lf 3391845)) (node (node (lf 12953313437) (lf 1117015867118256224) (lf 12953313437) (lf 12953313437)) (node (lf 127007083520135) (lf 8117306059743079727116) (lf 127007083520135) (lf 127007083520135)) (lf 139104127639725) (lf 1026927928699289640)) (node (node (lf 10920940896786378440712) (lf 1062947927746248716) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 8043744303020015894674) (lf 122055320911886) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 16980549813) (lf 14228553780))) (node (node (node (lf 900803497552822404) (lf 1117009266290393116) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1515687) (lf 1153057309057876060) (lf 1515687) (lf 1515687)) (node (lf 53332690051153) (lf 8117459195324550135844) (lf 53332690051153) (lf 53332690051153)) (lf 70927023841393)) (node (node (lf 120407060603027) (lf 1035937877941076026) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115557138605) (lf 8191201120230085984264) (lf 106115557138605) (lf 106115557138605)) (node (lf 1908841) (lf 8191291226307494019142) (lf 1908841) (lf 1908841)) (lf 3359103)) (node (node (lf 6644080675) (lf 1135032458745348196) (lf 6644080675) (lf 6644080675)) (node (lf 876623) (lf 8117414146134136815628) (lf 876623) (lf 876623)) (lf 131407411994799) (lf 125357748936804)) (node (node (lf 15637749897) (lf 1112510064575086618) (lf 15637749897) (lf 15637749897)) (node (lf 1108007568553853078) (lf 8191345238716696985614) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 141303956283625) (lf 123158187999296)))) (node (node (node (node (lf 1597573) (lf 139653010145376) (lf 1597573) (lf 1597573)) (node (lf 1360147564766552102) (lf 12617441340) (lf 1360147564766552102) (lf 1360147564766552102)) (node (lf 14698569883) (lf 108861986488346) (lf 14698569883) (lf 14698569883)) (lf 2072701)) (node (node (lf 1171471) (lf 109962437984296) (lf 1171471) (lf 1171471)) (node (lf 12953526453) (lf 8559919828922833928200) (lf 12953526453) (lf 12953526453)) (node (lf 6913040483) (lf 108864268189756) (lf 6913040483) (lf 6913040483)) (lf 141304359002305)) (node (node (lf 14832345243) (lf 9298276011418640646208) (lf 14832345243) (lf 14832345243)) (node (lf 17114341567) (lf 8781713103371979554824) (lf 17114341567) (lf 17114341567)) (node (lf 128108474212521) (lf 9445723872015111913552) (lf 128108474212521) (lf 128108474212521)) (lf 15301959780)) (node (node (lf 125905692598437) (lf 738665109102297096) (lf 125905692598437) (lf 125905692598437)) (node (lf 6376005711) (lf 9445723834631716569100) (lf 6376005711) (lf 6376005711)) (lf 811059) (lf 1144037459983581280))) (node (node (node (lf 1006706695) (lf 963886878691082264) (lf 1006706695) (lf 1006706695)) (node (lf 12886327468) (lf 16577822828) (lf 12886327468) (lf 12886327468)) (node (lf 139103053652125) (lf 9445624763136495632410) (lf 139103053652125) (lf 139103053652125)) (lf 139104664527069)) (node (node (lf 14161240211) (lf 9297996777246626889772) (lf 14161240211) (lf 14161240211)) (node (lf 9224227824150620029082) (lf 6936669400828223897608) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 130307766132963) (lf 127557308317776) (lf 130307766132963) (lf 130307766132963)) (lf 3424553)) (node (node (lf 10671546511) (lf 136352864600176) (lf 10671546511) (lf 10671546511)) (node (lf 17248559293) (lf 6936669403027247153164) (lf 17248559293) (lf 17248559293)) (node (lf 1126030764565946594) (lf 9445804943405474496604) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 864776899690758172)) (node (node (lf 11745435815) (lf 806234502648332300) (lf 11745435815) (lf 11745435815)) (node (lf 123709085556937) (lf 9445426598155821203470) (lf 123709085556937) (lf 123709085556937)) (lf 1728691) (lf 13423149096))) (node (node (node (lf 1610686470) (lf 9297969746852769595420) (lf 1610686470) (lf 1610686470)) (node (lf 846777897163571364) (lf 1112511167710609488) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 123710025195679) (lf 103365099356196) (lf 123710025195679) (lf 123710025195679)) (lf 141304358887647)) (node (node (lf 14429708439) (lf 9297996781644673400884) (lf 14429708439) (lf 14429708439)) (node (lf 68723839311925) (lf 9445471630853560107016) (lf 68723839311925) (lf 68723839311925)) (node (lf 131407277777123) (lf 130857722298476) (lf 131407277777123) (lf 131407277777123)) (lf 3457393)) (node (node (lf 15101075615) (lf 1135032464651026532) (lf 15101075615) (lf 15101075615)) (node (lf 1035945575395639430) (lf 8781388846397831544844) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 1135037413930598604) (lf 109964250480692)) (node (node (lf 128104447402149) (lf 1153019920293822476) (lf 128104447402149) (lf 128104447402149)) (node (lf 16376307922) (lf 140747018862606) (lf 16376307922) (lf 16376307922)) (lf 991351) (lf 136351522422836))) (node (node (node (lf 900812294652502148) (lf 1008892085954936860) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 1466535) (lf 1071978769118249054) (lf 1466535) (lf 1466535)) (node (lf 70925010329681) (lf 8707800041680603316260) (lf 70925010329681) (lf 70925010329681)) (lf 70927023808577)) (node (node (lf 8043618172539944263818) (lf 1026930679088971840) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 9298023808194401697964) (lf 8191246156226359771144) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 66528037642343) (lf 8560280150977884684358) (lf 66528037642343) (lf 66528037642343)) (lf 3539327)) (node (node (lf 1017911383462019235) (lf 1144050653250650224) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 1794253) (lf 8117459182130410602508) (lf 1794253) (lf 1794253)) (lf 139654017663150) (lf 136352864755832)) (node (node (lf 33538124849165) (lf 1071955127940530202) (lf 33538124849165) (lf 33538124849165)) (node (lf 8120885273) (lf 9445723835731228196878) (lf 8120885273) (lf 8120885273)) (lf 9445854497302812360888) (lf 139650862661696)))) (node (node (node (node (lf 1597575) (lf 15435956326) (lf 1597575) (lf 1597575)) (node (lf 16040583343) (lf 16577511494) (lf 16040583343) (lf 16040583343)) (node (lf 68725987057755) (lf 127553684439066) (lf 68725987057755) (lf 68725987057755)) (lf 68727329366109)) (node (node (lf 351306061715726346) (lf 1026913081534218280) (lf 351306061715726346) (lf 351306061715726346)) (node (lf 12953526441) (lf 5682236760618164142088) (lf 12953526441) (lf 12953526441)) (node (lf 15369789603) (lf 127555966140476) (lf 15369789603) (lf 15369789603)) (lf 141304224751841)) (node (node (lf 12684861581) (lf 126458065911910) (lf 12684861581) (lf 12684861581)) (node (lf 12819226783) (lf 78074720927756) (lf 12819226783) (lf 12819226783)) (node (lf 9150634525732254580904) (lf 8707908152260916215888) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 16644137080)) (node (node (lf 99517413499013) (lf 16577003528) (lf 99517413499013) (lf 99517413499013)) (node (lf 7449731143) (lf 9445732841830971326476) (lf 7449731143) (lf 7449731143)) (lf 2007267) (lf 138551552344176))) (node (node (node (lf 4765048839) (lf 7895918118056491204636) (lf 4765048839) (lf 4765048839)) (node (lf 434227) (lf 17180917811) (lf 434227) (lf 434227)) (node (lf 9298167940976811278492) (lf 8191345245313766752282) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 9445872513900345131228)) (node (node (lf 1879244818) (lf 9298023798844391161900) (lf 1879244818) (lf 1879244818)) (node (lf 35738222026805) (lf 8191047997842755108872) (lf 35738222026805) (lf 35738222026805)) (node (lf 130307766132901) (lf 122060555403356) (lf 130307766132901) (lf 130307766132901)) (lf 3391797)) (node (node (lf 14966841503) (lf 1144050658216755320) (lf 14966841503) (lf 14966841503)) (node (lf 1630403) (lf 8191048000041778364428) (lf 1630403) (lf 1630403)) (node (lf 68727060930661) (lf 8781713156148537688168) (lf 68727060930661) (lf 68727060930661)) (lf 85771236016156)) (node (node (lf 11745419399) (lf 1112497969007476748) (lf 11745419399) (lf 11745419399)) (node (lf 15034097868) (lf 8117306060842591354894) (lf 15034097868) (lf 15034097868)) (lf 8121131061) (lf 136350717116456))) (node (node (node (lf 92919001325703) (lf 9298023790048298139676) (lf 92919001325703) (lf 92919001325703)) (node (lf 1098981675319574692) (lf 1153057308252569680) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 140202699579551) (lf 122056797306916) (lf 140202699579551) (lf 140202699579551)) (lf 140203773386943)) (node (node (lf 204809) (lf 116561655791668) (lf 204809) (lf 204809)) (node (lf 33538661785629) (lf 120955406614536) (lf 33538661785629) (lf 33538661785629)) (node (lf 128108608413863) (lf 8191246184813662093372) (lf 128108608413863) (lf 128108608413863)) (lf 3375481)) (node (node (lf 15101075609) (lf 1026943867859796064) (lf 15101075609) (lf 15101075609)) (node (lf 128107132035209) (lf 114358605185036) (lf 128107132035209) (lf 128107132035209)) (lf 9298226494919463764140) (lf 109964250529850)) (node (node (lf 12416524453) (lf 16577052686) (lf 12416524453) (lf 12416524453)) (node (lf 6376054867) (lf 8781496933888400261134) (lf 6376054867) (lf 6376054867)) (lf 2089207) (lf 13423296570))) (node (node (node (lf 1155211) (lf 9150620974244193681436) (lf 1155211) (lf 1155211)) (node (lf 2023615) (lf 1153049056546455603) (lf 2023615) (lf 2023615)) (node (lf 8657838161) (lf 8707854084876131860516) (lf 8657838161) (lf 8657838161)) (lf 70926889590897)) (node (node (lf 1946378253) (lf 1008922877649223744) (lf 1946378253) (lf 1946378253)) (node (lf 9298023808193998979228) (lf 8117504215927661133832) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 62129454227497) (lf 8560289158177139441734) (lf 62129454227497) (lf 62129454227497)) (lf 13087637548)) (node (node (lf 55528357437477) (lf 2023475) (lf 55528357437477) (lf 55528357437477)) (node (lf 1925315) (lf 8781541968785162420236) (lf 1925315) (lf 1925315)) (lf 70926084202605) (lf 123159530987616)) (node (node (lf 12684992677) (lf 16577232932) (lf 12684992677) (lf 12684992677)) (node (lf 8053850136) (lf 8781695092272004923406) (lf 8053850136) (lf 8053850136)) (lf 8523849851) (lf 15302459492))))) (node (node (node (node (node (lf 286727) (lf 17047289982) (lf 286727) (lf 286727)) (node (lf 15906218125) (lf 1112511164757819428) (lf 15906218125) (lf 15906218125)) (node (lf 14967087323) (lf 90170288537626) (lf 14967087323) (lf 14967087323)) (lf 16980599003)) (node (node (lf 2952896522) (lf 1008922875367522334) (lf 2952896522) (lf 2952896522)) (node (lf 1515577) (lf 6051162634893771505672) (lf 1515577) (lf 1515577)) (node (lf 15101321425) (lf 8781650068370359042084) (lf 15101321425) (lf 15101321425)) (lf 70926889394241)) (node (node (lf 51131384569883) (lf 1008911877164236864) (lf 51131384569883) (lf 51131384569883)) (node (lf 8523341883) (lf 8707854069482969071624) (lf 8523341883) (lf 8523341883)) (node (lf 136904835916005) (lf 9445777909713082318918) (lf 136904835916005) (lf 136904835916005)) (lf 13087801408)) (node (node (lf 450388552992489509) (lf 140754065293363) (lf 450388552992489509) (lf 450388552992489509)) (node (lf 14832771277) (lf 8707800028486463782924) (lf 14832771277) (lf 14832771277)) (lf 70926084186217) (lf 136353670520952))) (node (node (node (lf 1597603) (lf 139654620758136) (lf 1597603) (lf 1597603)) (node (lf 11745468585) (lf 14765416540) (lf 11745468585) (lf 11745468585)) (node (lf 68175962783772) (lf 8117414153830718210074) (lf 68175962783772) (lf 68175962783772)) (lf 139105067180253)) (node (node (lf 95667109314694) (lf 1144006672785473576) (lf 95667109314694) (lf 95667109314694)) (node (lf 16711622809) (lf 8117206978352254140424) (lf 16711622809) (lf 16711622809)) (node (lf 1876069) (lf 120959567364166) (lf 1876069) (lf 1876069)) (lf 1157564759124410560)) (node (node (lf 1302559) (lf 1135024767264325718) (lf 1302559) (lf 1302559)) (node (lf 11806492703664705601592) (lf 8190993956846249820172) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7315742819) (lf 8781650099156684619868) (lf 7315742819) (lf 7315742819)) (lf 116558434230296)) (node (node (lf 8412490009117514285188) (lf 1112510063367127048) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1712209) (lf 9445795892225754628108) (lf 1712209) (lf 1712209)) (lf 2023635) (lf 13423018008))) (node (node (node (lf 10134610055) (lf 9150341751067296202780) (lf 10134610055) (lf 10134610055)) (node (lf 1532083) (lf 990900781685899334) (lf 1532083) (lf 1532083)) (node (lf 53332690001951) (lf 8707863086577828479002) (lf 53332690001951) (lf 53332690001951)) (lf 9445872510601273245884)) (node (node (lf 10268893331) (lf 1135001672419770412) (lf 10268893331) (lf 10268893331)) (node (lf 33539064504349) (lf 6936714436824497684488) (lf 33539064504349) (lf 33539064504349)) (node (lf 1099005867797004452) (lf 127558247841886) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3440961)) (node (node (lf 122608365592719) (lf 1135024768069632086) (lf 122608365592719) (lf 122608365592719)) (node (lf 47284235067398) (lf 90169349013516) (lf 47284235067398) (lf 47284235067398)) (lf 558506284292014124) (lf 1144000076588236828)) (node (node (lf 57727112224777) (lf 1112511163147206668) (lf 57727112224777) (lf 57727112224777)) (node (lf 14295916691) (lf 108861181181966) (lf 14295916691) (lf 14295916691)) (lf 16712114357) (lf 102266661453876))) (node (node (node (lf 110512261111941) (lf 1026937273742819356) (lf 110512261111941) (lf 110512261111941)) (node (lf 93696104730989123072213014) (lf 1112518865097424988) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1144036915530088606) (lf 7305757420083579682852) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 9408965512754617893054)) (node (node (lf 3320549056651515281418) (lf 9298185932829023305780) (lf 3320549056651515281418) (lf 3320549056651515281418)) (node (lf 103916399665325) (lf 140746616209416) (lf 103916399665325) (lf 103916399665325)) (node (lf 9076843046387410583718) (lf 8781641074365243818044) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3539321)) (node (node (lf 123158188507288) (lf 1035953266137808996) (lf 123158188507288) (lf 123158188507288)) (node (lf 1044949476249747592) (lf 130851279847436) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 62129856897071) (lf 1135014321366990912)) (node (node (lf 128104447385737) (lf 12013748250) (lf 128104447385737) (lf 128104447385737)) (node (lf 1108007568553951430) (lf 8191291195521168441358) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 8658034793) (lf 138550948364346)))) (node (node (node (node (lf 1138821) (lf 15033303136) (lf 1138821) (lf 1138821)) (node (lf 130304812884109) (lf 1112519960850972708) (lf 130304812884109) (lf 130304812884109)) (node (lf 14967070931) (lf 8707601877799440515098) (lf 14967070931) (lf 14967070931)) (lf 17114816699)) (node (node (lf 918828891447050372) (lf 116561655693352) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 3825541145) (lf 7674476113383164837896) (lf 3825541145) (lf 3825541145)) (node (lf 17248821469) (lf 8781713118765142343716) (lf 17248821469) (lf 17248821469)) (lf 70926084087873)) (node (node (lf 51131384569869) (lf 9298185939426093072448) (lf 51131384569869) (lf 51131384569869)) (node (lf 12953575611) (lf 8707863076682223829000) (lf 12953575611) (lf 12953575611)) (node (lf 128108608430249) (lf 8560280156475442823248) (lf 128108608430249) (lf 128108608430249)) (lf 14362894422)) (node (node (lf 99517413499043) (lf 639585917299965960) (lf 99517413499043) (lf 99517413499043)) (node (lf 14832738445) (lf 8560280119092047478796) (lf 14832738445) (lf 14832738445)) (lf 13577380161132323209296) (lf 123158389456992))) (node (node (node (lf 11074117765) (lf 1026930676404617240) (lf 11074117765) (lf 11074117765)) (node (lf 105564794618024) (lf 15570722920) (lf 105564794618024) (lf 105564794618024)) (node (lf 123709890928797) (lf 8191246166121964421146) (lf 123709890928797) (lf 123709890928797)) (lf 141304224653533)) (node (node (lf 221203) (lf 9297969755648862617644) (lf 221203) (lf 221203)) (node (lf 138001394393243) (lf 8781289765007005958152) (lf 138001394393243) (lf 138001394393243)) (node (lf 7852630117) (lf 140750776959046) (lf 7852630117) (lf 7852630117)) (lf 3547567)) (node (node (lf 10671579279) (lf 1117018065336205412) (lf 10671579279) (lf 10671579279)) (node (lf 12953559225) (lf 9445372553860781031436) (lf 12953559225) (lf 12953559225)) (node (lf 16846266603) (lf 9445777921807710224476) (lf 16846266603) (lf 16846266603)) (lf 810733704162213916)) (node (node (lf 3154452519) (lf 806222408020246540) (lf 3154452519) (lf 3154452519)) (node (lf 61579094270030) (lf 8117261024846317568014) (lf 61579094270030) (lf 61579094270030)) (lf 2056371) (lf 14228357148))) (node (node (node (lf 13356032135) (lf 6862999529118679597084) (lf 13356032135) (lf 13356032135)) (node (lf 4094074917) (lf 1153057307581481030) (lf 4094074917) (lf 4094074917)) (node (lf 3542202753600629358622) (lf 8781713113267584204826) (lf 3542202753600629358622) (lf 3542202753600629358622)) (lf 115457138711701987074490430)) (node (node (lf 10671546515) (lf 8412553066105004310580) (lf 10671546515) (lf 10671546515)) (node (lf 68723570860061) (lf 8191093033839028895752) (lf 68723570860061) (lf 68723570860061)) (node (lf 61029942616135) (lf 129757942218856) (lf 61029942616135) (lf 61029942616135)) (lf 3424615)) (node (node (lf 15100797085) (lf 1144037464882528352) (lf 15100797085) (lf 15100797085)) (node (lf 1035945575462789314) (lf 8191093036038052151308) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 139104127590605) (lf 878304193461829676)) (node (node (lf 10920940896786378424328) (lf 1112518859728715788) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 134155184283858) (lf 127552879132686) (lf 134155184283858) (lf 134155184283858)) (lf 16443547861) (lf 125356405981236))) (node (node (node (lf 900812293645844612) (lf 1135023664799907868) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1515671) (lf 1044957166320730163) (lf 1515671) (lf 1515671)) (node (lf 70925010329693) (lf 8560181053094384680996) (lf 70925010329693) (lf 70925010329693)) (lf 70927023841345)) (node (node (lf 102815008776339) (lf 109963645943866) (lf 102815008776339) (lf 102815008776339)) (node (lf 139101174472885) (lf 8781496930589865377800) (lf 139101174472885) (lf 139101174472885)) (node (lf 62129454243941) (lf 8560226107782356140102) (lf 62129454243941) (lf 62129454243941)) (lf 3383707)) (node (node (lf 11208532131) (lf 1144039658134306916) (lf 11208532131) (lf 11208532131)) (node (lf 876635) (lf 8560136003903971360780) (lf 876635) (lf 876635)) (lf 140203773452463) (lf 126457260105830)) (node (node (lf 128105521160329) (lf 999897533902471194) (lf 128105521160329) (lf 128105521160329)) (node (lf 9076798001593970114710) (lf 8560280120191559106574) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 136905641238713) (lf 12885819456)))) (node (node (node (node (lf 1138823) (lf 126459138850916) (lf 1138823) (lf 1138823)) (node (lf 11745419407) (lf 16577429564) (lf 11745419407) (lf 11745419407)) (node (lf 16846119067) (lf 114359544709146) (lf 16846119067) (lf 16846119067)) (lf 70926889492573)) (node (node (lf 207182076540174342) (lf 1117002670025932840) (lf 207182076540174342) (lf 207182076540174342)) (node (lf 12416622761) (lf 8707493781512778776584) (lf 12416622761) (lf 12416622761)) (node (lf 7181492323) (lf 114361826410556) (lf 7181492323) (lf 7181492323)) (lf 141304358969569)) (node (node (lf 103914386186381) (lf 117661972889686) (lf 103914386186381) (lf 103914386186381)) (node (lf 12819325103) (lf 9445795890026731372552) (lf 12819325103) (lf 12819325103)) (node (lf 136904835670185) (lf 8560289163674697580624) (lf 136904835670185) (lf 136904835670185)) (lf 15302418532)) (node (node (lf 99517145063557) (lf 738665113665699848) (lf 99517145063557) (lf 99517145063557)) (node (lf 7449747535) (lf 8560289126291302236172) (lf 7449747535) (lf 7449747535)) (lf 111830139851395718072385586) (lf 1144037463741677664))) (node (node (node (lf 4764803079) (lf 1008922874964869144) (lf 4764803079) (lf 4764803079)) (node (lf 12886327464) (lf 15972810803) (lf 12886327464) (lf 12886327464)) (node (lf 9298167940976811344076) (lf 8117504225823265783834) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 139104664527037)) (node (node (lf 945853788618670227) (lf 900825490133614636) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1126003273486450842) (lf 7305604282303086018568) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 128108474425509) (lf 129756331606096) (lf 128108474425509) (lf 128108474425509)) (lf 3457321)) (node (node (lf 14966579351) (lf 138551887888496) (lf 14966579351) (lf 14966579351)) (node (lf 1581241) (lf 7305604284502109274124) (lf 1581241) (lf 1581241)) (node (lf 1941613) (lf 9445777922907221852254) (lf 1941613) (lf 1941613)) (lf 109964250284060)) (node (node (lf 15503532199) (lf 12013633548) (lf 15503532199) (lf 15503532199)) (node (lf 123159329734856) (lf 90169483231246) (lf 123159329734856) (lf 123159329734856)) (lf 9224480056518695862450) (lf 125355600674856))) (node (node (node (lf 2684428294) (lf 7084387479601361141788) (lf 2684428294) (lf 2684428294)) (node (lf 9002857885867424759972) (lf 1112516665268830288) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123710025162911) (lf 108862657576996) (lf 123710025162911) (lf 123710025162911)) (lf 141304358887615)) (node (node (lf 14429642887) (lf 8265006135112823734324) (lf 14429642887) (lf 14429642887)) (node (lf 35738221912093) (lf 103363220307976) (lf 35738221912093) (lf 35738221912093)) (node (lf 128108608643271) (lf 140753327095916) (lf 128108608643271) (lf 128108608643271)) (lf 3482023)) (node (node (lf 12953297049) (lf 138552693194864) (lf 12953297049) (lf 12953297049)) (node (lf 128107132035271) (lf 9445471633052583362572) (lf 128107132035271) (lf 128107132035271)) (lf 1135037413930598572) (lf 116561320247348)) (node (node (lf 11342766217) (lf 1153057303689166860) (lf 11342766217) (lf 11342766217)) (node (lf 134155184283858) (lf 7305757407988951777294) (lf 134155184283858) (lf 134155184283858)) (lf 1040503) (lf 138550545711156))) (node (node (node (lf 106507) (lf 9298167905236374257692) (lf 106507) (lf 106507)) (node (lf 1466519) (lf 1153057309192093790) (lf 1466519) (lf 1466519)) (node (lf 6510321745) (lf 8781587017975575740452) (lf 6510321745) (lf 6510321745)) (lf 70927023743073)) (node (node (lf 8043618171440365453450) (lf 109964048597056) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 9298023808194401697948) (lf 8707754990291166740488) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 62129454243881) (lf 8707854103567829532742) (lf 62129454243881) (lf 62129454243881)) (lf 13087506460)) (node (node (lf 1351717) (lf 1144052852273938544) (lf 1351717) (lf 1351717)) (node (lf 1925325) (lf 8191246158425383026700) (lf 1925325) (lf 1925325)) (lf 139654017630382) (lf 138551888470140)) (node (node (lf 59927477723173) (lf 1112519960179884058) (lf 59927477723173) (lf 59927477723173)) (node (lf 8120967193) (lf 8707863079980758712334) (lf 8120967193) (lf 8120967193)) (lf 1153058410315284664) (lf 1736904)))) (node (node (node (node (lf 1204363) (lf 16643981424) (lf 1204363) (lf 1204363)) (node (lf 16040452239) (lf 13959299123) (lf 16040452239) (lf 16040452239)) (node (lf 68725987057693) (lf 129752707727386) (lf 68725987057693) (lf 68725987057693)) (lf 68726792364093)) (node (node (lf 2877899257575230226438) (lf 9150611973642008690728) (lf 2877899257575230226438) (lf 2877899257575230226438)) (node (lf 12953526425) (lf 6051171642093026263048) (lf 12953526425) (lf 12953526425)) (node (lf 15772475619) (lf 129754989428796) (lf 15772475619) (lf 15772475619)) (lf 141304224751809)) (node (node (lf 14832345229) (lf 14228717680) (lf 14832345229) (lf 14832345229)) (node (lf 17114325167) (lf 6936615359831718608908) (lf 17114325167) (lf 17114325167)) (node (lf 1117020816129196200) (lf 9445777915210640457808) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 16644595832)) (node (node (lf 125906229502117) (lf 1112497968739041288) (lf 125906229502117) (lf 125906229502117)) (node (lf 5302181903) (lf 8707908114877520871436) (lf 5302181903) (lf 5302181903)) (lf 2007251) (lf 139647305891952))) (node (node (node (lf 9597689991) (lf 8264852999531353325596) (lf 9597689991) (lf 9597689991)) (node (lf 483379) (lf 17181892736) (lf 483379) (lf 483379)) (node (lf 9298154428528259072156) (lf 8560280126788628873242) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 9445872513900345131196)) (node (node (lf 3489857554) (lf 116561655726124) (lf 3489857554) (lf 3489857554)) (node (lf 35738222026797) (lf 8707556831907562078216) (lf 35738222026797) (lf 35738222026797)) (node (lf 134705812644005) (lf 127558113624156) (lf 134705812644005) (lf 134705812644005)) (lf 3359031)) (node (node (lf 87421577519247) (lf 1008923978503028822) (lf 87421577519247) (lf 87421577519247)) (node (lf 1728707) (lf 8559982881516640485388) (lf 1728707) (lf 1728707)) (node (lf 68727060930605) (lf 9445795942803289505896) (lf 68727060930605) (lf 68727060930605)) (lf 1116978478823964700)) (node (node (lf 15503581351) (lf 936847138179645452) (lf 15503581351) (lf 15503581351)) (node (lf 15034097864) (lf 8560027918612425900046) (lf 15034097864) (lf 15034097864)) (lf 8389566565) (lf 98967589650476))) (node (node (node (lf 110511187370119) (lf 116561655595036) (lf 110511187370119) (lf 110511187370119)) (node (lf 466995) (lf 999920075568562268) (lf 466995) (lf 466995)) (node (lf 1144037465621479638) (lf 127554355527716) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 9445881521099734106334)) (node (node (lf 10268893321) (lf 1026930678283665460) (lf 10268893321) (lf 10268893321)) (node (lf 68723570810925) (lf 122054918258696) (lf 68723570810925) (lf 68723570810925)) (node (lf 131407143526599) (lf 8560181066288524214332) (lf 131407143526599) (lf 131407143526599)) (lf 3408249)) (node (node (lf 105563720745112) (lf 1117015860944175200) (lf 105563720745112) (lf 105563720745112)) (node (lf 127557309112518) (lf 120955675049996) (lf 127557309112518) (lf 127557309112518)) (lf 1135037413527748780) (lf 109964250579008)) (node (node (lf 11342749833) (lf 990890333842407438) (lf 11342749833) (lf 11342749833)) (node (lf 6376054855) (lf 8117459183229922230286) (lf 6376054855) (lf 6376054855)) (lf 2023655) (lf 125356808634426))) (node (node (node (lf 1171595) (lf 1116978477548830748) (lf 1171595) (lf 1171595)) (node (lf 1368215) (lf 1153057309863182440) (lf 1368215) (lf 1368215)) (node (lf 123710025212113) (lf 8781641061171104284708) (lf 123710025212113) (lf 123710025212113)) (lf 70926889590881)) (node (node (lf 4093878299) (lf 1026937276158738496) (lf 4093878299) (lf 4093878299)) (node (lf 1564735) (lf 8191291192222633558024) (lf 1564735) (lf 1564735)) (node (lf 66527500738601) (lf 8707863110767084290118) (lf 66527500738601) (lf 66527500738601)) (lf 13087653934)) (node (node (lf 55528894308389) (lf 135802974158899) (lf 55528894308389) (lf 55528894308389)) (node (lf 1925339) (lf 9445624755439914237964) (lf 1925339) (lf 1925339)) (lf 62129856946257) (lf 125358554243172)) (node (node (lf 11611185293) (lf 891811143516471332) (lf 11611185293) (lf 11611185293)) (node (lf 1794139) (lf 9445777878926756741134) (lf 1794139) (lf 1794139)) (lf 8389615675) (lf 15436677222))))) (node (node (node (node (node (lf 286739) (lf 15034122336) (lf 286739) (lf 286739)) (node (lf 103915460010125) (lf 1044925280483172388) (lf 103915460010125) (lf 103915460010125)) (node (lf 14832853203) (lf 7674584209669826576410) (lf 14832853203) (lf 14832853203)) (lf 16980598971)) (node (node (lf 24191134965770) (lf 900814494748737576) (lf 24191134965770) (lf 24191134965770)) (node (lf 8120639541) (lf 76974940848136) (lf 8120639541) (lf 8120639541)) (node (lf 17248821471) (lf 9445732855025110859812) (lf 17248821471) (lf 17248821471)) (lf 70926621089889)) (node (node (lf 4093878285) (lf 9150593972437638709312) (lf 4093878285) (lf 4093878285)) (node (lf 4228243487) (lf 8781641045777941495816) (lf 4228243487) (lf 4228243487)) (node (lf 128108608659657) (lf 8781713137456840015942) (lf 128108608659657) (lf 128108608659657)) (lf 1638539)) (node (node (lf 95119098552483) (lf 630578718045208584) (lf 95119098552483) (lf 95119098552483)) (node (lf 15906513101) (lf 8781587004781436207116) (lf 15906513101) (lf 15906513101)) (lf 62129722695761) (lf 138552693317756))) (node (node (node (lf 7158066364012550996100) (lf 139654889193596) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12953444525) (lf 14899634270) (lf 12953444525) (lf 12953444525)) (node (lf 68176164134940) (lf 8560136011600552755226) (lf 68176164134940) (lf 68176164134940)) (lf 139105067180221)) (node (node (lf 95668115988618) (lf 6862999537914772619308) (lf 95668115988618) (lf 95668115988618)) (node (lf 9150449853405299277976) (lf 8190993954647226564616) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 7315726437) (lf 122059079008326) (lf 7315726437) (lf 7315726437)) (lf 1157564759124213952)) (node (node (lf 34636696870927) (lf 1026943873765376096) (lf 34636696870927) (lf 34636696870927)) (node (lf 1441222253865320504) (lf 8559928838321111941132) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 8255283307) (lf 9445732885811436437596) (lf 8255283307) (lf 8255283307)) (lf 116561320017944)) (node (node (lf 8412526037914533249156) (lf 1062947927477813256) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 61579094270030) (lf 9445804899425009385484) (lf 61579094270030) (lf 61579094270030)) (lf 2023603) (lf 98966515908636))) (node (node (node (lf 11208351879) (lf 6641602571436743295004) (lf 11208351879) (lf 11208351879)) (node (lf 1466531) (lf 1112510067527876678) (lf 1466531) (lf 1466531)) (node (lf 69825498701855) (lf 8781650062872800903194) (lf 69825498701855) (lf 69825498701855)) (lf 2089087)) (node (node (lf 10671562903) (lf 1144008871808729132) (lf 10671562903) (lf 10671562903)) (node (lf 68723570860085) (lf 7305649318299359805448) (lf 68723570860085) (lf 68723570860085)) (node (lf 1099008066820260004) (lf 129757271130206) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3522881)) (node (node (lf 8191210140077751713934) (lf 1026943874570682464) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 56080328089606) (lf 6936714439023520940044) (lf 56080328089606) (lf 56080328089606)) (lf 558507933760782380) (lf 109962438205480)) (node (node (lf 10920940896786378440740) (lf 1044933529236733964) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 14698602707) (lf 114358739402766) (lf 14698602707) (lf 14698602707)) (lf 16980549861) (lf 105565196386356))) (node (node (node (lf 110512261243017) (lf 1035944472997576732) (lf 110512261243017) (lf 110512261243017)) (node (lf 1515699) (lf 1071977669606621276) (lf 1515699) (lf 1515699)) (node (lf 1843297) (lf 8191201135623248773156) (lf 1843297) (lf 1843297)) (lf 2105473)) (node (node (lf 3320675157441081655306) (lf 8265006138411358617658) (lf 3320675157441081655306) (lf 3320675157441081655306)) (node (lf 139100906021037) (lf 7305757404690416893960) (lf 139100906021037) (lf 139100906021037)) (node (lf 9076870068535266164902) (lf 8560289152679581302844) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3416479)) (node (node (lf 123158188490904) (lf 9150621013826612281444) (lf 123158188490904) (lf 123158188490904)) (node (lf 127557309112456) (lf 140746884644876) (lf 127557309112456) (lf 127557309112456)) (lf 4132570630350539702318) (lf 14228717579)) (node (node (lf 12416524425) (lf 16577151002) (lf 12416524425) (lf 12416524425)) (node (lf 1108007568553951382) (lf 8707800029585975410702) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 8121032761) (lf 139650460008506)))) (node (node (node (node (lf 1204357) (lf 136354475212896) (lf 1204357) (lf 1204357)) (node (lf 1062952877763625100) (lf 12616958003) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 16846151899) (lf 8781388854094412939290) (lf 16846151899) (lf 16846151899)) (lf 16846250171)) (node (node (lf 918828892453707914) (lf 1026930677478359080) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 8120639529) (lf 8117197971152999383048) (lf 8120639529) (lf 8120639529)) (node (lf 17248821457) (lf 9445795905419894161444) (lf 17248821457) (lf 17248821457)) (lf 141304359002361)) (node (node (lf 10537361549) (lf 1116998268758130752) (lf 10537361549) (lf 10537361549)) (node (lf 12953575599) (lf 8781650052977196253192) (lf 12953575599) (lf 12953575599)) (node (lf 136904835899593) (lf 8707854109065387671632) (lf 136904835899593) (lf 136904835899593)) (lf 15033524320)) (node (node (lf 125906229436579) (lf 806222407751811080) (lf 125906229436579) (lf 125906229436579)) (node (lf 15906480269) (lf 8707854071681992327180) (lf 15906480269) (lf 15906480269)) (lf 13577380161132188991568) (lf 1117015862219309152))) (node (node (node (lf 90169349832837) (lf 109961364242456) (lf 90169349832837) (lf 90169349832837)) (node (lf 105564794618024) (lf 16577790056) (lf 105564794618024) (lf 105564794618024)) (node (lf 139103322218701) (lf 8560181047596826542106) (lf 139103322218701) (lf 139103322218701)) (lf 141304224653501)) (node (node (lf 10403111059) (lf 7084387488397454164012) (lf 10403111059) (lf 10403111059)) (node (lf 855787295844221082) (lf 9445372551661757775880) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 7315693605) (lf 120960238452816) (lf 7315693605) (lf 7315693605)) (lf 3375401)) (node (node (lf 12819095707) (lf 126457259884646) (lf 12819095707) (lf 12819095707)) (node (lf 1581245) (lf 6051225687487578062860) (lf 1581245) (lf 1581245)) (node (lf 16040943843) (lf 8781713149551467921500) (lf 16040943843) (lf 16040943843)) (lf 837755301926486044)) (node (node (lf 6912548903) (lf 806229005090111500) (lf 6912548903) (lf 6912548903)) (node (lf 61579094270030) (lf 8707556835206096961550) (lf 61579094270030) (lf 61579094270030)) (lf 1859795) (lf 138548935098396))) (node (node (node (lf 1122313) (lf 7084360458003596869660) (lf 1122313) (lf 1122313)) (node (lf 93091568025198314593337380) (lf 990906279244038224) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 4649011904371877330974) (lf 9445795899922336022554) (lf 4649011904371877330974) (lf 4649011904371877330974)) (lf 141304358985967)) (node (node (lf 14429642899) (lf 837768494254080052) (lf 14429642899) (lf 14429642899)) (node (lf 35738221977645) (lf 8560027915313891016712) (lf 35738221977645) (lf 35738221977645)) (node (lf 61029808136231) (lf 130857453863016) (lf 61029808136231) (lf 61029808136231)) (lf 3539303)) (node (node (lf 12953313433) (lf 125358553563236) (lf 12953313433) (lf 12953313433)) (node (lf 963880284776317062) (lf 8560027917512914272268) (lf 963880284776317062) (lf 963880284776317062)) (lf 139104127590573) (lf 1026927928967725100)) (node (node (lf 11342766245) (lf 1071955127001006092) (lf 11342766245) (lf 11342766245)) (node (lf 14765695186) (lf 129751902421006) (lf 14765695186) (lf 14765695186)) (lf 16443547829) (lf 126455917625396))) (node (node (node (lf 7379454317793297612932) (lf 8265105201110486532124) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 2023609) (lf 1112516666208354398) (lf 2023609) (lf 2023609)) (node (lf 6510338129) (lf 8191291207615796346916) (lf 6510338129) (lf 6510338129)) (lf 70927023808625)) (node (node (lf 6862900449933387776138) (lf 9298167921729048674362) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 139100905906333) (lf 7674737322161552801800) (lf 139100905906333) (lf 139100905906333)) (node (lf 66527500755045) (lf 8781587036667273412678) (lf 66527500755045) (lf 66527500755045)) (lf 3408255)) (node (node (lf 15235063971) (lf 1117019159479058534) (lf 15235063971) (lf 15235063971)) (node (lf 58280156708874) (lf 8781496932788888633356) (lf 58280156708874) (lf 58280156708874)) (lf 139654017663206) (lf 13422911600)) (node (node (lf 8560118005452542083208) (lf 1062947928685772826) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 8120967255) (lf 8707854072781503954958) (lf 8120967255) (lf 8120967255)) (lf 141303956185273) (lf 136352327729216)))) (node (node (node (node (lf 1204359) (lf 15301738596) (lf 1204359) (lf 1204359)) (node (lf 16040452263) (lf 13288128563) (lf 16040452263) (lf 16040452263)) (node (lf 9224371956933029675162) (lf 120956614574106) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 70926889492541)) (node (node (lf 351297264616030214) (lf 1008922876038610984) (lf 351297264616030214) (lf 351297264616030214)) (node (lf 12416622745) (lf 8781280757807751200776) (lf 12416622745) (lf 12416622745)) (node (lf 15504023779) (lf 120958896275516) (lf 15504023779) (lf 15504023779)) (lf 141304358969537)) (node (node (lf 121506572230797) (lf 123159531028576) (lf 121506572230797) (lf 121506572230797)) (node (lf 12819325087) (lf 9445804897225986129928) (lf 12819325087) (lf 12819325087)) (node (lf 1117020816129425576) (lf 8781650092559614853200) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 15436636262)) (node (node (lf 125906229469349) (lf 9127223304) (lf 125906229469349) (lf 125906229469349)) (node (lf 5436465167) (lf 8707863078881247084556) (lf 5436465167) (lf 5436465167)) (lf 2023669) (lf 136348770959472))) (node (node (node (lf 4764852231) (lf 1026937273474383896) (lf 4764852231) (lf 4764852231)) (node (lf 12886311080) (lf 15973376110) (lf 12886311080) (lf 12886311080)) (node (lf 8265136760400524181660) (lf 8191291202118238208026) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 139104664395965)) (node (node (lf 1946361875) (lf 864785693971841068) (lf 1946361875) (lf 1946361875)) (node (lf 1126004372998078618) (lf 7674539163777948139528) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 130307497681061) (lf 130855843250256) (lf 130307497681061) (lf 130307497681061)) (lf 3522857)) (node (node (lf 12819095695) (lf 139651399532656) (lf 12819095695) (lf 12819095695)) (node (lf 17248559289) (lf 7674539165976971395084) (lf 17248559289) (lf 17248559289)) (node (lf 68727060930667) (lf 8781713150650979549278) (lf 68727060930667) (lf 68727060930667)) (lf 116558702665756)) (node (node (lf 11745419427) (lf 16577036300) (lf 11745419427) (lf 11745419427)) (node (lf 123159329734856) (lf 6936714440123032567822) (lf 123159329734856) (lf 123159329734856)) (lf 8389599349) (lf 126455112319016))) (node (node (node (lf 21991843241990) (lf 9297996768450533867548) (lf 21991843241990) (lf 21991843241990)) (node (lf 1098981675520925874) (lf 1062963873282097232) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 140202833862815) (lf 114360215797796) (lf 140202833862815) (lf 140202833862815)) (lf 141304358756543)) (node (node (lf 7895918115861830975622) (lf 8412580087702768582708) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 68723839311917) (lf 108860778528776) (lf 68723839311917) (lf 68723839311917)) (node (lf 131407277777095) (lf 140753461313646) (lf 131407277777095) (lf 131407277777095)) (lf 3391859)) (node (node (lf 15100780697) (lf 139652204839024) (lf 15100780697) (lf 15100780697)) (node (lf 114912455614601) (lf 103363488743436) (lf 114912455614601) (lf 114912455614601)) (lf 1067481769849749676) (lf 1026927929504596020)) (node (node (lf 15637749927) (lf 9529876494) (lf 15637749927) (lf 15637749927)) (node (lf 16376365269) (lf 8117414147233648443406) (lf 16376365269) (lf 16376365269)) (lf 974951) (lf 139650057355316))) (node (node (node (lf 122891) (lf 9371954881531346681884) (lf 122891) (lf 122891)) (node (lf 1564839) (lf 1112518865902731368) (lf 1564839) (lf 1564839)) (node (lf 8657838173) (lf 8191345250811324891172) (lf 8657838173) (lf 8657838173)) (lf 70927023743041)) (node (node (lf 8043618172539877081226) (lf 1117002671636545600) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 9298023808194401632412) (lf 8781541966586139164680) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 66527500754985) (lf 8781641079862801956934) (lf 66527500754985) (lf 66527500754985)) (lf 13087522846)) (node (node (lf 24741763391523) (lf 135798813253640) (lf 24741763391523) (lf 24741763391523)) (node (lf 1679499) (lf 8560181039900245147660) (lf 1679499) (lf 1679499)) (lf 1144045712696983726) (lf 117661972848726)) (node (node (lf 59926403915789) (lf 11006271524) (lf 59926403915789) (lf 59926403915789)) (node (lf 8053850198) (lf 8781650056275731136526) (lf 8053850198) (lf 8053850198)) (lf 1121531563521933496) (lf 14362935382)))) (node (node (node (node (lf 1335435) (lf 16912449648) (lf 1335435) (lf 1335435)) (node (lf 131403384938639) (lf 13960110160) (lf 131403384938639) (lf 131403384938639)) (node (lf 68176164135002) (lf 130852219371546) (lf 68176164135002) (lf 68176164135002)) (lf 114852675792889672658419772)) (node (node (lf 96217938911367) (lf 1035920280788975656) (lf 96217938911367) (lf 96217938911367)) (node (lf 16711688377) (lf 78074452492296) (lf 16711688377) (lf 16711688377)) (node (lf 15504007331) (lf 130854501072956) (lf 15504007331) (lf 15504007331)) (lf 141304224555201)) (node (node (lf 14832607389) (lf 136353670561912) (lf 14832607389) (lf 14832607389)) (node (lf 17114325151) (lf 7305550241306580729868) (lf 17114325151) (lf 17114325151)) (node (lf 1117020815994978472) (lf 8781713142954398154832) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 16912572540)) (node (node (lf 125906229436549) (lf 936823494652878856) (lf 125906229436549) (lf 125906229436549)) (node (lf 7449862223) (lf 8781695091172493295628) (lf 7449862223) (lf 7449862223)) (lf 2007219) (lf 139651063988336))) (node (node (node (lf 10134560903) (lf 9371657643955939688476) (lf 10134560903) (lf 10134560903)) (node (lf 417827) (lf 891816092325429308) (lf 417827) (lf 417827)) (node (lf 9298167940976408625308) (lf 8707854079378573721626) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 9445872513900345000124)) (node (node (lf 3489890322) (lf 1144024268058640428) (lf 3489890322) (lf 3489890322)) (node (lf 35738222026781) (lf 8781343808202534502408) (lf 35738222026781) (lf 35738222026781)) (node (lf 134706081079461) (lf 129757136912476) (lf 134706081079461) (lf 134706081079461)) (lf 3522871)) (node (node (lf 105014032031887) (lf 1026938377012543574) (lf 105014032031887) (lf 105014032031887)) (node (lf 1859779) (lf 8707556834106585333772) (lf 1859779) (lf 1859779)) (node (lf 558507933760831588) (lf 9445804952201567518828) (lf 558507933760831588) (lf 558507933760831588)) (lf 1116999920441557020)) (node (node (lf 15503515783) (lf 1112503466565697548) (lf 15503515783) (lf 15503515783)) (node (lf 49483795292178) (lf 8707601871202370748430) (lf 49483795292178) (lf 49483795292178)) (lf 16980582645) (lf 102266124582956))) (node (node (node (lf 110512261111943) (lf 109961632677916) (lf 110512261111943) (lf 110512261111943)) (node (lf 466983) (lf 1044956071842349148) (lf 466983) (lf 466983)) (node (lf 1008928926708973726) (lf 129753378816036) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 9445881521099734106302)) (node (node (lf 12416393353) (lf 1035937877538422836) (lf 12416393353) (lf 12416393353)) (node (lf 68723570810909) (lf 127552476479496) (lf 68723570810909) (lf 68723570810909)) (node (lf 131407143297191) (lf 8781541995173441486908) (lf 131407143297191) (lf 131407143297191)) (lf 3424633)) (node (node (lf 123155906789528) (lf 1135030259722092640) (lf 123155906789528) (lf 123155906789528)) (node (lf 114362699792520) (lf 122055186694156) (lf 114362699792520) (lf 114362699792520)) (lf 1957999) (lf 116561320345664)) (node (node (lf 15637749925) (lf 1071955127135223822) (lf 15637749925) (lf 15637749925)) (node (lf 122609976631495) (lf 8707754993589701623822) (lf 122609976631495) (lf 122609976631495)) (lf 2023639) (lf 126456320278586))) (node (node (node (lf 1269899) (lf 1144000075715706908) (lf 1269899) (lf 1269899)) (node (lf 2023591) (lf 1153057310131617900) (lf 2023591) (lf 2023591)) (node (lf 141302345490653) (lf 9445723847825856102436) (lf 141302345490653) (lf 141302345490653)) (lf 70926889590849)) (node (node (lf 6241361947) (lf 116561118363712) (lf 6241361947) (lf 6241361947)) (node (lf 4362592315) (lf 8707800026287440527368) (lf 4362592315) (lf 4362592315)) (node (lf 66528037642281) (lf 8781650087062056714310) (lf 66528037642281) (lf 66528037642281)) (lf 13087703092)) (node (node (lf 450384154677518370) (lf 135803645329459) (lf 450384154677518370) (lf 450384154677518370)) (node (lf 1794187) (lf 8117504218126684389388) (lf 1794187) (lf 1794187)) (lf 70926084202601) (lf 14228217968)) (node (node (lf 15906218149) (lf 936847139790258212) (lf 15906218149) (lf 15906218149)) (node (lf 6376104027) (lf 8781713106670514438158) (lf 6376104027) (lf 6376104027)) (lf 8523833403) (lf 1638512))))))
set_option maxRecDepth 524288 in
private def p24890 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3da1a9c33b06a50d3619d834c815301f4054465d8bb6197215bc245056d0ad612282b48ccb176c332465f8bb6197a078c07f01e10f2e19e83ca811f01ec047409180f60242044c07b011117de2ec85f68be717642f945f18bb217c2331c5db0cc502d612480b484af090c12b44e58bba1392451c5dd114513a62ee84e889c317742704d458bba3512271c5dd09c5139e2ee84e6869f0cec1a744a3867e128a0b9c24702e5028e03e80a2811b01ec046408b80f6022a6a1c5df1a850f962ef83e487db177c1f643e78bbe0f9a1f5c5df07d537a62d38de89cb701d407d80869c8710247214e5981be079c03440a180fa04b43228163002e02bc19483350142395e10a82828ad319242b44ddb880a12046ed4e55843a15c2729c3351be10a360d6828c9ca307dc0424e4f80ee014c04b8e4d81b204940af4df1807e37c2725c329043608d2041c075010537c602082828d5f01ec1c68df0851b0154029828d0d5d3926202848108bd383603d838d023a3832723c0db00a512260fb8c5280e707ac038c071001601ca10fc38509120eea0d5c1e30505068e0d580110345029603e8047043e0292722c13d0505390e20385b499d733ac1cc839b1a2d07b60f682829c83004c1c146bf849a02fa132c2650d921afa71fc51f0a3a125c27445eb8bd61aaa71ec35f0a3138ee1c48e39890a0eea71bc33d070538d608580fd17590ace12282b29c670da42124e319c622e2c0828b3a9c6304040868c3a9c5f182c3304e2d810a2e6a715c3851c53122c1dd4e278caa08842b94e258fe61fac33887ee8dc30e241dd46cd8dc21b32711c5ef05051b5e36b85949c4300640d24e1f84f203826e5cdfb0ca611742ef8dca88fb11f41c283ba856309141584dd3880a374a374c5df0dd1029e03e80a69c3b364c14185ef0d5533ae67f8cef073e33aa67fc395072633fa70dc477083d38661c2848b076d378e2438de29c2f196c2304e158056037c0f080729c27194c2b94e118c0e0ac2707c33f0b693836014808a9c1711b42114e09891e0eea703c4830775381601e8d769c07118c700c40d07d3177c1f44dff80fa37cc00580a29bfb10142304dfb880a194c23f84609bf311e41d8463d8b9218f26fac07d1be937de23d83b09beb00f40514df3871a01f46f8c11d011537be2ef85db08c937b61b98deb8bbe176c22e4de984e616c42714de7823e059a6f2c5ed0b69378e32984609bc307ec1164ddf86e20ddc6eec249048e009a6edc13908bd34661d48369084111c62388d1908de11d46934d1988e2344c2348d1888e311c423d84771a1537666a583509baf04cc09b82829bab033c1f34db98bb60c646dc46618bb6198238dc243052e095a157c245055d1c0e381871a9ba7120421d42af862e0aba2fac5d90be9362e2ec8d8a8bf317642fc4d618bb23582376c2a51ac11b0e36186eb8dda1baa6e8c5d9054617ca6e7c403025203926e6c6390875362e28a8d8a9b97034c374c3c107d11b1e36386c90dd137260da84e484ab171c14d824305da065c12a4db7896616d23d1c5d9054636da288c5d90a2217ca3cbc5d91b6d1e3e3cb87a30cea1e3a3cec1b304451b5618e85708d7b1b5434386710f391abe0e382650d7a1aba6e3c10b167137162ed86010cb92ae603f807b15722a3c07f8a829573042407d8ab88f27090c17682930b96095a38fc4ff0edd1c0e38f867f0e051b1636286df8dc21b7a3c5c5c70c7d1b563c5866f0f25096e121825a8d6b1ad436a86e28dbb090c14982568d771aec36e4dc38b5218ea6e0c5cb0c7d1ab635686c69b7f17642e08dbb04d617ca6dec5d90b8a0a642f94dbb892e139235dc6e70d7536e630686608d671b1437086b29b6f16fc2f946d38daa1b4a6dac5ad050536ce2e782589b63176c18e86610cc616b46d7c217050536b6300863b1b57080c31f4da98486095212cc24304b10aa611e82a89b4f05ec0e34da58c02197a6d1c2a1019603826d0c16d0381367e1e083d28c8b102c07842538486094a320c6450b3219026cec2450c0e0ad26cdc245055d35ee2ec8d7a899317740dc849f09c5130e261859b0991366631686ab086a0a8c2e185f69b2f09a413b81ee9b2b243c4b8866d12e5364e19b832b0505364603d820b071e00b40464d8f853e17e21a8c33b06a136362ec8d8b854617e26c4c4a70b0a25a26c1cd8304f2198a1ebc29b054205921e7c3cf0b3a0f5a6c3c5990b560f326c2c1fd0119360e2ed83e70b5619726c0c1b509cd35fe15185f6906b20d441c4d7d854a17e26bdc2a50bed20d641a8d7987de20ca6bbc07d014935d624284629ae706f424b84e29ae317042f84d6f80fa028c052806d00d6034c18d82a11a95353e03d8d4e9adb129c2a04d6b838a01526b4c5290705359e20685b49acb14a42ab408580ea02126b1c03500a935862df85f4813301dc04c4d5f803200446aec1eb00d91af637686bc9ab70c3c1114d5983ba01b26abc037013135560f2806c9aa70e1c1dc4d4d863e18046a64d5181ba0a0a6a7c389011935362ed84570d2219826a5c5dd036a0a0a159c3190c1a0aca6a4c18b0332009a4b7c5db0ada228e0de84e8842715940d882129143228c4b784fb1141228e27684f11145351e27689329a8b06d4271449389da124c2584d4381960f9a6a0c1e903ae0a0a0c8c49309a1061e0c38191004d) (q (ReplayFast.packedGroup 6 0x13ec27f892c911f224c44a84f9111d3f0e291839506dd3f06092845e9f7f0ffc7dec46b08413eee021834e887f00dc1a3443988720dcc21f4fb98712022a7dbc38907713ed60148f249f6704847d8c201011d3ebe15081ee9f5b0cbc1194fab822619127d4c4110262117a073c0e7017e0b1c2124fa78c3a1092755c4011d553a8e09680a2860f04b46fa428d9d4603c2061c0331cce025c02a8053060e030c1464fa588de0ea27d1c03506893e8623a83a89f3f040c0414f25871e3c927cec6630cba09a42aec5990be915562aa83750ab93e6e0de84e29f3310440794f97804e37740db82828d671acc19346038c0618141c143098612192a7cac00b003206a2110c2211f2704dc0534f9186b2010c6e74f8f871a047421b4f8d8d521a9c2df8d7e9f1701246bb4f898bf6192a7c3c66d06060c927c2c5970b4a0f4a7c1c5cb0e3513c62788895112213bc44744f189e213f427b892889e324c4278892c9f030e5c1d54f7f8a5215627bec6010cc1382e1ff8e0a9ef710141c14f79872a3dde2c083aa9eeb194c2ba409183fa02427b9c31f0cc91ac623c8583074d17a601685e889631ac42584f7182720592050c11301413dbe202845e9edb0df42ab46cb8226102c21b449389261ac636586b09ed701146c94f6988fe11727b3c11d1df53d9620580f49ec710042104f618bb2145a776c4111dd93d7e0ef8f5d83fe08da7adc0fb01053d660898f4c9eaf0d141f880ba9eab04e40514f538272058a7a8c62d091a10ec1be85529e9f16bc2994f4d8262058a7a5c0db01753d2619c82369e8f0e5c1d44f458c5a10d27a1c6d901ed2f561cb8bd49e7b0e4479e8d469e8314a410e80a51dc2155a79ec0351e793cfe73980471e6d3cf61a384f51ac52f561c88393072a337c5ea8cdb1e7704e47344f398272118279bce69043a375c19a81db04593cd623f843a82ff14a42b9400582fe001402a4f33838608c20a1c14301453cc624b85b49e5f00dc1ce80969e5b0f742264f0381ea3c0c0784d6f808635ba793c38d1e4d3cae14385d29e273c4c3224f29887610dc2e486030b693c9e08b808a9e4b08140464f23806a39e2790c1b9093e05ca6b7c34f1ade0d420f6c0d307d507660ec81ec9e3f0e7c1b74e578146395c6bb4f1d807a39d278dc143028a0a0a72bc31b1cad3c66015803d1ab13c5e1e483e89e2b000c05d4f13827e3c461c180f50c1e0ac2787c045008e0a0a722c13f1c893c3672f80f69e17397c2324f098032069a6b4c33b1ad13c1e015806a9e0b01341414f03862e1b62780c1c51ac53bfe236841e9dfb00a4045420b871e082c01680909df70e3c102808e9dbf171476f4ead80563ab277cc1391be93bde0528ef59bae37d2779c48d08753bc6296852b0b693bbe2e7825a90c7121c4314eed826203c267fc0ad01f633fa775c1a1034a12fc12b4ee9868e084426585709dcf0f741a24ee59c8616d429683829dc7138c2d783e69cf30e6c73c4ee19b7615c2736c5291cd93b7e14c85f49dbb00840d24edb8532095a76cc4130b693b5e734821d014a04dc0998dd71a820cd411a4e378c6618947218e370b693b5618a86d89d4b03ec7524ed38a5207fc2ab4ed18212020a767c6290b693b3631685529cd707fc7354ecb89960d1a764c6ab0d523b1e30086649d8b0c6430686649b6f12e46db4ec3892e138a760c68f0c7d3afe6eb80a3014e011410c82829d7b028c02282829d770f041f34eb98ba21c6a735c02b03ba08c47258237042e35447354eb787fe10826a8c0df1aa13ad61f180d69d670ffc74b4eb18976155a757c02d03fa0222756c1e500d11176329845c9d5702b407f80e49d53033406880269d4f049404b4ea5815a0392751c12f01ea0ac436c85ab1d43166474fc3d308793a7608e838d011d14e629c84249d3716bc2634e9989ae0d3274bc46908413a5602180269d27002c0514e919be201a2747c6650d4912d60b784b49d1b0ce40b24e8b8b560fa2744c1eb04693a1e0b680268de70ce411a46c18d821bca742c4df1b413a0e2088de29d03194c3534e7f81ba366273ec40106dd39ee084808681cf100405680e69cf313341a34e75805639d273bc03300a539d60ee80689ca70ca47294e73843a35da738cd41046939be1ee8d849cdb135c2b84e6b9ca601a225ac4b509a6128a734c21d014d399e01980989ccb01240544e6389b20702730c4611cbf183418c82b09cbb04a467f8003012d38460f882369b9f135c1a84d9983aa079c1414d85806e0d126c1c049014535e61c58d989adf00f46b74d4787220eaa67fc0791b9d33ae2e883d28c9b176c6c145e980f636122ebc3f51af106462eb819089a3175c26845d38ba617a22eac5d50c99192e2ea864a81d301e407440e780f2039a373c4ef1a8d039603c80e4813701dc04d424f8476093a04ac0770129027603b809c812f01dc04b408780ea021a36cc2451c211b26675839119fd1b0636486c08d731b2435c46b78d921ada36bc6e70dad1b2e37386ca8b2b1b642ca4dd5821e022c1b980f09aaf0e7403b8d568ddb17643764dc98bba37226dfc3c91ba936962ed8da48a230a8c28845058a0a36fa6ddc5dd1b75191603f86449afb17646be4d718bb235c26c7c5d91b1d35fe2ec8d7e9ae717746b94d818bba3602079c07f01e503be03f80ee81eb01fc07a40f780fe) (ReplayFast.packedGroup 6 0x1dc51189e30a5228d485b8037142f434485c8a1693c7278c864c6390716080c2ac50bfa1a228d285bc241047e0022413c8250fe619fc413506d871641b2507c32f046d27de12b81a293c7278c4cbc077048208fc4cb80330011278e85f89e303fe283c51590b713ed43160f989f693c7288c1c590bf218a08e486490cf142e35648688a350a523fbc6b28fcb0c6612dc7218d6900fe278a868ca2b1ef228726acc04306ae3562867ca0f1fea27da85fd0bf219b07c404250bfa19242fc50750cb86aa354a85fd0bf14463fd44fb84bb03be068c2aa862d142e28741aa9090a17f288c1c58ff513ee12ec7698555146a18b451d85831f011fde86490cb0fed01be1c581eb005612ec0d18ed3034a05b40b785550c5a42fc00c806ea17f0d642748edf0a2d01be85f806ea1970d6450b50c980ee090411f80370011431e1ad8d52a18b020c0808a0ea1870e5c7e050c1890a425a85ec35707711fde85e83970fed288e7688a228fef090411d87c90fea0ea42e88d9f017a0fc43fb50bf8dda147a85ecd53143942be31c90aea17704ac0ae41e583ca01c285cc3571aa542de11f823b095607cc0c146d58daa15ba841c02b210541fe1ad807303d641fc1de50b5825e0ca40b14e1986ae3862859c4970a123512858c587075542be2058119087942b61ca8581075939fe856806b1cfe01b2856c041007e35446cc8070a1570b8c174815ca15304c4208811101e1429e106808ca14b14a42b850a3899a159a752c4031d4935660158d58a1430a942fa509f899a140284ec3971f41426e266881aa1330f3c3d65097870e0eea727c0331c9d10a62148382a12b350411b5093872611ac1d450919dbe147a707c33d1c1d3c4e00780131e25423e1b483a8a11b170c2f84f33872a3cae2be83aa9e3f084479946c187fe0e641b744578ae215d418f853108ae198235dc0351dcd17fe1ff8f1e860b161c6a342e785ce3b52154c3050bfe0aa4360864a849f093c35d8f2a9f0f3a4c7dc4e87867601347434ee787323b9a6d3c109020e2ba230fc6631b720c4c17b45bb8bf616ec7c345fd89f6369a0d8c5bd0bfa14ec30f4191836215940c846c381a6051a2eac6c30ba9422e2db84ff0ba50c9614585b7058217f419285bb8d8e187a127c5bb049d422614985cb1b51421e34e829f1ac142166d6856ea10707740d250818b7e17c283fc15b046d41f618e8662a0f70c5415b5079862a15ca7e7cd871f9d1e3e39484ff0e791af635e878ea0ef0a542e7819704b11ace2e29076838f0a2435981c6a0ef0a642fb5075853217146d44ee9873a3ba2839c38106ee41c60ff8558a0d716a42604779a0d61de27c1c07f00f63e0a837c5ab0cbd3e0e0ab8f83024541b631c85589b9b047c6e64f8386fe0ddc14b811f04ae3e0c2e88434a0d71cdc20e87868e1f1c443878026a0d304b46ea9067802e028a832c5c31af5418e32b813b08c141866be8d8d00e13cb61ff8f2ca0bf11d41d6505d9af6059a82dc0491b060d3c09283d90899416609c8dfea0af0a5c1295055808601b2829c21d1c0941462d5859907a5413e10b8d50a09b0dec013504b843a3e2a710c00b1c41412601b8e78a08f0d5c822c04306a1410e24b84e0a0831794400503f81b2119c0b2503d8052353a81dc03d03ce07546eb80a89bcf0cbc6f35039823608040445037815e04ac0785035852a094a819c11b011140c60e8816d034140be0ee8236a05b12fc25b85b4a05705346c14fd388d63f4a7b6c3731ed91ac61ca86b0a05315f41d64d85873a3612813c39507554096294838b1ef638bc1c14ee9806e3ba404c5023871e08340475021871217a27e0c47b0751361601b8d85012e0f647e04d6b806635aa1a3c035068d407e07c8082a03b028c0b28045008e364a80dc0d307cd40662cd83d4a02f12ec2aa5015825a360a809c0b30795404609c8d82a01f18bc2aa500d865a076c11b4f45880a11fc7a2500b87123bf2782c04b1e0940262c583b0875f11ec1d750078066391a802c33b0705400e024834ea003032c1f44fff86be1fd2784c00b1e111f2e12687ca9ffb3c240344ffb857a1f1a7fcc39d1b093bd62cf85971de93fde0e180589feb041c7f9c1f3010d3fc61ee89148c6f18e431b84c09f9f10ac2e4863a977b115c18f86629097212c5de84a7177d212e25584af17f121261f3883485930b5416d82c91191211e4248895108e0aec425489590920afc16288a88d9f07e436748919f9e225427988909fdf07fc7bf4fed83f2326a7f5c3931f4922be1f383529093212445382d1115d3f8612282431fc117ae31585ea9167047c17b46cf83e6317a35cc6b9117622b415d88b28d731ae445782c711511ae616082d3114d032635c86ce818b032406280269fd30e5c04c4fe7872e399a7f2c7b509fe205a7f1c11f0c6210e27f0c11f066618c417a4e5d874239727efc4b31c853f76019803715153f6e06780269fb300bc0134fd78ba20962066c0cd004d2d3e5a784af1739025601980949fab11bc7e9c393075d3cae2dd8f2a9fa31b7c368487989ee21e27e7c4ff09ea24c27e6c37d1f9717742ed856e8d7f02b435f4fc9806601527e3c04b06a1220e083808281c723b442f80e31105250e253892a906b20d42eb893d92860fc44a545d78bae0fcc49e4fc58a0e36ea447c88f1f8a24ac27e89329f8b))) (q (q (ReplayFast.packedGroup 6 0x1ac756835ca1b3194c23f86a8a1af12bc85550d58d6a174a869c243048e069a867c35d0ffd431612182470b3e16c426081a6a17f07840e88282a16f031c14150ab8a46150284dc5871fa9419e0a0906701ed3f5e291836e8c8b031c05786448357074c0d54da189b236827b0c40b01e51f4e03c87d29dcb01f401e802b1bb93b7601e804906c50c4610c80a7062208ca76cc1a30f2608da75fc00f1db93af6121824703513a86451835509c5205640a881709e620626d4c1f318ad050e02281429adf176c2ef813908c930de19d83610e1129ee19782fa94eb0dcc1be855894db3afc13e8a41808e395a51dc0491b0604cc72b4a358bba177c0248352945728ac080810d188128ae614810319c9229e0ff84bb03be09840d18243114d0ebe1ca8583075d288e096840b0226191407980170166281c15886d91d412876083808691a323446304a07843204dc0544985819a01c24c1c40107fe2aea4c0cf8b043208548088049019a0d641a8834f00e217744bfcd430b6635424bec46b08f22c424bdc46b08f229d23e8c2370fa2059a4bcc32f06723282468c1f3193d229e453821504320604466c33503d208da453cd77014e08c402281371a811fde1c8839315e51ec610e8239044214a42b987b1046616b419c86608fcf080c31c855484bb0e2c31c825d21911f862ee8352819b3e2c10c8d8320a600f40f581e7019a01941a8834f1bd2034c6a540cd83ce07ac7c58219042a360c19d9053007a01f46ee8d6f0b220d4c2ee84c901991f7e1ae806c8fbb0e2c77247d787363e8a3e9c40306dd1f4606c8ff681db076c07647cf88020ffc61b46b78492091407a40d1a19a03422adc113025a419c32243fb83c201a214dc4151db109761be843a84830dcc1be855a847b17941fd40d181a21ada11dc5cb04ad08e609c80a683df004c01281a081db09440d140d181da08c4119829b0472029c6bb831101a2011c4bd828281db03b411c87b104ba085410c82411ae607bc11b8335047608f42ed81808933173c6d4423d847a1f9c51a41ef8932097411c87b1048235cc10c821501da07ba11dc7d3056107be11e823b146a07bc0cb87c50fa21f3c15885630c1a1f5a0f7c23d047607bc11f829505621f12120c219042a03b411c87b104ba12642aa8241046e0cd40c085a30fb909062aa82390f62085410c86d90fbe076c0e182390fba09042d18dd68fbf08f411d81ef052a0a8c46788a711a2233486284f914811f4e2d081808bfb0bcc2c9c111056d08fe2cc85a9098906066eb8ebc81db3eb42c984a504721ec412e807d093201d410a82191ae608fc04f808301f206040768a0e83030cbc0c082368b2708e43d8825d0932155486a86270c5e17f40e18233042a086432f87d303b6090404f85910b260e1c6a985570a5635144bb42418472360c12080a28b2708e404f85910266375c6a585928fa71e8c11e823b146a07bc14a82a10f8a1f443e687d30fae42ac27c81390fed1f7611e82150432138c36c87e10fba1f7c2768a2a8f6308742948e551ce615cc1188233014e034418f829b1a95090602287b1050508fe120823f014600c400440ed847a08ec0cb82290dfe1f1417d8d490c4e03b415b41818476070c0f78181052a0a8c50387d10f9e13cc3e9497786a60d8a3d8c9771ac625f22fec23d0476434a2c9c35312fd16462ef80d3050512c63178f7c84c317747b0425d92f213ac12e82610b22164c11e8535096225e486744b182ea12ec0ef85550462086436c87e10f7e1ec43ee84b10bf925e611c8a23130225e41c5863920da0df480f8e2b143926067d68239043225ec19782371a820114051497f92fe260c4be8981130925e64bc8fac9303160c6a34979847208641978133025a08dc6a089791f3e2602511c21d0a523f2c73985730462029c068831f1a81287621d8467146a28741ca83a8830308fc11d818093af0e2c31c811f1ba51fde536864914f515a61cf8568819b00f403e8d9900ca03323f1c5c709890cb619682368933126435bc7f713ad126624c8a23071608f401e90530d6e35dc6fa821f218e354c1dd821504320d5c5de8a3509ce28ac3f186d90fcf1f843f385630fbd1f8e2ac85550a5a35c415887e30fc213cc3ef4a178c92208235bca2309321adc82990be8d6f0e2c027825d04c208f411d84eb00de07ac86b8231046e14b410c82b10f621f143f081cb20ea3f5c35b87e30fca1b9475a449994461fdc03a90b70062275c31c85550716156429684991efe28d486c821f1aa628ec1ad83571456138450b857f2135436651a897b1aee028c18d8239047a287485f81eb046e0cc41968a3b1cae160c09e82b70fc1435e2ac823d047607ac7588231046e08647eb86d90f89435611e823b046e434e17182ed0f8916ee33685ba9ea307e4043489580f239f230fcdc50c3d0c9633f832485930b2444a4d5d87163d4229cc36d0a7101be0ff806e850f0d6c6ae424f850e093a845c3891c111de607c8778a0c7121c8314eb58cf6422a737c39d1cdd175e06c85d6891307e4244404b80963ad2758c1ff1d6143461ad8d5ea14f0e3c853419189da0642818c02b206110fe1ce843e9fc712347f14fb3871a3eca844c389011d3a0e0988e829faf0bb48444dbf852e3f5a4f1c0cb0dd112d629784b4932f177c6df45118b8214423fbc9970fee) (ReplayFast.packedGroup 6 0x58619781f1205e39440b04c1b8b0a3a1229ccac500ce01d46688c6701f2047c0888cbd1836185429c8e331cf9319e562809517a60cbc0f88055205e2b7a5e9c06717a6458c253858518ce2f1c7428e2b17913a1630a81091d0945ae78283e306a5458e5628bcc9ca3161c7c04d898a4615ec29f496d89160e1421d495b8a4615e429f4095958a019c8b180950109242e2c285471216184c342867f0cda256c6c4896d090a36f46dc82f498f316142a386130c2a03ec660848b070a44c460f4c71820e3382636c107194131a61978488812b394463481f70a6a130c40b8c5d0b0a318a02ac0331cee015406c81c3012a0572634c1f903ee31c42538c69065e3b4463c848b023e059c0b180d9024a31b473b8ace98db38647978c6ca2cb176c2ba4e51872e3944858916b19153a1629c853e98cf019c8818bd2958b019c8b2808503e207dc742907f22ea2b14197823703863f245614ac583f207dc8038ac498cb31947378c66a2eb07c40fc853503be032c1188ca1042238ac3208c970c2a200c1aa8d5719253a1604281f722ca019c8ba8e8503d607e40f88a0f22f332848618c94a2eb02140fc806722ea32840ef80caa2eb02140fc917522c945de0848426a2eb077c065916b192945ce1b6841ea2e30dcc1dc516f85ea083a8b6ce6f161d45ae2c48f80a2cb45948b15169890a0ef270dc4af0a8a0db470d516583be032c04281f91785450e2578546a26f3df42b951358b12457a870c47b0b120e9a855c57b21c13a1662b81f7158607e47c0858912f2450a6d7c57b215512d62c487fe81970cbc89b406781960ce425a848f22b202140f8823700ce407c0b34be98bb2176c3544be59bba35424edcde7023e3f8c3e8cdbf14f5140e6a88166896b12d428187d1010a07dc62b81f7072e42c462e47d1a2c6140e0658339219a40ba065c50301960ce48ae808503e208dc0e18fc882c3401c56c40cb896a140c4ed84a706721f442478be51cf607c411b8161038645a457181f1046e073c0ed823300ea086c4cd89990506032c56e83a107fe0dbc06380f90a71031e063816697cb123c19c808503e2058410f8ada97c7085c74247d18fa2140c19c808503e22f8c2438ad9006601540e1822f042202641d08cb097c72b640b0c03300a6020c02a80d901f2070c0b08095812a08ba4edc08503e20ce411b81c31f922b7a2f0ce4b1b5d140e8b189db0a06148c5e8450380ea0ce43e89165094e276c5f1808503e208dc0e18503091e44d45e8450397d2148c2bc85ff0a7e140c5f286130bc2121c3554be393b61f448b2808503e2129c19c823703862f8c10f8bc6818f031c0b14be397c62fc424791698a4644d62bc85030a7e178430986aa93b71f4404281f903e20ce45e389db13b22a7c5e1848f043e403411b82331792073c10d828301962f2c89a8eb2a2cb12d45e640cb826a0eec0b283730196117a3e8c7d1096a45928b3c57d1f0145961cb90b1067202148a18adea2c739445da47d1a2c6123419c808503e207e454f8bc3023e1f428b1c4b501062f345e484a70b0e42c41d8836b083a14fa8b0c3670ffd12d619c84b503d645528afc39120bd373e26b8dcf1f8e44fc6a05157a06e35022a1c5230afa150a25ad157096a45767288ac2a2b70a6c07b5159891e0ef28abc1df067245567088084a2a709ac1115151824a058a82ac35920a9453e50e8c94a29b35447485149821a021a89bc1fb046d3d460868f50896b12d489b8339229202148a1914b9da232ba8a4c4b5228f3b445e45145897a172c0d144b5a00e12d28a1c03303e23f9c1089141845e070c02a44b5810a07e40fb81f122822ed424683390bd612d40ef8bc313b62764117811f0c6222cc721821704361a9c30682b7206e38728a0d137178e3ccc5e84dcf89ae373c28e8fc7009a17bc141913f843619542ba513d8a3e147424b84c6812b04941088094a27704940b051398bde038289bc48f06720214041913583e203e43e8513386e20eea898c40b023210ea523ca35148d44be2be90aa9d5b00f41fd802b1df20cec51a8ee51d5944b62408dfc9def00f41fd8ef69adb148c2bc8d6ca257129c2bc909ea25332c48918c149ec3044c7b0512787fe3e9a171c163061a0b8c36c4c71895e129c6384567872a159a21cc11f08710a4e1498282a24b0e4c69b510b8b0e35b26aac02b1aa9081e0168206a0d3442c8345123873e1f4a879c40121e5448606d911f81fe02ea88ec481080a385a88dc0ad01fa039288cd0a91cc203da88bc56d0a2d159e2918566a1af15f486b5115849a444e07e80bea2230e547d0510f88ea03fc68c510d88d64422885c00b1d45442620080ff0841441e1f48464a20b3f5456e50dd88de0e9a0eccd5103b201a2819d0dd0145081e103903288c7177c2ed8462a20716246fb51018afa3f5287fc105084543f6305865ea1f70a7c28b50f9825a3eaa87bc35d029e360a87aceb904ae172c21c4ead80fa0cec7c58d83026e375c7cb81bd132e0d4a0e8c03d07f600ac7568069067628d46c181d11dca375a1fdc02b01be0fea879c52307360dba878c3130cc543be1c983a8a1db00d472342b58c1e0ad2875c4df06a543a61c88fa0a1cf036c1fc50e588ea0ec279ac4051e69438e26b8352a1c3148c2a150df8c861a9286ec1251d553f0e03c84011f85436e30b85469d5b)) (q (ReplayFast.packedGroup 6 0x115c62d85230af615a2430c05503a2075c3338861043a02941108f8b047225341ba85710ae613942d48660929b0d8c1dc48c38442029410e81f103f208cc1978335142a28440c0486180aa253450588611186129c2c285470c2e31e430b8215043228e451b8c9f03020cbc0fd82511901230e0eb8cce90c3282c4a6805503ae03b411c80a7025a230c0fd88611b5e129c2918ace9187199c02a894d141603b411c80a7026e198c6bb804700163e2c6d784a7094a075c7108ebd03b60604537864906c622fa076cdaf094e12942bd805503a2075c3338535043233a433180ed03f638ac60586410c2e3d444ba86491a4103b62bd88c30146218407648c38cce38847ca82291b7a22dc4638673118503b61088523025a04cc04f8d7501da2b3a6bac57b0a4615a453740ed81da0cbc72b90ab0486091430982f299d3086410a8f5502721214005846321a6076c1128ebd0301302e6d784a717a63382567cce72246309a505c1d7141607e40f8894d00aa07440eb8acf1816333c2538ce918f335dc0538047147228dc64f8c791bad33a63338215043228e46558a3715c6327c0c0832f04a2320429f836b1f460f6467486bb199133a609c84851aea43f422f4c818c26185417d811f1981302e56781f9129a01540e885231816129c6c486130c2a32046bb8239014e00c40968e791826448c6534c81842215a46408ca71e462b72640cf55006239e46498ca5080a047c4b64c0b83f201540eb8c0b1aee029c0238137145a28bc64d818118f3076c8ba4c0b83f207c402a81d7042a08645168a2f1936060419780ed04a212946c486130c2a0bec08f8cbc959f01548088d83024a04b45678cc91d4a307a567c0551f16084480881f903e207440eb8523159e129c6c486130c2a15a464c8cbb09160e1421c811f08760f0c6758a7a959f15a4662494d83ae2534505c57b0b0a333a4a6c94d03ae07445058c670a8e021c30b8ccf18f2327a485c617199e199c64f832f1215282e6448dae930b148c6d784af094e32048918c0a929b26144a6857b08ad26160fb898508ae266e5618f2318a926160fb81d718b925360fb805520223e2c22b916318b5250e01e8a0720a628d47c5898506a208546f48d5083a302140e881f9192a0cbc0fb81f100aa08cc11b82150432315c50f8a210a43076c0c044b598aa44ac62e41d1810a01540eb83af0b1207c40fb84b5009e074429044b5896a2b8c052899b1586266479b48618c2e42aa0e8cf19205e43dc0e8452180aa07dc6348521019a433a290c53509862b3c1b38942896b013c8b0445783ee31820ebce7d0c2a106433380550a6a12d422b81d703be032c3208521141621844a68cd1229233a2430c3551b060ef4096902b14562182505c05503be032c5e9852183e207e418888cd0462285450882150301075e02a8667096a115c73e80810a42075c5e986150cce01544a68a0b19a311b4506c3ff083d282e30a8e1b1909253609c84850472050c1dd821906e6118422f8e8b0cbd075e33381f103ee3a6418888cd129a198c63481d7140a33445068a0b030133462bd8a16940b280c502818098d307c46348236929b3d5409c8485008e118c4fc81808a430d547ec44b5896a2534042805503a2037433390531df200f450386631cfa10641e78491130207c40fc91030a423a124a6d15f0109148623b8649129912d604284b503be39f402a81f10a4233448be8e85995644d465b4cd19cfa12d40ef852106be015430a84190cce36242529091092245fa290c0550c2a40447c5821d0a4232dc500ccc90b123f52290c1f903e2015483784a51b1112d673e86150cce0154668835f22be2f4c7428a01096a14848c0c4af0a893a1630a8e1b1d09457e6688e7d00aa07dc74c8e850af6457a8bfc4770ff1457e62a915f18ad334602a8f8b043a33440424fd9877a12141dc837121ce01f47c5804920060d4410a899709aa05cc7ec51638a46458a869cf550272121411c8143001600640238e210432434c0d38283044e0a5c0b25175865e3782848c1df1eaa4044005801906be42440d34457843a39a4500837507720eec0a984570a1a08d2500c21d047208847e58a010ae5439e1ad8df500e605441de4a019dae16b433044b5896a28044ff8ed69cfb39f40424fed87ba439a73ec05503e207e47f681df22ea39f48bec21d046145d60ef8e2b0196325a8b1c2110ad1440e01e8a0700563be40ef8c991452289c19781d9042a08b273ece7d220632da73ecfed1cfa3ccc6574e7d8af6148c0ef81f903e2199c02a91631cfa1b248ba8569042208b41978c9522f711cc1d351759e6632c273ec4811cf9458e29180552022156c7999128a0df28d480881a3048628ec1288c9519320e547d24fed83ee015474c8cd11c56316274cc1f1043a31a41194e85a20631d273ecf551bb604e42028239008a0fa4230821920dd33460fb8c571e663182645c4af094e322a644c4af094e3172633c4af094e32224fac4d71d323f1c2b786d507ce16ac33049f393e627d41414c1b87420dba5e9c61521552b162bc857b1a39146e263851a8a73173c38d41618cc6208204ac1df00564152033c5ab0c7501560428ac500ce07e45e9805519423fb425385851ca232547428e2b192d015680f8067012a2f4c29c8161065e07c402a8e2b205e129c5728c1b15b5) (ReplayFast.packedGroup 6 0x55c50f80ef10ba0e9c490891b0ac628aa28dc0dd07d6146c6a885b30b3e292453883d31fe136d60f58071007a02a40a78e8899cf31341d78c4e8c8b11541f341198232191228dc5d90bba165c2d1851a99c716846da44898b3614ca11ec48904793016107822c9567120c84b4893912224cc49784f711251b3e08380fb1565016602c8084847b1b3c64e40c388ee08f204dc131090a058a02cc083180a015407c8ed1020e026c02c8c951c56338a02cc05901862f7e0ee80ca8187025c76884eb00aa130c0618c7b09562f661e78808818703e41978059180a026c02a8cb51c32122c0b181251e5e32a204dc1f117b2030c19c809a97b30cbc04d41778a72068204dc09b042208ca02cc09700b2020c02a900702ee03ec55e8bd91c562bfa5ecc055072e3e948618b0d162a3de47418b128c6f162c6504059810601547688bef012e03e40838bd900b238ac5f34059955607c431b80589107076c0e782828c6f0e9455584eb1c8e00c4001803517be2aac1b380db06a202f424b824b0c6e29ea05bc59920d5025e05b80971da232f212eceab015a4424092903f017502de7ca825d016e025c5e68f35110632548608e1919ce39bc66e4f3581062f3408380f9072e0e2c7d280c319ce18b479a4f95812e09748038ade999b010c1ab834e979b047c19782030c720bec3f39077141d097604b8bcc816f025c02a8ccc812f025c05b90c704b93d1e6d48c949e6f07cc6314ed983fe3b6212ec097016e09740428daf03d607c411b8339110645e212ec0b704ba025a75ec391075109766d7808503e23b6412e4ae79f2e06ec141499b81b620aa05bcf37016e401c4cd40b7810a3cdc04b80b7070e07c48038f4701063af45734f4783e21f9c2aa8d65142618cc7a34f37812e02dc0428f37228d3d467688aa49e6f3cdc7a8808315cf041c573848b0a260ef27a8c1f1070e15546b286331e8e09765e181f3176902de04280b704ba3c7e4418c9484bb02dc04b81f11d7a452a05bc0971e3e097405b4a1395aa07cc56140b7816e0346041810715a902de0418097072e03440838a13016d3d1e0ef81a30f263a6412b425d9da2025c78f825d18422b6a76cc1df09763b6480b4f3783e23af278fcf1f0106041c5e14f1f9da207c45e48ebd865e0e2c31c87e7023e405c7bf84b914f641dc12c8e99845e38461358e1084bb407c12e4e85821a020a73ec38b14ea2efe80f843a812f025c5df808503e241fa5dfc097010a30145df8d0f80aa32d25dfc1f103d6283c11b83390187020c8618c6c812f025c0618055200e38ac0bb40c380aa2aac06d8e2b17de042475980bb17ea02ac0568485175e10440989118812f301402a80c302ee025c7688d0e812f020c02a8097065e3b440838ce282ef3b44582409781f2025a061cbbf010601540838c9c816f00cc03a80c31cee3f240bb80b700112efe04180551cfa2efa04bc033012d39f61cb832f00aa401c7d280fb161a430c55e90a909022c540598fe30bd60f4a5dfd00715fd01660f880db1c8e000c05e80590496070c0bc81a3177d399e80283629c3715542ab8d65046e08c429590871146145a376c6ed210e059a708c269044525f64be8b0108e62c22705c27f044536be0f58203141d35d60868ce98c32382a66dc7e705621b642968552999f18b424686a69903080c8074c7986fa10f2634c39517ed319e7378b0c95d718642134ac59f962b12573c1f10462084461a83870c8e43045e18c671cce2bac7378ae698cf0e741d08cda986b015464e425d9e8e119c12e4c2183e2302a04bce77072e3d1c04b80d908ce44ea04dc3971e8e026c2339150981700cc7e483971e3e0262602c055179d2b3e76f85f50b82069a562c28313f608d4537c3130ae527ee10b89fa942b17742ec851c86630cc411b4a0b8486091c0d049fb84360a0a4f9cd570aca10fa4cdced115b519e66a082308c8f0d541dc429384860a4a25accb70a4644a222bcf3315c5075e3238e250ce619e440740ed83ba00ac3ef405580aa075c07681dd1e3a37d40a7915481db0214076805503ae414c0fb8c6908ae070c06684b4930b0ce4744490b8b2e16842ed90de918704b407b41f982220572076c0ed03ae02140f581f103f231a44bc81d083af01540eb88c3010921860868101186915a620b83828acf15f45624547856203ba1cdc35f1c7d075e04280ed03e2075c2a3839b19ad151e0fc81f100aa085410c8457147228dc2b48c9e87370ce411941d783ae03b40f881f912f208ca0ebc52303f207dc0f880550422085410c81d70a8e159c430857912160e6c851490b9436324c50c856890c307c464d8a2d145e15a680681808acf266c62e454780aa03b410881d70a8e148c0fc81f703e201d48088d83025a15a42b3839f0fa617fc610821f182d159e51a9011144e159c64c456998b6448c6024567a01a28ea2a3c5690a8e15e44308ad715b213342b348619e663c8c65145698a4640446c1812d0a8e3de489445479e6632ca0ebc055043208540fc81f703e203b44bc8237119a077c4fc89fb030107460ef823681db0154430803d20a637d41838e05140e04cc10a81d107f6075c0768e5b13e5075e430805503a23c746fa814f03ba38420e8c1d100aa21847028211060e414c77c81d70a6a130c2b4898518ce021c07c8ccf0b0a242c2a3456983ee)))) (q (q (ReplayFast.packedGroup 6 0x6a2612c07b1849282e0fe802d141528ce0fe8a32984b00a46124c1d84e2099c13a82731839339e0ff8a329417077c5054c9f87e20ea2519c1dd146531ce1c58d68902318744084c5b843a4292612c24704920cec74a4b878822419a42dc85b058e21523eec40b0d6d12e625c87dc945f28bc5a64a7787ce16ac7a74a379d7610f2271c49d09c528ae25c8fde9443360482184c9034928160ef84bb1c3526c614b90f492f71e4c117451b8716146a4a1c62d0aa914661ec87d689e318546c444b5871a01f4793840b022e3c4a08ac201022a4222196c61d084d03960808ff281af080c19640cd819a146406b40cd819a03948298c6081cb00f427880e51d5e3c740a480a281cb03940668ef909e2383483484b51286315c8808c5a928731cc6418c0d221a31ea28cc1fd1d5e3c740ee89b0819b039482980d700523be4706903920d212d40668519193e33046648c1f01fe449a28ccd1f1a5e34dc8868c4c896b00a401e903d201638146fa8225029201a2066c0d720d200a481c8ef920a6033428c90d70969146629181f51932448c60840cd81ca32d4502803d140e035c014807d1c0a08544bd833b146a03344a1851900d125ee10a80292072383401e8a071df203943ef81e7045208940468ddf0302176453b8a65121625ec8564a0581ae00a401e8a0701ca07ac03480dd1c0a08545188a049363055411b40d7a0a6035c5b284f19df2039406b830716be2cc41cf807908063f5c5b143c1899a12ac1e040e581ae03942788fb520a62d4c4e88f1d03ba07fc51082151e6913c627889b101ca3ed406b8ed91689039607284f19bea425c0a9848f1c5604cc7028215060e00f45038ef91f6a035c278823703ce3072278c20316622d5c5af8b5d16ce03f467440e59f6a035c8298b6501ca07ac4d840e59bea04b40928e05042a00f45038ef91f6a035c82984f114562e1c4e889cf17322e7c5a080ad1d5628a46a88403172203944f080f907ca2e9a515c4f113633be47da80d716b62d7c5158b6089e33ed406b905316ca414c77c8daf1bea381410a8175007a281c7da80d71362037c51b833909e126c60998c1c935f26c44d78282983b26dc4da828297cb100c88d4a39815a445251bcb5b075e2d9a3f1c33f06e20dec2ac87e30aad28ce0158a0a945f19245aa4a29872a0e4c5cc49f18b162e9a08cd05700e1035e04281f114520c1c6fa81251c0a085402a80d7023207745108a651d5627c208cc0d7010a28a47028219042a015408c8a311466354206bce2b01ad28a606b8df50266439c1838e05043208541c390971c56123c0a88153029a3c7404281f1046e079c6718ef5056e279c31f825905e127f61ff81030841279e2ac85550a561312280c0fb1849046602a823d197e0cbc08481f904ba307206bc50101ae015408c89e706ba360c092812d183a3aac65f49e7810a07c44f3832f13f9288601e8a071e3a00ac5058d508233279c19780d7023207c4510835d019a08da510c9e7065e04640f889fd83d608da08cc9e7023e0cbc280803d140e3be406b805520a604641ae8a351b063e2c2ad8125026608544688cb51aa20f9467389fd1d4a34da4fec39513f904664f3811f065e140477c80d700aa414c1ac8a210232341c69b846f07ba0fe406c808707ca07e407d8ce69443140468741199452279c1978501007a281c06b8055025a07e487c81190152018c1248a21042a07641d78a7e9453414c77c80d706b21b244f3811f065e140402a89fd01ba288472d8ce6944300f450389851fc63f84318848d042a3e1470e49fd80aa059c1f2815d08ce339c09283a70b063a9469c41d1867207424f3c501007a281c06b805513fa3c7401581dd01ba3ab41ae89e703e2282c79a8215140b28cc0ec49fd8a0208f44f3c50100aa287464e49e18b1645ea0fcc12d03f1140601e8ef901ae414c280835d146a360c066813311a228ec19a915491a316cc6f488ae8a33018c5f24501a0a607ac76c8daf010a07c44688f47046e0ebc19c8f3712f113c62f782a704b616642e58e8e87cb0ce424681668783160428040d7807a414c78c85191df2281c4a1808509e2070c0f381d51b0228bc4fe8ea301ae028c0928dd7140a3a944f040d7a0a600f428c8ef9140e28a478c808509e2079c0ea8229145e36d4035800f1286070c6c089fd1d4612ac4f3816508ce0f0406b8d99144242b451c43c19b020f942ce85af078235fc262891d125213cc49649e7824a279c6eb49fd946e287c2c08f95125e13344fe4ddd8b02162c6484db5807a3be403e80611b6a35446ee8a37143e16043b84db58146049409689e6945f146404284f103aa079c01e8a07145e28b40c04a298a32021427881c3128600f477c8f1920a602a4092812d1b6a3e5c81d89e793ce3a945144f97946e287c2c089f91f2b12ac84f8a1889e307c44a1803d140e3c64829807109e23cd601e80a9029e08b26daca2d145e40ea278c21509ce13c401e8a07042a28b46da4a4981ee03c408882b089e329246a8859f0b6235ec2784db5945e3542524c5970b461764278c4c509e128ae23790ac93030c5c15b451b8c7244c228ccf1900aa00f482981eb00e201b40078ef9140e260406f80dd0d9236d410a8ce30cca146c6d782b1142a38fc6a885b30b3e16c41e985f511460ce428c82370a9e1a9c233848d02a2) (q (ReplayFast.packedGroup 6 0x398c26f87de90db1874085886c9eaf3e6c1a94f4187fe11ac360841f0a6e3f4a2b0c57f0bca25ca1a3c561068d029629480a5043a316c7e280a70ae635342a94ddf806e0e746ef4bbf8be235c42df85528bab0e5c7978ff9088a0ea2182cc950baa0c1402a8b688bab01545b645d38baa0c9a2dcc5b909f2174a304c6090cb925961c584050c5a2efa12ec0ff04b9195e32b831b08c10fae6c180a3008a0faa471c4fb1e81126e24d8172913f238c15d8908913b16bc2d4841691373e2c10a8edd1b06087422a845306a6138c8024569a3020db421144a1804a05cc2d785a9094215a244ccf8d04691bc627a889c89df1bc444c889b09de227a44cc4fd09ee2592363c6c70ba51bc627f84f309f22262325c5630c96163436986f09e8305f462e4ef38ae615bc0de84e49a7b100476548bb86fa3ba2456c0ad01fa02ea454c0ad01f602ea16fc0ad1eae442216dc0ad221200dc1ce8f5685b30f141e180f485ab0b5416c82e105b6236216cc2d511760b7c45442d585aa0b6416888ac8d9b1b3436846c79fa216320d8c68305820c8c36381b09917322c69e4ec784860a541414ec3863a3b1a750c5071d85232616e82cb1191234e15e82d7059e234a11ec23d16ad36861c58ef283a7074c6d041fb83f6403251dc1bd1d4124f651a8a3a864b0bfc19245d78bae24f2752c4811d4905be25b816e9a3f046c68f4a0b9b22282a794c13b22393c5e0ff90169d6b0a3c75a40cf819e3c5a52bc09914ad3c4603f8f109af32fa46bc4f1d86fa3ca278ac60907052ef65de907d014d3c2e0878fb880a33c540284ecb88ea1082752c4051f1d3936098810f08223c2c7cc4df5806e194c6efcecb0add37661cb8fa49b870e647d24d9586aa0ef26aac0cd175527f66ab8211130912e625984b882df05bc26e84a292ff18b453a8ef28cf339cc022821d062219e24bace7300923d024acce73014a3daa49dc35b077124562b786d51c5d0a762d7901882bf057c14e8162921b0d6c8ac49038c2a1874650490181f2402a47fce7b19e922de48f882b07e62452336c66d116e240c3418958916f19ac33b89008cdb255447f866d12ad01ae03583b3070a209e1e787f48c0f181c15b4503821a3fca183c2170436140a035c90d00d60e1c1c2821112ea0c1c6548ed11aae2fba183c975121a01ac1c383851df20c1c6fa882719fa30c467a846913f9209e77c8125104e24ec45b48279df2209a4bac055121924ee75980f908d20ffc1cc83dd07f23934226493787d216bc272490d80d60e245ac80cd163608446ab48f9879e130c5a7891891ef033402c48c58b8e370c26348bf801e005c03648b79d563112413cc3f1d4a348a008c019002201b2326c5b307d1061e187831b02c901ae1ab83bd030e411c0de85dd06ae010c1a78387070a123c242882700d60564462406ba08e0d5c021834f091e12143268389070a0e1c2ee81bd030e209c035802b00e207ac2619061117222dc45f88f7079e247247bc3cf09f2246245fc3cf123d22e645c893b126619dc47b48b9917219cc3448936917323e433788f4916f31745d081f71a79209e0f880df02ae056c4bf8d43063a0c542ce85ab0bea18ec17b8257059232840c4c827031236544ba8f1c831319bc33b866b1225061e1ab8043069e0e1c1c2837106ee24346aa802b1c2a01ac0368ddf01ba3764187831d062a0ef42478157090a41844cb8d43030e009c2ce85ab031218ec17d82c9117e328445c88b6921b24341ab8fb11f9123160a988c49f93089403849758d1219cc33f89749f63243482381bd0bba0d5c021834f070e0e141c480df1f620ef4247848502b625fc6a183150b3a16ac12c863b22dd3ec60ab83bc921b0e141e78357117919362b6864c918f09d42d983e6918b01c4114815c917319bc33b88b8916f22dc462866d118d235e46b890d059e239246bc2d705ba235a5a7cb4f094e12ac5a84fad871e36227d5c46922113e8e0948eaa8ad715ac0de84e29de718b47794f978216449a7cac8730cbd3d3e11f8552849f0b1c1274f4593e63e0279bc1311f553cc608d8fb09d03121c740487f881a103c1be86531efe155c2b786291e610a7614e80e090e70e2c7a2403d807a02a224fc1b9093e139242ac0cd012d211e43f887d0ce221ca164c8470592215442682bd109d215616782c310a93cd65b580ff16653c9e23888069e3b19a43f84f1983ae204a251c52b0945372e2028dca88a311441c14f13871618b47bf4ef58792033c05a4091805a024275dc5c30be93ab61b191709d2b015404c4a2580920d424f2c11b041502665188a25142228c404c89e50105289604c901f1d1d2796080810d13ca1f745124e8f848a090c197820305e1026604c89b50b3e16cc77d8f6702360f544fc82430f9628424cccfb5133102661218d911c36271c04c8f79139d02666c882431c36271c0ff87b1135a02644e9858b1f0102666c881ff0f6226b41cb8ce7131200cc04c82110672450270dc1ff03be12ec0d14e058c7210e2030c20900c1375e08d90228fbb044c3ee4db58a520e2c7bd4d1f848a090c1008d1e9b13043c77e4d818fb61f2415d87e88f6f13cc27f87b69a3f0cbc17842f984063eb2030c245048618e408f82f880b7018402d80269a1f00a485347c78f8e1f6416387f0941716c42cf8247048607f40168a0b0982) (ReplayFast.packedGroup 6 0x131c68f824313f22844257824d0f990f560fa90d680bf017c1ea87e480bf017c2af80cd08a237a482385a713b2190c8248a188c87025c4e345a780be11447da903d03e228c46b68a2c88a3169c1ad8d5308a1169e02f855f019a09cc13885a71ab2077441e835b1c7e088c1de82350d422102228c59f06b607ac89e83bd091e210202fc3d50132017c50f424789d6025a02fc3d5019a017c6a983b9071221ba02fc64308fa16cc2cf83cd07aa16c4139835706b6139441e84c500be38ec228405f8b3e099c1ad85f70b6209cc1ab84e508fa03342d682470492016404b8387156613bc032805f0e36155c6d5855288a3273c4e389b3139612ac84b8529070e1df438984510add0f5602a89b5146600a4357859f0b660f542d88535098e27e425788088c87220432189b500aa1f92321c5ad1a3e167c7da80290d5e190c2d88845098e295c12188a1192a27fc527824d095e187447248a19f6a295c2d68d1f0b3e00a435786430b6221142638c250b3e16cc1ea827507da22844948a5d140632642b4c475021615a2494c3dd148a28fc480c46f11a30ffc461c10b0841228649f89450a762502422cce71416295c4228055137922064408a27118e333471580cd118639bc4d688a113b9230e52289b9114324047594881918e333406685b10b3e09cc440835b09ca20f426288a113be292c7378a72914303342cf8e2b00b2425c29483870aa6155c247908491030ef424588a1077201ac44048a194e6299c0848eb2907b339c0ee883c91030ee41ba83bd0b6216b413885710ae6198434c8235118e07ac7dd8dc890fb04b4734487b815a448243cc3fd08020ffc4f682450492230a43bc275009239cc468487586b645a2438c481027237f2437c0591395211e52b90211411211674a8c1c9087297435d8a449083167c13385f4907f14d43f2483d805643123f2c099143d1f563ea82bb0fc900ce01983971cee327c1a2477993ce130a39ac3130cc11ca63058d668de30774378471b870241321bfc37f06f2009a378c02b1c4201b213fc27f14810176197805c8d7b03fc07d8b928acf1af43784445871e154a149c10b192906ee1b98460834b38c464c418d994232642398c9481c70c3c0dd8292809b0134875406390aa2e8202ec29701c2111414b82570b3a02d42e780e302aa415c0d28eb900c60174194883d031a1ce439b80268a3f0e342f44445888a3e940aa851f06e6053c079451f8122415a28ec0cd10aa2c9a222c29704ae173c2e285990b3a165c3c99057034a3e94121815b0652053c0aa833911063e64330851f1a8607c422288151c5906967d28297048603e40d2851d20ae095c0a785970b9e0ca4441851e8a3b03e428e815b0acd1b9e59e8b6d020a2e322b3c0f91362140228fc0ef1d7e415a0d2c0f902b614744d88fa5034a089c0ad8329029e0ce428f8501907e159c08485008acf20fc79a451f81f23d840798f9906e60df471790570776029c28e857303fe025c28f810b192a32843588b6e8a3f2dfc5c88b8b17262e3c2c48a168a3b3abc82b40e38e0e038a224c101021a30f220ecb6d021233820cdc37518f1038e82b815b0e36165c12182970652220c07188bf01c1038e1218eb91f4a069438d85970b9617142e786e70a3a053c19482931f62220c19c83bd02aa3abc077851f0336089c10b8555012e038a0cdc16d1d5e08c40cd81ff004e112439a841d0ee9147e1218fa50e36165c2e785c502aa3ae40d286e70a3a053c07783290526220c19c83bd03761ca471081ff0ace147a373c15502b626c22b3ceaf0dce3ec404b8449167a2db4082885c8a3f14742ba8eaf01c6147c1498fb1012d147e53e8a6114f21ac452a40e3967a2e745cf856701c514760ef851f0a3a06743bc82308d4717642ed86a2903712ec28f4815908e2054340866b10ed2056440868710e9069627586b303491ede3db8815108213cc421481589fe21e23dbc84510fa13d443d47298bba06fc19482928dcf176c1898292834b1edc82b86e7046206940ce8fe50e511ede39486e70ef21edc27f84f710351ede3db87b88ef30c3c2ee81bd05251ca60d2871b0b9e2062373d057032e069414b82430652352c40a41a5a0ae0a5c0d281cf06523b1c2cb82568d7b1b9c49884f9125d06960d284a51f4a0ca40a781550d7a0dc41b980f30e521de241fc10701fa371a394d057052e06340cd84ef0bba0a4c0df8729004d1de6252877920ad20f614b824304ae03842cb8d51107705b4841477986520a5c12b8597052605b484180e08e53095c2ce80b48d7b415c25284ef0652177414981bd046207fc0cd81bf029e05b44478eb902aa3abc19c815b034a13ac14b83bb1076095c3c989b10b3a16642cd865f09c23a1c1a480b51f521ca435e84450ef234e44368d268ef3211c2bf858b1a2d1ca62538c9c8d7b041c08584a7171d0696252905709d63ae414b8015001a007c03d837706fe3e0c39481a5044e223c27785dd04ae1e4c2cc843d02b60ca419c83bb0ef20a4c41d865f0d7a32840838b929077137c7b583608e531cf427e87288de324b449484f3125513be27788a112d21bc44b3441d883a1dea2b4c1f50c3a15a2224c0591719111641d844510de112443b4445888e1114438483b907a20ec221883e9f63011c10a80a89f4b0a5c18682571f1f16641584f6b8382))) (q (q (ReplayFast.packedGroup 6 0x2cc816402d897600b40158367050a1534704434f87262782142c5c70a9e15343948199002600343018a0f0c7d00b60cc802d050a0d3c34d87b2869f00b43928199097615242a682670c0a0d3c2e9840c869f12dc25d834f09c118165df8892881b26b46dd856e805b0a142338729005a12ec309840d0c0a1b348778d208c0b14d420680990e5200b400784bb0c091036142802d0026003425d85490a9a184c34e87131056271c4e4840c9057119c8bb47138d3a0a1439484bb090a343234ec2850e5200ac01684bb0c261a743898a5f1a420d3c35d8cf2869f003400585490a9a0d3c802471388ce3b445c68a0d17290a16394802d09760a14389882b077a2e0a415c3bd1da23432389c2850e5200b400784bb0a6a026438986058c0a20fc4159111173d20fe5c6882b810603e477689308e27184c3668b8d1a420e4c041810719c20ea431784731a591b367688b9508d6228234ecb031da22a4a2e9c00d0a9215348028fcd0ba5181639285490d9a15ba2e9c00d0a92153443390050c0a40b21dac69d0f990a16394819f097615242a6854f079e20fc5df90870c5e0a141da8c95117a236c16788f0850b15342a487250e520f3c41f90870b8e12ec2fb8285177e199c389862f0ba61ca401683cf033e153c45e88db11e220ac16780b901062daa2e9c91d122e2484478858108d60c0c2e9483f8e52066441f46cd8bba004c00685490a9a10361c18603081a40b21a7c6cd069d20fe1e7888d123a13fc48f47b38f66274c3ff4729833225dc39489cf1126177425b85c70a9a27641da883f1c8600342a48e40939f273c2ee89d912ee004c00684b70a9215342e38383076a20fc72149cf93b225dc312862d0e4a004c00684bb0a9215341c183b50ade101c41f89cf20592766009800d0a9210a24e9c4ff1001273e52a8a7d075e29e24bbc5c70a9a152425d800d0056099c00584b71cce1b3472185dd12ed1ca631684bb0a9215345df472584ce18042ed819f005a004c00684b70a9215342a785c7205a1ca41c18413139e38bc392831d0332153c11749cf8c5e18b4349812305660b24280808316ad270e13b84e50da9219e006800b069e0f1c6b447298bb61ca41c146cd8bbe181443346c589ca139c24e865b0ae5191602181bf09c90c6e150831a8b1b43540e643238d060c8a062c0d30c89016e15080c500b60382193c28b064e1b142dc41918aca0644366858c937b3c141a949b981f62ce24dacf0f015126ce2ee81bd050526b62b781bd0ae5269e47a8935058223b21d6c3970759268e294856e9333162c1d6498980f243ca482c40121fd0c6e0d9831a91ef25744af867f120922ce24686aa81f722cc07d88f71561254e4cc8da0925f170c82e48f791ee03ec49748f781f624c408380cd11ee2f346aa8397012e254c4c44999945635724c4cfeb1bee32644228ca0876f0e14245835b076d259e2ef85dd069924be4978c1492cb425c02c492f9c5624c2459c931116603ec7158c14916703ec459892e92a742c42c0858b193a30a46508945a19a3c4a459c085020e03ec07c8c1103e222cc02c8e471fd601540188f551889250604980589167036c7fb838b0c720cbc459893f056e0c54116493f8b5616643088e9e926303ec497c109182d24ae1c38556925315242a6838291cb0dc4009808c918f189c31a8e0e8a7f042c30e842506da14fa45dc3ff0c2a3bfa073c0ad0802039a31ec6030c79116622c901a916f0adc17a48a98a520e1c5df48a1a11e107a378c41101e105de0ee86f1002205dc038489b917621da440c90312a520e6323883890f3220c11a46978d2e197a43bcd8508ce3af2437c3df06a5219e1e3902c908b11fc4b24843870e35921e8c3c307a1210629490c880a3036c060817900a102961c39097077208747c580a4907b11e4804483983fe2812419c587075920a66bb804504620c44441442f80ee306a214c42f08511a3e3478f7c8f9b0a7c2f94725862638ba18dc31b216d17162e28eda84b3171414c825881ab03547ed471b818a0172389cd7d1af616fc35345f58c1237142ac45b183d64152090c121204516b61b68469083d11461cb8395165509c619c8e8084cf017c22882710b62114402f859f04ce16cc13a82430e36347c07083d30b5a211c64e80db049a20a22d6c7130e361b843898f671df6081471d88c70b3e16cc1e9838904ce09d402f80e11a3e40842d6848f02b217d431f8237116e279c28985548e371c4c138845100be167c13385b304ea272c1c390c1118e270c07083d301b620cc1ee89b90c8e425c2fb89c7091e20e42f289d28b63269c4cc898884e31c4c41e83871c521c6c41e871321820e1c2cf85b307a609d4133805f01c202042d885ad04e2092404b84eb0bee0eec233848f0cc21f3404381f1108225342948d531aca3dfc2b7833b098a184c31f834b0196109c6a489a301b61c92420c4eb04e609c41118de904660564434886b09e6219a3e6c5b10b5a167c07c8e8f0c7e140435b837d14ea154c0ff84c48e3720f438990c1070e017c03e9097077238ac233871b0c8e1f3443c8109084120f6389845100be09144d380db00b222a471589ef14c62e1c0848eb314e11f3642189a28e37017c1b1889b10ed10ae21583cc8e2711443f2464389f220022d3c93f07e62542228c055136a16c42cf85351416) (ReplayFast.packedGroup 6 0x1c5c29d81910b1e1bf436882290dbe1c1414585b882f70dc419d817b129a30da0bdc33b067e01b46e487170e3207740bd84f309da1c74170871482f7033403681dd06760cfc6e487210e320dec1b8801302f6089437d808d0ab214f404b8b9c82f71c5c38c837b00261bf42b88565012e2e7c79284c31a7614ec38a406d8df21c84036871d0e320dc419d8eb509fe1b6c375817d0396013c42b83b902f60d8a0bec0b90cce0cfc19d8263035a06bc25286fd0e2e1c8c451855f1f1105ee75a86e50d5a1b8c36984ff0b6e0a3c05c866706e20e9489983b90d8e163c241855f0a761c5428381ef0d323b1438283230e0101b605c866706e2069c275871900da215c1d2913307721a8434a850b0e0a1c8c181871680db13ac37c80130036013c036850f0a161c5438b85bd0a7607240bd817d0df61bfc0d8817520e906c617582e50e0a1c0414482ff0361072624981c8834f004c00d833b039a1acc37f86f906e20094009801b06761c641dc836300d235ec2e08715034e238a252c33f067606b40d786fd12de1c5a0e5c28f03961ad475a432385120bfc1608322860717ec181864a88ff397c35242e1867e12b213ac27505c111660668ad4887b0b5c46443b58b7e0ed221dc3c708b102e630980b887eb0e746fa43c186e621fa170c26d22d50b361ba8f1c8597285471f429f871625fa115c47f1b9506a61c58cda82f31764485414b99ce39aa050c7dd014102e61e0856302960564252815b1dbe02e439c414b80c6004c00d833b029623940bc822b02aa44cc034835f07e9052e031843d05960ca42b1829f0296157434b414b8ac60dec1b8833b0296089c2b885050aa6158c0a5822b065e1b34107414b8352052a165c79f0d021e520d4c5631dbe06a20a5c37b06e215641978563053e10f41bc802320ea0b3472f82cb029603dc75d837906e20b82165c32f087a0dec1b885590ac641d41668e5f06f210ec16542e1886a048a166c7510eb20b7411e42cb86f2008c07a82cb047a140439542cb85961cac166874c85970b84165873087830f0438245638e3a018c33d8718887b10f4390856300c510f603184a50f1219ac3c043c18642018c1e0843d0f12129619e8708887b018c252843d0bc2170c03186830f01170e19e85c30e4e1c941e64727867a10b4394443d81f2018c1908727087a0f02393c0630d060f3c3c040b98eaa02e4393443d86f20dc419e870908791296252879b0d1a1e42252c6830d0a1e320d4c025002612940d445e18bc2018a394c5c307991c96031837906e20cf43a1843d0cfe1cfc384c5c307a51b360128013053e2b3a12fc30f14dd07363ef8c368393073412f81c88857172421545e18cfe1c722c6c5db0c02383a2b1c6690e3912b62e084c4894b14440d043c187821e6c3cc867f0ec10fd63b487750d021dc21e0c3c10eca19ec3b143c18d121a0c3d0439b9efa392c28686d4855f36dc2a942579ada2e9a0f7c7170ac61c8a0bcc3710026022a031c72506f60dc419f801300360cec0bc806301021abc046808b207217a47928641021e328466181ef06c2013c3ef883f019a1ca46e48225105615c401b8e790ef507be26187750ed6187464584ab191d018e0f7817910b61c94009801b0676095c61b87df019a018c0e181dd055e3e042c086cd19223fd465042af98062f841e08bc084af05e41338725003639cc02c8c3706f63f2c19f801300360cec3ef8e6b1b921f8a0f7c33b16fa05e45d0801b03de2cb40668e73153208567918ba683df07bc42d417990b6004c2758215012e05e479281ef165905e60bc80130d5e40e465086410e4a0cec38483710bd2004c81c808b0d5e006c72c81eb079e094c03487890eaa0554169875e82f313ac42d8215012e099c392837b0026006c19d8b2d13aa2df45d2817903e2215c0278e5903d601a406e843f0996095c8978ba70bc215c212bc02500260cf425284af095a2d540d38acf19d61e143a4828f0b1907be19d8b7d06f2175443b8b9a82f313ac42d8215012e2cb40bc8c0b153105e60f784eb042a025c5d28025067a07ac8418b55095e1d3c3a581790efa33ac3ab41ef842a13ac42d8097165a0cfc009801b18162a640f781eb098e01a42e685c1046e056c1fa41ef8036004c72c81df097a07bc5078256842b006c051813304ce1c941578a3d003635dc10a833f067639cc27480cd140e350471e42af90ce099c3928371067e0e6c26385e903be032c65082af13aa015453f42af8036028c09681df01960abc09980cd0676395c19a88cd033a0d7c3ae875b05761d4a1cdc01b1aee085473980a302660334503833b0b2e17046a0839a90cf006c051812d04ce0dec1b880131e4a3ac44638b6710ce0212463cb55117b03ec041486786f60dc40f881f30ab2328451e88c68fc715c411287e290b71c9465c472986e20cec5be8af91c1a362477e8cf90e5230ca42bc33b0e130d7c384483f86e22e847068d891dfa34b4625872981f2046c394482b97e6039c5d9477b98a2039c699477782363ee2073c0fd01cd0fd63bd83f50f091ca60738ca087eb0cf419d83f507de1c9c80087768e4b38ac389c3cf0e151b3602c81dd04061f8a34ec85b05760b4c42b41f798ba07dc0fa8b6c8c0b01fc2058c728ba70f3c1e5454988f22baa270cfeb17290a161c3907084930e1c70440b38492)) (q (ReplayFast.packedGroup 6 0x3bda08bc00916ca045c799851a855b044415680f2822f157401a800907de12ec08b81ff1286351c2c18b66822f3d1408b800921d22c8a1f7c11700120fbc7918033164d0fbe0048b61006a00241d28341099a07fc1ae83ef20922a021f7c02b14421ff2071c52d01c5045e876811683df0ebc5cc4117819a024201ac03503de045a01ac0351e020fba2aec00916c913f62c58df687df0fbc0f7809087df13f401a84eb07220e941a0835d1ff20ea41f783f110021e9483287f489fb07bc00484fc8a3700245b141ef83de3cf401a41ef8a36158c16281ef0aba00d22b1c1ef18be146c72880348abb4124630451b83de157224cc21b0506354485d43479f1a3d22146c1f103e60a320f7c03509d60e941a0835d03de351c2c5808301f203ec0838827081636845e68ca0852b123428d425984b21aaa146c5291e26432465041ef806a12ac01a84eb074a0d0402c84c3019a126201ad0ed006907460569112806b074401a811683a300d40f78035012200d400483911f4213f45ae83911f82074414682951e8a099c44d8346852b00241c883ab052a27cc5d144fd819a2c6a0e8c0cd09fa37640e844fd80120fd2146c0cd00120e446a38f330b123af4233846f0ac6159427e828c8acb00246a385891d7a11bc2b18f331aae226c1088985174d13f620281eb019a099c5958b2d1c960ce44c28de321b213f422e4563819a2c944fe8b9a806b0e442b18035068a3af41f880528ac721541c88fa115b62154042805515c20b94509455d958603345da453d97fa160c5fd453183e62f0a286c21d051e3b5a27ec2170bde1642268cfa117150d1e004834687eb3fac592434793a22e9c4a980f90226047c5a086bf16dd0a5600485d511362e5a146cfa11645084e1a3836e83df00245b041d180122d7a08bc00916890246543800983a2024408b800883a30244004816b8d5e003c1c68fb302d3102c14641279fd62f2a064c10f1d5d0246048800920d243a45e440918012043c77d809121d232fa048d0e9094a43a444d85d5197500268768009024e0322004c0c9074a0024876811d1f6638341a08a9f02d21162004c0c9071a0474048816b072207bc0e880090902393a004c4fd015a3ccc0048c8483a307bc0b580c9068238347d9811d09fa14d41c883a503a232640b4c0fd02d107be0b580c91c1a0e440f78f2b15c507be0b580c9068238347d9838d023a13f404880ad0a6a01ec2af81ef1d4a374c115842a83df2b34004c0091a8d074608e838d00f63a9414a842b1ba505ae064816b1f663d9c64e416b81fa032408e8e0d074a0d040b4c35f0f55049e7068ab08193143487480c9024e3ccc1c890b11a8e17a41ba8a0b03fa16240b4816b1a660744695416b9f9607ba0b4cbed03a22fca093c0c90bd20dd40fe90e90a1a459c60b839109fa0eac1c890b10b12049c6968d2b07ea3482093c1df1e92349c44d8d32819343a42868391019227a44f58f332162310461e8ed7175a175444d8c3a819343a4286839101923cac1c890b104ce43b40938bed019a2c0a093c4ed134a2c1c76b8aa4819314341c88f2b07220eac28690e9015a3164004c037072242c403c80091e5e355c21f816b02d2049c10980c909a1145671087de8a1b43a465f8d91074a0d041e7850d1ffe00a47da9039187e31ec51c8c9c8a1b0f3c1d28fff00523ed40669039193a039c84e8bae8a132aec7da8c448a0b039c4bc825c89fb04a4797440f821e3bb2071c40f060500fe00c803f01c60682276c0cd1791134e2078531060512e61d78b92895b14a476644a59e663302251cc89098612661b087fa89273ed45b04447867a10da046c38f040a02344ba444389a6128a21bcfcb1ace0c0a218c2030c4e3dfa009c0131251016e009805a8857004c31e4429802610a2204c0131d510fb60098ae68707004c38d40d5802603521bdc0131b690de600984b886e3004c772433f8026409219ec0130c050cee0098f7a8647004c788430380260e0a013c013004d0bfe6f88e6285d7088c13e805d206109062038409205a0902172c639219a3af42338e7c85c3412404b42d183ba03340ff84bb1ebe08c441d8d5a823340d408c42c58a523ba214ac0351d4e37ea147c5dd22c90236739800b0cf202341ba8fca85170c4c3498f7c8513194c20642639e3626d2121c1ff1c363c5c0ef821d12f507be0fe8f3e839b10147b441cb8b1237e20e4c59d082d06fe0da85091b7506e631690cd1cf906c630e8904835f0b1c16287ae835b0a540cb8498834f004c0dc81bf004d0646009831d15cd05f64498d73111d05ee0098e2f1e2a198205cc81709fa2072036c88f1b76224a031c3ff06dd009619986aa803709ac14a82ca80271c2c0c8817b0e0a1c4c036801308621c2a009c71300da0de41b886f5086e172400d80630c62188c01286ff05a2099c009402580da1c4c311862b0c620cfc19e82430b6a09bc11d40238c0216fc760401b8e2205ec382868d0e31004e01280230026006c387806d06f20cfc19e858d0b6a1c8c6f580b9193105ee19c806d04ce1c2c2e4858d0e4605ec0be8710832301b419e842a82fb01b419e842b0e1505ee03186750e3102e60bd8441088602e4386417b888e1bda05cc33d0676034c1f6406d80da1c840bd81eb10ae13ac05c87190cce0dc41d283b90a26145428687150e3a) (ReplayFast.packedGroup 6 0x35ac049809685db0bb41a7904b17910d3e768830796ba424c176830720222d7a183d09d16350bfe6b58b1a85f3003454342ed85da034465242ed9da20c22006c0cd0019079e5c185e51711051e2818c94826b2514025412b803e1282057c08516e5019662a869116b100367da800c803b343468e8d751a29003600e88410019007634b800d003a14a410182f9141e099c7e58593042e079c6cc8d5109320bfc176401d9f22188a006c00d0c962d6a006c0651082003400e869700ca18142a4400d8d2e3e4400e8b2700ca181429a8099001a04ac5b3834f1649007603288410d2e14d404c8065001a0e5c3028f910256007442a804b1fd613f4643404b86d2021200ec4e1015e0eaa006c0430a520dec794801d001a007c0a380dd026a012a0a3ce591f96366456289fb1ed504ae256848d0c5a0ce409586ab04da17042fb412b895a1234316833909661aac0a385c11af63a32032c0650a6a026434b8f910a52080c17c8a0f1f96164c10b8d511b320bfc3118491079e3c9a032c12b117a1a5c095830710aa01945dd8ff517ad019629a8099010a07c40328531176e2f0430c858b20be04347194307860e427442a808506d2430c63f4369872e07cc31b83aa860f14d404c90cd00c904ae29a80990d2e14a47e5812b04060be45078593042e079c6cc8d5109320bfc1018593141e1a5c7c8862305d90bfe2948fcb04ea04d41f184dd0ada012c232801d06e629d431a843685db3e446c6832f092205941e786c3106904ae34b812b06d20e4c1cb8b25163a2c8c23a841f0c2618640eac271165904ae3528f910a523f2c29a809903aa0bb4280812b16d634f459942ed8672048c5af8487060e384a0eacf9116be3a0c2238e8302572d741d580af05da2e82057c58b16cd019603f85930a523f2c7c880431e9207546cc812b015e0bfc11f849b056229240138a7500ca18a482284dd22b5111e5b68b6b088e3282352cb5716ba1a860858eb28c47080c2c98a0f201e41dc3114699963e42745b946978d2e03445ac8c550a52432406886988d2f03443508a1b0d2d1a8606884eb10aa2d6234bc26701a20d7465186a104060be450781e709322f1434b87ff0b1632942828c1289330cbc24c46a196b21a645dc909d18d51a6634880848d2f427467946959b7615d2348c1f3192519e60688ca2861303445ac40ed8dae1bbc184403f83ba00ac01f80ec8967086c32a832b113102ce05984b286e30cbc640819706e1164e10d832904650dc6104852906e218bc20682fb05e6193c2c9466b83fe1ec231ec46d1d6d0f0629483c10605188e1978203190218bc11f85fd8bfa29ea204c5290ae205fc24f86550812352a2eecdf10162009a24cc1110931152607d8bb50a62021a24cc217093112ce1c58169822605a2223c47913310d0604b8a8085ff15547b68f4285db042c2a442c583d6357c0398e4b142a037406f8d5113f60bfa121c10b19d1034612182c51ece0342162c2c50012090c133808d178d0b962388916858b0b140048243071e08147bf807b1aca171c13385290966111c77d810f0bba32ba162cf67048700241a0852905ca07fc17682c5164201f410e817f048603441c58f13067e00cc76942ed85ca0024294863d2192034431182e50a5218f486480d103be07fc80b8e1b05da08bc25d8c811dbe445c6ef462389d6090c311463d80123c7a172c0090cd614a413382e52192034431e82c5164119ae29482e52192034427582670c7a025a172c2e50012192e7a3914e8c7b3f2c76b462b9aa201ca311c0971641180e0828b368bc3396c60a45c38276385a21bc4d3086d03462e185351da203422eec009182a3e8c65845c3801232ba2dcc89d082e167426240d1858a03422b2ce6f172907263488f7c81a315945e780d1071e14a403d85650b720c0c1a08dd71c76422c6c88ead0ac63eb4222833d039218fa2dcc009178d03462b280d1163200245908387164e14a41a083cf095620248608e090ac515962b2821d0b7235dc053800b0b860e247dc85d5829a0eea2e1c21d1aee00c40668e47152916e60048cb48acb15941c7820512e9159605282e481a307fc0684563881a08fc019866089f31ee43da84f90f750b960048b5a81a3002406882e5165240845f342e59b2215748768a8081a305d400487b101a240844238a591e7d034610e89cb139a20a2019c2771b761b52004d0ed00121594019803580aa2b82019c0330012159417280d0806700d401990e90b7100d61338009006a015487485c30ac601645328f3d1a5202140ef8ed703e234bc7a483af1a61158e8748bc9006a07fc2b180f91a8e099c45387b11d7a119c65e8f790b1634cc53483391e920c6e0b18167063608ca2e1d0e90aca2a9401a85650012015458281ff114e1ec45818f79160d16f61f689b48b73159456d41a7834e13a22c7c109197d159600480cd0aca01622c6c6dd205d15962b1803503fe00d40ee80091a8e21542c58a0f1e9231b22b1c0830011146e0848c7087df0e2c85743718412403a004d0ed0011045e794833917d207346fd90d9026a17bc4fd859109b23dd2048cb1b1e762d7a004c267006a045c00483711b86024428d83ee86e300245ae909d06e115762948fcb029512b61c584ac8a373cbc7fc812507b239245af4371801200d408b8a8716360dc41f7cb1b136e))))) (q (q (q (ReplayFast.packedGroup 6 0x237a0a5c099148500fe0b780050a52052c01f8653081a0f2a081cb691846040c66c403f800a3fbc00283cb000a0ddc0a5816f0c86196c2ed81cf0cb240b40f083650aa212dc0158529007e15c424f864503420e0c1ae8f06839f00147f780050796073c2a887b0839f00140b78365039e0e3c6c780d106e1073e29481ff0452073c770855486cb052c7408005079605bc1ae814b06fe3be41b245dd845e085c288cd7100da07221b2c00506ca0f2a224c139220d0d9600284bf096e052c1b2807d0a5210dc2a8816f18b606fc11b436582de0d9400283cb06ff0dfc002816f01a2064c2888f7f071e0e2c1bd84fe86ff00141bf83cb83fe15521bfc00503fe35c47bf838f02de03440e4822f042e01b2189cb691da23362187c27706260c3c34a427586fe0f2a0a5c00503fe052a0f0c02b03c2062c2ee90be829700142948fcb029609d21b8c3610f66072213ac00502de09d42aa8f7f0c860dc472f80d1071e19ac0e4833906c23c4c22481ab0d6606f21b8c0d102de14a400282751efe0e3c33581c906720d842aa864300660dc418c8de1042e1acc036451580561452321c529081918de6c8800489ff33e47688b7c88930bcc18481aa84eb00142948fcb029609d201fc00503fe05bc01f42e599f2424c6804275800a07fc0b785290aaa103401986611fde0e2c1b084911b0e0b92006c00d035506f618489a7032e224411781bd00d9072604b8b768357325466c9093193105be002853509fe18dc3f284d71346180429486d51f9612ec0b781c904ea194c0d585171dbe16fc784886f0b69072629484d70daa268c7e584bb1cda05bc7be81c90d1e1a4c88b844903c606ac1f089bc8c6f13fc78b80048c470fec0158eea89ff13fc02184d30296001227fc4ff071600147698005097e13fc0b786230c6e099c721463786ce13fc3838c728c4714a47e5460d8fd6203c344880c80bb037402e90311aa1146e4ae851b12bd13fe002855d09fd0dee1bd860d0d061a24411460d8fde19ec3f846059b7a36340d144fb8d0213ea0ebce2503ae3c6434588248c0736f46e881a28bfb04b407845df867e170635e89b91da22d0a18cc32f05e60c64306856c8b731a1c33a88248adb0cbc2fe45499832039c65d44a1894223d215dc8b511560aec45845318246140484c433f867e110a28dc66912c112ce259851b0d1219dc412451b903a19cc410437b903e207433f87ec859f0dec650428d859e0a32281c7ff0c861fea27fc3cf06ce1fd220ec41d0a36042c5c644fb8d0e1a3448944f99cbe41e46cd44e197423b4469642c191ee0b044b1868912110b0634186810cf6241a0d7c69d109a214c160884e8203328408081ae89a7177c3f042cf859e0b0c7fd42cf8f8a0b3c3ec42c7858e227c47742c789a60b4c16388e689a7232c16088d489671fb43f7866f0fe502e627c80b909fe13ec40c44ad8b221b0c22d89ac89430b3c15e88ce803b00745c144998f8e1f5416082d30f891126355864f1d9d10f63738449184e040c67043c1887a32520d7c7a7035e1ea2080c10107822e4a080c10d0202310a223c3671125110e5c48ed11a2510f6430860316fd0f9e04b8b8285370a6c07843c38f1e1cea1e0c10516850dee083810b17250c2618486b9087a236416188e8867f020c19f434f86d20d3c3db4369812e2e821a7c107067f2e6c8498b928643020c5c943098642234c35c42dd86ce00363e187c905ba0b0c40186d90fb5001600680d11946001419f826706110cfe006800500f60e3c6b483fd040a3dfc3098efb01f21094657431f910e222c1678888801b00147b3800c861301ec1c78d6906f614a41028f7f1f963c4c71b84dd12290c1e30882b0801b00146eb800c85db0e4c23983a8801b001429a8099001a0e3c294807b0606134c1028fcb05d9003600680d1194a03448498ca685ff041476542f99cbe41e415842ed8782155c3c58a74811b09f41f3804c801b001400682ed0a6a026477d80f900f614a47e5838f040a35a453a833d0aae171c31f83c1011a043c20b83c707fa16e473684d704220d4c0188fe91d962a92176c0051df603e40028535013201ec2948fcb071e08146b48a75067a155c2e3863f07820bb42dc84171cda135c6e783c70786086c4d1850f06a6072401885d700a50bb61c78529040a155c29a809900f63f2c6b48a750b8e02341fe829b092e15c410882ed1fce2f22176c613084903a618f8f7c800b001462b800501d219e2146c7bd0f7e0aec3e041359fea3252074c00516b603a4006800515b103a6002904b060e00566b58bc6800b0344002801505da0d3c5a44015800a2d14176860511790016006800501a2005456b40e581d2000c04e4015800a0be482582ed0c0a00140068841012e04d454d80e5154100160028309000a0bb417f84d70a6a02644d185290daa0cfc00a801f051a3fac5af42ff86d2001482582ff1bb22c9a1b4c369000a0bfc5b04369800a0bb403e837b16bd001600282ed01a20d3e420806501090cfe2948fcb07160c0c19f8a2b09590016176904b00090a362948fcb1cda135c10d89a304ea0d4c32c8d4113f60f7c6db851708863792002c097038a12ac00284fd05190bb600682ed15860bb462c82ed1da20d3c8038b18869f0bb476880d120962d22176c00d069e0bb456d4307a096025a176c30705da) (q (ReplayFast.packedGroup 6 0xed40f1805d03c20f9c1b3850283c307fc02e81e083c703540e783b50652063c31c81ff000a00b40cf81e1192a078c12a82dc83c70f9c1b387b2833f0ca40ee819f1c1608c20f0c005029e45820e7c0d503fe00146e28197096506fe1b38566837b08bc70889f6816718e43128d9d01661b6202ec1dd00ba14520d2c1a30b9627da0cfc329066a06fa0c7c18f000a32e41b4819f204e3e04601419f8b022e9c7688d32831f03540cf8005076a37140c7419f81aa00146e281ff031a065e3d18e990f2d063623884911e31053e2c58583012e2e7a06acf1701a9040684e8d3281ab040406a811d04150356002818d03fe155425f87cd01aa0d7482182bb029d03560ff818d0aaa12dc194833520e6001406a836700bb0ca40218e7509a6017206ac9671e0a03540cf418d82020e2c0cb800503fe40bc2aa85f50ab212fc0c68361034a32842f881cf037a0da20e7c52d05620ad4059c27b016506960d58188831b04041c581ff0ab2155400285f514ea40bc0cb81ab031232841b3818d045e05f41b4418da16606b41a68fc7061228dc08982b482033644002818d21e204040cb81ff0aaa12fc3e681a4837f07740ed41a5831e32840d28b891d0a344a0d2c00905c9063e24881be831b36440c6414f839200241f341019b2207fc0e78043031a363c269849103ba155425f84b70056001487881970c4601a4010818f02aa053c02e829b061a069408041cf83fe073c1b38966834b20541e081a5087a11cc2c5851a839f155425b818d000a073c839832901a9073e2aa84b7000a063419a83291e0a0d9c0cfc3511f3608c20c6c1ff0319066e03f812283330c1c6cd807f060506362aa84bf032e00140cc8dd1035a066c0c48ec50612063424882c08337328416a833e833340bc2aa84bf096e0014117907d1f36066413485f30312111c1b44199800a155425b822f1f3641f425f819703c206246508199069e110a0ccc0f9067d065e0cf8209000a06641c5906d023e066c2fa908d065e08242aa835d000a410c17d8189032e224c69a8d1d1bb22ff20ccc19f04121554002904313ca12fc197902f06c2073c33181e31ba2065c0c4819905f5078e331832f03c60624449836883c70cbc6f081e1a2a617ca0cfc9e5033e259c269804306cd067e5e6819e83b70174748419f83b614b41048555097e3bc41c084b7000a0cbc0e780d50ada37840cf82511f36088c782835307923a1a0edc2090ab20ddc2aa84bf096e0014197902f039e198c06a8de10be20d9c7cd8189112613820e7c32f0aaa09a42f981cf045e41dc18c82f303120aac2ef41cf84d209e419783151b620bdc0c481998222177a06ac18b03b63514441819901aa26f20dfc1bf0b7220743388820837f204c407866f101906d615a84f882d7043c0b5417d89d605f200dc299003506ae6b88604801b22a4006410384e6040a0cac6a31c3905de03b8fd682df00ac0bb414b867222ca086c689064d040e13e827e80db11d468c400580da00140068f170f26386a038c15700e1034676f8d6103c6068a036c0051ebe003201fc09716f9008e081810d020a2cd2006c637000a07fc29a80d102de052c01f81e10c5218bc0068693066e008c0bf822913ed008e0f0800d0a6a03440b7814b007e1a4c321400d800a07fc29a80d102de052c01f81e10c4218bc3168529001a3b4c1bb82f91f96008c713821d18b608dc0da81db136a1024722819480470784294800503fe003429a80d102de052c01f86290c5e008c329856f093e420c1b081c900da35fc281402383c200140ff800d0a6a03440b7814b007e18bc316861303560774841849f1346008c27781bf19b906ae00680d102de0d840e481ab0a0506560ca812305920c4a0d5c5290a6a03440b7814b007e078431780050c420be40ff862d0d361f0c3ed87e90ff20af464c8c9508d63362036c1a30b8a223a006c1e102de14a414480050a6a03440b7814b007e07fc0f0862f0c5a184c00681dd045e086c10b86d9035606fc1ae8dbb00da17140e741bf99da33ec5bb8cf307fe11ac0868422801b07840b782c3037e44fc002819706c214d4068814b007e07fc317862d001907860028d9102de14d4068814b03c2001429481ff061f08747e5882883c300142ae830f0a6a03440b7814b007e07841da800506c207242818529096e12fc2a684370ee61dbc38f84f30e8e06fc3b6430f800a157400281ff03c214d4068816f029600fc294836103920c3c1bf825f045244da187c1e10a6a03440b7814b007e0c3c7be8365037e08a42ba436582de14d4068814b007e07841da837083c300146c881e084c7166c2d4863e83c30784068816f000a07fc13180cd03ba420c0d1849f1b7a13bc0e4426386ca14a47e5800503fe14d4068816f02960e0c10e8c5b046e06d436281db04c50e0e0b7800503c207fc1b080d103920dfc29a814b007e1e8c281437f834636f44474365800a36440f0800506ca0e2c7694365858603440b78535029600fc24887a309fe11c4306431f863a029a161cf5d0009078629a80d102de052c01f80050a9e07840ee822f042e0d740ee80cd1f6a14420f0c00503c205bc29a80d1029600fc3d18d910cd607241b0816f037e0aee3ff880109e61ff20f0c0d102de00146c8866b06c214d40a5803f0a9e17720e7c2bb063e128427a88eb0586) (ReplayFast.packedGroup 6 0x7568038bc8832f065c0c781d503da06e47d041eda2220aac5ff8efb1bae043c0f642ab8396300c2828339090e2ec40878f4c83ab42740cbcbc9031e129465f82051815063e1d28267032e00140c78059055601541d2800500b200248258cf4831f065c0c781d486d3439484e8587164d07560ea8b5d04263e820eacb5d032e0e9400281d5213a2ca20eac475213a0754450434f96ae24045af4197832e099c1a78ed106d10db61d2832686d3002465283a520220c9c1b2c93d219a23321a7c19716ba00241a78b7b202228a47d0419786ca065c768900717e1065e0cb8365869e0d467bc8096869f44445ae434d80123ccc5bd4349871a01ec19d852f023a3a942408dd3059a10ac1ef81cc85c7044c24081311f320b8c6e9433f910608da19bc46f16010cce12d85cf0a2d05864998161105d09c63188270831f412c0c7432786ce24f4512900304da09ac7714319823e0cbc2408f528627123419c8049202224f450385ef1d9108be0ff862d0672250c3558d79045e12fc70885f6861b00245bc42fb872a4492179c1311ec10bc629e85810b16300a176cddd18b90b1e19c848d0d4e1aac7629075058d0b96172858113e10b961d2801517410b762378d22856b42a415a42d58472086415a42c9865e07820a0c1411b050b0e1d2800515c509fe307827e85630bc414b816683330ac43078198857b16045b042bb9b2e1e7215ac1390146005c0a18411170e292472f85ab08910aae2868e69025a3cec82582ab00120ad42c38fd51f3e30b215ac0091f3e30ba155c0091cd204b482583a5000a3e7c61841d58c2618540ea429b976200145d7428d821e04c42088def0de23e64144800f1cbe022c23283750ade135c0674289821e0cbc100808f046e164c1b9915684ff1844181427d8c3a12bc212836d0a8902761cb809c8233046446e40e5880604a407241b9872606e213dcb67075e2d92139c4af21b509567ea8b9884a33f545cd4185895e061211dc009194908a66be8edf1b1a35c47fe4213872e0e4c592420b8bca12a44b441ef9f4233da0f6cbb101ce2f6a0f1c0091f022c7a0f0c1310222058a0e7c40502623cdc067845e837f10041ff8c2c837b00245bd41b9872e31a20c1c48d037102f607d8420800f060c00380bc835b38345ad41a5878e0f2407a419f801232a20c7c00916b106360f683ea82c30fcc4914025891a047c1998025125e3f8a012c48d0c62009202ec12f055601720a3c4750c3a228209bc4750216109a07fc41f0a6e0dba068c009194d01d60e288a4807b03ec5c880ff16810076304865d0c160c0a00ac0151962005400283af1991005600a803d026e00740a38015009219243338005140e058200ec03d028e0054068818d003a03347b38a8d0d762dc200ec015028e00f4068818d003a01d401e838b028e0e7c00a80cd1446328c56c8c150806084a0c6c18d1ece2d6a0c6c01d192a15fc80a8cb3114e36a42f0401d800a0072068c01501a200f409bc0cd15b21aec65140d1826e051c2bf8267007a0054068818d127a23341028b5a831b343423682931d6d034601e80d0826f005401e814704ce04dc0a7c93d0406233209bc57f196500f60a380150cce00142c1814f0cc643c46e2907d007a04dc7328f9d06be24cc49a867f11e9053e0c78146807b198c83e81370079051e00282ed196d005600a8f671df603e40a38cb10c7a32ba0a3c0151df6043c6eb8f6705da04d62a48c9881e734940738c46802b00545ad8015000a07bc002847314520ea200ac247002a053c0798005003a04d2079c0050cce099c01f80150716051c0a78c7518de3174324857f0bca25cc6c785f91b1a03ca0a7c247000a053c7ea90271f022fda0a3c6090cba37147a7401d8cce18e4864811f04060cbc53d86091dbe062200ac01516b600543338267007e06346378d0b003a051a0c6c015003a034664a8d75195d005600a8005031a28a406884d1031e065e595909d1721063600a866704ce00fc002801d01a2063464c8e85197506360c6818f8b06285a0c6ced119ca3fd463e40d18cce43c432e8dc520fa3a242cc837b1ba208d200ec01504ce199c6d780d0802b00745ad82470029007600a84eb012e00720beca8101ab4274547401d96be424c5ae40158cce099c01f80d1002a199c002814f01aa0ec200acc95003a005456c40f384d609a41118234802b005462b40d181a203cc19780051b8a0632079c32f04060344002819681ab25f4239847917d631dc6b58d2081a300fc0028203065e155411f865d1ae2062201fcd91007d02ce29584e880bb0444079403f81aa001402e8e1b007e1e4c0ff84bb0c72077c8a281bc807f035402e81ff03be386c0028793045e384411d80d503fe017425d8e1b0f2602cc0ef8ebf04c245147b684eb0c4e05f401f80d10a2e206c26a83490ba616d20bec009048e2e22059c05d03fe12ec00280d51b8a03440c6405d83fe0354002818f071618e431981cf0166180c2ab852b02fa0cd402e8369034a35141b382ba82fb07fc1c585570a5618cc3018639000a40bc1b481bd1a8a06fa059c0d5005a063c0e7863903fe001405983b5033e0da41b3817d21660aea0bec33503fe224c2648eea816703540c780b30c72073c65081ff000a065c1b4817d035a0a320bec1ff205e0014117836702f9073e06a81ff039e))) (q (q (ReplayFast.packedGroup 6 0x61e0048af11da22a2a03cc079156105f623a833682d72c2412e8ac0829f00bc01340ff88ea03fc1d54127951e0974541406d810e014c133806d2072002c100811b09a6003c1038fb31bae0cbc09390a902d60a241d282ab029d05ae22b814f9fd62c32093c00b011e0dd41d280d51e66047482582ab21c608dc46685931b4612b40ae411d957e097458340d5957a0974582406d810e014c03680d5074a001480a805915020e5c14d83a5000a2a5474190e11531035606a901500b2114454b8f2b1529035680a83a501aa0a544eb811d0372049a06ad01502fa405404b8f51072e42747bb8b0680db0e941338053010e01b40a7800501aa0a320a7c0d5051a047c4eb8203053e06e41d2811d024f3de41d48b0f08e62c5a06ac3a52022412c193814f0626412c09380551e662a5a036c05300da412c1d28005051901b6029806d030e035480882512126061a036c08700a6099c03683a52022053c19340d580b2035454b8fc3152901b60368a971da22c1a036cf7900d9049e58983af1629038e545805515e9021e0298127010e038c0b581f305373fac12841f38716288c1d2800503e62a1a128ca9100aa2c3208ec09704a1038e0298ad500a6049c04380e3023a2b745588053153e04a45f2411d8d5e002c74e81f1023a3abc7b38e7315c22b8c86b8ac281c7014c56a808700a6038c543422f9e2e18b401f40e3874a038c02c800503e5038e02a8ff515862b8416188a715be16048824087824e101424080e3010e04c473082f281c7014c56a4087824e014c13380870a6a038c74e838d023a08ac0f88dd30c26150c57140e3810e014c02a8a86810f049c02980871ece2b82043c12700a62b8404383a5000a038c0ff83a5000a120420281f3152e0ebc54c862d202e08ba0f9c35115c5021e561808703e62a1a043c29b010e2a1a071c38b00fa40446ed88710472050c18e80e30dd23e5214dc6cf01fa2a0a093c05315aa014c0938adb028e2b82146c059150d06ce61a8a88830f2a3c02a8b04824f014c093818715b63bec08780f90535061e093805315b63c940058f551df6043c07c8205074a00140c38ecb08022b043588abe830f0ce42438f49046638440d9822304f203840c3412780a6049c1468a8f15122404548428d95b6369c76583ff15b9049e14683a5000a049c80882d48537260c765428d917a2a1a128c0151531049e0938a8f08a23e82093cda7010503565418351157d01b604b80d50681014e03680531ece099c036812700a60bec82c82510d5e002c73982bf05360a3466b8d0708e63fb215fcfb320d21abc0058a071b3641647398e9d03e20474128838d0bd235dc11383a506be0afc5008cd6857f15f486b88f511da217c15f8c5285f7099c036812700a64164357811d091a002c1f28e73140e0ce45f48ec9054a29b2128cf6704a10a361d78cd484a3094482c8fb3096a412c1c685e9051a335c5008c9d191a093462680fd033d0a361d78ca119aa0f546314251a0960e9482c8313064d014e093806d04ce014c128828d05f600240c183a5002a32b217dc3a5000a0a340de83a5000a0944146830f06c20bec0e2c2e503890bee1d280050c5a123419c80250d561a9c76285c505f50c3e00a8b670c5a12340a586a30bde29b217fc2191f250bee0048d8116d10a3612883a5000a0a341b2836c851b094414683a5000a0c9a146c251074a001400a831316cd0946202838b074a00148088ddb10e2120411c81430dd210d410c88731b49014e093806d04ce014c128828d00123fac67e428d84a20bec17f805505190bfe02a8b5e85f7143402a834c85e31aec5bd428d872611bc35d883316ed0946128828d20960c4c7f5829b9a6e0ebc69c428d874a412c193425180aa01247998e7316c907161d7825080a7049c0368267080a04e42408d6f04723d540a18fb1043200c414183351ee203640294127838a401c09341c580da0714133838d1ece3ecc08e8481011e374c0f88613051a08ac5e88543179d08ae1c6811d1ba63a94240840500f637ac215834904550a361cb8e4e838b01b414681c5074a016400281b9012e13ac0c1900705e20eaa0e2c28d200e0fd20c2c1c503ea09340c2428d80da0a3402c8097053621141d280051ef213f4601429b98420212146d007163507b62408b7b022e2df20e5c48116a6045c5aa419f81b603020c7c895181103ce2ed819080db01b41d2800901e6063c002904b19ea3cec8498cfc831f099c0c7806d01e60a340e5906903da00240df819f1df603e47de8ca683db01b41d28267127a0cd41368049140e28d40c780f3051a072c0f682fb1f410a360048ca5127a0cd41368049140e072c0048a47074a32fc0f6c205212a0c9a079c18f00da099c07983a5209614340f685e903fa0dd418741ed8a6a128a079c18f00da41a40e584a501e60cbc8498f3304ba311a079c18f00da072c25290692126326479980f283ab100417f41cb874a40441af8826832f0f3c48c406d874a065c002855f031e099c0ea837100da072c5fc9093107a2fd460085051d060a6a0e5c3a50abe00148498bf5221e0a3414d406d84ce063c0cb81d506e2072c0f68eaf01f201b20f6c3a5000a212c0f641cb83963e841c98bca83970a340e583cf08ea01b44038e35090e25e412e8bb286e342740ea42ab991207b626183670ff5) (ReplayFast.packedGroup 6 0x144c28e1104a62d5c1e787ca8177160405d4091874a014c0278fb5000a2d2c5aa8c5d08ea0ce424389851b5e38445a383cf04a604dc47d82d311c101e603c80908177013c24980528123014c0278fb5168901e6029804f1f6a0e2c17189d716ae28e4598404f80a6033402c80bf009e2f7c029404f817e02ec0488c9d0192014c2f4838d1d5e03e4048804f02da01e408c80e711860ffc284411980a603340488bef187e397469140bb8122327405f80bb012202fc0b8811916f22e3c23a8053019a2ca40ee8175026e042c0738fbf079e186459f8b97174a04c4741843f0672121c4428ba311f6225c1808581099e071a0b8c091171e11d402980cd075a2ca205dc091193a02ec0b8811980a602444e681dd005616c45ce85811746392c08c417181220c3205dc09100a6033459483971faa2e5c1d3847b174a0ce40e58b3f015a03f405d80d907e239d47fc804316f102fe02980bf02de05c205fc171034211d40b881a100a638340488c9d079e07040e68d89021e0dcc126810b017e2144055825304b603d41348f8e839b0754048824d026e1a843098619188a313c243833904b223820e0c091026e042c07388c30c3230341ff8c8f021e218c64141a180a602447068cbe82e302445b1416f805240e2048c0550121047632a8d9881a30804198409182de04740488feb00a600a42d880d082df3fac08e805301220334109805300122dd47c88f2b17310476048811d02de05c402980292072326c7cb80531c1a32f20c3c1f5021609f20b8d09b02df3314253858700a600a481c8c991c1a14fc65d411d812205bc7f5811c82df014c06680910426437410990b11729038e0fe816e8123038c048816d80a605b40a3c5e903fa3abc0ee802900f640e406481471cea017c0ab8dec828f077400c8e21034212f42c6409180a6038c01481710b6240e4048814717aa3e820a3c56900a600a481c814718a505ae014813102d6033c6ea409180a6038c01481710b62024411d4171812201a62618c8917b1017e1b98e5900be01a406e815702aa052411681bb08be3bd40c8416d80a617a40fe8eaf03ba00a402f83a5207205bc1ae804309a639d472c815702aa052408b914d045a0c740dd416b805240e472640e38122038c0298009019a0f3c3fa83590d31038e02980cd01220da402980cd164639445c6409d8b2e168c26382608123014c240805f0122010c269809d1e520464071832f1bce047c06e80df1aa2058c6cc89fb09be01340e083df08b605c416685768233010c02f802b03ba0fec5f1914c81c7027402980911f22120470684c302d62d3c071820f118211ec5b3409d80a6024402184d300be1204706809d06b207ac04a904509b618ac194813b02c637f408f831d18090276029809d03ba032c02980910086027473a83fb09a6383413d805303ba00ac02f8e0d080a418c8a6811703e22d846b68b64822f05b484185392061027602984811c1a045c62e8b9f21ae0ebc04e81f11742379c08f8186822f0244029805f0b0e046204ecc5d173e07dc86b409180a612047068405088207347948deb022e073c04881d103ba00ac02f83351ca6089c0e9914c8123014c02f802b03ba08d41088217229a35441fd81650062049404e809083a30774015805f205e23340ed41cf839a3ca424084051bd60e94029805f022e00ac1ae8e7e822f07342af805300be383408b80090b0e16240f68b76839b014c7068ef900122dec2be81e28233014c02184d3090213ac2618119065e379c08f81e101ba037c0b1813b1b3207346be8235136613ba0e6c11f1fc618c48288dbf116d0466029848109d6130c08c8ef91c1a11440e6823d03ea09cc12b41cd80a6383419c81cb16ae07d46b6824d03e5072e2408f588233014c7068b530a46129c1d7910b16aa07c419c895b0c26276c3098b4711ae0b5c12d85d111f9045e02984051c1a12047948deb0232072c5b081eb022e07341978de7209e08d20e6c0530902383425781cd0a82450c1b581cf03a208f68708ca083a3093430b81d1168507360fa823c8397014c706855f1df2317458c839721c2072a08cc48100a638341d284eb098607342548119065e379c138835d1afa249c479892d0d162d9a08cc3a500a613ac7068305039a12a4126835d023107360298e0d1df22c645a483971ff20e9c1ec81cd08f62d520f9c1d11681061e7f186310fa105ae107816a82fb1a7c11b416b8672194c2438346823b2e5c2c38b9481ff18b4246843481c708f40fa8b4481ab178c2dd40878ad60c0a03cc47505b901b67688a9680a7021c029826700da038c100811b011e0dd41b990390016003c7d98dd7065e07cc06a87f702fa04740c3816b074e161c7e5807901e20a240928b0b1e5a2c0a03cc7f700f203fc7a08e6f179103fe580898301fd061e3fb83cf074a0d7c5788af315ea0ffc3b380fe823b05f43fb811d02d640a48b68aac82d7319c555411d95e62bd48808af681ab080408d808f06e640e40078fb31bae0cbc85480d5030e0e44128811d051a119c24383a70b1205aa146c32f02ce031c2e180e1052e0ac43038a7a84a30cbc2be83af074e05ac2338167018e03841508f4883e741a47aa8e7301aa04743fb817d2051061e578825d1569038e029806d010e061c5e6800901c506e608f82030c7229ec6f38dbf1c09)) (q (ReplayFast.packedGroup 6 0xdbc44a818707fa2cec64c805d02223b240b380c72271049e19c848f1c720dcc0938523074622545984127826207847d48461019f033c78640df84ae049c0c381e10365026e1d18077173a148c0c3836f16da22541ff832f167a2e54088809a81bb2df435d8b9a80e715ec30a891d1f9e24d2038c3cf03720d6c48681eb10ea0ef48b88073117e01c40ad815101ba037c74480f11b62247442e88f1124219dc2e041b989862d3c40441a980a202fc0d483cf037235ac54a41b989d6130c2548579129d06a6275904916b2045e1ab88f8817f02fc8608b4d022e31748658e6f1691045e05f90c1169a11a41ff855f212e0f3c247842111862d5451780f9168e15fc4ab82030c3d02fe08b8b51017e31740d4835522b20f3c1398b5483532a1429183a316921aec5a68485112a2cbc28c8fa8817f2d442758579079e130c05f411796a2045c62e907f121a07c45e98b54822f13ac04a811680cb014c0128ed10121014e0328419048e014a089c05503dd0196089806502da0712032c11302da01940d48d6b020106a6089828702db122c84b406582da0194089838b0c720fbc10187e70b9a1de20b6c0650226080c31c838b065e047c53d82f7127e26040ae80df1b661f9a089c41900b2014a032c0650832014c089848b12c9044e7fa823c80cb1064029811300ca05b424581b900b105b60e7805913ae33fc0b641138816044c09d848b070a25b436590b50b9201641e985af05b213140d4406598ba04ec70c80592182319450e904900c90a361c38004850f401c0a441e583be00ac6ac90d106b60a1c0f283bd0082120c1658acf0bda4282010ca911526157c2fa81ab00422a62138ca8716b23c8c5b0405180a2014c138809104c238ec13d828d17ba2a9435d8bea851b098471d8289997639bc652427ba0160d6c0f58071077909ce2bd891c84e3014c5ae426186aa3eda003c1f5049a001a029c05100a638ac0de825ba00e040212cc0db1159095e5458e6f1521002600487ce83cf00240f3425580120a4a129c009133d09460048a50847b002464a423b80122e12116c0091519084e0048a5a8423002452941f78012346a0f9c00915fd07be0048cb483db00245c041e380122bf20edc0091a2d07560048d1083a7002460a41d1801230e20e7c009180d07360048ab68397002465141c7801232c20e2c009196507060048cb8837b00245e341ad801232da0d1c00919dd06860048aee832300245b8418380122bea0b8c009134105b60048c6e82930024564413b8012315a09bc00918e904660048b82810b00244df4053876e00240d6405182320214029805116b9014e08c8cbd010a014c08c8fb5207a07c46b68cbe80a70464042805306ae209a029c053023338ac0424117a0922d22042c091010a0092080c00915b102ee0048e0d15b10146810855f2116040405d8d29160634b462e85230af632242a081f100a203e48444101a0423bec84b820502b208dc15d8232817740841e784c3204202ec06d810118f634c425585e5106e35f44a841018af202fe253894e817740845658b051ada07c40fa908902362ba204cc389217902561ab8d591aa623e2048c009195d02167b38e9d009f07c4004804f196501e600981a280df275c0ee81ff1cea05540a481171aa208b418e912c80a72c8c5c6904916e5013e6b68cb4804b2d6c004c053019a00241238024801301bc027800900a63ed458d402580de009400483a5009e00145e8406f819a014a01fca3513750096029804f1f6a00247bc851c8043179432488248013013c02980250042002403783a5000a0254655402180f20084027802503fe014c0ee806f072e0e940028fa11e92430c6994021809e009404280930a6a02641d28183004200fa03cc3a5009e00140298025005607fc510839700de0214004807903ba340c1ae81831f0241844484085810a00941d2804f000a0b440294085804a013c6c8806f074a013c0028085172211d401281ff00a607745cf83971e9226645d34085810a013c01281ff00a6077403783a5000a3d2401082e504a90216027806f074a00140de406f80de024c1a8402180a6010c0108e7480df4274042805300de013c7da84b900a6010c0128e750122008606e84d300410216029806f00860212037c04f004a07fc0298fb503ba002404983a516e63d2403781ab16fa07241ae90408123013c0128d9100a6010c0428095074a00140e2402180a639d402781ff03ba00ac29a809907f6275c77581170042007c6a88329027608b40c8912c810b014c0128e75009e07fc0ee8093074a0014118823706560baa03cc009074a013c00281ee809705cc0134025804a024c7c08247009601e41d283970126013c29a8099000a025c2c5808301f202141d481f108ce040419c8f4917d20c6a03cc0930b02025a025c0790126013c04b8183179a012a03cc3a5009e00140c182ec804b3e0403c80250122014c0278daf1f6a0d3c5ae409180a6013c1d28fb5000a0af45b2402580f200940488053074a013c00a8fb516cd0246027838b074a014c0028339130a123431685eb0d4e0c7433285ab0c160f4c07f4025809e01e402983a51f6a001417280250c5a0af45cc8b6f08de0b1a03cc053009e0e947da800516ca014c0278fb500f2024c2c180bb16ce0e94029804f1b5e16042c180911f6a) (ReplayFast.packedGroup 6 0xef41b98375135a11741ab856f01a624da015c5850135008600881ac803f104c20a902d1ed900460088ed100e50046039801f004200ac0088249012e40845b08b6701b6030a008c01f00e61064008809300a6375c77d80f9021e3acc09a402b803e00ac6c8802480570084039801f012601946eb8efb021e013a010c01f0022024c2af80d5070e038c81081ff012e00ac124802081c701cc00f80110126014c7da8efb01f2043c4c18e9715b903560398419003e0044049855f01aa014c0f6822d03fe11a40ee82d11e92079c0b38491079e252a06acfb50201025e1c3883880e7038c00f809300a2020402981ff00e600442af8097070e05b476c83cf049217d48038b09160619242bf8956812f01cc04b90070305025e00f809300a20204029807304ce00441178367012e157c0ff8535010603e4083829f047a06ac19786390c3e20043f48803100a179c06a40e3803e0044071816d1975038e00881c680e7157c00f809300a202040298093005707fc0ee902f019608c419a832903ba07fc01580e31dd5007e0498147010201440a48073003e0e2423483ff084203e4085808f040232720a4c0730022331a039c093028e020402880770a4617fc0a3801f2042007c0a380930102014420c83cf00e603461c4826121163cc4044c4c308320222039c0110292148c00f8147012602040288419079e0e241d1807700e63c2c087800f011e080464c836f07fa3c0c43640738a460e8c0c784af00e610044c181bf1ac613c40c381c31892034464c41498126051c0408051003e0e240088029201636243bb80f90292327475980e71889052680580f91d6632640bb8fa708024084604414792822d8c291809300ee015402885ff00aa00445af41318236033e1009088803f007c0f780930102014400880770a4617fc0e340ab895e07d42a2401f8126004402c81ed00a208ec1ff8523085d004600f8e3b003e02ac6eb8093003e020402880ab002208f4080804f026210440a4404f847a09540cf8d91049a013a055c01f1c7602aa044c641011102ae049801f0102014400880cf03e602ac11e832f2072003c854825d03a102ae073814703a202ac20740cfa00e033a0a4c10f01e202ac0a3c10b1e95038e0db8222819f024c00f808100a20044071823d2072003c85480cf0399038e049801f010201440088187019e052406481cc810b12140988411021e40dc0af404f90f6073a00fc0930022007c0424011812600440278e3b00bf081c014807b0bd20324071814703fa3abc0ee835d0086134c02f404f8126004471d804e81133224440404f809e024c0088029207208f47da808100a202242d8816b04aa06a40bb80cf039d022662e818703ed013e049801109d600a481c823d1f6a024c04080510322013c0444191821e06440d4c0e703a106462758c890af214fa0a0c141056905de0fa827c82cf00ac11440e5874203920a8c3991e5903fe1c580fe824f110400a411986fa2452088c28d0861040e135810281bf0a347f740dd851a3dfa06cc28d1da50296209901280f30294002407190860012037d097000901066a9800480471064011401f80e2096a008c085048e014c042801100e210642af81dd079e007c0218e7501b2025c02c81ff1e92030c0e0401f83ba00ac04b835d0fbe0164446804103fe3d242738229123613dc48f401184ce021402980710022010c2698059012207fc0158e591cea077420284810716275c0378eeb1ba626c400f807880230774015835d00b2385400881ff1dd6275c04840cf8746148c44a408580a6021406780dd004a12146ca40dd819e009424280dd026210447d4846107c6057c07c81111cbe03dc0558f4b150d0376860848516c6014420c83cf0a460e8c03b836f08022cf4253857912b6106c4a440cf84e2077c06e8485218238e406580cf16b22d8c02889891661033e1b981311f52033c0dd40dd9fba391c1164085810a00941ab9168810b099c029855f010a0794012408580a20214860848516c20e8c8248b790a46129c2bc88950a7e2cd41648b68810b00ac20c855f010a0d740c881191cfe133413b84e7079e246a063c33d0c7502fe20a82ac80e70e8c0bb405d86ae1fd2029c06500a6017412380711da201ca04dc615041612a4840896a80e70f3c02c824900e60b8404b8387013635ac2bf80bf217a2b6a05fc55f018e33c204dcd2d19f235ac85e8b0880e70f3c62e8c7f0afe202a038d0c100b1018e3548ec30d550176029806500a20174031807100e6432c5b0407380e6026c35d8b58813739bc5454073a1822d7a038c3cf070e430405f9097091e01c46b5855f153218f42bf86491572026a038cd6b1521018e032805d070e43040298051217a0f3c03190c70aca0722031d0bd0abe018c03880730afe031e324877f013700744ab40739cde2df2038c469091e201a031d04916e90176029806500a202fc0d48071079e026c02e83551b2a45648b48063152a2e945cb899b19a2056c48e868311e1018e03b852300e617fc5cd405d80ba2a545bc86bb172e12143eb887b07b23ea459f405d879e02fc1d1805d018e018c06e857b0c2a255446284af129d018e291848500c622540c38b43194225e40f040c784ae2a6424280638af611dc4a4405d8a460e8c03b855f091e0ce406f812700ba018c5ba405d8d76)))) (q (q (ReplayFast.packedGroup 6 0xae0048011172200dc1ce8ff907b23ea45a0803d05bd003e0048096801b3b44697400980120034002c00f000a375c715908b00f60e1c19e878b040a01c2007c20501b90036004800521820024006800f008200141c385290a16143c4d186d50d1e154a007c009008200ac0168009001a003c019806f02b20024007802b001a00b40198419000a0e1c29480430736154a021c005070e14a42838513023208dc1818203033500ce002852908320f3c1c380330516097c0bd807f0e6e17043c3877f0cf61e0a019c005070e24ec29480330086013c2a940439efa03a4021404f800a0e1c29485070a26046436a823706063df41018703059d00ce002852901860f3c1c38535006613647e285531efa219442c886b10d20bf408640339b72046436a83031efa1d04397873d064a1cca016c00902fe00b4038822700120014294800d005a003c03881f10056030c2598ddf1cf62df2016c00d001204d44d1400d801200141c38529001e1064015800d005a00cc2a9804f1efa09dc03886d509ca166c6d6404f8012003c015800d005a00141c38529083200cc2a980711de6080c1314033800a0e1c29485630292103401980e302ea05ec06e819d032601da021c27904d201aa016c009005600340078419000a42e4021802d0c0219842c981ff009d00b6004800f083200ac0068043000a42e41c383b90a5205fc2b7834b005a01c406c8203044a00bc790809908320f3c05c841d0f5900b6002838709ba099c1e785291f96153c2e38147005a004c034878b0246140439b833c80d314a47e581110105010e00290b9070e0ee429480dd0aa6037c101802f047e3bbc02782f901aa19840c489ad0ade0b3c650849b069602640d7400f801200141c38529001e00ac02180c312763ba48038af080870024015800d0086003c002852900d242e404a804f011a3df40bf856f028e01c411280b88133048c03f830301d6009a046c005070e14a406e8553040608fc06a866103120b3c19040698a52026c2b18071040601a2015c02b0011010e0078009000a14a40158043011a030c25d807103e202bc01b8e4715b5023600780090056037c006808d0a5200147e5838703fe036413385930f16004c7be833d024614043a2873b0e7a19bc1904095a00e2c0a046c009001e0f3c01580df0c4e14a4104807101c600b47e58635096e020a042c5290ade1b5425840838196099c0fd85930316220c2da8f0501620f8413a407780fe048c0da85010e821cec397873d0e5a0f0c33d824e80d3098c77989c31ef9010e2ae800880570924002400f801238ac0024009808600ac71d8069008600ac1c48e0900120eec233800f026201dc8848c4480ef1a8464e400f87120eec2338419079e04540078c9d11a234e2034c043001201367158cbe801f0e241dd807b1e16043c08a8077001e19040cc817b0cda054c077404383de00260268419001200ac1c48e0900d219040218e3b0776119c48180850106107c0fa83ff1931021620c83cf18a621b407c832c80d300ac004804d00860e24704811b2016023c0f8806907720d5471d83bb08ce02140418615199639bc6564085a00e2b0a034c41900d1020e25791730a8901360158009026238ac1c4804d1c720a2404c8c97182e096456d404d8086002401583891c1201ec785810f1b12003c042811502d219047db83bb009a01dc0cc817b064603bc08c81530a160624661407787123624087827904d20ca4097806b81c20572026c169192e316465e818515b5010e01590210013401c015800900860134133822b00cf024411e8187027501360b781008087017c0804009a00e010c033801100ee00240f1817104a6060c0e683a107fe11a4094836f0a4a149c226844f0b5a22ec0d883db0552186c07680e4801300ac0b7823d0122002430e8425020a074a021c0670056010c02683730106023403581e2811b043c0f5816f0052032404e823d011a1244238864110220242046c1eb1c9640dc35b8339130a085c4fd81d90bde005c07a8f0308fd020e015810f00ce01341b990370d6e0dd4021835d020205bc01480c90986020c24884711912249a041c33902f239fc10d8082809b043c77e8100808700ac0338101021e3624612802900860dcc1ba84d31cb240dc4fd8083092242d414184df009a02342bb8db90349020e379811d0ae501ae73781a080cf02ec015405d8b3a019a027cd971c9500ae803805d00562b84027805d00564572032c59d1d35013e02e8a870057250401589cb022638ac0bb809516f239bc21f8b97099638e41ba8e3900d615c2015c113010621d40898083009e019471584c31c720dd40358571099610fc5a48b7716e600ac5be40838226063c032ce191f22045a02ec05d02260154715858f0105013e486804e80bb2a1c0898191079e01941e7805d16ba063c242804f02ce2d641ce8037068a0f647d485d7166202b488f41919c56044a0c7cb591cde2d7a0bbc35b0589044e0898024803f39bc64c401380fe007c009416b80fe102c18141498a52038c2b1820901b9051e2e38497098904d62838040820f081484440e3881a00cc7be40d58e6a089c0bf40c386aa27d204dc005070e14a414285630aa5025e0088b648127004457140739cde33da029c01100a62e62032c35b0fe9014e7378b7a809f194c2418e070376) (q (ReplayFast.packedGroup 6 0xa4580802d152204241248ccb070e11dc884842115760ff409680bf011e01da000c101070e000431c808d000e082453a400780122b0a000c101049200240038ad3159611b41ff8995132600b45428073000202f480a8ac6800f04041048019000e14a403c8fcb00e2425c03780430106004c233807a800f040412480190c6a003c6e2804104920e1c007826701960cbc0fd8f5f1ba2016c02780530ac2001a02dc3b9127a0d8a020c10104922b9200cc2090aaa12ec1048101070e1564296805f01160eec04780a300a205340a982f680130404020802d150e017c004855f02020e1c02d90970772040c00c836280b704041c3909708ce024c56d808b1d4603ec4c184208013024c080805b02ea003c0048079212e00dc58783ff0111002603f8007040603740048084812705b4080405b9fea016a045cedd077102260078b0f135226ac0168a97000e119c2458037000202f480a8af680f70ffc05e4041a196010203bc07d0605019629480b280b700b45434041801e016c0208077011201840008e2b0105016e007802d1c56016c545898b130e2a3c0008a9080b7003c56e8e2b006e0e1c1dd846707fe107c210861301f203ec0968ea3002e00c42fe80ef1dce0df420a8413048a26741574047833204fc18a80a6805b011c016800503e5011e02f804700b301ec84b404795c200b602f8059020200dc0168459022a08046a78ab1001640ca016c059020240840238037057200b456185230c3a02aa02cce2b0201011e080805f1ce60e24005808b00be0e242ea8e68807338ac01e4021870e425c081801980fa01246c1845508a60d4c2718e66801f006471c800f003243041c4805900d9006601e800f8032050c2429011001e3cec09c8e3906e606ec010845e8033404400880191bb6003c79d814300433a2c01c401990e20042007c267090e04e479d8019002237f43288dff080a0084007846300fa404419c831901423d4c0a1901d07d2278c11e82b320ae16bc4398533041e0c0c21983088043006409c84871ede004200cc139090e40440a182390032195c18e8e028033121c09c814308c6407411c8f550016005c03e83ed054a024c7aa8019002e01f4005805b028640440078f3b1df20fa42d781a7049245641b180650a2d003e09c848708c601f4049800f202211f47aa8fb1028608e400b800b0c9a364c0b18e011e7203cc1eb908b01960084091400f808e003c6cf8092808f003c049901113c604e424384630b3e4072007c0930272121c2318f3b1eaa005c0058049008e011400883e9080a21cc2ce85ab0b5e16cc8318d93001e220c7a98f710a660a5c04c8f09086606542604093890e04e422f83731ede0eec008404f809e018432480068007000c64e810b0129023e1be8ea3025a005c05380f7062a2922046c48b1b9901ee77d8f25029a3a4a037c00300dd00e632f8145063d00166c8813b000a00e451c81d280d700540e040398022000c00282b9096900161c7807b000a14b419e84450006001401c823d1b2208fc6a9850f0dc214b41c7807b0606182c19e8249194206240ac81531f0d00e61c786270a5a08342ac4005800a00e4090823c80a341ec15b8317015100e67158005802238ec0018011000a375c294803900773dcc18f86648073000c1e786e1007205340ac8249014632840058d4f0a9619b201cc003079e1b841c7808b011e002c2a580a30492054c3368ca0800b00446eb838f00f6000c18180cd020e425c002902b1d5900163708d53071e081449585590a2605f43c54003800600140354003807a041c0408dd72182043c028800319323eac049400381ce0232000c3dd073211a41ff8ee70686054422583f707f2107c0008003007200ec18585fb0b6e0a4436083bf04ca12542ca409980fa0cea04bc21d1ce6029c4ac8045027e21e2003c007155902560038bee8127001c5d5408d800e2ea2044c0071545020e0038aa480ff001c5504077800e2642039c007153901be0038a8080db001c58d406b800e2f42034c007179501860038aa680bf001c54f4053800e2aa2027c007155d010e003898e8083001c4c6403d800e06f201bcadb000e13b2008c007002100ce0038bc88057148c0d6401f818e0cf42444011837a024400f8011004308e47aa8219002e0502008d0150021007e066810110f6074a008c0cd0202071c35d81ca801f01f42de400d809240447c58d83113a10ec7ab400980e2051c06e4007a00e00240088021001a01b400380090022375c5768efb021e039c55f400d9da2007c00390b90056007c80580f9000e343c7d6800900220034007402b8832007c004801100a600ac5bd4029891618e41048061023e10e44b68f850481008600f8007001200448608021160e349485c8072804338ac00fc0090041003e004801119be0b6c614400d81ce307a003c0090022334c00783cf005200340048011035a4084098802d000e422c3204007826240841c480090022036c01984af000e33940688cdf1c72007a019cc5318fa039c436810f181d00b65838ad1030e2bb2014c00f079e00340b78029001200440168389204209ec7858cc11912130c0448667091e251c71c84690a0a311a016c1d5047a061c7cb813700be076a007c00d1c1a401c0048092801b06440078009002200b4006402b890a00aa016c055001d) (ReplayFast.packedGroup 6 0x14d40158267001e005c00d83b9004a09b41378335001a35040048235204204c4005800705320cca003c02d000a38ac00d83bb091e14d41dc802504da003400481310032328400b8641066a001c24c4019800614d4002801b0776123c71583b9004a09b40068009026219041e7800f00560cd45de866c801b000c015800f002e033476e83631aee0034005801900ed00260018005003638ac01283350776123c29a802b001e2ef400b8647004e007c004859d0b5e0174299807707a219b200fc02d1c56361c19e866c801300b400183bb091e38ac007841700ee002400f83cd0cd9009600180050a6a00ac133800f0206005c0c085a10b46169420b80248037000c0028e2b0056099c0818389003606041408040804f001401580451725006e00d80050712001471580170a61006e001802d066a09b400283891c5600ac0078103002e033400081fb005e00dc051803d0076014401980271e4205cc2d7859b053a006c45780388037000c1c48e2b0a6a123c0a683b3018a18ec00d4033800600dc0028017020609b40fd85351c5603341c4802f007a0144015800f0076028c19a80011dea02d41e28043091e05341d9805d0037400c17a866d003600ca021c00304da001400b80b50b5e3bd401b8d7700560ef401c8a3b06a500f601685ab0b5202d4025403980060cd400283890056003c0668001007208dc46682a31d9200f201cc003000a0e2471580371aee2d740018005077a040c7158267066a09b4015800f019a0f3c1b1803920fa010c0eb866d05de1bb2021c0050056011201bc003000a38ac19a826d071200ac0078017019a012401b8a0f046a011c04f82a5079e2d74027815f1d920bbc0218044809f000c1c48e2b001e123c0ab8bbd0766217445c85c0808f000c0028e2b046a027c0b283b3104d00de29a80051c5607ec1c481e909862d3c01b8046807b198c0eb8032806f0ecc0cb402b800639cc13382210a1a412c007810301160dd401b802b09ca16a401e8660808b005c5a18b7d13122e9a020c00304ce040c00b8283135e270401f898913a100ae001821d0ae5009629980768017000c51d849d113a01da002c00504ce0094007800b0a3e3abc0fe820701f200ac0208213042218f412840418006040c0fe8311030209b419a80408057000c0818311067205e42908f488017000c0028025001637cc81c806703dd002e001800f002e002c0158fb3014604940e98eab012100ae001800b1ce6005c0f780450d92071c01581d2808b000c6c18125047a005c0e38be503a500ae01587d2800b00140124017802e013c0084043858213ec02186850cfa243a021c4fb12221a2c4b84041800607f4188833e807b123c02340358d762d7a00bc003006a005c00780430082040c1338ea3025a123c19c80a7008e00e60318be91c4500d60018017043e003c021803d0082040c06680011ce6412c10e818d014e0a3c1338d93012e0a0c73880390466130c023836303863ebc15181f11f6e0ee40b08375079e15cc6a680351ac6011429d88ff16f101162d3882c802f000c43e8016806b20c449c83f312490066001804914ee0d4a00bc003001e00d40208663007a099c022801700a6332a00bc0030086033400c837300063a8c096801701e203840aa8157054a075a00cc003005a003c021803d00820ee41dd815b009e3a8c0968157002e029c07880ef060e016c6a08d8b0b2e031c00c405b8006040c11b80cb05ce02740c482a503010116001855b0006003c02d8045007a0104331833503f20f3c320866c80b7000c0078035199600f4029c0cd0002013c029805b20d2000a02dc05516cd014e0018d311a7e0ffc23486bb073e34241aa905a809f156c00140458006003c02082670086040c0668001050628d40228ccb0d762932022c0030086040c01e800f0082198c13382830bb216942cb8ce31c563a8c096863b079a005c0c48849065e05642a340438006011409e80a2806b000c02980430146040c6c184e70082003c331808b0006028c02380a7002e360c0208373076603dc0788a49006a05642cc85f10ace062402740538006010c0518017007a01040298373016e2922029c0030086360c066894c809f000c0078ccb019a000435d8d04808f000c76e83bc808704b4001403d800604b40018041007a028c0018387011501060018219027e029a01ec0031d460104133803c8083000c2d080171aa604b452480410406283c2898f6c8083000c2d0808f025a38ac12485d90b2e002c7928017001e425c1c380470c7e03bc2ac815903e200644ea8e7b14d500f60018045002e425c1c381030506350406b803d008e0924096833501ee03bc1be8413082a055c6db85531b8218fc2df82a6807b000c016838701ae011c00b800f2196063484b810302d6102c7b2806501ee10b404f80a5046a0de487d40398006087411a40379caa000a01ac2e91da900ce5be8215174100b603e8002805310a42a94003801e00e4014802d00da000c7598068800700f4085908b01f200f40678003193222ec650402d9da200a601c803280330624381817a802707fc0d585f50ac100262cc8488800f09fc15b4001805a2a1c01a8101000238ac01b4001849200040078419000e369c7598c991622186423b8426800f00b454c8a9104862a22000c001001e078c0048acd00c2))) (q (q (ReplayFast.packedGroup 4 0x1c008800d001201ac00340098006004c003800900f200440668339091a03fc0a58ccf0bd617bc1e985ab1ee6199470f8164802700b4003800900220e2c133837d080e004c2a9801506f217640a58212801b00340e34013800e071c008800d8c5a049c0e040098006001c008800d071603341b38008801b071400181c7000e01e40668001001a1aec0d1400d800603340008f2303950026001802d200628947c58d830876021a003c00500aa001400b80071eb60742003c04d000e003c0028017188a03ec75940079eb60016002802b000a002437080050012119c00b8007001a004c0988019001e006c7b18cbe803731147598c3e8033327408580fd187d004e71580048013001c5b1800f000a425c2458003019a000400280130036099c1c386470206005c0048181119a080c5ae801916ea008c759401b800600fc35d89c48027000c06680010036004c1788b988037000c0028d53212e040c00b8049146a360c7c58a070016099c1a980d3132e164419a801b003b07fc19f401b805a000c002801702060e1c066812b029d004e001802d000a354c1c380cd000200645ba8b77049200745be8649002615fc2b08b491b1601d200cc003019a00d4000400d80b2000a005c02d070e3a8427180290015001e003800985fe000a003c0051c56) (ReplayFast.packedGroup 2 0x2e0068003000e00246a9909700f2033413383631dba28d46c18021140e054c099801d0015003600180050012001c715800f2196425c2338017019a000406d8f5b07f230ac1ee8c3a8017000c01680090206001c1c380171c5604ac6a9909700f2001404080cd0092191c7c5800b06a6265c0a74009801e)) (q (ReplayFast.packedGroup 1 0x28c50780310386015a006c003019a000406d800b000a005c07d80c10496002400383871c12003c84b84671cf63acc21381f11996184c30c8a7b1931) (ReplayFast.packedGroup 0 0xc0048017000e002c20c8005212e0334000808101b60034091814d0406))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24890 : (runProg 6 (evenMask 217) (s24890,get4 s24890 0) p24890).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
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
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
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
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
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
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [24, 58] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [24, 58] 0 1 (by decide))
  have Z5902 := (m.poolC false [20] [24, 58] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [24, 58] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [24, 58] 0 1 (by decide))
  have Z5930 := (m.poolC false [45] [24, 58] 0 1 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5950 := (m.poolC false [63] [24, 58] 0 1 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 6] [58] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 20] [24] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6117 := (m.poolC false [6, 20] [24] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6241 := (m.poolC false [12, 20] [24] 0 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 20] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 20] [24] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 20] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6405 := (m.poolC false [20, 29] [24] 0 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6407 := (m.poolC false [20, 29] [58] 0 0 (by decide))
  have Z6408 := (m.poolC false [20, 29] [58] 0 1 (by decide))
  have Z6413 := (m.poolC false [20, 34] [24] 0 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 34] [58] 0 1 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6425 := (m.poolC false [20, 45] [24] 0 0 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6433 := (m.poolC false [20, 51] [24] 0 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 51] [58] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 54] [58] 0 1 (by decide))
  have Z6445 := (m.poolC false [20, 63] [24] 0 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6517 := (m.poolC false [29, 51] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6673 := (m.poolC false [46, 51] [24] 0 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6697 := (m.poolC false [51, 63] [24] 0 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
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
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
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
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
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
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h21 h34 h36 h38 h44 h72 h74 h80 h85 h88 h98 h103 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u34 (R u10 (R u1 Z44 1) 10) 34)
  have u16 := (R u80 Z777 80)
  have u24 := (R u88 Z1201 88)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u44 (R u34 (R u10 Z2132 10) 34) 44)
  have u57 := Z2912
  have u121 := Z2913
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have u162 := (R (R (R (R u34 (R (R Z1734 u2 2) u33 33) 34) u36 36) u38 38) u42 42)
  have u194 := (R u162 Z3632 162)
  have u195 := (R u162 Z3633 162)
  have u197 := (R u162 Z3635 162)
  have u199 := (R u162 Z3637 162)
  have u201 := (R u162 Z3639 162)
  have u202 := (R u201 Z3756 201)
  have u180 := (R Z3799 u202 202)
  have u182 := (R Z3816 u202 202)
  have u200 := (R u199 Z3823 199)
  have u183 := (R Z3824 u202 202)
  have u198 := (R u197 Z3854 197)
  have u193 := (R u194 Z3866 194)
  have u196 := (R u195 Z3868 195)
  have u129 := (R Z3317 u193 193)
  have u132 := (R Z3352 u196 196)
  have u134 := (R Z3375 u198 198)
  have u135 := (R Z3382 u193 193)
  have u138 := (R Z3417 u200 200)
  have u141 := (R Z3441 u193 193)
  have u146 := (R Z3495 u202 202)
  have u163 := (R Z3642 u193 193)
  have u165 := (R Z3661 u193 193)
  have u168 := (R Z3690 u196 196)
  have u169 := (R Z3697 u193 193)
  have u172 := (R Z3726 u196 196)
  have u174 := (R Z3745 u198 198)
  have u175 := (R Z3750 u193 193)
  have good : Claims4 f s24890 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R (R Z4865 u8 8) u36 36) u72 72),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u88 Z1135 88),Z6372,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R u37 Z2285 37),Z7171,(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u121 Z3132 121)⟩,⟨⟨Z247,Z5190,Z247,Z247⟩,⟨(R u91 Z1392 91),Z6713,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u80 Z2465 80),Z7557,(R u80 Z2465 80),(R u80 Z2465 80)⟩,Z3278⟩,⟨⟨Z679,(R Z5723 u42 42),Z679,Z679⟩,⟨(R u27 Z1559 27),Z6869,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R (R Z2670 u36 36) u180 180),Z7790,(R (R Z2670 u36 36) u180 180),(R (R Z2670 u36 36) u180 180)⟩,(R (R Z4004 u8 8) u72 72)⟩,⟨⟨(R (R Z907 u2 2) u146 146),Z5930,(R (R Z907 u2 2) u146 146),(R (R Z907 u2 2) u146 146)⟩,⟨(R u101 Z1903 101),Z7011,(R u101 Z1903 101),(R u101 Z1903 101)⟩,Z2865,(R (R Z4608 u42 42) u120 120)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4900 u8 8) u72 72) u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1194,(R (R Z6420 u21 21) u85 85),Z1194,Z1194⟩,⟨(R (R (R Z2351 u38 38) u42 42) u174 174),(R (R Z7331 u21 21) u85 85),(R (R (R Z2351 u38 38) u42 42) u174 174),(R (R (R Z2351 u38 38) u42 42) u174 174)⟩,Z3186⟩,⟨⟨(R Z347 u72 72),Z5409,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u91 Z1428 91),Z6737,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u121 Z2532 121),(R (R Z7587 u21 21) u85 85),(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3309⟩,⟨⟨Z717,(R (R Z5760 u36 36) u42 42),Z717,Z717⟩,⟨Z1606,Z6893,Z1606,Z1606⟩,⟨Z2700,Z7833,Z2700,Z2700⟩,(R (R Z4044 u8 8) u72 72)⟩,⟨⟨Z930,Z5999,Z930,Z930⟩,⟨(R u37 Z1973 37),Z7033,(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u121 Z2935 121),Z4724⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5083,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6517,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2382,Z7386,Z2382,Z2382⟩,Z3208⟩,⟨⟨(R (R (R u10 (R Z485 u2 2) 10) u42 42) u138 138),Z5488,(R (R (R u10 (R Z485 u2 2) 10) u42 42) u138 138),(R (R (R u10 (R Z485 u2 2) 10) u42 42) u138 138)⟩,⟨Z1504,Z6778,Z1504,Z1504⟩,⟨(R Z2588 u98 98),(R (R Z7621 u21 21) u85 85),(R Z2588 u98 98),(R Z2588 u98 98)⟩,Z3596⟩,⟨⟨Z765,(R (R Z5792 u42 42) u120 120),Z765,Z765⟩,⟨Z1765,Z6930,Z1765,Z1765⟩,(R (R Z2776 u38 38) u182 182),Z4182⟩,⟨⟨Z985,Z6080,Z985,Z985⟩,⟨(R u121 Z2093 121),Z7094,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z2974 121),(R (R Z4802 u8 8) u72 72)⟩⟩,⟨⟨⟨Z181,(R Z5155 u36 36),Z181,Z181⟩,⟨(R u27 Z1368 27),Z6660,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R Z2432 u103 103),(R (R Z7499 u21 21) u85 85),(R Z2432 u103 103),(R Z2432 u103 103)⟩,Z3260⟩,⟨⟨(R (R Z615 u74 74) u108 108),(R Z5618 u42 42),(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨Z1520,(R (R Z6815 u21 21) u85 85),Z1520,Z1520⟩,⟨Z2641,Z7719,Z2641,Z2641⟩,Z3861⟩,⟨⟨(R u80 Z826 80),(R Z5849 u120 120),(R u80 Z826 80),(R u80 Z826 80)⟩,⟨(R Z1867 u98 98),(R (R Z6967 u21 21) u85 85),(R Z1867 u98 98),(R Z1867 u98 98)⟩,Z2807,(R Z4540 u120 120)⟩,⟨⟨Z1029,Z6240,Z1029,Z1029⟩,⟨Z2211,Z7144,Z2211,Z2211⟩,Z3052,(R (R (R Z4845 u8 8) u72 72) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u33 33) u129 129),(R (R (R Z4870 u8 8) u42 42) u72 72),(R (R (R (R u1 Z18 1) u2 2) u33 33) u129 129),(R (R (R (R u1 Z18 1) u2 2) u33 33) u129 129)⟩,⟨Z1139,Z6390,Z1139,Z1139⟩,⟨(R u101 Z2310 101),Z7315,(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u121 Z3142 121)⟩,⟨⟨(R Z294 u72 72),(R Z5342 u36 36),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u27 Z1399 27),Z6720,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2475,Z7562,Z2475,Z2475⟩,Z3282⟩,⟨⟨(R u10 Z689 10),Z5736,(R u10 Z689 10),(R u10 Z689 10)⟩,⟨(R u27 Z1571 27),Z6873,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2677,Z7795,Z2677,Z2677⟩,(R (R (R Z4012 u8 8) u36 36) u72 72)⟩,⟨⟨Z911,Z5954,Z911,Z911⟩,⟨(R u101 Z1935 101),Z7015,(R u101 Z1935 101),(R u101 Z1935 101)⟩,Z2873,(R Z4616 u42 42)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4982 u42 42),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u88 Z1232 88),(R (R Z6432 u21 21) u85 85),(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨Z2358,Z7351,Z2358,Z2358⟩,Z3195⟩,⟨⟨(R Z352 u103 103),Z5432,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R Z1469 u21 21),Z6744,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2554,(R (R Z7602 u21 21) u85 85),Z2554,Z2554⟩,(R Z3315 u120 120)⟩,⟨⟨Z739,(R Z5774 u36 36),Z739,Z739⟩,⟨(R u88 (R u80 Z1640 80) 88),Z6898,(R u88 (R u80 Z1640 80) 88),(R u88 (R u80 Z1640 80) 88)⟩,⟨(R u101 Z2729 101),Z7837,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z4126⟩,⟨⟨Z934,Z6021,Z934,Z934⟩,⟨(R (R (R (R Z2033 u8 8) u36 36) u38 38) u168 168),(R (R Z7055 u21 21) u85 85),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u168 168),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u168 168)⟩,(R u121 Z2939 121),(R (R Z4756 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5090,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6590,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2401,Z7391,Z2401,Z2401⟩,Z3219⟩,⟨⟨(R u91 Z546 91),Z5587,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1508,Z6798,Z1508,Z1508⟩,⟨(R Z2593 u98 98),(R (R Z7625 u21 21) u85 85),(R Z2593 u98 98),(R Z2593 u98 98)⟩,Z3620⟩,⟨⟨(R u80 Z804 80),(R (R Z5798 u42 42) u120 120),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1799,Z6950,Z1799,Z1799⟩,Z2784,(R Z4280 u42 42)⟩,⟨⟨(R Z1012 u24 24),Z6088,(R Z1012 u24 24),(R Z1012 u24 24)⟩,⟨(R u121 Z2106 121),(R (R Z7101 u21 21) u85 85),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 Z2978 121),(R (R (R Z4828 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R Z5161 u42 42) u120 120),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u91 Z1379 91),Z6668,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u44 Z2436 44),Z7518,(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3265⟩,⟨⟨(R Z644 u141 141),Z5661,(R Z644 u141 141),(R Z644 u141 141)⟩,⟨Z1536,Z6833,Z1536,Z1536⟩,⟨Z2646,Z7725,Z2646,Z2646⟩,Z3879⟩,⟨⟨(R u1 Z833 1),(R Z5857 u120 120),(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R u37 Z1879 37),Z6983,(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R Z2830 u183 183),(R Z4564 u36 36)⟩,⟨⟨(R u88 Z1033 88),Z6270,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨(R Z2220 u108 108),Z7150,(R Z2220 u108 108),(R Z2220 u108 108)⟩,Z3074,(R (R (R Z4849 u8 8) u36 36) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4887 u8 8) u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1148,(R (R Z6406 u21 21) u85 85),Z1148,Z1148⟩,⟨(R u101 Z2317 101),(R (R Z7321 u21 21) u85 85),(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u121 Z3150 121)⟩,⟨⟨Z298,(R Z5377 u36 36),Z298,Z298⟩,⟨(R u27 Z1404 27),Z6726,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2482 u108 108),Z7566,(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3293⟩,⟨⟨(R u80 Z700 80),(R Z5748 u120 120),(R u80 Z700 80),(R u80 Z700 80)⟩,⟨(R u91 Z1585 91),Z6877,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2688,Z7806,Z2688,Z2688⟩,(R (R Z4024 u8 8) u72 72)⟩,⟨⟨Z921,Z5959,Z921,Z921⟩,⟨(R u37 Z1959 37),Z7025,(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u57 Z2918 57),Z4668⟩⟩,⟨⟨⟨Z88,(R Z5019 u36 36),Z88,Z88⟩,⟨(R (R u88 (R Z1250 u72 72) 88) u120 120),(R (R Z6438 u21 21) u85 85),(R (R u88 (R Z1250 u72 72) 88) u120 120),(R (R u88 (R Z1250 u72 72) 88) u120 120)⟩,⟨Z2374,Z7367,Z2374,Z2374⟩,Z3200⟩,⟨⟨(R u65 Z447 65),(R Z5444 u36 36),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1495 u85 85),(R (R Z6766 u21 21) u85 85),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2563,(R (R Z7607 u21 21) u85 85),Z2563,Z2563⟩,Z3509⟩,⟨⟨(R u80 Z754 80),(R Z5780 u36 36),(R u80 Z754 80),(R u80 Z754 80)⟩,⟨(R u88 Z1647 88),(R (R Z6919 u21 21) u85 85),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u101 Z2740 101),Z7841,(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z4144⟩,⟨⟨(R u27 Z954 27),Z6040,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u168 168),Z7066,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u168 168),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u168 168)⟩,(R u121 Z2943 121),(R (R Z4787 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u8 8) u132 132),(R Z5118 u42 42),(R (R (R Z162 u2 2) u8 8) u132 132),(R (R (R Z162 u2 2) u8 8) u132 132)⟩,⟨Z1344,Z6608,Z1344,Z1344⟩,⟨Z2411,Z7397,Z2411,Z2411⟩,Z3240⟩,⟨⟨(R u91 Z555 91),Z5595,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1512,Z6804,Z1512,Z1512⟩,⟨Z2616,(R (R Z7629 u21 21) u85 85),Z2616,Z2616⟩,Z3828⟩,⟨⟨(R u80 Z810 80),(R Z5804 u42 42),(R u80 Z810 80),(R u80 Z810 80)⟩,⟨(R Z1814 u103 103),Z6956,(R Z1814 u103 103),(R Z1814 u103 103)⟩,Z2798,Z4368⟩,⟨⟨Z1018,Z6096,Z1018,Z1018⟩,⟨(R (R Z2166 u74 74) u108 108),(R (R Z7105 u21 21) u85 85),(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,(R u121 Z2982 121),(R (R (R Z4834 u8 8) u72 72) u120 120)⟩⟩,⟨⟨⟨(R Z192 u72 72),Z5171,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u91 Z1383 91),Z6678,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u44 Z2441 44),Z7542,(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3270⟩,⟨⟨Z666,(R (R Z5708 u36 36) u42 42),Z666,Z666⟩,⟨Z1547,Z6850,Z1547,Z1547⟩,⟨Z2651,Z7782,Z2651,Z2651⟩,Z3884⟩,⟨⟨(R u65 Z872 65),(R Z5869 u120 120),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u101 Z1890 101),Z7001,(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R (R Z2855 u103 103) u120 120),(R (R Z4576 u36 36) u120 120)⟩,⟨⟨Z1095,Z6284,Z1095,Z1095⟩,⟨(R u44 Z2230 44),Z7161,(R u44 Z2230 44),(R u44 Z2230 44)⟩,(R Z3099 u108 108),(R (R Z4857 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4891 u8 8) u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u88 Z1182 88),(R (R Z6414 u21 21) u85 85),(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z2329,(R (R Z7327 u21 21) u85 85),Z2329,Z2329⟩,Z3174⟩,⟨⟨(R (R Z323 u8 8) u135 135),Z5403,(R (R Z323 u8 8) u135 135),(R (R Z323 u8 8) u135 135)⟩,⟨(R u91 Z1424 91),Z6730,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u121 Z2519 121),(R (R Z7583 u21 21) u85 85),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3300⟩,⟨⟨Z707,(R (R Z5755 u36 36) u42 42),Z707,Z707⟩,⟨(R u91 Z1592 91),Z6887,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2696 u120 120),Z7811,(R Z2696 u120 120),(R Z2696 u120 120)⟩,(R (R (R Z4036 u8 8) u72 72) u120 120)⟩,⟨⟨Z925,(R (R Z5978 u21 21) u85 85),Z925,Z925⟩,⟨(R u37 Z1969 37),Z7029,(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u121 Z2931 121),(R Z4712 u120 120)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z5026 u42 42),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1254,(R (R Z6444 u21 21) u85 85),Z1254,Z1254⟩,⟨Z2378,Z7374,Z2378,Z2378⟩,Z3204⟩,⟨⟨(R u10 Z471 10),Z5461,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨Z1500,Z6773,Z1500,Z1500⟩,⟨Z2578,(R (R Z7611 u21 21) u85 85),Z2578,Z2578⟩,Z3543⟩,⟨⟨(R u80 Z759 80),(R Z5786 u36 36),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u88 (R u80 Z1652 80) 88),Z6926,(R u88 (R u80 Z1652 80) 88),(R u88 (R u80 Z1652 80) 88)⟩,⟨Z2762,Z7847,Z2762,Z2762⟩,(R Z4156 u42 42)⟩,⟨⟨(R u91 Z977 91),Z6066,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R (R Z2060 u72 72) u103 103) u120 120),Z7086,(R (R (R Z2060 u72 72) u103 103) u120 120),(R (R (R Z2060 u72 72) u103 103) u120 120)⟩,(R u57 Z2948 57),(R (R (R Z4795 u8 8) u72 72) u120 120)⟩⟩,⟨⟨⟨(R (R (R (R Z167 u2 2) u8 8) u36 36) u132 132),(R Z5139 u42 42),(R (R (R (R Z167 u2 2) u8 8) u36 36) u132 132),(R (R (R (R Z167 u2 2) u8 8) u36 36) u132 132)⟩,⟨(R Z1357 u74 74),Z6620,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2421,(R (R Z7495 u21 21) u85 85),Z2421,Z2421⟩,Z3251⟩,⟨⟨Z565,Z5606,Z565,Z565⟩,⟨Z1516,(R (R Z6810 u21 21) u85 85),Z1516,Z1516⟩,⟨Z2627,Z7699,Z2627,Z2627⟩,Z3841⟩,⟨⟨(R u80 Z819 80),(R Z5816 u42 42),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨Z1854,(R (R Z6962 u21 21) u85 85),Z1854,Z1854⟩,(R Z2803 u120 120),Z4468⟩,⟨⟨Z1025,(R (R Z6118 u21 21) u85 85),Z1025,Z1025⟩,⟨Z2170,Z7125,Z2170,Z2170⟩,(R u121 (R u91 Z3029 91) 121),(R (R Z4838 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R Z5183 u120 120),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u91 Z1388 91),Z6696,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2449,Z7553,Z2449,Z2449⟩,Z3274⟩,⟨⟨Z671,(R Z5716 u36 36),Z671,Z671⟩,⟨Z1551,Z6855,Z1551,Z1551⟩,⟨Z2658,Z7786,Z2658,Z2658⟩,(R (R Z3988 u8 8) u72 72)⟩,⟨⟨Z894,Z5890,Z894,Z894⟩,⟨(R u101 Z1898 101),Z7006,(R u101 Z1898 101),(R u101 Z1898 101)⟩,Z2860,(R Z4594 u42 42)⟩,⟨⟨Z1115,(R (R Z6350 u21 21) u85 85),Z1115,Z1115⟩,⟨(R (R u44 (R (R Z2245 u36 36) u42 42) 44) u172 172),Z7167,(R (R u44 (R (R Z2245 u36 36) u42 42) 44) u172 172),(R (R u44 (R (R Z2245 u36 36) u42 42) 44) u172 172)⟩,(R Z3103 u108 108),(R (R (R Z4861 u8 8) u36 36) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z4866 u8 8) u36 36) u72 72),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u88 Z1136 88),Z6382,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R u37 Z2291 37),Z7172,(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u121 Z3136 121)⟩,⟨⟨(R (R (R (R Z269 u2 2) u8 8) u38 38) u134 134),(R (R Z5273 u36 36) u120 120),(R (R (R (R Z269 u2 2) u8 8) u38 38) u134 134),(R (R (R (R Z269 u2 2) u8 8) u38 38) u134 134)⟩,⟨(R u91 Z1393 91),Z6715,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2469,Z7558,Z2469,Z2469⟩,Z3279⟩,⟨⟨Z680,(R Z5724 u42 42),Z680,Z680⟩,⟨(R u27 Z1560 27),Z6870,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R (R Z2673 u36 36) u180 180),Z7792,(R (R Z2673 u36 36) u180 180),(R (R Z2673 u36 36) u180 180)⟩,(R (R Z4006 u8 8) u72 72)⟩,⟨⟨(R (R Z908 u2 2) u146 146),Z5946,(R (R Z908 u2 2) u146 146),(R (R Z908 u2 2) u146 146)⟩,⟨(R (R u101 Z1904 101) u103 103),Z7012,(R (R u101 Z1904 101) u103 103),(R (R u101 Z1904 101) u103 103)⟩,Z2867,(R Z4610 u42 42)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4901 u8 8) u72 72),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1200 u85 85),(R (R Z6425 u21 21) u85 85),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R (R Z2353 u38 38) u174 174),Z7344,(R (R Z2353 u38 38) u174 174),(R (R Z2353 u38 38) u174 174)⟩,Z3187⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R Z5412 u120 120),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u91 Z1429 91),Z6739,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2537,(R (R Z7597 u21 21) u85 85),Z2537,Z2537⟩,(R Z3311 u120 120)⟩,⟨⟨(R Z722 u74 74),(R (R Z5764 u36 36) u120 120),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R Z1628 u24 24),Z6895,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u37 Z2703 37),Z7834,(R u37 Z2703 37),(R u37 Z2703 37)⟩,(R (R Z4048 u8 8) u72 72)⟩,⟨⟨Z931,Z6006,Z931,Z931⟩,⟨(R u37 Z1974 37),Z7034,(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u121 Z2936 121),Z4726⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5084 u120 120),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6570,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2388,Z7387,Z2388,Z2388⟩,Z3209⟩,⟨⟨(R u27 Z518 27),(R Z5503 u120 120),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1505,(R (R Z6793 u21 21) u85 85),Z1505,Z1505⟩,⟨(R Z2590 u98 98),(R (R Z7622 u21 21) u85 85),(R Z2590 u98 98),(R Z2590 u98 98)⟩,Z3614⟩,⟨⟨Z768,(R Z5793 u42 42),Z768,Z768⟩,⟨(R (R (R Z1786 u33 33) u36 36) u163 163),Z6931,(R (R (R Z1786 u33 33) u36 36) u163 163),(R (R (R Z1786 u33 33) u36 36) u163 163)⟩,(R (R Z2777 u38 38) u182 182),Z4184⟩,⟨⟨Z989,Z6082,Z989,Z989⟩,⟨(R u121 Z2096 121),(R (R Z7096 u21 21) u85 85),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u121 Z2975 121),(R (R (R Z4803 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨Z182,(R Z5158 u42 42),Z182,Z182⟩,⟨(R u27 Z1371 27),Z6662,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R Z2433 u103 103),(R (R Z7500 u21 21) u85 85),(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3262⟩,⟨⟨Z621,Z5636,Z621,Z621⟩,⟨Z1530,(R (R Z6816 u21 21) u85 85),Z1530,Z1530⟩,⟨Z2642,Z7720,Z2642,Z2642⟩,Z3862⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z5850,(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨(R (R Z1868 u98 98) u108 108),(R (R Z6968 u21 21) u85 85),(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,Z2811,Z4544⟩,⟨⟨Z1030,(R (R Z6241 u21 21) u85 85),Z1030,Z1030⟩,⟨Z2214,Z7146,Z2214,Z2214⟩,(R u44 Z3066 44),(R (R Z4846 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R (R Z4872 u8 8) u42 42) u72 72) u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1140,Z6394,Z1140,Z1140⟩,⟨(R u101 Z2311 101),Z7316,(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u121 Z3143 121)⟩,⟨⟨(R Z295 u72 72),(R Z5363 u36 36),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u27 Z1401 27),Z6722,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u80 Z2476 80),Z7563,(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3283⟩,⟨⟨(R u10 Z690 10),(R Z5739 u120 120),(R u10 Z690 10),(R u10 Z690 10)⟩,⟨(R u27 Z1572 27),Z6874,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2681,Z7803,Z2681,Z2681⟩,(R (R (R Z4016 u8 8) u42 42) u72 72)⟩,⟨⟨Z913,Z5955,Z913,Z913⟩,⟨(R u101 Z1939 101),Z7022,(R u101 Z1939 101),(R u101 Z1939 101)⟩,Z2876,(R Z4658 u120 120)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5012 u36 36) u42 42),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u88 Z1238 88),(R (R Z6433 u21 21) u85 85),(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨Z2367,Z7364,Z2367,Z2367⟩,Z3196⟩,⟨⟨Z406,(R Z5433 u36 36),Z406,Z406⟩,⟨Z1476,Z6745,Z1476,Z1476⟩,⟨(R u34 Z2557 34),(R (R Z7603 u21 21) u85 85),(R u34 Z2557 34),(R u34 Z2557 34)⟩,(R Z3316 u120 120)⟩,⟨⟨(R u80 Z751 80),(R (R Z5775 u36 36) u120 120),(R u80 Z751 80),(R u80 Z751 80)⟩,⟨(R u88 Z1641 88),Z6899,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u101 Z2732 101),Z7838,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z4132⟩,⟨⟨Z935,Z6023,Z935,Z935⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u168 168),Z7057,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u168 168),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u168 168)⟩,(R u121 Z2940 121),(R (R (R Z4758 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5091,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1307,Z6594,Z1307,Z1307⟩,⟨(R Z2403 u175 175),Z7394,(R Z2403 u175 175),(R Z2403 u175 175)⟩,Z3233⟩,⟨⟨(R u91 Z548 91),Z5591,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1509,Z6800,Z1509,Z1509⟩,⟨Z2594,(R (R Z7626 u21 21) u85 85),Z2594,Z2594⟩,Z3776⟩,⟨⟨(R u80 Z806 80),(R Z5799 u42 42),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1801,Z6953,Z1801,Z1801⟩,Z2788,Z4292⟩,⟨⟨(R Z1014 u24 24),Z6090,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z2112,(R (R Z7102 u21 21) u85 85),Z2112,Z2112⟩,(R u121 Z2979 121),(R (R (R Z4829 u8 8) u42 42) u72 72)⟩⟩,⟨⟨⟨(R Z189 u72 72),(R Z5162 u42 42),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u91 Z1380 91),Z6672,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2437,Z7533,Z2437,Z2437⟩,Z3266⟩,⟨⟨Z651,(R Z5667 u36 36),Z651,Z651⟩,⟨Z1537,Z6834,Z1537,Z1537⟩,⟨Z2647,Z7771,Z2647,Z2647⟩,Z3880⟩,⟨⟨(R u1 Z840 1),(R Z5858 u120 120),(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R u37 Z1880 37),Z6986,(R u37 Z1880 37),(R u37 Z1880 37)⟩,Z2845,(R Z4568 u36 36)⟩,⟨⟨(R u88 Z1034 88),Z6272,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨(R Z2221 u108 108),Z7158,(R Z2221 u108 108),(R Z2221 u108 108)⟩,Z3089,(R (R Z4852 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4888 u8 8) u72 72),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1170 u21 21) u24 24),(R (R Z6407 u21 21) u85 85),(R (R Z1170 u21 21) u24 24),(R (R Z1170 u21 21) u24 24)⟩,⟨(R u101 Z2320 101),(R (R Z7323 u21 21) u85 85),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3158⟩,⟨⟨Z300,(R (R Z5378 u36 36) u120 120),Z300,Z300⟩,⟨(R u91 Z1421 91),Z6727,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u57 Z2490 57),(R (R Z7579 u21 21) u85 85),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3294⟩,⟨⟨(R u80 Z701 80),Z5750,(R u80 Z701 80),(R u80 Z701 80)⟩,⟨(R u91 Z1586 91),Z6881,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2689,Z7807,Z2689,Z2689⟩,(R (R Z4026 u8 8) u72 72)⟩,⟨⟨Z922,Z5973,Z922,Z922⟩,⟨(R u37 Z1960 37),Z7026,(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u57 Z2927 57),Z4670⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5021 u42 42),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R u88 (R Z1251 u72 72) 88) u120 120),(R (R Z6440 u21 21) u85 85),(R (R u88 (R Z1251 u72 72) 88) u120 120),(R (R u88 (R Z1251 u72 72) 88) u120 120)⟩,⟨Z2375,Z7369,Z2375,Z2375⟩,Z3201⟩,⟨⟨(R u65 Z450 65),Z5452,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1496,Z6768,Z1496,Z1496⟩,⟨Z2568,(R (R Z7608 u21 21) u85 85),Z2568,Z2568⟩,Z3510⟩,⟨⟨(R u80 Z755 80),(R (R Z5783 u36 36) u120 120),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u80 Z1648 80),Z6921,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R Z2748 u85 85),Z7842,(R Z2748 u85 85),(R Z2748 u85 85)⟩,Z4146⟩,⟨⟨(R u91 Z967 91),Z6046,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z2048,Z7067,Z2048,Z2048⟩,(R u121 Z2944 121),(R (R (R Z4789 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R (R (R (R Z163 u2 2) u8 8) u36 36) u132 132),Z5125,(R (R (R (R Z163 u2 2) u8 8) u36 36) u132 132),(R (R (R (R Z163 u2 2) u8 8) u36 36) u132 132)⟩,⟨(R Z1354 u74 74),Z6612,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨Z2412,(R (R Z7490 u21 21) u85 85),Z2412,Z2412⟩,Z3245⟩,⟨⟨(R u91 Z557 91),Z5596,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1513,Z6805,Z1513,Z1513⟩,⟨Z2621,(R (R Z7630 u21 21) u85 85),Z2621,Z2621⟩,Z3829⟩,⟨⟨(R u80 Z813 80),(R Z5805 u42 42),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R Z1817 u103 103),Z6957,(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R Z2800 u120 120),(R Z4432 u36 36)⟩,⟨⟨Z1019,Z6098,Z1019,Z1019⟩,⟨(R (R (R Z2167 u74 74) u98 98) u108 108),(R (R Z7106 u21 21) u85 85),(R (R (R Z2167 u74 74) u98 98) u108 108),(R (R (R Z2167 u74 74) u98 98) u108 108)⟩,(R u57 (R u27 Z3003 27) 57),(R (R Z4835 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z193 u72 72),(R Z5174 u120 120),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u91 Z1384 91),Z6682,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2443,Z7543,Z2443,Z2443⟩,Z3271⟩,⟨⟨Z668,(R Z5711 u36 36),Z668,Z668⟩,⟨Z1548,Z6851,Z1548,Z1548⟩,⟨Z2652,Z7783,Z2652,Z2652⟩,Z3886⟩,⟨⟨(R Z878 u85 85),(R Z5870 u120 120),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u101 Z1891 101),Z7003,(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R (R Z2856 u103 103) u120 120),(R Z4578 u36 36)⟩,⟨⟨Z1112,Z6286,Z1112,Z1112⟩,⟨(R u44 Z2233 44),Z7162,(R u44 Z2233 44),(R u44 Z2233 44)⟩,Z3100,(R (R Z4858 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z4894 u8 8) u72 72) u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u88 Z1183 88),(R (R Z6416 u21 21) u85 85),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z2332,(R (R Z7328 u21 21) u85 85),Z2332,Z2332⟩,Z3175⟩,⟨⟨(R (R Z324 u8 8) u135 135),(R Z5404 u120 120),(R (R Z324 u8 8) u135 135),(R (R Z324 u8 8) u135 135)⟩,⟨(R u91 Z1425 91),Z6732,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u121 Z2523 121),(R (R Z7584 u21 21) u85 85),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3302⟩,⟨⟨(R u80 Z711 80),(R (R Z5756 u36 36) u42 42),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u91 Z1596 91),(R (R Z6888 u21 21) u85 85),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2697,Z7812,Z2697,Z2697⟩,(R (R Z4038 u8 8) u72 72)⟩,⟨⟨Z926,(R (R Z5980 u21 21) u85 85),Z926,Z926⟩,⟨(R u37 Z1970 37),Z7030,(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u121 Z2932 121),(R Z4716 u120 120)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5065,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z6445 u21 21) u85 85),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2379,Z7383,Z2379,Z2379⟩,Z3205⟩,⟨⟨(R (R (R u10 (R Z481 u2 2) 10) u42 42) u138 138),Z5462,(R (R (R u10 (R Z481 u2 2) 10) u42 42) u138 138),(R (R (R u10 (R Z481 u2 2) 10) u42 42) u138 138)⟩,⟨Z1501,Z6774,Z1501,Z1501⟩,⟨Z2580,(R (R Z7618 u21 21) u85 85),Z2580,Z2580⟩,Z3564⟩,⟨⟨(R u80 Z760 80),(R Z5787 u36 36),(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6927,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2764,Z7849,Z2764,Z2764⟩,(R Z4174 u120 120)⟩,⟨⟨(R u91 Z979 91),Z6068,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R (R (R Z2061 u72 72) u103 103) u120 120),Z7089,(R (R (R Z2061 u72 72) u103 103) u120 120),(R (R (R Z2061 u72 72) u103 103) u120 120)⟩,(R u57 Z2950 57),(R (R Z4796 u8 8) u72 72)⟩⟩,⟨⟨⟨Z175,Z5146,Z175,Z175⟩,⟨(R Z1358 u74 74),Z6628,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2427,(R (R Z7496 u21 21) u85 85),Z2427,Z2427⟩,Z3257⟩,⟨⟨(R u44 (R u10 Z580 10) 44),(R (R Z5608 u36 36) u42 42),(R u44 (R u10 Z580 10) 44),(R u44 (R u10 Z580 10) 44)⟩,⟨Z1517,(R (R Z6812 u21 21) u85 85),Z1517,Z1517⟩,⟨Z2630,Z7700,Z2630,Z2630⟩,Z3858⟩,⟨⟨(R u80 Z822 80),(R Z5839 u120 120),(R u80 Z822 80),(R u80 Z822 80)⟩,⟨Z1863,(R (R Z6963 u21 21) u85 85),Z1863,Z1863⟩,Z2804,(R Z4476 u36 36)⟩,⟨⟨(R u88 Z1026 88),(R (R Z6120 u21 21) u85 85),(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R u44 Z2171 44),Z7126,(R u44 Z2171 44),(R u44 Z2171 44)⟩,(R u121 (R u91 Z3038 91) 121),(R (R (R Z4839 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z5184,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u91 Z1389 91),Z6697,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u44 Z2452 44),Z7554,(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3275⟩,⟨⟨(R u10 Z676 10),(R Z5718 u42 42),(R u10 Z676 10),(R u10 Z676 10)⟩,⟨Z1552,Z6857,Z1552,Z1552⟩,⟨Z2660,Z7787,Z2660,Z2660⟩,(R (R Z3992 u8 8) u72 72)⟩,⟨⟨Z896,(R (R Z5902 u21 21) u85 85),Z896,Z896⟩,⟨(R u101 Z1899 101),Z7007,(R u101 Z1899 101),(R u101 Z1899 101)⟩,Z2861,(R Z4596 u42 42)⟩,⟨⟨(R u88 Z1132 88),(R (R Z6352 u21 21) u85 85),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R (R u44 (R (R Z2249 u36 36) u42 42) 44) u172 172),Z7168,(R (R u44 (R (R Z2249 u36 36) u42 42) 44) u172 172),(R (R u44 (R (R Z2249 u36 36) u42 42) 44) u172 172)⟩,(R u57 Z3106 57),(R (R (R Z4862 u8 8) u36 36) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R (R Z4867 u8 8) u36 36) u72 72),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u88 Z1137 88),Z6384,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u101 Z2304 101),(R (R Z7307 u21 21) u85 85),(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u121 Z3137 121)⟩,⟨⟨(R (R (R (R Z270 u2 2) u8 8) u38 38) u134 134),(R Z5278 u42 42),(R (R (R (R Z270 u2 2) u8 8) u38 38) u134 134),(R (R (R (R Z270 u2 2) u8 8) u38 38) u134 134)⟩,⟨Z1394,Z6717,Z1394,Z1394⟩,⟨(R u80 Z2470 80),Z7559,(R u80 Z2470 80),(R u80 Z2470 80)⟩,Z3280⟩,⟨⟨Z681,(R Z5734 u120 120),Z681,Z681⟩,⟨(R u27 Z1566 27),Z6871,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2675,Z7793,Z2675,Z2675⟩,(R (R Z4008 u8 8) u72 72)⟩,⟨⟨(R (R Z909 u2 2) u146 146),Z5950,(R (R Z909 u2 2) u146 146),(R (R Z909 u2 2) u146 146)⟩,⟨(R u101 Z1933 101),Z7013,(R u101 Z1933 101),(R u101 Z1933 101)⟩,Z2870,(R Z4612 u42 42)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4902 u8 8) u72 72),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u88 Z1228 88),(R (R Z6426 u21 21) u85 85),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R (R (R Z2354 u38 38) u42 42) u174 174),Z7347,(R (R (R Z2354 u38 38) u42 42) u174 174),(R (R (R Z2354 u38 38) u42 42) u174 174)⟩,Z3192⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z5414 u120 120),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u91 Z1430 91),Z6742,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2541,(R (R Z7599 u21 21) u85 85),Z2541,Z2541⟩,(R Z3312 u120 120)⟩,⟨⟨Z724,(R Z5766 u36 36),Z724,Z724⟩,⟨(R Z1629 u16 16),Z6896,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u37 Z2706 37),Z7835,(R u37 Z2706 37),(R u37 Z2706 37)⟩,(R Z4086 u42 42)⟩,⟨⟨Z932,Z6008,Z932,Z932⟩,⟨Z2011,Z7035,Z2011,Z2011⟩,(R u121 Z2937 121),(R (R (R Z4741 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5085,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6578,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2389,Z7389,Z2389,Z2389⟩,Z3210⟩,⟨⟨(R u91 Z541 91),(R Z5504 u120 120),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1506,Z6795,Z1506,Z1506⟩,⟨(R Z2591 u98 98),(R (R Z7623 u21 21) u85 85),(R Z2591 u98 98),(R Z2591 u98 98)⟩,Z3616⟩,⟨⟨Z770,(R Z5794 u42 42),Z770,Z770⟩,⟨(R (R (R Z1787 u33 33) u36 36) u163 163),(R (R Z6946 u21 21) u85 85),(R (R (R Z1787 u33 33) u36 36) u163 163),(R (R (R Z1787 u33 33) u36 36) u163 163)⟩,(R (R Z2778 u38 38) u182 182),Z4186⟩,⟨⟨Z1005,Z6084,Z1005,Z1005⟩,⟨(R u121 Z2100 121),(R (R Z7098 u21 21) u85 85),(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u121 Z2976 121),(R (R Z4826 u8 8) u72 72)⟩⟩,⟨⟨⟨Z183,(R Z5159 u42 42),Z183,Z183⟩,⟨(R u27 Z1377 27),Z6664,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2434 u103 103),Z7513,(R Z2434 u103 103),(R Z2434 u103 103)⟩,Z3263⟩,⟨⟨(R Z640 u141 141),Z5641,(R Z640 u141 141),(R Z640 u141 141)⟩,⟨Z1531,(R (R Z6817 u21 21) u85 85),Z1531,Z1531⟩,⟨Z2644,Z7721,Z2644,Z2644⟩,Z3864⟩,⟨⟨(R u80 (R Z828 u72 72) 80),(R Z5853 u120 120),(R u80 (R Z828 u72 72) 80),(R u80 (R Z828 u72 72) 80)⟩,⟨(R Z1869 u108 108),(R (R Z6969 u21 21) u85 85),(R Z1869 u108 108),(R Z1869 u108 108)⟩,Z2813,Z4548⟩,⟨⟨Z1031,(R (R Z6242 u21 21) u85 85),Z1031,Z1031⟩,⟨(R Z2217 u108 108),Z7147,(R Z2217 u108 108),(R Z2217 u108 108)⟩,(R u44 Z3069 44),(R (R Z4847 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4885 u8 8) u72 72) u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1141,Z6396,Z1141,Z1141⟩,⟨(R u101 Z2313 101),Z7317,(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u121 Z3144 121)⟩,⟨⟨(R Z296 u72 72),(R (R Z5373 u36 36) u42 42),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u27 Z1402 27),Z6723,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u80 Z2477 80),Z7564,(R u80 Z2477 80),(R u80 Z2477 80)⟩,Z3284⟩,⟨⟨Z691,Z5741,Z691,Z691⟩,⟨(R u91 Z1580 91),Z6875,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2683,Z7804,Z2683,Z2683⟩,(R (R Z4020 u8 8) u72 72)⟩,⟨⟨Z914,Z5957,Z914,Z914⟩,⟨(R u101 Z1940 101),Z7023,(R u101 Z1940 101),(R u101 Z1940 101)⟩,(R Z2884 u24 24),(R Z4660 u120 120)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5015 u36 36),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u88 (R Z1248 u72 72) 88),(R (R Z6434 u21 21) u85 85),(R u88 (R Z1248 u72 72) 88),(R u88 (R Z1248 u72 72) 88)⟩,⟨Z2368,Z7365,Z2368,Z2368⟩,Z3198⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z5441,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨Z1483,Z6746,Z1483,Z1483⟩,⟨(R u34 Z2558 34),(R (R Z7604 u21 21) u85 85),(R u34 Z2558 34),(R u34 Z2558 34)⟩,Z3339⟩,⟨⟨(R u80 Z752 80),(R Z5776 u36 36),(R u80 Z752 80),(R u80 Z752 80)⟩,⟨(R u88 Z1643 88),Z6900,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u101 Z2734 101),Z7839,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z4138⟩,⟨⟨(R u27 Z941 27),Z6030,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u168 168),Z7062,(R (R (R Z2035 u8 8) u38 38) u168 168),(R (R (R Z2035 u8 8) u38 38) u168 168)⟩,(R u121 Z2941 121),(R (R (R Z4759 u8 8) u42 42) u72 72)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5115,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u10 Z1324 10),Z6600,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R Z2404 u175 175),Z7395,(R Z2404 u175 175),(R Z2404 u175 175)⟩,Z3236⟩,⟨⟨(R u91 Z550 91),Z5592,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1510,Z6801,Z1510,Z1510⟩,⟨Z2600,(R (R Z7627 u21 21) u85 85),Z2600,Z2600⟩,Z3787⟩,⟨⟨(R u80 Z807 80),(R Z5801 u42 42),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R Z1812 u103 103),Z6954,(R Z1812 u103 103),(R Z1812 u103 103)⟩,Z2796,Z4324⟩,⟨⟨(R Z1015 u24 24),Z6092,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R (R Z2164 u98 98) u108 108),(R (R Z7103 u21 21) u85 85),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,(R u121 Z2980 121),(R (R Z4832 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z190 u72 72),(R Z5163 u42 42),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u91 Z1381 91),Z6673,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2438,Z7535,Z2438,Z2438⟩,Z3268⟩,⟨⟨Z656,(R (R Z5668 u36 36) u120 120),Z656,Z656⟩,⟨Z1539,Z6837,Z1539,Z1539⟩,⟨Z2648,Z7772,Z2648,Z2648⟩,Z3881⟩,⟨⟨(R u65 Z859 65),(R Z5859 u120 120),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u37 Z1885 37),Z6988,(R u37 Z1885 37),(R u37 Z1885 37)⟩,Z2850,(R Z4570 u36 36)⟩,⟨⟨Z1035,Z6274,Z1035,Z1035⟩,⟨Z2222,Z7159,Z2222,Z2222⟩,Z3093,(R (R (R Z4855 u8 8) u72 72) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4889 u8 8) u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 Z1180 88),(R (R Z6408 u21 21) u85 85),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R u101 Z2322 101),(R (R Z7324 u21 21) u85 85),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3172⟩,⟨⟨(R (R Z321 u8 8) u135 135),(R Z5379 u36 36),(R (R Z321 u8 8) u135 135),(R (R Z321 u8 8) u135 135)⟩,⟨(R u91 Z1422 91),Z6728,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u57 Z2499 57),(R (R Z7580 u21 21) u85 85),(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3296⟩,⟨⟨Z705,(R (R Z5753 u36 36) u42 42),Z705,Z705⟩,⟨(R u91 Z1590 91),Z6882,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2693,Z7808,Z2693,Z2693⟩,(R (R Z4028 u8 8) u72 72)⟩,⟨⟨Z923,Z5975,Z923,Z923⟩,⟨(R u37 Z1961 37),Z7027,(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u57 Z2929 57),Z4672⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5022 u42 42),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R u88 (R Z1252 u72 72) 88) u120 120),(R (R Z6441 u21 21) u85 85),(R (R u88 (R Z1252 u72 72) 88) u120 120),(R (R u88 (R Z1252 u72 72) 88) u120 120)⟩,⟨Z2376,Z7371,Z2376,Z2376⟩,Z3202⟩,⟨⟨(R Z455 u74 74),(R Z5454 u36 36),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R Z1498 u85 85),Z6770,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2571,(R (R Z7609 u21 21) u85 85),Z2571,Z2571⟩,Z3512⟩,⟨⟨(R u80 Z757 80),(R (R Z5784 u36 36) u120 120),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u88 (R u80 Z1649 80) 88),Z6923,(R u88 (R u80 Z1649 80) 88),(R u88 (R u80 Z1649 80) 88)⟩,⟨Z2753,Z7845,Z2753,Z2753⟩,(R Z4152 u36 36)⟩,⟨⟨(R u91 Z971 91),(R (R Z6050 u21 21) u85 85),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R Z2058 u103 103) u120 120),(R (R Z7082 u21 21) u85 85),(R (R Z2058 u103 103) u120 120),(R (R Z2058 u103 103) u120 120)⟩,(R u121 Z2945 121),(R (R Z4793 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R (R Z164 u2 2) u8 8) u36 36) u132 132),Z5127,(R (R (R (R Z164 u2 2) u8 8) u36 36) u132 132),(R (R (R (R Z164 u2 2) u8 8) u36 36) u132 132)⟩,⟨Z1355,Z6616,Z1355,Z1355⟩,⟨Z2415,(R (R Z7492 u21 21) u85 85),Z2415,Z2415⟩,Z3246⟩,⟨⟨(R u91 Z558 91),Z5601,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1514,(R (R Z6807 u21 21) u85 85),Z1514,Z1514⟩,⟨Z2623,(R (R Z7631 u21 21) u85 85),Z2623,Z2623⟩,Z3830⟩,⟨⟨(R u80 Z815 80),(R (R Z5812 u42 42) u120 120),(R u80 Z815 80),(R u80 Z815 80)⟩,⟨Z1850,Z6958,Z1850,Z1850⟩,(R Z2801 u120 120),(R Z4436 u42 42)⟩,⟨⟨(R u88 Z1021 88),Z6100,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R (R Z2168 u74 74) u98 98),Z7119,(R (R Z2168 u74 74) u98 98),(R (R Z2168 u74 74) u98 98)⟩,(R u57 (R u27 Z3012 27) 57),(R (R Z4836 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z5176,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u91 Z1385 91),Z6688,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u44 Z2446 44),Z7544,(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3272⟩,⟨⟨Z669,(R (R Z5713 u36 36) u120 120),Z669,Z669⟩,⟨Z1549,Z6853,Z1549,Z1549⟩,⟨Z2654,Z7784,Z2654,Z2654⟩,(R (R Z3980 u8 8) u72 72)⟩,⟨⟨Z883,(R Z5871 u120 120),Z883,Z883⟩,⟨(R u101 Z1892 101),Z7004,(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R (R Z2857 u103 103) u120 120),(R Z4584 u36 36)⟩,⟨⟨Z1113,Z6288,Z1113,Z1113⟩,⟨(R u44 Z2242 44),Z7164,(R u44 Z2242 44),(R u44 Z2242 44)⟩,(R Z3101 u108 108),(R (R (R (R Z4859 u8 8) u36 36) u42 42) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4898 u8 8) u72 72) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 Z1184 88),(R (R Z6417 u21 21) u85 85),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z2345,(R (R Z7329 u21 21) u85 85),Z2345,Z2345⟩,Z3178⟩,⟨⟨(R Z326 u135 135),Z5405,(R Z326 u135 135),(R Z326 u135 135)⟩,⟨(R u91 Z1426 91),Z6734,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u121 Z2525 121),(R (R Z7585 u21 21) u85 85),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3303⟩,⟨⟨(R u80 Z712 80),(R (R (R Z5757 u36 36) u42 42) u120 120),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u91 Z1597 91),Z6890,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2698 u120 120),Z7814,(R Z2698 u120 120),(R Z2698 u120 120)⟩,(R (R Z4040 u8 8) u72 72)⟩,⟨⟨Z927,Z5996,Z927,Z927⟩,⟨(R u37 Z1971 37),Z7031,(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u121 Z2933 121),(R Z4718 u120 120)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5066,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z6448 u21 21) u85 85),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2380,Z7384,Z2380,Z2380⟩,Z3206⟩,⟨⟨(R (R (R u10 (R Z483 u2 2) 10) u42 42) u138 138),(R (R Z5464 u36 36) u42 42),(R (R (R u10 (R Z483 u2 2) 10) u42 42) u138 138),(R (R (R u10 (R Z483 u2 2) 10) u42 42) u138 138)⟩,⟨Z1502,Z6776,Z1502,Z1502⟩,⟨Z2582,(R (R Z7619 u21 21) u85 85),Z2582,Z2582⟩,Z3572⟩,⟨⟨Z761,(R Z5789 u42 42),Z761,Z761⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6928,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2768,Z7850,Z2768,Z2768⟩,Z4178⟩,⟨⟨(R u91 Z980 91),Z6070,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R (R (R Z2062 u72 72) u103 103) u120 120),Z7091,(R (R (R Z2062 u72 72) u103 103) u120 120),(R (R (R Z2062 u72 72) u103 103) u120 120)⟩,(R u57 Z2951 57),(R (R Z4800 u8 8) u72 72)⟩⟩,⟨⟨⟨Z176,(R (R Z5148 u36 36) u42 42),Z176,Z176⟩,⟨(R u27 Z1362 27),Z6654,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R Z2429 u103 103),(R (R Z7497 u21 21) u85 85),(R Z2429 u103 103),(R Z2429 u103 103)⟩,Z3258⟩,⟨⟨(R u80 Z596 80),(R Z5611 u36 36),(R u80 Z596 80),(R u80 Z596 80)⟩,⟨Z1518,(R (R Z6813 u21 21) u85 85),Z1518,Z1518⟩,⟨Z2632,Z7701,Z2632,Z2632⟩,Z3859⟩,⟨⟨(R u80 (R Z824 u72 72) 80),(R Z5847 u120 120),(R u80 (R Z824 u72 72) 80),(R u80 (R Z824 u72 72) 80)⟩,⟨(R (R Z1865 u98 98) u108 108),(R (R Z6965 u21 21) u85 85),(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,(R Z2805 u120 120),(R Z4516 u36 36)⟩,⟨⟨(R u88 Z1027 88),Z6146,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R u44 Z2175 44),Z7139,(R u44 Z2175 44),(R u44 Z2175 44)⟩,(R u121 (R u91 Z3040 91) 121),(R (R Z4843 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),(R Z5187 u120 120),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u91 Z1390 91),Z6700,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2463,Z7555,Z2463,Z2463⟩,Z3276⟩,⟨⟨(R u10 Z677 10),(R Z5719 u42 42),(R u10 Z677 10),(R u10 Z677 10)⟩,⟨Z1553,Z6858,Z1553,Z1553⟩,⟨Z2662,Z7788,Z2662,Z2662⟩,(R (R Z3996 u8 8) u72 72)⟩,⟨⟨Z898,Z5918,Z898,Z898⟩,⟨(R u101 Z1901 101),Z7008,(R u101 Z1901 101),(R u101 Z1901 101)⟩,Z2862,(R Z4600 u42 42)⟩,⟨⟨(R u88 Z1133 88),Z6366,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z2276,Z7169,Z2276,Z2276⟩,(R u57 Z3112 57),(R (R (R Z4863 u8 8) u36 36) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4869 u8 8) u42 42) u72 72),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1138,Z6385,Z1138,Z1138⟩,⟨(R u101 Z2307 101),Z7312,(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u121 Z3138 121)⟩,⟨⟨(R (R (R Z272 u2 2) u38 38) u134 134),(R Z5317 u36 36),(R (R (R Z272 u2 2) u38 38) u134 134),(R (R (R Z272 u2 2) u38 38) u134 134)⟩,⟨(R u27 Z1398 27),(R (R Z6718 u21 21) u85 85),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u80 Z2471 80),Z7560,(R u80 Z2471 80),(R u80 Z2471 80)⟩,Z3281⟩,⟨⟨(R u10 Z688 10),Z5735,(R u10 Z688 10),(R u10 Z688 10)⟩,⟨(R u27 Z1570 27),Z6872,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2676,Z7794,Z2676,Z2676⟩,(R (R (R Z4010 u8 8) u36 36) u72 72)⟩,⟨⟨Z910,Z5953,Z910,Z910⟩,⟨(R u101 Z1934 101),Z7014,(R u101 Z1934 101),(R u101 Z1934 101)⟩,Z2871,(R Z4614 u42 42)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4903 u8 8) u72 72),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u88 Z1229 88),(R (R Z6430 u21 21) u85 85),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R (R (R Z2355 u38 38) u42 42) u174 174),Z7349,(R (R (R Z2355 u38 38) u42 42) u174 174),(R (R (R Z2355 u38 38) u42 42) u174 174)⟩,Z3193⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z5431,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1446,Z6743,Z1446,Z1446⟩,⟨(R u34 Z2553 34),(R (R Z7600 u21 21) u85 85),(R u34 Z2553 34),(R u34 Z2553 34)⟩,(R Z3314 u120 120)⟩,⟨⟨Z738,(R Z5768 u36 36),Z738,Z738⟩,⟨(R (R Z1631 u16 16) u24 24),Z6897,(R (R Z1631 u16 16) u24 24),(R (R Z1631 u16 16) u24 24)⟩,⟨(R u37 Z2708 37),Z7836,(R u37 Z2708 37),(R u37 Z2708 37)⟩,(R Z4088 u42 42)⟩,⟨⟨Z933,Z6018,Z933,Z933⟩,⟨(R (R (R Z2032 u36 36) u38 38) u168 168),Z7036,(R (R (R Z2032 u36 36) u38 38) u168 168),(R (R (R Z2032 u36 36) u38 38) u168 168)⟩,(R u121 Z2938 121),(R (R Z4755 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5089,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6580,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2392,Z7390,Z2392,Z2392⟩,Z3211⟩,⟨⟨(R u91 Z544 91),(R Z5505 u120 120),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1507,Z6797,Z1507,Z1507⟩,⟨(R Z2592 u98 98),(R (R Z7624 u21 21) u85 85),(R Z2592 u98 98),(R Z2592 u98 98)⟩,Z3619⟩,⟨⟨Z776,(R Z5796 u42 42),Z776,Z776⟩,⟨(R (R (R Z1788 u33 33) u36 36) u163 163),Z6948,(R (R (R Z1788 u33 33) u36 36) u163 163),(R (R (R Z1788 u33 33) u36 36) u163 163)⟩,(R (R Z2779 u38 38) u182 182),(R Z4274 u36 36)⟩,⟨⟨(R Z1011 u24 24),Z6086,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R u121 Z2102 121),(R (R Z7099 u21 21) u85 85),(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u121 Z2977 121),(R (R Z4827 u8 8) u72 72)⟩⟩,⟨⟨⟨Z187,(R Z5160 u42 42),Z187,Z187⟩,⟨(R u91 Z1378 91),Z6666,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2435,Z7517,Z2435,Z2435⟩,Z3264⟩,⟨⟨(R Z643 u141 141),Z5656,(R Z643 u141 141),(R Z643 u141 141)⟩,⟨Z1535,Z6830,Z1535,Z1535⟩,⟨Z2645,Z7723,Z2645,Z2645⟩,Z3875⟩,⟨⟨(R u80 (R Z829 u72 72) 80),Z5854,(R u80 (R Z829 u72 72) 80),(R u80 (R Z829 u72 72) 80)⟩,⟨(R (R Z1870 u98 98) u108 108),(R (R Z6970 u21 21) u85 85),(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,(R Z2829 u183 183),(R (R Z4553 u36 36) u42 42)⟩,⟨⟨(R u88 Z1032 88),(R (R Z6244 u21 21) u85 85),(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨(R Z2219 u108 108),Z7149,(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R u44 Z3072 44),(R (R Z4848 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4886 u8 8) u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1146 u85 85),(R (R Z6405 u21 21) u85 85),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u101 Z2316 101),Z7318,(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u121 Z3149 121)⟩,⟨⟨(R Z297 u72 72),(R Z5376 u36 36),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u27 Z1403 27),Z6725,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u80 Z2481 80),Z7565,(R u80 Z2481 80),(R u80 Z2481 80)⟩,Z3291⟩,⟨⟨(R u80 Z699 80),(R Z5747 u120 120),(R u80 Z699 80),(R u80 Z699 80)⟩,⟨(R u91 Z1584 91),Z6876,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2687,Z7805,Z2687,Z2687⟩,(R (R Z4022 u8 8) u72 72)⟩,⟨⟨Z918,Z5958,Z918,Z918⟩,⟨(R u101 Z1941 101),Z7024,(R u101 Z1941 101),(R u101 Z1941 101)⟩,(R Z2885 u24 24),Z4662⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u98 98),(R (R Z5017 u36 36) u120 120),(R (R Z87 u74 74) u98 98),(R (R Z87 u74 74) u98 98)⟩,⟨(R (R u88 Z1249 88) u120 120),(R (R Z6436 u21 21) u85 85),(R (R u88 Z1249 88) u120 120),(R (R u88 Z1249 88) u120 120)⟩,⟨Z2369,Z7366,Z2369,Z2369⟩,Z3199⟩,⟨⟨(R u65 Z443 65),Z5443,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1494 u85 85),Z6747,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u34 Z2560 34),(R (R Z7606 u21 21) u85 85),(R u34 Z2560 34),(R u34 Z2560 34)⟩,Z3508⟩,⟨⟨(R u80 Z753 80),(R (R Z5779 u36 36) u120 120),(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R u88 (R u80 Z1646 80) 88),Z6918,(R u88 (R u80 Z1646 80) 88),(R u88 (R u80 Z1646 80) 88)⟩,⟨(R u101 Z2738 101),Z7840,(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z4142⟩,⟨⟨(R u27 Z945 27),Z6038,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R (R (R Z2036 u8 8) u36 36) u168 168),Z7065,(R (R (R Z2036 u8 8) u36 36) u168 168),(R (R (R Z2036 u8 8) u36 36) u168 168)⟩,(R u121 Z2942 121),(R (R Z4766 u8 8) u72 72)⟩⟩,⟨⟨⟨Z141,Z5116,Z141,Z141⟩,⟨Z1329,Z6606,Z1329,Z1329⟩,⟨(R Z2406 u175 175),Z7396,(R Z2406 u175 175),(R Z2406 u175 175)⟩,Z3239⟩,⟨⟨(R u91 Z554 91),(R Z5594 u120 120),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1511,Z6802,Z1511,Z1511⟩,⟨Z2613,(R (R Z7628 u21 21) u85 85),Z2613,Z2613⟩,Z3792⟩,⟨⟨(R u80 Z809 80),(R (R Z5803 u42 42) u120 120),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R Z1813 u103 103),Z6955,(R Z1813 u103 103),(R Z1813 u103 103)⟩,Z2797,Z4348⟩,⟨⟨(R u88 Z1016 88),Z6094,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R (R (R Z2165 u74 74) u98 98) u108 108),(R (R Z7104 u21 21) u85 85),(R (R (R Z2165 u74 74) u98 98) u108 108),(R (R (R Z2165 u74 74) u98 98) u108 108)⟩,(R u121 Z2981 121),(R (R Z4833 u8 8) u72 72)⟩⟩,⟨⟨⟨Z191,Z5165,Z191,Z191⟩,⟨(R u91 Z1382 91),Z6676,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u44 Z2440 44),Z7541,(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3269⟩,⟨⟨Z665,Z5691,Z665,Z665⟩,⟨Z1546,Z6848,Z1546,Z1546⟩,⟨Z2649,Z7774,Z2649,Z2649⟩,Z3882⟩,⟨⟨(R u65 Z866 65),(R Z5863 u120 120),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R (R (R u37 (R Z1888 u33 33) 37) u38 38) u165 165),Z6990,(R (R (R u37 (R Z1888 u33 33) 37) u38 38) u165 165),(R (R (R u37 (R Z1888 u33 33) 37) u38 38) u165 165)⟩,(R (R Z2853 u103 103) u120 120),(R (R Z4574 u36 36) u120 120)⟩,⟨⟨Z1039,Z6282,Z1039,Z1039⟩,⟨(R u44 Z2229 44),Z7160,(R u44 Z2229 44),(R u44 Z2229 44)⟩,Z3096,(R (R Z4856 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4890 u8 8) u72 72) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 Z1181 88),(R (R Z6413 u21 21) u85 85),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z2325,(R (R Z7326 u21 21) u85 85),Z2325,Z2325⟩,Z3173⟩,⟨⟨(R (R Z322 u8 8) u135 135),(R Z5383 u42 42),(R (R Z322 u8 8) u135 135),(R (R Z322 u8 8) u135 135)⟩,⟨(R u91 Z1423 91),Z6729,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u121 Z2516 121),(R (R Z7582 u21 21) u85 85),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3297⟩,⟨⟨Z706,(R (R Z5754 u36 36) u42 42),Z706,Z706⟩,⟨(R u91 Z1591 91),Z6883,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2695 u120 120),Z7810,(R Z2695 u120 120),(R Z2695 u120 120)⟩,(R (R Z4032 u8 8) u72 72)⟩,⟨⟨Z924,(R (R Z5977 u21 21) u85 85),Z924,Z924⟩,⟨(R u37 Z1962 37),Z7028,(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u121 Z2930 121),(R Z4710 u120 120)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z5023 u42 42),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R u88 (R Z1253 u72 72) 88) u120 120),(R (R Z6442 u21 21) u85 85),(R (R u88 (R Z1253 u72 72) 88) u120 120),(R (R u88 (R Z1253 u72 72) 88) u120 120)⟩,⟨Z2377,Z7372,Z2377,Z2377⟩,Z3203⟩,⟨⟨(R u10 Z460 10),(R Z5460 u120 120),(R u10 Z460 10),(R u10 Z460 10)⟩,⟨(R Z1499 u85 85),Z6771,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2574,(R (R Z7610 u21 21) u85 85),Z2574,Z2574⟩,Z3515⟩,⟨⟨(R u80 Z758 80),(R (R Z5785 u36 36) u120 120),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u88 Z1650 88),Z6924,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2755,Z7846,Z2755,Z2755⟩,(R Z4154 u42 42)⟩,⟨⟨(R u91 Z973 91),(R (R Z6052 u21 21) u85 85),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R (R Z2059 u72 72) u103 103),Z7084,(R (R Z2059 u72 72) u103 103),(R (R Z2059 u72 72) u103 103)⟩,(R u57 Z2947 57),(R (R Z4794 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z165 u2 2) u36 36) u132 132),Z5136,(R (R (R Z165 u2 2) u36 36) u132 132),(R (R (R Z165 u2 2) u36 36) u132 132)⟩,⟨(R Z1356 u74 74),Z6618,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2418,(R (R Z7493 u21 21) u85 85),Z2418,Z2418⟩,Z3247⟩,⟨⟨Z560,Z5602,Z560,Z560⟩,⟨Z1515,(R (R Z6809 u21 21) u85 85),Z1515,Z1515⟩,⟨Z2626,(R (R Z7632 u21 21) u85 85),Z2626,Z2626⟩,Z3835⟩,⟨⟨(R u80 Z816 80),(R (R Z5813 u42 42) u120 120),(R u80 Z816 80),(R u80 Z816 80)⟩,⟨Z1851,(R (R Z6960 u21 21) u85 85),Z1851,Z1851⟩,(R Z2802 u120 120),Z4448⟩,⟨⟨(R u88 Z1022 88),(R (R Z6117 u21 21) u85 85),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R (R (R Z2169 u74 74) u98 98) u108 108),Z7122,(R (R (R Z2169 u74 74) u98 98) u108 108),(R (R (R Z2169 u74 74) u98 98) u108 108)⟩,(R u57 (R u27 Z3014 27) 57),(R (R Z4837 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z5177,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u91 Z1387 91),Z6692,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u44 Z2447 44),Z7552,(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3273⟩,⟨⟨Z670,(R Z5714 u36 36),Z670,Z670⟩,⟨Z1550,Z6854,Z1550,Z1550⟩,⟨Z2656,Z7785,Z2656,Z2656⟩,(R (R Z3984 u8 8) u72 72)⟩,⟨⟨Z884,Z5874,Z884,Z884⟩,⟨(R u101 Z1893 101),Z7005,(R u101 Z1893 101),(R u101 Z1893 101)⟩,(R Z2858 u103 103),(R Z4592 u42 42)⟩,⟨⟨Z1114,(R (R Z6349 u21 21) u85 85),Z1114,Z1114⟩,⟨(R (R u44 (R (R Z2244 u36 36) u42 42) 44) u172 172),Z7165,(R (R u44 (R (R Z2244 u36 36) u42 42) 44) u172 172),(R (R u44 (R (R Z2244 u36 36) u42 42) 44) u172 172)⟩,(R Z3102 u108 108),(R (R (R Z4860 u8 8) u36 36) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z4899 u8 8) u72 72) u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1193,(R (R Z6418 u21 21) u85 85),Z1193,Z1193⟩,⟨(R (R (R Z2350 u38 38) u42 42) u174 174),(R (R Z7330 u21 21) u85 85),(R (R (R Z2350 u38 38) u42 42) u174 174),(R (R (R Z2350 u38 38) u42 42) u174 174)⟩,Z3180⟩,⟨⟨Z343,(R Z5408 u120 120),Z343,Z343⟩,⟨(R u91 Z1427 91),(R (R Z6735 u21 21) u85 85),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u121 Z2529 121),(R (R Z7586 u21 21) u85 85),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3306⟩,⟨⟨(R u80 Z713 80),(R (R Z5758 u36 36) u42 42),(R u80 Z713 80),(R u80 Z713 80)⟩,⟨(R u91 Z1598 91),Z6892,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2699 u120 120),Z7815,(R Z2699 u120 120),(R Z2699 u120 120)⟩,(R (R Z4042 u8 8) u72 72)⟩,⟨⟨Z929,Z5997,Z929,Z929⟩,⟨(R u37 Z1972 37),Z7032,(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u121 Z2934 121),(R Z4720 u120 120)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5072,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z6498,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2381,Z7385,Z2381,Z2381⟩,Z3207⟩,⟨⟨(R (R (R u10 (R Z484 u2 2) 10) u42 42) u138 138),(R Z5472 u36 36),(R (R (R u10 (R Z484 u2 2) 10) u42 42) u138 138),(R (R (R u10 (R Z484 u2 2) 10) u42 42) u138 138)⟩,⟨Z1503,Z6777,Z1503,Z1503⟩,⟨Z2585,(R (R Z7620 u21 21) u85 85),Z2585,Z2585⟩,Z3579⟩,⟨⟨Z764,(R Z5790 u42 42),Z764,Z764⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6929,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R (R Z2774 u38 38) u182 182),Z7852,(R (R Z2774 u38 38) u182 182),(R (R Z2774 u38 38) u182 182)⟩,Z4180⟩,⟨⟨(R u91 Z982 91),Z6072,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R (R (R Z2086 u33 33) u42 42) u169 169),Z7092,(R (R (R Z2086 u33 33) u42 42) u169 169),(R (R (R Z2086 u33 33) u42 42) u169 169)⟩,(R u121 Z2973 121),(R (R Z4801 u8 8) u72 72)⟩⟩,⟨⟨⟨Z177,(R (R Z5153 u36 36) u120 120),Z177,Z177⟩,⟨(R u27 Z1364 27),Z6658,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R Z2430 u103 103),(R (R Z7498 u21 21) u85 85),(R Z2430 u103 103),(R Z2430 u103 103)⟩,Z3259⟩,⟨⟨(R u80 Z608 80),(R Z5612 u36 36),(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1519,(R (R Z6814 u21 21) u85 85),Z1519,Z1519⟩,⟨Z2639,Z7703,Z2639,Z2639⟩,Z3860⟩,⟨⟨(R u80 (R Z825 u72 72) 80),(R Z5848 u120 120),(R u80 (R Z825 u72 72) 80),(R u80 (R Z825 u72 72) 80)⟩,⟨(R (R Z1866 u98 98) u108 108),(R (R Z6966 u21 21) u85 85),(R (R Z1866 u98 98) u108 108),(R (R Z1866 u98 98) u108 108)⟩,Z2806,(R Z4520 u42 42)⟩,⟨⟨(R u88 Z1028 88),Z6162,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z2207,Z7142,Z2207,Z2207⟩,(R u121 (R u91 Z3041 91) 121),(R (R Z4844 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),(R Z5189 u120 120),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u91 Z1391 91),Z6708,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2464,Z7556,Z2464,Z2464⟩,Z3277⟩,⟨⟨(R u10 Z678 10),(R (R Z5721 u42 42) u120 120),(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u27 Z1554 27),Z6860,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2665,Z7789,Z2665,Z2665⟩,(R (R Z4000 u8 8) u72 72)⟩,⟨⟨(R (R Z906 u2 2) u146 146),Z5922,(R (R Z906 u2 2) u146 146),(R (R Z906 u2 2) u146 146)⟩,⟨(R u101 Z1902 101),Z7010,(R u101 Z1902 101),(R u101 Z1902 101)⟩,Z2864,(R (R Z4606 u42 42) u120 120)⟩,⟨⟨(R u88 Z1134 88),Z6370,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u37 Z2278 37),Z7170,(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u57 Z3118 57),(R (R (R (R Z4864 u8 8) u36 36) u72 72) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24890 ok24890)

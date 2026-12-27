import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s18318 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1112510063367127048) (lf 57349) (lf 57349)) (lf 1531963) (lf 2007273) (lf 3195211)) (node (node (lf 14161207443) (lf 130851011411976) (lf 14161207443) (lf 14161207443)) (lf 954875284611965122) (lf 9372026984762366017710) (lf 878307490923020316)) (node (node (lf 1810589) (lf 129752707727386) (lf 1810589) (lf 1810589)) (lf 8043744303020015894674) (lf 17114833147) (lf 85771571003420)) (node (node (lf 15704998062) (lf 8117360113933724549152) (lf 15704998062) (lf 15704998062)) (lf 9298167940976811344028) (lf 141304224751809) (lf 1080981568782778396))) (node (node (node (lf 1105927) (lf 16577495108) (lf 1105927) (lf 1105927)) (lf 16913006748) (lf 1908841) (lf 3195235)) (node (node (lf 14429642899) (lf 990866690986868744) (lf 14429642899) (lf 14429642899)) (lf 110514207752328) (lf 1153054011597586608) (lf 136352529055796)) (node (node (lf 1318945) (lf 122057602613296) (lf 1318945) (lf 1318945)) (lf 122609976631495) (lf 141304224768221) (lf 16107307060)) (node (node (lf 12953460911) (lf 9445723845626832846880) (lf 12953460911) (lf 12953460911)) (lf 140202699579551) (lf 3178761) (lf 1117002670428586030))) (node (node (node (lf 145137145552900) (lf 16577839214) (lf 145137145552900) (lf 145137145552900)) (lf 12819226783) (lf 7449976939) (lf 3416479)) (node (node (lf 32437673631771) (lf 140746884644876) (lf 32437673631771) (lf 32437673631771)) (lf 1925315) (lf 8389599349) (lf 126457260564582)) (node (node (lf 106113677893777) (lf 129755660517446) (lf 106113677893777) (lf 106113677893777)) (lf 8120967193) (lf 115457138711704186634747966) (lf 1144031962760986710)) (node (node (lf 169328549208114) (lf 8117459212916736180292) (lf 169328549208114) (lf 169328549208114)) (lf 53332689952801) (lf 3277089) (lf 1008923977697722454))) (node (node (node (lf 112160656195725) (lf 76974940848136) (lf 112160656195725) (lf 112160656195725)) (lf 9445602264933327044768) (lf 16980484331) (lf 117657408553027)) (node (node (lf 10805813403) (lf 8191246158425383026700) (lf 10805813403) (lf 10805813403)) (lf 7449862223) (lf 2023639) (lf 1117015865977405536)) (node (node (lf 15503581351) (lf 130856782774366) (lf 15503581351) (lf 15503581351)) (lf 68725718605909) (lf 70927023841345) (lf 8265006119719660945432)) (node (node (lf 2023591) (lf 1153042459476590672) (lf 2023591) (lf 2023591)) (lf 123709958095008) (lf 3506491) (lf 9150621006130030886998)))) (node (node (node (node (lf 90119) (lf 16577036300) (lf 90119) (lf 90119)) (lf 16845889723) (lf 2007237) (lf 3244369)) (node (node (lf 14295474329) (lf 8117261021547782684680) (lf 14295474329) (lf 14295474329)) (lf 12027736546106338197510) (lf 9372022478413690945710) (lf 878307491057238046)) (node (node (lf 86441664369572614550798358) (lf 108862389141536) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 7852499029) (lf 17114816747) (lf 963857191340261406)) (node (node (lf 11142328850567662002214) (lf 8560172043696106668064) (lf 11142328850567662002214) (lf 11142328850567662002214)) (lf 1826911) (lf 141303956250817) (lf 1117024659587399710))) (node (node (node (lf 4764917767) (lf 655411) (lf 4764917767) (lf 4764917767)) (lf 8523358271) (lf 1908967) (lf 3285391)) (node (node (lf 7895918115861830975622) (lf 9445804897225986129928) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 745551) (lf 2007251) (lf 109964250579008)) (node (node (lf 53330676293657) (lf 140749300564016) (lf 53330676293657) (lf 53330676293657)) (lf 1108003719927611542) (lf 141304224719069) (lf 131954281414720)) (node (node (lf 132504104607919) (lf 8707908125872637149216) (lf 132504104607919) (lf 132504104607919)) (lf 9371954918371161129118) (lf 3178765) (lf 1117024661466447930))) (node (node (node (lf 110511187435657) (lf 135800424103968) (lf 110511187435657) (lf 110511187435657)) (lf 70922862469153) (lf 1941739) (lf 3383707)) (node (node (lf 85232590957989897410068490) (lf 8191075021639542636556) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 15906480325) (lf 2040053) (lf 136352865214584)) (node (node (lf 123705863905425) (lf 14898937936) (lf 123705863905425) (lf 123705863905425)) (lf 6376087579) (lf 141304358887647) (lf 1144037460319125600)) (node (node (lf 1515699) (lf 1062957271447371844) (lf 1515699) (lf 1515699)) (lf 6510321697) (lf 3211569) (lf 1117015866312949856))) (node (node (node (lf 97316510998665) (lf 8190984947447971807240) (lf 97316510998665) (lf 97316510998665)) (lf 811075) (lf 1135039063399416012) (lf 126456924602470)) (node (node (lf 14832345243) (lf 1044912086343876620) (lf 14832345243) (lf 14832345243)) (lf 184724396580942) (lf 113643749955258445950943288) (lf 1135033563021803622)) (node (node (lf 1515697) (lf 130857722298476) (lf 1515697) (lf 1515697)) (lf 12839492374438441861204) (lf 70926889590881) (lf 7896161310237346398232)) (node (node (lf 4362543157) (lf 8707908158857985982556) (lf 4362543157) (lf 4362543157)) (lf 13060772241828601151522) (lf 3522881) (lf 1144046261780856928)))) (node (node (node (node (lf 548883) (lf 16577151002) (lf 548883) (lf 548883)) (lf 12953542813) (lf 131407277777095) (lf 3178845)) (node (node (lf 14228357266) (lf 8781370829800298774536) (lf 14228357266) (lf 14228357266)) (lf 8486430125394151096454) (lf 132507192074417) (lf 13423370284)) (node (node (lf 122606352326807) (lf 127554087092256) (lf 122606352326807) (lf 122606352326807)) (lf 134705007206597) (lf 9372081034554964132026) (lf 9664102444)) (node (node (lf 131404458762415) (lf 990879885126402080) (lf 131404458762415) (lf 131404458762415)) (lf 69825364451415) (lf 9482770506747171700928) (lf 131955757334572))) (node (node (node (lf 13355786375) (lf 14765416540) (lf 13355786375) (lf 13355786375)) (lf 8523341871) (lf 1974505) (lf 3539315)) (node (node (lf 3825410057) (lf 107761535320076) (lf 3825410057) (lf 3825410057)) (lf 1695949) (lf 2023635) (lf 1035935129564659776)) (node (node (lf 88521357598865) (lf 122058944790596) (lf 88521357598865) (lf 88521357598865)) (lf 8120885333) (lf 17249050845) (lf 123158725263456)) (node (node (lf 16174686353) (lf 8117459201921619902512) (lf 16174686353) (lf 16174686353)) (lf 6510338141) (lf 3293453) (lf 1144024269400817728))) (node (node (node (lf 106507) (lf 1112510067393658948) (lf 106507) (lf 106507)) (lf 141300197744801) (lf 1925347) (lf 107212853870620)) (node (node (lf 981886983818403986) (lf 7305703363693911605260) (lf 981886983818403986) (lf 981886983818403986)) (lf 15906480269) (lf 2007253) (lf 1008922877850550356)) (node (node (lf 8265006124671624773784) (lf 17180917840) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 14832853147) (lf 9445881521099734106334) (lf 139654084034686)) (node (node (lf 2023609) (lf 1153030364848586822) (lf 2023609) (lf 2023609)) (lf 8657838161) (lf 3424565) (lf 1144050658216755320))) (node (node (node (lf 96766755176584) (lf 87970057289736) (lf 96766755176584) (lf 96766755176584)) (lf 1859779) (lf 13503516619794991923246) (lf 136352529252472)) (node (node (lf 10805813389) (lf 9445732841830971326476) (lf 10805813389) (lf 10805813389)) (lf 184724396580942) (lf 1153058410315284664) (lf 139654084452478)) (node (node (lf 1908921) (lf 7305793443383040573466) (lf 1908921) (lf 1908921)) (lf 12839492374438441811996) (lf 141304359002361) (lf 1080981568514342936)) (node (lf 8120705081) (lf 15638225093) (lf 3227973) (lf 1135043461646352504)))) (node (node (node (node (lf 13020315782) (lf 16577331248) (lf 13020315782) (lf 13020315782)) (lf 12886425756) (lf 9076870068535266394278) (lf 3342685)) (node (node (lf 5838725143) (lf 8191246156226359771144) (lf 5838725143) (lf 5838725143)) (lf 110514274869385) (lf 1153054011731837160) (lf 1008913530592428078)) (node (node (lf 8191210140627843104918) (lf 107763951239216) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1098999269653364932) (lf 68727329366109) (lf 136349106503724)) (node (node (lf 1450033) (lf 8191345248612301635616) (lf 1450033) (lf 1450033)) (lf 105785658228184424664121374) (lf 9482761497348356702400) (lf 1135043453861691436))) (node (node (node (lf 1122313) (lf 16577790056) (lf 1122313) (lf 1122313)) (lf 17114341567) (lf 16712081641) (lf 3187075)) (node (node (lf 12416458905) (lf 122055186694156) (lf 12416458905) (lf 12416458905)) (lf 1695939) (lf 1859795) (lf 1144021520621748288)) (node (node (lf 123705863954577) (lf 140750642741316) (lf 123705863954577) (lf 123705863954577)) (lf 8120885273) (lf 2089087) (lf 139651399680126)) (node (node (lf 483379) (lf 1044931877553176624) (lf 483379) (lf 483379)) (lf 6510338129) (lf 3490077) (lf 9371954901322555981888))) (node (node (node (lf 1206988890263601156) (lf 1112511167039520838) (lf 1206988890263601156) (lf 1206988890263601156)) (lf 12953460897) (lf 200119438647402) (lf 107214867136570)) (node (node (lf 51129505521691) (lf 8560172032700990390284) (lf 51129505521691) (lf 51129505521691)) (lf 6376005711) (lf 974935) (lf 1035951072684589152)) (node (node (lf 1368103) (lf 130856648556636) (lf 1368103) (lf 1368103)) (lf 14698569883) (lf 9408965512754617893054) (lf 1080949682676662296)) (node (node (lf 1564839) (lf 8781650087062056714310) (lf 1564839) (lf 1564839)) (lf 123710025212065) (lf 3359035) (lf 9150593983432754987092))) (node (node (node (lf 1204243) (lf 9127460872) (lf 1204243) (lf 1204243)) (lf 178125514752004) (lf 140203907735727) (lf 954870333587488792)) (node (node (lf 121506840682637) (lf 108861986488346) (lf 121506840682637) (lf 121506840682637)) (lf 14295916691) (lf 8523849851) (lf 109961364504600)) (node (node (lf 1523886) (lf 8191345245313766752282) (lf 1523886) (lf 1523886)) (lf 139103322218701) (lf 141304358904033) (lf 9150593950447406153752)) (node (lf 16711688377) (lf 16443613417) (lf 3162439) (lf 12013600776))))) (node (node (node (node (node (lf 90117) (lf 9395658764) (lf 90117) (lf 90117)) (lf 1414197357364863026) (lf 1908933) (lf 3244363)) (node (node (lf 14161240211) (lf 140746616209416) (lf 14161240211) (lf 14161240211)) (lf 1630279) (lf 8855513644349823500462) (lf 109964250284060)) (node (node (lf 1302559) (lf 130852219371546) (lf 1302559) (lf 1302559)) (lf 1744981) (lf 16980599019) (lf 1008892088102420508)) (node (node (lf 59926672416781) (lf 8191147090228696973344) (lf 59926672416781) (lf 59926672416781)) (lf 9298167940976811278492) (lf 141304224686305) (lf 1080987066340999196))) (node (node (node (lf 1543577607) (lf 13289021510) (lf 1543577607) (lf 1543577607)) (lf 4362592315) (lf 197920146923622) (lf 3309929)) (node (node (lf 10671546503) (lf 8707854069482969071624) (lf 10671546503) (lf 10671546503)) (lf 1044945627757707400) (lf 111830139851395718072385586) (lf 878307492936286266)) (node (node (lf 35736342749213) (lf 127555160834096) (lf 35736342749213) (lf 35736342749213)) (lf 122609976533143) (lf 17249050875) (lf 109963646206010)) (node (node (lf 11879702673) (lf 8707863089876363362336) (lf 11879702673) (lf 11879702673)) (lf 9371954918371161194702) (lf 3211529) (lf 1144024268192858158))) (node (node (node (lf 9731907719) (lf 17181335680) (lf 9731907719) (lf 9731907719)) (lf 17114325167) (lf 7449960547) (lf 3441021)) (node (node (lf 85232590831888008332066826) (lf 6493974566855176880140) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 1925339) (lf 8389566549) (lf 16107765771)) (node (node (lf 123705863938193) (lf 130855172161606) (lf 123705863938193) (lf 123705863938193)) (lf 1794139) (lf 115457138711704186634616894) (lf 131956428898400)) (node (node (lf 1387172460663054386) (lf 8781541999571487998020) (lf 1387172460663054386) (lf 1387172460663054386)) (lf 70925010329633) (lf 3408175) (lf 131955758268502))) (node (node (node (lf 13691388045) (lf 7305541231908302716936) (lf 13691388045) (lf 13691388045)) (lf 565315) (lf 16980517101) (lf 123154966773771)) (node (node (lf 121506840682651) (lf 8560181039900245147660) (lf 121506840682651) (lf 121506840682651)) (lf 14966972615) (lf 8121131113) (lf 1135030264486920288)) (node (node (lf 1450151) (lf 140752387571806) (lf 1450151) (lf 1450151)) (lf 68725718605853) (lf 70927023808609) (lf 963880281621315608)) (node (node (lf 2023575) (lf 1071978764487606352) (lf 2023575) (lf 2023575)) (lf 1153045214564941984) (lf 3522875) (lf 1117024663345496150)))) (node (node (node (node (lf 155655) (lf 1112496869495832588) (lf 155655) (lf 155655)) (lf 1532059) (lf 1099008067021586628) (lf 3260753)) (node (node (lf 10470228114) (lf 720650712538939400) (lf 10470228114) (lf 10470228114)) (lf 127008023044231) (lf 141303419363565) (lf 109964250300446)) (node (node (lf 10551960982613844549654) (lf 10738073632) (lf 10551960982613844549654) (lf 10551960982613844549654)) (lf 121510330785989) (lf 17114816731) (lf 1008893187614048286)) (node (node (lf 1360147564766552102) (lf 8707745996286051516448) (lf 1360147564766552102) (lf 1360147564766552102)) (lf 69825498701911) (lf 141303956119745) (lf 1116998268757737516))) (node (node (node (lf 4765048839) (lf 1466448) (lf 4765048839) (lf 4765048839)) (lf 4228341807) (lf 16175145191) (lf 3309935)) (node (node (lf 1253401) (lf 84671790792716) (lf 1253401) (lf 1253401)) (lf 876623) (lf 2007219) (lf 954870336271843392)) (node (node (lf 10625756967207516209176) (lf 108864805060676) (lf 10625756967207516209176) (lf 10625756967207516209176)) (lf 1108007568553853078) (lf 17249050869) (lf 1116998270368809024)) (node (node (lf 132503030849681) (lf 8781695102167609573408) (lf 132503030849681) (lf 132503030849681)) (lf 9371954918370892693662) (lf 3195149) (lf 1008916280579457088))) (node (node (node (lf 13490069641) (lf 1112497971423395888) (lf 13490069641) (lf 13490069641)) (lf 11806492703664705568816) (lf 16040943843) (lf 3408255)) (node (node (lf 102815008792731) (lf 8560009903114404757516) (lf 102815008792731) (lf 102815008792731)) (lf 13758931085) (lf 16712114389) (lf 138551888470140)) (node (node (lf 123708011454617) (lf 15570108496) (lf 123708011454617) (lf 123708011454617)) (lf 14967087323) (lf 141304358756543) (lf 131956831551590)) (node (node (lf 1564857) (lf 8781641078763290329156) (lf 1564857) (lf 1564857)) (lf 70925010313297) (lf 3309873) (lf 1135030264822464608))) (node (node (node (lf 97317584773261) (lf 8707493781512778776584) (lf 97317584773261) (lf 97317584773261)) (lf 1614019) (lf 1957999) (lf 16107307019)) (node (node (lf 10537361549) (lf 1152998479011381260) (lf 10537361549) (lf 10537361549)) (lf 184724396580942) (lf 141303956185273) (lf 136355548954691)) (node (node (lf 1450121) (lf 140753327095916) (lf 1450121) (lf 1450121)) (lf 12839366271999406669852) (lf 70926889590849) (lf 8265096191712208519192)) (node (node (lf 3825639449) (lf 8781713150650979549278) (lf 3825639449) (lf 3825639449)) (lf 1892579) (lf 3547567) (lf 9298276029010826690656)))) (node (node (node (node (lf 1204359) (lf 12013797408) (lf 1204359) (lf 1204359)) (lf 16980123835) (lf 131407277777063) (lf 3195229)) (node (node (lf 14228357272) (lf 7231916385199915925512) (lf 14228357272) (lf 14228357272)) (lf 8486466154191170060422) (lf 141303419363505) (lf 136352529055788)) (node (node (lf 122608365609119) (lf 129753110380576) (lf 122608365609119) (lf 122608365609119)) (lf 14832804037) (lf 2072701) (lf 105562780467244)) (node (node (lf 16040452263) (lf 999887084515360800) (lf 16040452263) (lf 16040452263)) (lf 69825364418591) (lf 9482770506747171569856) (lf 131956428505132))) (node (node (node (lf 13355901063) (lf 16577691740) (lf 13355901063) (lf 13355901063)) (lf 8523341855) (lf 16712016073) (lf 3252619)) (node (node (lf 10805780631) (lf 108861046964236) (lf 10805780631) (lf 10805780631)) (lf 1679555) (lf 2056419) (lf 131954483134528)) (node (node (lf 106113677910169) (lf 127556503011396) (lf 106113677910169) (lf 106113677910169)) (lf 5839167513) (lf 16980549853) (lf 16107765904)) (node (node (lf 132504104607889) (lf 8560181059691454447664) (lf 132504104607889) (lf 132504104607889)) (lf 53332690051153) (lf 3326221) (lf 1080987068756918336))) (node (node (node (lf 221195) (lf 1112519962998456388) (lf 221195) (lf 221195)) (lf 12953526449) (lf 2056427) (lf 86871082819614)) (node (node (lf 981886983952621714) (lf 8117360102938608271372) (lf 981886983952621714) (lf 981886983952621714)) (lf 1062970472097415308) (lf 991351) (lf 1117009268907638868)) (node (node (lf 8265006124671624773776) (lf 122060555403356) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 14967070931) (lf 9445881521099734106302) (lf 1135043455203901560)) (node (node (lf 1564851) (lf 8191345269503022563398) (lf 1564851) (lf 1564851)) (lf 6510223393) (lf 3522869) (lf 8265105231896812109908))) (node (node (node (lf 96767761850508) (lf 96766150443016) (lf 96767761850508) (lf 96767761850508)) (lf 1613893) (lf 140203907735787) (lf 139651064135806)) (node (node (lf 1319069) (lf 87971265249306) (lf 1319069) (lf 1319069)) (lf 22549364817) (lf 1121531563521933496) (lf 1135043458626453624)) (node (node (lf 1908873) (lf 8707745992987516633114) (lf 1908873) (lf 1908873)) (lf 123709890978005) (lf 141304359002305) (lf 9150548914451132366872)) (node (lf 8120639513) (lf 1908963) (lf 3260741) (lf 1144050660901109880)))) (node (node (node (node (lf 872488965) (lf 13153894451) (lf 872488965) (lf 872488965)) (lf 16913006778) (lf 9076843046387410583718) (lf 3162463)) (node (node (lf 10671562903) (lf 8707754990291166740488) (lf 10671562903) (lf 10671562903)) (lf 128106595147913) (lf 1085498367919587504) (lf 1116999921649516590)) (node (node (lf 999903581619609754) (lf 108863462883376) (lf 999903581619609754) (lf 999903581619609754)) (lf 1761367) (lf 114852675792889672658419804) (lf 139647641436204)) (node (node (lf 35737416622125) (lf 8560280130087163756576) (lf 35737416622125) (lf 35737416622125)) (lf 140202833862871) (lf 3252619) (lf 1144050653250650156))) (node (node (node (lf 1188963496369373188) (lf 15839158380) (lf 1188963496369373188) (lf 1188963496369373188)) (lf 12819325103) (lf 16175145161) (lf 3219847)) (node (node (lf 12416393353) (lf 127552744914956) (lf 12416393353) (lf 12416393353)) (lf 1794255) (lf 1859763) (lf 116561655914580)) (node (node (lf 123708011454623) (lf 13288210502) (lf 123708011454623) (lf 123708011454623)) (lf 8120967253) (lf 70927023726687) (lf 131955623592020)) (node (node (lf 417811) (lf 8191345257408394657840) (lf 417811) (lf 417811)) (lf 8657838175) (lf 3359007) (lf 1117024661869101120))) (node (node (node (lf 1206988891270258698) (lf 1112518863621029958) (lf 1206988891270258698) (lf 1206988891270258698)) (lf 17248559281) (lf 200118431989804) (lf 107215269789760)) (node (node (lf 51129237069837) (lf 8707745985290935238668) (lf 51129237069837) (lf 51129237069837)) (lf 7449747535) (lf 2040055) (lf 131956428505099)) (node (node (lf 6912598055) (lf 140752253354076) (lf 6912598055) (lf 6912598055)) (lf 16846119067) (lf 2105473) (lf 131951596240920)) (node (node (lf 1564823) (lf 9445732873716808532038) (lf 1564823) (lf 1564823)) (lf 141302345490593) (lf 3391803) (lf 1080990368634028116))) (node (node (node (lf 1237139) (lf 120955406614536) (lf 1237139) (lf 1237139)) (lf 1459212463387459588) (lf 132507191861423) (lf 1008913529116033048)) (node (node (lf 14832378013) (lf 10335420442) (lf 14832378013) (lf 14832378013)) (lf 14698602707) (lf 8389615675) (lf 1008889889079164952)) (node (node (lf 1917102) (lf 8707863086577828479002) (lf 1917102) (lf 1917102)) (lf 139103053717709) (lf 141304358904001) (lf 9298167903037351002136)) (node (lf 1515673) (lf 15906709701) (lf 3211591) (lf 16577003528))))) (node (node (node (node (node (lf 155653) (lf 12013633548) (lf 155653) (lf 155653)) (lf 11585104751532957909018) (lf 2007277) (lf 3178833)) (node (node (lf 14295441555) (lf 5903651732698609958920) (lf 14295441555) (lf 14295441555)) (lf 12027736550504854511682) (lf 9372026984762365821102) (lf 1008913529384468508)) (node (node (lf 34636831121435) (lf 96767761055776) (lf 34636831121435) (lf 34636831121435)) (lf 6241820755) (lf 16980599003) (lf 131951865495580)) (node (node (lf 1433647) (lf 8117450185926272122912) (lf 1433647) (lf 1433647)) (lf 9298154428528259072156) (lf 141304224686273) (lf 1117024659453181980))) (node (node (node (lf 2617319431) (lf 13288529990) (lf 2617319431) (lf 2617319431)) (lf 4362592303) (lf 24160051302) (lf 3195245)) (node (node (lf 14429708439) (lf 8781641045777941495816) (lf 14429708439) (lf 14429708439)) (lf 127556839325832) (lf 2023669) (lf 1008913531397734458)) (node (node (lf 35736342732825) (lf 129754184122416) (lf 35736342732825) (lf 35736342732825)) (lf 1108007568553951430) (lf 16980599021) (lf 1008908580776837178)) (node (node (lf 16174686383) (lf 8781650066171335786528) (lf 16174686383) (lf 16174686383)) (lf 8265145767599913156766) (lf 3227913) (lf 131956428505140))) (node (node (node (lf 10268778631) (lf 17181892736) (lf 10268778631) (lf 10268778631)) (lf 17114325151) (lf 16040960235) (lf 3539325)) (node (node (lf 85232590957989897477251082) (lf 720652911562194956) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (lf 1053962173398220994) (lf 8389566517) (lf 16107765827)) (node (node (lf 123708011454621) (lf 140750776959046) (lf 123708011454621) (lf 123708011454621)) (lf 6376104027) (lf 115457138711701987074490430) (lf 1117015862554853472)) (node (node (lf 516153) (lf 9445624786226239815748) (lf 516153) (lf 516153)) (lf 6510321745) (lf 3440943) (lf 1117010368754810966))) (node (node (node (lf 13691486349) (lf 630578719991365640) (lf 13691486349) (lf 13691486349)) (lf 581699) (lf 16175177933) (lf 123154966773827)) (node (node (lf 10537361549) (lf 990868890010124300) (lf 10537361549) (lf 10537361549)) (lf 16040714439) (lf 8658034793) (lf 1144037463741677664)) (node (node (lf 1368201) (lf 129757942218856) (lf 1368201) (lf 1368201)) (lf 68725987057749) (lf 70927023808577) (lf 1008916277895102488)) (node (node (lf 9076653869361316282518) (lf 1153043558988234832) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 140752589668512) (lf 3350935) (lf 1117024664016584800)))) (node (node (node (node (lf 286727) (lf 1112497969007476748) (lf 286727) (lf 286727)) (lf 2056379) (lf 1892455) (lf 3293521)) (node (node (lf 116558702772370) (lf 8117288043145546956808) (lf 116558702772370) (lf 116558702772370)) (lf 8486466157489772093634) (lf 132507192107185) (lf 1008913529518686238)) (node (node (lf 105014166282395) (lf 120957017227296) (lf 105014166282395) (lf 105014166282395)) (lf 14832804051) (lf 17114816699) (lf 131951999713310)) (node (node (lf 12819243183) (lf 8781532972581023940640) (lf 12819243183) (lf 12819243183)) (lf 53332690001951) (lf 141303419248833) (lf 1135012667535654956))) (node (node (node (lf 10134560903) (lf 974928) (lf 10134560903) (lf 10134560903)) (lf 4228341791) (lf 16712081641) (lf 3482023)) (node (node (lf 1677910025) (lf 87970325725196) (lf 1677910025) (lf 1677910025)) (lf 876635) (lf 2056439) (lf 963877535526600768)) (node (node (lf 88521357631633) (lf 13153992772) (lf 88521357631633) (lf 88521357631633)) (lf 9076798001593970114710) (lf 141304224653533) (lf 1135012668878323776)) (node (node (lf 12953460881) (lf 8781713116566119088160) (lf 12953460881) (lf 12953460881)) (lf 9371950412022486253726) (lf 3244301) (lf 1117002671636545600))) (node (node (node (lf 13490135177) (lf 1112510066051481648) (lf 13490135177) (lf 13490135177)) (lf 11806492703664705568800) (lf 16846282987) (lf 3539327)) (node (node (lf 981871590655615122) (lf 8781370831999322030092) (lf 981871590655615122) (lf 981871590655615122)) (lf 15906611405) (lf 2072821) (lf 139651400097918)) (node (node (lf 123708011454609) (lf 15838576720) (lf 123708011454609) (lf 123708011454609)) (lf 14832853203) (lf 140204578824415) (lf 136355549151352)) (node (node (lf 1515687) (lf 9445732872617296904260) (lf 1515687) (lf 1515687)) (lf 53332555735073) (lf 3375413) (lf 131956832010342))) (node (node (node (lf 97317584773257) (lf 8781280757807751200776) (lf 97317584773257) (lf 97317584773257)) (lf 1630403) (lf 69826438291503) (lf 16107307075)) (node (node (lf 121506572230797) (lf 8191345237617185357836) (lf 121506572230797) (lf 121506572230797)) (lf 22549241934) (lf 1153058410315284712) (lf 136355549569144)) (node (node (lf 1908913) (lf 140753461313646) (lf 1908913) (lf 1908913)) (lf 12839492374438441861148) (lf 70926889394241) (lf 9150539907251877609496)) (node (lf 8120639541) (lf 1925347) (lf 3178821) (lf 9372063005305799114848)))) (node (node (node (node (lf 1597575) (lf 16577200160) (lf 1597575) (lf 1597575)) (lf 16980074653) (lf 131407143526599) (lf 3244381)) (node (node (lf 2080579607) (lf 7305793433487435923464) (lf 2080579607) (lf 2080579607)) (lf 8486466157489704943750) (lf 132507057856689) (lf 878307492130979886)) (node (node (lf 855771900802187414) (lf 130852622024736) (lf 855771900802187414) (lf 855771900802187414)) (lf 16443482325) (lf 68727732019293) (lf 123154966773804)) (node (node (lf 16040583343) (lf 1071944679627030560) (lf 16040583343) (lf 16040583343)) (lf 105785658228184424664186958) (lf 9482770506746634698944) (lf 136355548954668))) (node (node (node (lf 13356032135) (lf 14899634270) (lf 13356032135) (lf 13356032135)) (lf 12953575611) (lf 2040041) (lf 3424633)) (node (node (lf 10268893321) (lf 9395896332) (lf 10268893321) (lf 10268893321)) (lf 1794253) (lf 2056403) (lf 1116999922857476160)) (node (node (lf 123705863954585) (lf 129755526299716) (lf 123705863954585) (lf 123705863954585)) (lf 8120967255) (lf 16980484317) (lf 136352864796792)) (node (node (lf 1080969475564880016) (lf 990888681219424304) (lf 1080969475564880016) (lf 1080969475564880016)) (lf 70925010329693) (lf 3162395) (lf 9150593972437638709312))) (node (node (node (lf 1155085) (lf 135802974240838) (lf 1155085) (lf 1155085)) (lf 12953526433) (lf 1941613) (lf 107212988088350)) (node (node (lf 1286173) (lf 7305793435686459179020) (lf 1286173) (lf 1286173)) (lf 1695823) (lf 1040503) (lf 131955758227542)) (node (node (lf 8265006124671624741008) (lf 127558113624156) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 16846151899) (lf 9445881521099733975230) (lf 1144050654458658936)) (node (node (lf 1466535) (lf 9445723866517553774662) (lf 1466535) (lf 1466535)) (lf 70925010214945) (lf 3408183) (lf 1080981572540874836))) (node (node (node (lf 96767761850504) (lf 107761266884616) (lf 96767761850504) (lf 96767761850504)) (lf 178126521409602) (lf 140203907735783) (lf 878307490654584856)) (node (node (lf 14832378013) (lf 96767358402586) (lf 14832378013) (lf 14832378013)) (lf 14430150867) (lf 1153058410315186360) (lf 1144050657881211000)) (node (node (lf 15637815433) (lf 8781532969282489057306) (lf 15637815433) (lf 15637815433)) (lf 139103322218715) (lf 141304358969585) (lf 8486511163792654336024)) (node (lf 1581241) (lf 1941731) (lf 3293509) (lf 1144052859924365436)))) (node (node (node (node (lf 4630585349) (lf 13154803780) (lf 4630585349) (lf 4630585349)) (lf 138551351525532) (lf 9076870068535266164902) (lf 3318163)) (node (node (lf 14429659287) (lf 8781541966586139164680) (lf 14429659287) (lf 14429659287)) (lf 128106595131529) (lf 1153054011731837104) (lf 1135014320159031342)) (node (node (lf 999903581619609750) (lf 11811815472) (lf 999903581619609750) (lf 999903581619609750)) (lf 5839151175) (lf 14020102025499227619436) (lf 131953073455150)) (node (node (lf 167129056133164) (lf 8707854082677108604960) (lf 167129056133164) (lf 167129056133164)) (lf 140202833862815) (lf 3318163) (lf 1144052852273938476))) (node (node (node (lf 145136138895364) (lf 16577822828) (lf 145136138895364) (lf 145136138895364)) (lf 12819325087) (lf 16712016073) (lf 3375485)) (node (node (lf 828750302635278472) (lf 129751768203276) (lf 828750302635278472) (lf 828750302635278472)) (lf 1925327) (lf 1728691) (lf 117661167542358)) (node (node (lf 106113677893785) (lf 120959567364166) (lf 106113677893785) (lf 106113677893785)) (lf 6510256153) (lf 70927023726655) (lf 1008923973939626070)) (node (node (lf 1532083) (lf 8560280138883256778800) (lf 1532083) (lf 1532083)) (lf 6510338081) (lf 3440927) (lf 1135039060378615872))) (node (node (node (lf 9887652997285959254020) (lf 127555362160720) (lf 9887652997285959254020) (lf 9887652997285959254020)) (lf 17248559265) (lf 1639378441399517228) (lf 13423370384)) (node (node (lf 51129505521677) (lf 891789697402585100) (lf 51129505521677) (lf 51129505521677)) (lf 6375989319) (lf 2089207) (lf 131956428505155)) (node (node (lf 1433767) (lf 127558247841886) (lf 1433767) (lf 1433767)) (lf 9224371956933029675162) (lf 70927023841401) (lf 8264925054926368129048)) (node (node (lf 2023615) (lf 999920069864292432) (lf 2023615) (lf 2023615)) (lf 141302345474209) (lf 3440955) (lf 1080987070233313366))) (node (node (node (lf 1269907) (lf 122054918258696) (lf 1269907) (lf 1269907)) (lf 13758963909) (lf 140203773452463) (lf 131954482806808)) (node (node (lf 1286285) (lf 120956614574106) (lf 1286285) (lf 1286285)) (lf 14430134419) (lf 8523833435) (lf 131951597060120)) (node (node (lf 15704998062) (lf 8707908122574102265882) (lf 15704998062) (lf 15704998062)) (lf 9298167940976811344076) (lf 141304358772929) (lf 9371954879332323426328)) (node (lf 2039993) (lf 1941737) (lf 3227975) (lf 1112477078017802248))))) (node (node (node (node (node (lf 548869) (lf 9396215820) (lf 548869) (lf 548869)) (lf 1564859) (lf 1941701) (lf 3211601)) (node (node (lf 14295474323) (lf 693629114774667272) (lf 14295474323) (lf 14295474323)) (lf 12027664488512300269574) (lf 9372026984762097385646) (lf 1116999920441557020)) (node (node (lf 52229017165851) (lf 107762877497376) (lf 52229017165851) (lf 52229017165851)) (lf 6241820741) (lf 16980598971) (lf 1144000076923781148)) (node (node (lf 1360121175547961382) (lf 8191237162221244547104) (lf 1360121175547961382) (lf 1360121175547961382)) (lf 9298167940976408625308) (lf 141303956250849) (lf 1080987066475216926))) (node (node (node (lf 4764803079) (lf 16577511494) (lf 4764803079) (lf 4764803079)) (lf 4362592287) (lf 24160174185) (lf 3309933)) (node (node (lf 14429642887) (lf 8781650052977196253192) (lf 14429642887) (lf 14429642887)) (lf 127556839309448) (lf 2056437) (lf 1116999922454822970)) (node (node (lf 53330676293661) (lf 130853695766576) (lf 53330676293661) (lf 53330676293661)) (lf 1108007568553951382) (lf 16980599005) (lf 109964048859200)) (node (node (lf 106114751783057) (lf 9445732852826087604256) (lf 106114751783057) (lf 106114751783057)) (lf 9371954918371161194654) (lf 3326217) (lf 1080987068354265146))) (node (node (node (lf 10268844169) (lf 1112496870435356698) (lf 10268844169) (lf 10268844169)) (lf 1581121) (lf 16846266603) (lf 3359103)) (node (node (lf 85232590957988797898440714) (lf 8117288045344570212364) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 14832738501) (lf 16980582645) (lf 16107765955)) (node (node (lf 106113677861009) (lf 14764703824) (lf 106113677861009) (lf 106113677861009)) (lf 6241869851) (lf 141304358985967) (lf 1135030261064368224)) (node (node (lf 93696104730989123072213014) (lf 999906875724660804) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 8657838173) (lf 3457327) (lf 131956429357152))) (node (node (node (lf 88520417976457) (lf 8117197971152999383048) (lf 88520417976457) (lf 88520417976457)) (lf 680003) (lf 16980484301) (lf 123158389719136)) (node (node (lf 1286299) (lf 999876089399083020) (lf 1286299) (lf 1286299)) (lf 16040845519) (lf 8121032761) (lf 1117019164512288870)) (node (node (lf 1908903) (lf 130857453863016) (lf 1908903) (lf 1908903)) (lf 68725987057693) (lf 70927023611969) (lf 1117002668952191000)) (node (node (lf 1515577) (lf 9445732885811436437596) (lf 1515577) (lf 1515577)) (lf 140752589652128) (lf 3408193) (lf 1135039062526099552)))) (node (node (node (node (lf 548871) (lf 135799081926668) (lf 548871) (lf 548871)) (lf 16845856923) (lf 61029942616135) (lf 3342673)) (node (node (lf 14228324498) (lf 8191075019440519381000) (lf 14228324498) (lf 14228324498)) (lf 7896134315035445444742) (lf 141303419363561) (lf 1116999920575774750)) (node (node (lf 122606352326811) (lf 122056528871456) (lf 122606352326811) (lf 122606352326811)) (lf 14295916741) (lf 16846119099) (lf 1144001176435408926)) (node (node (lf 16040468655) (lf 8781541979780278698016) (lf 16040468655) (lf 16040468655)) (lf 69825498701855) (lf 9482770506747171700960) (lf 1144019866924613676))) (node (node (node (lf 11208302727) (lf 2023504) (lf 11208302727) (lf 11208302727)) (lf 8523341883) (lf 16175145161) (lf 3391859)) (node (node (lf 2214797321) (lf 96766418878476) (lf 2214797321) (lf 2214797321)) (lf 12175328519692063621130) (lf 2023651) (lf 1008913531800387648)) (node (node (lf 123705863954589) (lf 120959433146436) (lf 123705863954589) (lf 123705863954589)) (lf 6510272597) (lf 17249050861) (lf 1144019868133081152)) (node (node (lf 16174817457) (lf 7305793455477668479024) (lf 16174817457) (lf 16174817457)) (lf 1843297) (lf 3260685) (lf 1135017070146060352))) (node (node (node (lf 900803498022609030) (lf 1112497972765573188) (lf 900803498022609030) (lf 900803498022609030)) (lf 12953575585) (lf 1958123) (lf 107212585435160)) (node (node (lf 981886983952629915) (lf 7231916387398939181068) (lf 981886983952629915) (lf 981886983952629915)) (lf 14832738445) (lf 16980549845) (lf 963886881576763476)) (node (node (lf 7084274890716363292816) (lf 15972810832) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 16846135515) (lf 140203773386943) (lf 138554572406908)) (node (node (lf 1515671) (lf 9445795923012080205892) (lf 1515671) (lf 1515671)) (lf 70925010313249) (lf 3391797) (lf 136355549610104))) (node (node (node (lf 87970662154376) (lf 84671522357256) (lf 87970662154376) (lf 87970662154376)) (lf 1728707) (lf 13503584176538450182222) (lf 16107724944)) (node (node (lf 14832345243) (lf 8781641047976964751372) (lf 14832345243) (lf 14832345243)) (lf 184724396580942) (lf 9445854497302812360888) (lf 138554572824700)) (node (node (lf 1515657) (lf 7305703371390492999706) (lf 1515657) (lf 1515657)) (lf 12839492372788973043740) (lf 70926620958785) (lf 8265105198911463276568)) (node (lf 4362543129) (lf 15906709731) (lf 3195205) (lf 9372081019704308629600)))) (node (node (node (node (lf 1597587) (lf 12013928496) (lf 1597587) (lf 1597587)) (lf 16980123805) (lf 131407143297191) (lf 3277149)) (node (node (lf 5838675991) (lf 8117459179931387346952) (lf 5838675991) (lf 5838675991)) (lf 128106595147973) (lf 141303419347121) (lf 109964250431534)) (node (node (lf 999887088878043286) (lf 140748226822176) (lf 999887088878043286) (lf 999887088878043286)) (lf 16443416773) (lf 70926889492573) (lf 16107307052)) (node (node (lf 1071961176731410598) (lf 1153009474127659040) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 105784551419033653416149022) (lf 9482770504547611443392) (lf 138554572242988))) (node (node (node (lf 891803995751907463) (lf 16577708126) (lf 891803995751907463) (lf 891803995751907463)) (lf 12953575599) (lf 136905372803273) (lf 3449251)) (node (node (lf 10805780617) (lf 120955675049996) (lf 10805780617) (lf 10805780617)) (lf 1925325) (lf 2056371) (lf 1135014321366990912)) (node (node (lf 106113677910161) (lf 130855037943876) (lf 106113677910161) (lf 106113677910161)) (lf 6510272537) (lf 9445872513900345131228) (lf 138551888052348)) (node (node (lf 434227) (lf 999895880608383024) (lf 434227) (lf 434227)) (lf 53332690051105) (lf 3195163) (lf 9298167925027583557696))) (node (node (node (lf 1206980094170578948) (lf 1112510067527876678) (lf 1206980094170578948) (lf 1206980094170578948)) (lf 17248559289) (lf 68726792478765) (lf 107214061830190)) (node (node (lf 18143888236557) (lf 8191237151226128269324) (lf 18143888236557) (lf 18143888236557)) (lf 5436465223) (lf 974951) (lf 1117010368419266646)) (node (node (lf 8265006124671490523280) (lf 129757136912476) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 14967070875) (lf 9445881518900173848766) (lf 1144052853481914492)) (node (node (lf 1466519) (lf 8707863110767084290118) (lf 1466519) (lf 1466519)) (lf 141302345490653) (lf 3424567) (lf 9150548947436481200212))) (node (node (node (lf 792721505079361672) (lf 108860778528776) (lf 792721505079361672) (lf 792721505079361672)) (lf 1459212463387459588) (lf 140203907735759) (lf 109964250251288)) (node (node (lf 10805813389) (lf 107762474844186) (lf 10805813389) (lf 10805813389)) (lf 14698586323) (lf 2056315) (lf 1144052856904466556)) (node (node (lf 1044936280432230536) (lf 999883785980477466) (lf 1044936280432230536) (lf 1044936280432230536)) (lf 139103322218709) (lf 141304358969537) (lf 1080987066072563736)) (node (lf 12953526425) (lf 1859781) (lf 3342661) (lf 1112466082901360648)))) (node (node (node (node (lf 4630618117) (lf 13154312260) (lf 4630618117) (lf 4630618117)) (lf 16912957596) (lf 9076870067985174806694) (lf 3514795)) (node (node (lf 10671546515) (lf 9445624753240890982408) (lf 10671546515) (lf 10671546515)) (lf 127556839325892) (lf 1153054011731804336) (lf 107215269134388)) (node (node (lf 999903581552459926) (lf 120958090969136) (lf 999903581552459926) (lf 999903581552459926)) (lf 6376054855) (lf 14020102025499227619420) (lf 13422952500)) (node (node (lf 167130062790700) (lf 8781641058972081029152) (lf 167130062790700) (lf 167130062790700)) (lf 140202699612375) (lf 3547567) (lf 9150422825756193669166))) (node (node (node (lf 145137145552902) (lf 15973376110) (lf 145137145552902) (lf 145137145552902)) (lf 17114325179) (lf 1925227) (lf 3391869)) (node (node (lf 1269787) (lf 130851279847436) (lf 1269787) (lf 1269787)) (lf 1794243) (lf 9224480056518695862450) (lf 123158725681248)) (node (node (lf 123705863938201) (lf 122059079008326) (lf 123705863938201) (lf 123705863938201)) (lf 8120868889) (lf 115457138711704186634747998) (lf 131955757809750)) (node (node (lf 1466515) (lf 8781650074967428808752) (lf 1466515) (lf 1466515)) (lf 70925010329681) (lf 3490079) (lf 1144046259633373248))) (node (node (node (lf 10470162573) (lf 135805256138832) (lf 10470162573) (lf 10470162573)) (lf 141300197695649) (lf 200119438647340) (lf 116557896908867)) (node (node (lf 1279072873855819802) (lf 8117459182130410602508) (lf 1279072873855819802) (lf 1279072873855819802)) (lf 7449731143) (lf 2023655) (lf 131956429316192)) (node (node (lf 1892519) (lf 129757271130206) (lf 1892519) (lf 1892519)) (lf 1810525) (lf 70927023841377) (lf 8264979098121896673304)) (node (node (lf 1368215) (lf 1044956066809086032) (lf 1368215) (lf 1368215)) (lf 140752589668572) (lf 3473723) (lf 9150593984532266614870))) (node (node (node (lf 1728659) (lf 129751499767816) (lf 1728659) (lf 1728659)) (lf 14295834821) (lf 9372026984762366017742) (lf 1116999920173121560)) (node (node (lf 14832345229) (lf 127553684439066) (lf 14832345229) (lf 14832345229)) (lf 14698569875) (lf 8523833403) (lf 711654512695427100)) (node (node (lf 1917114) (lf 792721500716531744) (lf 1917114) (lf 1917114)) (lf 8265136760400524181660) (lf 141304224751857) (lf 1080950782456741916)) (node (lf 16711622809) (lf 16443580613) (lf 3162443) (lf 1112496869227397128))))))
set_option maxRecDepth 524288 in
private def p18318 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x13742be4a0989b628223b9c4db0ee51dae26d876a883b137c20e429584da0a52146c26d0519154626e85508ab313742ac455389ba154a180c26f060113ce26d84f289df136c277428184d60a022abc4dd0aad107e26f841e93df137c4f7441989be1062149c26d05250a3e136828e93db13844f6432589c20c92196c4e106590c9e2708326865713841954435886a28923f0c4d30fc12b960f280b901152b8e2f785a295c30b941624acf8a761fca315c34f159d1876272874c8bf70c7c15782870c0218ec2fd43ff8c3a18aa1f8c3f107fe12fa56fc28315bb100c533c26b14cd00be016802e94cf0a945334a1580ce2852017c02f03c92b6e207842295b30ccc01d45e584d6299a2d3c5e50b4d16ce2d985e50c1e0bb256bc3bf05dd2b562278ad3831e05ea563c027158d27d60e384a313ea1752568c17103c92b3e1a684be8b6f18ec2db45ab8c7616aa314c01b13ed185e30b86290be50dbe19e836e8b93142c2aa419f803601642e4819e8b6b006c2da4acd879e0db2194c4e106512b2e25f844b04e20b12564c5ab0c76168c563c0af00752b16227817e8c5f0bd425f45c58c5e128a2dfc61f0b7d0a76135829d14cd062e0e385c503152ade55b84be8b37007c2cd4ac387920daa560c0af007d2afe154830705e60dac55ec6130c0d1896312863b0c0d010600f8a8900b100fe0208001007d2aee1838a4295730c44185844a956f09c422882c4956b114c559c451097d2aae1678aaa94b70d2c52d4ab188960b12520c4e11481112e226844b097d2abe1a583d901ea0e0a556c2d9127d2aae07f806495530f1c1b44a15859e2852510c3db14412a9e2a783a88303141c0c04aa587b228761638a1c954709c425f4aa186962a5a54fc5e50b65170631485c08c2718ec3094a9d889e121254dc60715330f4c1794a97889e0b1254ac34b0a920f5c1d44a93889e05ea548c3d505e52a3e00d8a76951b113c0c04a8b87a20bca544c5b30bca183c1794a818036016253bc2ab098529be15a82b11447138426e83a2884b109413c45b580ae16a42d586390c7616d42d180c3001600f2291ca6f058e148c5114a6f87a2148c49c4a6d803600f2291c52314da0f1416382d7127929b629182d71255148e2918a6d058e0b3c4584a6d8b260b2c5364a218a920ea22c9c3c5116d148e53b8a6f05b60ebc15a82b100aa0f14540854907520e8c27080a506420f4c51082d3121a20c44ab825d02262a2420a841703ca148c0fe85928a47148c29584be95130adc158848908fe0614249891f0306281c43d8a8780620a641484a21856a152454182c70a62241c12e80fb0b2628841c04a85841a1442541c2b70562123c208847e950324dc16389588987130c02c4a7794ee29ca128c25104be079253fc2b314fb06fc00c44c38986117253dc3c507a6266253bc2c714ed29e61e288ec94ef0b641e28952940f006c5034a7588220a5c1484a7385b224c2538c59908f2164a537c2cd059229b61e2892e8b9718742e54a6b94d629b41dc83c513cd29b653589e107622792535c3bb07a20f1c4ee4a6985a20192533c2c706260a024ffc2cd13fd29961e682f28c4f187431343ab8596019205ec1fb01790e9e1d582bb074d11ce23b84730589298e05083269467137411f8a328aab13742aa4a6180fa006252fc1fd02ed29760e781cb023d296e1ec838284ef098c00f82eb04ee29662f7860694af016452ac2eb14a716cc2f2860e89db136c27645a58c66169227ac4db09e9294631d862489e3136c2784a4f83fe13c2526c2390af60982102c1b901820812525c1b90409191e32486469493136c0fe84ee948f28f402c45ef8c7617ba522c9f30b51290e1318a3f803e28fc02b44ed887a13b2520c2f5065128fe13b8a3d8b6617942fb4a3b8c3618e430245e98bd217ac32245d18c6e17422ecc6490bb1106e215841a910b036c442441b82be106a518c4db03fa28c251cc4db086a13ba2e9c2430905167e2cf85d2838706dc0e1463589ba14042a8411b8c6e18d208bc11703b6046a51bc59f0bd128d61f5841a8b9f19042e74a338a1a1552518c4c709dd28be0de84dd0a1a12fa516c22b145713ec101c1b9040528a6224817a944f138404e82f5064d289626d84c90ed5288626d8a208edf136c3b74a239446256c1e2895094470f441e38946944307f426584f2943f1eec3f885610fe5287607a8a1b86260dfa50cc10f142f01f40664a1581f20182509c4d1081515f62be82390aa928460fd8176941f03c40304623940a10962fa84250b3b16743114a0d85a2018a2f8c6330be1282e16780ff00c11dce0fc84f48b8b171431b85d6852309b4148476d89b613b2316c2cb00c50e7e2708473058a0bec1cf850b064e076c2aa45c78c5a171a20ec15f08391dae0fe84f2865f1dac3b68773065e1de2504c1ff09e91dbe0ff84f28ed71da43b783310ed51da619a833b0ed113b626484ec940f01640ce85c98b5618ec2e44a0584c6007413c459b80b216b42cd85f104f1280e2d78a018c52185a4ffc449058927f605b808a93f70d4c25f49f986ae0b1202cc05100b127de013803c89e3131c27841f783ee09824fac6410c5d17e631c85f893e718e42da44c38c4e18742d8436586ca130c28f49f189be057c0f249ef82be10624f6c09d064d1f8626b84d90fc11e7e11182250f3d) (ReplayFast.packedGroup 6 0x9e2100c2010a26087a061c34701b2030a5e4c01d04f5070601381c0978f144c22c4bc58306016253bc18314ed2f0e13d861706d12c1e1b68619960e18623e9c3d3015e1f4a522ca4500ad2d5e1a583d716ad2c9e0198b2697830b2c1404bbf94a618e25c3ca5500ad2b861368ae095f7035c5c34a7185ca2bea4f6c09d06511f4e01f85a50c120bca3e2c2d707a60baa2b8c1010125134e1ce82450aad07ce26981f3012a071a152c04d08760a92294c0fb043900de298803705860974538817a887b007416c83b904f22964175403b803a00ea209c01f00b100de3e2834d06960afc15d81ff0a5203d405b80b309e627b424785710702021400c8413006e10f457d441385860aec20984838326120a2b8c48f09b60b0c15d8571090a11fc0c98bbd08221f4a5dec193032a07925ddc0fb177314c41c045298a52132c5dbc0f507011f1607a87c4976b16cc02c4ae38e760cfc3a649f7940a2b8c4fb4ba7882a0a525bdc2c302fd1f165d3835106960afc5bd8ba706a20d2c15f8bb50f892dee11e87c58146047a3b3c4f916f6147c301864a8ec71d8c3e28765066a1d9a3e2c339066e1f223b1c7c10ec60d043e24bb584822a325d9c3b905e30b641784bb194b20bb25d7ca5904e92eb62458b6e8b3f167c3224a47803e291c13d4bab85860aec5d4c4df09ba11fa5d3c25d02a11f7e01982908fb307943ebc07b01151f4e15f81d7006e29f22a2c0a701420062197c32f0a8a1f4c19b83330fb11f4e3eb833d0fbd151619f854506721f4a5d2c44105b6175a5d1c18308b92e861a282d90bfd0e1e0008b8a87030e0415a8386973f0f141754b9d81ae060c02d4b9b81aa022a5afc01f16bd2e66224817e972f09740ab4b9584f6185c1b54b93877209da5c8c2b7171f082c0bf4b8d804e0a1a5c5c3c5060e0bac5c4ca5904f52e1e00f8056970b01f45c1c20b01a12af655e82ee96630b4459845058aae15440e584a7147110f621e876a8a07140c28282c4970308c41444641853600c43204b7f84d60b1c1624b7d859e03e41bf4b7b89f20a225bcc56116ef08a41264b7588ea155a5b9c22704992dc630482ec96df11142344b6d8a02155222dc34b05ce0b12155c2ed0556116a5b5c2db05d92d6e1328b5a96d3009c547ca8f16aa18e25b3c0dd16a62d722acc2450ab12d961e582e8966f2cdc50b4b6385860dfa57fc3d715fd2ba618b8ae896c3006c5afc0dd00ad2b1e2d28ac695ff0b9c57f4a1981c228625aec3cd05d52d6e5478441055d2d6630282e88c1f169c3074b578a5a0df25aac5fd0c112d4e529805696a3006c5a7c63914a601625a6c3470bfd2d2e13683eb00320a4c14882e314692ac61368ab0969301a402f4aeb803a2baa5a3c5ef04f52d16222848496870c2c1934b4180722b7259fc07b03c92b0e00e83071586185c13d4b3d8b4e00f259ac35516690abe2fe82ae967703fc1d54ab185ca2ac259cc38306fe133c28184be847f143411f8552966f08f40684b3588a60b12599c2cb166301a40314ac3860e2b0a597c2990bc918461a38b29076e27cc3084b2d869627fa595c2e10bad0bf617e83288bc703a403e80d0860301fc19083008947178c2514b29820e0d240614a8f85be2a3a31fc2650c7d2c461368b10809f013c0b58072964f00d40f24b258882116a4fcc44513f12c8e1898090947b007c51e8056964305ec0bf8b1f82ba2c7611d81968c830b943204b1b876a0da258cc31f050918fe183863e962f0f741c1428585be103c1424b1580fa11da51eca3d04f12b3e2728ace888f18ac25f844705892c4e03f8300962311145704b0f86b212fa507c2d1141d2c3605b8b00961708fc286855888330fac20c4b0985ea0c9a063c347018d2be61a28af8960f2a7c02b4b058bf20702581c54915052c0614c8031009d2bfe2a483a295fb0794051c09f01460062507c067141d2bee208828c93f30b9c4fc4af987620daa57bc51708b92bd607c806495e703e416780648c2318441b54af180d618b2030c2cb00c12bbe078805e95db036c02d4aeb860e09ea062c34701892ba618784be95cf178c3264abf87ee102425f462186ae188255dc5490b292a564f98347152a030a553c9f3068e031c54ac0110bad2a3e20781c094eb006c02b4a63852e1792521c183150102e605980b903c928fe172828e944313943ca4a1d943a1da6204834d069e0fdc25f4649863e0a1a320c411052111de018826d003110961318424873f11dc1cf463f80a228fa31dc3c5157d18e616b82ec8c6f014455d459b84c6166a319c183151d18c60288a428c430b9c510461f85ce2a9a2a2c3410ed109ee131827a84eb098c13a427984c609e2274c4d309d1150e26a85428a8313542a2453f89aa14fa144c4d50a81032602980c8818f014c06340c580a60312142c2650509070613282888187014c06141b7836e0702143c265050d015e028805680b7014402d405d80a2017230dc2e514e917ae1738a948bc717ac2f141c78c6e071a1f4c63b07d117fe31d85fe8b73187c2dc45c58c821712301c6410c7d176e32085da8b7719242dd45fd8c6617f22ebc6390bad180631c861a894718c425143e98c420fa2157c603055d17fe30082ae8baf17fc15741c78bae071a2eac5d5038d293e26d8a4e8837137c20d4a3585fa298a0fec1fd1471289626f8a348afb)) (q (ReplayFast.packedGroup 6 0x2a32445c8ff18922552443cac900ad17d610385f5153a222c00f82790bee2a7c51e8b5f01ae221a54eca050bee169c2fa816d040e007c02a8273147a2a7406b806f18c200f40108a6111f52a76103890a8beb17d456a801f186622024cfc549031e2a722facad5161e17d400f8a3d1866035c5e589028beb081c00f8ad502f610fc15b82c3140a28f461985f50be20354313860908b20bcc2898367075e0e0c4cf4b0f840e007c6698ad5003e068413c8a3d0be2035406e860904422c3c5b58a910a6225b2669cad518662452450c2110115221e4438c4911412f2e5c282c3179533460558c68999f09e4666c5f1198b182454540e181c23312665c60d16d52cfe0b48163167d3326018829298bf2c9c1918294840f007c13c85f50c4e09640798c5f0432144c3ec8ad5040d1f662208458840f06f4079884102d2058c10380b90fb10da61a28368998f06f410c4cc580fa2b923d6c55d0f5930ae11d8c2a99870f44020459789b613742cb4cbf997e055a660c4590a26318a65fc09b02a532f61818a34961f2dac4ac40d3961e034a5c4cb8905d932ee1838a46968f0c0c5a34acd81ba145c56644d589aa135c2374cb9803e2d3a65bc303196b0f645db4c19876e3062659c513176d32c6581837c9537007c02c85ab1535033e07180ce991701ec6454a4581ae29146564caf84e20062656c0d7165132ae06d8a3c9953114c0bd49eb85b227aa170c2e118ad328657583471941329e04580930802329603f831899470f641a5861e994332642f649f7803a27da5acc3c518f62d5616d8b588c932ecc5aa8648874f138426e83a6975f0c1c5d78bb2993f18245d94c9d87721d0a64dc7550529326622082df0bad2b0e06c83471585315607e8c550125325e3948751192b08e42ab4c93820e0d241cc4c91882e0a52647c307078a09ea646c63900770b5c30386050c1217bc2fc85a500762f22645c07d0231321e6438c89878a0bca643c6070bde2baa642c0fd00c9320e3aa8090990310341484c7b80a631ea63fc411052914462a6851080772e34199803a98fb0a9c3994ac7803a18e4563860898f70d1c5d246d586721b524ddc3cd137531e614f873298ef03f402f4c75816a01ec04640bb817615c2639c16f02ca0792638c315097d31be07380d0988b311413a4b058c0a000458240a9816a01ec0544bed84f217c45f64c6d87c21f1a635c34701b20daa568c053068e2d745d2860482cf059c5684b9181d62e4403240cb84ae032a634c07d01ce022a067c351019d315e0298c5698cf100425f45e386a2178a501c01f01b63194501805c98cb0d1c06d836c98c703cc62f4c6184da0a8c32e4c5f84b2088262ec2b5058611a244ec2db05ae22724c7c2db05ae263a4d3c3b30796269a62dc4df0529111e1668446857b0ac415e4c5997a62b9a62bc3490bad3156055803e92ef0d1c1a2897698a706f410f4c51837e06f4068409f813e026c0454c4f87820f544f34ad785b22b5a626c2d91897007c5d841c1881e0702624c3511709311e03e80e701212c3e1ad8b0e84f709ec52cca5905e5311618180928c772d7c06e85ab0c0e18ec5ae4c438c0e2f5a620c2db184130fe27080a503c9032e10d80cb044130f607980b9029d2abe1668535155d30ee00f8bd30c7130e613c8a5917ad30be0508c2e969703845f244af895e2d2a553c053154d2a560298a94843b18d410e45e98ad617a2308c0d90c21152e1ed854a806f0f7401b43e984d20fa2600c22918012eee0358aee974f0b945d34a3587ba2eea310c10f0c411d5e04e8a408eab138451a41fd899207f215ec2bd08d11cbe3aa872f0ad61d5a5fec2cd17f930de171826d165904360868bee986b08dc0cb4c3384f229645b54c31889211a21cbc345072d2dee5c2820b16f530be04e808a837706ec0dc80c68ba7174c23f43eb87d610a44f7437f87b20dfa616cc0b185702e4045403b804e00ea614c207031a05e2613c449040e05f20ffc1ff147130960c18c2396ba294c5fb474b881e1d2a610c01f1715307e24e8742983b0dd41624c1b8606291a573c2d915cd30661a2836c8b37060c2cd4aa384de2a8a60bcbeb0b5913fe27f8a04982b00745c54c1389962922608c265068a0b742eb4c0f873a155250cc357143130360138648967b0dac16c8abc96570a641404ae787820baa27fcb3d0bed121e1a28b2a845f08bc27f820315ce0a22240c487057a1202605c26d006a0062324c2dd0c9108762ab8a3304720872604c0a5023d301e2ec8a2a838713140e145e983e2130427d824d0bd214722c0c4390ed913c62c081f909e1301627d8a4a9807090c2ab4c018ac2150e27c85428edf13243b74bff891a2dba5fec53508d12fee136826f13d9199e333801897f3132c3b7454b8a96044c1d441db83b60c9a5fbc0dd00b52e0e1a88b8297eb14c412e80fb04412fce00d80590b56181c5b54bf18a6612fa5f7c35101de285a5c2c0e717092a861368aa097db182454c4beb8b4a2b025f4c2ef0c0e16ac2db8057000a2ca25f3ca090e692f9603e808a83830b7c0e0460f85da183c5364be38c722f86307862897bf03cc12e822097bb01ec05a808e97b711245c74bd9880a0fd425f4bd787660bc2291c2ed0a460bca5eac01d17a7181c5e8c5ef04f12f3e16d82ee979b28340a18a689797082c0be4bb19762) (ReplayFast.packedGroup 6 0x21245c7820d11e62f6451e80db13222dce03f8b72958b0ff463081991876205460e807f121211dc5624c1d973208345ec4b7382020c340484afd878e2c1a318c3d70c612b165cc820d14522f640ae8a3d00fe28445cd4a7b8396065a01ac035082e0a4252bc339084d27f61e28a568bff0d1c06d83c500a2099417586070b56184c2ff805b08ae31921bcc3791839260e0918b7292ff07e427745c9847217223fcc24115f907fe26581fe8977142431a846889570b6c45f41d5907611540c78817097612ac3fc418f902e31bc0c7882a839307540e48176837b06f40d28cd0837b06f441d84550e8f10c424d41bf837e27f20dec1bd158915561d08245014a155425a832c8e8b1d143a3855d0e911c3e4c1870f130125e611b81a704c106a611b81a904c108ae11582028e8308e42bb82608a87142c4fd438f933223b406b8978840b08b41024233871e08cc2a146838d060062387c3b7076625fa384c2b118850e361dc8a7a85a70b4c1c6870f07161c221c6c38d071e1d02648c03505ca3242675c9390262230252cc2b714b10b4e3a4873d07261c2a13ec46504fa0b4a674c0b7054d176e0ae8cea8b87176c2e14b0199d22c0267dc4e50fe520d61e680dd10690dbe1a3836f18c91426284855096af039447a4835860e20d45c54631859a0d2c2968b5707060c0c3184cf987ba14b41c04b63856e2d8a664c09b073a0462053c75500320a2c053832a994703f453444ff803a13fa616c0fd07552a861718aa08c6303543184ba58222044c6394b55957a337a559c2c91655287e5d28b548feb2acc5e743f186b60d641f847bd8f7a287c3fa87be96030a645808a2716fb0fac66440f981f201d23dec5390f791ede2b287b6934f0f344d345e9844617a259bc3d916f912c60fc84b0860301f459b42fd86a60c02054c113194500b601680a88143028417e4b3981e630b22dac0530b690b0e1618b38816b01f459b80b499ef0b2c078806496fb0d2c5be4c9984ca3262577c1831512016a55ec5ab0c0e32221b5cabd06d50fe60338aee87df0fbc1fc461784f2185c1b64b17892e14b462e8b1699eb01fc55f4cf388fe174c2e4437181aa0dc25d1c44117450c9e193828e8fbf1f7c5844cf1803a0b5c5c543618882098c52885ef0bfe0d843ec447189ca1f3a16fc40f08820b7c2384cef942612e626884b9063133b623c82430aa51ef650f87f50f7933ae12081968feb15943fa47bd8aba1ef23fac56b0fe91ede2ae85630f6d12f60eb84bd064d083e1ad820e964701f45914b178a5a2c5a59ec3b3068a2cf2305ca010c152a961a58aa499d30b8c673c03107d60a42672c01b0b56334a4cfc2e7133d2aee1ed8aba99c709b4135829f0cb92ae655c8cd695ef14bc5d64acd83062fdc2d885af0c4e280457b82ad159933861e68a8916c1337e06d8a7499bb0b6c5cf4cdb81d601925abc2cd16ad2f96080807d01210186078806700c112c62c4842d09dd02d62588cdb17ca02d463944b1894a12c266dc4bd09560c62396c55d0e5933665ea82ec99af09ac163845a99ab18b41d580f100e9334e06d8056831f20ec0b5818e99a306f40bc4ccf81ee29a2665c4ab097a06fc18c8090998f14d45db483b98c220ea223c0e3088d327e0cc81d50392100c0bb4045808a0062421c30718d520d61548b9481db03b40cc81d383a607540de8835089e065c0bc483f8332204a41ac1bd02fd204e03a862c8ff305b420540ed902e204c630816b1076063c40287f903a6075c64f881d003a28142f88c591866182441a883f1522299442188310bd603b408a4c9f831e31be40281bd059605e40d18062831f063c3fc4a7d80362ed20c7c5f5103a09ac0c7883f14fa0b6c010860e831f06f40c74c61837a2e62522c2cd1621221e00d8a4501ae002c44340ed81da111a627c26d006229f2077c0ef088d2ca6210849a888f0d4462843f987f2111a008c0d700210026004800f17490fb618982c702020d2c1808b7f070a0fb4444401193e60b840088b28841f01f41078c6e93c327841db89e494cf0fec5334c4385760e125d0cba1188530ae592862719952d6e01382df16b50abe1578c0c9633145c3ec460b8c162f5a2fecb190bfa327a5f8c2db176a2e0e0008a8e968f0f943f44ab38c4a2c921b0c36104e922262938bf0910b0f3462743cf879e2772046c30d00fe0232299c88501ba035c444437f86060dfa0b1c5f502c605ac43f41638bea058c4ab85f5003e09e451e85f701b6169c4808cd1007d058e0b185f5003e253456a896916d6181c5a3853282c717d451e8163122514ce2fa801f146a333c4b5408386a203ec105852901a2149c2998083156605fa1bfc34b01ea0dfa587c10711f5208e4118827097d296616183848a0f0b6c4b04357831a309a0bac357170904c60988a5902ea141a52cc13102ea24444a5806d01e602dc12c8157075e222a50bc01f17a1222e00f883994b209e2098c16d0262141e51e80d701ba222a0b1c0d701ba24046248956826305b448881310bea03cc63182590432331c4b285071072118c5ec81b500fe058c61541318bea015403780f318c6096410c8507198e259429a805500de20e44aa8bd900fe28f4045809101b604c417b8a1711fd12c62588318910b22144464ac9847212122fac16b0be92a760738a16951b03bc5c1418f831e))) (q (q (ReplayFast.packedGroup 6 0x15a4091809701321ae4357813714660e6c356833919fe19d209bc05d01be15a404b80990d5e04dc09c865a826f025c04c805d01be15a43578133825e050c32d412f812e1a2435184fb02131a0410285dd0ba21a7c0f681c28133017406f85690242048c00a8017025e035404a86e300da199c11c8137028e1a3433d80990d4a06e427d822d188607dc2ee838903e632545ba84790db2056c34c409580ba15a40978121027605340a5866f0caa19cc32780950132196204ac095047219bc0dc84fb045a081408485dd071207cc64a8b7508f219a40ad8656825f04bc0a2814d0ca104be00a80170d0a050433340df812e1ad4350812f02b2037c0f5867e81bf017403686e1012e1ad409186f5024204cc09e868f0d0e0d9c04c86a7045a037a0acc05d012e1ad409186f5025e01b416085cd0bb2056433f8133027a1a3c3438c4319c61a9a0acc0ab012e1ad400b86710282022a097c14d0ce1048e0fe805d0a721bbc091843b0d29048e02e81fd0a721b4c34a4119812e1acc56486a8812f017412380970dbe025c02e8247056609ac1368c6e812f025c36584330da5034621b8c12812f034404b858109da025a04dc27104da106c360409780ba15ac123868705661bdc04b86a70133143467687c4812f025c02e856b09f602640f486a0813301740978aa30372091c37b809b0d1e089c08c8c0307361b5c04c82030bba048c0e34119825e1a3c113824704e209b408c8693033608ac2ef85c7030e05640ad841f0d6104be34782270dee091c159846b08ea11e4358811902b61a4c0cd822b0b860622091c15900ba0acc138826d083e1ac40ad8119048606940cb409b80ba0acc138826d09ae136435886d708ea107c1cd81d90aad025e02e86f71546091c159824509a60e745ba84790d620464122839d00ba15ac37986a709a611e43cf826d0aaa2dd43f086d7025e026c02e856b02b606e433f81ef012e28b2068c01701aa022c06a805d03fe2a8c37b80d10ad609b4664868f024633f411387570d4233ac36b81e903861a9c04c85cd146616ec1c4810a81bf030406f4a2d838e17745164ceb81aa005c350808b03d2070c2e685d918861a3c664c245026a3322607c245181d07fe06a801703fe0242205c4a70815338e2868cea81a30afc00b80d10de6033237bcce30ad6159437b4cff8292196a67ec0d5002e0242675cced02f510b6216840a959309ac1368437053d1ade35b805d058207f435a82b30aba2b2435c44ed89da1b1a374c26f04da1ba2564c17b058233b4286817e83ff07fc04546ef8dda1bc42ae86ee92f308dc56448a18582005c450817e8de70e7451946e580ba0b040bd817f12f211e410981f90dc71bcc67586e50aba1b8a675c5630ad21bda379c6f30dea157c37041f78d1a1a1435281f70cf52a8e55186f30ade1b8a671c6f50ac21bca269c05d154615ac2b084d30de92fee02e86b70d6a15742b486b909a61aba5e9c3310d552a8e2b5856d0dc11f16160817a8dd30e6c192450189ba140455146e783d2070a0d4c2c1057206bc0fa81a909111a5636486cb0aba1b3208cc1190d291ac637486e70ad61ac236fc6a90d9215ac36542b38dde1bb42b586b280db1b7c37785690dd90176136894512a22fec03682b300ba007c5e987c48b7307d42dc48838d920cd619a86bc868319dc1a086c8908b005400b866685670acc460441386721ab2036c9ed00da09b45fd894512a2019c646888280db23044a8805513da09ac136841300da2b544418ceb128a2da44b6441397f609b442284130b56181c31c8944908b24a40c1896b1252060c41d820d04de21145ec4bfb84d624e24f6c9ed04d609b4150865c93db05cc67146d384da09ac14f46d18d7a2fec33b46cf8da21b4c33cc26f04da0d0419a867913da1b3a266c4cd081532960498ca50115334603f8c1c980b007461c469d82c2289423f469b86aa2f622f0c29714e106be0fa81af1499046634e856b0d35026e04d8245073a046451985e307c516e611b81a104c112c626484b08b6716cc02d40df980a037c2dc85e0980f301c0f54ca1964e0a52084c0c1021107ae0f581c283ef03046504147828e07da650c0950211301e60385cc98df10bc14f416188fe05842424ab7966a2ada565c30d062a2b2a5dac20d16351e2e029826319411a463c58690973714bc5ef4b1b96e62afa54fc34f0a060e1252ac7e50fce15ac3d944af87721fb2188c2c716560c2c188803105320aec1a7879b189e12bc25f47ef83062ed23f6ca5517891ee60c28a928f3b11245fe479b89c2137c14641c1838227fa3ccca170c0d1e3e3f687ef0ad61ee23c6c1cf03960472230c46108ce0b123c5c78f0f1a15743c5478f8aca15843cc46918f3a1e3c2b5879a87df0c4c5f241c1869a0aec1f7405d80ba21c41358907056622b400f82790bee2a7c2f685f904da242458d89050262070456a891480bb0acc456826b120e007c13c85f7153e005c0b5890510921a4402e804d17352c6e424805885670acc6424a4b868a145c58d461783b2072c0bb4453834605ea021c04308a600622dfc4690a26185a215c42b13dd04261168a4b021216fc2f0457781ca29a22a9c5770aa5310e27d820494f7057453d8176958b1514016484983062124489445380f631ca106c453041a05fa424c407120e2b142248b9918c2) (ReplayFast.packedGroup 6 0x7cc20482c701da205432483f7121e18ac17381b883e721245a7800105ae24342ff864911e605d448741c1880e244a0a3c06d030e241448a81470806244200ac015038107c600a846083db005454f41eb802a2ada0efc01506f1028e00a80a283af00543fc41cf802a1512022c0150089029e00a80a6838b00544fc41c3802a2cb20dcc015152d06ce00a85028363005422d41af802a2cd20d6c01513fd06ae00a8472835300541cf41a5802a0b1200cc0150031051e5478001028d068e2a483e0832f269c4d0418994a6334a0c3c90700da061c01cc16b0071061e00f8147120901b603688ac8303124c4cf406d80da31da01cc03910e101b601c806d00d221c2036caab00ea01b40768815008700545498195008501b6651898f12122454489826505da01b4302417d802a28a40b78193177a1fe4562415f868a0ecc305836c827b0c1c1e28b9481cb0bfc5ec406d921a31ec0364039807224240af80e512222b540138a8f17c62332072c03915aa24240af813d059601940be8181004e0394547891481cb18e43028265135603fc072899b18f623ca0c0c02713522a3c4d6417d880e04f20afc403027b00e4484802702da32344c48a8f15aa263201cc13d0072230c5f1890882b70d2c57f413f80ea282a09ec909027e04f416b80390c72183430286090b3a17e42d28b8d0806232c0a2ca57007d04f6646890680732aac484813d00720514461815f1301051648986390c0e16ac52188ac807324240a28039102505160a286390c0e17bc5758906828b32344c2413d921204f40a2815b1186057e16b8be1173d056e484813d028a056c00d88ac82b70b5c456884913f9051e4248b4e828b231c4c0813f90922d4209ec039026f01d45064135802a2982094c15f08522892093c4d10c5d033600a807d019a0c04051811c824715842b2875282372d4c54840d18eee034409384b5095a12cc25b80990252046c1a7852107060b343bc85210ef613042ad834f06be13dc28f81231509046e094877901a20d3c1af84f70a4e1dec1c184c1059a1274250846b08f210843be855d0a3e1d9c32181c5023613a2094c527069e04a2093c1ab0df503461a78777024e0344094c383059a0b1c09440d1824e1ddc29080d1012504a625984a7085903460688764824f12d425684b3096e02640c087790eee1d7425a84ad096612dc04c835f0ef6049c2ae877d0a1a05f2093c4c109ee12cc28f863d0c8e049c3be8b81027a11ac2158774824f18f42ec84f70a1a08ac3af41238a1a1d7c3228a370c86046c260857b0a8e1d840f8813709d20664594411984ca0d142fd409b84ba166204bc639160a2d3a044cb9111ed01b65c888f2802b27b4036804b002901b6135826d0542005202ec04b035a05da00bc4c50dce167c28e40158d8e06f4036809b002a005c2ba815b012d005e04d80170d7d005635486bf0d9a005400bc6c906821afc136833b0d761d5c19a40158ace01742bf86cb0232193451b864b0c0613e400a801706ca1aec0918b79024e04a434180890ced048e0f7867708722fe208ccc0102460e241c5868b027e1af2036c09b13da01b408c8145047215cc0a386c7037a04d4280414580da026c35f86cd0d8e161402e856309e21b2208cc9ed034e1f12036c6cb00da04642bd86c682331b2c036809b0d7e051444185890d8d026e363809b03461b240c4855b0b1a160c2bc86a90d961b3427c8431030e04f408c86968313068c36481bd00ba01b436581970d5215943668501099e06220d1c5870b01061e036855b098209c4135826f0c96180c0c386bb09a20c64509835f08aa146a08cc22909f201b42ad89ed04de09b46008289071211ac19281190d7a0e4c34541978b0609c4136841b13da06c40a683e7035214d424e41898d76061e198833f0da104d626784c70269056e263850082b3136c26e85908297073c0ef8176826b1b3c09a833f067a1b8209ac67b026a19fa0a2c2bf04de0ae41368325065202941d4413f84de09b4052832c827b11b45c0413b82ba30d204bc0970d6d04de111824a81bf075c06f4135867619e2099c4dd0a8504be64f818e8247157c11941198346176a01ac2e5006901b6289806c82130b8c1f64083888e020a06fc1cf18bd026615b82c2812b0b3458b406d80ba037c084806d0dc6026404a82c102321b9411f817e8233017406f8109002a005c33885690ccd042608c8123021209b415241239142026208cc10904d609b415081190cfa0424024866e8233046409186f10dd21b5208cc0df0dd9042636380df0132025402e81af0d29037e04c8095024607e406f8ac90d9a29340d9865c81bf02640fc809502460b0451c84a70de208e43a08ad30aa5026608c805d012e025435a85690d5e0f9404b805d0d6a15a435781230d720e6c35680df0d4613ec04c83390ce9037e04b86b502461ae4138826f145e0cc426886aa8133025c09186b900ba1ad42b486af07361ab41ce809901122f4a04cc0970d12042435a409583fa017404c812f0266037c2b48123012a2112099c1b3029a01b2097c09900ba037c2b48123012e09c413582b30d721abc0978bfb181e1244246840a825f025c06f805d0ad21abc09786750266048c04b86b914660e6c209412f80ba037c2b480970d5e048c35c8099058204d409f812f15a608fa04cc05d01be)) (q (ReplayFast.packedGroup 6 0xa1642382b912e908fe05b800d0056060c65c82c2812f003416b809681a300ac11f800c805705ac0b980d1063a0a0c015846b083a0c24189849b12ca2dac30285f90c1a167420783670509034618480d0863b05cc184800d05060c7419489e901b603744be819300710ca6184802b08d6126c141840f083a1d2c02587cc863b0c2401582a112c90c260b5802b08d60b7e5148b1f17310a860068a8f16d600045a94289862617940268570805700ac2038969107600ac203883d057108c61078ae9188d00ae01d8935007620ec0158936832702dc63440d1926a00ee61d800c805720840be40298c0e17bc05b8364801b064c01d82a10326034445f828916d618142fc860d0b3a0ffc30384411006201c16b840f05be2a3c142846f04620034015802900120c7427e842307d20de2144c387007700ec0c988bb0326034416b88b1117e2e0c5d8420596e6311c1078c70823b07b458d40e986a203a45f783010239034606881931012048407687d3057221820a2c20d19ea0062068c0d115aa0c22068c0d105120cba068c37f08aa0a240a28309050600e40c982d71012201445888610c72181c30285ef0bf203d405b808d071622e41ec832911820f441c883f308022ec413a84bf000208140684391853e12843e3438b85ae19240008bb086ff0a240c9838a865f064c1bf4289828a0a0c5a081450326218414e8387032622ec4308455028a0b1c18482830072113c66b88b90c920c7c1dc80210032028419783dd006e1f0413f8288865f12843b688c109ca1f8a144c7dd0e7a0df425080490afe0cba0a2c193028a0b5c45b83c5051222c21c5c8bd10760dfc0c98309101205f4430414588060e2c0c988bb05ae18e430686050c1216742fc85a502890e2e0c98309089e2184404880507ee08340b7817b15d22f745de4387832609ba1b4c3b306d10dfe64688b086cb03cc622430983260c2445f432b839e0caa184c365080600ee0b9819305ae0bb4184803b11610d961bf828300720e2c1c3819305ae22f41b28a8f000222e45528bb111610e1e0c982d704ca22f445d88b70c7211041b28607030e22e450c88aa86ff0dfc0c988be86ff0ff41418039070e0e2c166819305ae101c45885fd151e22e4000837f17110e1e20383870717064c45d438783260b5c45888b7070e2a3a184c19310c10c1618483050b890de627384e313e90d9e56d83310fb50d9631c86050bf218341ff82d7081e1104547828508de0e44004436187be1d0a0c4c18905d50476051811c8683286447b433d862628d219dc307123d0cd61ee8c9c8653056c2f580f5011a0444194432d971623ba192cb8b116d0c6629683dd176d0a1e00d87ee847f0b5c0f9c1830b65075e1e6803883272aac0f9819303ae080c616887516d207de56a893683e7064c0eb8c2d03e6208440e8043990a31dc15b816502f605fc0218b1c83e718e430485a50c0a17e4306859d05ae21d40a2c1451719075e0c9823f00aa0a0c0fb80f1075624ca0c9c23f05ae07cc18c8955106220cc31c8bb10c0a00042fc8a8f050e256418d8a93032a064c0b781e503ae00b218cc1f305ae0a0c1fc803916ba0b1630385ef04ea0b0618182a581fa31dc023809284d72b5444041f3850607cc01c82d704d6092c5ae41f384d603c41398ccb03e60b5c64680f110fe1fec1768bb10c0e000c2f7836104ea22041818a930326065405c809283e709ac1418ccf00720b5c5ae8bd5054a07ca15fcccf026d0a26175824b8c0e17bc121423f80aa0a0c21081f701e20b04144824b047e0b5c17686070bde090c43a423f80aa0a0c21081f7047e0a2467880f10496332c54988210326065405c8ca68513092c144423f80aa0a0c21081f707f20b1415f823f10fd0b1602a8283084207dc15f82c501e20b0444042c5857e0b141328b5902e607fa162c2bf00aa0a0c21081f701e221ec160c06700bd0afe15f824b058218e430385ef140a24da161cc6911ed0b06160826516b20b5c5c88c1511ed0b065b5803b125d0afe11f824b126a33c44ab424b80aa0a0c2108cf703ed08fe02a82830842333c0fbc1f7047e092c0b988ba83ef08fc12588bb00720afc16b8b5d047e092c20186090b4a21840fb88b0857f08fc45b824b95aa30b41258039057e24cc152844f171e23fa15fc17304e10ae6549816f03262ef40eb81cf00590ace2278b8e854b0b5c5ae86070c260f34421424b849625540b98289925e09ae646887a847f00e411f828904d60a8620188ba84d722c413588ba851300e414482d704ca259c4aa8ad1172223fa144c173051102d66428c47056a02d2144c16d04e301d463b426d8606315211fc23f04da09be20388bc84db08fc45d823f007222c4135cac702e6218211fc23f0806101c4b2424b8806255211fc23f0496328c4b2424b87fa05cc43f4243860e09d211fc039158e24d41fe89328467007462c422b858e088a07fc2e70696288c16781b1089a03fc5658b62844f0b3c111c34b0371078e167844f036107760f181dd022a0e9a102c333050d080e0348c7683830b9c0d781c083ff2e4443741f985ce2eac51141f7804e007401e41f38aee21ba0d9c2e7036607061738ba913f606920c3c053169900e601c8908828f0b9c0d7406d891a051a01cc03900d9051e2928b6e80db24140368147030e21240e08b4f0002) (q (ReplayFast.packedGroup 6 0x5f63f282950fcd023e016803114fe0b940be402d880e0a9c222802d15aa023c0e482e50f360bea047c407011e2b5401682e5088a119423381c91752068c4bc81dd039a07820eec08f04aa095c1f341a385ca11142328ba915aa072423382b5080e023c01681a3039a07740f0cb27070d0776120854f0759073617284451752101c1cd8321051a12145ec823b06a9068e56a81cd08ce07740f0846514be068a0f0c1dd07ce023a0eec467038b03cc110408f83c200b404781c515aa07240ee8285888a0bea0f0c08f15aa00b40e482ff08360a140bbc1e102ed0a1620382d3050a0b2217fc44503a20bee57082d386a61a6a164c2e5164e0a341d2831d07450a36191839c811f00b456a81c9011e29bc2a68bd906420b941648a2908fa0a32047ca6f056a0b941d18321183901b61098b98805b00b457b808f00da07241728445162217240fa832683e31d243928745045d06d61088b9880db023c01683f505ca11140cc848d00da2ffc0ea8ba9080a085c0f884be811f023c0168328811f2b540168af707260b94222841d036a1494231835d19e60bfc17b84171422023a0cbc19713c2265a0dacad5057e00b456a83930722107457b840700e2088410d80d501e6143c519811706ba0bec16981b513ca279c478863b139910760168b10872711145c7439195aa00b457b839307210ed61e183b513210e4e23182bf03fa01c4209861716d90e462038ad5194608840798077054e1cdc398856d0e4d0dfe1ea89a7077e2662193c617029605dc4f8815d09110a2e38783c11375094e3a687510aba1d3a0c8c7e90fce15843d9402d88ca119c16482a705ca111401680f3032207241c9802d01e6064401a82e50436052c52f8a1104a6004c03f832684a70b94222801907c21664519847f05161d8a0c8c2e5088a2ea41688199032207540b0cb3f02d100b62328467043e0ad4164837f07ea0b94222802d080a0584605807f145d00b617284451752314c11083930442087c11a8c5305ca0e44129811700590dfe172807d01ce2a741808c0b054e314404f879b06fe2b943c640e585ca00c41d48c4f0032039458841cf85ca00c41d48a3f039e31ca20dc40507ea11140e041a38b32068c2c843938c2e07d41c941f180fe024417b81f0852b15743f441a980620b9423a81a90529104e394874d0aca1d42207c74f0e9a15ac394437f806a0dfa200c40f0f5e1eb4200440f833610042b287a088172b5403841238e5e048c396872a88031e8c0cd87b086ab0d54288431d85ca11d418e43ed8e6a157439c43e987be054a0bec3a902f90ede3c787b70fd615843da43a989c2316a19cc75b0f2a0ce43c8439f987e30241d08160873b079415380348727052c1c98176848309141208484872727c424140b999d202e20c8c2e503210e460cc81d5167e022c15380b9806a02e21c5c7e90fca15943d94191832205ac037402d83ca2c9c617828f005a0a9a1c3c2a7051d05a60b48b27003106d64648a3d130d06462468191168a08e40da437f987e2c9c51f4197910a065a146c2a705190de649484e513790dbe1e8892886cf156c1ef43658c5606b21a8c62b14890cbe50c886e86532bdc1ef431d87420a5211fc0db068e16d201dc0db007506ce47484e511d504f65128480816703cc05987d68103286447d402f805e020201dc347027900ae0158aab007500ae01581b3047d0a264a584e512a10a0e06d836e847f000443c823f003618a45e885a2847f0a2411f828314ce0a2411f82cd0002111431485a10bf230340d889c6854301c4399428986be00ea142c1130c3d08fe00089468077101c22a803b0002251c496863f01b62f6c47d413794662e6201dc001129a101c09b8001007504de0158ccf026e06ce000882f105605f201dc48d088a22d459882d1177629a44a3892d105621e45ff890b0aee035400e840507ea06cc47d8949068e0edc2df402b800222d2006c1d9144a174a000c00d17c6000401d802b15bd000611f8001007600ac13282850ff621ec4408b59031e21ba142cad50001063e0cc818f07ee08c2000cbbf047e00ec015800d05060a14144805900020a8401c8add10f6036c4378a190c9221f2161c0db10dd0a8601d802b001a037406b886f07de21ea144c02b001a060c4394285847e00ac00682d703e621ca11fc02b00760826203887e80770b5c01d85a516e100ee01d8629001900ee01d802b10e9034644484bf03ca082410f408181020062015c16b02e608fc05b802b102e003416b80f301260a840688313041a0b0c14280db109908fe1418039047e00ac00682a101ba0a2448f42a180560c741508922863b00ac40b88190572249a142c3f7157e2ba403f808e847f00ac00682d701a3312c48c402b82e600aa04bc0f3011500ae142823f001a00ac0c18cb905ae025c4998955154a1fbc000864912b9025e0688285047e003401581831972025c20780d5037e02dc049831d062624dc41082b8863b035405b808b00fe06fc18e820d10662afa142c0d1047e0a1400682830072035c14488fd00fa01146344285801a00ac0c18cb9050624cc5f8803901ae03b418e8c4905090c7642882b9139508fe14182d7001a00ac0c18c230072034406a823f0613036c161c1bf016e31a4106809307ee2044574423f85060b5c006802b0306308c01c80db047d) (ReplayFast.packedGroup 6 0x4cc4738129132600bc4db8249001a278c4e3855b032e0f8c4ee81270f6603745af853d0f0616bc10b82110b821f9c3d287a7180e04aa099c79d025200bc2ad83e302660f54047413381a604a400688c9134a261c092c01f186500be3ce8ca3005d046e16d8c14805f0034094855b032e0f8c08d813d0266039c3c185390ab60f8c0cb8743005e069c5e5402f8ab61ecc0c8802f024a293c3bb413d8252034c00688c9134a264c4cc8c41130d046e006812901a604f42ad83e3032e046c4e389dd11ce25dc06e801f02ee156c0068c950f06085c0be84c902da25fa0bbc00d026603743d98561160d046e49888b9003e046c06e838e827b156c0cb88c9134a264c4cc898711e6007c16d818881a71e74094855b07c604f41e180d3001a04cc29d894e8267156c099414f9722077209ec12901a6156c00689950a76053c1dd82cd0279053e2ad83e3032e00344ca853b025a1fa209dc5090aa2142c0d240d3829e2aac0a780d30252156c1df800d117e14ec166813a829f034c094855b001a0f8c1df855b028214ec0994141994622fa09ec00d027712ec5a340d38f3a0efc094855b001a0f8c09d853b0fd2155c5858c950aa218d452a809708420efc29d87e9048a1e1c26e805501da023c06981310351034e25984a700fa034a09dc00d126e1e6456b413781ce1c0a099c1270fd2091c31a850514a904b62ab8c03184d04a62ad8016824f1fa464a87b281f3053c10c820b14b900be1c5802f0ade159c3f9402f87161efc2b187ba802f03940178535005e2e6410a8bdb145206342248259002e114c1f4402f87fa00ba072c00d05bd025e2ab85510396129c277402f801a03940178a2880f701ec04b40e5999e03e463180e5001a059410d8b1d145103e66678c5d057a06b463183f5080e0af40068a6b07be03e401889ef0247326c00c40f980e20a9c39840ef81de081206fc55b06fd028e270812680ff0b8c06f406d85ae2ab2017c1a1027500b616d8ad0802b318400a402b84fe2c0200bc0a3023d00361fe801708aa20ec297800c802f115441d800d002e00ac10b8a688057101c22a883b001a14d401584551076003422283f5080a118c23381c0805700ac01684551076003400b807f01f2118c03681e10a4a00ba07cc0710546118c399407f891a005c22a802d107600340368b6d02520684240404783a205da00bc4551076003422283f5080a118c23381c100fe115441d800d008e118c56a853507c6065c00b804b141a023a03fc02b005a115441d800d008e283c29a852500fe0116022809680ff115441d840703c201fc5ec408f80e61d0a023c02d08aa00ac41d800d08c62b542038a310c2e2db43ce82bf03e201c4209401787c6065c3e3400d808e0b9c0168445001a122c2a4869c801b0034232840507ea011c173802d005611140d2814706a6208a006c017008e0b9c016844517521a74006854d005f00bc5ec4017805a0904047848d008e0b9c2228465002e283453481a500ea050c09683a705a5005e232840507ea123401680470056115400b408f96de0b4456a82a0802f005c09981aa80db076411c82370279011e023848b005a11145d682bd01f22ea4006854717b201b4017c16f005e31ca036c02d15aa011c245840705462eb416882a0808f011c5558047059a00ac0168ad5128a01b40478b6f0962101c016829f043d023e039814d024501b6015802d15aa011c1668945080a0fd45b7806d00e6023c1d78123880a0fd4166802d005603ec663838305ee0d3c411406d8eda01b4091408f805600b456a8047059a101c4a2840507ea2dbc03981fd011e050c14f8137088a00ac01682cd1236251420283f516de1a44200847b034a0d341b981ed1045023e1db806d89ba18ac0d54047805a00ac0238a69128a06d4023806d141a019c0cb8407034600b40fe829f0f961eac2b587c8808f04dc015802d008e101c3b68945053e023a023cad500e601b42028407008e07140a08ca481f3111415884650d3901b60368ad5046a283407c8a68846b10141fa802d00da101c15182cd15aa00ac22a801709ba18ac0d582a0802f01c411a897f002d090620382a2846b023c4a240178e6e1c7c39c872709f2158400b406d994601b20d1cbcd07c501b6015802d080e07c40fe82a303461194205806d043f023c2e481aa811f0fb439b406d881607f4016840705462b5422a821f1466023c090806c843f102c015802d080e07c40fe812283e327444ea889f138a30144ed41e1901a213c42a885700ba21620d1c02d15aa039620382a3054101b61f181970e61017600f8c38805b0ff402e8c4f05ca017401883a900da00b202ec02d088a01740de8bfc80bb0174016408f80e21c8c39387370bd21cd2036c40507ea0d4202ec405080e0fd417282a70f360d92016c02d011e0394036802d080a023c57b82e5088a11ac1f181a312fe065c0b5816f0b72098411a823912f2122423181e102ca05bc0188a0d014e017414741e180e607c20cbc19706fe0ed41e7899283bb2c3c48541cd926206a6483810711ed01b6016808f00da039663082e500620ea4142406d811e2bdc202802d02de13bc0d183df00da2bdc0d48af714d601b4231846b01ca087c0a081f080db111403684688347068c047802d08c6086c072cb110a1e03920d1c08f005a1114234852501c9))))) (q (q (q (ReplayFast.packedGroup 6 0x16940c38007001e00f443a418797ae18242d28605068a24cc43a803f030e24dc220800903c200f20c3cbd70c1a16742e586070c260b645498185033a2e4447b818708ae109c19f836880cf019c02fc66d00bd062e000892a8193053c019818b03da0704000826305b2243449e83c115ce11dc5d886070c0a01e400185b70c0201f447e8349020e324c50f822f019107b60c5814f0066023c1fc82d919b221ea02fc66b1742017c38b80d50393115c0af419185ca31fa0c5c1ed029f01344968947029e023c1388033029e21e44a8801d068a0c1c1d88bc30a262f7a0a7c947011e00cc1fc890b1722053c08b88fb01b203f43bf408f809a00cc047818b03e206440fe82d90002270444a83b3039107c60c5808f009a00cc0c881f103fb000446a41f185b2060c00089c117ae308c30380390b5602dc5a5805b01b625c20c8c18b0066023c0db8001175e237a0c5c8b5128e0644053c04d1259023e05388b7011e062c0f6cbaf0065029e047818b036e00ca047c04d1162029c0c58033009a24bc0c1805105b20ecc1a28bd70fda181c00381e10b56287c21f805b01b6023c0f6819312e907b61728ba9103a0ae2053c18b0066029c0db8baf116d06de16c801f095d029e02680a71161062e026892d010f166c45a404d8316021c02681a3800225020c5c087006601340c581b70c5a019c5978299034631b20dbc18b036e04fe0f6813e836f01340e08cf70317062c59781b683d30b1c595830b0532134418882e50f362ac20dbc18b14c6021c0c5883b041a011c58d41a387660f044ce418b83ae062c0268087006601c44ab808f05b20bbc302860112d60974394812105b20d140798705032f1c840f481b70b9e179c4c18b770731062e02683b90065021e0cb8aab010e068c0cb804d0066018401c83e1071a2b9c303861300021b6c36e818b1279021e0cb81a30596021a0f6c2cb15e9078600180071741062e0c58ba08347065c4098cf7032d062e1d5879301aa062a0cbc04d03c206ac0cb81a3009a2cbc04741e18306068c0398716834700cc026819703ae068c0d541d9901a0ae20d1c1d705b20ee41778607030616ac02d80d5034602dc189809283470ee40d181d1800224f20d1c18305b20bbc30385ab00b603541844197809a00cc0cb8077034606d456e886105b20ee417786090b4a01dc0da8733052e00fc20483130ed62b8a0d1c04d032e01dc0da8add009a065c03b81b50066068c0c182d907720bbc30385ab00b603542db87ed000a07446568b2310dd074620482c701da1ff418983f719061fd43158b13156222420e4c01b0fd9065e20181968357000445941a385b20a1a0cbc2a101e607240238091828a09fc009809082bb0ee43e3401980620be400c413387ba03ec12e809b146a2fe40ab40bd863e0cac3ee404d929a02f467b804c81f32ad4590404d809a02f42018133030604bc475880f04ba01c4394814b03361c7453d815d177a284407980f881171d540458090814f060c099404d83ae02f40308033014e0cac13f804d086a0ce40c1819711b9026e1ee85310135065e18f87710fc60cfc3ea40a780660cac053418b88ae3062053c0a70f8502f605e803315560b2c1f089470762053c66d81170f0d02f6201818b00ee065c0a588c510ca02f405786fc832f060c03b87168317062c597818b053200cc1f087c7077a0ec44c8418b83160c4c20180730e760cac39f833306621bf43b7874c831700cc1f08073128e0ec43a1408b944e022a091c1970e85029e18f893a8067248405381a3006625244ae81ab126221f427f8cd90c46008416a840d0245029e053895e8047008c01282250315029e0538cf7034601c409488b88347029c1fc895f0346029c0308949000207444eb81d7853200c423b8755147e2df20e8c001117224fc018829903a21d5400c41d18306000449f8a3f18562582053c03303a2243c053807518f9029e053894907a62aac1f081b500961f1a0e8cc2d014d021e5958477010e0192053c95f014e068e45c859b1261029e4a480a7034507165448a428347243c3e9887c814f252405381a300e6023c16381a88347000407681a310b22ed2053c1ab053200c451f82e5014e0a42019c92112be07140198af3129207440e2803302e622e40c18931003e291c3f7830312c621f431983dd196507464a48001038a298c49f41c583a20714019894907f2254c43e8c890c0e17bc575893083a3071467b803283970a5c20882e50fbe17820e2c95f129205cc0e281cb11da235c64388688397060c4a98cbb126107160e28173052e0a820e2c94902e600044e9889911c22af45214033838a2aac01941c5929207044a481ab05360f841c687c6838301d40dac3e1071a1d0a019c9210066257a0d6c641035300ac5954033929200cc45c818312622a6c48741a5803e1fba019c949034a01cc0008033053a06a414b873280670b1c0d582970c3629c40198b43050106ae000893e835327644708899034f060c5f941a59292023e1f0838d011d068e01c800113a623840eb818303432a245fb4191830632ea0bbca6315b904f62d88627164900de01b81b8826701c438b412983061c5a093c02b1565034e3de814d04a5025e2ad87e7012e034c2ae87730fc9025e2ad87e9192a18d404b40d38ab6064404bc09714a900be651879d01a6) (ReplayFast.packedGroup 6 0x5c0148089075e22d4026c29d009a139442f885d143901360c1855b053a0132046c27f0ec50226014808d161a005c2ad8173011a1db40538089018700043a684e51365023605380170ab6022401481730002023428b837913620a6407c408d8112029c00b80290ab60dbc0464089802e156c0148173014e26d44dc851709ca1db404487f0814f00a400b80a70186145c000893d013700c40eb8c4f013503e621a87ce8187030c05380170ab600a41e8808d81120232053c017014e03e428b855b02e61db430e89de81f3029c061c0170052156c044874e817b05bc27a87970fe2060c0d940a7802e00a42ad8089002e05bc053851711ca060c0b9855b09ea28844ef40a78f2e060c47283c7011b1f9c0a1814d044102261068089094a14da044c1d3041a14dc2548abe80670b6445c402987f200a448c8029115e00cc00b83d1111500a60148935005200cc45e8017003e0f44647827b12ae0c0c05b8570810f2ef45494029802e00a404381730ab62364025c4e50eda1d3402587ce810f05cc0c18029002e156c49984e5009b1db43ca40298066005c0148a8a806724741fc894d116a24b407981bf016e005c4178033011a021a019c183128e064c28b83c7140623ea00bc3f90066005c02680a7080e2304006808905c6070c49c896d1882256a053cb9b009902066478958809b005c0268929016e0f6c079825d02a2044c0888597102e31ca026c033002e013404080f3037e0224018809b85c60ea40a2408b84aa093c0f2408980022512040c0b707b603cc12e81510b2e03cc0df8ba4809b01344b588c10b3624e2026c04d01022fd44ab408181022fd445b408197ea01da026c35f002e02dc1ed80f304ba01342cc852b194901de2cd892e80670fe4019405f85c601761f58a86809b02dc04984cb194900ce4a88b9b123a22d44a8894d0066005c0268bf5128d01364a7804d04ba060c1ed805b0b62189c5d185130b2a02dc07981510eb21e0c1d08088809b036c0404033802e20ac1ed81f90571005e0158b9b002d00ae0158005124900ae0158aab009a017c019800500ba01e41f081c10532057202ec00500560174555891e80bb00cc002805d1239017e0158cf700660014015891d00ba2bcc48f405d975e2462015c005115e017c019804d000a00ac03b805d120a06d4439888707de23d202ec3b900ba241417886070b56022c4438c4911e9022e4498afb01d221ba02ec05d123d00ae01980051252013402f809b01160754015829907c20572045c1d501160b1c2988001109603e4061408b8072000404589b0813701cc0da8c4d014d022e06e83c105b2308c5c3815f08ae078202fc005115e022c02f800503aa24a408e809b146a132c298825d07ba16540ac80fb00e202f40998153197e043410785e309d60c342ac8b09164e2e9c517411d80be01340198005123e01c4494825d024221cc1d9834505b22ecc30386050b56180453a81970e51017602e891881170134002807880bf00cc02680051252053c0eb808b04ba233c5d788d307ba03ec51a809b00be02dc0a883150239053e0198005009a022c00088d0823b13cc5a58a5c81f3000418182d906262e4c4d740ef853219040d680c98562339a045c0c901e601e40b98031053205940458a3f08320a4a064cc4d1231030e0808709023900ae1638b2b03d201cc015408f89be0a4a03cc0011235017e1ee8078809b2474002c033009a001402f808f139e2aac4e482d911b62fd44c583c1189225cc06b8be8817b03ec1ee853104ba054c65f8595048a047a047c0051556017c002804d011e01cc053408f8066023c02f8005009a0ee445881830f260f7449c40a781d2045c0e6870c811f017c053407d80fa32bc0774089866e1e0202fc0050066017c044808f10fe02f403a89130186282c45e40c395ce181c2f78bc90606221c6238900817b017c044896b0066001457982d9117a0ee465e8276811f022402f8033000a25ac047891307820b6405a8aab1179023e16c8a15011e22f205ac79905dd023e00f8cbd171102260448aab0009022602f80330112023c0db88ad04662182047c05f011200040398033036e22b44598031026a045c45581070e19022602f803305b200140448071066a0694460408980be00140198089036e2302044c2d907ba06dc1dc82e90c0e17bc05b8089017a22ca044c77708ee1d543ee833304e9021e2b88315057203e203cc29b02b9017e4a6803300be021c03a8079000a017c074408780660134002805f155601cc03c8173162a31e203cc11703ba1c32033c2dd055d017e02f800500ce2bcc45a40678306007c02c85ad0be2281443c405f800a28540434005809a017c49a805f12ae017c019806705b2022403c803300ce0b6402f804d12262e2c1838005003e2cf430888bd01aa02d448040798066019c16c805f00f2022660a887e80f30fe4019806705b2017c61088bc80cf253402fc04d019224bc064814f009a023c019806700f201d402f4079800224ac5eb86070b6e11dc03c89071722073406188f680cf00cc0a780c9009a023c0338187068a2f5c302818b0c020ecc0e980890cda1b740a18065056e06745904089868a2f5c302818b0c020ecc0ce893718f602220cec82105b22a4c22782e50822065423f8539072a0c6c0b88ca0830f00cc0268bd70c12)) (q (ReplayFast.packedGroup 6 0x2400e8c8f123d044617382e3128500ee0888aab0075044600481110272058c006804d189504e60888009025300cc66c411b859a04e2088c03b001204440b18001001a054461b89428223044401d8129035504460ac80090bea2b5445f403b95aa044401d8009023600745dd8915079a20e2088c00919b20b6c4ac403b95aa0444004815902ba256401d863b014d00ee00e8c15009a286401d890282bb0564004801d09560cb20acc00902a300746194111801217d42558c15116d024617282c702210026004809110e504fe1068b7318cd024604880091231028654085ab0c0e16c431382aa81230024048813f0141024600481d50002028416380911032246c17281118ed206e2061c2c70bc20a5c27082811572072a048c0a1001201c406188af0222018400d80011236298c49083b9170e035440c81d508aa126c04887328187028400488af124e2dac30385ab14a229d40618111880e2492061c0d5069611040a440a18012028448f4009801221d4050800901862b7400088968187030c0508009167621ea061cad503aa002405080c3041205441f7811110c20144440886f10fa01bc438811707a6041c1a48653143d044608882c705c606bc3fd8abe82a303d455288810ff621f42208bb30c0e29443b4814881872004091400995aa002405080c3155624ba061caab15e224344ac80c316d5053e0a38111157d002656a8008829b0b1c55041398a5a125c6184009801202844588139126e24bc4838b6b0c0e16ac53a80d7189223da09cc1d500120004410892b026730a459f8b3881070964041408985b627aa004c0a103aa00240e88001104e2ed2004c009014207540448133021330dc41e81088267101c4ab408982720b8c0ea8133058e0d2c204814d108202220a6c34b08822dac30385ab14a2053209cc1d5116e10241a582c710120b8c0444129986e22f2044c11103d50026050800915ba0742004c0a1025204e40ea8133001220dc0914009811201bc0048915110e0fbc481400996d6181c2d58a7501aa006c02883b916d618242d2860714a2181422083130292320c1a18a1f0012197c56c866081130224420812281132dac3038a5108820ee407d808902920dd4631414d94ea03540a4c2c706262f1c1c2414397de2a340c68c8a8273075409988b902722ecc30485a5158222b209cc8b9117e110422a804d0272298c5d986050932230445d84e507de1db445586eb18ad04e61dc844107ba02260448513023904ce4198122811f13840474129880e22f4094806f12ae298c09983b907a6268a099c01b009a2e1c06a813309320f943a141338a62096c110412992ae298c07d8313146a1db410e849912d2257c4b58acf12c903f61dc8a788143028443980fd0142246208ec11d05e5026e24d802b0ab6026a07ec0a101fa204c0508cf701fb03f44578ce1120903f607e88af16aa23d207ec2b300e2101c201849b14320d7c015855b07960d82067c02b06ce1d0a050c0cf0142000443b40a18142033c0ea87fb0245033e05080fd019d036651d80d881fb30b407e411d8c4a1162088c30f05f903f607e81d50222047409488ad16d618242d286051012063c4558347005a0024003803c82530b6c00d8b67102a048e6148145002605a2088c111023b09bc16d8407173e181c5bd81138b56337c4804111888233743038a51198103f607e810d800230b445940fd8002337430385ab19be209c07cc18f11f1036616c83b3072d034e06d8b06819f02846168ad5117e210464486070b56337c0c7890281872fac30440c19206003448040bd928600344a040a79226003448a40a181422eec0538906816f11041a382db179e287c303860504d2099c3098aa706da28ac28c80b6814f02840fb8b91014e328c49a40b78a2a128a053c3cd179e1814303861308820b6c07e88f7068e0364553820106d902860ea800115aa30a40508b7b016e029c405816111a902de3ff81611129029e5b5860719ca23da050c9c310a60582021c1d30085027e0b78a9d0602059404f81e4813700a41f18122811b156c247802a802f012c2018016808b0f140c440178096026c00b8029009602dc0798093062e0114050816f17be13cc2c1808c81130c4c5db406d85ae246a030c2db124d012e0b9804b002e2fd4014404d85b2141a025c0f3016e024c2688ca4809332443aa8c0a80531284006849e802f039400b80290096012414c8173086a11c44b2404b809601240d1404b929a01260148061005202245978017009a012c01480890ab60a743b682c701f601242898a5b014e02f4061855b0272000406989b3146613943d480cf0f0a1e24060896e8093005c2ad829d0eda030c00089b307a211c427287e5009203e43f8404d923a012e02680170096144c01480890ab60a743b682c701f6296c05380bd04a6103c106857c809b005c0258513005202242ad829d0eda0b1c086404b809a005c014808901362a94000855b053a01b41e882ef0c0e044402588e2822329440c1845e809b22d40948017005202242ad829d0eda0b1c0268513021b03ec52d80a7017a05340698a330a5102f62ad838314aa17240be40a78a26156c1d785690ada157c1c187bb0b921fca026c0170052022414e80a7009a052405e80f986ee15c205ec55b017901362ad829d0eda1f9402681b2814f) (ReplayFast.packedGroup 6 0x32a4394845103ea2afc4f78321194101de00e8009000a00d40cc807108aa008424d871680db00d43e988ac80cb0074004800500c600d401088ba80c7060c0504035805a0074000892b155600d2030c037005100d600e802d125e008440e882100c2001422a82a700c600d464486090b4a00fc05580f100f63154045822109721332030caab003a00b4030892f003a002401080050882066422a849b18fa01d415386c30d8a2d645d0834100c9018600e8936805b33dc01640458bc212f406140218042100c022801d001200140cc845500c20234032801d000a2ecc30386090c2616945558939125e09b45254065803a24c2022c0450043100c010404580c22a4c0ca801d001206640e980450822100c410807f02cd018e00e8009033209c2030c063003a00240cc80f700c20192031c01d0012066403a806300c30adc5904045803a0004201892a805b007441f800880430074458801d001200140108a430b56181c54c89068043001400e8009030600845398a7c8043069c52185ab0c0e060c53e82f30a46207449b8633075e144c6448a8b125e24e41a5848f02d20df2002c001000a25042038076800b0084002887e80430014203801d10e9001600e80090332001466a802d000a007409c8008800b01b445e807700da20ec0028021107a0242010c06d008a01dc41d883d12be0b6430780210289011603689570fa6322448986071432044a002c01d00120664038807700da018424d8045000a156c2048a49041a15442098253042629ec0bc404580da011403bc02d00db0074006800903320b7a030c40300c1011600d896905b620ec084895716ce244c50c8045120101861fe802d926a0076016801d00822aac43d4041878a00ee12582f2805b04cc00e802d10fe166c430402d803a0184016826a8027004c3aa8a3f03220a9a00ec03b00ee06640368075003a01042cd8a0b02510106139803b033201b403a8077003a0204000802d0222010415380cb07ae1cc41e9891109fe188c0108c80810300ec00080391532282c30388b30b56290a020c01d005a00ec0cc806d00ea01dc0408a0b19b21f4c1a588ad109218cc0208cc3148e144c1d78917060632c2040c9151532181c50585ab148622fa00ec03b033201b403b8271003a323c48688b707a6060c0204077805a01b405383d3003a20e2036c03b00da01dc0408af3003a166c0198bb0810301dc036803b000200740168111012a089c04c8081116502a616781b8813301dc016803b033201b404a80a907120484139807101320a9c63e80cb006a06f42ad85eb02b6152461f873903ce097c39382290a82193451b824c813300ec016806d00ee02540008111003a10441ec834b144603d4040880507e602e4181830d062a09ec04c84bf07a215340af88c081730fcc4028cb505fa222204ac01d01022bcc45f40818fde060c53b8a470a2632da03bc077007601b400e8c8712a62ecc1dc82d90c121fb413d83250b4a09b203bc077005a0004088801d0102321c49e80b9003a09cc04a8954817303c4000893d003a019413c8b030be233144ad4095854e13fc0108c81084901de036803b003a09cc6478077116d01b6099806d087a257a036c133005a321c4ab896910760f6407f8133007606640168001017a25a41398c8712ae03d403883d9015220f441d806d019602e45cb406d907a0292016c095033201b403a8125141600b2036c151024a04fc036887d04c60564579887a82b311045d0805303fd01b604a8199024a01b403a8a0b00da00b60a88125005a02fc0ff406d824a2bcc0a8832f02a221ec036813e812b0494555812517220254016c15108d604cc1318871005a21ea09fc13302a221fa092c1510249036606c8bd68267328c0068133110204cc092c12510c104e60cc82be826700ec0cc80e4812b01845dd809500c200ec0048133001a227417680010c0e285c43141338002218c103889a812b01845dd8094822b0b6443e409596f60754004803b00c2045456a809502c61fdc099409581f62abc04a804d0272181c50b886082732dac17588a7077e22a208ac06115aa018401d800902720454131816310de21b45ac886a8273018401d800903aa0d5c09c886f024a32ac45241398fee334459c402d90de21fc0168880822b219c10388a280db098c5ac406190e600ee004803b02ba018401d8819007601b40048075027209cc06581d5014b0fcc09f4061827207541ec806101fe00ec0368929001202941818ccd17910296004803b00e2018409c806d000209cc06580a51235032e0148c7c814b32d41a583d905ce288c0ea82fd07e62222030c13907b200ec03689290012056400e806117120c0c59b807107a2307a036c03b0012057401d800902fa01d42ad8139003a09cc0ea834b07ae058423582e70bd6056c2a48a23014a061c0c4806d054e00d439c8531045e1c8c11e81e5019604520c4c15b0bd602941a582e70a92290454181b880db01b45d84161807600240c38303179217c43048160830f04e41eb8bb9020204e20aec15d19b105f65fa813882d3056c1a583dd05ce288c2f580a902d20dec01b416985ea18842a482e71576163c12f84cb08960e7a0b0cb6b124d056601d800d02c2056466c800882c304e401d8c3700f1057e247847e82bb0b64490415985b60b644df41398076))) (q (q (ReplayFast.packedGroup 6 0x24001802b003a2b9c30385ef04ea0c0c1528004803b0024001801d155600f2015c005003a00ac5558953058a2992015c005002e243a001c009003200cc01188b9000a066400b82631762000c0d58031026a22b44558349078220240028199002e03b450f82b9117d008e01088ae8013008c0048aab006a00e40154035800a066401a40238032001c011891915560014003806917760e341f086630cca2d2406a8715125e00dc0e48ba0806f001c4984023800e00140b588ce8033008401b8019007a008c00c80210082001441980428083006445b403d8082001400b890c8077001400b8904806f006401080370056002401ccb91000a0f1417986070c26001c47b82c118d500de0028035802e001c483402b800e24ba011c3cd00750076101800480330d2c00c82e701520064173802d01da001400e803107520ae200ec005000203b40ec4019955622fc010802d088200245b586070bde22b41e9811d04ea0404289830314b22c82004c8b1000f0024000801d0032001400b8007001a11ac48980bd12be0a640188a3f165e0c6c4ab80d9020e04d4480401d803a00140188299000e28fc191808f0012005c076816f010d0076003800d0002250400cc005003a00c414c8007147e002400b80ed0032013c04e81fb011e021a00ec0050012005c01c810d000200741e9882701da0bcc30385ab173a0fdc11888f8803b002403c401985ca2a1c20a8031053228fc1658bc1014600640a381db039d002656a8007801200040028007165e250a004c001080e00140038021002e03b4004801d10b62ed200ec0071556001c20480210012001400b80ed003a0c4c1fb8c2b030604045b980bb101a31d40b280d0803b001400b80ed10962ed2004c005165e001e00381d1080e001400380090072008400b4009800e00044a18001000e250416d8001079a001c5e784410c0e183430285b707fe135400482cb0756336c06a802311f1002616d80010012001c48d8c251165002600480070002250a004c00916660012004c00705b60f3400082ef0c0e18142db89411166209441380dd004603e2003c407005a00dc00384070069001e0038005005a049c0108ca300e5001e003802d001202241e68021000a0a6400e82ef00e6181c5e087470c260c0c0158c6b0ab60f8c02e82bb007a03540668900807b2cf43c180eb12f500de0048956806b00b40048912805b00140b580168013001c026800908aa008414582ef0c0e184c528801d00e6247c22a87470056001414c8bc1060600b452589be803b0074002402d88aa1d1c58c802a804305ac002400983320024003804d08aa1d1c015855b01be0f8c177860714a21f642898403012d0026003819908aa00140048073003b03bc04d4009800e01340cc8455000a0a645e083030e8e00ac06f89590a2e2d9430383ab0c260dc2003c05f000b001400e802110e9001601a8021022a0014163803505aa088c0034005808e00d40108115006e008443d802d00422864161801d001200b45778004806f008443d801d001200b400281830042068443840358002008401a803706be018a01bc021000200d444b83c500b500d6003801d00120664002845505ca00dc01a803d058e01241e8804500c200aa024c059007b011c01b4035806e001c172803d045600d201bc00705ca00b402a801d00120664038800508aa012402d82c70456011401b844f037200a43b6834f00561d0c0ef82530afa103a02dc2ef00b60acc003405b803a0024002802d0306181c2d5802110de2bb443d404985de181c2d58007004203b4024805b0ffa024202dc01d001200140168021173a0fbc4374059829a001a024c01d00120014016818305de181c2d5805b004214cc024835b06b221ec076801d0012001401681830042308c3fe8abe8093008400e8009000a060c17786070b56016c5c28532800f008400382db1101001e0038001004201241e28062809300740048199000e001422a80470092001c1d7806501aa0162032c34b058e286a02cc02d003a00240f98004800f0074004802d000a060c028802105e6181c2d58a5100b2016c0038065143e2202032c0d5055a0d0c22e8363029221ea031cadd112d01261e8802b14c6126a016c02d00422182023c021078a21ea01ec02107720f4c447403580420f141e9888c80470b6c2208053037602dc0828a948043008400e8009000a00d40c1801b148616b42d585a50c0e067c503803d16d600fc0f7881f1036008a01ac021006a00744584021803a002400080050042011c0c18a430b56181c5038b6b030a2a4c4a14047806a06ac010c01d001200140318021008e00d401982ed0c12169401f80ab0fa622b418980f50125008600e8009000a011c01a819900e2008422a80fd00da033c24d8029037a2024024861702960384128811f1879011e1718077045600d400e8009033201c400280470306290c0cf8a7d038a16b412382a9075e169401f80ab00ca05540ab8103021e03542da83c511f901961e983c51219011e032807700da008400e8009033201ec01483db037a011c01a80710b261cc413e814e80f700d400e8009033201c403d83db0b261d0a03dc035003a00240cc807100421db43a6803509ca230203bc01d001200d40cc8071000a1154010849b14f61c74023861705c601dc097819b02f6) (ReplayFast.packedGroup 6 0x2b540018a430b5a17c45028a1d0071007600e8ad500050076009803300320034003803d182e290a009c03f001300840018009003200f4021800d000e060c3dc8a068013007400480170086008c01d803d089e33dc01c817f152608ec4fb8013003d007664282b5170a30b401c8033007a2b0c01b4001806a009c00c8001000e007401c85f50b36000a00ec0090066007401a80430056009c00c8c170036009402b4001806a010c013801900120114015804f001200cc210801d015e101c01c82a70c621be40008be6809f00d4013802d0032013c029800702620fec01c4053809e00d40218027003200ac22a802d02c605dc01c404f803a00d40138019005a000c1fe8007148601360c1813c8093060c60d4009802e0074011803b00920d7c004800d009e014c0388cf700722bac2fb85a7009a33bc62a40538092286401b8347009e0d7c004800d000e005c00e806b03020064002801b00b1013e024804f000600861af8020809f01241af8009001a001c00b804f075e0f6c00285171432014c01b404f8092013c02d8a19006d016e00283c706be002400680070a2e005c029cc77068e007400c801b01a5013e024835f001218842a480370ab60d7c004825d001a001c2358017003a31dc079801902a6290c06d81030b521c1c4f9822f01890126024802b009e014c15b817a80a7014c514800680a7006422a805b00a50126024802b009e00640298aaf00b7001c1038aa50071014e00c8003002e007400d83d9069603ec5578383000e144c0c184c3087e11040d88034809f00ac01381e3006901260c282b1056a0adc00b802b003a2dfc0e182cf0072001c00c82070006060c5034045802e01ba013c027007d010e1af8008807b005c00e401581f614d43848014802f05ac00b803d00e600cc021802b0792006406e8009000600340038183159a2fdc2d78a01008a00dc002871518d61704024812b067e1c4c2c587188093010c015816b000600f400c8017006600240068007159a00140398045009215241c483c9006e060c5fb85af1402319428a846b0e3614fc32585cf0dce1c42024c037006600ac1e4803107c2045c083870a808b00cc01583c900320374039817507c204da021c03d003205ac00b8033189200dc06b810101ca001c0b58017007a0064039800303061c0201ec03d007f2aac015403d86be002401d80230571009e1af846b0011009606b83ef006d008656a8008801f14ec005cc970ea2091c31a8505081d00260058c2d001600240158039060e31dc5dd8069006600741e48aeb0be628046358b7b006d002e5bd800b0032002401a816b005600dc1a3801d080e001c007816d0059003e028802300762d6c091801e80172dec00c802b006e036c31b80388013002c616800b004600ec01a800f004200dc63b8c8500ea0ad40044021805600e401a800b001e00cc1e4830718d618542f88242801f00e4015801701e200745c8803714d2003c003878b003d003e01c802b15d617dc2d385f3140217b4078830704c6008c01d8053068e29a40038441009e175c2438005190a0b5401882b517be152c2958c5516720214652400b800600ac01a801900a2002c00f805b0072003c0198021080e001c0c1844117ee16a40ba8c110061008601a802b0016007c02d8039001e00cc00c8051000600dc1a38021000e32642d48b9c804300ac02d84070071003e00c8051002e00740138021006e286401880450882003a010c01b00a20d1c66985a91932003e203800680170064015805b0072002c0398033001e007414c80c90351003e0578b610b5a169401f400b8056016c01c8019004600ec01a8017003a01c40058037143200c41d88407019e010c24d400b824200f4010801b19a616bc50085ad0b4a16a44f980db00a200fc11f8a6d016202b4141800b001e0094063822d09f617540e385bd0216121c02484430609016e18380190006291c31b818301b6001c5ed8036808f0d24023401380262ce202cc0db0a2e2bf2027c517155101360598171010d012e0a18bca8093186457c404784ca019a020ca090081011616e811880870fc45c240419826024a000c001051100f6000882c807700044174039800224b201bc00111f500d6000894e80670004485403180022522016c001129500ae0008946804700044154021800220a200fc0011275007600088788033000445a400780022532002c00112a1000e48e800180320014001800d08aa001c49b801f000225640168835014d000600180050032115401680a7000a000c22a800d000e24dc1e98001009a09dc17583030c0e2f942d58afb01810006002800308aa000461b80bc80330014001800d0281001600c81990009006616d801d00320f4c05a801d004200ac1e9801905b6000c0118a690676247c06a836b068e2d5a015c019003a0b6c555802307a602d200ec021007500160728003803a00cc01880050056066400b8003122500ce0028173000622f40038005155633bc152402b8006249400e8163000a000c10188bc803b001c49a8003800600ac00e8031803e2fb2015c003003a00ac018859b120900c60018163003900ae0038005040e012a00ec003003200040028199002e060c00388211256241c0188a990c0e16ac5ce8bf711ee01f44974019800a001c0b589188013039c04f40038032)) (q (ReplayFast.packedGroup 4 0x1f42007c00b000600240158007062600140178031001a00d429d8027002e01c4014842f0e71002e006812d0005001e004802b00060b34008800d006a009c00c8031002e001c20380f5007233e409880050842139429d8041054e004c3e8400780060044004802b063200c400b800d006a009c038800300220024015803b000a14ec00580150051000e008803d001a00d40138019003600c4004802b002e001c220801d0072098c103800300e22f140c184c30b52144c170803701c6007c1c083dd001d007e0068035004e0064003801d007200441038049000500760068035004e0064003803d00360074001804d1789003e002849d001d0076004802b00220cf4004802b002200ec041800900560c4c0068035004e0064028803d0062001c2208037008e007c002853b001200ac00880fb058e298c3b6802d093233ec009c13b0c6a1c22008c009005600440018013009600da009c0bf00250046008800717b6004e0068035004e01140198019006200240158037022e041c06b81010dfd00460068035006611040188027003200f400d8bc50b52004401b800901d200aa006c00d00260062006c01d001a001c00b805515aa000c0388183004200a438b4021801200ac011803b014900760068007001200ac011803b007a004c00c801d07ba) (q (ReplayFast.packedGroup 1 0x2001c003001a0024015800502360b7a002c0090056001c18980390006003401a8027003200c400b80050a7600bc005800f026212542728c13054e) (ReplayFast.packedGroup 0 0xb8003001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18318 : (runProg 6 (evenMask 217) (s18318,get4 s18318 0) p18318).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4021 := (m.poolC true [7, 47] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [58] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h7 h8 h36 h38 h44 h56 h71 h74 h82 h85 h94 h104 h108
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u10 := (R u74 Z459 74)
  have u81 := (R u85 (R u82 (R u65 Z862 65) 82) 85)
  have u18 := (R u82 Z883 82)
  have u21 := (R u85 Z1042 85)
  have u86 := (R u94 (R u85 (R u82 Z1126 82) 85) 94)
  have u90 := (R u94 (R u82 (R u74 Z1350 74) 82) 94)
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u84 := (R (R (R u82 (R (R Z930 u66 66) u81 81) 82) u86 86) u90 90)
  have u114 := (R (R (R u82 (R (R Z934 u66 66) u81 81) 82) u86 86) u90 90)
  have u20 := (R u84 Z989 84)
  have u50 := (R u114 Z2541 114)
  have good : Claims4 f s18318 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z6008,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1447,(R u114 (R u82 Z2582 82) 114),Z3663⟩,⟨⟨(R u65 Z447 65),(R (R Z6746 u7 7) u71 71),(R u65 Z447 65),(R u65 Z447 65)⟩,(R Z1760 u66 66),Z2854,Z4148⟩,⟨⟨(R u94 (R u74 Z716 74) 94),(R (R Z7065 u7 7) u71 71),(R u94 (R u74 Z716 74) 94),(R u94 (R u74 Z716 74) 94)⟩,Z2112,(R u121 Z3132 121),(R (R Z4753 u8 8) u86 86)⟩,⟨⟨(R u85 (R (R Z1094 u69 69) u81 81) 85),Z7428,(R u85 (R (R Z1094 u69 69) u81 81) 85),(R u85 (R (R Z1094 u69 69) u81 81) 85)⟩,Z2378,Z3303,(R Z5168 u56 56)⟩⟩,⟨⟨⟨Z88,(R (R Z6132 u7 7) u71 71),Z88,Z88⟩,(R u94 (R (R Z1552 u86 86) u90 90) 94),Z2647,Z3767⟩,⟨⟨(R u91 Z554 91),(R Z6857 u104 104),(R u91 Z554 91),(R u91 Z554 91)⟩,(R (R Z1866 u104 104) u108 108),(R Z2911 u104 104),(R Z4460 u90 90)⟩,⟨⟨Z777,(R (R Z7113 u7 7) u71 71),Z777,Z777⟩,Z2207,Z3187,(R (R (R Z4834 u8 8) u56 56) u90 90)⟩,⟨⟨(R u84 Z1232 84),Z7478,(R u84 Z1232 84),(R u84 Z1232 84)⟩,Z2427,Z3351,(R Z5548 u36 36)⟩⟩,⟨⟨⟨(R (R (R Z167 u8 8) u20 20) u36 36),(R (R Z6164 u7 7) u71 71),(R (R (R Z167 u8 8) u20 20) u36 36),(R (R (R Z167 u8 8) u20 20) u36 36)⟩,(R u91 Z1596 91),(R u37 Z2703 37),Z3875⟩,⟨⟨Z621,(R (R Z6900 u7 7) u71 71),Z621,Z621⟩,(R u101 Z1899 101),(R u57 Z2947 57),(R Z4572 u36 36)⟩,⟨⟨Z817,(R (R Z7142 u7 7) u71 71),Z817,Z817⟩,(R u44 Z2242 44),Z3233,(R Z4882 u8 8)⟩,⟨⟨(R (R (R Z1328 u10 10) u18 18) u30 30),Z7735,(R (R (R Z1328 u10 10) u18 18) u30 30),(R (R (R Z1328 u10 10) u18 18) u30 30)⟩,Z2444,Z3472,(R Z5761 u36 36)⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R (R Z6713 u7 7) u71 71),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,Z1657,(R u114 Z2784 114),(R Z4019 u8 8)⟩,⟨⟨(R u74 Z698 74),Z7004,(R u74 Z698 74),(R u74 Z698 74)⟩,(R u37 Z1972 37),(R u121 (R u91 Z3041 91) 121),Z4664⟩,⟨⟨(R u91 Z980 91),(R (R Z7165 u7 7) u71 71),(R u91 Z980 91),(R u91 Z980 91)⟩,Z2335,Z3268,Z5005⟩,⟨⟨(R u91 Z1391 91),(R Z7807 u104 104),(R u91 Z1391 91),(R u91 Z1391 91)⟩,(R (R Z2483 u104 104) u108 108),Z3595,Z5829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R (R Z6032 u7 7) u71 71),(R u1 Z8 1),(R u1 Z8 1)⟩,(R u94 Z1477 94),(R u114 (R u82 Z2587 82) 114),Z3691⟩,⟨⟨(R u74 Z498 74),Z6773,(R u74 Z498 74),(R u74 Z498 74)⟩,(R Z1788 u36 36),Z2858,Z4212⟩,⟨⟨Z747,(R (R Z7073 u7 7) u71 71),Z747,Z747⟩,(R u44 Z2129 44),(R u121 Z3142 121),(R Z4776 u8 8)⟩,⟨⟨(R Z1170 u21 21),Z7449,(R Z1170 u21 21),(R Z1170 u21 21)⟩,Z2382,Z3308,(R Z5307 u56 56)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R Z6137 u7 7) u71 71) u104 104),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u27 Z1560 27),(R u114 (R u84 Z2677 84) 114),Z3823⟩,⟨⟨Z560,Z6883,Z560,Z560⟩,(R u37 Z1879 37),(R u121 Z2933 121),(R Z4516 u36 36)⟩,⟨⟨Z796,(R (R Z7117 u7 7) u71 71),Z796,Z796⟩,(R Z2220 u108 108),Z3196,(R (R Z4855 u8 8) u56 56)⟩,⟨⟨Z1236,Z7483,Z1236,Z1236⟩,Z2432,Z3372,(R Z5702 u56 56)⟩⟩,⟨⟨⟨Z185,(R Z6320 u104 104),Z185,Z185⟩,Z1626,(R u101 (R u85 Z2736 85) 101),Z3881⟩,⟨⟨Z644,Z6941,Z644,Z644⟩,(R u101 Z1937 101),(R u121 (R u114 Z2974 114) 121),(R Z4580 u36 36)⟩,⟨⟨Z821,(R (R (R Z7147 u7 7) u71 71) u104 104),Z821,Z821⟩,(R u37 Z2291 37),Z3245,(R Z4888 u8 8)⟩,⟨⟨(R u91 Z1378 91),(R Z7745 u104 104),(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R u44 Z2448 44),Z3546,(R Z5771 u36 36)⟩⟩,⟨⟨⟨Z391,Z6726,Z391,Z391⟩,(R u37 (R u1 Z1678 1) 37),(R Z2803 u86 86),(R Z4032 u8 8)⟩,⟨⟨(R u74 Z704 74),(R Z7012 u104 104),(R u74 Z704 74),(R u74 Z704 74)⟩,(R (R (R Z2032 u36 36) u38 38) u56 56),Z3074,Z4704⟩,⟨⟨(R u84 (R u82 Z1026 82) 84),(R (R Z7170 u7 7) u71 71),(R u84 (R u82 Z1026 82) 84),(R u84 (R u82 Z1026 82) 84)⟩,(R Z2350 u38 38),Z3276,Z5021⟩,⟨⟨(R u27 Z1395 27),Z7837,(R u27 Z1395 27),(R u27 Z1395 27)⟩,(R Z2511 u50 50),Z3619,(R Z5849 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z6108 u7 7) u71 71),(R u1 Z16 1),(R u1 Z16 1)⟩,(R u94 Z1529 94),Z2626,Z3742⟩,⟨⟨(R (R u74 (R Z510 u66 66) 74) u90 90),Z6791,(R (R u74 (R Z510 u66 66) 74) u90 90),(R (R u74 (R Z510 u66 66) 74) u90 90)⟩,Z1814,Z2892,(R (R Z4332 u36 36) u86 86)⟩,⟨⟨Z757,(R (R Z7078 u7 7) u71 71),Z757,Z757⟩,Z2160,Z3155,(R (R (R Z4800 u8 8) u86 86) u90 90)⟩,⟨⟨Z1183,(R Z7462 u104 104),Z1183,Z1183⟩,Z2394,Z3312,(R (R Z5484 u56 56) u86 86)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z6146 u7 7) u71 71),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u27 Z1571 27),(R u114 (R u84 Z2686 84) 114),Z3841⟩,⟨⟨(R u44 Z585 44),(R (R Z6891 u7 7) u71 71),(R u44 Z585 44),(R u44 Z585 44)⟩,(R u101 Z1889 101),(R u121 Z2937 121),Z4536⟩,⟨⟨Z808,(R (R Z7132 u7 7) u71 71),Z808,Z808⟩,(R u44 Z2226 44),(R u94 Z3200 94),(R (R Z4861 u8 8) u36 36)⟩,⟨⟨(R u84 Z1246 84),Z7654,(R u84 Z1246 84),(R u84 Z1246 84)⟩,(R u44 Z2436 44),Z3378,(R Z5716 u36 36)⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z6548,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,Z1642,(R u101 (R u85 Z2745 85) 101),(R Z3980 u8 8)⟩,⟨⟨(R Z669 u69 69),Z6973,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u101 Z1941 101),(R u121 (R u114 Z2980 114) 121),Z4596⟩,⟨⟨Z826,(R (R (R Z7151 u7 7) u71 71) u104 104),Z826,Z826⟩,(R u101 Z2311 101),Z3258,(R (R Z4900 u8 8) u56 56)⟩,⟨⟨(R u91 Z1382 91),(R Z7775 u104 104),(R u91 Z1382 91),(R u91 Z1382 91)⟩,(R u44 Z2452 44),Z3566,(R Z5787 u36 36)⟩⟩,⟨⟨⟨(R (R Z402 u71 71) u104 104),(R (R Z6733 u7 7) u71 71),(R (R Z402 u71 71) u104 104),(R (R Z402 u71 71) u104 104)⟩,(R u101 (R u65 Z1704 65) 101),(R Z2829 u56 56),(R Z4040 u8 8)⟩,⟨⟨(R u74 Z708 74),Z7030,(R u74 Z708 74),(R u74 Z708 74)⟩,(R (R (R Z2036 u8 8) u36 36) u56 56),(R Z3101 u108 108),(R Z4720 u56 56)⟩,⟨⟨(R u84 (R u82 Z1030 82) 84),Z7353,(R u84 (R u82 Z1030 82) 84),(R u84 (R u82 Z1030 82) 84)⟩,(R Z2355 u38 38),Z3291,(R Z5032 u56 56)⟩,⟨(R u27 Z1401 27),(R u114 Z2570 114),Z3635,(R Z5869 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),(R (R Z6124 u7 7) u71 71),(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81)⟩,(R u94 (R (R Z1547 u86 86) u90 90) 94),Z2642,Z3749⟩,⟨⟨(R u27 Z531 27),Z6851,(R u27 Z531 27),(R u27 Z531 27)⟩,Z1848,(R Z2906 u104 104),Z4396⟩,⟨⟨Z773,(R (R Z7108 u7 7) u71 71),Z773,Z773⟩,(R Z2164 u108 108),Z3175,(R (R Z4810 u8 8) u86 86)⟩,⟨⟨Z1201,Z7474,Z1201,Z1201⟩,Z2406,Z3316,(R Z5506 u86 86)⟩⟩,⟨⟨⟨Z141,(R (R Z6156 u7 7) u71 71),Z141,Z141⟩,(R u91 Z1586 91),(R u84 Z2691 84),Z3866⟩,⟨⟨(R u74 Z603 74),(R (R Z6896 u7 7) u71 71),(R u74 Z603 74),(R u74 Z603 74)⟩,(R u101 Z1894 101),(R u121 Z2942 121),Z4552⟩,⟨⟨Z812,(R (R Z7136 u7 7) u71 71),Z812,Z812⟩,(R u44 Z2233 44),Z3211,(R (R Z4867 u8 8) u36 36)⟩,⟨⟨(R u57 (R u27 Z1267 27) 57),(R Z7663 u104 104),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,(R u44 Z2440 44),Z3456,Z5737⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),Z6584,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,(R u94 Z1646 94),(R (R (R Z2774 u38 38) u50 50) u56 56),(R Z4004 u8 8)⟩,⟨⟨Z675,Z6997,Z675,Z675⟩,(R u37 Z1960 37),(R u57 (R u27 Z3015 27) 57),Z4656⟩,⟨⟨Z936,(R (R Z7161 u7 7) u71 71),Z936,Z936⟩,(R u101 Z2320 101),Z3263,(R Z4917 u56 56)⟩,⟨⟨(R u91 Z1387 91),Z7789,(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2465,Z3589,Z5799⟩⟩,⟨⟨⟨Z406,(R (R (R Z6740 u7 7) u71 71) u104 104),Z406,Z406⟩,(R (R (R Z1735 u36 36) u38 38) u50 50),Z2841,Z4088⟩,⟨⟨Z712,(R (R Z7059 u7 7) u71 71),Z712,Z712⟩,(R u121 Z2100 121),(R u57 Z3106 57),(R (R Z4741 u8 8) u36 36)⟩,⟨⟨(R (R u85 (R (R Z1089 u69 69) u81 81) 85) u86 86),Z7383,(R (R u85 (R (R Z1089 u69 69) u81 81) 85) u86 86),(R (R u85 (R (R Z1089 u69 69) u81 81) 85) u86 86)⟩,Z2369,Z3298,Z5039⟩,⟨(R u91 Z1427 91),(R u114 Z2578 114),Z3642,(R (R Z5958 u7 7) u71 71)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z6029 u7 7) u71 71),(R u1 Z4 1),(R u1 Z4 1)⟩,(R (R Z1469 u21 21) u30 30),(R u114 (R u82 Z2583 82) 114),Z3665⟩,⟨⟨(R u65 Z450 65),(R (R Z6747 u7 7) u71 71),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1765,Z2855,(R Z4152 u36 36)⟩,⟨⟨Z724,(R (R Z7066 u7 7) u71 71),Z724,Z724⟩,Z2117,(R u121 Z3136 121),(R Z4761 u8 8)⟩,⟨⟨Z1111,Z7429,Z1111,Z1111⟩,Z2379,Z3304,(R Z5174 u56 56)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z6134 u7 7) u71 71),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u27 Z1554 27),(R (R (R Z2668 u36 36) u50 50) u56 56),Z3799⟩,⟨⟨(R u91 Z555 91),Z6871,(R u91 Z555 91),(R u91 Z555 91)⟩,(R Z1867 u104 104),(R u57 Z2929 57),Z4472⟩,⟨⟨Z780,(R (R Z7114 u7 7) u71 71),Z780,Z780⟩,Z2214,(R u94 Z3188 94),(R (R Z4839 u8 8) u36 36)⟩,⟨⟨(R u84 Z1233 84),Z7480,(R u84 Z1233 84),(R u84 Z1233 84)⟩,Z2429,Z3352,(R Z5550 u36 36)⟩⟩,⟨⟨⟨(R u84 Z173 84),(R (R Z6166 u7 7) u71 71),(R u84 Z173 84),(R u84 Z173 84)⟩,(R u91 Z1597 91),(R u37 Z2712 37),Z3876⟩,⟨⟨Z640,Z6934,Z640,Z640⟩,(R u101 Z1901 101),(R u57 Z2952 57),(R (R Z4573 u36 36) u56 56)⟩,⟨⟨Z818,(R (R Z7143 u7 7) u71 71),Z818,Z818⟩,Z2276,Z3234,(R (R Z4885 u8 8) u56 56)⟩,⟨⟨(R (R Z1330 u10 10) u30 30),Z7739,(R (R Z1330 u10 10) u30 30),(R (R Z1330 u10 10) u30 30)⟩,Z2445,Z3538,(R (R Z5764 u36 36) u56 56)⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u69 69) u86 86),Z6722,(R (R (R Z296 u66 66) u69 69) u86 86),(R (R (R Z296 u66 66) u69 69) u86 86)⟩,(R u37 (R u1 Z1666 1) 37),(R u114 Z2790 114),(R Z4021 u8 8)⟩,⟨⟨Z701,Z7005,Z701,Z701⟩,(R u101 Z1995 101),(R u44 Z3066 44),Z4668⟩,⟨⟨(R u84 (R u82 Z1016 82) 84),(R (R Z7166 u7 7) u71 71),(R u84 (R u82 Z1016 82) 84),(R u84 (R u82 Z1016 82) 84)⟩,Z2339,Z3270,(R Z5013 u36 36)⟩,⟨⟨(R u91 Z1392 91),(R Z7810 u104 104),(R u91 Z1392 91),(R u91 Z1392 91)⟩,(R Z2485 u104 104),Z3596,(R Z5832 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z6064,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u94 (R u85 Z1481 85) 94),(R u114 Z2588 114),Z3692⟩,⟨⟨(R (R u74 (R Z506 u66 66) 74) u90 90),(R Z6785 u104 104),(R (R u74 (R Z506 u66 66) 74) u90 90),(R (R u74 (R Z506 u66 66) 74) u90 90)⟩,Z1811,Z2887,(R Z4216 u36 36)⟩,⟨⟨(R Z749 u7 7),(R (R (R Z7074 u7 7) u71 71) u104 104),(R Z749 u7 7),(R Z749 u7 7)⟩,Z2148,(R u121 Z3143 121),(R Z4777 u8 8)⟩,⟨⟨(R (R Z1174 u7 7) u21 21),Z7450,(R (R Z1174 u7 7) u21 21),(R (R Z1174 u7 7) u21 21)⟩,Z2388,Z3309,(R Z5461 u86 86)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z6138 u7 7) u71 71) u104 104),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u27 Z1564 27),(R u84 Z2680 84),Z3824⟩,⟨⟨Z565,(R (R Z6885 u7 7) u71 71),Z565,Z565⟩,(R u37 Z1880 37),(R u121 Z2934 121),Z4520⟩,⟨⟨(R Z803 u8 8),(R (R Z7128 u7 7) u71 71),(R Z803 u8 8),(R Z803 u8 8)⟩,(R Z2221 u108 108),(R u94 Z3197 94),(R Z4856 u8 8)⟩,⟨⟨Z1237,Z7484,Z1237,Z1237⟩,Z2433,Z3373,(R Z5710 u36 36)⟩⟩,⟨⟨⟨(R u84 Z186 84),Z6460,(R u84 Z186 84),(R u84 Z186 84)⟩,(R Z1628 u30 30),(R u101 Z2738 101),Z3882⟩,⟨⟨Z647,Z6942,Z647,Z647⟩,(R u101 Z1938 101),(R u121 Z2975 121),(R Z4584 u36 36)⟩,⟨⟨Z822,(R (R (R Z7148 u7 7) u71 71) u104 104),Z822,Z822⟩,(R u101 Z2304 101),Z3247,(R (R Z4894 u8 8) u56 56)⟩,⟨⟨(R u91 Z1379 91),Z7757,(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2449,Z3550,(R Z5772 u36 36)⟩⟩,⟨⟨⟨Z393,Z6728,Z393,Z393⟩,(R u101 (R u65 Z1692 65) 101),Z2806,(R (R Z4033 u8 8) u56 56)⟩,⟨⟨(R u94 Z705 94),(R Z7015 u104 104),(R u94 Z705 94),(R u94 Z705 94)⟩,(R (R (R Z2033 u8 8) u36 36) u38 38),Z3096,(R Z4711 u56 56)⟩,⟨⟨(R u84 (R u82 Z1027 82) 84),(R (R Z7171 u7 7) u71 71),(R u84 (R u82 Z1027 82) 84),(R u84 (R u82 Z1027 82) 84)⟩,(R Z2351 u38 38),Z3277,Z5022⟩,⟨⟨(R u27 Z1397 27),Z7846,(R u27 Z1397 27),(R u27 Z1397 27)⟩,(R u121 (R u114 Z2516 114) 121),Z3620,Z5850⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z6110 u7 7) u71 71),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u94 Z1530 94),Z2627,Z3743⟩,⟨⟨(R (R u74 (R Z511 u66 66) 74) u90 90),Z6819,(R (R u74 (R Z511 u66 66) 74) u90 90),(R (R u74 (R Z511 u66 66) 74) u90 90)⟩,Z1815,Z2894,(R Z4360 u86 86)⟩,⟨⟨Z760,(R (R Z7079 u7 7) u71 71),Z760,Z760⟩,(R u74 Z2161 74),Z3158,(R (R Z4802 u8 8) u86 86)⟩,⟨⟨(R u85 Z1187 85),(R Z7463 u104 104),(R u85 Z1187 85),(R u85 Z1187 85)⟩,Z2401,Z3313,(R (R Z5490 u56 56) u86 86)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z6148 u7 7) u71 71),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u27 Z1572 27),(R u114 Z2687 114),Z3854⟩,⟨⟨(R u74 Z592 74),(R (R Z6892 u7 7) u71 71),(R u74 Z592 74),(R u74 Z592 74)⟩,(R u101 Z1890 101),(R u121 Z2939 121),(R Z4540 u56 56)⟩,⟨⟨Z809,(R (R Z7133 u7 7) u71 71),Z809,Z809⟩,(R u44 Z2227 44),(R u94 Z3203 94),(R (R (R Z4864 u8 8) u36 36) u56 56)⟩,⟨⟨Z1247,Z7656,Z1247,Z1247⟩,Z2437,Z3380,(R Z5734 u56 56)⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z6564,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,(R u94 Z1643 94),(R u101 (R u85 Z2746 85) 101),(R Z3983 u8 8)⟩,⟨⟨(R Z670 u69 69),Z6976,(R Z670 u69 69),(R Z670 u69 69)⟩,(R Z1957 u104 104),(R u57 (R u27 Z3003 27) 57),Z4612⟩,⟨⟨Z827,(R (R Z7158 u7 7) u71 71),Z827,Z827⟩,(R u101 Z2313 101),Z3259,(R Z4901 u8 8)⟩,⟨⟨(R u91 Z1383 91),Z7782,(R u91 Z1383 91),(R u91 Z1383 91)⟩,(R u44 Z2453 44),Z3570,Z5789⟩⟩,⟨⟨⟨(R (R Z403 u71 71) u104 104),(R (R Z6736 u7 7) u71 71),(R (R Z403 u71 71) u104 104),(R (R Z403 u71 71) u104 104)⟩,Z1712,Z2834,(R Z4048 u8 8)⟩,⟨⟨(R u94 (R u74 Z709 74) 94),(R (R Z7053 u7 7) u71 71),(R u94 (R u74 Z709 74) 94),(R u94 (R u74 Z709 74) 94)⟩,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R Z3102 u108 108),Z4724⟩,⟨⟨(R u84 (R u82 Z1031 82) 84),Z7359,(R u84 (R u82 Z1031 82) 84),(R u84 (R u82 Z1031 82) 84)⟩,Z2356,Z3294,Z5033⟩,⟨(R u27 Z1404 27),(R u114 (R u82 Z2571 82) 114),Z3637,(R Z5870 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z6129 u7 7) u71 71),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u94 (R (R Z1548 u86 86) u90 90) 94),Z2644,Z3750⟩,⟨⟨(R u91 Z544 91),Z6853,(R u91 Z544 91),(R u91 Z544 91)⟩,Z1854,(R Z2908 u104 104),Z4412⟩,⟨⟨(R Z774 u71 71),(R (R Z7109 u7 7) u71 71),(R Z774 u71 71),(R Z774 u71 71)⟩,Z2170,Z3179,(R (R Z4812 u8 8) u86 86)⟩,⟨⟨Z1203,Z7475,Z1203,Z1203⟩,Z2414,Z3322,(R Z5507 u86 86)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R (R Z6158 u7 7) u71 71),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,(R u91 Z1590 91),(R u84 Z2692 84),Z3868⟩,⟨⟨(R u74 Z605 74),(R (R Z6897 u7 7) u71 71),(R u74 Z605 74),(R u74 Z605 74)⟩,(R u101 Z1895 101),(R u121 Z2943 121),(R Z4556 u36 36)⟩,⟨⟨Z813,(R (R (R Z7137 u7 7) u71 71) u104 104),Z813,Z813⟩,(R u44 Z2235 44),Z3219,(R (R Z4872 u8 8) u56 56)⟩,⟨⟨(R u57 (R u27 Z1270 27) 57),Z7673,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,(R u44 Z2441 44),Z3460,(R Z5747 u56 56)⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),Z6592,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,(R u94 Z1647 94),(R (R (R Z2776 u38 38) u50 50) u56 56),(R Z4008 u8 8)⟩,⟨⟨Z680,Z6998,Z680,Z680⟩,(R u37 Z1961 37),(R u121 (R u91 Z3029 91) 121),(R Z4657 u56 56)⟩,⟨⟨(R u27 Z954 27),(R (R Z7162 u7 7) u71 71),(R u27 Z954 27),(R u27 Z954 27)⟩,(R u101 Z2322 101),Z3264,(R (R Z4962 u56 56) u86 86)⟩,⟨⟨(R u91 Z1388 91),Z7790,(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2471,Z3591,(R Z5807 u56 56)⟩⟩,⟨⟨⟨(R u74 (R u65 Z434 65) 74),(R (R Z6742 u7 7) u71 71),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,(R (R Z1737 u38 38) u50 50),Z2842,Z4096⟩,⟨⟨(R u94 Z713 94),(R (R (R Z7060 u7 7) u71 71) u104 104),(R u94 Z713 94),(R u94 Z713 94)⟩,(R u121 Z2102 121),(R u57 Z3112 57),(R Z4744 u8 8)⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u86 86),Z7389,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u86 86),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u86 86)⟩,Z2372,Z3299,Z5040⟩,⟨(R u91 (R u84 Z1428 84) 91),(R u114 Z2579 114),Z3644,(R (R Z5960 u7 7) u71 71)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z6030 u7 7) u71 71),(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z1470 u30 30),(R u114 (R u82 Z2585 82) 114),Z3689⟩,⟨⟨(R u74 Z489 74),Z6764,(R u74 Z489 74),(R u74 Z489 74)⟩,(R Z1786 u36 36),Z2856,Z4164⟩,⟨⟨Z727,(R (R Z7070 u7 7) u71 71),Z727,Z727⟩,(R u44 Z2118 44),(R u121 Z3137 121),(R (R Z4764 u8 8) u56 56)⟩,⟨⟨Z1148,Z7447,Z1148,Z1148⟩,Z2380,Z3305,(R Z5187 u56 56)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z6135 u7 7) u71 71),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u27 Z1558 27),(R (R (R (R Z2670 u20 20) u36 36) u50 50) u56 56),Z3811⟩,⟨⟨(R u91 Z557 91),Z6872,(R u91 Z557 91),(R u91 Z557 91)⟩,(R (R Z1869 u104 104) u108 108),(R u121 Z2930 121),Z4488⟩,⟨⟨Z789,(R (R Z7115 u7 7) u71 71),Z789,Z789⟩,(R Z2217 u108 108),(R u94 Z3193 94),(R Z4842 u8 8)⟩,⟨⟨(R u84 Z1234 84),Z7481,(R u84 Z1234 84),(R u84 Z1234 84)⟩,Z2430,Z3353,(R (R Z5634 u56 56) u90 90)⟩⟩,⟨⟨⟨(R u84 Z175 84),(R (R Z6168 u7 7) u71 71),(R u84 Z175 84),(R u84 Z175 84)⟩,(R u91 Z1598 91),(R u101 Z2729 101),Z3879⟩,⟨⟨Z642,(R Z6938 u104 104),Z642,Z642⟩,(R u101 (R Z1904 u69 69) 101),(R u57 Z2953 57),(R (R Z4575 u36 36) u56 56)⟩,⟨⟨Z819,(R (R Z7144 u7 7) u71 71),Z819,Z819⟩,(R u37 Z2278 37),Z3236,(R Z4886 u8 8)⟩,⟨⟨(R u27 Z1363 27),Z7740,(R u27 Z1363 27),(R u27 Z1363 27)⟩,(R u44 Z2446 44),Z3539,(R Z5765 u36 36)⟩⟩,⟨⟨⟨(R (R (R Z298 u66 66) u69 69) u86 86),(R Z6723 u104 104),(R (R (R Z298 u66 66) u69 69) u86 86),(R (R (R Z298 u66 66) u69 69) u86 86)⟩,(R u37 (R u1 Z1672 1) 37),(R u114 Z2791 114),(R Z4023 u8 8)⟩,⟨⟨(R u74 Z702 74),(R Z7010 u104 104),(R u74 Z702 74),(R u74 Z702 74)⟩,(R u101 Z1996 101),(R u44 Z3069 44),Z4672⟩,⟨⟨(R u84 (R u82 Z1018 82) 84),(R (R Z7167 u7 7) u71 71),(R u84 (R u82 Z1018 82) 84),(R u84 (R u82 Z1018 82) 84)⟩,Z2341,Z3271,(R Z5014 u36 36)⟩,⟨⟨(R u91 Z1393 91),(R Z7811 u104 104),(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R (R Z2486 u104 104) u108 108),Z3613,(R Z5847 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z6068,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u94 (R u85 Z1482 85) 94),Z2594,Z3694⟩,⟨⟨(R u74 (R Z507 u66 66) 74),Z6787,(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,Z1812,Z2889,Z4228⟩,⟨⟨Z753,(R (R Z7076 u7 7) u71 71),Z753,Z753⟩,(R u74 Z2150 74),(R u121 Z3144 121),(R (R Z4780 u8 8) u56 56)⟩,⟨⟨(R u85 Z1176 85),Z7451,(R u85 Z1176 85),(R u85 Z1176 85)⟩,Z2389,Z3310,(R Z5462 u86 86)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z6139 u7 7) u71 71) u104 104),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u27 Z1565 27),(R u114 Z2684 114),Z3830⟩,⟨⟨(R u44 Z574 44),(R (R Z6886 u7 7) u71 71),(R u44 Z574 44),(R u44 Z574 44)⟩,(R u37 Z1885 37),(R u121 Z2935 121),Z4524⟩,⟨⟨Z805,(R (R (R Z7129 u7 7) u71 71) u104 104),Z805,Z805⟩,Z2222,Z3198,(R Z4857 u8 8)⟩,⟨⟨(R u84 Z1244 84),Z7486,(R u84 Z1244 84),(R u84 Z1244 84)⟩,Z2434,Z3375,(R Z5714 u36 36)⟩⟩,⟨⟨⟨(R u84 Z187 84),Z6472,(R u84 Z187 84),(R u84 Z187 84)⟩,(R Z1629 u30 30),(R u101 Z2740 101),Z3886⟩,⟨⟨(R Z666 u69 69),Z6944,(R Z666 u69 69),(R Z666 u69 69)⟩,(R u101 Z1939 101),(R u121 (R u114 Z2977 114) 121),(R Z4588 u36 36)⟩,⟨⟨Z823,(R (R (R Z7149 u7 7) u71 71) u104 104),Z823,Z823⟩,(R u101 Z2307 101),Z3251,(R (R Z4898 u8 8) u56 56)⟩,⟨⟨(R u91 Z1380 91),Z7762,(R u91 Z1380 91),(R u91 Z1380 91)⟩,Z2450,Z3563,(R (R Z5779 u36 36) u56 56)⟩⟩,⟨⟨⟨Z396,Z6729,Z396,Z396⟩,(R u101 (R u65 Z1698 65) 101),Z2824,(R (R Z4035 u8 8) u56 56)⟩,⟨⟨Z706,Z7022,Z706,Z706⟩,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R Z3099 u108 108),(R Z4712 u56 56)⟩,⟨⟨(R u84 (R u82 Z1028 82) 84),(R (R Z7172 u7 7) u71 71),(R u84 (R u82 Z1028 82) 84),(R u84 (R u82 Z1028 82) 84)⟩,(R Z2353 u38 38),Z3280,Z5026⟩,⟨(R u27 Z1398 27),(R u121 (R u114 Z2519 114) 121),Z3632,Z5851⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z6112 u7 7) u71 71),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u94 Z1536 94),Z2632,Z3745⟩,⟨⟨(R u27 Z518 27),Z6839,(R u27 Z518 27),(R u27 Z518 27)⟩,Z1817,Z2898,Z4380⟩,⟨⟨(R Z771 u71 71),(R (R Z7080 u7 7) u71 71),(R Z771 u71 71),(R Z771 u71 71)⟩,(R u74 Z2162 74),Z3166,(R (R Z4806 u8 8) u86 86)⟩,⟨⟨(R u85 Z1189 85),(R Z7466 u104 104),(R u85 Z1189 85),(R u85 Z1189 85)⟩,Z2403,Z3314,(R (R Z5503 u56 56) u86 86)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z6150 u7 7) u71 71),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u91 Z1580 91),(R u114 (R u84 Z2688 84) 114),Z3860⟩,⟨⟨(R u74 Z593 74),(R (R (R Z6893 u7 7) u71 71) u104 104),(R u74 Z593 74),(R u74 Z593 74)⟩,(R u101 Z1891 101),(R u121 Z2940 121),Z4544⟩,⟨⟨Z810,(R (R Z7134 u7 7) u71 71),Z810,Z810⟩,(R u44 Z2229 44),(R u94 Z3204 94),(R (R Z4865 u8 8) u36 36)⟩,⟨⟨(R Z1251 u86 86),(R Z7661 u104 104),(R Z1251 u86 86),(R Z1251 u86 86)⟩,Z2438,Z3441,Z5735⟩⟩,⟨⟨⟨Z247,(R Z6572 u104 104),Z247,Z247⟩,(R u94 Z1644 94),Z2753,(R Z3984 u8 8)⟩,⟨⟨Z671,Z6992,Z671,Z671⟩,Z1958,(R u57 (R u27 Z3012 27) 57),(R Z4636 u56 56)⟩,⟨⟨Z828,(R (R Z7159 u7 7) u71 71),Z828,Z828⟩,(R u101 Z2316 101),Z3260,(R Z4902 u8 8)⟩,⟨⟨(R u91 Z1384 91),Z7786,(R u91 Z1384 91),(R u91 Z1384 91)⟩,Z2455,Z3574,(R Z5792 u56 56)⟩⟩,⟨⟨⟨(R (R Z404 u71 71) u104 104),(R (R Z6738 u7 7) u71 71),(R (R Z404 u71 71) u104 104),(R (R Z404 u71 71) u104 104)⟩,(R (R (R Z1733 u36 36) u38 38) u50 50),Z2837,Z4080⟩,⟨⟨(R u74 Z710 74),(R (R Z7056 u7 7) u71 71),(R u74 Z710 74),(R u74 Z710 74)⟩,(R u121 Z2093 121),(R Z3103 u108 108),Z4728⟩,⟨⟨(R u84 Z1034 84),Z7360,(R u84 Z1034 84),(R u84 Z1034 84)⟩,Z2358,Z3295,Z5037⟩,⟨(R u91 (R u84 Z1425 84) 91),(R u114 (R u82 Z2574 82) 114),Z3639,(R Z5871 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z6130 u7 7) u71 71),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u94 (R Z1550 u86 86) 94),Z2645,Z3756⟩,⟨⟨(R u91 Z548 91),Z6854,(R u91 Z548 91),(R u91 Z548 91)⟩,Z1860,(R Z2909 u104 104),Z4416⟩,⟨⟨(R Z775 u71 71),(R (R (R Z7110 u7 7) u71 71) u104 104),(R Z775 u71 71),(R Z775 u71 71)⟩,(R u44 Z2172 44),(R Z3180 u30 30),(R (R Z4822 u8 8) u56 56)⟩,⟨⟨(R (R (R Z1224 u8 8) u20 20) u56 56),Z7476,(R (R (R Z1224 u8 8) u20 20) u56 56),(R (R (R Z1224 u8 8) u20 20) u56 56)⟩,Z2418,Z3326,(R Z5508 u86 86)⟩⟩,⟨⟨⟨(R (R (R Z164 u8 8) u20 20) u36 36),(R (R Z6160 u7 7) u71 71),(R (R (R Z164 u8 8) u20 20) u36 36),(R (R (R Z164 u8 8) u20 20) u36 36)⟩,(R u91 Z1591 91),(R u84 Z2693 84),Z3873⟩,⟨⟨(R Z616 u108 108),(R (R Z6898 u7 7) u71 71),(R Z616 u108 108),(R Z616 u108 108)⟩,(R u101 Z1896 101),(R u121 Z2944 121),(R Z4560 u36 36)⟩,⟨⟨Z815,(R (R Z7139 u7 7) u71 71),Z815,Z815⟩,(R u44 Z2236 44),Z3220,(R Z4876 u8 8)⟩,⟨⟨(R u121 (R u91 Z1293 91) 121),Z7674,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,(R u44 Z2442 44),Z3463,(R Z5748 u56 56)⟩⟩,⟨⟨⟨(R Z272 u38 38),(R Z6614 u104 104),(R Z272 u38 38),(R Z272 u38 38)⟩,(R u94 Z1648 94),(R (R Z2777 u38 38) u56 56),(R (R Z4012 u8 8) u36 36)⟩,⟨⟨Z686,(R Z7001 u104 104),Z686,Z686⟩,(R u37 Z1969 37),(R u121 (R u91 Z3038 91) 121),(R Z4659 u56 56)⟩,⟨⟨(R u91 (R u84 Z967 84) 91),(R (R Z7163 u7 7) u71 71),(R u91 (R u84 Z967 84) 91),(R u91 (R u84 Z967 84) 91)⟩,Z2325,Z3265,Z4972⟩,⟨⟨(R u91 Z1389 91),(R Z7803 u104 104),(R u91 Z1389 91),(R u91 Z1389 91)⟩,Z2477,Z3593,(R Z5819 u56 56)⟩⟩,⟨⟨⟨(R u74 (R u65 Z437 65) 74),(R (R Z6743 u7 7) u71 71),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,(R u114 Z1750 114),Z2850,(R Z4108 u56 56)⟩,⟨⟨(R u94 (R u74 Z714 74) 94),(R (R Z7062 u7 7) u71 71),(R u94 (R u74 Z714 74) 94),(R u94 (R u74 Z714 74) 94)⟩,(R u121 Z2106 121),(R u57 Z3117 57),(R (R Z4747 u8 8) u56 56)⟩,⟨⟨(R (R u85 (R Z1092 u69 69) 85) u86 86),Z7392,(R (R u85 (R Z1092 u69 69) 85) u86 86),(R (R u85 (R Z1092 u69 69) 85) u86 86)⟩,Z2376,Z3300,Z5041⟩,⟨(R u91 (R u84 Z1429 84) 91),(R u114 (R u82 Z2580 82) 114),Z3645,Z5972⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z6031 u7 7) u71 71),(R u1 Z7 1),(R u1 Z7 1)⟩,(R u94 (R u85 Z1475 85) 94),(R u114 (R u82 Z2586 82) 114),Z3690⟩,⟨⟨(R u74 Z492 74),(R Z6771 u104 104),(R u74 Z492 74),(R u74 Z492 74)⟩,(R Z1787 u36 36),Z2857,Z4180⟩,⟨⟨Z728,(R (R Z7072 u7 7) u71 71),Z728,Z728⟩,(R u44 Z2128 44),(R u121 Z3138 121),(R Z4767 u8 8)⟩,⟨⟨(R (R Z1169 u7 7) u21 21),Z7448,(R (R Z1169 u7 7) u21 21),(R (R Z1169 u7 7) u21 21)⟩,Z2381,Z3307,(R Z5294 u56 56)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z6136 u7 7) u71 71),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u27 Z1559 27),(R (R (R (R Z2673 u20 20) u36 36) u50 50) u56 56),Z3816⟩,⟨⟨(R u91 Z558 91),Z6876,(R u91 Z558 91),(R u91 Z558 91)⟩,(R (R Z1870 u104 104) u108 108),(R u121 Z2931 121),Z4504⟩,⟨⟨Z793,(R (R Z7116 u7 7) u71 71),Z793,Z793⟩,(R Z2219 u108 108),(R u94 Z3194 94),(R (R Z4849 u8 8) u36 36)⟩,⟨⟨Z1235,Z7482,Z1235,Z1235⟩,Z2431,Z3359,(R Z5689 u56 56)⟩⟩,⟨⟨⟨(R u84 Z184 84),Z6256,(R u84 Z184 84),(R u84 Z184 84)⟩,Z1606,(R u101 Z2734 101),Z3880⟩,⟨⟨Z643,Z6940,Z643,Z643⟩,(R u101 Z1936 101),(R u121 Z2973 121),(R (R Z4576 u36 36) u56 56)⟩,⟨⟨Z820,(R (R (R Z7146 u7 7) u71 71) u104 104),Z820,Z820⟩,(R u37 Z2285 37),Z3239,(R Z4887 u8 8)⟩,⟨⟨(R u27 Z1377 27),(R Z7743 u104 104),(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R u44 Z2447 44),Z3540,(R (R Z5770 u36 36) u56 56)⟩⟩,⟨⟨⟨Z390,Z6725,Z390,Z390⟩,(R u37 (R u1 Z1677 1) 37),(R u114 Z2796 114),(R Z4024 u8 8)⟩,⟨⟨(R u94 (R u74 Z703 74) 94),(R Z7011 u104 104),(R u94 (R u74 Z703 74) 94),(R u94 (R u74 Z703 74) 94)⟩,(R u101 Z1998 101),(R u44 Z3072 44),Z4700⟩,⟨⟨(R u84 (R u82 Z1019 82) 84),(R (R Z7168 u7 7) u71 71),(R u84 (R u82 Z1019 82) 84),(R u84 (R u82 Z1019 82) 84)⟩,Z2345,Z3274,(R Z5018 u36 36)⟩,⟨⟨Z1394,Z7836,Z1394,Z1394⟩,(R (R Z2487 u104 104) u108 108),Z3615,(R Z5848 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z6072 u104 104),(R u1 Z11 1),(R u1 Z11 1)⟩,(R u94 Z1483 94),Z2600,Z3696⟩,⟨⟨(R (R u74 (R Z509 u66 66) 74) u90 90),Z6788,(R (R u74 (R Z509 u66 66) 74) u90 90),(R (R u74 (R Z509 u66 66) 74) u90 90)⟩,Z1813,Z2890,Z4244⟩,⟨⟨Z754,(R (R Z7077 u7 7) u71 71),Z754,Z754⟩,(R u74 Z2152 74),(R u121 Z3150 121),(R Z4783 u8 8)⟩,⟨⟨(R u85 Z1178 85),Z7459,(R u85 Z1178 85),(R u85 Z1178 85)⟩,Z2392,Z3311,(R Z5463 u86 86)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z6140 u7 7) u71 71) u104 104),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u27 Z1566 27),(R u114 Z2685 114),Z3835⟩,⟨⟨(R u44 Z583 44),(R (R Z6889 u7 7) u71 71),(R u44 Z583 44),(R u44 Z583 44)⟩,(R (R u37 Z1888 37) u38 38),(R u121 Z2936 121),Z4528⟩,⟨⟨Z807,(R (R Z7131 u7 7) u71 71),Z807,Z807⟩,(R u44 Z2224 44),(R u94 Z3199 94),(R Z4858 u8 8)⟩,⟨⟨(R u84 Z1245 84),Z7643,(R u84 Z1245 84),(R u84 Z1245 84)⟩,Z2435,Z3376,(R Z5715 u36 36)⟩⟩,⟨⟨⟨(R Z189 u66 66),Z6536,(R Z189 u66 66),(R Z189 u66 66)⟩,(R u94 Z1635 94),(R u101 (R u85 Z2742 85) 101),(R Z3976 u8 8)⟩,⟨⟨(R Z668 u69 69),Z6972,(R Z668 u69 69),(R Z668 u69 69)⟩,(R u101 Z1940 101),(R u121 Z2978 121),Z4592⟩,⟨⟨Z824,(R (R (R Z7150 u7 7) u71 71) u104 104),Z824,Z824⟩,(R u101 Z2310 101),Z3257,(R (R Z4899 u8 8) u56 56)⟩,⟨⟨(R u91 Z1381 91),Z7767,(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2451,Z3564,(R (R Z5783 u36 36) u56 56)⟩⟩,⟨⟨⟨(R (R Z401 u71 71) u104 104),(R (R Z6732 u7 7) u71 71),(R (R Z401 u71 71) u104 104),(R (R Z401 u71 71) u104 104)⟩,(R u101 (R u65 Z1703 65) 101),(R Z2827 u56 56),(R (R Z4036 u8 8) u56 56)⟩,⟨⟨(R u94 Z707 94),Z7025,(R u94 Z707 94),(R u94 Z707 94)⟩,(R (R (R Z2035 u8 8) u38 38) u56 56),Z3100,(R Z4716 u56 56)⟩,⟨⟨(R u84 (R u82 Z1029 82) 84),Z7334,(R u84 (R u82 Z1029 82) 84),(R u84 (R u82 Z1029 82) 84)⟩,(R Z2354 u38 38),Z3283,Z5029⟩,⟨(R u27 Z1400 27),(R u114 Z2568 114),Z3633,Z5852⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z6122 u7 7) u71 71),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u94 Z1542 94),Z2639,Z3746⟩,⟨⟨(R u27 Z522 27),Z6850,(R u27 Z522 27),(R u27 Z522 27)⟩,Z1847,Z2900,(R Z4384 u36 36)⟩,⟨⟨(R Z772 u71 71),(R (R Z7081 u7 7) u71 71),(R Z772 u71 71),(R Z772 u71 71)⟩,(R u74 Z2163 74),Z3172,(R (R (R Z4809 u8 8) u56 56) u86 86)⟩,⟨⟨(R Z1199 u71 71),(R Z7467 u104 104),(R Z1199 u71 71),(R Z1199 u71 71)⟩,Z2404,Z3315,(R (R Z5504 u56 56) u86 86)⟩⟩,⟨⟨⟨(R Z139 u71 71),(R (R Z6152 u7 7) u71 71),(R Z139 u71 71),(R Z139 u71 71)⟩,(R u91 Z1584 91),Z2690,Z3861⟩,⟨⟨(R u74 Z602 74),(R (R Z6895 u7 7) u71 71),(R u74 Z602 74),(R u74 Z602 74)⟩,(R u101 Z1892 101),(R u121 Z2941 121),Z4548⟩,⟨⟨Z811,(R (R Z7135 u7 7) u71 71),Z811,Z811⟩,(R u44 Z2230 44),Z3205,(R (R Z4866 u8 8) u36 36)⟩,⟨⟨(R u57 (R u27 Z1258 27) 57),(R Z7662 u104 104),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,Z2439,Z3443,Z5736⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),Z6580,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,(R u94 Z1645 94),Z2762,(R Z3996 u8 8)⟩,⟨⟨Z673,Z6996,Z673,Z673⟩,(R u37 Z1959 37),(R u57 (R u27 Z3014 27) 57),Z4640⟩,⟨⟨Z829,(R (R Z7160 u7 7) u71 71),Z829,Z829⟩,(R u101 Z2317 101),Z3262,(R Z4903 u8 8)⟩,⟨⟨(R u91 Z1385 91),Z7788,(R u91 Z1385 91),(R u91 Z1385 91)⟩,Z2464,Z3575,Z5793⟩⟩,⟨⟨⟨(R Z405 u104 104),(R (R Z6739 u7 7) u71 71),(R Z405 u104 104),(R Z405 u104 104)⟩,(R (R Z1734 u36 36) u38 38),Z2840,(R Z4084 u36 36)⟩,⟨⟨(R u94 Z711 94),(R (R Z7058 u7 7) u71 71),(R u94 Z711 94),(R u94 Z711 94)⟩,(R u121 Z2096 121),Z3105,Z4732⟩,⟨⟨(R u84 Z1040 84),(R Z7372 u104 104),(R u84 Z1040 84),(R u84 Z1040 84)⟩,Z2367,Z3297,(R Z5038 u56 56)⟩,⟨(R u91 Z1426 91),(R u114 (R u82 Z2577 82) 114),Z3641,Z5956⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R Z6131 u7 7) u71 71),(R u1 Z42 1),(R u1 Z42 1)⟩,(R u94 (R (R Z1551 u86 86) u90 90) 94),Z2646,Z3763⟩,⟨⟨(R u91 Z550 91),Z6855,(R u91 Z550 91),(R u91 Z550 91)⟩,(R (R Z1865 u104 104) u108 108),(R Z2910 u104 104),(R Z4428 u90 90)⟩,⟨⟨(R Z776 u71 71),(R (R Z7112 u7 7) u71 71),(R Z776 u71 71),(R Z776 u71 71)⟩,(R u44 Z2175 44),(R Z3181 u30 30),(R (R (R Z4828 u8 8) u36 36) u90 90)⟩,⟨⟨(R (R (R Z1227 u8 8) u20 20) u56 56),Z7477,(R (R (R Z1227 u8 8) u20 20) u56 56),(R (R (R Z1227 u8 8) u20 20) u56 56)⟩,Z2420,Z3339,Z5529⟩⟩,⟨⟨⟨(R (R (R Z166 u8 8) u20 20) u36 36),(R (R Z6162 u7 7) u71 71),(R (R (R Z166 u8 8) u20 20) u36 36),(R (R (R Z166 u8 8) u20 20) u36 36)⟩,(R u91 Z1592 91),Z2700,Z3874⟩,⟨⟨Z618,(R (R Z6899 u7 7) u71 71),Z618,Z618⟩,(R u101 Z1898 101),(R u121 Z2945 121),(R Z4564 u36 36)⟩,⟨⟨Z816,(R (R Z7140 u7 7) u71 71),Z816,Z816⟩,(R u44 Z2239 44),Z3232,(R (R Z4879 u8 8) u56 56)⟩,⟨⟨(R u121 (R u91 Z1296 91) 121),Z7680,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,Z2443,Z3465,(R Z5749 u56 56)⟩⟩,⟨⟨⟨(R (R (R Z294 u66 66) u69 69) u86 86),(R Z6616 u104 104),(R (R (R Z294 u66 66) u69 69) u86 86),(R (R (R Z294 u66 66) u69 69) u86 86)⟩,Z1651,(R (R (R Z2779 u38 38) u50 50) u56 56),(R Z4015 u8 8)⟩,⟨⟨(R (R Z694 u10 10) u30 30),Z7003,(R (R Z694 u10 10) u30 30),(R (R Z694 u10 10) u30 30)⟩,(R u37 Z1970 37),(R u121 (R u91 Z3040 91) 121),(R Z4660 u56 56)⟩,⟨⟨(R u91 (R u84 Z971 84) 91),(R (R Z7164 u7 7) u71 71),(R u91 (R u84 Z971 84) 91),(R u91 (R u84 Z971 84) 91)⟩,Z2329,Z3267,Z4995⟩,⟨⟨(R u91 Z1390 91),(R Z7804 u104 104),(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R (R Z2482 u104 104) u108 108),Z3594,Z5820⟩⟩,⟨⟨⟨(R u74 (R u65 Z441 65) 74),(R (R Z6745 u7 7) u71 71),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,(R u114 Z1752 114),Z2853,Z4112⟩,⟨⟨(R u74 Z715 74),(R (R Z7064 u7 7) u71 71),(R u74 Z715 74),(R u74 Z715 74)⟩,(R u121 Z2109 121),(R u57 Z3118 57),(R Z4751 u8 8)⟩,⟨⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u86 86),(R Z7426 u104 104),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u86 86),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u86 86)⟩,Z2377,Z3301,(R Z5069 u56 56)⟩,⟨(R u91 Z1430 91),(R u114 Z2581 114),Z3661,Z5992⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18318 ok18318)

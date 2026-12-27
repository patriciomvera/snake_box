import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s40019 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 14020102025498824769596) (lf 57349) (lf 57349)) (node (lf 123705863905425) (lf 878300894926897196) (lf 123705863905425) (lf 123705863905425)) (node (lf 68723839311917) (lf 900825490133614636) (lf 68723839311917) (lf 68723839311917)) (node (lf 139103322218653) (lf 1044912086343876620) (lf 139103322218653) (lf 139103322218653))) (node (node (lf 918820095555379332) (lf 1157564759124213952) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1384489) (lf 837755302262030364) (lf 1384489) (lf 1384489)) (node (lf 96718788228421268288176160) (lf 8265105231896812109908) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 15504023779) (lf 7231862351899992031258) (lf 15504023779) (lf 15504023779))) (node (node (lf 7895918115861830975622) (lf 3424567) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16040468655) (lf 1144030863249358932) (lf 16040468655) (lf 16040468655)) (node (lf 647235) (lf 10738393120) (lf 647235) (lf 647235)) (node (lf 136904835899561) (lf 140748226822176) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 52229017165851) (lf 3441009) (lf 52229017165851) (lf 52229017165851)) (node (lf 1515687) (lf 7896071240443822080028) (lf 1515687) (lf 1515687)) (node (lf 6376054867) (lf 16577708126) (lf 6376054867) (lf 6376054867)) (node (lf 1859795) (lf 891820483728162884) (lf 1859795) (lf 1859795)))) (node (node (node (lf 1335431) (lf 69826438225983) (lf 1335431) (lf 1335431)) (node (lf 1368227) (lf 109964250529850) (lf 1368227) (lf 1368227)) (node (lf 139100906021045) (lf 1008916279371497518) (lf 139100906021045) (lf 139100906021045)) (node (lf 105785658228184424664186958) (lf 7231817309306648477710) (lf 105785658228184424664186958) (lf 105785658228184424664186958))) (node (node (lf 927837191354310790) (lf 3195149) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 128105521225897) (lf 1116979578671136798) (lf 128105521225897) (lf 128105521225897)) (node (lf 141300197695665) (lf 891811141905858572) (lf 141300197695665) (lf 141300197695665)) (node (lf 134705812644005) (lf 8191237158922709663770) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 85232590957988797898440714) (lf 3178821) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 3288719405) (lf 7822194189957278826520) (lf 3288719405) (lf 3288719405)) (node (lf 1053962173398220994) (lf 1112510066051481648) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 2056427) (lf 11006509092) (lf 2056427) (lf 2056427))) (node (node (lf 88521357615247) (lf 3219847) (lf 88521357615247) (lf 88521357615247)) (node (lf 3825639449) (lf 9150593952646429409308) (lf 3825639449) (lf 3825639449)) (node (lf 8120885333) (lf 8117206980551277395980) (lf 8120885333) (lf 8120885333)) (node (lf 16712114389) (lf 130855037943876) (lf 16712114389) (lf 16712114389)))) (node (node (node (lf 1351813) (lf 70927023841401) (lf 1351813) (lf 1351813)) (node (lf 95119098552483) (lf 117661167542358) (lf 95119098552483) (lf 95119098552483)) (node (lf 9298023808193998979228) (lf 8265006138411358617658) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 53332690051153) (lf 96766553096206) (lf 53332690051153) (lf 53332690051153))) (node (node (lf 14161240211) (lf 3375389) (lf 14161240211) (lf 14161240211)) (node (lf 128655344107682) (lf 954857688666898476) (lf 128655344107682) (lf 128655344107682)) (node (lf 1459221260487139394) (lf 1152998479011700748) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 108203214755541699262988326) (lf 127553684439066) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 51129237069837) (lf 3244369) (lf 51129237069837) (lf 51129237069837)) (node (lf 106114751766673) (lf 8412724187497681911832) (lf 106114751766673) (lf 106114751766673)) (node (lf 14966972615) (lf 1112497972765573188) (lf 14966972615) (lf 14966972615)) (node (lf 1144045712696983726) (lf 107763951239216) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 8191210140627843104910) (lf 117660831580246) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12416524441) (lf 8264916056523206393896) (lf 12416524441) (lf 12416524441)) (node (lf 6241869851) (lf 7231844329804901122060) (lf 6241869851) (lf 6241869851)) (node (lf 2023639) (lf 14764703824) (lf 2023639) (lf 2023639)))) (node (node (node (lf 145137145528324) (lf 8658034753) (lf 145137145528324) (lf 145137145528324)) (node (lf 8412526040113556504708) (lf 1035953271707844708) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 17114325179) (lf 9150593972437638709312) (lf 17114325179) (lf 17114325179)) (node (lf 6510223393) (lf 9530114062) (lf 6510223393) (lf 6510223393))) (node (node (lf 954862087250788484) (lf 3424553) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 97318390243469) (lf 1144016569598197818) (lf 97318390243469) (lf 97318390243469)) (node (lf 98531217821735768159698950) (lf 98416626106394) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66527500755045) (lf 8117450185926272122912) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 121506572230797) (lf 3318163) (lf 121506572230797) (lf 121506572230797)) (node (lf 1482805) (lf 900814493943431196) (lf 1482805) (lf 1482805)) (node (lf 6241820755) (lf 135804584968272) (lf 6241820755) (lf 6241820755)) (node (lf 1657395038999347248) (lf 140749300564016) (lf 1657395038999347248) (lf 1657395038999347248))) (node (node (lf 88521357631633) (lf 1008913529384468508) (lf 88521357631633) (lf 88521357631633)) (node (lf 9224227824150620029082) (lf 9150548923247225389096) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 68725987057693) (lf 7231970430594467725324) (lf 68725987057693) (lf 68725987057693)) (node (lf 16980599019) (lf 130856648556636) (lf 16980599019) (lf 16980599019))))) (node (node (node (node (lf 90119) (lf 141304224719069) (lf 90119) (lf 90119)) (node (lf 8264866511433774596240) (lf 1135014320024813612) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 68723570810909) (lf 9371810775139363586092) (lf 68723570810909) (lf 68723570810909)) (node (lf 9298167940976811344076) (lf 8560280119092047478796) (lf 9298167940976811344076) (lf 9298167940976811344076))) (node (node (lf 9961448981879698046982) (lf 3195139) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 57727649128485) (lf 963856091828633628) (lf 57727649128485) (lf 57727649128485)) (node (lf 106115691421857) (lf 9298276029010826690656) (lf 106115691421857) (lf 106115691421857)) (node (lf 8634112179769926238370) (lf 8781388854094412939290) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 270361) (lf 3359035) (lf 270361) (lf 270361)) (node (lf 131404458762415) (lf 1135030261064368224) (lf 131404458762415) (lf 131404458762415)) (node (lf 876635) (lf 90165322604580) (lf 876635) (lf 876635)) (node (lf 1117020816129425576) (lf 96768029491236) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 52231030448159) (lf 3391859) (lf 52231030448159) (lf 52231030448159)) (node (lf 1466535) (lf 9298023790048298139676) (lf 1466535) (lf 1466535)) (node (lf 5839052823) (lf 16577790056) (lf 5839052823) (lf 5839052823)) (node (lf 8389599349) (lf 108864805060676) (lf 8389599349) (lf 8389599349)))) (node (node (node (lf 1597603) (lf 141304358985951) (lf 1597603) (lf 1597603)) (node (lf 55528088969251) (lf 1144021520219095098) (lf 55528088969251) (lf 55528088969251)) (node (lf 106115557138589) (lf 7084387492795500675124) (lf 106115557138589) (lf 106115557138589)) (node (lf 123710025162911) (lf 6936696425724523053070) (lf 123710025162911) (lf 123710025162911))) (node (node (lf 97317584773261) (lf 3326221) (lf 97317584773261) (lf 97317584773261)) (node (lf 1044936279962468516) (lf 783718703803252776) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 9445602264933595545776) (lf 990890333708189708) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1099005867797004452) (lf 891797393983979546) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 102815008776339) (lf 3293509) (lf 102815008776339) (lf 102815008776339)) (node (lf 3288703017) (lf 900818891721572376) (lf 3288703017) (lf 3288703017)) (node (lf 120960037978252) (lf 11812134960) (lf 120960037978252) (lf 120960037978252)) (node (lf 7449960495) (lf 8781641061171104284708) (lf 7449960495) (lf 7449960495))) (node (node (lf 122606352326807) (lf 3539325) (lf 122606352326807) (lf 122606352326807)) (node (lf 8120705081) (lf 7895981169550786134046) (lf 8120705081) (lf 8120705081)) (node (lf 8120885273) (lf 5903651734897633214476) (lf 8120885273) (lf 8120885273)) (node (lf 16980549813) (lf 1044943972181082182) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 122887) (lf 70927023808609) (lf 122887) (lf 122887)) (node (lf 125906229436579) (lf 136352865214584) (lf 125906229436579) (lf 125906229436579)) (node (lf 4362592287) (lf 8486457139288823463994) (lf 4362592287) (lf 4362592287)) (node (lf 8657838175) (lf 8117414147233648443406) (lf 8657838175) (lf 8657838175))) (node (node (lf 14295474323) (lf 3522847) (lf 14295474323) (lf 14295474323)) (node (lf 26941055082509) (lf 864786795630952494) (lf 26941055082509) (lf 26941055082509)) (node (lf 125908377215173) (lf 806241099852414990) (lf 125908377215173) (lf 125908377215173)) (node (lf 131407277777063) (lf 738678305187987488) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 51131384602653) (lf 3211609) (lf 51131384602653) (lf 51131384602653)) (node (lf 797232803100295312) (lf 9371657643955939688476) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14966972559) (lf 13154803780) (lf 14966972559) (lf 14966972559)) (node (lf 9372022478413690945710) (lf 108863462883376) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 18144022470681) (lf 139651064135806) (lf 18144022470681) (lf 18144022470681)) (node (lf 1531963) (lf 7822257249148155150376) (lf 1531963) (lf 1531963)) (node (lf 14967087323) (lf 8560009903114404757516) (lf 14967087323) (lf 14967087323)) (node (lf 136905641238713) (lf 14898937936) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 145138219417604) (lf 141304359002337) (lf 145138219417604) (lf 145138219417604)) (node (lf 6912548903) (lf 1117019164512288870) (lf 6912548903) (lf 6912548903)) (node (lf 9371810785588751483038) (lf 1008922878186094676) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 123710025212065) (lf 122055320911886) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 5838675991) (lf 3359023) (lf 5838675991) (lf 5838675991)) (node (lf 1433647) (lf 1135012668878323776) (lf 1433647) (lf 1433647)) (node (lf 127008023044231) (lf 1112516661644951578) (lf 127008023044231) (lf 127008023044231)) (node (lf 66527500754985) (lf 108862389141536) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 14832378013) (lf 3391845) (lf 14832378013) (lf 14832378013)) (node (lf 11363716797751741530148) (lf 9297933718055750565916) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 7852499029) (lf 974928) (lf 7852499029) (lf 7852499029)) (node (lf 1007715) (lf 107764756545596) (lf 1007715) (lf 1007715))) (node (node (lf 106113677910169) (lf 878307491057238046) (lf 106113677910169) (lf 106113677910169)) (node (lf 35738222026781) (lf 8486529186987256873000) (lf 35738222026781) (lf 35738222026781)) (node (lf 12839492374438441861148) (lf 103363488743436) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 17114816731) (lf 140752387571806) (lf 17114816731) (lf 17114816731))))) (node (node (node (node (lf 548883) (lf 1153060609606975708) (lf 548883) (lf 548883)) (node (lf 8265006124671490523280) (lf 878307492533633076) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 95509714816837451367415836) (lf 9371909854331165917228) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 9298154428528259072156) (lf 8560289126291302236172) (lf 9298154428528259072156) (lf 9298154428528259072156))) (node (node (lf 87420906365063) (lf 3383707) (lf 87420906365063) (lf 87420906365063)) (node (lf 7046897705) (lf 1116978479159509020) (lf 7046897705) (lf 7046897705)) (node (lf 141300197744801) (lf 806222408020246540) (lf 141300197744801) (lf 141300197744801)) (node (lf 64328208785445) (lf 8560081968405024210970) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 101165808427158) (lf 3309885) (lf 101165808427158) (lf 101165808427158)) (node (lf 12819226767) (lf 1117019161089736806) (lf 12819226767) (lf 12819226767)) (node (lf 1794253) (lf 11006271524) (lf 1794253) (lf 1794253)) (node (lf 1925227) (lf 7305793448880598712356) (lf 1925227) (lf 1925227))) (node (node (lf 52228882915343) (lf 3252619) (lf 52228882915343) (lf 52228882915343)) (node (lf 2023615) (lf 1035937875927810076) (lf 2023615) (lf 2023615)) (node (lf 118211661586583) (lf 15972810803) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389566565) (lf 13153992772) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 303109) (lf 140204578824415) (lf 303109) (lf 303109)) (node (lf 55528357437477) (lf 963877535526600768) (lf 55528357437477) (lf 55528357437477)) (node (lf 103915996946589) (lf 8265006135112823734324) (lf 103915996946589) (lf 103915996946589)) (node (lf 9371954918371161194702) (lf 7231862345302922264590) (lf 9371954918371161194702) (lf 9371954918371161194702))) (node (node (lf 96767761850508) (lf 3260687) (lf 96767761850508) (lf 96767761850508)) (node (lf 12550791341) (lf 1008898685172187176) (lf 12550791341) (lf 12550791341)) (node (lf 9445602263833815416992) (lf 9395658764) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1892455) (lf 999883785980477466) (lf 1892455) (lf 1892455))) (node (node (lf 981886983952629915) (lf 3227975) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 97318524526761) (lf 963880281621315608) (lf 97318524526761) (lf 97318524526761)) (node (lf 7449747535) (lf 1112510066856788028) (lf 7449747535) (lf 7449747535)) (node (lf 61030076833839) (lf 127554355527716) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 87421577519247) (lf 3473791) (lf 87421577519247) (lf 87421577519247)) (node (lf 94300641436780481642561560) (lf 963880282023968798) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 8120967193) (lf 7305604284502109274124) (lf 8120967193) (lf 8120967193)) (node (lf 9298276040562678857908) (lf 120959567364166) (lf 9298276040562678857908) (lf 9298276040562678857908)))) (node (node (node (lf 4764852231) (lf 70927023611969) (lf 4764852231) (lf 4764852231)) (node (lf 125905424130181) (lf 1008922877850550356) (lf 125905424130181) (lf 125905424130181)) (node (lf 4228243487) (lf 1008916280579457088) (lf 4228243487) (lf 4228243487)) (node (lf 70925010329633) (lf 8191237152325639897102) (lf 70925010329633) (lf 70925010329633))) (node (node (lf 12147957893) (lf 3277089) (lf 12147957893) (lf 12147957893)) (node (lf 1351112876781576204) (lf 864790094165835828) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 8412634141899923931268) (lf 999897533097164814) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 131407143297191) (lf 8117360113933724549152) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 10805813403) (lf 3195229) (lf 10805813403) (lf 10805813403)) (node (lf 434227) (lf 7822176177757792567324) (lf 434227) (lf 434227)) (node (lf 5839167571) (lf 108863664291910) (lf 5839167571) (lf 5839167571)) (node (lf 8657952849) (lf 8191345257408394657840) (lf 8657952849) (lf 8657952849))) (node (node (lf 53330676293663) (lf 954870333587488792) (lf 53330676293663) (lf 53330676293663)) (node (lf 94905178124558541550665754) (lf 1026930677478359080) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14967070931) (lf 8117306059743079727116) (lf 14967070931) (lf 14967070931)) (node (lf 1121531563521933496) (lf 1071984262045827152) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 1155085) (lf 141304358772929) (lf 1155085) (lf 1155085)) (node (lf 11342766215) (lf 1144050657881211000) (lf 11342766215) (lf 11342766215)) (node (lf 70922862567481) (lf 1117010368754810966) (lf 70922862567481) (lf 70922862567481)) (node (lf 123709958095008) (lf 140747018862606) (lf 123709958095008) (lf 123709958095008))) (node (node (lf 10671562903) (lf 3522863) (lf 10671562903) (lf 10671562903)) (node (lf 61027123585039) (lf 123158725263456) (lf 61027123585039) (lf 61027123585039)) (node (lf 8486466154191170060422) (lf 16577151002) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8121032745) (lf 10738073632) (lf 8121032745) (lf 8121032745))) (node (node (lf 12684861581) (lf 3408231) (lf 12684861581) (lf 12684861581)) (node (lf 12685058213) (lf 8264952078723155656732) (lf 12685058213) (lf 12685058213)) (node (lf 14832804051) (lf 140754065293392) (lf 14832804051) (lf 14832804051)) (node (lf 2007267) (lf 8781541995173441486908) (lf 2007267) (lf 2007267))) (node (node (lf 123708011454623) (lf 878307491728326696) (lf 123708011454623) (lf 123708011454623)) (node (lf 68723570860085) (lf 7084360466799689891884) (lf 68723570860085) (lf 68723570860085)) (node (lf 139103322218715) (lf 107761535320076) (lf 139103322218715) (lf 139103322218715)) (lf 2072701)))) (node (node (node (node (lf 1204357) (lf 1139548161054572732) (lf 1204357) (lf 1204357)) (node (lf 10699552943005363372067) (lf 1116999922052169780) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 106115557187741) (lf 9371954890327439704108) (lf 106115557187741) (lf 106115557187741)) (node (lf 69825498701911) (lf 140746884644876) (lf 69825498701911) (lf 69825498701911))) (node (node (lf 783713206245908614) (lf 3260681) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 128104984289447) (lf 783713206245113886) (lf 128104984289447) (lf 128104984289447)) (node (lf 106115557105825) (lf 1112492471449255948) (lf 106115557105825) (lf 106115557105825)) (node (lf 128108474425541) (lf 8560136011600552755226) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 50029725442067) (lf 3440961) (lf 50029725442067) (lf 50029725442067)) (node (lf 131404458745999) (lf 8264843990133075312664) (lf 131404458745999) (lf 131404458745999)) (node (lf 1925327) (lf 1112519960850972708) (lf 1925327) (lf 1925327)) (node (lf 16040943843) (lf 108862657576996) (lf 16040943843) (lf 16040943843))) (node (node (lf 86441664369572614550798358) (lf 3449251) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 9076653869361316282518) (lf 8265105201110486532124) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1108003719927611542) (lf 17181335680) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 7852564533) (lf 122058944790596) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 4630814725) (lf 9445881521099733975230) (lf 4630814725) (lf 4630814725)) (node (lf 88255274414894044227608610) (lf 1116999922857476160) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 7084401006900703232156) (lf 8265096207105371308084) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 9371954918370892693662) (lf 8781388847497343172622) (lf 9371954918370892693662) (lf 9371954918370892693662))) (node (node (lf 1269907) (lf 3391763) (lf 1269907) (lf 1269907)) (node (lf 15772115119) (lf 1134999474738790440) (lf 15772115119) (lf 15772115119)) (node (lf 1630403) (lf 1071933684510515212) (lf 1630403) (lf 1630403)) (node (lf 61029808365639) (lf 8191345245313766752282) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 18143888236557) (lf 3195211) (lf 18143888236557) (lf 18143888236557)) (node (lf 97318524493969) (lf 8265096191712208519192) (lf 97318524493969) (lf 97318524493969)) (node (lf 5302181903) (lf 12616958003) (lf 5302181903) (lf 5302181903)) (node (lf 140203773485231) (lf 7305757426680649449520) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 122608365592719) (lf 107214061830190) (lf 122608365592719) (lf 122608365592719)) (node (lf 16711622837) (lf 9150539910550412492830) (lf 16711622837) (lf 16711622837)) (node (lf 1549304248956256280) (lf 8559982881516640485388) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 974935) (lf 130855172161606) (lf 974935) (lf 974935)))) (node (node (node (lf 13355901063) (lf 8658067553) (lf 13355901063) (lf 13355901063)) (node (lf 6641602578041397330052) (lf 1026943873429831776) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12953575583) (lf 1144024269400817728) (lf 12953575583) (lf 12953575583)) (node (lf 70925010313297) (lf 9445615749340171108366) (lf 70925010313297) (lf 70925010313297))) (node (node (lf 14295670917) (lf 3227941) (lf 14295670917) (lf 14295670917)) (node (lf 12684992677) (lf 954865385248292922) (lf 12684992677) (lf 12684992677)) (node (lf 12027736550504854511682) (lf 16577052686) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 9076870068535266164902) (lf 8117414157129253093408) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10537361549) (lf 3162463) (lf 10537361549) (lf 10537361549)) (node (lf 1482931) (lf 9297915703657241051164) (lf 1482931) (lf 1482931)) (node (lf 14698602707) (lf 13289021510) (lf 14698602707) (lf 14698602707)) (node (lf 8657903665) (lf 122057602613296) (lf 8657903665) (lf 8657903665))) (node (node (lf 10625756950164884652056) (lf 878307490923020316) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 16845873339) (lf 8265096200508301541416) (lf 16845873339) (lf 16845873339)) (node (lf 16846119067) (lf 792710505600253964) (lf 16846119067) (lf 16846119067)) (node (lf 8389615675) (lf 122060555403356) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 9887652997285959254020) (lf 141303956119745) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 11745419399) (lf 756690508969213980) (lf 11745419399) (lf 11745419399)) (node (lf 70922862469153) (lf 1144037464077221984) (lf 70922862469153) (lf 70922862469153)) (node (lf 6913040483) (lf 8117288053041151606810) (lf 6913040483) (lf 6913040483))) (node (node (lf 14429642899) (lf 3391797) (lf 14429642899) (lf 14429642899)) (node (lf 11142328850567594819598) (lf 138551888052348) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 127556839325892) (lf 1044923081459916832) (lf 127556839325892) (lf 127556839325892)) (node (lf 136904835915977) (lf 120957017227296) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 8117414157133615939724) (lf 3441003) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 516153) (lf 8264979100320919928860) (lf 516153) (lf 516153)) (node (lf 16443482325) (lf 14764925020) (lf 16443482325) (lf 16443482325)) (node (lf 2023651) (lf 122058407919676) (lf 2023651) (lf 2023651))) (node (node (lf 106113677893777) (lf 1035935127954047016) (lf 106113677893777) (lf 106113677893777)) (node (lf 35738221977645) (lf 7084387488397454164012) (lf 35738221977645) (lf 35738221977645)) (node (lf 123709890928845) (lf 8560181039900245147660) (lf 123709890928845) (lf 123709890928845)) (lf 14020102025499227619420))))) (node (node (node (node (node (lf 90117) (lf 141304224768221) (lf 90117) (lf 90117)) (node (lf 123708011454617) (lf 878307491996762156) (lf 123708011454617) (lf 123708011454617)) (node (lf 68723839311901) (lf 8265006130714777223212) (lf 68723839311901) (lf 68723839311901)) (node (lf 139103053717709) (lf 9395896332) (lf 139103053717709) (lf 139103053717709))) (node (node (lf 918828891648401540) (lf 1157564758855778496) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 2751782949) (lf 864776900026302492) (lf 2751782949) (lf 2751782949)) (node (lf 96718788228421268019740704) (lf 9150548947436481200212) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 15772459235) (lf 738675006653104154) (lf 15772459235) (lf 15772459235))) (node (node (lf 1253401) (lf 3473719) (lf 1253401) (lf 1253401)) (node (lf 97318524477583) (lf 1008923973939626070) (lf 97318524477583) (lf 97318524477583)) (node (lf 745551) (lf 16577200160) (lf 745551) (lf 745551)) (node (lf 128108474212521) (lf 7305703376888051138596) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 18144022421519) (lf 3457393) (lf 18144022421519) (lf 18144022421519)) (node (lf 1515671) (lf 8265006121918684200988) (lf 1515671) (lf 1515671)) (node (lf 5839151175) (lf 15570108467) (lf 5839151175) (lf 5839151175)) (node (lf 1728691) (lf 8117459212916736180292) (lf 1728691) (lf 1728691)))) (node (node (node (lf 1597575) (lf 115457138711704186634747966) (lf 1597575) (lf 1597575)) (node (lf 1859747) (lf 954870335869190202) (lf 1859747) (lf 1859747)) (node (lf 139100906021037) (lf 1117002670428586030) (lf 139100906021037) (lf 139100906021037)) (node (lf 105784551419033653416149022) (lf 8117261024846317568014) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 88520417992845) (lf 3244301) (lf 88520417992845) (lf 88520417992845)) (node (lf 828759099802173604) (lf 1134993977180651550) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 141300197695649) (lf 1112497969007476748) (lf 141300197695649) (lf 141300197695649)) (node (lf 128108474179749) (lf 8560172040397571784730) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 85232590957989897410068490) (lf 3195205) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 35737416622121) (lf 8264916047727113371672) (lf 35737416622121) (lf 35737416622121)) (node (lf 14832738501) (lf 1112516663121346608) (lf 14832738501) (lf 14832738501)) (node (lf 1957999) (lf 1153011673150914596) (lf 1957999) (lf 1957999))) (node (node (lf 105014166282395) (lf 3375485) (lf 105014166282395) (lf 105014166282395)) (node (lf 8120639541) (lf 9371954881531346681884) (lf 8120639541) (lf 8120639541)) (node (lf 5839167513) (lf 78074720927756) (lf 5839167513) (lf 5839167513)) (node (lf 16712114357) (lf 140750642741316) (lf 16712114357) (lf 16712114357)))) (node (node (node (lf 1613957) (lf 8658083965) (lf 1613957) (lf 1613957)) (node (lf 99517145063587) (lf 123158725681248) (lf 99517145063587) (lf 99517145063587)) (node (lf 1564735) (lf 9150449853951027707962) (lf 1564735) (lf 1564735)) (node (lf 70925010329693) (lf 8781442890692871716878) (lf 70925010329693) (lf 70925010329693))) (node (node (lf 12147957907) (lf 3522845) (lf 12147957907) (lf 12147957907)) (node (lf 128655344124066) (lf 1008900884195442732) (lf 128655344124066) (lf 128655344124066)) (node (lf 1459212463387459588) (lf 1153057303689166860) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 131407277777123) (lf 130852219371546) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 51131384569883) (lf 3260753) (lf 51131384569883) (lf 51131384569883)) (node (lf 106114751733905) (lf 9150593950447406153752) (lf 106114751733905) (lf 106114751733905)) (node (lf 16040714439) (lf 107764152664132) (lf 16040714439) (lf 16040714439)) (node (lf 1076488969238724782) (lf 891809488611885104) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 8191210140627843072142) (lf 123158389719136) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 16711622825) (lf 7084333443002902364200) (lf 16711622825) (lf 16711622825)) (node (lf 8255168603) (lf 720652911562194956) (lf 8255168603) (lf 8255168603)) (node (lf 2039929) (lf 1071977664975962192) (lf 2039929) (lf 2039929)))) (node (node (node (lf 145138219270148) (lf 70926620958785) (lf 145138219270148) (lf 145138219270148)) (node (lf 8412526040113757855876) (lf 1117018065000661092) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 12819226783) (lf 9298167925027583557696) (lf 12819226783) (lf 12819226783)) (node (lf 8657838113) (lf 1152999578523009038) (lf 8657838113) (lf 8657838113))) (node (node (lf 954862087519223940) (lf 3457321) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 103915728511117) (lf 109964048859200) (lf 103915728511117) (lf 103915728511117)) (node (lf 127008023060679) (lf 135800021450778) (lf 127008023060679) (lf 127008023060679)) (node (lf 57731273498665) (lf 107762877497376) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 121508719730843) (lf 3342687) (lf 121508719730843) (lf 121508719730843)) (node (lf 33538930286629) (lf 7895981168451274506268) (lf 33538930286629) (lf 33538930286629)) (node (lf 5704933445) (lf 135805256138832) (lf 5704933445) (lf 5704933445)) (node (lf 13577380159482652917808) (lf 7305793462074738245692) (lf 13577380159482652917808) (lf 13577380159482652917808))) (node (node (lf 106113677910173) (lf 1116999920441557020) (lf 106113677910173) (lf 106113677910173)) (node (lf 1548349) (lf 8412724196293774934056) (lf 1548349) (lf 1548349)) (node (lf 68725718556701) (lf 7305757406889440149516) (lf 68725718556701) (lf 68725718556701)) (node (lf 16980599003) (lf 140752253354076) (lf 16980599003) (lf 16980599003))))) (node (node (node (node (lf 155655) (lf 141304224719037) (lf 155655) (lf 155655)) (node (lf 8265006124671624773784) (lf 109964250431534) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 68723570745373) (lf 8265096202707324796972) (lf 68723570745373) (lf 68723570745373)) (node (lf 8265136760400524181660) (lf 120955675049996) (lf 8265136760400524181660) (lf 8265136760400524181660))) (node (node (lf 9961593097067773902854) (lf 3227907) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 3825541157) (lf 1008892088102420508) (lf 3825541157) (lf 3825541157)) (node (lf 141300197744829) (lf 9372063005305799114848) (lf 141300197744829) (lf 141300197744829)) (node (lf 1876069) (lf 7231916395095520575514) (lf 1876069) (lf 1876069))) (node (node (lf 466969) (lf 3522875) (lf 466969) (lf 466969)) (node (lf 131403519221903) (lf 1144037460319125600) (lf 131403519221903) (lf 131403519221903)) (node (lf 12175328519692063621130) (lf 90167940087844) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 1049465172316979368) (lf 8781442902787499622436) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 17044242358287) (lf 3424627) (lf 17044242358287) (lf 17044242358287)) (node (lf 1466519) (lf 954873082634993692) (lf 1466519) (lf 1466519)) (node (lf 103367511432038389123694614) (lf 1071984262045827123) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8121131109) (lf 8781541999571487998020) (lf 8121131109) (lf 8121131109)))) (node (node (node (lf 873787397950718084) (lf 141304358887647) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 29140078338083) (lf 109964048228416) (lf 29140078338083) (lf 29140078338083)) (node (lf 139101174472885) (lf 8264979113515059462196) (lf 139101174472885) (lf 139101174472885)) (node (lf 140202833862815) (lf 8117288046444081840142) (lf 140202833862815) (lf 140202833862815))) (node (node (lf 87970662170764) (lf 3162383) (lf 87970662170764) (lf 87970662170764)) (node (lf 1044936280432255142) (lf 837761899331797032) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 9445602264933595545760) (lf 1112510063635562508) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1044961022799544484) (lf 8117459189826991996954) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 120409073901723) (lf 3342661) (lf 120409073901723) (lf 120409073901723)) (node (lf 4362477613) (lf 8264952076524132401176) (lf 4362477613) (lf 4362477613)) (node (lf 1695823) (lf 16577331248) (lf 1695823) (lf 1695823)) (node (lf 8523735143) (lf 8560289139485441769508) (lf 8523735143) (lf 8523735143))) (node (node (lf 105014166282383) (lf 3359103) (lf 105014166282383) (lf 105014166282383)) (node (lf 3825541145) (lf 8264916051025648255006) (lf 3825541145) (lf 3825541145)) (node (lf 8120967253) (lf 6493947545257412608012) (lf 8120967253) (lf 8120967253)) (node (lf 16443547861) (lf 13288210502) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 188423) (lf 70927023808577) (lf 188423) (lf 188423)) (node (lf 99517413531813) (lf 138551888470140) (lf 99517413531813) (lf 99517413531813)) (node (lf 8523358271) (lf 9150539925943575281722) (lf 8523358271) (lf 8523358271)) (node (lf 6510338081) (lf 8560136005003482988558) (lf 6510338081) (lf 6510338081))) (node (node (lf 14295670931) (lf 3178785) (lf 14295670931) (lf 14295670931)) (node (lf 33538393350157) (lf 109962840899630) (lf 33538393350157) (lf 33538393350157)) (node (lf 125908377247941) (lf 882803942785318926) (lf 125908377247941) (lf 125908377247941)) (node (lf 128108608413863) (lf 90170691190816) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 51131384569869) (lf 3227993) (lf 51131384569869) (lf 51131384569869)) (node (lf 864788446912544912) (lf 6346436651858344083484) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 16040714383) (lf 13154312260) (lf 16040714383) (lf 16040714383)) (node (lf 8657952873) (lf 1044931877553176624) (lf 8657952873) (lf 8657952873))) (node (node (lf 35736342749213) (lf 878287699444989976) (lf 35736342749213) (lf 35736342749213)) (node (lf 34638710399003) (lf 900825489865179176) (lf 34638710399003) (lf 34638710399003)) (node (lf 14832853203) (lf 87970325725196) (lf 14832853203) (lf 14832853203)) (node (lf 141303956185273) (lf 1071978764487606352) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 106507) (lf 141304359002305) (lf 106507) (lf 106507)) (node (lf 6912598055) (lf 1135033563021803622) (lf 6912598055) (lf 6912598055)) (node (lf 1581121) (lf 1026937276695609428) (lf 1581121) (lf 1581121)) (node (lf 141302345490593) (lf 8781650056275731136526) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 2080563219) (lf 3440943) (lf 2080563219) (lf 2080563219)) (node (lf 34637904994319) (lf 1144019868133081152) (lf 34637904994319) (lf 34637904994319)) (node (lf 8486466157489772093634) (lf 10335182874) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 8121032805) (lf 990879885126402080) (lf 8121032805) (lf 8121032805))) (node (node (lf 103914654638221) (lf 3424613) (lf 103914654638221) (lf 103914654638221)) (node (lf 12685090997) (lf 6862999529118679597084) (lf 12685090997) (lf 12685090997)) (node (lf 7852433477) (lf 2023504) (lf 7852433477) (lf 7852433477)) (node (lf 111830139851395718072385586) (lf 8781532987974186729532) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 123705863954585) (lf 109964250300446) (lf 123705863954585) (lf 123705863954585)) (node (lf 68723839311931) (lf 9150611973642008690728) (lf 68723839311931) (lf 68723839311931)) (node (lf 12839492372788973043740) (lf 882782498147827724) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 17114816699) (lf 130857453863016) (lf 17114816699) (lf 17114816699))))) (node (node (node (node (lf 548899) (lf 1153060609606975676) (lf 548899) (lf 548899)) (node (lf 1335331) (lf 109964250480692) (lf 1335331) (lf 1335331)) (node (lf 95509714830349899516968988) (lf 8412724198492798189612) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 9298167940976408625308) (lf 122055186694156) (lf 9298167940976408625308) (lf 9298167940976408625308))) (node (node (lf 96216999387271) (lf 3178761) (lf 96216999387271) (lf 96216999387271)) (node (lf 89464347826477860678582308) (lf 1134992877669023772) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 106115557171377) (lf 806229005090111500) (lf 106115557171377) (lf 106115557171377)) (node (lf 13134604255219359170628) (lf 96767358402586) (lf 13134604255219359170628) (lf 13134604255219359170628))) (node (node (lf 1269787) (lf 3350935) (lf 1269787) (lf 1269787)) (node (lf 16040583343) (lf 1135043455203901560) (lf 16040583343) (lf 16040583343)) (node (lf 1925325) (lf 12013830180) (lf 1925325) (lf 1925325)) (node (lf 7449960547) (lf 8191237164420267802660) (lf 7449960547) (lf 7449960547))) (node (node (lf 52231030431771) (lf 3375481) (lf 52231030431771) (lf 52231030431771)) (node (lf 1368215) (lf 1117002669220626460) (lf 1368215) (lf 1368215)) (node (lf 122609976533143) (lf 15973376110) (lf 122609976533143) (lf 122609976533143)) (node (lf 8389566549) (lf 1071964470836330564) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 565253) (lf 140203773386943) (lf 565253) (lf 565253)) (node (lf 55528894308389) (lf 1008913531800387648) (lf 55528894308389) (lf 55528894308389)) (node (lf 139100905971885) (lf 9150449850652492824628) (lf 139100905971885) (lf 139100905971885)) (node (lf 8265145767599913156766) (lf 8117306060842591354894) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 1204243) (lf 3293455) (lf 1204243) (lf 1204243)) (node (lf 12550774947) (lf 1026913083681701928) (lf 12550774947) (lf 12550774947)) (node (lf 565315) (lf 12013633548) (lf 565315) (lf 565315)) (node (lf 57731273482311) (lf 1044919782925271066) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 981886983818403986) (lf 3260743) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 106114751783085) (lf 1008916277895102488) (lf 106114751783085) (lf 106114751783085)) (node (lf 5436465167) (lf 1044938474622779443) (lf 5436465167) (lf 5436465167)) (node (lf 69826438324271) (lf 130852890460196) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 105014032031887) (lf 3539327) (lf 105014032031887) (lf 105014032031887)) (node (lf 12953526453) (lf 1008916278297755678) (lf 12953526453) (lf 12953526453)) (node (lf 1549304248956272724) (lf 693631313797922828) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 991351) (lf 122059079008326) (lf 991351) (lf 991351)))) (node (node (node (lf 10134610055) (lf 8658067577) (lf 10134610055) (lf 10134610055)) (node (lf 125906229502117) (lf 1135023667417153620) (lf 125906229502117) (lf 125906229502117)) (node (lf 8523341871) (lf 1026930679088971840) (lf 8523341871) (lf 8523341871)) (node (lf 6510321745) (lf 8560172033800502018062) (lf 6510321745) (lf 6510321745))) (node (node (lf 14295441541) (lf 3326241) (lf 14295441541) (lf 14295441541)) (node (lf 11879686309) (lf 1008905282241953844) (lf 11879686309) (lf 11879686309)) (node (lf 8412670170696942895236) (lf 9529876494) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9076870068535266394310) (lf 96767761055776) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 88521223397517) (lf 3244381) (lf 88521223397517) (lf 88521223397517)) (node (lf 483379) (lf 8264898035527627112476) (lf 483379) (lf 483379)) (node (lf 5704933395) (lf 135802974240838) (lf 5704933395) (lf 5704933395)) (node (lf 8657952817) (lf 120958090969136) (lf 8657952817) (lf 8657952817))) (node (node (lf 53328528777241) (lf 963877532842246168) (lf 53328528777241) (lf 53328528777241)) (node (lf 12819341499) (lf 1035937876733116456) (lf 12819341499) (lf 12819341499)) (node (lf 16846151899) (lf 8191093036038052151308) (lf 16846151899) (lf 16846151899)) (node (lf 1153058410315186360) (lf 15972810832) (lf 1153058410315186360) (lf 1153058410315186360)))) (node (node (node (lf 1206980094170578948) (lf 141304224751841) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 15503532199) (lf 1144052856904466556) (lf 15503532199) (lf 15503532199)) (node (lf 35738221944865) (lf 1026943873765376096) (lf 35738221944865) (lf 35738221944865)) (node (lf 1153045214564941984) (lf 9445804900524521013262) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 10268893319) (lf 3211569) (lf 10268893319) (lf 10268893319)) (node (lf 11142112670088899641358) (lf 125357748519012) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 8486466157489704943750) (lf 1112492472791433248) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136904835916005) (lf 1071944679627030560) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 14832345229) (lf 3457383) (lf 14832345229) (lf 14832345229)) (node (lf 16443220149) (lf 9297969746852769595420) (lf 16443220149) (lf 16443220149)) (node (lf 14295916741) (lf 1112511168515915868) (lf 14295916741) (lf 14295916741)) (node (lf 2007251) (lf 12617121852) (lf 2007251) (lf 2007251))) (node (node (lf 88521223381137) (lf 109964250382376) (lf 88521223381137) (lf 88521223381137)) (node (lf 33539064438813) (lf 8264952087519248678956) (lf 33539064438813) (lf 33539064438813)) (node (lf 139103053766869) (lf 891789697402585100) (lf 139103053766869) (lf 139103053766869)) (lf 68727731888189)))) (node (node (node (node (lf 1335429) (lf 1153060609204125884) (lf 1335429) (lf 1335429)) (node (lf 11208532131) (lf 1135014320561684532) (lf 11208532131) (lf 11208532131)) (node (lf 139101174472891) (lf 900825490267832366) (lf 139101174472891) (lf 139101174472891)) (node (lf 53332690001951) (lf 9445804899425009385484) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 927828394321764486) (lf 3293449) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 101716705222821) (lf 954849992085504030) (lf 101716705222821) (lf 101716705222821)) (node (lf 141300197728433) (lf 882782497342382092) (lf 141300197728433) (lf 141300197728433)) (node (lf 128108474425509) (lf 103364428267546) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 85231410240267290920763402) (lf 3473729) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 8781505959783715618958) (lf 900812294651707416) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1794243) (lf 1112497971423395888) (lf 1794243) (lf 1794243)) (node (lf 16846282987) (lf 990882084149657636) (lf 16846282987) (lf 16846282987))) (node (node (lf 86441664369572614550765582) (lf 3473785) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1515577) (lf 9150548916650155622428) (lf 1515577) (lf 1515577)) (node (lf 1108007568553853078) (lf 17180917879) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 7852433461) (lf 8781650085962545086532) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 1155205) (lf 9445881518900173848766) (lf 1155205) (lf 1155205)) (node (lf 88255274378863047984037892) (lf 1135014321366990912) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 9298023808194401697948) (lf 8265105214304626065460) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 9371950412022486253726) (lf 9445471634152094990350) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 1728659) (lf 3162395) (lf 1728659) (lf 1728659)) (node (lf 102266259734690) (lf 810742500590780460) (lf 102266259734690) (lf 102266259734690)) (node (lf 1728707) (lf 1071955127001006092) (lf 1728707) (lf 1728707)) (node (lf 61029808136231) (lf 8560280126788628873242) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 33537319477275) (lf 3244363) (lf 33537319477275) (lf 33537319477275)) (node (lf 106114751783057) (lf 9150539907251877609496) (lf 106114751783057) (lf 106114751783057)) (node (lf 7449862223) (lf 12617932860) (lf 7449862223) (lf 7449862223)) (node (lf 140203773452463) (lf 103365904662576) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 7010483411371519295630) (lf 107215269789760) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 12953526441) (lf 8265105202209998159902) (lf 12953526441) (lf 12953526441)) (node (lf 1794139) (lf 84671790792716) (lf 1794139) (lf 1794139)) (node (lf 2040055) (lf 140750776959046) (lf 2040055) (lf 2040055)))) (node (node (node (lf 13356032135) (lf 8658067521) (lf 13356032135) (lf 13356032135)) (node (lf 8412526040113757855906) (lf 1117015865977405536) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 17114341567) (lf 8265096213702441074752) (lf 17114341567) (lf 17114341567)) (node (lf 53332555735073) (lf 8191246159524894654478) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 810733705035399300) (lf 3309861) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 11611185293) (lf 1008908580776837178) (lf 11611185293) (lf 11611185293)) (node (lf 12027664488512300269574) (lf 738675004706947098) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 9076870067985174806694) (lf 8560136014899087638560) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 12684861595) (lf 3211615) (lf 12684861595) (lf 12684861595)) (node (lf 1532083) (lf 6641602571436743295004) (lf 1532083) (lf 1532083)) (node (lf 14430134419) (lf 16577511494) (lf 14430134419) (lf 14430134419)) (node (lf 7047094321) (lf 127555160834096) (lf 7047094321) (lf 7047094321))) (node (node (lf 10625756967207516225564) (lf 109964250284060) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 138001394393243) (lf 9150539916047970631720) (lf 138001394393243) (lf 138001394393243)) (node (lf 1810525) (lf 8117360102938608271372) (lf 1810525) (lf 1810525)) (node (lf 8523833451) (lf 9445732885811436437596) (lf 8523833451) (lf 8523833451)))) (node (node (node (lf 95117487743109) (lf 1157564759124410592) (lf 95117487743109) (lf 95117487743109)) (node (lf 15503581351) (lf 774704907478728732) (lf 15503581351) (lf 15503581351)) (node (lf 96716463925156082222497824) (lf 1035953272043389028) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 7181475939) (lf 8560009910810986151962) (lf 7181475939) (lf 7181475939))) (node (node (lf 10671546503) (lf 3473717) (lf 10671546503) (lf 10671546503)) (node (lf 11879702695) (lf 139651399680126) (lf 11879702695) (lf 11879702695)) (node (lf 127556839325892) (lf 1044923082466983968) (lf 127556839325892) (lf 127556839325892)) (node (lf 136904835915945) (lf 122056528871456) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1302559) (lf 3285391) (lf 1302559) (lf 1302559)) (node (lf 93696104730989123072213014) (lf 9297996768450533867548) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 16443416773) (lf 16577691740) (lf 16443416773) (lf 16443416773)) (node (lf 2056419) (lf 127555966140476) (lf 2056419) (lf 2056419))) (node (node (lf 123705863938193) (lf 1116999921246863400) (lf 123705863938193) (lf 123705863938193)) (node (lf 35738221977629) (lf 8264979109117012951084) (lf 35738221977629) (lf 35738221977629)) (node (lf 139103322218709) (lf 108861046964236) (lf 139103322218709) (lf 139103322218709)) (lf 14020102025499227619388))))) (node (node (node (node (node (lf 155653) (lf 141304224768189) (lf 155653) (lf 155653)) (node (lf 123708011454609) (lf 109964250415148) (lf 123708011454609) (lf 123708011454609)) (node (lf 33538661785629) (lf 9150449846254446313516) (lf 33538661785629) (lf 33538661785629)) (node (lf 139103053717661) (lf 1152998479011381260) (lf 139103053717661) (lf 139103053717661))) (node (node (lf 918828892453707908) (lf 1157563659344150720) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 3288670247) (lf 109961632940060) (lf 3288670247) (lf 3288670247)) (node (lf 96718788228420168508112928) (lf 9150593983432754987092) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 15369789603) (lf 8191093043734633545754) (lf 15369789603) (lf 15369789603))) (node (node (lf 204823) (lf 3522871) (lf 204823) (lf 204823)) (node (lf 131403519221927) (lf 1144031962760986710) (lf 131403519221927) (lf 131403519221927)) (node (lf 876623) (lf 792723702357032996) (lf 876623) (lf 876623)) (node (lf 136904835670185) (lf 792723699739787300) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 34636831121423) (lf 3482023) (lf 34636831121423) (lf 34636831121423)) (node (lf 2023609) (lf 8412580074508629049372) (lf 2023609) (lf 2023609)) (node (lf 6376054855) (lf 15570722920) (lf 6376054855) (lf 6376054855)) (node (lf 9224480056518695862450) (lf 8191246189211708604484) (lf 9224480056518695862450) (lf 9224480056518695862450)))) (node (node (node (lf 1335443) (lf 115457138711704186634616894) (lf 1335443) (lf 1335443)) (node (lf 1351717) (lf 1008913531397734458) (lf 1351717) (lf 1351717)) (node (lf 139100906021021) (lf 8265096203806836424750) (lf 139100906021021) (lf 139100906021021)) (node (lf 105785658228184424664121374) (lf 8559982882616152113166) (lf 105785658228184424664121374) (lf 105785658228184424664121374))) (node (node (lf 97316511015053) (lf 3260685) (lf 97316511015053) (lf 97316511015053)) (node (lf 8560118009301034123428) (lf 1144001176435408926) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 141300197630113) (lf 98415686582284) (lf 141300197630113) (lf 141300197630113)) (node (lf 134705543946405) (lf 107762474844186) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 102815008792731) (lf 3227973) (lf 102815008792731) (lf 102815008792731)) (node (lf 3288719401) (lf 9150359763266782461976) (lf 3288719401) (lf 3288719401)) (node (lf 13758931085) (lf 11811577904) (lf 13758931085) (lf 13758931085)) (node (lf 7449960551) (lf 8191345250811324891172) (lf 7449960551) (lf 7449960551))) (node (node (lf 122606352326811) (lf 3391869) (lf 122606352326811) (lf 122606352326811)) (node (lf 4362543145) (lf 9150620974244193681436) (lf 4362543145) (lf 4362543145)) (node (lf 8120967255) (lf 8781289767206029213708) (lf 8120967255) (lf 8120967255)) (node (lf 16980549861) (lf 990900775847329862) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 13221798021) (lf 70927023841345) (lf 13221798021) (lf 13221798021)) (node (lf 125905424130211) (lf 125357748936804) (lf 125905424130211) (lf 125905424130211)) (node (lf 4362592315) (lf 9298023806540972556346) (lf 4362592315) (lf 4362592315)) (node (lf 53332690051105) (lf 7231970431693979353102) (lf 53332690051105) (lf 53332690051105))) (node (node (lf 14295441555) (lf 3440927) (lf 14295441555) (lf 14295441555)) (node (lf 1417261) (lf 1116987275252531244) (lf 1417261) (lf 1417261)) (node (lf 1459221259480481796) (lf 693632411363393550) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 128108608643271) (lf 140747824168986) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 33537319477261) (lf 3342673) (lf 33537319477261) (lf 33537319477261)) (node (lf 7084346957107568115856) (lf 7895918118056491204636) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 13893165199) (lf 1112516664463523908) (lf 13893165199) (lf 13893165199)) (node (lf 1144045712696787118) (lf 8117459201921619902512) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 8191210140077751713934) (lf 136352529252472) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 16711622809) (lf 7084360464600666636328) (lf 16711622809) (lf 16711622809)) (node (lf 6376087579) (lf 8117288045344570212364) (lf 6376087579) (lf 6376087579)) (node (lf 113643749955258445950943288) (lf 1153042459476590672) (lf 113643749955258445950943288) (lf 113643749955258445950943288)))) (node (node (node (lf 1188972293469028356) (lf 8657838145) (lf 1188972293469028356) (lf 1188972293469028356)) (node (lf 1368103) (lf 1135032463510175844) (lf 1368103) (lf 1368103)) (node (lf 17114325167) (lf 9371954901322555981888) (lf 17114325167) (lf 17114325167)) (node (lf 70925010214945) (lf 8560280120191559106574) (lf 70925010214945) (lf 70925010214945))) (node (node (lf 954862087519273092) (lf 3440941) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 103915460010125) (lf 1008911879311720512) (lf 103915460010125) (lf 103915460010125)) (node (lf 118210990497927) (lf 1112510064575086618) (lf 118210990497927) (lf 118210990497927)) (node (lf 8121032807) (lf 8781532972581023940640) (lf 8121032807) (lf 8121032807))) (node (node (lf 10805813389) (lf 3514795) (lf 10805813389) (lf 10805813389)) (node (lf 93091568025198314593337380) (lf 8264916049926136627228) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 51132995625029) (lf 655411) (lf 51132995625029) (lf 51132995625029)) (node (lf 1657395038596497456) (lf 8117450201319434911804) (lf 1657395038596497456) (lf 1657395038596497456))) (node (node (lf 123705863954589) (lf 1135014318951071772) (lf 123705863954589) (lf 123705863954589)) (node (lf 35738222026805) (lf 9150593959243499175976) (lf 35738222026805) (lf 35738222026805)) (node (lf 12839492374438441861204) (lf 8117414146134136815628) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 16980598971) (lf 127558247841886) (lf 16980598971) (lf 16980598971))))) (node (node (node (node (lf 286727) (lf 141304224522429) (lf 286727) (lf 286727)) (node (lf 8265006124671624773776) (lf 1116999921649516590) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 95507501207548606221221916) (lf 9150539918246993887276) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 9298167940976811344028) (lf 8781641047976964751372) (lf 9298167940976811344028) (lf 9298167940976811344028))) (node (node (lf 9961593105863866925062) (lf 3252619) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 7046766629) (lf 1026906486611935260) (lf 7046766629) (lf 7046766629)) (node (lf 106115691323553) (lf 9372081019704308629600) (lf 106115691323553) (lf 106115691323553)) (node (lf 55531981545509) (lf 8117360110635189665818) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 10805780631) (lf 3178813) (lf 10805780631) (lf 10805780631)) (node (lf 11745419407) (lf 1035953268285292644) (lf 11745419407) (lf 11745419407)) (node (lf 1695949) (lf 135800692539428) (lf 1695949) (lf 1695949)) (node (lf 1117020816129196200) (lf 7231970443788607258660) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 52228882915351) (lf 3473779) (lf 52228882915351) (lf 52228882915351)) (node (lf 1564839) (lf 1008916278163537948) (lf 1564839) (lf 1564839)) (node (lf 122609976631495) (lf 1071984262649856104) (lf 122609976631495) (lf 122609976631495)) (node (lf 8121131093) (lf 990899676335702084) (lf 8121131093) (lf 8121131093)))) (node (node (node (lf 1089541) (lf 141304358887615) (lf 1089541) (lf 1089541)) (node (lf 55528357404707) (lf 109964250579008) (lf 55528357404707) (lf 55528357404707)) (node (lf 106115557073053) (lf 9150422829054728552500) (lf 106115557073053) (lf 106115557073053)) (node (lf 122610245099679) (lf 8560009904213916385294) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 96766755192972) (lf 3211535) (lf 96766755192972) (lf 96766755192972)) (node (lf 1044936280432255140) (lf 864783497096069160) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 9445602264933595480224) (lf 999897532962947084) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1099004218327990436) (lf 108861986488346) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 837756402579759250) (lf 3162439) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 4362477609) (lf 9150395792063801491480) (lf 4362477609) (lf 4362477609)) (node (lf 5436465223) (lf 1112496872717058108) (lf 5436465223) (lf 5436465223)) (node (lf 7449927727) (lf 122056797306916) (lf 7449927727) (lf 7449927727))) (node (node (lf 122606352326799) (lf 3383707) (lf 122606352326799) (lf 122606352326799)) (node (lf 8120639529) (lf 9371720695450234617886) (lf 8120639529) (lf 8120639529)) (node (lf 6510256153) (lf 6936669403027247153164) (lf 6510256153) (lf 6510256153)) (node (lf 16443547829) (lf 1071965570347958342) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 319495) (lf 8658083937) (lf 319495) (lf 319495)) (node (lf 95119098552453) (lf 139651400097918) (lf 95119098552453) (lf 95119098552453)) (node (lf 4228341791) (lf 9298167921729048674362) (lf 4228341791) (lf 4228341791)) (node (lf 70925010329681) (lf 103363622961166) (lf 70925010329681) (lf 70925010329681))) (node (node (lf 12147990681) (lf 3211553) (lf 12147990681) (lf 12147990681)) (node (lf 33538124849165) (lf 1135002773273673774) (lf 33538124849165) (lf 33538124849165)) (node (lf 8412670172896167502018) (lf 98415820800014) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 131407143526599) (lf 7231916398394055458848) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 10478164998020239958042) (lf 3277145) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 864788446912512144) (lf 7084306414808068325404) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 6510223439) (lf 16577495108) (lf 6510223439) (lf 6510223439)) (node (lf 7449944145) (lf 11811815472) (lf 7449944145) (lf 7449944145))) (node (node (lf 53328528793629) (lf 878307490654584856) (lf 53328528793629) (lf 53328528793629)) (node (lf 67624059232283) (lf 963880282695057448) (lf 67624059232283) (lf 67624059232283)) (node (lf 16846135515) (lf 7305649320498383061004) (lf 16846135515) (lf 16846135515)) (node (lf 9445854497302812360888) (lf 1153043558988234832) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 122891) (lf 141304358969569) (lf 122891) (lf 122891)) (node (lf 11342766243) (lf 1144040762276560998) (lf 11342766243) (lf 11342766243)) (node (lf 35738356260897) (lf 1135023667752697940) (lf 35738356260897) (lf 35738356260897)) (node (lf 141302345474209) (lf 127552879132686) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 5838725143) (lf 3457327) (lf 5838725143) (lf 5838725143)) (node (lf 61026184060943) (lf 116561655496788) (lf 61026184060943) (lf 61026184060943)) (node (lf 7896134315035445444742) (lf 12013748250) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7047258153) (lf 999887084515360800) (lf 7047258153) (lf 7047258153))) (node (node (lf 121506840682637) (lf 3457381) (lf 121506840682637) (lf 121506840682637)) (node (lf 12416622757) (lf 7084360458003596869660) (lf 12416622757) (lf 12416622757)) (node (lf 64327672045637) (lf 130853897093200) (lf 64327672045637) (lf 64327672045637)) (node (lf 2023669) (lf 8191246184813662093372) (lf 2023669) (lf 2023669))) (node (node (lf 106113677910161) (lf 1116999920575774750) (lf 106113677910161) (lf 106113677910161)) (node (lf 33539064504365) (lf 9150620980841263448104) (lf 33539064504365) (lf 33539064504365)) (node (lf 12839492374438441811996) (lf 8117450174931155845132) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 16846119099) (lf 140753058660456) (lf 16846119099) (lf 16846119099))))) (node (node (node (node (lf 77978150488493595035746308) (lf 9445872513900345000124) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2617548835) (lf 1008913530995081268) (lf 2617548835) (lf 2617548835)) (node (lf 106115557187765) (lf 9150593961442522431532) (lf 106115557187765) (lf 106115557187765)) (node (lf 1826911) (lf 127552744914956) (lf 1826911) (lf 1826911))) (node (node (lf 96217938927759) (lf 3211529) (lf 96217938927759) (lf 96217938927759)) (node (lf 97318121824421) (lf 1144000076923781148) (lf 97318121824421) (lf 97318121824421)) (node (lf 106115557171361) (lf 1112473779751305228) (lf 106115557171361) (lf 106115557171361)) (node (lf 13134604255219359170596) (lf 7231970438291049119770) (lf 13134604255219359170596) (lf 13134604255219359170596))) (node (node (lf 17044376608787) (lf 3375425) (lf 17044376608787) (lf 17044376608787)) (node (lf 16040452239) (lf 1144050654458658936) (lf 16040452239) (lf 16040452239)) (node (lf 1695939) (lf 11006828580) (lf 1695939) (lf 1695939)) (node (lf 8255299691) (lf 107763145932836) (lf 8255299691) (lf 8255299691))) (node (node (lf 52228882882575) (lf 3408249) (lf 52228882882575) (lf 52228882882575)) (node (lf 2023591) (lf 1135017067730141212) (lf 2023591) (lf 2023591)) (node (lf 1108007568553951430) (lf 16577839214) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8389566517) (lf 8560280149878373056580) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 2483134469) (lf 9445881521099734106334) (lf 2483134469) (lf 2483134469)) (node (lf 55528894341157) (lf 1026927930309902400) (lf 55528894341157) (lf 55528894341157)) (node (lf 139100905971869) (lf 9298023803242437673012) (lf 139100905971869) (lf 139100905971869)) (node (lf 9371954918371161194654) (lf 8191093037137563779086) (lf 9371954918371161194654) (lf 9371954918371161194654))) (node (node (lf 10109185075051814371347) (lf 3326223) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 15772115117) (lf 1035920282936459304) (lf 15772115117) (lf 15772115117)) (node (lf 581699) (lf 9396215820) (lf 581699) (lf 581699)) (node (lf 61029942616135) (lf 10335420442) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 981886983952621714) (lf 3342663) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 97318524526737) (lf 1117002668952191000) (lf 97318524526737) (lf 97318524526737)) (node (lf 6375989319) (lf 1044938475629772860) (lf 6375989319) (lf 6375989319)) (node (lf 69826438291503) (lf 140748495257636) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 122606218076303) (lf 107212853870620) (lf 122606218076303) (lf 122606218076303)) (node (lf 12416622761) (lf 1117002669354844190) (lf 12416622761) (lf 12416622761)) (node (lf 1549291054145634328) (lf 8117261023746805940236) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 1040503) (lf 8781650087062056714310) (lf 1040503) (lf 1040503)))) (node (node (node (lf 11208351879) (lf 70926889590881) (lf 11208351879) (lf 11208351879)) (node (lf 125905692565637) (lf 1008923977362178134) (lf 125905692565637) (lf 125905692565637)) (node (lf 12953575611) (lf 1035937878343729216) (lf 12953575611) (lf 12953575611)) (node (lf 8657838173) (lf 107761669537806) (lf 8657838173) (lf 8657838173))) (node (node (lf 14295670937) (lf 3391779) (lf 14295670937) (lf 14295670937)) (node (lf 12685025453) (lf 864793392700719162) (lf 12685025453) (lf 12685025453)) (node (lf 8412670172895966150788) (lf 12013649934) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9076870068535266394278) (lf 7231970441589584003104) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 103914654638235) (lf 3277149) (lf 103914654638235) (lf 103914654638235)) (node (lf 417827) (lf 8486258964412544385052) (lf 417827) (lf 417827)) (node (lf 14430150867) (lf 990900781685899334) (lf 14430150867) (lf 14430150867)) (node (lf 7449747505) (lf 8781641067768174051376) (lf 7449747505) (lf 7449747505))) (node (node (lf 53330676293661) (lf 1008913529116033048) (lf 53330676293661) (lf 53330676293661)) (node (lf 105016045559963) (lf 1117002670025932840) (lf 105016045559963) (lf 105016045559963)) (node (lf 14967070875) (lf 90169349013516) (lf 14967070875) (lf 14967070875)) (node (lf 8523849851) (lf 17180917840) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 1206988890263601156) (lf 141304224751809) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 11745419427) (lf 109961364504600) (lf 11745419427) (lf 11745419427)) (node (lf 70922862567473) (lf 1117015866312949856) (lf 70922862567473) (lf 70922862567473)) (node (lf 140752589668512) (lf 6936696432321592819738) (lf 140752589668512) (lf 140752589668512))) (node (node (lf 14429659287) (lf 3244337) (lf 14429659287) (lf 14429659287)) (node (lf 11142328850567662002214) (lf 126457260146790) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 128106595147973) (lf 1112497970349654048) (lf 128106595147973) (lf 128106595147973)) (node (lf 128108608659657) (lf 8191345248612301635616) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 14832607389) (lf 3506535) (lf 14832607389) (lf 14832607389)) (node (lf 16443154597) (lf 7084387479601361141788) (lf 16443154597) (lf 16443154597)) (node (lf 134705007206597) (lf 14764703795) (lf 134705007206597) (lf 134705007206597)) (node (lf 2007219) (lf 8560280145480326545468) (lf 2007219) (lf 2007219))) (node (node (lf 106113677893785) (lf 1008913530189774888) (lf 106113677893785) (lf 106113677893785)) (node (lf 68723570860077) (lf 9150395803058917769260) (lf 68723570860077) (lf 68723570860077)) (node (lf 121510733455517) (lf 8117459182130410602508) (lf 121510733455517) (lf 121510733455517)) (lf 70926889361469)))) (node (node (node (node (lf 1597573) (lf 2089087) (lf 1597573) (lf 1597573)) (node (lf 1351843) (lf 1144021519816441908) (lf 1351843) (lf 1351843)) (node (lf 103916399665325) (lf 954873083842953262) (lf 103916399665325) (lf 103916399665325)) (node (lf 69825498701855) (lf 6051225688587089690638) (lf 69825498701855) (lf 69825498701855))) (node (node (lf 927837190414786694) (lf 3326217) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 128104984289445) (lf 963857191340261406) (lf 128104984289445) (lf 128104984289445)) (node (lf 141300197728417) (lf 882803942651101196) (lf 141300197728417) (lf 141300197728417)) (node (lf 125909316706469) (lf 882790194729222170) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 85232590831888008332066826) (lf 3522881) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1450033) (lf 8264898033328603856920) (lf 1450033) (lf 1450033)) (node (lf 1925315) (lf 98418102501424) (lf 1925315) (lf 1925315)) (node (lf 1958123) (lf 999889283538616356) (lf 1958123) (lf 1958123))) (node (node (lf 86441664369572064459407374) (lf 3539321) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4362543157) (lf 9371909845535072895004) (lf 4362543157) (lf 4362543157)) (node (lf 9076798001593970114710) (lf 6936615359831718608908) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980582645) (lf 9445732872617296904260) (lf 16980582645) (lf 16980582645)))) (node (node (node (lf 11074117765) (lf 9408965512754617893054) (lf 11074117765) (lf 11074117765)) (node (lf 88255274414891845003001860) (lf 1144021520621748288) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 9298023808194401632412) (lf 9150593965840568942644) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1843297) (lf 8191147080333092323342) (lf 1843297) (lf 1843297))) (node (node (lf 10403111059) (lf 3195163) (lf 10403111059) (lf 10403111059)) (node (lf 128654538801314) (lf 837764098355052588) (lf 128654538801314) (lf 128654538801314)) (node (lf 1859779) (lf 1071933685114978316) (lf 1859779) (lf 1859779)) (node (lf 108203214782563847118798918) (lf 120956614574106) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 51129505521691) (lf 3178833) (lf 51129505521691) (lf 51129505521691)) (node (lf 106114751766697) (lf 8265105198911463276568) (lf 106114751766697) (lf 106114751766697)) (node (lf 6375989263) (lf 12617441340) (lf 6375989263) (lf 6375989263)) (node (lf 140203773255855) (lf 882802289357127728) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 8191075032088930599054) (lf 13423370384) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12953526425) (lf 9150593953745941037086) (lf 12953526425) (lf 12953526425)) (node (lf 6376104027) (lf 6493974566855176880140) (lf 6376104027) (lf 6376104027)) (node (lf 2089207) (lf 999920069864292432) (lf 2089207) (lf 2089207)))) (node (node (node (lf 891803995751956615) (lf 70926889394241) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 8412490009117514285188) (lf 1135030264486920288) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12819325103) (lf 8265105220901695832128) (lf 12819325103) (lf 12819325103)) (node (lf 70925010313249) (lf 108861181181966) (lf 70925010313249) (lf 70925010313249))) (node (node (lf 954848893111255172) (lf 3375401) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 12684992653) (lf 1116994971833925690) (lf 12684992653) (lf 12684992653)) (node (lf 12027736546106338197510) (lf 1112492472388780058) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1908841) (lf 103364830920736) (lf 1908841) (lf 1908841))) (node (node (lf 14832345243) (lf 3244383) (lf 14832345243) (lf 14832345243)) (node (lf 1466531) (lf 6862963500321660567580) (lf 1466531) (lf 1466531)) (node (lf 8043744303020015894674) (lf 135804450734160) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8657707057) (lf 8781695110963702595632) (lf 8657707057) (lf 8657707057))) (node (node (lf 10625756967207516225560) (lf 954870333855924252) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 12819325083) (lf 9298113868637915480104) (lf 12819325083) (lf 12819325083)) (node (lf 68725987057749) (lf 8191147079233580695564) (lf 68725987057749) (lf 68725987057749)) (node (lf 8523833403) (lf 127558113624156) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 95118293082253) (lf 1157564759124410560) (lf 95118293082253) (lf 95118293082253)) (node (lf 15503515783) (lf 783712106733486108) (lf 15503515783) (lf 15503515783)) (node (lf 96718788228421268288241712) (lf 1117018065336205412) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 6778806307) (lf 87971265249306) (lf 6778806307) (lf 6778806307))) (node (node (lf 14429708439) (lf 3359031) (lf 14429708439) (lf 14429708439)) (node (lf 12819243183) (lf 1008922874427998292) (lf 12819243183) (lf 12819243183)) (node (lf 15570903238) (lf 10737836064) (lf 15570903238) (lf 15570903238)) (node (lf 128108608430249) (lf 127554087092256) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 18144022454287) (lf 3309935) (lf 18144022454287) (lf 18144022454287)) (node (lf 1515699) (lf 900825489059872796) (lf 1515699) (lf 1515699)) (node (lf 1098999269653364932) (lf 1071977669606621276) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2056403) (lf 130854501072956) (lf 2056403) (lf 2056403))) (node (node (lf 123708011454621) (lf 1135014319756378152) (lf 123708011454621) (lf 123708011454621)) (node (lf 68723839311925) (lf 9150422824656682041388) (lf 68723839311925) (lf 68723839311925)) (node (lf 123709890928797) (lf 990868890010124300) (lf 123709890928797) (lf 123709890928797)) (lf 114852675792889672658288700))))) (node (node (node (node (node (lf 286725) (lf 139105067049149) (lf 286725) (lf 286725)) (node (lf 7084274890716363292816) (lf 1026927928967725100) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 68723570810925) (lf 9298023798844391161900) (lf 68723570810925) (lf 68723570810925)) (node (lf 139103053652125) (lf 8191345237617185357836) (lf 139103053652125) (lf 139103053652125))) (node (node (lf 1171471) (lf 3162371) (lf 1171471) (lf 1171471)) (node (lf 3288670245) (lf 954848892573876252) (lf 3288670245) (lf 3288670245)) (node (lf 106115691421873) (lf 9150593984532266614870) (lf 106115691421873) (lf 106115691421873)) (node (lf 15504007331) (lf 90170288537626) (lf 15504007331) (lf 15504007331))) (node (node (lf 3825475609) (lf 3309881) (lf 3825475609) (lf 3825475609)) (node (lf 105015240155279) (lf 1117015862554853472) (lf 105015240155279) (lf 105015240155279)) (node (lf 647179) (lf 882803944261713956) (lf 647179) (lf 647179)) (node (lf 1117020816129425608) (lf 8191147092427720228900) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 52229017165839) (lf 3359091) (lf 52229017165839) (lf 52229017165839)) (node (lf 1564851) (lf 9150449837458353291292) (lf 1564851) (lf 1564851)) (node (lf 6376054807) (lf 15570231400) (lf 6376054807) (lf 6376054807)) (node (lf 2007157) (lf 8560181070686570725444) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1597587) (lf 141304358985967) (lf 1597587) (lf 1597587)) (node (lf 24741763391523) (lf 1116999922454822970) (lf 24741763391523) (lf 24741763391523)) (node (lf 106115557138605) (lf 9150593962542034059310) (lf 106115557138605) (lf 106115557138605)) (node (lf 140202833862871) (lf 84671925010446) (lf 140202833862871) (lf 140202833862871))) (node (node (lf 97317584773263) (lf 3293453) (lf 97317584773263) (lf 97317584773263)) (node (lf 1044931881915957412) (lf 774711504548495400) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 7121298999747529801888) (lf 135799081926668) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1099005867797004484) (lf 8781532969282489057306) (lf 1099005867797004484) (lf 1099005867797004484))) (node (node (lf 120409073885339) (lf 3260741) (lf 120409073885339) (lf 120409073885339)) (node (lf 4362477615) (lf 8264925054926368129048) (lf 4362477615) (lf 4362477615)) (node (lf 14832738445) (lf 12013928496) (lf 14832738445) (lf 14832738445)) (node (lf 8523735147) (lf 120957285662756) (lf 8523735147) (lf 8523735147))) (node (node (lf 88521357582479) (lf 3416479) (lf 88521357582479) (lf 88521357582479)) (node (lf 4362543129) (lf 7822176178857304195102) (lf 4362543129) (lf 4362543129)) (node (lf 6510272537) (lf 9445372553860781031436) (lf 6510272537) (lf 6510272537)) (node (lf 16980549845) (lf 999907975236288582) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 1105927) (lf 8658083961) (lf 1105927) (lf 1105927)) (node (lf 99517413499043) (lf 126457260564582) (lf 99517413499043) (lf 99517413499043)) (node (lf 4362592303) (lf 1008916280176803898) (lf 4362592303) (lf 4362592303)) (node (lf 6510338129) (lf 7305757407988951777294) (lf 6510338129) (lf 6510338129))) (node (node (lf 12147990675) (lf 3490079) (lf 12147990675) (lf 12147990675)) (node (lf 33538393350181) (lf 837765197866680366) (lf 33538393350181) (lf 33538393350181)) (node (lf 117111747322053) (lf 1112477078420455438) (lf 117111747322053) (lf 117111747322053)) (node (lf 131407277777095) (lf 6493992592248802672672) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 51129505521677) (lf 3539287) (lf 51129505521677) (lf 51129505521677)) (node (lf 864788446912544936) (lf 8264852999531353325596) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 16040845519) (lf 13153894451) (lf 16040845519) (lf 16040845519)) (node (lf 1144045712428351662) (lf 8560181059691454447664) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 1318945) (lf 138551552508028) (lf 1318945) (lf 1318945)) (node (lf 9150449853405299277976) (lf 7084387486198430908456) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 8255135771) (lf 8191075021639542636556) (lf 8255135771) (lf 8255135771)) (node (lf 141303956283625) (lf 1044957166320730192) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 145138219417606) (lf 141304359002361) (lf 145138219417606) (lf 145138219417606)) (node (lf 3154452519) (lf 1144039662764933220) (lf 3154452519) (lf 3154452519)) (node (lf 17114325151) (lf 9372062987713613070400) (lf 17114325151) (lf 17114325151)) (node (lf 141302345490653) (lf 120955809267726) (lf 141302345490653) (lf 141302345490653))) (node (node (lf 2080579607) (lf 3457325) (lf 2080579607) (lf 2080579607)) (node (lf 846773498580074636) (lf 1116998270368809024) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 127007083520135) (lf 999897533902471194) (lf 127007083520135) (lf 127007083520135)) (node (lf 7047274537) (lf 891800692518862880) (lf 7047274537) (lf 7047274537))) (node (node (lf 12684894365) (lf 3375461) (lf 12684894365) (lf 12684894365)) (node (lf 11363716799950966136882) (lf 9150359765465805717532) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 6241820741) (lf 1466448) (lf 6241820741) (lf 6241820741)) (node (lf 1007733) (lf 8560172059089269456956) (lf 1007733) (lf 1007733))) (node (node (lf 88521357598865) (lf 1144021518205829148) (lf 88521357598865) (lf 88521357598865)) (node (lf 35738222026797) (lf 9298167911833444024360) (lf 35738222026797) (lf 35738222026797)) (node (lf 12839366271999406669852) (lf 8560136003903971360780) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 17114816747) (lf 130856782774366) (lf 17114816747) (lf 17114816747))))) (node (node (node (node (lf 548871) (lf 139104664395965) (lf 548871) (lf 548871)) (node (lf 8265006124671624741008) (lf 1135014320159031342) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 95509714830349899919622172) (lf 8265105209906579554348) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 9298167940976811278492) (lf 9445723834631716569100) (lf 9298167940976811278492) (lf 9298167940976811278492))) (node (node (lf 9961593105864873598986) (lf 3547567) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 7046832169) (lf 1035913685866692636) (lf 7046832169) (lf 7046832169)) (node (lf 141300197744817) (lf 9150621013826612281444) (lf 141300197744817) (lf 141300197744817)) (node (lf 57731139018789) (lf 8191147086930162090010) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 12416458905) (lf 3277117) (lf 12416458905) (lf 12416458905)) (node (lf 16040452263) (lf 1117018061578109028) (lf 16040452263) (lf 16040452263)) (node (lf 1679555) (lf 1112511164757819428) (lf 1679555) (lf 1679555)) (node (lf 1117020815994978472) (lf 103365099356196) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 34636696870927) (lf 3539315) (lf 34636696870927) (lf 34636696870927)) (node (lf 1564823) (lf 1026930676673052700) (lf 1564823) (lf 1564823)) (node (lf 122609976631447) (lf 1112519965414375528) (lf 122609976631447) (lf 122609976631447)) (node (lf 8121131061) (lf 1044942872669454404) (lf 8121131061) (lf 8121131061)))) (node (node (node (lf 106501) (lf 141304358756543) (lf 106501) (lf 106501)) (node (lf 29140078370853) (lf 954870336271843392) (lf 29140078370853) (lf 29140078370853)) (node (lf 139101174472877) (lf 9297996781644673400884) (lf 139101174472877) (lf 139101174472877)) (node (lf 140202699579551) (lf 87970459942926) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 96767761850510) (lf 3244303) (lf 96767761850510) (lf 96767761850510)) (node (lf 11745468579) (lf 109962438246440) (lf 11745468579) (lf 11745468579)) (node (lf 9445602264933327044768) (lf 1112516660705427468) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1099005867796758692) (lf 990876586591518746) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 981871590655615122) (lf 3211591) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 11215908654132681343016) (lf 8265006119719660945432) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 6376005711) (lf 990895284127760444) (lf 6376005711) (lf 6376005711)) (node (lf 8523735087) (lf 8781650068370359042084) (lf 8523735087) (lf 8523735087))) (node (node (lf 122608365609119) (lf 3408255) (lf 122608365609119) (lf 122608365609119)) (node (lf 8120639513) (lf 9150449838557864919070) (lf 8120639513) (lf 8120639513)) (node (lf 8120868889) (lf 7231817308207136849932) (lf 8120868889) (lf 8120868889)) (node (lf 16443416757) (lf 1153030364848586822) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 581639) (lf 8658083905) (lf 581639) (lf 581639)) (node (lf 125906229469349) (lf 963886881576763476) (lf 125906229469349) (lf 125906229469349)) (node (lf 8523341883) (lf 963880284305670208) (lf 8523341883) (lf 8523341883)) (node (lf 53332689952801) (lf 8117450176030667472910) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 14295474329) (lf 3244321) (lf 14295474329) (lf 14295474329)) (node (lf 1351112876781576228) (lf 837768496401563700) (lf 1351112876781576228) (lf 1351112876781576228)) (node (lf 7822338331541218279556) (lf 1112510063769780238) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 131407143526567) (lf 792721500716531744) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 10478164998020038606860) (lf 3178845) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 864788446778294416) (lf 900812294920142876) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 184724396580942) (lf 1112519962998456388) (lf 184724396580942) (lf 184724396580942)) (node (lf 7449944113) (lf 1071953475720052784) (lf 7449944113) (lf 7449944113))) (node (node (lf 53328528793625) (lf 109964250251288) (lf 53328528793625) (lf 53328528793625)) (node (lf 11585104751533025091634) (lf 1008916278968844328) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 14832853147) (lf 738667310071709708) (lf 14832853147) (lf 14832853147)) (node (lf 1153058410315284664) (lf 15570108496) (lf 1153058410315284664) (lf 1153058410315284664)))) (node (node (node (lf 221195) (lf 141304358969537) (lf 221195) (lf 221195)) (node (lf 11745435815) (lf 1135043458626453624) (lf 11745435815) (lf 11745435815)) (node (lf 70922862583869) (lf 1008923977697722454) (lf 70922862583869) (lf 70922862583869)) (node (lf 140752589668572) (lf 130851414065166) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 10268893331) (lf 3506479) (lf 10268893331) (lf 10268893331)) (node (lf 61026049777679) (lf 117661167124566) (lf 61026049777679) (lf 61026049777679)) (node (lf 8486430125394151096454) (lf 10335739930) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66527500738601) (lf 1044923081460154400) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 121508719763613) (lf 3359079) (lf 121508719763613) (lf 121508719763613)) (node (lf 16443187381) (lf 900818891990007836) (lf 16443187381) (lf 16443187381)) (node (lf 121510330785989) (lf 135805658841168) (lf 121510330785989) (lf 121510330785989)) (node (lf 2056437) (lf 108864268189756) (lf 2056437) (lf 2056437))) (node (node (lf 123705863954577) (lf 1144021518340046878) (lf 123705863954577) (lf 123705863954577)) (node (lf 33539064504349) (lf 6862999537914772619308) (lf 33539064504349) (lf 33539064504349)) (node (lf 123709890978005) (lf 8560172032700990390284) (lf 123709890978005) (lf 123709890978005)) (node (lf 9372081034554964132026) (lf 140753461313646) (lf 9372081034554964132026) (lf 9372081034554964132026))))) (node (node (node (node (lf 1106053) (lf 1153060609606779068) (lf 1106053) (lf 1106053)) (node (lf 6644080675) (lf 1026927929504596020) (lf 6644080675) (lf 6644080675)) (node (lf 106115557187757) (lf 9298167914032467279916) (lf 106115557187757) (lf 106115557187757)) (node (lf 53332690034775) (lf 130851279847436) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 113811198713999) (lf 3227913) (lf 113811198713999) (lf 113811198713999)) (node (lf 128104447402149) (lf 756691608480841758) (lf 128104447402149) (lf 128104447402149)) (node (lf 141300197728441) (lf 1112477078286237708) (lf 141300197728441) (lf 141300197728441)) (node (lf 107598678058756990325784612) (lf 8117414153830718210074) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 32437673631771) (lf 3408193) (lf 32437673631771) (lf 32437673631771)) (node (lf 131403384938639) (lf 1144052853481914492) (lf 131403384938639) (lf 131403384938639)) (node (lf 1794255) (lf 16577232932) (lf 1794255) (lf 1794255)) (node (lf 1630370142700265570) (lf 891802891542118436) (lf 1630370142700265570) (lf 1630370142700265570))) (node (node (lf 52231030431759) (lf 3424633) (lf 52231030431759) (lf 52231030431759)) (node (lf 2023575) (lf 8265096193911231774748) (lf 2023575) (lf 2023575)) (node (lf 1108007568553951382) (lf 17180917811) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 7852564565) (lf 120959433146436) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 4630618117) (lf 9445881521099734106302) (lf 4630618117) (lf 4630618117)) (node (lf 88253503491431971867082756) (lf 1035935129564659776) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 139100905906333) (lf 1008916279774150708) (lf 139100905906333) (lf 139100905906333)) (node (lf 9371954918371161129118) (lf 90169483231246) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 1237139) (lf 3358995) (lf 1237139) (lf 1237139)) (node (lf 12550791331) (lf 1116985076229275688) (lf 12550791331) (lf 12550791331)) (node (lf 1614019) (lf 16577036300) (lf 1614019) (lf 1614019)) (node (lf 57731273252903) (lf 1071941381092147226) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1286173) (lf 3162443) (lf 1286173) (lf 1286173)) (node (lf 106114751783081) (lf 7896161310237346398232) (lf 106114751783081) (lf 106114751783081)) (node (lf 7449731143) (lf 1112516663926652988) (lf 7449731143) (lf 7449731143)) (node (lf 110621361574202983892762670) (lf 7231970450385677025328) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 122606218043535) (lf 107213659177000) (lf 122606218043535) (lf 122606218043535)) (node (lf 12416622745) (lf 8265096195010743402526) (lf 12416622745) (lf 12416622745)) (node (lf 1549304248956272664) (lf 8191048000041778364428) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 974951) (lf 127556637229126) (lf 974951) (lf 974951)))) (node (node (node (lf 13355835527) (lf 70926889590849) (lf 13355835527) (lf 13355835527)) (node (lf 125906229436549) (lf 1144031966183538774) (lf 125906229436549) (lf 125906229436549)) (node (lf 12953575599) (lf 1117002671636545600) (lf 12953575599) (lf 12953575599)) (node (lf 6510321697) (lf 8781532962685419290638) (lf 6510321697) (lf 6510321697))) (node (node (lf 14295670941) (lf 3195173) (lf 14295670941) (lf 14295670941)) (node (lf 11879686285) (lf 109963646206010) (lf 11879686285) (lf 11879686285)) (node (lf 1630279) (lf 9530433550) (lf 1630279) (lf 1630279)) (node (lf 9076843046387410583718) (lf 7305757417884556427296) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 121506840682651) (lf 3342685) (lf 121506840682651) (lf 121506840682651)) (node (lf 417811) (lf 9150341751067296202780) (lf 417811) (lf 417811)) (node (lf 14698586323) (lf 999907980940656710) (lf 14698586323) (lf 14698586323)) (node (lf 8657903697) (lf 8560289146082511536176) (lf 8657903697) (lf 8657903697))) (node (node (lf 10625612834976808796184) (lf 878300893853155356) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 12685107355) (lf 7896161319033439420456) (lf 12685107355) (lf 12685107355)) (node (lf 14698569883) (lf 9445471633052583362572) (lf 14698569883) (lf 14698569883)) (node (lf 8389615723) (lf 1153052355081388112) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 1206988891270258698) (lf 141304224555201) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 15503515811) (lf 1008889889079164952) (lf 15503515811) (lf 15503515811)) (node (lf 70922862567457) (lf 1135030264822464608) (lf 70922862567457) (lf 70922862567457)) (node (lf 140752589652128) (lf 7231844337501482516506) (lf 140752589652128) (lf 140752589652128))) (node (node (lf 10671546515) (lf 3309873) (lf 10671546515) (lf 10671546515)) (node (lf 91277957943850287122137102) (lf 136352864796792) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 13490503876) (lf 1112510064977739808) (lf 13490503876) (lf 13490503876)) (node (lf 128108608659625) (lf 8560280130087163756576) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 121508719730829) (lf 3539303) (lf 121508719730829) (lf 121508719730829)) (node (lf 9002857885867424759972) (lf 900822190524940316) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14832804037) (lf 14765416540) (lf 14832804037) (lf 14832804037)) (node (lf 2056439) (lf 120958896275516) (lf 2056439) (lf 2056439))) (node (node (lf 123705863938201) (lf 1026927928699289640) (lf 123705863938201) (lf 123705863938201)) (node (lf 68723570860061) (lf 9297969755648862617644) (lf 68723570860061) (lf 68723570860061)) (node (lf 139103053766813) (lf 8191246158425383026700) (lf 139103053766813) (lf 139103053766813)) (lf 68727329235005)))) (node (node (node (node (lf 1204359) (lf 70927023726687) (lf 1204359) (lf 1204359)) (node (lf 15235063971) (lf 878307492936286266) (lf 15235063971) (lf 15235063971)) (node (lf 103916399665309) (lf 963880283097710638) (lf 103916399665309) (lf 103916399665309)) (node (lf 69825364418591) (lf 6936669404126758780942) (lf 69825364418591) (lf 69825364418591))) (node (node (lf 927837191354318991) (lf 3178765) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 128105521160357) (lf 1008893187614048286) (lf 128105521160357) (lf 128105521160357)) (node (lf 106115288670369) (lf 882782500765073420) (lf 106115288670369) (lf 106115288670369)) (node (lf 134705812644037) (lf 8117450182627737239578) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 85232590957989897477251082) (lf 3547567) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 26941189365801) (lf 900814493674995736) (lf 26941189365801) (lf 26941189365801)) (node (lf 1925339) (lf 135801497845808) (lf 1925339) (lf 1925339)) (node (lf 1925347) (lf 1044925280483409956) (lf 1925347) (lf 1925347))) (node (node (lf 88521357615255) (lf 3187075) (lf 88521357615255) (lf 88521357615255)) (node (lf 3825639465) (lf 8412724189696705167388) (lf 3825639465) (lf 3825639465)) (node (lf 6510272597) (lf 7305550241306580729868) (lf 6510272597) (lf 6510272597)) (node (lf 16712114405) (lf 127556503011396) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 13221601413) (lf 2105473) (lf 13221601413) (lf 13221601413)) (node (lf 88255274414894044227608580) (lf 116561655914580) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 9298010295745849426076) (lf 9298167918430513791028) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 6510338141) (lf 8560081961807954444302) (lf 6510338141) (lf 6510338141))) (node (node (lf 14161207443) (lf 3277083) (lf 14161207443) (lf 14161207443)) (node (lf 128655344124076) (lf 864785696119324716) (lf 128655344124076) (lf 128655344124076)) (node (lf 1613893) (lf 1152998479011143692) (lf 1613893) (lf 1613893)) (node (lf 108203214782563847118798886) (lf 122056126218266) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 33537051025421) (lf 3211601) (lf 33537051025421) (lf 33537051025421)) (node (lf 97318390276241) (lf 9150548914451132366872) (lf 97318390276241) (lf 97318390276241)) (node (lf 7449731087) (lf 16577429564) (lf 7449731087) (lf 7449731087)) (node (lf 1144045712696983758) (lf 8191237171017337569328) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 8191210140627843104918) (lf 116561319952468) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 16711688377) (lf 7084324435803647606824) (lf 16711688377) (lf 16711688377)) (node (lf 8255152219) (lf 6936696424625011425292) (lf 8255152219) (lf 8255152219)) (node (lf 2023655) (lf 1044956066809086032) (lf 2023655) (lf 2023655)))) (node (node (node (lf 1188972293469028356) (lf 8658034785) (lf 1188972293469028356) (lf 1188972293469028356)) (node (lf 8412526037914533249156) (lf 1144037463741677664) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12819325087) (lf 8412724209487914467392) (lf 12819325087) (lf 12819325087)) (node (lf 8657838161) (lf 9445624756539425865742) (lf 8657838161) (lf 8657838161))) (node (node (lf 954862087519273106) (lf 3408169) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 103915728511141) (lf 1135009370343440442) (lf 103915728511141) (lf 103915728511141)) (node (lf 12027736550504384708614) (lf 891811142845382682) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7047274597) (lf 882793493264105504) (lf 7047274597) (lf 7047274597))) (node (node (lf 103914386186381) (lf 3277151) (lf 103914386186381) (lf 103914386186381)) (node (lf 1466515) (lf 7084324429206577840156) (lf 1466515) (lf 1466515)) (node (lf 1744981) (lf 122057803939920) (lf 1744981) (lf 1744981)) (node (lf 1657395038999347280) (lf 130853695766576) (lf 1657395038999347280) (lf 1657395038999347280))) (node (node (lf 10625756967207516209176) (lf 963877533110681628) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 16845856923) (lf 8265105207707556298792) (lf 16845856923) (lf 16845856923)) (node (lf 53332555767837) (lf 96766418878476) (lf 53332555767837) (lf 53332555767837)) (node (lf 17114833147) (lf 9445777921807710224476) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 774704907479523460) (lf 9482770506747171569856) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 8486285992611741450374) (lf 810733704497758236) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 96718788228421268288241696) (lf 1117019164847833190) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7181492323) (lf 6493992588950267789338) (lf 7181492323) (lf 7181492323))) (node (node (lf 14429642887) (lf 3408183) (lf 14429642887) (lf 14429642887)) (node (lf 11879702671) (lf 1135023663994601556) (lf 11879702671) (lf 11879702671)) (node (lf 15570903236) (lf 12013797408) (lf 15570903236) (lf 15570903236)) (node (lf 136904835899593) (lf 130852622024736) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 34636831121435) (lf 3375473) (lf 34636831121435) (lf 34636831121435)) (node (lf 1564857) (lf 7822284264148849655836) (lf 1564857) (lf 1564857)) (node (lf 1761367) (lf 14899634270) (lf 1761367) (lf 1761367)) (node (lf 2056371) (lf 140750105870396) (lf 2056371) (lf 2056371))) (node (node (lf 106113677861009) (lf 1144021519011135528) (lf 106113677861009) (lf 106113677861009)) (node (lf 35738221912093) (lf 9297996777246626889772) (lf 35738221912093) (lf 35738221912093)) (node (lf 139103322218701) (lf 999876089399083020) (lf 139103322218701) (lf 139103322218701)) (lf 14020102025499227422780))))))
set_option maxRecDepth 524288 in
private def p40019 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x422431b51778ba61c6c29051758baa04c28b9c2230585202e335880a906720cc31b51718ee21dec40c516f90561d128b6c79d103145ae33490618a4641828a1c03d228545a625e8784a2cf1c748b051658b9244ca8b1c02501b5458616d8b24a2bf087415d515d8212077a8adc21d04b1455e0a99157010145661de84a68c87190c2f451578a2204ba8aac0190265454e32581daa2a3147c161514f92f6243a8a6c2cb1bf5452e48988a8a293157c06e810300c1451e1b0810301b54516010809ca2870b6c0425141904e1d1289fc97b11a144f638e82c3208a0afa4a8c9a112a144ee38e8744a2731c7416180290a4144de18a809ea26b028c88c8017013544ce38e8520a263172431b512f8162027a895c5c9105644aa896c5c92257199c31b5129862a1c7459251278cd2149c0b685c90c6e182c30788310f4e204a892c4b70a4a00fc35184d0a24702e440d51218e3a0b0a88fc0b9223b1754097511b980e01f457451198a4e028c88bc16d010144560178074a2271f043de863aa2231444286910f8f821ef4318510d8a260c3411082bca2171434884c1b908ca0282883c5130a1a44163638742a20701cc44f88a1133e268445d8895023a002c0315101814e43fe185809ca1d706b487547c98f921e1287ec02f00c543ee1eb8130917f25ec45f5045843a0b9a0cdd045033543e610e82c2901720ac31b4805900a202c3c250f78a261434363873ea1eb087412e50f38922128c1cc50f186be0d7401550efa1ba094277ac6530cc23bd2876c6c709ea13ba875c315014143a618a809c91ef258447b50e7835a18ca872c94512ae438e2a785030bcd3f6e87190e50c8e194c7ed50e5a1c63f1431f8fcca1c7192432f86551f79438625c900b073213bc278826d0a8200ac2ad8596a1bf010c2918577099d43760d381ab0731436e1348ff0a1b3149404250d7808a134a31cc3c1022118d631c85170c69435628c851f0c65434e07c8596a0f71ef4230907a90731ef441c50d18faa1ed4421872f1045433e03088ab9156267c44950cd87060dfc0e250cb8cd2183a864c4b3006e153c26190c7924624fa862c037218701d4860c54f217f22a44898944a17b0ee406d50bb88b612a25efc7bb17bd42e603a90b79146018c85ac991112d408e3dd9022922f245c1b350b3878a408a1e8c35307a126ae4d689aaa16317140c8811ca15f0e3c25750ad83f212b2855d09d00e942a645689239342248a853d011113d4296259909f806e427c0394bdf8e0a2f7a851c0fd214315542cc509f8986427645489131255426e4988991115d42664ac899f1279247648e891f135124264d68908a12f09cc36b5095a10e0d9a849c7bb0e021f32848c75d0ea63f4a847c4650e85406614988dd86f6406446e504586f64114462436786a20d9a41ac7bd0fbe20d2471c98511c5423648c89979332265a845c7a5102942263ef8812a10f23e44ca41c188ce06ea0dec1bd071e0702842c1d9210722844d088cca1031ea440a488f911e247283fc45b095d25ce4c28972930f1eec3d183b90f99224644889870ed541f634086d6922f245c47cc9a711f141ee3f5883891fb224447e837a91c32664470496f935a25ba4c1c985130541e63bf8398a0ef1f7c3c25075860a0e62839c35b0f7a1fac3c2437786b20dda838c16f10250f3e1a983cea0df25bc4d688dca0db1f7c41b4b25843a0af2590cb250b562c825e3c21b04fd206e2e7812e902f206c3b78816978b2d345e283ef178d41ae3e080f50aaa165a834c7bb0f3e2cea833c7a510321dec35450658f4e20625ebc44709060dec80c89148d5f1eec5eb46ab8f7e09dc34386d489631aac3b886ae895b12c41bf84aca0c70dfc1c682a8a0c305a42bb860aa0bf069482ec0b9025d416e0b69059807e020282bc7ab0d4d4156601884b1831414e1e082aaa0a30444827c165209b00ec040504b877a07a4088448f8942123c1cc492593222492824c527007605cc04047d3877e1f4a4a4c92313422522803c03f200d0bde17b904786f623ac822c999120113be25c84eea0871eec5ef4be1807e14940414bdf87861f4a5edc2e1010523b64c288ec967f0f04156c0f502210a9e153838105592cee1e187d096732ce459d8b3f0b3e2d0a5ebc3c50fa12cf659e8be117ca167c5ed4b3d967a2f7c2d08bd8967b16942d58bd696732cdc59e85a116712cde2d285ab166d410613d86810da923ce45089a111e540fe1808742911b01d4451888d124a131281ec3b3095540ee452903992f6255281bc5570f0940d63d28784a06700c41468062a06324a446dc96111b540be1ea81a3025940b61769020a0571754290500f806a403c03ac06b00e940a601c9027850e40960278062a0471e743e7502180da0232144c03905121a3c11d501f85fe027280ec9a7131124b64cf892ca037235c4d08894a03326b447e501780a2023280ac89f2027267c4555011933e22ea807c23b114623664c888d8a01b151c3a3500b8f7e09cc1cc500988c21fac1f042518a960282122c24504a200aa803c52509a1401622481d10905400e1de81ff022140063de873b1fff09ec36d4ffd8e5a09ac17a4bed8dbe1bb45f64ffb84e61b527fcc6df0cf21a521cec39d06a208d41fc83649fef03d42cb4ff585420a641cc4ff380b213ca7f8c6790d7d0906120824d0055) (ReplayFast.packedGroup 6 0x473e1bd8901133223ac17a51c98a8e17243348632a0df41bc14951858b46018289bc4b721bd2276489889ca03b148c82d4fcb82ae206a7d3c7a5102539d638e83010579379602790fc9adb042432b81de881f013c8f8429f881e0a7c7b94b6986f61dac80e88fe853f14b47b74263853e0e6212dc2630036096a4b2c055062e0272487c7a5103124361de80da920b06c41cc45078b961e12207c40f0a0e241429a8fc8911b00dc44649058a0e3eaa469cfa70a6a14dc7e545078a5a14bc7d9440f8a56234c0d68507242e14b4207809f0a6e0c546b645078a56103c46981ad013e486418a850691a7103c4b292170a5a3bc446981450292380c8248fc091a7259490b852d0a6e35b420788d3120a14ac8c749058a5a14dc6b68ef108e60c742568905102e2ba2482c83123923bc4239831d095a14ac2e4913702f606d41f0890d0a4e47f2469c965242e103c469852b0a5a14dc8c78d6c91a714b490a8fc10b9214dc6b691c91de211cc18e84ad0a5620c489b81b50c560f848c291fc9153461c39f45079cea3792280c37b123e2412207c31d0a0e140446981ad0146259440b92170a5a14dc7e091cf1ada48548e488a916d247641e4840f121e25ec45280771c052da65b481f9180d22a629692150a0e140c19684751c0a01dc017804f1152228448989a112ae22542f485eb0b5a017a4b2c52b243225949038e74a2db22048b68882a43701048ce49658a56259290cc52b0a5a25969038de491a7140418e852b11a6485c29685371de235b423991c91f8248540a484ad102e301c4b2807d171148563fa8fd492cb12b44b281b502f22d7c8ec9009231d234e29588d3240f20ac8c748bd934222f28e1c06711a3470c46851e385b644a28b9c03d04bd3b6601280e091a73b644694c098e3e45ca602c39900aa0c3405048d39f5614042a6875b1f623ba47db84730292301408481df11a62344489897b21ca22642af856700ce3e24143803b096e149426a86a31e31301618e80b08a0314ac28385c9180a06b40518669222618dc3199207242e14b429b8d6d2392359c70191e31faa01dc3ac802f115222847e78913134224ac49a8895242a14b4027857f0a0230247c85215896e148c44b852122f21ce43d387a50142005c26a4c09898a137c031868b0d620a0460452078a5617246029183240d472e3e38884a38f1a2c3588c0989ee1c2a602c5c91812485c2968ef1180a04dc09d9193036a3ad28c9d05d1d6930166028c09242e14b429b8d6d0a563bc4239831d095a149c2e491ca921b4724295890d1d6935b68488fd6981314ac90a8c051bca14b429b8d6f1ada199c29385c90a56464c404880302e6471a602d2190a5a3bc460281451c05301618e921b095a481c90c852d239214ac2838ef11c063f542398077114e22844b089a11222233490e884d10b2217c20783c923b2301c6048c0510621e74409521d863a46040bd8964a437481c2959214a433481c2959217242b1c7490a52179f561d747dd5215905644ac04a8744a40f379476cc52d1ceb14dc7e94de59f5614c47dc4dbf8baa06d49034dad9cea36fc6d6813d1bc939d673a8139028e3a5a73aced9028239d2909c28f00cd484644a920f93422282906cd2f1a620e62905c4b7008a13428edc02f23b540261ad900892ab25544bd8926a41316b42f55207825e3ae600f809a9b6f3ae470381431b6d3ae609f814b1d7148160d091228fd31fa441c5103805e440a901c3110731480641683190e8947fe44a8060a3fb476455f43e186b6117c1f04da99b52051409d81491b6939e618a82509b5339e40a581431b5139e66e2813f1cf147ee3bd871b0dae1d2289cc35b07c1243689c890ca3f30c548fbc71d057916663e08598a3eb1e148c384bd0a4147ce45089a1112a47c60848060a3df1c843c251ed85b62f828f5c2db23d308741605127a256449a8f3c7cb1105479638e82bea39f04dc8e78dfd0286447c6d951cf826e04fc0a591cea3c704dc701813f22463ad28f0c14b1f81477e0ab9122a3bb15543c251db851e40928ecc2e7062a475e38e90f8931326243b5490d8a0e140c486511ba2362e228eac82b2275474e01d815923a302e407151cfa23e3aba8bfc3150e3a45fa4b2c315225d231e4b288c6a39b0d8406d51cb8e3a05cc4ec8520a3930b1416391291e412436207811f2022243289cc3c92271461629387f12309471e3058571238b466c3c25139862a44e28e1c97b1131470632b85e6a37f042403351bd830246ee32591b9821207628dbc5e7236b254449f51b3836a447a8cfc4b70a4644ca44bc523233d01a64c8889700cf01a40008066a363040c10751af8ace42928d6d003077a46ae1c784a6a33f12dc8cf8608a35315d42b79186a34f15dc8d0c4b7234146962338838a09703c482551a3914a44fc0ef51a1808613523d8c3750f61467e2ba856f2311428e3e090a2a33b087412f519b897a1c7c29051998e4246528cbc2230055465638f8784917722ec4cf88caa327199c29385c92309464601082baa31f0c5489d50cb8b92432a8c6c9452317244c4695189a30e1482850c7c12141461e38d87190f0946160b9860ea30706b4405518188e6076a8bfc2c3004202828bed0f307321f2c4424fad86da0e627d3cfb51f5a14ec7d34fb58a6214bc7da517b82e6450a8bcc5c92256)) (q (ReplayFast.packedGroup 6 0x49c60d0927124ed4bc69088072a5df0b2481492eda4224452975c8ad115e483c49190b525874b0c88a49038322022a38bc9030e2d4ba62a38742a5cf012403152e5910a220c3ef883ca5c702740f080a0a5c3118496fc7eb10794b7634086d492031a544ac8900a5b725cc1bd50b7a16e01e296cc09b00a60e6296bc5550b2d4a0629f9280a5ab0a3c03192d3a462130a968c0b302414b3e2e08120a59b16f42f352958b7a4a52115c22b110d4b2e8a58072a593136c26192c7925a2482962c68f09894b0e01b8de5258308c426252bf8d16131222ec45d22714af6311895f12654aee06b8260a57324bc95bd20f00e54ad64968892a56720ac87b52b18076038a957c03d05c201fa956c80b105649fa955c82b0c614aa63f683e0a54f03dc07d802aa54b404c04548bf917e22c404552a38d8e1c1a950c0a905ae4a7400d807ea53f11ac105529d85ae39d294dc6c709d540ae2a3902aa53344e460452978f561aa294ac63f0bcd4a4e018828700c54a4691884c4a51f03743d68253251b0edc1bb528b8b0a224c49684daa24f151c8935287807a4a1a944c0a925054a1e16d807ea50b0b5c03f50598a4a4162941c2d717c14a06024902ca4ff147c39f527d86020d32900c21f240149ee4b084f5002e134a93cc6ed00c549de0a8905ca4eb1df42cc527387ba48ca938c51705fe027a937c03724db159c261526b843600aa934c5c1023d499e2b987849217242c4d9526584461b34344526389ea133a930c15121d9497e00d82bca4bb1a743528784a4b7175440552598f3e1bcc34086a8a4af20ac44052558d621382919c0412465494e80885c10242004446a52518d6a1372927c28100c549360178072a34f148c8d3524b806e130a924d23b0421491e27a9136a48b1c74921c5432209490617f834ca47f0124045523d8616027a91dc10d021e0e62902c54309d9480634d86c30d1147ee053830b0a96027a8d7c98306f5463e0248060a307012481051798a320af28a0c54500ae43a2895c54500ae0282876c0b901b9436e2e585cd0d3a1e1286bc6c904fd42c602890a58b0a136a4c2c191130a427e005808aa0331b1c2774ff180ae25827dac05109b536fe2a2805701352cde024889f202640824d6c54b22fd269e0179018934b151c8bc49a18eee47ea4cfc06b213d266603591ae932301ac852498f85a648ea4c6c54b2401262e38d91409017151c40549898a96460a419c5471065261603790b092f71edc86d49798b622cda412c7b71fe11b063db86c08d7b1edc35e46bf8f6e1afa261c4b30985130625984c0898b12cc262458b8f72162a3e2c7b30f891ed63da882490471ed441144e1896a1382091c06f0245046e037811a824301bc090411f80de047a26cc4b509b1137e25a84de89bb12d426e411d80de0472047c06d011d0d961a8836486d30d441b4408980da0222045c06d0115136e25a84da80e701ac039407780d601da03cc06b00f125a60a8920491a725a4469496d8a96463a4b5c5491b7d25a62968fb492c3150c876491f8a8e44aa485c91f121523c648f88f09193247c46448c3923e230a481c999120522e64cc88b8922726644b548b5922622d247fc9a111fd00564d0801491af268446b4959930a25b2473c98511cd25364d389888433269c10c4889934e22224a5c9a7134924ee4d38968816b26b405a48e9935a23a21d8c961076124464b08910927325ec4a6488b9322222a49bc991129524c64c8893091ab267c46a4887933e221a483c99f12b11dae4c7876a9207262c3b54901931a1daa38bc9790e2d142e49d850a91ff24e428548d5926e142a1d8c90707610dee481837a917324041bd48b791fe0dea10cc8d5043102d645b80b4911322e405a401591120052445c88b0029221e4438014a02f14e40369016a1671eec85950d188a6434284bc7bf212d434e2ad90d2a0db1ef483650938786424a83ec4b721ad41063df907c8fa71eec3e94b3b8f762cea7ffc7bf208113ce25c84f289d712e42754ff389723fca41ec7bd107920de3de88368abb12ec2ae47d18f761f423e6c7bb0f99133e25b84ce90771ef441d47cf8f761f3a36bc7bf0dad1e663df8ffe8db71efc36d46d38f7e1b4a1cec79907393fee3df8ffa8dab1efc36a46d98f7e1b62278c4b909e113b625c84ec8d1312f434444cd896e133226ac4b709a9134e25b84d289a312dc2684ff78f823fda2cac7c10b2916763e0859c8b2f1f042cb459b8f82166a916c4b7245925962a58964a0d31c048345007896e401a91dc0a705fe068404f8519164948e6053901f80ae151480f495f92f6257a91bc025056604ca91ac2d3164948ce1cc810f06da036a918c923112948be169825ca3ff0a7412e48a180ea22844d091fea45b011429185750d4a1352915c5430a41141e2e68506a4531a1401552278a1a145c305522586062f1a911c303073125f64b0897ca4431a6434f8784a43f12dc27e84d0a43b0b4c17f821d05762c9428c872107c2027a86fc4b721bd439e2a485c90cd2439a90cc54b06161d0a87fc54b21fd03a6020825c811b014403684b5112a22b4497806100c6022c04684db01d211441339018a42f1f94160521580da225445680610116481e081817b0411437e27e90dea3fb1234184834ca22f02a42939116a03343f403083ab2031416e29180a920b5) (q (ReplayFast.packedGroup 6 0x14441eb8133004a0b02a35c04f09b551a632985670a9e431c26154678282519601b8072a8c702e41eb8132a8c31dbc3e74b3b8e0a2cea13ac02b21e209d41cc47e38fc21f8c290545f802e0084130545d863206ac04f545b896e148c29054598a4e05b4305488d89662232a2bc71d246951563ef8869102116463c083930b221b6aa29c455227107860df81c503c2514602b85450139513e3ea8822a89b0ff41b3447f889211fa370d44d17aa2f4c3708bd0a89b513437786e918f5513663f86e318f9512e3ef88388c8716f43215449a5d6460aa23c5c90a8e14828ffc045043a1a8c8ff54458a961d0a984c075001a4c22a21c2ff0e3a152c88091fb0a4200840d09440a01b20ac8065441a552448290ec98f243950fe169821d0a3e173c2e68b2505820bf489c543d85c20212a1dc46710792f6e01e8bdaa873238c47d53b7a76e417246fc29311be1a52a1bc5c927d950d62e7860a91bf24ec46f54338a3e182aa18c053091d50be33392aaa85b00ec0b98084a8574fec2a754298af6499aa13c5d5284b056482e5423807e1a8c14e84d505c2096c06b8084a843507485f93f4a83f452c872541d805e506e0a38072a8334fcc2a750d5905619dc86a52ab8a8e4aaaa0bd2a5112550560a085c10bcd417e0a8905ea8271eec38454118a9206b404d540f894a50360d6820ca817011435184d4a81305ec48f5405a41e5014a03c93f0a9d5016027889f114624b485a84db0b4e0182a01c4a5069d500632d93ff82fa4ff629993f70a9d4fee45a8944a7f302a482753f7927a404c91f53f58cb6153a9f9c89d12894fc600a8889116d4f9e9f384dc9ee314b47b853339d3639348d98f789c8f14cc7234f6d8a5a00bc9998f6ca7df24c44a04f6d809e22544978f6ca36b46d42f653ed8a9218ca7b8c04f00e6227c451892d216a3db626e86e71bc93ce698b91869daf170447f4e478a5a14bc2988ed71ee23ce47238f6d27d706b48fd53e9814e47ec18590dd093e0a6c1a253e78dc64092278c4b90d0a1a0401584f109de150486953c189724f029f2c5d503854f8e12980dea4db00cc93653e19246130a063c60b0c22199c3f088130f4a1ea406380e2a15300cc29c923f21521312947c03f251d4f0e3d693c2a64b1c7499253df816e0e629eec4c5125224ac46d889d0476003403153db8fca44e29ecc0312721406e80d823aa06340c411d53d78066159c8e0895509854f3e05293cea7ab0a041a453cf85ae4f3a9e9c89d00c54b1e96384c4a7a306dc04d53cf85fe020c04e8513279b008415e53b18ba64ec29e4c05127914f2e29f808aa79314e4045450b9262142a8a4c0332292130a4a9d1c1129e254c8088925023a001426153c7924613129e2c8b526ad4a3e05c91d3251e43629e1c25306ed4d7e084935ea783150c8c453bf85da023a816c53f20594ef6293816101014eee1d187c4a773183c30587a70fc21e12230c7eb08c220da9dbc45f02654ebe9d78084a76b23440ec523d814a48f29d9d2cd26ae22d44ab53b18e4214829d7c2d7015d4eb62cf84daa75705f491f535f80924d7a9d4c52522854e9e16b8084a383159c8e053a58b0a188a9d1c5bb11a9252607e859a8b6b130c4a485b4a7431e94354539f8a762352911c09b244602729b6c14726d94e7618b83190731480e1869202a73706dc0dc8398a447118c911455b8ab61662966c64525994e660ae9397817204ca9cac02f27274e342075391881e013c945c53525154e3e07181b126994e3644a938ba41e49329c2c0dd269a038a2c7c58f0ab9031e2e48041004a097c1ba80c70c164e14308538981764e1e2c6855ca70b199c9c1c7e110254e0635191a6a6ff0924015537d816604729bdc37f037d4de60c085c502394dde029805507314dd602285110bb2175c92e84d4a4a314dc9284905836624129b9c26920de25ea45dc5c102fa047445d81d8a6e301248f9536f8b8205f445f811ca6db12d499e536ba30e40aa9b4c63b0c664d9e4158676a6cb4844207536391da0bd29b0c04106ed4d7e0c3864b26bb4d5c458c1d9227e22c29adc89320264d5a876c15d21d94d6602d8398a6af14f40c3808aa6ab014429c817d02724d4e045901500e548be10e922ea6a30a34812534f808615dc06e80e301e24d361db8110a69704248c75335a66a01ca9a4c5470e3a1d0a9a3c71d205540662a19018a68b028c82753439156018a9a0c2c900e94cfe1118688a6331e8c98c533d8ace267a99dc53d0322023a99cc0db0f5e037299bc7e507c143a62a590e8a203152c8805335a13a1312999d20f00e94cc606d80dd0f5e0dda997c923257d4cb626e82e90d621d0a995c93112a54ca64519327a16a3792992c31505854c8e36a87810b2d4c862ec83df02654c7e29e9182a63b4a04455805e920714f4481531b843e1b14344531987721f3a98bc0bb0ab94c5605682a7155d4c4e012825ca6230b2414392ed1bc94c3e26e909b202d4b4e969806081cb08dc1b080df81ca006406f530d85920a1c985d1152613484487e5307858a01d2982c02f051a4b1491890fca607068405053018bae1e1297fd21100e94bf605391fb061625940d581a721ba3fd424f834ca5f7013c017889f114624b485a892509ba379426284c325f319e413486bf0f2e4bde4b8893b0d294bd60d09276a5e7010412e802501b9) (ReplayFast.packedGroup 6 0xd6c1cc549b8a3e145c364830f0e85320e3dd851f0a2e21d4433896d0e8a1cfc18783010626525c36381c52936320c1065497861e0c4c1cc544382de5106406860ca66b05bc24e880d0875465e34c86c3267d433640487a11c2305a43064c8585820c04173407b82d201ea4c2d011202614f44c2487fa012514c43f4c37894a22125e6c0372669161e1ae82230a0d0d465998c8680f701eca21807b04aa071c24e880d0422082c3068091034e15e440682d505ba0b6418a8b33058a172c2e48517107e321c1ad841d0a0e165c6fc9045054e13f46428b3506a237cc6ff8dcf0b0a0a345e643519c2616a4323949d0fa230845e78c3718a21ee42c3839b06a252a2642d045190931be2c28c6e990b145c2e585c90c1a165c6fc855f190a3842822c51f0a2e1b0c3a14e1189fa44dc8558f9e9bf31b342794c858dba18342af84fd215644dc7a08c718eb63e4259ac4fd1c2237e42c2949d1c012cce28f851709c31efc3de874884ab0c542e585cf0a3e145c15e82bf00420d74111809d04a207b4954880d088218343d7850720e61eec43f407b8b9e138403d8b3325521274406844118e20952599c07b0b92173c27090cd0a3e0b04012801b043a09549984b3196623cec1668f0896630b2c1648f0e849b0b1c6ea407b80f617242e784e116620934642880916661832126c5c90b9e138403d8b31219a006c1269121061e0c041514b31a19a4aa422f82d905aa07141c982a280f713842e785c90a3601ec5988b3508be0acc95381c4966b2cc403d84e1190a202459a860c990b173c2e4851b295607141cb80fb01ee321c157802a966b138403d8b310be62cce59987a111092cce2e785c90a22146c0f6849d0922129404081c501f603dc822802a966301ec27085cf0b92147c28b825525520b0415f835d04460c4c0e2839701fa141c404860d0aea1e846428ff309ee16a212ac5cf0b92146c24e880d088210f430683590f5e117c0e2839701f603dc8cb850680f7173c270851f003601ec16092a9093a2034638844080f7006c27085cf00f60b54180944080f701ec24e8c83042101ee03d8255166613842e485cf00362cc40e280fd072e0e2c28f85172552448439d82e71fe64cfc0228507101218343d08b3480f7095459984e10b92173c00d8b31038a03f428b807b05ba00fc10892a910d621bc8908c851fe62cd638484f90b51095627085c90b9e006c59881c5072e0e2c28f851704aa2cd428386810e860c041588c7500760b9a63ac49d101a10ec638c0d90c192cd640487ab0c192cce27085c90b9e006c59881c501fa0e5c1c9838b219a147c28b874506022ccc2f9880d166a01eca4982e6811301240444b35842221d459c4b338a3e145c39f85c90b9e4334306887b0f42525c2834b3188c6117c89045a9966216a459985a5166916a62d485a718e92cc66378b310b6231c2a56c07b015952ae1c88463190d52a6191826717ad4eee299808e990700ec05644e1990618342bc84e0932f1e3c9dd4981932e26024d1c9091345529e37886e718fd42ae01b90ab0985529628f851729431efc3de873ea933191c734549580624b9a6a8c51f0a22021400d82c099cf016427744e1841613846738c830b9e173424e94530922128c104851f0a2e21ec3a187bd061e3544a4a82c129325284344850706be0d64a51c04101b552861058ce70946124443d87bd2932095412994a1073202dc06d52d580664b52a50c35f01b5526643d87bd0416127425284910946082428b82e700f65264279801f26615266a4c949b8a360e2c02e90f0a9330e6405b93309aa3339c43d87bd0b9e173424e9453094a172c2e4851f0a3652642ce838b01fe03e4283822305821a2401582551aa15266673887b0f7a18342e785cd093a514c25285cb0b92147c28d85172932434c2cb838b01fe141c277822305821a2401584c904aa12c2a4cc5cb0b92147c28d90d30b2e0e2c07f850704464804160802b1aa301ec1734ce78a3e145c437873e89c3320c10585cf0b9a1274a2984a30b9617243df8c87190a13842ca86c70fa1138610584a31906173c2e6849d28a61efc6438c8529360ba435885c92932141c3e886c719ce52846a88ccd1abe405c29c80510b0a22bc49884e0a943311ca4fc6471afd311e5c68bb3022e311a673cce719c2337c2c2949d8c8e31baa4dc6f90fa152663df8c87190a525e36187d0a923404c80b4c87a24230241ae8506990b1cec43d4c838416147c28b85f3101221d4435873f29222ce659c8979190332042d385a31909320664185ad190d25e62d789790b523202a4ac51b004a008400d810104e9524e02080df01ba0d649ef4c7da9261bb43788c7ca9272f543758bd0a9231efc2e585c90b2e0e2c28386cd0b29510e2e685cf0a22146c28b831528865244954913d2242006c88c54918416514c8bf52a5a54a227aa47c17b0c65427e84f811ca91b40ec2f3548b8b7a14bc47f54899146483c492893f0986153c2af863d0c19521e02884dca90b51c488a46138c8e153a306c60d0a22184aa41c6530a9d520601b941aa8ff44fc0ec547d903e1892a3dc3c1055151e617f8499069517ae4aa85eaa8ef043c24f8210a8eb159ca39c4c312aa179aa38c02f0092460c04590fd00c21144073831f04ce269aa37c36b01b522ce45388b300ea0004045546d8a26)))) (q (q (ReplayFast.packedGroup 6 0x2c8ef48a1809222828e5c10323963c0405194591ce23f542e485cf009214cc7f48ec5032248fc45790b523bf469c6648fa2a397040c7bf8bff0a4e00ec0b991d30c16038c76285c901663fa49bc81812022232c0ec864f1fa9433e54885ab15152fe629184d4965b05ec12841d183a205a43d487a701bd07463d487a703a2037a303c341095907464048f0117e2203c7bf87a90f4e1e943ce81370c0217dc30390cf1e6a469c0b9815d1f463864762803918a601e444f88a3114a404485a8925227e2cb40e88bf89b3714b46cbc6610a9d2fe601c91f1008e002c024804f17f24de47388fbb03ae3fa425c854502f602848998637062241b20e8c3630072365c6cd83e508da4b148f8800b009601345fc811b11fa07444c9899716852cb68d38fa30966267c5fc8b2d0b562caa867cbf10f521e9c3d29045808203847abc02504bd3cae8248e189d233cd471fc2db04b5357e024804f1ce23eec6df817b035a04742e28fe899c3140c08e4c53858a0b3412d8f3497e320243d487a70f4a2fc46294ad187ce2b42668c5391f6932163aa8fee98a7469c7d18033190a22549078c52999b18f4643c5330a9d32165fc8bf698a7037c09b817300e638625fcc0df02d204247804bf1901e20243d487a70f4a2fc45fc8c23a34e3e8a034c06911452fe60818f7f17ee224c8098bf9183b307470c8145027e3c0476281e723bd30765ff8f010402516405185c90b9e39c47ea8fe91d8a14cc603c191247d2ffe09d91d31d892fe60818bf7216a250444c913f1126404c44a920f00663dfc0398e1917fe3f54780852717f2029473880490a66022c9ab854f02fa3fa431e8ec50b9205843054bf99e02149c0818f6102e62fe25ffc20128b2028c2e485cf1ce23fa44c28ec497f311cc0ef863d0c9e182c2e48fe897ef0a040334bf190121e944078f7f0502040c3d48067112a483c8d38fa300661dd43b690491c3201cc0a28075026e04fc78082cb080a0ffc1668ec5021a3d845688f3501720a54246923297df0b3403c4bd58a4613325d8c17501bd2d7671b8e550d1e39b259dc52702ee021259ac59716712cce92e8aed808a135248dc3ff080a0fcc61445878b0e23b45ad83e516bd23b62c383e907de2fc243fd4a717aa1b945e946cf8092505c03145f38a5e184a2c3cb5d17de0fec5fc444386b60d6499a43519662377a148c809239509560b7843c848309046038bf707ca2ffa120c24117f20fc45f8424187d60ff45f7407b8a3e090443f88090b0e01ec9008d5e80f721fc40485f3190a090459d807b0a3e145c12a81ff094621aca52873f0e8a141c366949709f203d45768af70b422bba12ac07b10fe20344048351176223b42fb85f3190a090459d81030b9617342e785c90a2e071c41f8723041a02b418a825522fe2ccc64380a1058a44e428386cf0d021b3402380f30886414c2ce84f9183a0a4459a88a1805e22821a8c5cf0b924aa4a558351062a30da2c3c87f101a20245d888ed0b9a173c28f82e7123652942c34bb18b9e147c28b83011a3a0d4248dcce1057923b643f8809101a17dc03d851122864a34288887f0bee450c9508809101a17cc6428241167601ec2e585c9038e0434087803b20923fdc88c80e303fe079c01288ed294a525a476c5cd0b9e172441f872316664484643850722721b3c8228681088613fc1518c1d17620a4660f8b3d04ce0a44147848305ea23b448d4c1f98ae314c3778bca97632cf45d88c1f050e0c8c78f8f2b0c8e314260fce3f1d2206447ab4c1d983a308c2d08c1e986f03c40e24bb580664a44664487f80f6144443f8bb503fe413a5dacb3b110921fe59d887f17671274442487f80f62cec61b85cf0b9a21fc4428491048244f418794a524752ec65d98bb50b4a2ec2642c577199a510c120807b0a2217dc40490cf190a450c01f84d50d521de43408cd1190f173c28f8517190e4ac68048748a437146c07980ef00553346189830f247532161208809219e510c2e585cd0b9e147c2888517190a135466894a524b9433e28f91971abf52942834c85901217342e7851f0a2e006c0228c850f7e33846438d1da0121d12670c30106260b9c89c82c099a31aa41118681190b1cfc3a190091909333659d807b0c1a07d4442424186be0d641208ccb82d215dc02180e284831dd41ad82410d160d4418a82e900f6040c2e785c91996350c6668d5f19c200cc02492b09997332c2998049204222bc85a8cc91a91332e6658cd1006614bc32384c5218e153a664c03300c131d601b8074848331d414085c90716173c1c3877506b60d4418a81c506ba147c16082c506020ba41c4837d06be01ec081851b054647ac12080ad008e019c44d889302d223dc809820d08d60cbc68e8cc9219b14cc8104c7586b2486c63a50518a660124867902098eb144403d835d0a3e0d6c160877506a20c0418a838b06fa146c866804721e231d417394ad20a12ace3788ab298eb0d6c0b78c74a19b01ec1ae851f06b60b043ba835106024332958c06111564cea866c1031a9252bc2af944305ce05b4641c35906be4ac259dc07b0206172c2e785c90a3e146c28b87bb078a43342c38169021a1f447fb8c830c1a157c2bb80d3018a035401580472936527402e86c725361d0c59d86ff292e097c6a494afa5a600cc0188d06a93b147c18a898d190e) (q (ReplayFast.packedGroup 6 0x24fc0ef8efb169b2d347784943826e372c7098dbb03be233446788bd216a4de40058cc888e30874130446fa33a0b9a202c10302e6469c6f8813707de3b8c23b81df271623320cdc10307de04dc0cd840503be233489f920f128651942378470967f00cc9a5446f88de1d740b98dde88e305cc701446f8a9e14ac29985310a5a1d5c23781731b4511be0528e171bf6385436380570e122cfc2794405820604dc73e81731b96519444f88a3241e404485a893f1de202ac2028cc9008e002c2a785030a62047477f817b06160942202c75d1da5066e30a813708e211dc2378e7d02e6372ca32920f127e228c85a889f2022040c77880ab033633240058ce10a9d066e67e8d01010e3324025804d03350fbe09b8edd234e05cc0ae8f691bd23a6ca3288a3114a42d489f81df03b22e140bd818102fa3de472685491ee63324023875101420c2c7be41cb818e00b43d487a70f4a202440780df02062e7c30585c90b9e469c5bf83ef1dba3de474d865103022e5c09c8de90396077489f8943169a3dca0e5cedd03963dca1f7c7a90f3a1dbc5ff8baf17ea0fbc4308c310c0e514c5f983f318550fbe3b783fb07de10145fe8c411fe644e25fec60728a62fea5facc3d07f61014630860718292ebe3d4879d0ede217c5d78bf510ca30ca5fac60728a62fd41f98c2c975f0fec1f78405175e181ca298bfc975f310c954907b175e319c0e6861d1df52ffe5cb86630c923bea5d0c47718452e5e3d3879d0ee62e845cb8ff70b422e625bfcf691dc63e647528b7f08ee19440c08b83168e11648e54b9f901e20243d287a70f5200b40638523173e3da47718f9116fe11dc3328b71170612b4303834304b62d945a9822f1e292e7e40787a50f4e1ea401680c70f3a037c29385130a22040c3c380b1063a2ffc8c9928d25222334467920f216a51947018cc90cca01345cf922b00cd4a4623b81030cc6077a946cef11b9651945e688a3216a019c664804d0cbe48ae5d08b7107461bbc11991d1852650e41b45193815647447788dcb006604fc73e905d017246cc04a80e31df6006c297864d2325474623b813b028a380c6dd866520ba46cc0bd8e1303ba14bc89f8c539286153a5ffc0ab010e3b747b98de900661994629813917fe3a6c999801b20ba14bc04a91938a9e24fc15e920f260d314e33294651742229489f886103bd031e3d487a70c02031c06f4c2388ea3b4a5c2cedd08f23cea5c0c7750eda153c29785330a621d5c3ae8fe51cd23f9c97e8f58969b14bc2a745ff8e3a17c625c922a839711e40e58f3b014a3934077c0490a6648fc4558cc8818f180401687a90f4e1e94404880f0f3a08048d38c2301de3da423b80c71ed23fcc5bf91cb16f9031e016879d101e20243d287a90c0217fc2f887a70402469c61180ef1ed211dc7f9867509ee13fc8e584b90a82314c5bf8b6d169a2e1411985211e2a01040634b7f828a04ec6f891d31d4903be3ce880f10121e9401686010be21e9c10091a71846040c31e80ef1fe619d427b84ff23961504629928d16fe138c3844b7fa3a23dcc0199193119e42d48f880491cc246cc75a813b170e2dfc2d08b80a32707740ef817b0276464a8e8c5410ea2474438486c720da18ec019817b03ba2334467913f117a42d44a191f10a9e002c02485031cde46cc761813b02394a3623b91d11ee5477e09c9464a3a31d4438486c71ef9307e02b854509d930762a1929a81df1e7440788090f4a1ea401686010f4e08048d38c2301de3fcc8e58c1d16fa47440a2813b183e1c3c70a91d31d81474660f870f1ef5307623b8c1ca3970ef4255517f81ea16627f9c38f06fe0442077c201101e1e9c3d486010be21dbc1e08639071e0e4c07880ef025e038c89c801b00820a8c19f83390575308e1008ee31de2080425f8c2309ee13fc33a854118a61c243638e918ea23bfa629c6fd0c722cfc7f94c238402040c31e8c230502019c85a89410a9e1d5c3a8852d1dfa3bfc9518ee898471c3c63e8efc983b1c3c63e8f7a97ff04e48e88e9a97e31d7479d41d1846208cc209402d983a07445f8880f10123dfc3d487a70f4a1e745ff8e1918a600b47ea4a8995222a1c2d08a88805b00b431e810300ea228c90790b5124a24fc030804f1f76308c262854f00ce14c43768fef1fda357e363870897ff00b42ff860117fe3f52016c02d00662fe47d14bff8c7a040c7958e7117fe3c04100904e97ff3dfc0e38bff1abe02947b084ad08e62db45c28b4d04663a42795c0490a6638fea0c80609abf38fc5468a7f14f208cc79a4c1d83a22fc440788090f521e9c3d28c1d1e5620247ea87a50f4e1ea44078f7f17e207440818c1d1abe3c04629802f028a228403c8e711146229485a913f00c2013c7dd8c851b7d357e8248e1918a600bc45080751ce2227c4519011216a0184005804f1f7636fc0d08ec5027e357a60ec103239630747bf8e191e0205140178c5300f2228c85a920f127e229489f8fd51e02386405880ab005e01840238d970a623fbc1858251190b05ec33081d8983b38640178f7f18a6040c0f981ff03ce228473880a71faa3d8403a889f1146404c85a8c1d23be182c28685231f4633240338047050e028479a825b056245fc64251df9c323dfc6298fd51ec2477c1e4858723b232128efc5cf1d8a16ec0178075114642d444f90110242) (ReplayFast.packedGroup 6 0xee63d183b8a9a3116425543b987721f42a67c3b90f460ddaa66c5391871532e2198610a29f453c45254c985d20d32470c8e10525531e25c84bb22fd270e4e1802aa98b219c81150bb877e21bc85d54c38342054c8ab8081003e143404d54c18a3e518aa5fc7a10d5d52f641781af0c6d52ee45a8962a97310b425653a58b7a4e92a5bd4271f3152d67b482cb1be12cee16e8b3a82ef05dc9ac5341806a4d02a59c07529630b1489451d1901a12740b791d0a95f203c3c254ad83221b3a9a1d343250143ee2e7816321f552ae1b8825aa94f1d547d0549da01218d2a4dc3d70259518e0ad9462a91f015c015548d901a311aa1ac15920994f9e1749166980f14f460353cf89724592893cfa102f606448938f98a6b300f49ac53c58f0a461c25e9446a72705dc293803b05ba02129c5c66b04154b461e492d0a6c311cc6b6535985ca02129a8c3c105454cee4018784a66b2504999d0b5237d4cb6018840ea60f151402b8dbf09da05ec2bf8622a5e30b1459252cb8e3a1d22951c57f09e549460289250a5370c2c0529450a5231474015528d86165142619c2d71865497ea0b8060a45705ec081820a95f31fd440b8af8a41702e493b85d710364ce42be80dca3a30dc4220519392ca4fa28c8c0210d5613ba8bcc03126a1442e29b8bc0a20f1b4c36c877b1812466c1c685d5227142b61198f14a0e3182430587730efa41c2853c2bb004a04ca82acc3d07ae02e428f8132a04b040c0334fb5809e409495a92509db302f40cf812e9abf0b74670c16b00fd319e1b8825898bf0b645924c5d80ae406262dc15b2365311e0b3849d08811b0613486790d81310e019893f127a2504491892d216a4f9c2624c3d87ae0afa5fec53917f930ee33081091e55240638a890098730144809892d265a4082619c0a505fe30cc0418017003645e404e4c3385fe1434289925f279d30b68588051278a24d2611c04f0b0a4af426d4c158b8204f408e4c13828a01e2605c03309852ffe32f854e97fb24b480980511f6a022c2bf948e97f716b46644bf580924c125f8c21d07ae0b025e0c04f09b92ef60178bbb828e4e4a5dbc4c312aa17925d7c09b041e014c02a90f29743051c9eb4b9f81fa165a5cbc5e912af4b2c4ab4b878baa1634060855c970b05044cc4b83851e43f25c0c0a316ff06b46df4b79a14e01ca5b8c49305360d3a5a6cdbf0c522bc2593d48d00ed250e27a920a8c0f00bc795405980b24d622fbc0df01721e8c1dc936101b9101629284ce87df0584a1a41cb8b921504318419b9eb6357c7a440c7901e1e943d4802d03360fbc3b987a7018e072c0b480df020610142fb810d021e079c0ff8037097e01c4404865f0c0e1724305850d0c6618dc8bf8943015a2c9c79587511cdd2c9e28687750eda20cc1cc805b0da20c14277910709fd250e286876f0eea1db402b89428bef00dc32f8f2b1c9a029c5f84405901e10147b944e5827e2612202c19b0f4e1ea40b480df021a079c0ff81030f3a203c3d2802d018e0fbc0e584050c0e172482f860b0a1a18dc75a9009027e2de45c183e516e1101601b8405014e17dc73085c920be012475a8061027e4bc2202c1690bee3d342e4905f08ea0b2c75a90ab027e16ac5c341cba34e05a47b480df020607fc0e5802f02d2197c7958e55014e25a47a08ea508ea04fc5c143ef8336031c01687a90f4e1e94407879d0ee605a420283ef28b202a42e481cb09ca19345934b2f807e1352593c0df234e04340ff8f691e82165c59344e5a34e3e62202c19b02d200b420284e50cbe380a272c19b02d21e9c3d480c701be1014019880f1bd2079c0ff8103021a043c404876f0eea1dcc3b686070b92417c3058dbb0a1a18cc31b8e0322fe402462384e51e56368c4a1d10b014220dc18b83988c0f1ea43d3879d0ee6165c5cb894307f630f461c85a1187510160cd87a70f52037c0f381ff021a031c016880f0ee651648e980a3015217242cb84050bef197c3248fc8880b040c3d3879d080a17dc3038e4d1c822c9e23a894398c2316c2d08c5c8c0f00cc024819100c23f2485a8941170117de75a8e27170201244a090b5199110165db8bbd0b422eea1f7d1a71be1072e8d38f90833700b40cd86630cbe3bc20cdc1cb005a1e94407819b07de042476e419b8f3a203c40487a50f4e1ea401680c70396066c3c38405128617dc2568b268bef1e7440787a50f4e1ea401680c7039620240cd89430f0e10142fb8607164f31842d78c5a8bef1e7440787a50f4e1ea401680c7039620242fb819b12861e1c20287f10ede2c9c5958137234e05cc0ae8b41165e2d0c5a6833b28a60aea5a6cc31046a317a5a1c025003603825a0c0411db20982597cdd51d0e3c54a3288a5227e076c0bd818102fa3cb471b854905fe18dc050900923212cae60a85af18152c9e09b91a702e63b8c6e59465114e24445958c030826304c1a1825b178208cc7654943826e11dc5d091a702e605747718dcb12862c9c595c2cd1d960104238494392862f32593c46b17e6305482a83e520122fea4a1c33f208a3b2c4a1823310c230f24a1c86117c910165a08b43165610144308b2e880b0e8c856860706760d0c18e8b23164e2c7411782670dde47420cdc15d02e610140cd810307de04dc4a184771df6372ca32920f127e2d324a1c13712865194452920f227e))) (q (ReplayFast.packedGroup 6 0xd7c1ac80e0aba741247a955d18eaa364aae7c5310a5a3ee2ae6cf5b0e9a3d7aae5c17100fd57261b880e0ab8f2034333860c8fb71f6c38b55c58af21e12ae1c15b0265570610e95c08253027428a85190a9200ac161809901ef03dc09455c185b2319aadfc1812b5556f616c9128ab771d6c77e55b9920a448a4a9c5670b8204f44a955b78eaa1d6c7f555b58abe1302ad9c7551c2d56c63ad8e14ab5f480c895447185b211c2ad6c371176156ae09d9180ab5306e4ad3c31922553eb60ae91230172038c0d881b31f5956462a29590aa3f434c015481b8b82206aa65c82b12d951b68e981590a4e173ca1694cb2a3d45ee293917a903704f42f340bd81e202f440d50d78442435a131c29704c52f1e2e786108d931b245e35155830217143114d5185ba0f5c0af946d1aa2455404255a58172056406e55a38172056ca51558580de5612a7ec5d529f956863508784ab3f4ee4290559d82c61832acdc3d7037d56660bd912a8253117c09481beab2f056493553998b9e4e629bfc47703b50c1e183809f08b20d2a12bc25726fd4c4e00c9312961f0d641ae826084b70a6c1b6825a961b2c343728b0ea7a3014c9e855958b8205042f455938f7a1f040d6863aa447029c02b8dbf034e488aac8c7bf0f82015c27941ab814e0c1c0d5809897ef0d3c5fb8210ab1f12642528f7eab1b1efc27952cd828e4b32ac5c53728d556262968c43809e310aab0d56129fd561e29795858b8a23525a0c3711682096c5fbc10317ed560e2e085bd1d615456a8a85e8ab030d7c1ad8132aaff010412d826105020094a5180e30206157c0339231181555f604d81b1244555ee0bd881d0c49453e31e9226881b01e48a7840c9d73055c0d08eb910351ad635a910aaaf3173ca3155778172056c020837101c555d62ec930088bb0b0422e82bcaae706d489155718a5e51a2ab7c0250259526e0b381a1293511c6020837108e1068e0d190a5246555b62a481ad013d55ae00e802904b155a63d68376a5b3437496c55678f8203f41cc54138f7e504aa79c1672476081aa54c3b329a151264438892a18f13148639526a06300e4818520b82a2482a3bcc3a5295113c63bc84f0a6df14e4a245253827a4dba45dc13d117520d603792528e7b20d439e4c2d8f2253ca611c5351845246e29c8c2c91db246c47655658a5a4fd27b8c02f1ee14a3e9478b2ea55b151c95654f5806647c2843c3a3210d52f633594bca9d7214ca7550b18a7242c2609c02f182525e6081897880f719b403d521d814e4872a11c52528454b1601892c4816b0d5c05a421986aa0862444c3571111242e22c890aa9871b7ca7a54878146530a371c539290d1b0637186c097e30b645f84df98a8637e28cbc71f232d510e3369442a3ff0b4c8ff545d8a96517291ec54b2479496e0d2925a92f71b8c4bd51098a924422a16c527285905de2938176a9c310aca704405807e1012597c525165d4cfe38f933eaac703d485052018e324802869c7c121a5424e3cf909295d72c545758857162d558686384c4aabf03c40e150fb834643eaaaec4570635556e49f95598cc2321aaabc5bd0c4555563978624a1334264312502f817240bc24c815128c60f5c16a851f24d60b0421c82bf033e008400d836b04e9554e0a08352aaa3177c2a752cf860230f2847c53328d10d4e1ab8353259d3fee847873e8def1a0437b8ffaa8df48eca37549b8172526aaa7c63d0a9d55362e4954b8cd2182a633c04118cd5526351907c97b714945ed50d9807e4362891c15d224542ce43990b2aa8f013c66455458a5a2f02aa1c5cf02c61842817c155205d550616a83d305fa0aeaa9fc3c50f9d54f62999482aa7715042905539825e145c04d5537a30a136aa9ac53d2a670ba48c155318ace4a52a97c9211256404c44e9470aa5b012490a552b818600aaa94c5ad1815549e29786410a9d53fe29794fe9f5b42947d6552580924d5aa91c15d229145a625d9168aa430a3c999d33311454d6e024935b23e1547e293942d02e600ec05c85cf23a6037430887a9076e0b6c1bb551d806651a2a8dc047229154660ac80b92291545e05290fea1c7302c49389252072250487155158a06153aa89c159236554469f39016a313533444945ef896e15bc2f79188aa1f1c841f0550d8a5a00bca028074a7ab0ba49ea503f8e3a40faa85c62b1071487e021921ea0bf175482f5509a16a2504a415507903a1cfaa82c04f1075540e027889f125a20ea629c5e70a5e40e46294b7f814e2dfaa80c53327ef4fdc9fa52a9924224ac809889d20420c9403143ef8a4e0fba095c12b255140c681884c4a9ff193c2a754fd817204d2a7dc53327e953e629e808aa9ef157c92553d3a7a624aa9cfc5bd273d4d760c3935ca9c7268489c490b83d2472a3a3c44f0fba0f3c48588228e831d1c28c8740a10f538c8438996a4d702e409650a58972016c935483b8a6a429239ec83b20f6116c21e47398e721cf429054578602515a3fec7d90ff936b63c887d90ff536a66d48daca9eb09ac3968824a9e710043fd54f18f161bbca77c3ad0f8953b607e81c4a9d71e2437887c4a9d3099c14954e78f2a0d9aa72c91d0ff5538e3c78364a9c30ecca6fc7a906ed537643a83bf2045536e0b794d4a9b3410c12f54d78cd2082aa6ac80d0c1d4e360178049271a018aa69c2e9068d) (q (ReplayFast.packedGroup 6 0x6b4ad4859322560c5c1cc875d0eb6386470a866b105643cc8f3519d86220c3401580b70732098c1b6919cac7748ec06e52b1862a08749589128ac7305a4020963781ba4294087923b063243bab1ac31522551f261cc82630f921c223edc033033612fc2598cb5196251a470596351c26191c2a7893f127a25048e68923120e42d46fd8c0b098a015c2a2855f0ad6158c4b481691b7656142e2867b0fb6385c38a894d2c6e2404143806300ce012c026810b0b4622dc0c98622ac6f12fc36e828f258a13fc0338dd509da040c02090d301b91f6e2e2854500ae191c6588cb50e4657f42bf87db0c4158d601994691c1656cc0d6891f2c671d7470c5631a16a40a2b17c6b1255958b624a820aa1d71524875562b90d641b27e5c1a11f9558a6131919cac4f203444242a584de0a92b0ac45709513546a348e0a8337066cb0a8d511e99589600591f09aa33544778561d925a54126a8d61d1aa1578e495889d2bc535467e4864b02123544790828700ce225444c8923227e49b47e0942d05ba3dcc23995bf03ba3ad49ebc17b224535466a88f7322f63f042de814927ad35460bb8fc10b7a4f5c09e8d50abc7578c0334d519aa23ad2b11c7ab0af958861ec8784ac3f0094a51561d9de20424b0e8f21050e019c44a892324da3f04b0f81091e420a1c0338899227e226c47b85490a4e1724a168173058a4e4c7b9847302760cbc0eb81df05d205ec31e912b014250dc305805321415876b0e961faa263ad2b0ecef122f63f04b0dc13d0b824f5ab0cc585148158560cd8e02abc70a04ae055ad8082578cad6561180c2018c08182812089578eaf18110a5630b64958912089bb01047d643c582220f1457b419b83361372b01c9251282184a837c97b04d2041c83753c585d21d022a6c80310124f120cdc54d1da600cc0cd8f5f0a621984a34854f1ea624fc4a08527117a248c85a8c0b23e2157c005946d285a05cc74996031eb24de409d82dd1e75580e2e4860b0cce45963a88f608b6b06042e28624833715340198ed3097e152c08486612bf23d2402b819b29fe3d64afe857f0b6a45942b38f52a2cb12e42939164abfb13b427986c709fd066e76991e32bf23d2402b866102123c242a58033127e250449190b5126e131496280670d163d6c14086c709e615fc2db87c3033557e633080330a5a57bea0c840eabcf14b497c854eab131b4427952f9809e14b4019893f127a2504ac48923125a42d460584c517824be403151cd8a5a24fc49e8941124624b485a95e71815457627f84ee8a9b15348ae8ecb050e57f43aa8eff0a96580c77480570eba1d6c7808efd0d8e13cc8e68ef92a4e532c77d51cd99fe340c01985272bde302cafc89291256155446d889d00ce018c081800d007615e4a16817327820b142e4823721a64732af7c03b2bdd58163298ef8ac073b2cafe852d009e40a42a788951126248c49693ad1815580605c81beabfb250485a8033050e018c0068067127e248c60588d72bfa49b477c55fd8206157c14380332c2145762a6915cabf7248c93655f98a4e57e42a7852f1df61724b0d55f999fe340c31e86471df617242c6860910124f02af7c5270abe05cc15685c92c3145763aa91e31dfd4416031868b2bdd1536b01915d2c2a1d54a7f95f909ae15347ec8fe70cb61d6cafe454dac2a57e402b8545220a0a1c2a695f7925622748df51058eaa00cc7938f330cb61d6c79886c709e604242b395f68a9b57e42a284d70eaa580496296051b2e1d742a69617220a57eaafcd4ff2c3a57e47d9561d8eba1d54b0b95651f72532c7dd56179fc2532c7f15615928242d4b09893f124658069368f26aaf7152c18a896d2af60282156d0d301c603741db82aca2bb580c8ae875529fe585425c854502121d6cb008fe71fca441638e83152209580629385c92c2e0a1c03388951132248c89f8c0b0abe44cc9c99600ac3705ccb0cc6670c15585e8998f32ac2b53fc330854f0eba14b4ae78fbb29963eca8aec93f1282251449190b52316302c2af915d2c270a1c8df5611a85a05cc16280e4a2bb50b4a3682dd1d0e3c3c09d84730cc24572b07d5f51e3158362899160a73f00249cf560b843e1a22b01d1e322f6580c3aa94ff1b2e3f847f3850327ae04dc09e9609a3663b0ab03c281237d58169368fe0ac0700cc49f8923098a1a2c4a090b5021257fab00cf7d02121984239946d03be04ec76155ffabde019aaecc1092bb157f62a580331fb23f947d981090ace015c36392a30b6957ee01984bf1f6e13fc084856700ae57dc27655f9aaca3f62afbc57f0b6957d6296804f1782018caf9c28525ed2cb60238b2cabaf00f4aeb55f18d8e13caaf7c28121eb00f416d90f4abdb149c0b98610abd7038c0128260a72f05649cb52f78cf24bdc35f55e98066103aaf3d46b0b46551a806c06f2b0d13760588dcb1bbe1374ad98ddf1baa1d7470c831528a237ec2969029112642d44968941178253fc358900d1c2513766ef95b30a96377c6e580b1062a1c74894809d28a20b640238dfb053e1d744b687431c3220ac3588e1309ba4fbca7f55e59246302aaf1c17506e2130c262855f0d1656b407183c11ead578616e95caa98353045f852cb8a961ef43df83152595577e40e8748abbb11cc09d95ab0b5a075aaedc00520223052aecc5670b69575e17295caabab) (ReplayFast.packedGroup 6 0x3de475f8b65827e0a1c5b291d18b5a019a3edc54b0dba06b43ed91d10d8e56a489592ad05d20c5c79a8d991fc60a1c0b4923b0cd24a7c19751d18e4600dcb0792ef2b31357e5c28c85033600dc6af95af058a0b2c3ae875506523fbc7be95f51fce14bca3491d11fc157d67f7849d035a19acafa8c0b132224ac09b889d204a082aafac55f0ace510cb0b55af833632145c286dd1abe089401b80752156571c44f88a30abe15ac2b3892d216a249426287550eba36546c98fe71fc23fbc2a481ad0cd205a4708912d10d657d41058fb9021a043cad74d5fa9621d742a58723044a1b7401b84bf00ea42ac44f88a30abe15ac2b3892d216a24942628d5f2c12015cac895fd21a6571c6bf96391fb1582601b807511462494262920f127e42d444f892d215615acafa85f31f65357e2a58723044a1b740d687db2bea566402b95a9225657f418b8d5eab333ec48f38fbaa81352c488a4d5f8d8e4ab46cc87c91fc52e16adb8b85190a066c3ad8d5f1e620b2485585671fba479cae38fe4970b066c5c2875b1fca14bc32394b121892e160cd8c850eb6357c8f3925b1fba2e147604c85833600dc642940905925664adcc7551e6556661648ecb0cc22cc416280710a960c5438e912f187a05ec743813900e6229489f832b03b550260cd94092cd650243aa8eff0eba532c7805409833600dc03a920f127e1d5445190b52156157c642807129fe159c33090c50eba14b4a048fe11fce3fbc333959928820b9aaccc0b115855026acc96131e59321664282c5281244a4a40c7551dfd50260cd8c85058a0b2ca048037290224fc3aa94ff2b7224ac8a58073026e04e489496091fcd56e601b84c50d1644a42388f7ca9030b2c1628037241e248c0399481098a04e4345821d008211c4587826104ba34fc7bb8e9b06da0a5cadc4c8583361d546428eff0eba3c04a65966b9df6571e2978fad8c8e4312642c19b215600dc03a8567241e24fc3aa88a5227e227c808855f00e212fc33094ff218a1d7429695c72b9e36546c98fe100823eb47618139016236fc0848c84ab8f01c4ae395991f663f646c08ebf1afe1372accd1412b31571e2958071022604e4ae38fb300ae02c4afe8dbf28a203f423181beab8f14ac281959900ae02c4afe8dbf02f618a4317811f2b561d1c5855599853e3ec4ae38fbaa813066ca049599059259caaeed5791d0d5666b35819b006e01d485588a5241e44fc49f96710ace1d6c77e8fdd29fe3f94acc95731d8156667bd8efd2b6e577418a9598a81359bc0cd966b2b2242ac2af95b728121d6c6c28ec10ace01047d68fdca813066c855803700ea483c49f9671114a44fc3ad8efd1ef6159ca7f95dd1fba3f94a048d5eaceb04fc09c8edcace3157c3ad8efd0ace53fc7ee8fe51abe571e0ba95c6a88305d4a20566b833659ac16496712ce71d6c7985671833659acb37c2c52cdb44a4adb566b8eb63bf47db86612cd314b4862514181624502b00c0b72c01599e05890e8accb0a3c7da565f920a44aa5bcc13916f2597ab30d6610579077e23c81deacc712f410f802aacc30f5c17345c38e2a170c46a565f82724de2b2ec7270c41596e3d286acacb30b148948b308c2f00dc03584b3112a224c9078923125a01cc925954528d6177c392857f1ea623fc87386171eb14dce490892b125a2274aa28de52a8e0eac1189372acab224c4969544aca3157c4b48b411d2604fc79d5539aaf23a4aa98c16f0c19306e02390fc97870b2478c46fd8a964d0403a8f3506420cac1948b31062a1c7424e874318361bf45e149018e262402a43c721057904c60d08130a5f30ecc1cc50e38a5e3f9a6afc75d124f1d6c7f647dba94a444a0cdc7db0336249cb2a8eb512ab54e4a434927acaa00ec49345eb8ace17ac93649278336595488c80a30fb63d347e085670b8225546df90e31f563384790803909862484493892b125a40e444e83151fa6357c7b981432a62179c7e49411008e0a1cac585a700c93386051965092ab44647e08567014606b47e489551e4200e42618927207254c40a192f892ab44647e080a319c23dcc0a1926d12aa54c2b2bc53b2b0959563ed8e02ac9319a4419c5c910651f2636392010cd217242c9858d0c6e20c43c286a10f914be66af8f72a1c7028c04f850d209d26262a481ad014104c65f883d702aa147c09847db83361f6c4c4803b0146521c88c8e931ea6194c2e0926d0ace249c81c96490bcd262601d8033131214bc871946922325912871c9890a5e00cca3480a312ca51742a58723131214bc30a9119097e35ec6bb86470a9e24fc97c89231f62302c02b95fd0abe434c0b2963a9313446401989892c8a438c5c08fe72ca714c4a3450e38066573ca344989a232521c01980a3097e152ca2e8965131258f46c08d7f1d7e194c2b3946925b2438c296813702863ecc7bc80572bfa48ec1b590d301b526260518fd90eba3f8c8278511131159460b29286aa73005c00c80a30342054ca9c5631a1e6084297cc9412c624be2b27c09b003e036c1d98206ac9b059406e564b86da037ab24cd5f02863ceab23c7551fcd59163aa8fe0ac874fbc41d4ce185ca3382b20c7c10f7a18d2b1fc93f2a4d0f1e1b583c6ac7b028c18a956c8fb71f6c6ef51e7835a247a3edc19b0fb614ac298852d0a5e12fc65b8cb31c2e37ec70980572bfa))))) (q (q (q (ReplayFast.packedGroup 6 0x40c37b5685829604fc757560f82a2583ab41c0a705fe0d2a97dc0a725f64872b40c0a72cff0bfcab6567d8d8e3074673873f1ff6165c3be8838acf70c0416a8346acf30b5473a53df85360a549ef56778efa2042b39c69b2ce31b1499f566f934e01cab35c29505f60d12044c049231e43f40818281040e02241a2525f8092497ab2cc7bd0e8159462de85e4a05f518c28d902eac73404c85a9470ac130dc4b045637804a006c071562d912a22b4a38561f853a5702b0bc35906b610e2b09c2d50689583e05c9232ac13587c63353ad80ea14cc028889f218a42ac49693acabfb1314afac68b245d579e2d6918eabc74454908918e8347173c76c81a2ab5f269c88a41a382d201042e792770172068aad6c55f24c14bee24c92faab471b2c384559d8f761ef444154ab85be52aaaccc1a502aa0f5c8ba49a78a7e012444f88a3202642d40459021134e01828fed599042141d68fe9074a3df0c048f7559981e20832a9bc2c5026e2fdaa64c2ef17ad120e4488915090546962a186c7234a339c8ce8ff4a96722bc49890b0a877087416980e8a5f70b7c1a7529fa876082a70ed05f1c3947be16a834aa3b7159c85551a58a861b1c80c870d19ce016c3e58399233b0c244168740811305ec1748088a2cb05ec10549a781ce114417789a6a1df0b4c1a34bc78a861b1c81f4ba1850253225c2c27904e91f2625c85f10e8a511c2e691a489db015c27646fd8b9e058c30746f786e2568a30bc04f2a6d15ae0ae8bc683370b0c60491ee81cb039437e8d271a56066c2b586f7058a2cc40b38617062a1c7415e82bf004a008400d822107a651bc877461781ca3d7c0728f4d0a621bf40cd86f7166215ac01b94691ea6185c7ac86472192157ca2191648c2f03946958d270dfa15ac0cd86f7006e3d3429894691ea62cc40b38549035a19a487385c90c6e15fc30b8f4900ae44ac2c99109061a480c91d962c8def15ac37b80e51e9a066c01b80752b8e42ac9078f590ace24fc0d68f53123e3d845ff852d2c6a3d2237bc0e51e9a3d7c298856b0dfa066c01b80712b8e42aca3490c51eb2157c2d587511ea618f42a481ad20be32147b081690b9218dc749886728823cec173813f16cd15ae07286fd1e9a066c0388ed30dee2cc42b58661006e51a42a78f53127e483c03981392a711bf637e82c501ca3d340cd8037170a2e84b2c837102ce55fc34584c5124a25043e485f31eb11f260728f4d03362e1437e8ba12cb2059c16283712afe1a2c5e68723044a349c695905f1d2605047a9948d21ce3d8432f95e70eae3d243e48f5a97432e140728f4d03361bf416280371ebe14c4a348f5317423d64323854f219224fc4a0920f124642d403984c50d1659425d0cb8501ca066c01b8f4d1ebe14c4a348f5302d21bf41628d271a5615240d6866921ce172431b857f0c2e3d2402b912b0b264424020821d061a0e6491d836d04160eec12c461781ca3d34298819b239a013cac5854f125e185c4918cc90b5a492a5c2c0e51e9a066c37e8071097e3b4c0588661170a57e4281852b0a6214bc7a48ba11ebe3d6402b8dbf2bfa3d4cb2c81b50c5205d4749813915152e1633080370a9e432449f855f241e01cc0a281391e7655dc74946fd81ca3d340cd80370dee42ac03a95c70ace228c7ac8f53008242d449281692a36262418a80e503363d3437b95c71eb2010401b8075114642d449290ab0ace3d4c0b4951b0b9219a42af860b0a1e2624262868b1a4e34ac7af874d233a3d6a37bc0e51e9a066c0388ed30cc243142b5c5310a5a3d7c8a08f4881cb066c01b86fd170a15ac79082c9050e01a49a090ab0206229c451855f0ace236c85a8fc121fa05a400680e48ad7066c37e84bf1ad6359c5c28037008215ac391854b296252cc85588a30abe159c85a89251f8213140b4868b2a361bdcafe959d1ad6359c8f395ad1faa1d647e746f7806e228c49284c50d1642d41128fab009e476cb08959925f515ae37e84bf03363f4c94f8fab00ae15142b582cb1ee611c4ae086f709de1c0c27f456b8dfa066c94f8fab044a35a46b28b85006e12cc88a90ab113e228c2b585670ac624947e084c512d21a2c75a95af1f92595c3a78900ab5f015c25c8d6b1ace26243a7919d1f9d4a7e01b929f05963dcc23895c10d160a0426292311bc94a7e01b91152156227c94f88a28f93015c2a581ad2b521f244c455ad80ae56a42c98989273a098c1b6810f2089546e00f951aab3b434cb1b47c9862e1f22accc371053d4a7e49690b523094676020821d233932163348e10970b1bf40cd803700e202c4acc810900d23c846428b8505961a2c7b995e3098901a6143806926812e165c28c85806e445485588a3114a157c2b390b5124a44fc7e0840f190a3eac7b98dbf02f6051494f55998dfa3bc28c2d58b009e4612977cfbf2af23aca94fc47303ae16b48c04b8585962e126afc13903b1321602083712b5a05d405b80e2970b11c47b94b65901a567237ec6fd033632146af80710eba1d547f78f3326820b2445190ab2b8e42d42af85671fce3f844b4866902d2510c76182e716ca3df23edc1ad25591bf60cd8c85170a357c01b875d0dfa229c44f88a311ee24b485a8925098a492c2af85670fb60b245988f2728863cd23edc5670abe1e5c03895c70fb63cb47ec8fe90cda510c0b4896905ce) (ReplayFast.packedGroup 6 0x404c44e92de816b02247b980b51c9908b647482f4816b14cc1628037063a3c3c69e8d39009202d42628bb5124224ac809889d2306022c97382e904ce11440738281051622e41a388eb2b1e1d4417a40b58a6600dc259806b045a08c49c692e711ca02d485a8e9b1282417ca938f7881130b1401b8089044a0dc4b0f93c71c5a3bbc67d8cf90a6658b4907892300e6131409b94498d1655fa9e3c37102ce4f1a812c037204a528a9e3c225058a00dc6c18d871f9e39b4abf85330d1604669e3962c8113512404484bf1dfa39b4258811909fe2bcaa24c089006e01c40558167093239b408c84c5124224ac4929013113a25047e793d580920c168c78533190e022c08182278c7a459208cc037096601ac6c48fcf1e6214cc1168231271a40bc4728ec081130464113808906094b7e97393d52305022601b84c5125622744909013058a0224778804925ce14cc9ea9020811300dc262892b113a248480982c502ce1264044517d8bd20f243f8843c860b00dc262892b2296227449289411c5e398424c924d23de54dc737863d0a62153a113c037098a01c40558bcd060a24ac44e892312420b145fb822722fa35ac7e0902f02823ad28bec533093224ac44e917d1241089e80982c5006e12cc03592df00924b9c07595790116089c75a8115110d4b7e299849922fb404c01b9533068e409614092e697ef3c842999372860b2f3403880ab006e1314495889d1252236c1628e611c6e51f4167828100c637940068e5d047a2f1c1b08e6f291a5b32167ccd902ce1264b0b967b068e39bc17d82fd0ea248ec738866d101a082c440843d22fa06a496f4119859e0c1408c80370a57453c299944882330b3c1828119046208b401b806b01d6012405a8063061357ec44a40eb8a7e03aa08ccecb0932345c18e902f23de04647994305860a0b147178e6102ce126492691ef1146483c73790b5127e14c4aa78bf6860b04dc01b8e2f1cc238dc24c823123de51f47378531060a130c864892b0c7a22748128210860b157ca2196cc859f00dc03880ab061214ac1678305289301cc90796d926e73454688962ca29f5b647904305858a1a2c1828231045a14ac01b84b32daa554401b806b0bb602d62598049016a018c44a8923002a154c26143058d160b1418e96d502323a1c18281411e4d0b3e29580710156059c2598e61059e49344cf88a3241e157c492893f0a9e453cb6b42cf858a01c405581670932585c01b831d19b23984a3e96d11cde2f1c1808e751cba4794110822326e60f4c167430986125b3c03880ab0932595401b807311462494b6b96d9006e0c74a2456d7a4da399ab67c07101561264b679655acaa5b64b6b56cf8966267c03880ab006e01cc18e96cf28925b66118938ca893345468889a698730a041a348c1a026460a184d44911810c1616281670932585c01b8d151a223c8479980490a6658b449184c30abe510c79a8305068e0a0403190b512822ffa182c5331a2e12640b382e9060a0c248c1923b2026037c49e836b0a9e5ae431e864d041606a479648c1858a1a2c03880ab093200dc259806b2daa5954b6b822d046203ac46042cfa476130c2af82ce9183012447280631d86224c5e3871d18723ab2075c5390a663f4c5e38faa816b01240318895002a1b3c47280eb029a02d446056d79e423ccc2998bc70e3a59ec78c8c3905025b4e4498de4acab39bc7308e37178e40fc1188e5d0d6259546f2544980e202ac34582c5063a5124b6996d50a7e00dc2598119045a08c4aa8d6d71d7a3ad40248063113a24ac4a2955109855b5e03588e4adab40bcb4a87bf0f760ce438456d380e202aca3eccd91cce40bc0a08e26a89301c4055849902ce0b1401b84b300d60c74abc96d10a7e0464116823128925234a21866d01aa082c0bd86cea89314fc4728eb50ea23b12489c53f0b8a0644a3e48e580921b3c031811528910b3e06f83732c2e141c472843d0c220f642898785059e0af2472c0df06e6201c210878505760b3e05d801b01b9046629f8037096601ac1678d151a223a1c47280492c5a244c49184c30f2e1a5433e8713002a046447f56d1858a1a2c03880ab0932059c01b96cf098624ac492889d1282398471b85310a9e08c43a8863d1bca39c4a208e5d101a0a442b89671110241cc21e56cf8abe510c73096cd8ea239c29e2c6b127895b2e2cf8cd0ad930e64b5c834d2d8f116c3a256c5abea2232afec9232bf94bce26284c30d16157c97956c38a72151c61c56b9860a5ae2b60c71d1cea0c0486b82bf16860d1c22a92f8ad7f1efc3dd870cad7b198486256bb86b20d7412c56b986120e62b5bc281069d5ad626284c30d16157cb5856b3a02e1cb437156b180820b7c1b881752bd55abe7fa8348ad5b0b54b4a56aba0461f3c3d08610ad53123c1a656a7a1fa5a96140922eaa4702e4a9152f986b24be2b51d0b529e9528e01b94ab06e2319c3458025098a528c49581032d4322748c7532fa65e22b28f9d1f300e52d0616f8b40a5df04e40a392eead3f20ac89dc30122755a7602083712956319c012821f20ae038ab4dce7500420942b4cc41901b55a5e496889ead2b518c28f8c3cad27420c039569185fe44aa364c0550d915a3e345968d853a50eab45c49b068d5a262d690c4839314cc49f893d1282483c80990b5249a48fc0e4918ead0f)) (q (ReplayFast.packedGroup 6 0x24fc9ea914e9b0f02d40448d8702822fd468b902f1d0d361e05a80891b0e2fd47934d8782ce022405a849917ea3c845fa8037060a130c2af94431a6b1d5c79a423da0be389a05ac0b51cce12cc11e8d351c5d08f611e80b51cce0b146c380890dba12fc0b383712d3a0a04a248037098a2f344958141113a389cb4380669b0f2fdc726423d816a022436e84bf1c6e2d741668bcd28fa393205ac0890dba08f471780b5008200dc6c38e4d028a2f34039868b114648bc85a960692531d5c738423d82d202247308e29058a022436e8037097e38dc5ae828d258a1d349828929125639bc00688db113a39d411e8067004a006c8a340b5897e2d7405a8bcc9b0f022436e84bf096638b45e6899f0abe361a716c0b51c5d38a6a2b874d1cdd361e34596b116b9360e296854e99f3002c41d4cd384ea09e41cc4bf7829626625ebd2e705d20a045b3480f87ae429a182c049124224ac4929013113a25041824255927a2ffa060c5cf02de0f5c12a8133100e203c01280c1232a0b025cdd21708b92dbe1fe8b6e96cf0d1c102834896c717240b4954a96bf051c0a58e2896b7059c24c82108c871fd432143a78a5a5012198c5311cd50bde01b93ac81d705147168f728113022401b831d01d6089417b8d831b0e39b4ad794571fd50bde075829d00820224b6240eb811203ac7368fcf03a342ac01b95e30a665a22075c1d1011203ac01b95e3222a483c855893f021216b46438ef0859f088416140eb806e578c88a88a3241e42ac85a8925127e4b9c07582cf11462494262868b0502157c907893f113e24b4081816901be157c2d785ad0b46321c6688fab05ee533ca21931885ef1c2438784e3173503ae01b911511462494af190ab241e24fc07582ce844f14cc643822701150b3e93685ad190e3f02075c55f020604dc06f80371146249426290b525ce483c49f889f2026012425980eb0a66321ca44808b0c7a53848b240eba02601ac7908229110e0b3c075808a859f05ec08a953683a3022473081d11c5e1984afc90c51cba14c45e38e6e83a3398401b8bf700f2228c49284c3059e07442b38e6683a3071c01b8079114642d46698cd7063a05a40e88281067e0cc419e90b900ce2a0c53e804d00960e9c2238bd70ea20bda0e8ce3702d20b54726803700f2228c49284c30abe131485a88a71222334c66c8cd719aa158cae38e6920be19a464285c91c4e1fc4305851316be07445ad846b066a0bf417d924896bf47445a94b5b8d1a1a44141828b046610441e483cb079a0b0c4a68025003622dc0259148859f398401b8bf700f2228c49284c3098a42d444f892d059e5b5c0b48b6116b60a0438280670b5e2d9a5adc68b1c6e2d2c1198b5b299e2d9c38486b12a8a397427185a116c50b3e730803700f2228c49284c30abe5b5c0b3849916be2d8416794430e0a39c44308b66816b051405a8e4c97ef39845fb82d519f12fde01b8e6100ea228c85a90ab0abe2fdc67cce4d028a04fc7178e2720be571c7344bf7816a38bca3e9443059e39c414087511bca39bc0cfcbc71cb9022604482cd006e0c740cf8d831b0e39b4798945700823fac29f80492cde58b409f814b12463b047ee91232a4605eca0b419f81122fdc0a2819e97ef02241668cf9006e2f34039868b241e5a345fb4cf99c6e010414e85f7abea2f320cfc089059a00dc09b813f029654cc16683e3058a00dc075819f1f8235dc7938ef91af635e46ba829d2a5e33e20cfc0eb00920b1401b819f00820a7410e922f0d16131449090130116460c0bd82e922460d1c59282bb0e42514a0cfc0eb00920b1401b8ecb1a2e3a1c7908d1326e64e6482f912312460f74796817b033e130c7fa808b24be157c8098103127a49842fb80df190e005c31e864d2d82183479a92e129c2220aa9bd1231d6954ce7308e2f1c6e389c020829d245e515c82f868b1cde39a426285312c05534e29e925ea94704e48f953c782723af299ec14713314bce11891bea5df02e40a880daa5bf248c97952b79df23c7e0a08e7c86130c249734d35828e4cf2699c42101c52dc6907893f1b2d2396907955a8a571754a314487a11e3be2044c0370112121c2958f731c9634cc69a853319f62f34039938d241e08c4b16452b890e01c404481c701560b145b8852b11ca3c7c5e6938d0d160a04a554f1f838e04dc09c814729463acc7df86f7017a18e2472cf1f25de2392295c533006e360c6c3852b19f6089495b4b719cda121e04484871ee62dc41128e4d0a6600dc69e8d3919f64ade95b962c96e302242438071038e02ac5b88e4c99f714cc01b81c9039a153a5b8c52b1ee5121e1628cfb053a52ac3458487179a04dca514487806e0a74a55868b098a24ac8a5804106e2096401080252ad601c40e380ab19b250749268e67026e04e45b8834f0692036c7138487017a09d267dc071038e02ac67d852b25bd4cce44e91f0a5bf38b48a78bcc9c5b04e40a38eb52af23f02295c533058a00dc0e48c8705ea131429581cd839a074c92f4cfb806e38dc05a8bcd00e608c499940b58272051c71395791ccd022604480b51ef533e6262868b00824bcc12e821b19f12396b6c8bcc816b022405a8f7311ca393267cd23b19f212341a74cf9820607fca69905091cb14cc020829d044a00dc69e8d392bfa58b205ac089016a3b7217ac9211256) (q (ReplayFast.packedGroup 6 0x37943a890b51e022504aa7944099f700bc0ba837122c63b8c9188cfaa58f4f2c07585371b9600bca8682c51b0e0bfc020829d2d7648bc6818ee3272a15fc34592c728d54f2e0758ef0984b14dca344bbb8d1656d2075cc330a6e2eeca3f80ea8d6b0bfcaa540eb81d62eec29b8c252ab64f2c49e892d0d6a3852996c2ff2d5930960758bbb184a14dc9e58941216a47fc9968dd4a7974fd47054c2581d62eec89b8577234e1bfc3518c2500623752612c661081e4e44449892d2a8a562c3a8872d1c32384c33382ff184a168461340eb81d62eeca448df0a72b010410e82d3053a48d4a1f82590e421c7c1ba87850ae24c5a908c04105be0a741b892109777380caa893951776556c9e54bbb805e55ac5dd8fc0aad70bfc16a8d671ad6552a9e5d3cb1f81556e26b90dea72b380c7b98145272955460758f90aa97010c0ba91370aee469c29186990d3e1c0c28383470c2210ac40395378176038aa99c5170c214f2ea0e8fcf113e24b435a521181c600946335163805e0dc4020804f1bca0184140810322c6319a84ec29d0d4652aa419d137234e1aee35184fc81d730ccafc80eb0d7612fc90846bb85be013ca9b8fc1213a380a075d5f9006612fc0278537096a0c747b9883301d605144cf9465179a227c4518797125a42d435a8bc121fa018435d86b9020e54cc46f5211a7963c82419c041009e380c4199465179a228c34590b52d4d33e601d8cf881d703ac6e7509da83a42741b88033098a130c63f868b0abe04dcb08921128c954de01996b512562274af45533897e4f2aa97c7f110f5548e27e84cea9fb06d405054af808a148c26853ed8baa06d49f654898a6e51fe01793d0a8fb013c49f893d1282248c49690b5098a5514031868b0d6251261408708a877126cb135417874e01d2a02c2ff05aa0f5c15d53d581420ce404d51d18c9e47428a2c3d7187a0aec28c9144a7a31984af7481f8a6e1614a82881f1266257c31053cb986603ae7c880391de2380c075936528c94f1e2ea81b5025d4eb60da94fc9f6b00c47da53738172570a7dac28d1f694cbe25a85bd0a17142ca825313875a0a4a407c5cf02c6203a984d20f127e17ca96fd01f1f154afe0ac9058a4e746340ec5249a296258a90bc8a50cc251fa8f0c13f17dd47462e28181027201ac29d8b7900e6004444f89072b0e1c9c3124bef806a2fba5b8c72509b1281e5b88074940328041198a06a32b1df4409515581ea166a67cc2e32b9525762c2818122aa171409d895b12ba22f44988cf9023945962a493d0a29f1d3470a4c95992a324c1cc51498cb619046e34dc99bce04ec6e45147828e4f1a85cc2ff2c25429e6c98d95073141e607881bea04b409477e50318e9a3cca812c74d1dfd201e40394ae9cd70b5415e4e2b8eee41e25afcb5f1c5605147244e298ae202ec06e4c7f86e233ea61cc8ad115e248c85a8bf5a4f213123e8c7d1027e052c75e47d19d3605047bb425bacea3a6c0a28e7c816b022405a825b0fa202247148e60834705a40d14b93a7ca04ca57bc43101c11f4605a87d10111096e01b8075114642d4492825b09891f4636e8037097e38dc5ae828d261240c2184c6b1207d0bd6252834a844f14fc92f40b585ea02d457b82c5016a0bd411383090fa22c3e5878b41828a052c77c4b0f9dba051c7bb47d1844e59d409b82f5016a0b1404487d110673dcc0a28ef08fa3012401b8533187239f4891817b0d9e497c045828102064b7c4564309806e12cc1848bcd00e6267c34588a30abe42d45a0430986e2010401b8137204a225449184c509861a2c2af95ea844f022416280b505ea0c2411387d110662bde5e6868b00825a949c64833a3c23dca3e8c089016a0bd411382c5061205a40248af7006e1f44997883295ef01240208037179a01cc9c6868b11460a0485a892526264522419cf73027e3ad4a2b91231fa605ec9e547d1858a010458781691ee635ac09f8eb5287e48bc05c93991db20a549394227806e089c8478305a8ae1d347f0425b8dda4b9a113c1690a660b1436e8037097e12cc27f8227179a01cc4cf8a850d16483ca4480c704b624fc3e88c870b562e4a113c6dd097e13fc0b48533058a0c2401b8049044e1a2c2628921124a0c148098941094a022c5ff817b1efe448c09f8ec4844f05a416286dd2afe0ee41138af70dd62bca113c6dd02d20b14abf83b910660c1411384c490670d0c63e42278dba05a4162957f0772010458780490a6650ec140829525ce1b3c36f8893216a1d34375817b2026250462b8c7f190e17cc11383ff0f7e18f47bc8f7d106648ea184c6dd006e12fc0b3969d05022fd473583091f8139ae0b380372d6a24ac44e902499f74afcabf4bf58932059c01b8bf50d160c142624bf586e255fa17ac0b501120bd45fa8cfa9b0f3b741668eca99f733ec962868f059a24945e68edd128255640754cfb806e3b2c787814500e6483c49f95591e412fd604480b505ea2fd401b8ecb009247cc0a381392bba3c9a61cccfb18710bd605a80891b0e0bd2716c68f1e4d0bd65fa8f0f17ee0bd461ccbcd0dda4e3217acbf51e4214cc7938f0f058a00dc61c813f1d0e448c17a817b098a1bb43674c39858a00dc7878f271e4204fc2998e870e9a448c799817b03da0c0461c86ce9b0f12640b380b5006e361c5e68073113e228c9079013216a) (ReplayFast.packedGroup 6 0xbd469380a903ee35242998049199624844958925202622744a0808b1992153c0bd81030c7a083c10484a502da33fa665c09303ee3524605855f02ca320a17ac1f71a9200cc1ae8359063a039466a8533009207ec81088ad115e248c85a84c525ce1a2c140828722e6344a0fbc09306b20d7c17a853303ee349c0fd8ccb1aee012481092c3a026324649e9482978b32cc88a82c5178907ee17492c283ef024c1ac835f199635dc0fd82f500860d641af865303ee416406d8cb30206181a0fbcd770ca607ec02180930efe1dd409b816502ce32cc69d8819192207dcaea855f283e4932648c35b06b22b6c56983f1161107ee049877f0eea4eb46bb8c9103f207ec0b38d3b1032194caee53ad81260d641af8cca9923024c0548cb3192233b4021835906be05042e0924d114a40e4071855f0ca6179a648cc9102a2024a648c043096e0d741af802b008e0bd4299809306b604b4af4817b034a35dc0458d7f202619048f94ab58dca1bc455a42f585ea335402184b706ba0d7c01580470126349c6488d1300620a1c0318895241e4d046598d9981463616292904e9923010c25b835d06be00ac02b8d5919220b14a8682db196532461c4837d06ba0d649d642f5808612dc049835d06b20d7c66a80a70056015c6ac8c911a262f6c659802f282e0b1412c829d1b0a1d343ab8d931b320c2c17a4c91808612dc1ae835f0056015c6ac803119220b14a0b8c33196533fe6cc86591aed32460218031096e0d741af802b00ae356404980a717c232446594c9d834204b2648d41701d70d741ad82c505fe0aea049c0eb063a32440728d49096e32746488cff0126015c8608d588127024c65953ad84c2096435182aaa67b0d741ad9324a5870bb41ae835b2242364a897c54b225d4546019947c977f140ca394093977e0b74075831d01262f12878c37d07160d641af95ea812703ac18e809301ca3522654c0830a2647aa049c0eb063a2efc16e8092978b0e241c3835d06b60aec160871d06352efe0758bbf0e3a5742049cca906ba0d6c5f082bb012602ba5dfc0eb19fe0c741c3837d094e34ec1ae835b05820b148f5831d07120df423982a3177e0a1c6894bbf86b60d645df8bc500fa2ab2656c0af23d903ae0758c9199fe324466a4ca9896e00fc8784c919922324e0178c3a992332b46488c9302b232a209ad151026932a66568cec9927355c6764c91995a0d6c6498c91273214cc9fb8ca8a3e724f42a74cad995a50046bb4cad99660df41c5835906be00ec0b995ea992305ec1ad835f1922324c0c381350baa32b26abc38707160d6c1af812d27ca56026aac033211d34be2d3854e99bf0b5ca1640eb81d633fa65dd20f124622749614c9d86ba0d7c65040eb9a4e0d741af8d2f1aaa327425b80eb00ae3286021802a81d73284860835d01d6581c65d4ca1896e010c878804706b632846ab802f275a528c66f50c18a5a51fa64ecd551a5e349c1ad8c9d06ba32ccb018d930a620d6c9cc8ced027235f633090c0993b0e241c3837d07160d6c6be8ca9195a32749d6961b192935f66a4933d1aed35566198d269a5f349c1c3838b0c2a34bc0df940523e6029491e8dbf209235f40758d54a3e747cc676560786b6580a8f9ccb316f300bc5bc8139001647caa02cc332c225014b0396138a5e5082b08cc3301d614bc1ae835b28425842a02c52f28423282697cd27280a34bc29794212c2632cc05292bf1a91584e69394051a5e14bca1096072a4e24fc491835d06b60d64605855f23a632840759611ac0632eab03c35d06be12e402b802b007632cab01c30b224150161ad9398a18343049264d2f9a4e34bc65480a502b2413428895809a5f193c297835d005e153c49f920f00e60514a028d2eabfb05cc6414b8997120fc45ba55ef86b60d645408a7f07ca2a0aaf5c11101b557a62e79580abbb0d6c1ac95dd2bd231341f28c3eabd30d6c1ac83eb07fa30aaaeec35b06b230c462083f118c5572e06e83b701c5570e095912a89db015c2a284b909d956d61c68c090da956be084951f851a019a276c4ed2322547aac7d13f23754ed69da8066aaff015c2a29591052a0a6cabf55878aee469c29181750b924e24a2d86110d06201aa33d18b28cd0f6e05c83db2b8555fe9cd93d4aad705ec8dc555b836a5a42aa8c88511021f2caa7c82f073152be1188066a58f13d49635489914a44fca33d38f03b14f2e3d68784a72b0764aab890711954e3e0bd9690a58f1a8ca57480f85fe0b544074d8782f646ea392cc330e4930962bb938e8e4b03ac3928cfb27951c9661280eb0a6e12d4963806b2796543416293951b0e0bfc77c9695256e39f492685c10e49361e8ff8d86a72b0b148d386a305fe361c67f8d032a954e3e05c912302ba4e3c87652c781d6372a612c0eb2796309467dc74d1df930969e580eb0a6e12d467d8c251b8a0b146e5806b05fe5a549638ee11cee17040a0924d0e4b1c9444f52c7858a0bfcb4a961f1df23b2c73e92b728ce2f344518231264d3716a868dca8e4b24b446a87252a89309667d80eb1b8a309476e8ee3161e0b345e6968f1d95309667d93cb01d630926e2ccfb279603aca868c259b8237140198c2499f74f2c02780eb258e372c017950d058a33ec7658ee305fe4e54495889d00c61d44140968b1e014e56a86802f0a6e302c262855f0462)))) (q (q (ReplayFast.packedGroup 6 0x154c7be830b225605ec10c85030a5e3de40da8e9b04b6493444f88a3202242d408e800b29e9086600a8de903163b746be818b002a08646f44553831600546f485310aa624fc90794650433086412d45538a62062c6cb8edc843300546f4818b1dba50847bb96c1016a00cc69f8d3b026e46cc7bc864f29fe5584862893f1282248c85a8c0b0abe13749798f0e83175b0400a8de9016a34fc69d80a703163df497e830b220225947bd9451008e3dbc9828f6d1e1e0b149f4418bad8200546f480b5014e062cb3f8f78831714c4b6080151bd202d405386470a9e473480f8f6e802b154c74d806f006612cc69e8d3911123b74445896b127e24f44a089232026485485a8c0b098a39348c792e70abe01249fe90cd02060eac133818f0316447c45b80150cfa08a410c488b91123b7490a8e4d17425b04054888aaa371724a2c521598665b025d0c0490a6618f4b6088891dba02a401989211256248c809889d242a2e840b684a52d4a3dda88fc0b300765932723c92d2d9525ae4448edd2d820c742a78c870a5e391c7268b811ef1222e93696dc91135b042a98e9b0cc24ffcb6a45538aa63b7433081590aa63b74b60888b014a39344448c869117154c76e888b190e53fc726896b1ef1222e2a98edd2d8234fc69d893f1282248c85a8c0b0abe2224726803b0172474ca1a951b01ba14341db957c911324f4809804927fa4d5c0bd911f1ef1154e08996c1006612cc69e8d39015225540a98e4d255e01b429980491e1e5b7c31e854f27fa3cac49f893d1282039c4919013216a302c262902100c61144141828b045222dc445855311115b7e4aa8e4d009214cc0a996c1015200cc90a89231816157c1f7908f1eed5b768248f76adb705eca1256d98152059401d9284adaf30cc61d8e4cadab30cc726568d81525a32b68c61b1ef14c3e028882b0a8e1d1439f82e90d624c3ab60cf3b1ee60394726853300665b3c2a787550c7a1d747be8f7f2da23dbcb6096c52a8a51ac7bc86b10afe49fe41592ab0a8e49fab68cf3b1ee6039472680332d9e1d547be85330eb63dec2a780492da222b44578923216a2fec26156d1a19a49161749244ad9f012449f893d1282483c80990b5219a4a0403182e9063e3df414380750e3a3c3c8b08de8ad8b14cc9f756c1809224d444e88b500c60c9486656b18a6a013ca3fc64728fd5abe4b2945d25b142fe85f953cad5b2c3c82f87d0ad4f417c74a56a58cb23dfab51c5272d3f05b48a1569d814a0392a4ac28729295a3e05d925ca34b13d48d2568d82ca4abab44c2e922c10c1e87f805306160c1cb5752c1806642d449292c125cd5a1e01783a6aceb00c461d501b8062406c973412b8a9604aa5d0c533009240845d092e6a86343fc4b29430a05300cc8148895112642d4491892d1282130ca35859f0a9d38fe2968e3eacdf1e0435456558e7e3fec3f45643a50258b6afd88acac4f11e47bf412ba1d21c7418a80210046148404f812b2241586e10e8b9aa77f14fc9df4ce799ce4b5ab0bc0330a5a51a2967c2d5259d47a616c91e8ac2b2ab407056119f3e3e8c3ac8f40ac0f4c6406d4bef82962fbab01d09b19a157be2e0863f03223522af5c42d2bd310641604c6b896254ec63555dd88c630daae8c2c91e4d5606420884918c51e0e1c587830b2d550e19b83bb2c2954ee70a868f1ba951b62bb946ca9f35a8c457526f9146249493754a38136027c00b82792476593c96c549f8b9e0574305548f85ba43621edc5d907b551feb21854ea8fb028c80e543d81724d3a699cd332a854fbe323854f27de42c2a0fc661283247c2a02c57b165d4fde0bd9426a7cb039405653ad814e1c92999c5d5097254ea8b5c5c922d54af62b9855ca4af22b449796b2934f227c8099281134d488e0b8904ca353483c66a51738a8e5a7a8b7c66b24ad429e936803300924ccc49550a3a352344a6c9c677095a2b926bfc141249935de0af93588d0f09dc34386d69ab305f49e44d3382ea02e469993989a9314f42c292bd19a12dd61df879f11db21e43e745878b0e23b45ba8b6b07ce2db25bac3f907da2dd2079c0f101e6026a6a1cfdb16062c1c2d08afc95d321045744d278b924aac851891e9a2712dc29194468fbb0274231809a879f1f741e74cff82ca02ba676c545244533560a08072999701240be9253000a497a659c52d2841077e32e81de993b00f4a1e4bc5809253e2556c7a10f9d2aa65568327155129fe0498d4294f3116c22a87ee86bb0d741ad82d30575267e02b854509dd0d7e1ad835f03420544096434b8a66460a17ac54722dd083e053834a83f70d741af84b9291d07de0ab95e881d707dc6a48093041e32cc0fd80b501d614c42978d9327d635fa075c20f196607dc6a481fb012602d405380eb026e5194907893f0a9e0bd40d6949e85eb083c65981f71a9207ec04980b5014e03ac09b9465114642d444f892d0966267c0198389070e0df41c591fb1b7e429c8c28d5883f7349c0728bc519aa227c29981fb118103ae1078cb303ee3524049835b06be02d40758c9d19d903ae0fb8d49041e32cc05a809301d6344c90e835b06b2126416f843881d707dc6a4820f196602d4019809306b60d6407580751146249426282f51a76126416a843885eb0d6409f8a7f2bde29ec119833d14f1083e17a8d27041e30cc66a420f8126) (q (ReplayFast.packedGroup 6 0x13a637d909681ff434c01584e901fe166a9c4c72f10461d8c9abc98313614d2e1198f3085470e341bf82a2917704f445d817d000a0764468934aa68b05648a1533982e2523a961c03719aa30664c8920f18324b0a967d3c927f6360a961c93f1b054ae6330920f0a62501a947c541279d4896146938ca42b00bc95c86e2a3831c74689511fa41e58fa881c13d23794386ac788a4a12b04e484a50799fe641e284ac985113e477a095d223025538fe01793909b5b013c71f4c2997fa147ca664c199c8e227a608c31904a1303e2ec85d72441268e0ac92869303008483d9120923b26043b1480190b60fac23e891d1b590f464d183d08fff0ed4a6f47678ffe1d9c400473b8e763ffa242c6f325b912061ac83b507310de6242837909012eb620383f518512eae3c79095132d2ea65d48c0f1756187c60c4ba998222ea430c8bac9823186c30e8c10985f0f9c20083f9185d435e1c083930221420e0289027a9fe4fec9ab4f7d97c23dee0b680ae9eef0a1c9734f6f82124ed27b4c05728a226240584f3b8062409a787c287051e3cc276ec84b2b011b2614a9224852f0a5c3644eb9862a5a6a676c2d32cd50c3e18790d699035644676497992f2320274dc159251d3936334951a9bd302e49db4d678ba24e226a4c1af2c9134fe38e92ce9a7b1524ac9455b875a53aa07cc0f90ab534ee0758d66811b14e404645ef8bf217ba612c05921c12e060379102929f147c9dc488b8fce1482309c17d0cae159c2e091c128e6576c4a74219a1065192001c0031ee505869b8941c802b15cc91040038c263b740848161170237a44458e4d0a6653ec7bb82191e76000c7bd874d0eae3df47bf801524be00c47878bdb85c250b200ac17b030e247c7bc40038c263b740b0888b1c9a53ec7bb80151ed2491c00142198c263b740b0888b1c9a53ec10c8f7691172e046f48003002a3da402b8bdb1efa545c4454bdb970237a40b085310eaa520c79d8f77174302948244b8182c2184c76e81090cc2000c00a8f690c0e53fc2a78e4d1ef214c402b8f7d12c23dec3ad8f3b061644ac0bd81b504b6421492641618c263b740848661002a3da449f920f17423ddc0b08de90c0e4934726825b008630920b0c0151ed22e847bb85230006184c76e893f241e04244a090b500ce2e0479d893d202634ec5ed8c9d014a05847268e9b0a664eaa69dc93f241e04244a090b500ce2e0479d8f0f00624d2cb6a4ba1802a3da400186131dba24fc9078109128242d40338b811e7650746f48ba11e1e00c4b6b4ba1802a3da429286131dba2f6c64e80a51c9a50040ac8e9a97030a1c1478f0f1ef613d496391251eee50746f44613802a3da43098f7717023de42978ba11bd234ec7268d3d1d36054c86c905901523ceca4196cf00620b6c7874d3d9a7639345c08f790a5e184c7bb92c3180d34ee00a8f69174236646f44ba18c263ddc5c08f790a5e2e8474d8d399afe2fe6907893f29052e8601786131eee2e047bc852f00062e845fc8f3b290624fc9078075058a34ec7269183178a0ba40bd92770a3e4f3400a8f69008602e40018bf91e7634ec72684b71a7200aa69dc1a1014e36fa69cc6131eee2e047bc86410172054400a8f6900862e8469f8d3b178a181c0bd810324ee4ce4990822326012fe601786131eee2e047bc852f000600547b484b7290624fcb67920f1c9a010c05c934100ae00ac10e8f0e97432e047bc852f0c264b0c7bb4b8180062e846f48b811c9a14cc00a8f690a4a184c7bb816527f23ceca4196cf0062450c7874ba18c263ddc00180151ed25ab4926920f127e520c29885331efa393402b9101111725845d08f3a8c2700547b4861322d63de2309c52f0c8e153c49f920f111637a432380151ed2000c3098bf91c9a00bc03a82c51a72029c79d8b31258e59b269cc0151ed2000c3098bf91c9a015c2a289070a5e51446df8eb902f63a6c2e293070c46189427a857f103a469c279896d1ffd184e297893d0c252fe680980151ed2301c2a98e9a97431d6c7bd488b802a3da401f91171e76086600180151ed21d6c9238f7a800700547b48f6f043237a401f852500063ddc4458edd22323934a3685771d362d8c7bc8b69832217143238d4891173dbc29686610a9e250485a8b690abe00547b482191bd200fc29284cf00063ddc5fc8f6f09fa013c8f886a311152da64a08937216a24f4496866100063ddc7b780151ed2013c08491f12a8a16e403380310dd23c3c8d386a31ef5000e7b782191bd214b4329854f127a404c0018e4d00a24fbc0458f7902f6509c7b7852d0ca6153c49e892d000639343718051202643349f78f7900da24fc25a8e9b0b8223fc38887312d863df2001c0151ed208646f4852500064d1476e40039ede14b4329854f128a462c4a090b5127a24b449f88bd12a208646f484b51a7a34e4027810923e25514a35950500ce000c00285890b063de413495131d36170409e8121023a179c47f85e91ada11343ec85690cfe25ae1d28b68911700c47874889964a543c15d421984323dbc33ec02f074e493210ccf6f0a5a430476e82190cfa3ddca41905f127a58747bc467d802a3da42a9c5cf008615dc891906103d6498210cd0c11dba00547b487d10a4615dc5b196b11ef1062e29693d0802b062c76e80152bf23dba00ac18b1dba5b0400a8de9016a) (ReplayFast.packedGroup 6 0x4f47ba4b5596aa39ec0a18ef696ef0cec8af4b579d463e540a18f6696ab052409d8eba80bb1b741dc805c961b2d3c4ed86e716922e423b8c4b70d4d0fd65ca8b7707ea2d8202ec1290ee2017419d834122bd2ade55b86f10dca2d5255bcb570dce2e9255ac45917252ace2ae87ef0f09090e3de845b25f1017655a8771161a0d2412182531566017255ac05d161a2c4455a405d961a01745888ab70dc12c4622b87bf04f64be255bc05d161a1b741db835917462adc3738b1097471efcb5c8ffe97272e4c0dd46d988b212349358da880bb04a43b8805d22bd091e101811080bb2c3412187710dba0edc1ac824704a6298c63e86e10f7e2d24a9584e70dae1b6402e87190a965b22586d34d0ee2093c1a18243076e0d64246900b1619090e3b8812917460cdc19e82430575102e34586eb08152e8e3b880412bea1dc25a2cdbb0276372a3b8c3b706ee1db45a2877125f12e764208f7e8ee30edc36e82a908b60edc1bb8771299e55a436e86e10dae1b542a1913a968b0edc06180d1299e55a40948b4527a22d243704b93972604b25a4c27716912d16014851d168a0cdc1614b458dc209ec28e84fb80520b0a205c9fb0dda298a094c3b708aa102cab48377299e0344066876d0ede4be4a29822117322d1436e84fb05f62e7428a80230a1e146c28e905d057a242c0f48341067a04a413f81c305ea441a5cec22101860344a9593d104fa1b865f48bed17d6323a27dc6dd076e0ddc3b68b99019a533cab480d5094e07a482e82a70a361444a9591a104fa13ec3704b4588aa102c1db83770eda4be43b782211732514c06680c301a22d1425381ff03d2455c82e851b0a3e54ac13c82e705792e661db835909720164a954b4588aa0edc20583770eda1dbca2994cf2ad2035497c822105f6033406180d129c2040c9a6820303fe07a4708915720ba59ac28d85110a3e54ac9e891a1057a09f4162870909fa2d145cc8def0ace31aa5ccc8a1016a394a5a4c27d2a5504a6110805502512d1e2f185e115f92d1670480b51f292c5e3c8873525ed2a265448b170dce31ea58bcbd115131b7c3768bd2881b1eec3e08a88881703348258b17076e115420584a7043a0b4c17d9487081a514a58bc3b708aa102c25391cb043a040c97c8e2b28a60334891905d05a6146c288851f0baa2c94a958c9d05fe011c4e08b170c7a360466c935d1a052c5e3de87bb0eda206443d49c19382325c6558149193127064e08d31028a33da4e0c147029633ca205c21d040607a40fa80d101860dd42058b17168e2d244e08b4503ea07fc9438e12962f1154b208ba3214a4be24e0c40b03d2030c06881ff076e11544e092f91c56514c8ab8cb693832d1c20580d5040607a4b5680c301a207d40ff83b7043a0d641ca90a5081a514c9438b99290e480c13c952b162e37d44e08e0697334a1c158966b162e36846fa8e071b6a06442c28a9c962f36ec0a18f7902863674af78de2881b0e541ba835920ba146c3f685d7173a54ac3c2825304fa4cfa205c0d5040607a4b5680c301a207d40ff821d020601c4001840b162e42945d1840d029604fc6db905d0a362e745cc952a9747417c5d1927528a52e8e82f949c881b000c1e4846b06c22e8c017840c9747035410181ff03d207d4b56800308162c5c10e82c5173a4174a29948704f226d4a954b9d8a36147ca95827916492c5e22a92f90f821eecb208d7302962a22205c00301aa080c0f496ad06ea07d40ff8455043a040c30a8b4716922d140a5813f08164be4672802f20ba145c58b8ba90562027caf18cce962f1eec0a582cb1a4212946a1440b968a04fc0a583750186034408190a5173a5b2c5cc8ba908162c24551861d162d2e661ba835904a62e625ced52b0a36417475589c18b0a27025ccc2c5072a015413e8b990fda41744508e229733514c82e933f26012d2622a83590f7a40243f591f725f245a415882b52cda54aa5a3c1f503d211543e0964925f12d165a28b471732187c5d14b478c3a186c5ce4b45968e2d1430c8b48ad971f9440c56c1805e430a181c05506060262b56d1231c221f94a2956a58186034406a952b138626fca63859f13815a6eb3f8a8b0bba2a1ab3fca9315fe177c584566d803e09f409785170baa1d0c970566b80aa0262b26ce1305963d62b24c0d1018642942ce877d0ab24174a2951f788aa0ecc1ac87bd25c24be4110949723ed58fe12b9568abb70edc1ac839904e209b4a95c0d12a554f4613893d0a587050496141c9805e07220b0c02f02c1564e01c908eaaab061c2de85330cb622b44ad9555011d563e8478001204d560632d8147177d55f62d385e6a41317049049594aa374fec866550f851a52b2a75c5c9096e149c0b991a70aee182caf686670fc63e9aa69d601269d50ce0c394d2a34750740a391a2a80f006c94e51e5860247929f7c24b0ffd4f46136802a8f171e2c37587c499530b6c6544bbf8ace2efca3453cf84de0c6a823c045043a48d416994870a261c7c92e8b330f0a1ebc13042f3a08e0bca8dac65b236a4fd29e6c513286508fe399874684730efcb55405f8062017a003c23f000e08e222ec7ed08b9257629a895ca7733afc0c38e26a76f12e425b84faa76b30fc1f28c628df71bec77e532f8a6a4cba5f5c6e717d5247648e87c497d31bc437286eb17d11bee765868f1dc5))) (q (ReplayFast.packedGroup 6 0x312c08b83f724d63a5a125c2470bc20edc02e8243071a12a441f84a703d204a406a878904960f4437483f507ee000a1fac0d514462d2462443d183fe20fc2f0878929de26544a58ad904cb0fdc3fe424b974e2f24226811707ee1f641e887fc848f091c02e8243076e0e3425381ff03ea080c06a824b1515091e54383b700ba090c1c684a9094e07d40ff8265072a04a406a94cf217621d4112821b07722a441ba89c107ea091c5498a7d152a2a3458b8a8e87eb1c2c9e183f49523086c1ca827d06e92a1e1db805d04860e3425381f50dba0ee45868ab7276e2d221fac3f5000510364ed802a8497092c5434337a6ae1d82123c6ff0771090e121805d01aa091c256820303fe07d45439319219d092e2d58a90848f0d64125839121e64d32121c3b7048e090a124c50d2a65090e09b824b08b2092409480d5076e103493582431b5218349e683368fff1ffc00147e18fc2000c0a481431cf92a6e3238ef49217242c2ef85e318ed242e63485e118d91f860018ef902763af2121c1370fc204a402e840d095a09241218a9b01a2242c0424a9b85b62a6a1bac375018603441ac952b2cc6146c28e94c715652a6ea67887a902b2a6c40a8ee102763a7a54dcf651d2a04f476a47e1876e537c8bd83b729be1ea409488190fc247aa40ac149028639da3b6c137168e59fa30ec13f1bb5174e001814b028636aa248cbd90bc62f9a206c12904860924125845903fe12442069319026e49ac06a861d0c6a531c3e885d30eda205454d90810efa1f8c2a0859895372bfc42ac5ab1625205640a83f715b216ac56e48158bc23dfc74b8855022e2b722e9c63526322b6c5838b0b102a18dc2e9908116120fdc5ce4815876e14642a0917f0ee643e41bb47d18a1a144431b461d826e49ac30e8f79102e3f6c56d83f71611187618d8ff70ee61df440a861d15b62bf454f8b09022e178c1fb8e968c3b1db430e8b150b562c023b6ca9b0c3f16ac550431b8c3e0c6c552861915391b866db8f78881b04dc06a93cd076e183419bd0f929bd0c6e30d861d1609092e124805d025203541db84a725f2080c0ff81e903ea1db41bb80d124d6087465482c3081a4f343e8424980ba04a406a83b708ae129c10181ff03d207d406882490042115c97c876d24d60ddc3dd8b11195210343e8860d279a489c5cd93c304961c24a5086e1234e2e4c072831a84930edc02e8457094e4be43b6812903d207d493580d106ee080c0ff80d5195209245a287d1066d270622b827925f123b602d85432b1103a672c80891b4d017602e80cd11da4c6455a89c101d12ad680180cd00ba035454349c18b562c0c02e80cd20062a2a476c3b716ed0cde4ee94c713be16842cf89e311da2782124c21d2a5503a69a681ff15210176124805d01d204dc19b812901aa0edc1ac80c324d64e6409981e9156a145c28d85110baa175c4e089051fee2d2402a963f09e6468427c424980ba2e9409b8129049207fc05280c3156a49aa02ec0e9174a04dc02e8b85049207fc5ab8b54970b03a45d2833700ba2e8c24681ff01a2030c9db8b851a6e33a409f8cae970b0edc97c95db170a0d22485c513057d1b660a2813f1ced0926068807e81d31b6409b833702520edc07487ad2ad21bfc12483910eee1ef45818b99103221ec48591cb24d607fc95787d18fa20e541c88cab192a050c64c4b99876e1b6407487ad04922c0c3bb813701aa18344098b77894a04425a2c50f0a36182a3ffc25b1689092636c83b701d255a412486a30ffe04a45d28b768fff2e9419b834908ae2e6427b46d9974a04dc09480d5076e0d641a1829d0ffe0ddc12380d10eda183403f86d91fe903a65d2835928262fa438494cf01d24c6410d848e97d32e94588900306912e9609b833701aa0edc1a0833d269a080c24693c317d62e9430691a709fe5374a098be897d7123419b83b7255e41641bb94cf0eda13fc5f4c4f72b464be25d2c3b7278604a402e8337269a12340f484a5174a0cf498c8be918d62fac0a18cab17da38225f5c3b71b722fac64a4c6b866e017464c8de717db4be45f5c70916921b2c25b84f697d34d340948341091a07a45d282c502062fa40a5814119ba4be401783032bc6387a5f4d34d02520d0424681e9174a0b141db810317d204fc67292f9005e0c0caf18e2297d34834181802f2bc639225d2c13724d52e3e28a851b298e116c5d24771958a0fcc56e433781aa0edc19b87a9019a1dc4123860c96af41241a0942c8ee30cdc3d68771019a030c3d1805d02522d5c0ff834306820cec3878f31171e2d54099851f057d2e3e5a78b8f04622d825abc3370f5a03543b880d109a603343d1876d00ba04a40818359269a12340f484a525f249ac1818bd316ae2a125e9cff50e1d2d5e7988b5700722f4c5f48fdf1cca197c7954be997d2050c8478e4a97d338943298f2a97a73dcc7df81431d652c0e101934c8ee30dd419bc3b706ee4d340ff84a526322c0c24680c301a201745e98333066e1dc46c492f88ee3086c13c825d2cc61dc412b4bd3876e0ddc0948ba896070a74387870d04a62c441a4461f96162c0c30f8a9e97530b4c8af4ba58c7619d25d1cba31b9236e25d1cba31d32051473d4ba3827e04e476d4b939d463d9c09f8dee97231eec3de887a971b000c3fa8f9697172e2c5ca85dd17192d565aa8edb1d32) (q (ReplayFast.packedGroup 6 0x48b486d4b9fa34e2b1492e4b9d8b9a1f8c3084b9b89325a0a5ccc1ad04152e4e1b882d9188d2e2e33694d496132c24583885715c92e162b785072b3d13ae3e087bf09d516e62af85b8899b148c2e585cd244213342ba85170a3e141c3628689004213ba5bbd22b0115083e185820e96e3322c646885718c92d5e24c82df014e0d3a5aac6cd2c152d4e283856f230e516a57bcaf701b92d4602185230aee34ca5a4c45705852d1e20f82c0968b1e9c2be4b3790a628e258bc03327b92c5614380311541057e0af82e321b12c4629380848c5b18b45cf473584ce0c94989432384d61cd4412429384ce0c8c149467b8f221f5c33d876a961b1724a6d4b0b8a66022c9fd94fa960b20fc8434b038062062a580c04f00c61b9caa24aff8c8216f46294afd82ba173c8918de90385187e170861e95c305948a14adf808649dc2888c0f09a12b66024853300664aa255cc93d2a4d04d61ee82fd0269121e43788368003046418e82c51b962ae400182c71d963bc456c8ee301ca38bc299942d1df2520c778831d01ca38bc49e901315be00042434adfa19a40b417491671dfd121ea16848695b32ae400182c71d96087408c8dcb007a0b1486c8ad90d462b6e95d8b2e95b33bf43ad8ef0957304646e58ad91d962b6c71793391dc63bc41908ab895b70c740728ada95b3046456c8dca95bb03940574ad9863a2b6456dd3391dc52b6607280af2bad0466165800305923b2c238868b05923b2c67e8d01063a3bc456c8ee301ca04647174ad98d4656ea08cc533006e0b243ad8118959b1c841ec91e8958b02ec5624ac7998e564467a4ac5808205d41b8857101c509961eb82c10446099255cc049258222bc8664ab782e2450a55ac7dd037d2ace44f9340955754149959294954b016c36884ee8beb152c2fa4aa38eaa4bdcaa24aa180924d0a44bc653218517d62fe85f50c0a225a183c54b060d2a7601a92ff22f117be2ba85ee953301248194a95809e46240314a93a8ae3bfa548c28d1d952a3eb318784951b15cc06e4345882a0d1220dc45510ee106c2554a8790ce512a3e6c3bf0f9929f61df88791559288e3d0953e938710a4a5449bf92b223ea4dcc42527b5207e06e80e106e205e2282c5850a121414323881f12be597240fc5850a0a24cc5b846498c92207a4dbc5330a6236924d4c4a522dd242e2fd857c90ab06848fd47fda02a2f123ecc4fd0b511db617f835c8917012424546e183e2026a32ec0570a8a457231ac5490cd206b4898461f814a2f8230ecb372229178e01796648bc30e8c5d545df8a4a488a248c16b20b1122e80990cc889b258400b84f5183a144c38d84cf09a2155491043f788a2039c47e43f5809214cc44a892f127e463c69784da87a301245da43758cb2197476f431b8fde45a213ac5d526e509c622b833b095d09b622d8838849712dc25e86ac8487116c43784ae80bb035402e412992162e2a068c13d1b75030e8a392b680bb01742138415076e04a43dd87a30f9e122c06892f90186092a0a6c0e51e8104a6121826d04e204a40a6805d076e044424c8f5284e3053410186768253400c02e8429085604a2125c24b044209e415d4243a006053402e8427085210ac138820301a20dc403f8242848f09d412385e10bba2d4213acbdd17ce177c5ac4243848604a418d427184da400c0a6805d084e10a421580d106e201fc13882750637574470542758cee04a2138c677048509b602e83b7093a0442132d37307b64c02125c22125220b02123c49116a5090e5618ac50b562b0210dc70f20161c1a0a6cb0300ba10a421580d50c1904a63b6969a80bb01741db8243071a129c10181ff025209b413896a482530edc02e8243071a129c0fa81e903fe080c254812901aa0d64123814d0f52537c435821b01a2030c935824b000609941ba831b04ea531c02d802a86eb3a3c0a1813f1ea241246ee4265800649ac3e8904d16c6174c30e83d084970e3425381e903ea086c254887510d607fc101839504960994015805904fa1d0413a83750c6a1f442cc8b630efa20621bad26b06ea361427b870d10fe56dc7e343758dc24f3416142758c2a455418d426593720c944db424b871a0e5413c89c304ea26fc2d589c4829b091c1db805d04860e3425381f503d207fc101812901aa18340a694cf217649ac125826506ea1db41fa437584360e5413c837487eb0fd41fb8e97022e2a641928a9687eb2aac1928ac684cb0edc02e8243071a129c10d81f50406035430681ff072a04a400183f706ea270413e87410eda2b84563872f1ea9092e1db805d04860e34253812903d207d410180d50c1a091c0ff8adf049659fc132424b876e0174121838d094e0534a67821b03fe092c55c426587a2045c551424b818603441db805d04860e3425381ff072a271c015832513822b320a6c24b029a0edc02e8243071a129c0ff812915ba0edc02e8243071a129c0ff8203025216ac56d414d84960edc02e8243071a129c1018247095220fc0f481ff07ea178c3c983f704ca26a446181c7029a045c30f8a9e87eb0edc02e8243071a129c0ff82031612092c02e83b704860e3425381ff10a90f469358e8c84970edc02e8243071a129c0ff80d515fe0edc02e8243071a129c0fa820301aa18340ff8afd048e0edc02e8243071a129c0fa81e9025203542f0824b1772) (ReplayFast.packedGroup 6 0x12dc40b8b8d14ba213453943bd867a05a41de41f5867a0ef40fc81f503d203a470f88170c0a10bc52d89d50b5e2942217c85f1389109e19e81e90dde0efc28783bd03f203a428d84b7155a18245c689c6877b07a419e80e9096e0074013837511c60ef41d98beb2662515c25443bd81d212dc1ba833d03d2007401380db01c610fc1de87a710261f7c0f488e30952145489d41e9867a109c28e80292bd210bc19e8e7309121264074851b003a008c28a80270972036c071843f03fe080c0f48a232ac6026c319944b139110be28e80291cf5109e213842d085e10fe074801d004e036c07182031446387a19ec4af01d2147425b802906ea238c19e83bf087d0cf607484b706ea14742578029174e03a425b837511c6145428e94a114fe0cf42578e99097212ac1c1878f06661d143ef88130f4a13dc5e9442b885640f221fcba709550cf619e9319067a0ecc257851d005210fc6f1433d81d20cf42578e250f1d238e28e851508ae5b1a3c7c0e9096e0dd42578735805239d221fc3411d2d0cf619e83bf003a009cb0a43759f221d447d0433d94460efc19e851b0a1e0dd43048175095653445c74375867a0efc74780e9096e12ac22d83750cee29744218a5e867b0cf4623851b004e412c097433d988e12bc74c86dd01d212f425b801d0976009c0718a23169215e439a885310862864538845b20e6472c21f833d05be27ec35690ad14c51cd607484bd096e12ec50d8a6f0746211c3c78a7308b641cc8e5843f07c60cf419982df06ce27f450686ad11f6299447182330e692d26257890d01d2311c00e802701c6288c7118c2d1c3d2436287801d01020d0404244af803a009c2568ea32972109c20b8b49121a12ba5a4c51d00522d22751c51d00523a8c257845705793a8e25683b3077a1474014801d004e5a641604e738a1e00747394e9f8c5641ea74cc0e9096e27de7cf87571f21102e20589f69d2f09c415e4e8f8a3a00a4af54e8d8766036a370c0230a2a08143704e7b882a0b0273bc4b7097213da739c08503f2020a50bcb3701d1280608b8e94845f28041178231142d399651686ff166d398e37f8a4a9cbf007401380e09cb30f0c811490b8f4e242a23ac4751e6e11e476a447588ea11dc76649c9815a271442389c8813b02740f680a09ca712f425c8a37212e27c2724c6270b29298653486eb14c138ee3de87df22d1283e014801d130e424c12c4a0d941a214c5074e2b94921bc44f94e25868234c21bac3751f1a19947704a798a3a146c1df8a790955387e70f8a5b10a62972711c9e510a6278a70fc85910be29ba704ca4310b2292a703c63d218537d650a885114392cde6f78b37147537be430885b14dd379e4308a5a9bc703a4698c9c510a6271a074c4b71f4634c40748fd52bf23c026e4d36500e936e60c393529b6f29242d28a409b6b273c2d88a489b574b6c35f4da1a02624b4b594d9d8dca1b9c4fd4d73a652304a69bc2730db534ce21282c093ef27dc3788a6281d334846b980e9014639c2074c0e91a6e34cc6b980e51b4d35ce0748e191a6236846998d9d1ae634dc7b0851d0a2a00cc6d592e7112653347f74dab80662b64262868b050243d479a4da189723eec69b8f611a6600e46b9851d0a2a36847f74d9d9ae634dc7b08d330a3a145425c8faf1fae00cc6ce8f231b430a1c54a4d9d9a6603a4702803309723ebc28e8da1115a22bc49190b5098a4b9c34582811b393686b4490169b3b03a487a8e049ae7021c69b8f611a6634842878b15250202b445689230eaa3c8c936969f1f8934de0748d2101523862074cd3701d2021c05a8d329a8700dc26190ab12420c84a484c199832519269bc07101d2021c0568d209a6312e47dd40e99a6e34c40388d331a4212dc25c80a701d2397c71d804f260934c669980711a4234c473180a727c934c60388d21096e34dc05394571a6203a269bcd3301ca39c2699c4b71f4534c63a68e729a4312dc25c84f7137933de1478aa099eb290c2cf85ad19e72904a6389ce99d31e943534ce5806e0b2c952807499bb044c1e49009023605ec8964ccf8a9245da645c35919165884b1f4cc7870642ba657c54723a92e263a88f5e96f72e241f283fd16f532ae2e484b70aea15bc5f34ca98ee646525d2c301174906960d2917492bb192c4ae4c99894a02aa64bc04925a932563ab8f60991f151c39f4c8d92460fd2645c4bd24512bde0708af7299d30b633b849b1b513076a8296a112690c4e189871d05860af41e982e68ed313d460e46ef8fbe1e74433881283c711640f184a68d2b08c43c886ef29e2266c4ca895912961a543b48c2c8f170ea43c5908d18c931ee0ff915898ef11ac1968aa8981b0b9486c4b21964216b42d88c0c98a73b443298ece86cb1e5411783652872314a4dfc365137e3fe21b4c8f906d131b642d832d08f926e6092845f137131ae21993ee98d30eec19e84a698cb111c23e4b05877a456425783e31609314e18f94e898974ddc0504c498742539a623c027003a036a5f6c3b3084e12a25f5c10d00b909ee39f827b0e892fa601a82cd00e92f9e9d891c48d0f1a1c36b84bd00551c9e2de853300da196caaa948b0e521c9c04794bb0c492f76abc800297b315c42bc91f497931a8c2384bb98596000a5d5c8ab25cd2e9e1808e6a974b1c748908e6b2012538a5d1d1a720c2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x45c11a931904b2286c3cd87d316ea08bc5254259908603a2117cbdf0df208ba11ac84314a508be074884314ca286c4fe8a6b073e08cc395897b06d225c20fac843109a29720f8c1e901d2210c51d41e988d603a459b823503d2292c37f93b683d308d40748a6503d2045c529879714964edc5ef86dd0df227f498c8a6b074a0cb41348a1b0cf208cc46f4117803a009c5118aad217a12dc25d85fd07790406233950a8103045c0408101026e007401380e31446036a0f4c85b10ca297208bd319010302040748b3703d2109c2128101010203a408b81f1102d045e1ac87a91c76009c09b851b02661474014801d045e28f450f8849146617ec06e81f5076e28cc09b850f06ee450c25b811703d61b646e0813b1b5d07ae10089ba822f12dc74a8de1022e04e44f481eb1da908be1ac87a91c76009c09b851b0266143c25b801d1096096451485fb07d203741db81f11d2a09841bb822f13dd109e0808137010203a400e80270972038c06d9563084e17ec4308a310b4a28ca213c101026e007401380e3067b1e9c25b84bb0af909861f48a0083d3040409b808101d200740138a3904c207a42fd80e301d204040408a3904c217ec2128137003a009c19e80dc884b1ea43f2842110250cf61db87a904c204dc28d850f096e009c0998a2707d207c41bb8e95022e27b4117c1eb08ea3b5464e81391bc107c628e802903e907a625b84bb168a205c080851d005207a43f281f103eb10cc16041f1826e007401380e283d3040409b801d004e20443d480e2820307a4074886103ea07a40f8810101d208bc300826190ca296a117c26103eb08bc0f481f1020203a40fa86010dde21944278a5e83eb07d40f4833d01d108be0f480e9045e07d419ec85b067907d60f8810103ea10940ba94ce884b07d40f481f1020203a421282610c021ea48448258884b1474014885c84c312bc07441f5810203a40fa8b3703ea07a40f8810101d218044328de684b3096452f884b14b50966431885114e107d612c81f5020207c430081e901d2396443289f4845f1eec0f884bd0976201c1be902283eb09643ce810103e218040fa868b03d203a425b82610efe341c4098437045d09863ce87bb097a12dc25d880722d21bbc3f28df504663c341f28a2510a228a212cc1f504b2286c525826117be27f2130c4b72159096611a81e883eb07a40f8810101d207d425e84b70c020964b2d8a5910c6298a12cc23910ca29620fac1e901d207d442d8a6483eb03a40f482391bdd07a604080e9097a12dc0fa81e90d5a12c43d28e6483d3020451a81f503e2040404080e9096e07a459b8f1504b227c411982311422109c501425981021c1482141e98a3a12f401484bb0c0228cc426885f147a28e43ce86ef20e607a20fac101005200740fa8259084a10d421b826084b30964212c08103ea03a459b842526321e3a212c029003a261ca6c425983e2040404080e90c0228cc426885f147a1bbc51c41f583e2040404080e903ea096430087a5102628cc3ef884d1479096604080e9097a12dc59b879f1cca1a9a0fac10103ea10dc16f808101d212dc732961083eb0404040851d03ea096420f91e884b303a4014801d04b2424c59b41f58a3a10948f441f1820207c428e8081086207d451d4431810212dc42b8431096228d47cf86df0dda394a218c4b701d2215c78a8b8d01021b8411c8a350e0a27c4119823108611c163828a2c8863280c2188a1090af03a43f88081166e03a425b8b8d0fe21474014885710bb10c45a34857810212dc014801d0f1e584416f8a0f04c11e3e0748029003a3994516870504bd07c611a81f08dc303a43f884af81022cda217c4bb0972392211ac85b01d107c628e81f1020207d640b8437005234ca0f8c1f11bde03a20f8c10103e207d419e8235084f10c4a674235867a08d450d823914ca12dc85689fc877b1e842be4239897a12dc11c433d897a12dc19e879f1cc61a9a19ec029003a4c6412f823597be292a0fac1f1096e00a400e8a0903ea08d4130825d130e0a741958f40846b00a400e9093263209620fac101097a12dc11a81f504731e7c35642358a3a00a45a394ce83eb07c45328a09096e286c11a8f1483e3040428e8029102e1e7440887e503d310dc1604101810203a44ec810103d2278c0f8885d10a227944f3879d0fbe20420f8c1f113ae07a498c89e283e3278400e802706c2036c0f489e30102276407490b310b627920f4c10101022764074885710c6212c4f289e113ce51543d389dd0b5e272c33b89e1040226d2080c08113b203a4080886113c5040604089d901d2040443289e0820302044ec81012166272c2fd89dd0a36143c25d84b92d560e0c2cc85a313bd0406074851b0a1e007401389e50c22215c4f18a232c0d02060f4833d03ea07f4013808108b6007410181011d1a12a2080c33d03ea07f4013851b03e204bc0f480812012147401482c3067a07d40fe80270a3607c409781e90102402428e802906660b02040c33d03ea07f4287801d040a0204370820303e207a4074851b096e12ec011802709720ef440b866904721654080837501d2147428a94a10e8a550c4e4849f1a7641d21dec33d03ea07f4013801d040607a407484b7077a2e34539884701ba29f453743bd83fa143c102851b0c2229f469841f5877a07d421381e901d2) (ReplayFast.packedGroup 6 0x223c25e84bb0f5641cc510843106562814125843e854b292c3c484bd096e12e484b8a470dca1f144c9899b12de2564152905714890a9625c84bd212e291ca618ff9141608941524403939e16bc52443ad897a12e436e8707200212a45058723064e1d821a8cd2101d221845168343040a0eec83f40398072293443680f10c5a292a01cc271078600e45258873204500e61388117148e1cac31e80f110861f542308879148a28b43c886df0896513c4d789b11276252c4c18ff90ff61fe43af803908062efa138c9f306a229241388a4b01e220fc43c886d145a2934196844b075a184c19bca470e561b9c19b944e875b0d445248271149603c443c8a2d10da293422587d513e60cb41d2883f075a31b448a89ab21a2208c505872b086a291a1d6c9f304e2292c1a88a4901e221e4516886d149a1f5422583ad14261b74196883f0c7a348428e8029003a008c28a802709720f8c2008403299e2814206825300fa1c2c21a874514161cbc2178e172cd23ee21d6c3a50f2a0ff448b8c6c84e30d445248d210a3a00a443980e90c5a29344278a2d040a0efc138841b05850d464f98d21005200743e186f106a21c3c52283ad149610dc0748861108e28b4526820508b610ac12fca1304be4d2a21bc83f10d253c452686131326169452343ad948a1bc431e84b901e2214c2ad899b1f6e260c1d68871145a0cb434a87610eca3d6c5028537218a0b5c70a43ad949a184c2578a470e563faa1a8c35101d203c44238a4b149a1e9469d8e3a86a327cc1a88a2d10ee21c45258a4d0ab6264c4d590d11416348419d8d21040a2b721a8c83f13e60eb437884bd09760cb469d835114961e944348a4d08960d9c4ce888f08fa13ec3c2880307c61e9421b8a1304965b2c50283e7144113ee28e85150f7e5284b5f8d8f0e56291a21bc3e30f4a0f94b658a2086cf1f143c68559147d0d4623583ad0f8612f425d87f10ab613ec43e8995133a23e4447843714421fac83983510f56284c51f83fd06cd102e2d085af19e50d6636e84bd09721dd43d28359081518b63ce8e3b06fa531223ac487067a11d2315c3e50005156625b84bb1215102e25e84bb0ab2102c3df86130f4a41da309c4bd097212bc36945fb9f9e170eadb8f5a8b4b25bc395897a8b3b12dc25d87af0af9092e129824a8ab336744fc86f114d112be28e801d0046145401384b904f61a1c39f4359a12e12ba1a8c4bd09760d649e5424d80062cc4126835089f71eec3de887c89d31d540a644af94c21b7c3728a6284971eb412544618e021182254c4bd097234da1c9c38307260aaa23ac4a913a611d44e844a9895211d42d38a50895329542d68a4e890f146c25d8515097216542cc80fd0c6d11d62d1859f13a9118625e84b70f3e1a9a22ac7430e5a3faa229c445100110fe078883f1492288450983f10bc110de1d2844507d631b221ac6dd01e220fc25e84b90f321c8c19b8822886311141f5847c885f114c9c444298eba2e22213c16f17150d9e3cd836685270e9414944258cce2c3220cc4011759105601b84c4877b1a6c98d43b38d46250a1cfc03b2b490c5e02a86c8852f0c5c14b43698ab218b21b2c54315490cce22d962a81e31fc4078408d805e023218dc02f134d09b6ace955084c3150c3e442598a724c3a121c5412b0d08be32293948407150cb3e41f7821e593a060c1f7018107f65a68c1e83eb144c4a741f1827a184a0f5c6671a4d068e0fb81a283d314ec2e14117897a12e427440f181d2214c08b80f1138a07ac0f481018a3a00a408041eb81e207a408b833b1389045e07880e903d6020456e8d3082030d0415e40f183d20efc3dd81eb03e212f425c80f114f212ac1c3838d08b6115447191692632287451486db0f0e1e7c1f88a4d17be0402078c1e9077e07ac0f8851d00520f8c07893b717be1be437f93190f9e1e1c3b7810108b6090c5d38486820327fc5368a67143a0e7c11989be81e307c452681e9077e07ac12180f102e22432078c1eb03d20f8c1df824303ea26f40f581e9077e090c07881170a36143c011851504e202ac1a080a10c560404339876f0c221f344e186dd140a282c4f98a13073e0d920fac343137903c60748e0903d607a41df80e903e209641218d3b08b61eec28e851b0976145425c81f50fa645fc3e786f90ede09b441b86330e8603c4b5c41f583d20efc55681eb01d207c412c845b0956007401381f503fa10a406e41fd90b228520fac3611cbd07a650b81e903ea28443ca80e9145a4edc5ef86ff0dba1be44f88a35146e0e7c11982690cf2237c3a992f683eb4c6450b41eb83d207f407481eb10b228ca0f5c1fd03d207d408b81f1147a10bc51881eb145e168c4e641fd83ea08bc0fe8117004e007410180dc845f07d40f8851b0976145425c8261071e0e1c22d845908aa08bc2448a5f145227bc31b87a30b3a287452b83f12da1098613081f5077e12a428e802906360b0420c851d005239ec21f431b84c207d41df84a9085a2fb421f426181d207c412c848d03ea0efc1309461090d098628e8735066613ec07481f104b207d425b85150972118481f8e090df213e212cc85914bd07d60fa885301d107d607481e91472096470f41f181d207c40fa4259840a271211ac3b308aa1054255422f8a3a146c1c88455063507d6423884314dd07c607481f103ea)) (q (ReplayFast.packedGroup 6 0x5cc9f191a686cf34bca354357858a381a1a8cee906ae0d4476993111b950d461b38dbd1d8e0d4476843678a5a372c0008ef9005e225a1abcee906ae3b4c2968f3b216a2504b02854e86af3b4c1ab8ee886b71a8c10e82db15b6450a1abc35729023b2c1acd1e319590d5e77c835700663b8a1abc52d28d23b8a1a8c02f0a5a314ca4183a72186250492682c5216a04dc0a5916300050a161428aa2867b20ac647433ba7e6549a19cc01d0a4a465c89985cd0b96141c9108575165d0cde0ac85c11cf90cd63928ee8864f0c5473c871d135a0084b304323803a02e465042a582a249aa13ec35506ae221a13bc1910a7a05049a942718f564772137c173285a173c0e1425f81461242127cf3f01ca38f20e1c01d017200ec0978de9038648dc953424b908a212c58942398212470c6b6421b88662ec20ffc01d04ee09f40154117803a1194669410190ce41b2078c6f3208103a600e87e9111620e2040c3d702aa55bc1614039805e42da014c02f1529007673b801c8047051c6dc401d803a28fc014801d147e33d40118081107e21e44368873145a2934525844b007241a44f9832d066e1bcc3094039804602044398a4b10da29343ea8879145a112c28e84b70a2a291401c8f9f01d2045c4f9832d086a282c3a2872f1f4100e636e86df0c26291a014c40b1491009e0c38726803b009c00e8023010212dc25c80291a7645a47c480f1148216147cc8667007103c601180810976145425c85950b3203f4414912c804f1eac3d0802681d32934011851d096e1454523873f0e563e82014c0230a3a12dc28a87bf0f7a52845238a4d0e56353a013c01d0046020425b84bb09723e245248a450dd63e7c01481eb0b2a58647cc401d8046020441f84b709760cf4013857d0b3a1e845258a49148a284c37585e11f3e10241fe84070052276c5168a0511c634840fc801d068210b403e8c6908dd033622d83bf10de12aa02ec3832355008e73b80228073146c28a88290c6100a638784a90e0d009e25b84bb2c45008e01c8a4300ba28b443280e901e22204441879d2b3a12f4014801d0976008c0138d3b100a1e143f28803144218ac509800307d21034066847481e3040402e8039148628b443280e901e2221452584bd096e12ec0ff84610f3e1a9c11c89f320e61b743798225074a2884523843104d2238448c41ff820203c469d805d0072290c516886501d22214525959d097a00a400e84bb097229143c8821b13e60e9437681ff0496291c8008a0b088e200451090730f461f1c12f424b948a27cc3768d210a3a1454358867904d21c2c46f8231140a0cd422a8a0a843703c40808d3b00ba00e45218a2d10ca03a4442959d1a42045c52386df03fe0ce450594c30e5a25bc4bf876083ff12f425d84b901ca3d347ad8f491c821f1c3c296c510523d62080c0f11a76017401c8a43145a219407488852b3a12f425d831d065a0c9c4f98a0b08ca03949e788270f0a1e8467a8a3e81e334ec02e8a2d0072290c43280e910ce29241d4959d097a00a400e84bb0046009c71d88050f4a1ea41ac8a451426265c4ca899d11f2223c1ce8a050c5628841588a0b064e1e2c80283fb13d626e4206405d8072290c02e824b1a7621ac71d80e90f3a217c524405d9a42017419d810080bb086c52580f1049612ec25c805d1056165202eca4b01e2092c02e8a0b10de292425c84bd2002291c37281ff04de1c342fd41ff81ca557202eca4b01e2092c437845b0072290c690805d18f636d202eca4b01e2092c4378039148612746da821b149603c4125886f149200e4287845b1486146c25c81032ac603d40ff8a3f0c1201744f98e2b0bba284c1928f45160a08cc0278bb482030404690421b949603c4125886f0072086a0ffcd21068607fc56e424b8072293452184871482186428d85150c6234847e485a70cc2273c0ff8efa843736dc521403984e200e4524824b04360ea41d783a3145a273c50980d500ba28fc07a85a11481086e5248a4d108e03a41528d21043628b41a1820510ee0eec52587890faa1f144c989951356252c8688a0b08ae129c1f187fa84372924526884701d20a94690851d08d621f41b38993133a25bc484888f06a20f8c1d68a2106b61f941278a13076a537c10d83392469093e1d68a210fca0f8c526851d005200740118515004e0fec1fc840d140a1804158890f0e8a282c52284a90646291a10dca49054a12f425d87a9076a31aca6f8785140a093c1cb83910656086c69143ad87ca0f9c5098c6b14090d46225884708fa0c9c1958a0b140a0ac41e78a20849709c401c8a49054a0d4441f886910e2292c516878907521f144ca899d11f2223c1d6824b076a0f0450989cf07fa31221d6cd21063a0cfc19c8a051416100463242a5897a12e436e86e5212e291a125c271007229241a88871145a147425e851509720a94125909720a6291c13786e50e86282c193872d1eb9092e138803914920d444348a4b10e228b43c483a9107e1b743e2899511f20eb44ce888f1296266c4c184b904962814200832b06f21d9c7a4876522a25592125c24b289a284a1d6ca490f120ea436e87c51336260c1d642a580722924138835110e228b41d4886914961e2441f8403147e0a9436e87c51336260c1d68039149209c41a8886914961e244388a2d075220fc36e87c5133a) (q (ReplayFast.packedGroup 6 0x462c3518ddf08e2000c395c14926c11c06184800509d2187eafc8df08aeb3834392857489d30f442748f9f0c3e170a274c3d10612042427486a30c3e1b84ab28941216a57fa370cfe10eaa3d4a274cfa10e4a13a21cbc5251f2d0e461cb83910376444a002c309000a168438086e08e4f152c25e4701abf21c043938da31236384a393c5c90a8e467c6f847019baa1c046f8870f8a96148c37f470d98f21cbc61046e18dc2168400283090cc24b3c0bd817d0e0b448c6dd46e18b421b82380d3d91c251b866d18e170e4a1b222d0c00506121684370870516061c02382c30916061c12383c5cf09791c1637083d106123cc438386610a5a153c49e892d0126541471a8d0f0a961c12383c52d1e2619842a7961d12791c1623a803f0a4e05cc2bb91a7055a147434c92210a0e4c5a380c051204e021c33092cf02fa09bc74244b78a8e17248878527096e1c6c0b98bd927991bfe2e484bc8dc3149c2eec71d096d168600283090b420f4437085dd1e2a1d54784842d807e149c21646ef9676000a370c52d1e663e84018810924be05f4a368ec28bbb00c42ee46df815e41222d0c6311c6e3ccc39287551e1111de2d08f6108ee000a36dc5270b92152425346d987e208da369c42b2a790016002830916063752364c7551bbd1a1e05c911d1eb11366a008b0b02f6136233dc0510cb64b3c813940102f63f9ca138ec285bb50040bd867e85270b7400141858a8e12f42579036830701448138fd91b3624f48098d590d0e4f22002c30907a219ec00280512aca5404a009027127a25044a2817b030a060c809892d216a462c80b95450f6e09ac58186c90da61d5436c803f0a4a39fc66d93a7026e04246b68067074a237414946d396060144ab2893d2a0205ec81394010da61b6601f8525010e4afc0ac93ae8da714b4496946b0afe3a24742854707764354a6646c99d02509c789467f9d0e509c79644d9a96e3a920c5c30b06a105fe3db87b909b10016184867b1606559449e892d2a8a1edc4a090b50a5a51ac4a2918b127e22f44a8865b096a38dc688818b021254142c48583000a019c79682692a263a1c09e85c10afa206c60a8d6d0bd219fc3eb856902fe25aa356c3bb11251a9e0bd946b21364f2234ac547294a443a343d3f71d7918b625e84af0c5919ee793863196060c22316c5d10c57488430ccb2f280a499a309c04f006636b4aa2806320de13121e8d5f90611073e85481cf07a118060728e368beb302c79d8e47112517762d2840e8b5f46bc3b045a59b42224a1d4c941216a12fc0278033249e0ea22d0c4732c4d167618a82bc8b2b140433d457d80de3b5a2bacddb0eaa38321cfc103073d156e2a384ae8ab34d9c31d453781764af200ec01d1915148600e8cce8a3b00745ce451b803a2f9a28ac01d27a1143e00e963e81ff007407f4257803a095a27dc01d0e7112f600e9132897700749a344b9803a1f8a25bc01d288d12be00e93b0895700749b544a9803a40aa122c01d0489129e00e852080570074015449187a60c4415f448785d2317a23ec74d011111d62ba869f165d11bea558bbb2421118649e90132a211176809845b927a54f222bc653236e54f222ac9851279112e22e82c0887f22fc9344433803a48b4291854b09a2133c34e85f50bde2e12206c52d07f6520a1d7c04f0b92247c33383af25551026171817121b10fee018804f096a24f413e83cf927a102449687b72a890ebe0bd857f0116426ca3543518f7e5962184c3af06a23ba429683fb081a0c246e58efd22f23dc47b690b5026e0b1416689410eae000c2a78f010c7a203424d83cf28750c2620683fb075e00c41a88ee901261b746e584331dfe0c240448ee3282e340c6e582c5059a0c0421f430988663bfc6e5803106123b8ca0b830b1a06372c04982c5059a10feaa58002861310cc77f854b1b9610dc1849544886f24bc65d89348867372c018804f0e4a02ac7179257241e44545f482c500061d446d08f011126126cb5b8062881b0fec1a88ee9081a372c77e84331ee23bfc5878d3f018510d641583ba881b0fec1d783511dd214b436e8dcb1a0233f477c84331dfe10346e58031282e0b142a5830b1b960b3438e903f000630f43588e7d2a8a5a5c6bf44339df21c9471792570856483ca93924d1df62c3c29580c287f70fec66f8350885f00ec216c173274d0fee1fd83af1dd214b477e8ef922f23ed444990b51dfe24b44a087572a8a51ac2a795271e021ac42bf863d24fe3bea215cda11279106e1e0948287f71b741d783511dd214b41fd87231a0233f477c8c33081b38bc205d483081301b4018804f0a5a12d449f893d1282404c49690b5202e4f24aa2946b00c609ac22880ed051622e428088c512ee1afc33f88ff2916100e2e0819887f73ba41a8852d1df23bfc3928e2f1b4232421e7c3b908810ebe765835128ae0eba1e0c93d128224b485a8b00875f40941d7835123fe3b2a1ddc04f202624b486693c52a890ebe77183af06a23ba41dd8725016a372a1ddcecb15260d421dad39b18950ebe1d7835117b63b2a1d7cee300663ba429694691df10ea6019893f127a248c49684c5238e55121a8ced31dd200046e2875d1e0252041a88ee90a5a0ea47658f3b112624b4a3595050afe3bec1d6c5c9285d0ea61a8875b1dfa4e0477183a395ba41221ced42d0aee) (ReplayFast.packedGroup 6 0x250485a8477193a04dc0ac852d27ea24fc45e8353127a24b44a8865b096a335c713874d28d655142e0857d10361acc2f487d70f26154438b4477a2f238da225cc331ca90eee1dd875f0c590eee16e81df077611dc720874d23c63d7a04bc2db043a45842258097094d0eee0ef82dd039e0eec29684d70eb639046cc830927ea17d478445c3858e000a23bc75b03bf0b740e781df00e2135c0138f9f1b3239b216ec4d70c62170cb46830908ee0b740e78397193a056475e8d59115e24c492894571fc1170e318847705ba073c01d84d7072e3c9c9fc8309274e056475e8d590b8622ba318c2dd0ebe11da29bc6471fb1136614686ce88ef0b7431644618a4a00ec26a86190abe1c642f385bb094d10d6a008ea485c31a1c74942dd80a211843a6808703be14b426b82dd086a5a34170830901264fd48139401127a24b4668857f08ee149490f90d902b2149433d8ebf19e2156c92e85d10a6d11de26b968d061250043a6945709b110d616e8461010e073c21a80af23da0eea21ac2dd08c2073c0b293a907771d6c7a042dd80a2135c1dd84352db20c2481382dd161510d61dd84d72db218c21ddc46107760144230874d08ee17d4a9387571eb23d848198893086a3d7a2fac9410b8742d48bc44778eb6118603884d7004e059401d847700e2135c01381df0d5a3cc42e1807109ae009c0ef873508c2321c31e86590bea3fb239ac4612a4d1ab67ad85c3038e5b1439a8c870cb23fb47f2882b0d5a3cea39ac72300da0fea1ddc75b1e110d4e1a98cc4839f1d943b3807109ae1cd401380930612077c2968d7b18861d343ab94ff1b063f847f18fd90c7a151c41581cf1cce5a74185896519f250c44d0916c839f14b46218d830066013c0e783bb112649e23b2c73500e2135c01383090a5a1d923b3c7350a5a01c426b802706121d7c3b2cc4327e91cd60ef84bf09ae13e4b0b87350ebe5a3405484b11c5a2bca3afc75b1ea51cd6b0b862d83be3f72312d64b292517d63168fe483ef2b642fa41df80e2135c36e802703ee077c2b6c165254107de2b696170ada07dc02881df1ea62b643128c0b1b06391c4498bfa8adb1cd40fb806d03be1c8c03884d70dba009c0b281c70ada3d043af8f151e760fec44995270e3a5b0c7cc475f83be01c426b86dd004e5444809893d2a4e321c7cc863d0cb218b47d1456d81d61c8c36e93a90ebe15b4036953d2d8a0fec796475f80da103468b4735872e07dc07581df00e2135c36e802702ca3e5c7a98d7b22863c9c79d8893125a15b48588fd88c4b24f44a09013216a405c79d82e922ce3c9a0fbc52d03ee03943af84d7075107de07581df00e2135c36e802702ca00ec29687350a9625540518d9909d251744b28ea5209e353496c85c10a2607dc0bd81ad1f321904a93893d125a241caa286250d62541a39ac7350a5a1d7ea418e668e6b39540ef8941216a24f449680eb0e6a1ce67208f3b1c6d1cd629286a32402336430c95050ab639a2369ced92c1d18b60b282591056144c28f871b209e4d6440581ed22d915b68cb85250ad916e62af8e9a8adb151c31643cf8c7a54b2183d60d2285077e0ef830700e2135c36e802702ca00ec3aa83cf08ef02a494243cf8a5a3d4ca8e8f40860f077c7d096171fc1077e03884d70dba009c0b28d850a4a366405481df0eaa3d4c3698e4083bf01c426b8027038e36447378fe12a7a0f3c8a18f32830712b423b8ae281a31524a7e4027800a009c0c180d1061216e4028852d2aca5404a009027127a05ec496946b0afe36ec70985470e69034600280270306385418485b90a5a4fd400280270306368c4a08937127a24b418485b90cb6001401381830e460894068829d2a8a15b43588df124321a8c289870915da1f0c18340d1928a462c4a090b5127a24b418485b9000a009c0c1852d012602c439c86a3196e377ca3595450afe1ac4084950500ce384c140916501a220ac38487410f964e72068ce190cee077c9f680d08e730014013818301ca37c239ac5d526d116e600280270306382a183c1090b71060e1848307030614b423093f48c2705ec0be94271d790c1e1848093060e478c3098e6d0cb614b43518b2f0abe153c49f895110361ce2309d1e30612024c1838723044a39542b6d565128242d449e892d127e248c32d804f0c2600cc6059545098a018c2b695f2860f399c1838fdd24021a8c3af873500051d7e5978d7b0a4a152ca0285730c32461c29084a71fb217644ae8ebc860f3e5c7ee8d7b09d25a74170830689d303947cb44d980a257e47539501204e05eca138f9a88df0a74237402789d2001401384d91c2a385c3aa91ff1bbd136600284e9004e187c18440278612009c29284d90ebe3fac73694010eaa3b047ad876182b232723afd1ff19591ce671394230dc302bc95f467b9cde3b0c0278b0b204e05eca138fe689b3009c7ee94230dc1009e26c8739096a0c2433d875f1f32009c72a475f8a5a12d4ab2893d202624b43af806d00a250045859027202e1b8c75f817b0e624e8ca12475faaca250485a8e69009e1c0401991048e7313641848fd92106399a33dc67b1cdd136630a8309009e1ce4afc84d91ca91ce618495f91f2d1cd60b88c0c8e0300ccab04575807a056405c821d250e450c015851101224172274c7010612001427485751c2e38543929565128a)))) (q (q (ReplayFast.packedGroup 6 0xf3626b8cb30612029c1e6448389ae4304b5883092d023f62212c0351cce08f626b8cb306125ac41d38e6919aa08f2209d2cb25f90d3e72796b1074e394466a905f1c41036606c84d70f490c9e7d087251ca908b6116897e81b3036426b90df1f3d036619381df01b2045c69d82c5059a000c291816f09325b1489b80430aee469c8b5869f0d321c0c6c08507069e418430882011c52201a08bc1df063a104a06cc1df064e0c742968413058a0b346a680032d8a3e642e4866901b23e8c5ff893d17fa151c1ba40d98cd205bc24c8d3b05221094a1d9443101a523428987cb0ae2220421e80d501960364839820b044606a408b82bc8827014401a806b096a01d4450930b113e36841458283202624b413e901727921b8c22880e70f6e473a208c4112d623e72208c7510c9a3e6a193c1df064e029ca8682c5059a0f36a3c800287971ad400143279caa5ac48b58e6883bf077c193878a8753104c20883cd0796120a193c32703be3c22193c32703be12fc0e784d70aa20bdc60c82c5049a04dc1d48309086e4dbc97592c119a20ba49e489410afe41540bd8d831d26186cb5992c31eb23d7c8e48f52875312fc2a880372b264d54a9c8f5283bf077c27d873483bf0c9c27d81cf09ae385439c83a903bd1e3ea348e0c8e7303946d1428598ea228c85a889f125a42ac4468797050a379227dc32709f60bdc300c3210652405c99388ae89f713ec300832689f70c9c9a082c911460bdc85a84fa8dff14b4a34868689f7039439c4327839e1bfc6ef86ff064e3d7c37f8f090f361bfc26b803509f60c24296878e89f71bfc3cd8035039e14b47a984fb0ca63d64861854f049a24fcacc87948f5345ac184479b89ae1e6c3d2d0c106111e6e37f96b10f3645ac7ac47a38a5a281a3cdcf410dff1bfc988879a8f3b194c7f0479b864e56e23ccd16b1e591e36b588e330f1a38d237fc327039e56ca27dc5050a5a194c2a7893d096a4e7c1b1432789f60c9c7a086ff2d6247047ac46ff8dfe3c223c7c6610a9e24fc7a9920f28351bfe01a84d721825ac4a8683a706120b347ac80031ea656646bf8e92881b135c86096b11afe0c24783905f1cfd0c9e27d840d0f1e4c4419385230a965ac437f8f2c864f5ac40e784d7005e43041d383091e4e3cb46bf81ad064e3a1a206c4fb081a38dc9a088a3216a1ce23c6c4d7218235fc70e830889f710340e78df109f61e2e0e78dde89f7135c00281cf0f321e2c2918dd50f361e3487386350b92479c33484fb1312014c85090710b311e360e78e128f17135c00287990f3a1e2c3c6479b8b0a1e6a3cec4d7000a073c2968dd10ca6153c49e892d2a0a374c5e086b10fb61d746eb479b8a5a3cec95a946a8f33073c6d14795a3523a4a2cec02105ce16723c6c1cf0a5a368c7098f3b035a224c3ae892d1c3258bc5e0478b839e382c19d8f3a881b10343c58f410e3a5b146898f588f171e2c206878d0f1f4c4478a478da622148c26b802f0eba4304b6283a70612445416580031e6a1094796478b839e377c26b8005081a1cd40e780510a5a0a1c79d80310d9e224c0bd892d28d615fc8e4877f9076384a321c14b0c85103620687230efe3d4c9888f268eff1dd4a9e8cb3005e0144036852d096a24fc49e894107f6483c809827d216a3414a42477580a21d9ea9e8765927e250490790b5222a0ca487e475faa4e190449e90c320260c84810440d839e382c39184d7000a071c39a806d08191cd60e78dd4879f0f3c1844631a80e4e9a219c54b086618c427e471782063caa35dc8030c1d1ace9458f3a8d5b183c2b7933a8d0f13a4733467b90524882318d22d24021a8c5a984d48c5b01ec21345f5a14639322d0c57f075915460a68e4088ef157c03d945888ab0a1c367416b82d63032225c65b06110eee0b5948e86a71154a9341f7864a4b9a0e7c1cf02e6149c01d93a7039e0d4c891817b28da07dc82484d71e825a7472092cf2d8a19847ac905f06110d8e296947e86a7073c0b9852700764e9c1b183bb03ee073c26b8f41226e469c35d81cf077607dc7a0913709ae0d4a1ddc04f039e50b40b990490a4e01c426b84bf15ba00cc64e833f000a1b7427c84b115121ac4aa2892f126a248c44e8bf486c707dc0e7803b222e44647498e4106c63d048b583ba86c700ec0e7911903ee445c720836307772da47ac4363806600ec88c91171c8239342af8c8d18150d56129953724b90d4e038800505d71b7427e42dd82e64124293803b275d07de0e782dd03ee01c426b804f05d61d6c8bd85a085d751b4891817b0076446482f8e551f324f2484d883a85bb073c0b985272286135c16e80eb05d607dc0e790490076446472a8cd922d639a41a9804f063a4a2c39c42eb839e45ec1754353873a08045d142eb839e412418e8087015e07dca1682c5007614b426b8353226e469c8b5868b1676000c27e86dd05d63a1c5b48f2c85d72c542968031292a0a1c80d889511261b3c1aa8217042a235c809892d000e405ca35954506c60bac3dc80ed1b550d4e7528f15167600c41438b15224e1b3a0fbc1cf209207dcb4e81730a4e0d4c8a18e3686a707dc0e7852720920c7456e8ad91816157c5b1817322865b1479642dd80e21d6c00241f78a5a40a20efc1f71b05073e1dd8c330776073c16e81df1cce112c619852d09ae14949fc830927ea) (q (ReplayFast.packedGroup 6 0x15dc2838f3928b509ae2918045086508ae2bb851d173d009e06c81c7039e135c013822b0e9a385a115c1cf1c160014a2b80d9045614b49fa893d125a1b8c3589013202e0ba402881cf204e09ac9a48ddc84d7135c06c81c70eb6009a115c1cf1b46073c70584d701b2071c01381cf0e9a385c002945701b2135c0e380270a5a4fd449e892d17821b7427e8941216a196c0e780b1045619c48b2810900ce29d437483c484ab087456684712d1e00aa115c4fd01622bc206cc0d9000a515c1bc40d9839e09ac11580d906f2135c184852d2d8a37742a385c90cd206645fe82551ec109ae11580d906f2073cb628e13033258ca115c22b039e1032115c3af01b103b63368ba281b3073c70580d90dba109206cc2972a7a24f44968cd120264f24076901708a21b8c135893f12462544329822b2d8a0de43918005044a03642b384c1104a4bdc4ba8791118e100c2f24297839e1034115c297084a073c705852d2a7a5b1449e892d178251ac358857f20264f240bd901705d20014351837909ae0c240e78e130456417c238900923ad0a5e14b842486331c742054297839e382c075804f000a1a8c1bc9201008a135c18481cf0a5a12d4329948306c624fc49e8951125a2f04a3586b10afe368c65b8e130a961f6c0d6905f1c3236ec2e0857d0e2210ac14b84d109a61444a1488310c750a5e14b9201288a0c6491d8625098e1484a14442b826e059c2f487f5000510960e78ddf039e56c220dc6412ca1103639c8df08817152c95843b18bb24bd21d7c00509ae20ca1bcc1cf1c2e135c18483af0762102c0e78da3039e00148ff83791be1102e002829d25f50fd682f8ddc8763073c36443af839e453a1bcc5a500664734aa383f5190e16b49f0411580323d5a002c1cf022a3754002852d22f2224c496946b0afe42d44a0804f022a073c1bc94830eae1dfc70583ad1c310de60028fb5022a073c70b40e99ff603a439f42a98eae3862115c5470c76147c3a44199923e0eb40bd857f2c064f2208ac005022a00bc296841a822b08ac04384d7000a1b7427e811505525ac40cc80b506f23c9c1158115000a14b41d78d3486f33c9489b8f1284570454002874d1ee204dc11581410762135c6598309005e1d6c1d3840b06f210321d8ce391d125ac48d98f2e8457001408a875b1e12102c26b8005022a1d6c7b88d3b0e9a04dc1d890c106125ac49f5822b1c65102e08a96b11e590ec626b8f291e1638e468c90c12d620c247978669014e06b42a483fb0606123424f92d886f34fac70e42a9822a40c4002422b816a08aa0ccc11503323c22115c71d1c62344c71a41998eb6001208ac0050a5a45e485a894129060014146852d22f2224c4968bc10dca1adc3db90b51282153ca358757009e01ac01a84b504fa404c44d8f711eda0b343ad90c12d6216242d382a90d9e405c2288ffd11d623bc47488b9118e24540cc8379022a08ac1d842a989ae0014296874d1eda0a348bc8893216a25042a786dd09fa0b14166892d28d62f04358840b21820c24b58863d0afe001436e80030932109473a967b04420aa41e1947b0b5110967f08e6f21ce3f9a205c6dd054e21fc544879f0d5e169c58d42698e3a0c0417a87571fc5077e05381de84b334fc001402988ce3042002c005005209a20efd1fb220251744b2854b034200845d24005839e00a46ea84d7005200140ef848304b200c40e7852d1aa2102c0e7852d0cd2109470b83af0c16095470c4425839e14b421591cd17fe10946d3442b894a45cc3348da502d20fea205c031039e14b48e6854f17fe186c31e8e1902d212941fd8da30b4a0fd4aa389232a510fee053940c84b310ac27d806d0906135c0148005038e073c296859f04b2102c1fd8bfe8817073c2968cbf1982102c70742598052135c00281c709f610ac0ef84830b3e1a9c018804f1a761294335959d0d6a20ac12c860b1106147c44987cb10164aac0308063035203e4850810305025ae41a3804315ed1ad60e7852d197232f42058e0c8d4f073c2968c9f1936102c6f6460b8a8e30a2215c4fb0052073c296860b0856186ea418e0a8c17120c26b8029000a167e8b580d889f7120c0ef84d7005200140e796811b450fee1fd8e0a890700a402781cf06c6384a21bc7511c31109669d8e1b19864bf2134c1cf1c2903660e78df0805300a4afc802903be0c7406c811728ca04dc044852d09ae0c248e696b11b062ffc31e80a71e5a503c79a41178a5a227c451892d216a24945e08de52a8e492c20a8269075619e43cb88de81b300a401b852d009e10dc8e684db1b06169c2cf92d280534304014806b0a5a12d426b830901b2045c028802f2a1a10947939483127a2504809892d04fa42d45e087b728e11096b628798879b417c743411781b2077c26b83090052045c017950d074e0b14926878d1e4e052c1e6411789ae148cb58802f074e493409b8e37014e3cb42e4866921ce4594850860a81b33c54014c0d9084a00a408b803509f5045e01a93550f460b3475e80032d8a0f5c13a8fd8805300a4241953c8053135c18481df022e0b3401a80032d8a0e9c24c8fd900e604dc30d8fe10e3a00a230dc0510a5a36843a88893127a3f8c030854f0cd6040c2d386a7041513ee472941a8053151cb3d82810051120e035842b07f5109606c81df084a120ca8682c5059a) (ReplayFast.packedGroup 6 0x1366366873e88ff003494943a182ce51ba107c7f5041d064e02b9451260602c20c6c2c9222a228c85a88a711ee102c87e806902f6064c0c6804d074244ac47e82e9122a0cbc3ac847e8983015c880448ba22a4c2c44f8325091512360198c3886e70124986426586e6099220dc52f2132153a20ac6270ce51046a148d66875714bc1d5440d8c5e13ca205c1410b822e02201d0eb2ccd0feea108308850714cca4193f3292908a685f8d7e804701240114197832219049fe4195896600c4024806d0c82549c9fe893f128206540cb8923216a302c26292e70aca0a2c141822927e10cee19d9032879f2ad404d43c1919a232c45e9013213d0ec63cf887c875700d41d3c2c921850e26166889686fb14bc2998e5a86cf24fc4a8841a86c719449bf4327828636ca18fc04f0d650a160288284862f050490443058172054499842f7a4de4d02142d4b31205097666a941b1cf908e601884d8841f1954aca4117851e0524239823881cf5804015408d9e1e3d2c1468f04804f0df41c482ab2d7500160738027022e001426b820f011a445430088331ea609748ff8fdc84bb039c26b8005022e009c107808d1066445430083051ea5083e08b800509ae20cc10780e7022e00147a991ff01ce399c013802f09ae09747ee83091ee20f04a7f8b0f0186316c7ec42798a3a2cca12ec20f01d6039c7ee8e670b4a3d4a107c0e7022e001426b875b04ba1a8c8d3964501ce045c00284d7004e1d6c12e86a3234e399c107940884bb20cc7ee420fad0e009a073c52d01ce083a11ec74d1c95083e08b8005041e47fc12e802709f6050409b84d70a5a5084184802f047a3a4cb5881a105c1097602780270a5a09e2107c02709f6052c0a080eb041e135c2969421061200bc08b8005000656dc11e825d05be2e6a107c52d041e039e04680e72905083e26b852d004e5084184802f000a0a1427d814b00060b7c24c820f04790a16075852d004e013c08b8005050a480427d81410296000c13c8d2b07b63a4a142c0eb09ae14b40139421061200bc0278117000a13ec0a0823d04ba09e63b2948284bb34ac74992f5076214449ba855724ba487a0e7c0b91a76011416f837107b6598c34e945e822f073c013802f022e001429684d701d60a14046924d222a039c09b82c50a9e35340e683090c023d0417b8f9f053a0c5c001821d28ae50fc09f83751d4a3e8c0208de90172129412e915b0da6095c13c8346862f0a7409b802f09320d1c17490510206582217bc1cf050a023401391150c023d04002874d28ae3e82046c027005e013c0358005044a14b425a889f1146483c809892d04fa42d480b817f178243f419286e70119039e0139115005e013c0358005044a14b425a893d1282404c496827d216a405c9e4817f21fa018418f826701ce1144a3883ab06f61d349b14285804e00bc1d381cf004e001426b924d05ee0a1472a83fb00050a1617b8027222a0b1492680eb039e045c002852d1caa35341428893216a24b44a0946b1782153c2bf86b1062e0dc419390e727d2523420843279caa03ac26b8309064e0d8c38c9218850b04dc142802685ef009c88a81cf000a3d0416287551caa44a47d04285a2c600120e7c027050a021c05a8027050a306409b8087005e073c29684d7015a0bdc49f95f9079e360a17bc28505ee009c60c813701d6045c00284d7241e248c63a84151a560b143458367000608740a2813f06123a4c02080b92732173c1ee8ed904ba14549194367804e248c9078c75058a0a1460c8137005e31fc002428586ce0c742748027000a0a1426b8003016a0fee0a2921d06110d9e142802706ce483c1fd8c7486cf14b444a892f127e0d9caa343fb80060b2c2a84285804e001426b8285016a0fec495889d2bf23794184828116ad0fee0138117005e5ad40024285804e045c0278005044a03942a8875b050a1d741948765098239c46f28d83026e203444a863d0c1a248ca7b43d1893202aa1a7c499043a0bfcaa092fb19da39ac14d851925b1045e08b834f1f2e0bdc0138087016a3d4a17bc051004e350c3b282f71b060ca472396d2869f009c002852d09f604dc1a783d105be167a1e8c11709f6585c26b852d004e5084184877502823a2c82f8402869f009c08b84fb2c2e135c2969421091a0c2208bc1171f2e009c01781170a5a135ca108309069e009c20584fb09ae14b4a108309022e0f440538141026e153ca93863d081a12641fd820d03423a821e8c40b09ae14b401394210612013c0028941216a43f414092fa822f102c18e8d3b004e00141129617016a35ec1e880a70b4a045c7ee8c75053a4bf41628fe128061d447f145a5814e35ec01380050e9a3db47f082c523250f4626b83d089d3009c002822528ca3dc408b440b881616942748e4e8b4b102c01385a509f6135c0a383092d6210322d2c4fb08163e5c013800509ae051c0a083091caa04c4752459faa12458a27dc67d004d13060139465114642d40028225009e3dc487e8329022d1236b62840c8907052c0014433828a000a215c17b02fa448c752442597e2000a1edc3db285255da1b1cd4d02720d8c752440d82960504b538f788817009c01b86fe88075b1479f43c58eb632521d7c75b1f3d03668a78e16804f009c1d780d886f305d42374363958a55dc1ed95c481b303640e7861e852f))) (q (ReplayFast.packedGroup 6 0x1b3c7e982e90322150c38e85f107763ad43a185d90d9a186494b8e9a83cb028c6df905903ca2ac2129c77502430e7c1298121073a3eac3cd8ef0873b0e749238f21050e02c47788fcf054e1d3c7e9871d0a861674a2d8e610b9e061c0de8a96873b3c847e08ef11c0600d4a0d88a5227e227c8098147016254947308d871b7d08de336816f093a1edca2194bf042104861cf8fd504a604847e0839d1f5608dc701439da48e3c841438e0305920a9c2a9857702d23ad4a218f7305ce04fc5a541219c0604847d582379e420b240c6d503222904867018f21006a0b241439115113e404c0908e61015a14f40248277178a460c9408eb502f60ba47e9871d0102490c17382a7154d04867018f210592445445388db050e16f401a863f008604847e784f5183e267c07f8213201e08dc345836109a61e8c2af8137164d048631f82c9222a229481c88a3216a227c80888a711b60a1c2de81c7006a35a46b280692066040c006800b046e0d849778eb502820634aca83f10241094e701839f04a63bc41ce86451c063bc469d92c71f9e02c4084802f051e50cc8df8e61113236fc89f817b237604e475a857709b90e7670182531de20e7c1ce86459c7e3eaa1edd57700050e767e080451de2191470181470162507444f88a5202644fc81c9525259a39842af854500ae36fc3ee817b2302076400181032c025722129c39f1faa094c7d58e032a0a24bc49a920f113a44541948de484a7380c69d8d6b04a64b1c1d984851f8214442898e61077a00bc29e804904ee3ad41ed92771ee605ec0a5935284a73f3c701874f1fa600bc14782531cc201242cf806306424bb2129c54300ae1e42100c16d21b2407402291a70aee0e74afe825301c608045d1801f244e16923d1d0d30f46038a12ac04504a90f261e488348f6f19b44068bb28f571dccb374279a45a2cbc34e8507007e14940b982ad262e09e23d2c10911411cee43e873b22550fa621c83e88f2b03dc01546bb8cda133435d922087f305ec1fc43dfab2215140fd84cd0f29017601f81fb00b904ce1ef8132890b13d460f8485133d1e8e83580da8f3f29dc55890d726a11e6e9ec8e3f1b9d16762ce90e912da0c544c0459d8e3a1e6c2ce90e88f371c748748315131a0084029912f2b3644823cad199094d0e7e1cf8f588f2344a4ade896d062a39e48ec882726060f823b3d18716a91b7e15a82b12b86129a1cfc39f1f921d6c7f2439f873e3d620fac71903e90e7e3b386df073e3f247f48f990cda0394734879115b21d5460584771fcd1e467098ad92496157ca218f792c9a07423c6c55f2886000a3b3c6df1f9200143ca460f8c1e15bc40192208887148c2218427093a567426646df873e3f2436f8fd90ece3e640728d551cd11d9e7ec85251b3239a40028fb307660a0c796475389ea1b1c2a18ce70ed11b7e7e48e131fb200bc36f8f9901ca423c73446df9c2600147d9878d1cd213be0248766890b01143a9439f9eb21e4424286df090a1e447e484ef1df63e647ec8e690cb600cc56c8c0b27fe3cac2af839f1d7d13be7e484850f3213d42ab44858f223f2407284851f32024c23a87992b22151427a84cd080a516c2b79198890b03947cc8fc90f22024c0028fe91f660176292854509ea1014803805709de1b1460f8271097215543658ff1090a19c42cb8885267201723ccc0051f651e467ac8fc91df6384c3c88c931cd11e569238fb28f2300147d980e51f321e367f896468f174664a2d477f8ce24b92356c16d0cda11d42919197067201ec35692268eeb14945704753843a03fa39cc5430e6b01ec25e46ff82f6308a376c53f27551bae09f924c8dd31ff488a46e78e9a3cc21cac7f50729190e5f4903b0c851b9660394bb12251b8e035901311aa1ca48c146c98d921b8c3728f4a87e72c841f946e58ea63f422c3caa918ee161a371c74b0eb23d3a364c75d078a1d447ae46b7ab22597a35ac54b2d5d1ace28b96548c171ef430541dfa472077a138c7c104e114b62e8938686fb14b41be43978a4e0e5a05fc5d1017d00763d6801c8d5f010440f46a78a4632aa2c7c6611edd1376ac884dc899b13d4266435d86ba411a2c3c325159102fe05f858e872b052c5cb42ab870a0e54155411581960452102c3091dcd07e60fc82050c1d0ffe951862087e72cac59143ed88be569a1f4c5871ee50f9e1f383e907fe0fcc56a43e9957a0fa455f43e7950229ec1f38a8287cb0fb41f2467d8cfa32244308c628cfb216c42c885318c119ce5ca8b6f16f919465bd8b6b16e60fac5b6424b95d6092c5748ae68c772dc476e8c89108a31822d2c7c12b1904ce05c957502650fe605c85a487db0fe41f68ad087f32b3c1fc8ad48c4b18949da8c4c8c4b18941fe83f11881189661583eb1861187e37686eb17c9186eab394ed0c5e09ea193c3271ee5182e3d39076864f5a141938dfc883313fc20c4601a49250722d2d575025d10661b2923a848316941208419186a0fb46224401972a2d842008b7c848b0a6c02c82448b5316a43008c3f07f2318a300c407080230c22d4cbf3182e0ff460145a588d630bc120459f809214f497388ab20410d9e1b395268acb01248134195832e06522abc0af0ce22a6c578451597c243640a980ae89f72fdc7b943d185020d241e8834689d349b4918929287cb2aec55e83e5157d) (q (ReplayFast.packedGroup 6 0x3c840b180c11ee5058e2e7816305ee448a060c037030e0b2c239814500ea229489f9152811f380c0c382c90dd100361cf80e51cc23f54007800d0a4e05b40478eb5180e22bc85a91431cc201249498f20811f0394007839f1faa00340b685271cc2023c8a18f20811f00cc29e828727ae1b3a006c0e51cc212cc701803701823ad40068f21011e0b2c001880d1725023e0c8853d00ea227c80984e52b0a023c0018711090d00360c8853d09660b249a088b3113e236c80995852792023c9df808b0e223eac1748fd3001a490c14440c19c060394730853d1ad64f94024820902f61ba467282c500061274060420982ae19b41068209093a040c7b982cb11410bde6f4955f0ded04c629e85c502760f04ad541218a6a142a007c023073e04847cb8f910a5e0bdc72a800f1dc604c478a8367290625148c591030aea3a921b3cee31f2214bca108df082633b8c7c8852f0be1003e7c8852f290624fc907800f1e2a33846f88d7f222a3a9409894b4801f14bca418941216a24f4483893f11ae22f490780051f1219042de8d471a960a1c94993410062019c00680090016003c025804d1be2042ca45895501463a946df803b02ca05ec03f95570836048c16285a30b02113c11d859506cd0bde7c8804905ee409c77142f79f223e5c3aa8fa1000a3e242978d4d1a76520c141893d1e2a404c4838041178a301c0bd8ea524160a941ff83dd08310486011839f02421a1c7e08533006601248138ef90c8e153c9fe8f2b128205ec0c88103216a3af4a4a920b00823c9a090c121073e549cafd893e85130a247e74121873e0394730853d05ee0f7c024812127ce0bb47e943df9e4203941ef8e6085ef0e7c17b8e03006e0394730853d00da16f4259804904ee3ad427d8fd3250222b490788ff18ea1c44165842489f700dc02482771d6a1c745f884fa85ef380c17b8f2087ff16f4320852f0e3a490c363854305d21cfc866881d008e0ffa2abc5432be1121638e831524850f7e02484e8824358b48104023804634ec1cf81210a5e0f7c24280051f7620cc78c8287073a191c2ab83090212506403345579ab651f472e8b150d5a3ee2242c0051bf620cc5e183f1a61244521efc023073e048429783df07e212142ab8d99061200147d88f190be30a1c99a94828aaf00147d88f1905063972242c5250d462cbc2af8ab700061dd418480051f62052457f4475800a3ec21f8c023073a04821efc023073e048429780051f6237ec320802f07be2f0c86143df800a1d547dc802f0a5e17cc3b2889700920b148948e5c873b0014196c75b1f6d008e011803f0a4a34ec090839f065a0e7427a8475080a15bc3a983df07e2191c0579059277a17f40de8a9f290206049dc43f189ea401c29284050ade1d4c0b687551fde365435d439d804600fc1968d3b02420e7c1ce875b2b6e56ec6c4854328da15dc760827903023c3c2c7813b0ddd0e76292839c865b008c090832d09ea10143a983f10eaa3fbc02e855687e313d42028753224a36641d5c3ab0eaa3ccc1418e6e8757399c7938b151fc10cb6011839f024214bc1d5875b2b763f749fa81091282251485a918b00ce0cb47878d6d026e052460680028757048401185250eb63f746cc8e6d05062b8479843a785063cc2011c023248e0484ad883a70242008c291839f0eb656dcadd854316f21c1c76043a78046491c09080230a460e763ad95b70e723fb2195c6410c9e3be2011c121073e14bc1ce83f109ea0cac05880231c1616f48f99013120e4c1c3074023865602c41f884f502420e7469d839f0eaa008c7f08ff10aad008e27a852f0b7a0e9c01185430ed2406436384eb0afe011c22692430e7e0ba440e862112b6258c90788b5219a507471740238eaa14bca408e6f005e008a1d3c5bd0a5e3174983860129010cae1f884f502421d541958e0b1c2e3fc43a98da32a920a0c6ea432b8656000c090839d073e14bc2f8432b82421d541f8839d073e14bc1d380ad0656382c6d18e170ea649ec14186a31ba90cae090839f0a5e0cac73380490eca153a195c75509ea14bc017848507561274861832b15c50eae1d58f34890b13d402286a309a61d4c2778e6e874f13d462e8e17090a00bc1d38f3287e304841f8839d073e000c297875b1c2a17c616596c087e304841cf83f10be21672307cdcb2a4a368a2f8c52f0eb63854736802f00921d7a2cec75b1fb90fc602b9591073a048469d839f0a5e1d6c70a802f21860b2412a8f30873b0484323839e852720cc6e64253a87a448a101c44d040507966f486d282ef168c0334121873e3f5409081e502ee3c84778828727b2192c7d582531de204243258f21050e019c44c913f285a51b475a95bf0525094e77881090ce21e7c057854500ae01747e782a7179e2c741298be309921eac7fb84f324b22cf2129c68b0c3e52fc59741779de214940bb8fab2a0a24cc89f883304a63f020bbc52507663f3c147864b0212019c44c913f04a63f040bb8f732b7e51b475a4253956e1cac7b941e582423f541cf82531e420a1c01881e51f56541449a889d25ce366473041e58a4a34ec6b581e502da19b41ce8fcf09ea1334803860f08090e763a787391fa507967e08f2100620a1c0f284f5080a36643a98e6115423f4a0f2cf2100620a1c2928d3b1ad63f3c153863f03ca398429e874f0b3e) (ReplayFast.packedGroup 6 0xf6e21383db07be3c54001844317d1113e85a95ae884f0f7c213853128423b8c6a684431afe40bc7524427800a3e241ef83db084e2f1c7d044279f42395478a8f9f051a34fc9c681411d490fe672a8a991f3d0f7e1ed83df0a62508400284251dc50f7e69d84271dc6001400680a707be43fc26093eb25fa011c7888f8506763e1a1efc005014e4b7a1edc3db1a760f7c6f843f188ba43321efc3f107be0fe2221d20f127e119a20dcc3b1cad0fe61f8844308ee106c14e83f90296493472a889f20260d2c3a882e91f46129487743f9853a14c402080051c8a34b47b180492ce648bc350844f127e24f490790131afe49340458e95026e0fe223bc3ff08870fc4a2b844288cf54f472a444faa7a3912221ce571ed610e60a590bf24990fc61f884390a62508221cc3f1084f5074452913f028e00147c4865b00ae3e84185956b04a10fc600283f10836109691c8f88883714c476a841982960fba1ffc74d1f3d0fc600294571f1648e477243ef97f249321edcd3b07b50f7ea0e920f127e53ec72a43db800a515cb0f821d08e25704aa083df0e9a3e1c6a283da87bf3e2c6a783dba7be09121ebc4ad102e446a091c83f02450e8e1658e02873f5b2c34f87a709a50e762a084ae86e714c472142018a5e08021b3c0051f050cc68a68002864b23b486990a485ef05ec9c542a3907e1b22144c6550bcd09e641f83c51eb509be32c864d1fb109963ad8e6c847f00148478e5c846f12542448398843f0e3496e42118e9e17ea104c71d1a3a44f2100c5330661058e479832e80eb0e7c0008f611a763d3400780750402048c0028f492092491c0b180ae82470e7c0008f61001e08047a680751da6193c29785511e82021c0c384b329fe409c49f893d001609bc45e9013120e3a4c9dd85b50b8a4de4091900d027608fa100cf4d00ea3b4c327852f1ea616f41008525000a3d240849483127e24f44a0894512a2404c85a918b2a4a440c7208e9300ba3d6ca8f8f091aee000c0a485b90bcd08067a685512b1e3d0203acf4d00ea0824a3e8e41000a01247a4946d1d26301c45790b50402491c78490331eb5082603a8f4d0aa2191c9fe817b032207168918e9280eb3d342978d3b1ea6190403a803f000a3d246cc8e41009254f449e901302ca301c04590d91d2605eca129597032a05ac20e8f0925de00c438b41958bb2147c05c803f1a563a6ca1481950d3a598c10f900709ce1a220cacd2b1e120cec7ad8c0f2ce101d67a686410a5e349469485511e8206540cb854f00663c24749893f1e5600f449181032b5a302a007c39f00023d342978ddf001e3b4c0028f49038a02c40178b791d2601d4a0f8c3b008e39042a2809b02ba50f203acf4d0c9e01d42a841c580023d346ef800f1da60e7c29794211ea5003e0008f61073e08240e28f4d0c8e19b46ef852f1a5634ec017854f127e24f4861920f2026493409b8211001e2e8c12642119bbe00bc7a685511e823cac5e293e5240d08260008f4d1a763d841cf8f530c82377c2978d2b005e153c49f90c3241e0b149268cd5026e052c7498003093a0f5ca3184390a3e09920e2cf4d030300147a441638a8a564402b803f209205cc2bb91a7055a09e427992590d021aa49d087ad2bda037cb1b80e31fe6486cb0090030e7504c6019935a81d305d4a694075830e4ff2011c7ed0875003e406849d0cda22043db944302de148c2218427297e1734316929e80030e7c011800f00023e8c03a9393073e008c00780011f4601d47c8852f000603a4771864f000a3e240b18ea50b8a0604adf81311196395448380572af6529a0b1cf91000a3e242ed8075072e173c3aa85ff1f4103a62ed83971f4600147c487550e723e8203acdf101d201d4771957916f23a9203acf9101d255e40028f890eaa1d6c7d08f9f090a02b403a40e9a96a3e441f88df081a7068c78a407582de19b4406849d041a47f4440846703890036ac88d408003003c1cf80e5001a000403a8add1c5e53fc49e901301a6412430740d3a9fe24fc4918c0b0abe483c327852f16f243149a08e2705960f6c71b4075801a03940008e71073e003c03a8527000a39743aa87391cdd01d6072852f1b46191cae3816321910006007807515ba412403a800d073e14bc024902700023eb46e54075801a00141cf800f041201d429380d31f761d540748fee81a7003c03a96a3001a0e7c00780750eaa19b40b685270412001429780d300662b64605855f07de4f3410882870e723cca108c6cf0b3e064417492431d85034e3368fb915b211dc605408f805a1e1203ac39f001e003410480751c3201243b285f280eb4f9407280050cda023c0698075000605bc406849d17222204108820d08ce068c61b4075800a034c297803300ea32dc32393fd0322068c6dd40d39bf62b64925855f2886000c16581d0811f19b49f280e5000a34ec11b828902de510c406849d0f6e023c87d8b910dfa47f410887cb25ae01642868399018a13cc06981fe851309341738647158508de78c83731bf508262978209124e149c1ce87550eb61ce47f54209924e4f9411b80030eb63854019807580920b2c03a930b113e0c94460416385961e32074c5430d8e1c7407440c1800a367a047c16f0cda127410691fd04220714aee82a30b0d0036007839f001a0e8c0728e611de2380c84a8eb5011e))))) (q (q (q (ReplayFast.packedGroup 6 0x368c84e82f79baa59d46e541cf82aa073a168c74d1cd9073e29881cf284238ba0e7c53108b6404c8c182e9217e109a0aac155229e14c43a681cf1b1254f449f902f241e35fc760418f8e9a3b020aac499038e0f8c09a853109ea42740aa8cb71b4632c465a8dd500920b54329953d00623cac49e8105021640bc8098dbb011640840c782ef06f623f4473891505a211ec60041558a62073c024802f09ea1264298875102aa0d341a986532a7a3cac49f893d0206483c8098d7f249a022c762813705ed0d4e1148ebe869b56646c0902e839f3364a41893f205e483c6bf8e2682ab16f43208751005e12640e38531009209dc0aa8cef19d654f4795893d020a042c80986e32306532451541558092055416a905505d20fc209acd3b039e30cc09a8353229d04d61a983a518664eb439284b5196e194c17f956d1c2616f43248c230a0a048470c817b00de129418180991b760d3400f802100a60a8409a8398874b10441a9c53107f614c41a98005005e487478c838900050d4e2988d39014e001417f82d5228a3ab20e7c353074a073c18480051cba37ec61d803128463c621d2c005251237ea1a9c5312842073c18480051cba47fc20641cf800a06763a68fb6825b004409681cf06a60fac0ce8c331c2d067626b8087005e3bfc32d941d028e227c45188a5241e452c80890b5126e44fc49f9613081604248f891bf1ada520c87281d9009a012c22483a50a0615845cb885b08621bc42db87b90b16251c46485012aa60672218cd8d1b1616ba205d41d114a44fc4518937216a051c32d802f0dba13d460f857f021247c48df8d6d0b6e0764026804b08920e943d988611b2216ba1f5c1df06a700441a9812c879b04240ec88cd119e22f485a962502390d4e18581cf07d63fc402b9517079a372c70a8353225605ec146840b1c2606d46dd813d0b1d102ea7f844f12810f3618581cf07d6109c45188a5223e42d489f9457225605ec7f884310ca6176c061802f086a102c1e6843f95223bf221ac3cd1cf910c6017912b036a3bec32d81470799109e01785db249a445412e8b0f058a5a521f5c309089600141f58411986637ea1f5c30b005e051ca0e83db914642d4452913f079b04248f88b2d03b1073e0e783068783008404c4307a472077e0028fb8839f34ec0b8c41303bd04b60088171025a0c1c1e08e17079a3654a9e893f241e35fc9268ec30296073a1e6c02f0a66365479986532a7a430c49f82cd241e000c6bf902f1d850f060248533025a34ec1ed9457081a080c1f583c1058a0f34a9e893f127a25049079013216a49348c190fd02960ba4140968b00050f3602485330bb6194ca9e8607127e24f44a08103241e404c85a8d7f249a022c8198137029605ec1e680030cde126410543eb805e14cc79886532a7a430c49f82cd241e000c6bf83ea881b00bc00285331ab63c64329953d218624fc166920f000640bc6bf8eac87d734fc76043c1a17e4452101c3c10405073e0e7800287b7001402481711a760f6c6fd8e1328ae375419d8e150407150c27a84eb04050f6e002804902e234ec6fd83c11c2a54f44a090b520660d4a1e0c54709ea1da436384eb0b261634226873f1ff620c47fa92210e150c1e008812d02e2001472e8e6f1b460c1c5e38e6c860f336432983071cd217cc49f920f1afe4934713814b205e000a183c02f20be389c2e08141172e1fc44d48928840713d48d2820285bf0b7cb04412d82e202ac18383c102590d161409608825b012429985db1b9600bc329953d0c0e430c49f893d1282010c08182c5241e404c85a924d04ba460c0458063026e2c3c05c82e902f60a0406d834502590f061e08c931c2d0f0664980490a66507c0188353a8ae3752183ce2f1cde368ca0e81471146229485a913f1ada46fc235828124f905c69448d3b02e20c1c7178eff00920c242e081130a4a176c0938d031dfa10243f083532a7a115c77d89410abe156c85a8d6720662ccc7654307a802001472e8e6f060e39a4881918d2a4d0c1e09382e39cda1d5c8b98e7082e334ec0b88e271d8639f4002865b0a4a176c6788ead0a8610243f0955918764d7c49f80311d7e2544743855b08c21a74208925c82e3057c0028171061239740248fb90a4a000c6ad81491d36157c2bd8573276612ac7d9417182be05c402482e31dfe057c2928d0302b23a6c64e857b0ae6049c76584ab1dfa0cec77d42e382be05c429282e3060e3fac1d996751e650c1e024852529f6250485a9033268a3cca171c52505c6049c61d81590062327479842e380921494a7d9501204e25040bd90b520661d8433f41719cde38bc292800319b2052474d855f0af615cc2558aff1cd1049e27a90070d32101429287690ea6156c138410785ae47943188127097900461ed96d907b630cc77183db081a0c1c0b885db102a196c2988e5500923a9437685c102fa494c45683c103b610fc0ec875100222544083857d103617a421887150f260faca724171860e196c29882e302e2395475280490dda17040be813d115a0f040ed843f12a211ac8be430798663b8c183803118763952183c1590a62395478a8049060e0ba48109013127a119a206cfa107b615b41ed8c33084e103220dc41b1dc9109e72a8ee3086a39542ea96db2a01103672a8f990aca3b8a1edc3db1be10f7e363840d0e81) (ReplayFast.packedGroup 6 0x3f748ff8f2726122fa20c7c8a3216a227c809804916ee463a09ac6110492169428341298c8e198477d412780922ddc303408b86563f62011c6471fc900463238e12801f00440c0800f00223d02007c0110116008c292800f02521484ad480572b2234ec1a69513024e37e430c94290f0a1eb4b1a90e9012a4ce4874913900fb1c7415f932500fa58da093c00f00461494093813482d72ccc92e857b0ece50a209ad635001d04a60078ff104f201d2093c3690e4d008e0119141001d008e6cc800f00ae43ac0078023183e0c5404ec54500ae514489592e3034e079c0934023801e0c54007854500ae564469d819328a244ac971809d034e079c09388ed1bf243740118135127e549c7ac402386d6037c26385730af650a49e084b90045003eae684f5133e1b1460f85450bb634ec0b58129001e1494803840504e212e4257805d89ea10142b9899f200e1bcc60f86710b2e017403a8cc70cf9003eae6816b09ea02c4007812903f905ae0b595cc82f31274402843c82d7366427a8c1f133e1b2c36285452b2234ec00781ad0b2616340a9815588523d820a9c66b21e6091413694290c161f4425c41358ba6483c9268dde825b042476941298bb60552093c04321a62a342cb4111856e0c8a045c0110252390404581111da650047494111826a022e0888d3b0116049c02485430a4a34ec6958f5b1d26065c7ac855b069a194ca9e893f1282254485a90331e1205ac92e800302861182045c1111a76049c7ad812d009214cc19d95271e1224f40b59013011605ec0248d3b032a49da094c0111c82004408881290a4a57341d9815282ab196c62941539da659d478441358dc20442094c0111c82004408881292b9a13d480384050d3204d42a084eb0a4a34ec2579428826b3d7c7ac86411d261b9403a41298022044429285150252573427a83b31eb25734803869902a600fc1dd8f09006234ac3208d3b1e56040c06b83048253054c2929333056a0692088c1111bbe39040178c3b1da504460888e411bbe08a47494111822204a4096d05f1eb104a66ef85bd0c8214bc2a18d3b025213d43b484eb0afe2ae448383890c4504a6720871d009200bc320852f1eb60ceca9390c31e1224f416290132a6a2c92092c57f2026241c810862105d2577a088c11107ea039c00795990832000a088c615001f10a400740e78a660dca067c7f104d9032e81794630a2e13aa008c011025a033c6198011025a033c09a8d3b0196194c09a80cf01ce316c91c85310222508429881111b7603dca41813d28ce2512088ce7d1a72372a07bc1091b95039e09a80cf247214c439180f72d22010c2a2805705aa044460f84f309ea1aacaa080e6822305ec02185db1536151402b80fd21a606fc2cb8111005612442aa81370a26498c0aa40f7ad22056c0d8854500ae46cc1918111183e13cc27a86aa8197176c91c81251b5205e4021854500ae564417f901f2d2203dc27a899f183e000c36586c501fa04440dc858d0c524e6c0c7802b025215ec06594290336521c1cf83410ce504a62ed84cf0a260b0c1cf8128831f03f4088862f06d2010c01295cb0af650a48cc851b0996063c3f788170f962f4a0c7c02501fa000c021839f0566063c06d904b0ce5063e97c84008223010c15685730b2d03deb48901f05fe176c91c81251b5205e4021854500ae5644298872301ee06e40db822f0056000c05d835d04aa063c088823d0af6032ca14819b2d96521c2578341098e19ca11ec0df2ad20ddc8d0876f0a2644e4161418f85fe5a440dc825500ae010c391822f005602ec80f85452b220e0436a899f09e60da40c7823c84ab1dec94c423d8006010c2ed86290c5e08f40cd82c305761dbc1b78513068245b4328908b09a908f61f087e5290e0d0444087510e9a3fb2117c1b90086151402b9591004a08843559191076a13cc1b4858d2b96063e2bd84c70a3503de021854500ae063c01590d32c0203dcada84f2824b48e429887230249063e2ed86711536010c2a280570d5613cc2a782ad0f4624fc2af80d5241e2bfc58c924d0212371a092c05706465644b488221044606d40d889050366035c09281370bb619c454d969102f6407c17f80430a8a015c0aa84f5133e307c2bf85970ee61df42b9883d1032133c26985130de60afc43d83410c763c047f48109045d055635584f30a9e15fc49f893d241e241c92695571c25035e05c8043264250a4ae540cf82aa10240c78155026a4a2401f85250a620b5c9d382d1026e13d42028e2f000604242af80d7019e46d458f84071651063e69d813502aa063c94484f5080a157c80386990a4a0ecc024803f274e04dc11e93b304aa150425784eb05ef15cc3154255acea3cb211ec137066e115a0c7d289007e14949d3815919f650040c741558a6208f40aa82f70bb609545af83ee84ab055411e825505ef368c17b91ff229d0e260bd8ade869b15cc6b3423d826a34ec11e834d229d0d4eaba9276869b368c27a8049038e14c465b8cb1196a194ca9e893d1282404c85a808b204205ec8ff8dd500623cac973810515be36ec48187511c2638643bc84a50cd6314211ec1550a620d3412a841904790d36017853104aa47fc00183891c6d095621c8002848b010c27a84d3099e359c33d87d0839f0874aa082d508e20954633801f048905560aa81cf229e)) (q (ReplayFast.packedGroup 6 0x80c00c80ed0a46150c39c8523097a172c180871d09c200bc0cd82c523ca0af400ec021004a010c2bb91a702d200720cdc53321861d5c11e40ed9cda3f942f9893d2026301c2a98ec0803b58dcae5801c811f399c7ee8049011e3f642f98941216a40cca2b8f26811f09a47ee4029801e00346f8808f1c1600a469d80ed06120014651826b1b9a00c433080050a461c3c6fb852f29fe507c49e8047120e1c9c2dd957a81db148c2a591fb082644049f5801709fa25242678cb7002237ec70985ef18dd00a618584c11a761c3c895959100ae152c0218577234e03040768e13018236ec2e291a70aee010c7f88e151b9600440bd959100ae152c6ea8031079a04dc3ff82ad01d21d5c6fc82970052116470c93a1076103b6916869d052e434c15680fd0056095c0f08ff31685030629185cf0e4d023e705808f01820c240028d9f187600c414940c19c1645ac1be80c1000a37dc3238c87127a404c91f8c0702f6448c6d8408f9c16023c00c8da31c2615946e5408f9a76382c00c82031c2a368c7098049196e154c6dd8c07115e42d481987571baa03b470c40198a464a3a006c00f1a760064047800d07fe3e820cbc80f0005063e27f818e801b00147c48fa11be23e5c0cb800d005e5a440bd8ee31f324744752880f00060514870924c801b001400682ff2d2206e40db81b51fea066c16a968b0ea23e8a0cdc5311dc61ffc6be4197800a10920c7cc81133e307c1c183812645049e33684a500ae2dfc64081ab0f964b92047c0191be2023c093802f0835049e6f88e550a6200bc024941f1dc5023e00c808f1f41036614682cd2615023e047801907fd023e69d800f00323e8472a8f971be205a429886dd011e0364093849903363e62093c0051e2a35347c481a3031d036629882251f32191c0d280d9024d023e047905f1e2a0a7436e95c1031f351c6a58ea500060c6c375408f8a6200146a68f890a82023c1ba8fa281b31264001408f8cd217240b4802f094a52f40c7911517d20b140019441291a03541244019801e34ec00c808f08ea069c06c8309106600140ef819d000a00bc2988d5b1e32198486182c5059a0f2a06cd68111a6437c0179137234e1a6434f87032d0200146ad8fb30a0e191c83090c3058a0bfc5b3408f8032003c69d808f248e03640cb9239020a04a42a7893f241e493409b854500ae5a440218577055a4d3c0d784f2820b14c487140d98a8a17245bf92470a46564402b82ff2d221a9c2578105233605ec0da81bf09e61aac06c82011e663bfc7f58ec3051a04e42c74201805e14c4100421fa42e4932100c5c90a46469c12193a107c218241ab82ba83ff199c247826c837f172429186290c124e848d341afa34e087cb004105aafe48b402285c90a4656442a2805705fe5a4416986a722b612bc8cd8ba9036a0f8420f84210269023e69d808f020906569968b0e811f382c0478fd91fc248e477c87511fc62de475e84f5133e1b2c17f96910d6e06cc3e584a10efd023e0478105821a3f82047c4f5183e2dfc17f96910c5218bc7f08ef90cc21c32011c05705fe5a4491c821d0f2a2ea200cc00f0046006423a808f000a3972047c1a7005e30ec3d440198046003c69d80191cce08a40df4019801e008c0ca8d3b020a00640178c3b22d63bfa00cc5c90a4615046498019245a45ac6818200803308a46498cfb045217242918541233612bc334910f0d4e18249d084d5003214b43a8808e820b04147f091ff021904167f08195020a00bc087cc3b1df104160ca8105021b1d347ee41059e4e34ec27a8105059a000c24c82c50a8213ac299804302ce1d440938fe30c7a06bc12481ff021e04346129402835f126417e81af07a620bc23441ff8086150427a84eb0492079c087810d247609140628059184a0bec11081ff04fd09260b38499041606a47fa834705f60e643e583c6820b35e46ba854109d6071c0248533005e445445090c32616227c3a885a7020a16c48098fe306961294397872d0ef2315c6278c5518b21f2c2c986cb2a9d08be88786a6832b34ec0ca42298a8213d427584f50a46150435384af099e2f5400c852d244106566d18e0b032a48b42e485230a8232dc100c34d0a35065670b916b248e148c2bb91a70b9215048cd8dd51b9603dc9d08031044e15ac0be8dba8047008c0028e5d0f3200147dc81a704021d4400281951f75069e0028dfa8047003c011419b8c8e049a0cac02f0be6191c1144023832a08bc0d3819b046a491c011423d8c8e3fa2093c02f2186153c162893d1282404c85a834b17ae049a011c02f0402008c861854f058a24f44a09013216a0d2c97382e907a108d621b8e16834f065c923802f040206fc01190c3058a069a117c2011fc21d441178fe2834f069c2a7422f9c1600bc7ec8e670a6e17cc114d0c3058a069a0cdd6cd1cdd06560ca8197248e066a0d2c02f2186153c166893d128238dc68a8d112c71066e0018523040206940cd8045037e008c916854f005e250485a92e7050224f4809834b05d250fc169821d034e2ea4a4390ef22b60d2440981f90469008e011874d0c8e3f9a0dfc2d11cdd069e4a090b5127a404c017834b25ce0ba4140834719320d220d2c02f04022fa416688a3218642d4011874d20660124737419b8dce3cca0cbce170e9a491c70a419580063f847058fd90e9a) (q (ReplayFast.packedGroup 6 0x466c0018dcb1d961ffc77f82cd132214c4862855f0c7a359c30480c70f09067e053956c823f0bfc0028549010e00cc289910d057e0af480480210c6a028456381b7266e047c262892b2296372c76591e10005047e18484bf0df62f1c0ff8e911e0101f603e82d700fa50b4045407d801a02d46d1807d0116384c00893fd02f60644382407d801a02d46d1807d001a034e0198c3b1b9501f6045800d00fa453c02485331c2a385c246923f02f6247c154407d8116003469d80d3034e17243348541221e14cc03e807b05d205ec319858d1c2e490c0b481f481a7069c045800d1a761c8c299807d05d201ec0bd82350b92150433486330b1a164c31b8169221e1294a5e88290522535c7fa8785247659c434286c500b609fa03dc53327fa03bc03d923e81871e148c384d88117022c619811f001a030c069819f006612fc0e28e69218e515c5ae41c585c6067e002819e834b49b491881df29ea011c951419d8a6600cc492892312823334a96411f81860034069819d1cdd036601d951881a700346aa80c3801a022cb6c8e670066043a045c00d1a76034c06c80b50616022c0b880c300660694ab88efa818734ec069800d01b202d404581710616071469d800d01a6036404580b502e207841858033097e5644895865d02f606d436880c304ba4e6c5e6889f11462294907839b202242d489f9039127e080432d942103b654542818453023e10d2100d4570df5078605a830b032a071618481a5828e02aa045c005016a3ec426081a5011614bc7ec41a5816a00147d884c11df20c2c89581b5018602aa06cc00d01a6036401981a51c16071470990c728ae54ea0e2c1a7098245242a5803300ae1b1c279857f038a077e01995d8838b55c46e341a5800a0c2c9f58e0b1bf6372c895817b036a254c6dd41958a960c2c02b83df225503660068e0b0066423c6d140d3834a00340e280d30066067418395811dfd034e0028fe11f6214c40ef80d301170364045854f127e483c0ca946481a73be4aad80d283bf001491c8fb0838b003470580332ca6385a0d2c00d016a06940068033136e1e3a0d2c00d08fa0034705819d8a62547203ec049204250ac024803320a2408403dc5ad2bca22b2007cacd08e22b14ad0400d801e00347a0400f801a069403d819d001e478c03e803f22320c240028f031a36152c69d8661038a3d1c27e82a7051a10142f78bce838b001468d854b1a760ce203ed1e3007e2cec0e28d3b007e3fc4ac880572232152c292904902e615dc8d3946d0a3a0ab43d58df9062a39e43c283e10f5a01f20e2cff12b2234ec2e486db21461c6459793a12bd901ee0ce800d034a003c0c0852300f506fe291822a80f7015c38e831521d21c9c73c80b100f609820d7c4f50a8a148c26884cf0d3e15bc27a84eb099a1e2a0d5c52522860b6c7be416b8bb205aa0d2c00d001e067472080050a663d2400c8f590be624f4809923f180e05ec0e241a38a4625843b484f5002e1f0426790a30ea50676007800d000a3d2492395cc833705bcaa641078e461b7427a87690d8e0ecc35192010b1a2bd457986790d7a25c449d86970f0e1e1441890f6801f00340078f52811f029c1a7921c803b0574129400d801e003400e808f020e04341b341078a4a00140838fb0811f0074006800f2536023c1cb8e551f2e14cc5e38f9f02e64fe464e8ee31e2a10ac11c410d8a4e041e0b98630811f34ec94482030a4a150c16b8301253a1c740839457097a479411184e10fda1024a14861922721aa47f987ad168500760068c33001a003c00e808f19be0d9a047c42d08e90076006800f003a0e5c2178f96805305f445893aa803b10b47f0810d09ea44947f08e671e4e14c401892891df20424a19925f0c263f62006c08f000a3e2400e8029011e003418584c11dc602ac0a28139000634fc75240d99df23af45bc8fd8811f003400e830b005200140078d3b02e2023c1848fb10156051409c800316a23ab2055c661005e0f6c926408f9a76003c0068029003a05c4185912b02f6023c055852f1fb23bec07681450272000c5a88ebe81570c2c895808f025200bc861854f058a24fc907924d015603640a2825881b3030477c40ab826e030c3ff959100ae010c2bb80e9269e0ab41f68459017637e4403843c811f05ecac88ff1036a02ac28180d90e1e023a076c109043d023e01780c3011e3af206cce7d1df2148c2ad8243069a096c0b5843f170102ae055870f01a7030c6be40ab8e1e3be2047c6610799007600e8029005e023c72a8c3b1dc5023e00e80051f12007472a800f001a00747cb8d4d011e02ac7cc85f3127a250480990b5180e0fe40698ea4815745cc4fb8fa2811f2f1c006401d80520014006800f003a023c1848c931cb9023e007800d005200740028e5d001a003c014801d08ea00148e08fb30be624f48098c070aa63ab200ecd3b0406007404780ab1c5e39b408480ed03360b34a8f8003112a34fc90780d91c4d03b60848661005e445486188a30a5e42d449b8e69237e1d5c3788e710b4216da06cc139249902ae69d801d015600bc10180ed1876515c0248ecb01b21d5c0018f01093647ba076cc3b1df9023e017810f1ccd007669d82030a8600bc047801901da39a4a4c852f003a430a0cdd4571c6d00761628cd90a460c0438e84bd23ca0af42e5801c81db) (ReplayFast.packedGroup 6 0xc740728cd91a761d741328e710d8e20ac335927f00fa159c32987c72a5e2eda05ec5cf02ba02e40208de9214a572c87680bd073103660d082a525ea05441ee85172945031e0e88033011714cc19083291756460a03dc1f70695019e3aa8008803705a470893cd2c350046023812480130034004801100ce3d8400d84bf0aa23d64024864d190e4ff449f89410322248c85a80d91d25006e00680090022019c25f801b1ec2377c2a88d291a4a3d643268c87218a24f44a09013216a4b041e2947080230024006807b00220394057904900f600240338f61001a12fc6ef85511da614cc0e486650a9d01ee0088d3b0cd2022c25b800d00124f94008866900ce3d8401984bf0aa2197c03d8169240e3caa045c00902aa019e0088009001a039403380af2092002441f80750012003403380110116247c0bd84bf0aa204b407740c3818e202440180c2818f183443d8881077e078a045c067001200340728033097e039c6ef808b0abe302c4c889251282153c2a881cd1da5022e00885c90cce003400481810a82443c6ef80e500ce02bc25f80e3011634ec9e6860d101a202440185510f0a57341de80c681c715042e4858d170e02fc0e581c10c65031e1738b3115822b0c2d688a0811700340048ddf01ca039c09b899128ca228c90790b5127e153c01984bf2bce1542033c83f00120044033807502da149c3368d3b1c9a432c40481810b92149c2a0910f0ae2146a033c83f001201d4006800927ca019c2af808a81570eb42e4866d0a8e443c48f8d490156180c39a40ab8aaa496c415854722de21ec25187a1230e186a045cc0b097e377c4c88137033a1542033c009002200349f28d3b00de019a03ec5470b1a1b1c454406f923e06a43368695105635242a38b6302d2144c13d923b2c61019e0068009002232149f28ddf0302200c4049443000617243368d3b16c605a482f850d0a264444a5e91392b9a019c6b383bd0f09019e1738b3107ce2b045618a7b10ea16ac3b8402380760564a1a807f0a22070a00dc5330a5e093a008c009001a3d4c25f951d0a661542004c07d186601f4045800d1a76006c008800500123ecc6fd8b7929fe3ab449f920f28ca05140cb40099a760034045807d00360044004806700462de438094ff127e483ca328145000600cc49196b5101e3b043478e86804701f40068fe500de008c796406f851a1a3c3a68b17179a3f9c16681391ef234fc75f40678012019ca7f893f241e51940a28003026e250485a89230a5e193c862870116f211bc40792f31d0d019e5e3810500de153c033893f1e5a483c491837908665192037c1c70251019e862854f059a24fc7bc920f101e477c75f40099c261c0400480232a7500267098701006653fc49f892309861e5c2af893d196a32c42ed84b30dba2f1c70b80090ac6375448084dd201a36ea004c7010d1a00cca7f893f1246130c3cb89452316250485a893d120e193c2978cb51962071c25980f71992019c2b18009009a012c14581e90ed6230c2808189104207640ee85b508da053a008c0ab0612029c01984bf096625a40b480c709f200440028a851f663edc756813f0be6000c49f89232d6a4b1478c401192d2384c6fd8dbb00de00442e286ff23f5031e05583090966104c03780051f6625a475685c51f7201acae78169014e12fc25984f7150a571c2f98647027e0b1449f8af100060bfc47f866d15961ccc39e8afa80df25a47098dfb1b76385c03785c50a0a0482055c0ab0047010401140ab815612fc07180c71b95038e260818e815702ac91c80c79df614bc7658129018e43142e282cd032e39f2063cefb0a5e3b2c0198129218a153c864893f127a2504b488923120e42d40bd84c50c4608c40bb40ab9b9613040938234803701f4045800d1a76031c002801b015637ec0028d5b0a9255cc0718ead05020a5414d91df2736228c9ea90b51835038e002957300823ab409c85f6815701f469d801b2afe022cab980ce8037031c03e808b001a006cab9800505fe37ec756813901c602ac7dc40e3800a55cc75692b923bd006e03e808b2ae6031c0e3969102f6006c16a80e2803701f4b4881b902f656440459573018e003469d811f0036069c0db8ec3027203b20dbd69102f614c401996bd021203b46cb8139127e25047438923216a52bc26241a7ab225a440dc801b036e0bfc70b874d1c2a3fd4b458234803705d417f85490b9259e425e8025003608841da836b0926572c3018440823f01f4b48817b018e071c071c7ff01da5a440bd80e31c2e06548b982a91c29038e0e3853101ee19849398d96818f01f40458d3b018e55cc07183092afe033e17f82d32b8208744449690818f01f42a4808b001a00cc25f8d3b2ae6038c08f8e7d06120b146e58cfd1d96340463a90ab114e227c451855f1222404485a8925098a1bec348868d032a3bfc2b187510a623c0486286670b5a5104664806700061ffc005823305160bfc063901f2d2233741d48513068206dc16780ce823f047c0718309034e3bfc0ca91731dfa1d5c78041a781c60c24b4881b703720bfc0028087158e1d3477e8ff52d161d4478040e38b92029c87381ad16fe19a469e8169033e4594a0880f9041a428400b89c101c5047eab982ff033e031c08f8e7c818f0bfc0cf8309203e00140438ac72ae615242e48727095e)))) (q (q (ReplayFast.packedGroup 6 0x996002958284c7001448e4261800a35a212ec0051fa5096e0028ce284af00146b54255800a3572129c0051949093e0028ef2849300146b24245800a342211fc0051a1508f60028dc2847300146d94235800a3812119c0051ae108c60028d6e845700146b04229800a1d8a111c0051f9d087e0028f20840300147d541ff800a3f220fec0051fa907de0028f3c83eb001468f41e9800a37f20f1c0051f7d07860028fc483bf00147de41db800a37fa0e8c0051f9907360028eec839700147c841c9800a3e020e2c0051f19070e0028f8e838300147c941bf800a3f0a0dbc0051d6506be0028eea8353001474e41a7800a3ad20d2c0051d6d068e0028e82833b00147584197800a3aba0c7c0051d5106260028eee830b00146b14181800a3c5a0bbc0051f5105560028df282a700147d2414f800a3d0a096c0051aa504a60028fae824f001478e4125800a3c1208fc0051e4504560028ec8821f001478d4107800a373a082c0051a1903de0028dea81df00146ec40ed800a3802075c005194d039e0028e6081c700147e040d3800a3bc2063c5410b92129a061c0051e9902ae0028e02812b0b04968802a8107088404140938fea0f5a045c54d17b21822041c6cb05f609fa03dc175037d01a62a581b50ab24fb2033c17d1abd017641f8074807f06e4188912a8023150c3b486c700222582016c1fb0a3500363b487830345002623f823a800b00240068005005a3e2401f80050eaa3ee438e80d2807f00240068005005a3e247d8806700ba0cb401f852506b6001478c8fb90506397400283150eba01a4061405d80120034002802d065a00240068005005a3e2402e80670d4600146fd807b1cba11c402480050662122a03dc0051f721c746fd802f1f620c54ade92f1053e430c045865900d332bc7dd405d80120034002802d1bf62f0c88a920f127e228c85a8f1900ce3ee47d8831d261a5254a9380471cba100c7d9403d8fee2532016c009001a0c74016805d007a149403482db228633fc5f04069805a00f40348009001a01ec0618525001200342a085c9097a56da03dc009001a01740638069807a491c016803d007e149427a9007224a0174004800d00d21a7c34c84f5099e03ac2a084eb030a0eaa01ec05d005a0024006831d00f63c5401e82db0126149c5888f7b0105024e0048f9700f63c5402e8e55009200b4049916705d2546c233407b80120034061802d0012003402e807b0a4e0a1c0188e550a82172425e8aa11f4101ee72a82831f2d0176004800d00ba01ec061407d8a8a1b7a03dc75d0eb656dca658fec80bb00b40758009001a017403d803f035d01ee043807a80bb00b4004800d063a01f46cc84f5200e149402b85452b2203ac01d84cf09e20bdc1ce84b90252017203ec0870012003403dc07d294d00b6004800d005a56c403d8009001a025438e80ab01a7344c06140ab80120034055802d04ca13bc2ce40c784ca1d6c1d3859c81570024006831d012a0c547b480c2812b00b400495b7001901ee004800d075e00b6004800d063a00b404380ad0186025403d8cb709ae03ac1148e0b0eaa385c14181071ba9022e18e826f000101ee03d802f011501ee017807a812b021c6f88095115a404c907893d222a52d46f893411e2a59cc6a680eb08ce003c7cb4095a5020d2c9228fa080f7445444f88a3202642d403d402d8012003418e802d00fa3fc40568da3018625840238ff119b2135c075930d020e38da016c009001a00b43aa8e6e805b00b40498009001a030c27a899f0d8a1b2c60f959101d60024006831d1ed216342c9920301d61d743aa8fef100a125c3e5826d0c4e21f2049c009294e0032016c009001a03ac18e802d0e3a01f47f881a309ea02b40618e6700061b1c19e8af91ce101f62428e54805b002400680c3005a03ac004800d0452529a016c02d00d30024061800c805b002400680eb063a150400194a7005a13d4281853109d63f847378e171ed20c344cf8c1f005e194c362858d0b2607f41ca80b1012a054c7f7402d81d61504004800d063a01a410e94a709ea1a8c83e804509d600b46d18f6900ae0c4460f802b0b26098c08a402d977200b2034c009001a0c7412695b3005b00bc86187550f390026004831d005a01a456e807d2092031c069407d805a00240348ad9181600cc2b3810e80d3002403480c280df48142ab84fe80d300240168ad91816157c18e80e5000a00cc034823f1f6239340638dfa80d3019c004802d15b2302c2af80691c9a01f418e93e50eba2b64605855f1c9a34ec03780c71c3101f60638e1680d300cc004802d0eb601a48478fdc80d3019c0198009005a01a43638d3b00662b64262868b0a661d74049882b0cd64ab493f869502f601f436787c72891024e8478fe280d3423c7f0402d8012030c0338009063a03940558e2f15ba038c73780051cba024c01690491b4500b618e80e50eb639b408480691c6e33643ae8e71075a20ac03e802d0d421f1c2bc87b081c70c740728e6f000a39747178e670cb6150c18e80e5034a1b1c13240ab801202ac061c31d0eba0002055c009063a039403380051cba39bc25f80e30d0e19a42a18cd91a760c743ae8e710156247c1d6882b2886163406140e3863a039401980e320be039a071c31d01ca39bc0028e5d0066389c07180e7aae239a2071c5c10066) (q (ReplayFast.packedGroup 6 0x742ee806d063a021c0578028800301b418e8087015e41240008005001e0914045400f800a0004036831d010e02bc824800f011707f433180518156019c0d3400f810e17242a38391063a02bc007883f0cce0eb448f882b0b2616340dd838708c6116422f808b037a1d22002c00100da0c7404380af2092001427b80512af2060a028c66703d606645b2815506621e92002c15d010e355c9cc80010a8e01b418e80af209201440fe84790cc655e438e84bb000612b40028abf15ca0ac417385f909c202f2028d12302ba17242a38667221e078495984ff150a2bc40e981d514ea412c571400180da0c7404380af00a20004325866302460742028c06d063a021c057904922462bf407d80fd00de0142122c3ad123e03f418e866703d6247ca2081bb08c6117c89e4051a24605ec05581cb040214e40288ce517b908fe1258e9f161106f62718ad715f606f4571408b8b92151c289871b011506f623987468053000432581fe8003021c0de802900da2a7c33a883f000108be143805e82bf19c453b810d8c96195c0ef406d8186061c0af810d00d907862a381e083cb198c33e415f83ca057a0f8c1f1034d0846a2b821e80db01b405541e5a14e038a0afc15f018506763fa81fc82bf038c03680ab039604240248525001e097432b88bb034e057c001814926ba06720f0c55b0b9e2f64a4f406782720424017969300cd073e017937100e50586842807680db021c0368160833b12ec0ff41618396042401781870e3a05840718d13286607fa0c3c00f04b905b62958670827b010ca6082d92b8211c4566802707260aac34e925d0c7250a405d86ae82631c8c1084089827a051c11c402982fa061a007c08902da0124a7a8895241e00cc29f810924be05f40bd813104de00a40ce8087001e00a40b6826f214e02bcae9419d8156519409b82e082db003c069816d0396021c0e785db0339073e0148087001e02bc0e791ed0155073e0848029010e003c057853f039e09ec083810f257e332c0d141cf8052030a0c2c1090cae468a014c02902db0224084802f0a7e05b492f817b02fa05fe89181a682db058407141518cc6195c0f04089801e034a014c029001e021c06981cb214e0542014c0ab001e14fc06981090812000c0b68657029200a4044935f034e05eca1381fe82db021c0a8c19d01c504ce07b90a704790226458923e805304f4014403d92ae4a5201bd0910001003e04381c7001e01c413680372c8600f201bc0370396003c0249281115e42d40b290d905b64a4c10f403d81865b6400740378186003c05492830395006e0818344801f071c04380ab003600f404481cb006e0bb429f964319ee18740718bb91a76095c00782228113071c04380ab00360222007c00f0d3611c2097c7770265048625a812081b30d7c06c40838a6a4e9202dc05b0105023e3b6808e80030c7400041258a3e1aca00ec5530039047e0a881e4816b15241da4089839601b605a80c280c71724117401b815600f400d8063005e14fc06182ed250218744568bb9241e3354a6081a680c7018c9c080e280c71c8c071916b054601d200dc0631a7602ac01e853f00360804017804904ae0114169821d039e000c0a5935300e64e340bd889f0502404c8ad922f23061eb434e82e906a60af415d81a70e220f2200dc20101c6148c91682570aee154c0e7816905a650fc00d86110cda4e0cb0d4063807a47fc055803d044614fc0369251126624d44af88b500c602240ff931f0b0a4cbc2de863f0e661882044c4d709fa44dc0714063811200bc03180cba0be069a044c4d71066038a01ec0d3043e049405582830156022410f803d02fe047c097902f019613d40c2412f9a76012401a853f0446095c0d384f50b82050413b8cd526a607fc452817b069a089c81c816d03fa157c144411f9a76000c0a5853f009200d49a9817b047e054405c812f2642088c12b811e847f095c0a5853f009200d49a9817b17de229481c8223034e09dc10781ff044e07f20bfc23f051a4e3412b814102fd08fe0018bef114642d454c403d807a080401a806304ae05fe81781a680c712d429f806d0b82050466a9215113e404c46a8731230500f61008003006a01b45f7889f00a212d413e88a52072228c85a892d20260b340a5853f2306562c5e08063230a018417782f102fe160c2c485a70d720a2c59385ed116e16fc01e40898112038a08fcc0f023d089e1a6866b002a1f444149221023d005627a8043099e13441ce801482db0b540218167099e134c289922107b20afc16082fb05fa0094b1d411f89ea010cb38942909a50226113816d0112047c092cb150185047e01786dd024a08fc122831b15420ca488a4089844e1b7408f816d0112072a113c11f02da13fc141808d2629047e08f924701a6148c2bb8b630aa607fc0d382850401047e0b680d3005e148c2bb853f16c6154c08f8127844607fca8781a6823f154c2bb852316c605a4021812703460644113810301ba037c86983b9167218f433686e5023d0a0e05a81ca84ff11cc163832e833b09b40ce80aa84f700c40248287263906760e382dc830f061c0ce4279854e023427f80af155d09be02494f9250109b6071816d81a602ac073852702da09b48a18b15043d09b629393f90185001600283a284d700141f44269800a0c9a046c0050119) (ReplayFast.packedGroup 6 0x59c03885c10282335444f88a5202240e40158f69007e164c1868399247608dc1b580db04d6009415c80948057307c4cf804303f656442a2816709da1e8c07f809d21a61b2c362836b056e0c4486e8c052476164406e81790abe3f6ca0a4029983e010c0fd959102ce01c41629115114a40e401481ad1ed200fc2c9830d073248ec11b836b01be082c2af863d282a069a014cc1f133e010c07f82af0139004e00980e3007a09740618bb90006052c0179115113e228c452892d216a40e4014829f0402013c30b958b2a0a01840ff85a720be179c2e081a6805303940018bb9039601c40158029034d00ae02b91151a7603940e58257114a40e444f90110082052c2e0820f03fa087401580b3023a05ec01b82270261004e009803d806a3664055403581ca072a009c0031662097407281cb01c6030c0a5802f00f2229481c88a3216a01c4072821f050e37941008029034e083c0fe874f0492098469d82570446004c0ff81ad044d00261438031216a236400440298a8a015c0d0819302220a92009d1e1114a40e445388db113e04fc01a82cd0a7618fc01e95950ac215a43f980292cae20d400986d88053236c47b8713005222441fe89670d26001a014c729065d00460a38f1e801f030c069800308e6038c04981fc801b2d940014001830e003400082571a7601640078525009201b42a3855b097a174400883bb0006038c29284bb034e050c2ad871d27f2030c10f828702ca34ec12b8223054e00a43ac8b4f0fe207f427e866b048e50a4264926480db0034000800f077614949fc80c30092087c143803102ca07fc29e806d295a069a036c0c31a76095c05c8e9b264250a48cb82230eb201d2024c00d001e1dd4000401baa0a0802007c05901c6003400081cb0ace01b405480c3009249b40198c9709d224844958223043e24b444e800f231e000c03f905f034e17040a1801b28e61fc43fa863d0b4e07f4668882b0402220436381ed255901fe0e5856703fe048c2de863f03fa1fd45db406d83960034000816500b2038c936892b113a00cc943821f0ada3ddc06140599a76095c0068001010e01642fa905b03fe030c29e85530356069c10f81910062115202cc00d0a4e1774000800d00b202a406181cb006607fc29e942d05b6087c14386cf02f606440bf4059801a0004293904e80530c7478782a716b245c48338618803717040a185ea801f003c0004011a32e18aa007c16500660b9463f892b113a463c00d92e6801b00340078001015600a400880e3009200bc82f81a70b82050466a889f1146229449690b520720164100853909b6185cabe806080b3335445290391a76095c2a384f512c21b1c2268365067a07f410780031ff60162014c0ab001a0004111802901860a3c024802f21fa2254907801101c633540654029844602ac006801101c60004024802f20be069c0a08cd5244a4e3445188a5043e0a0485a903900c2040c18b80290fe2000c4d4819c80b3005c00f83a100b101463b996768023003c8e0800d801e00040ff80ab0492098429e802f00a21b7400682010b0a541460e8285125e24cc49a81030216069c4a8893912be227445a80430aa6379498f8bc524c2038c133855f0b7a18fc1fb85e50b6618844c98789108253ba006c051015607fc29e8d3b04ae003c101844d001a13d43a980c301c655242de863f043e00445594051815600bc0ff800f0002088c02882012a0a307414289350206069c44e80430aa645e493092ef01c6087c2af837109062aaa028c223015600bc0ff853d00020144061828f25ce167c367889505d205ec0c8920f034e1c740408bb92229014611180ab005e34ec12b81ff0092003c000806d01c609dc0d38051043e48940a5825880db150c01781ff0a7a148ca2b821f0e0e049a028c043064a047c28885d702d5003e0e5800f01560124061805100cf4c3410f4051801e030c055802f0092000402882c51772059cae08c7f05024f4a028c0ab001e021c05680490002445485588a1111a476c451855f0b46040c34590b508e243f4140904506da038c02092612baa05a406e805109ee03e45774051816e007c2a185a500de525c86991d7190a35249ed402982ce0b7a007c0ab010e0a0a002d45706b10006069818700da0c740438001000a02bc00792bf01c6195c0d381091175003e036800f000611cc0008029030a02aa014c00303d205140e7400f80da0c7404380af000a177c00080e30cae003c0284023979204f2007d4c100da00040718657063a021c0078147020e0124084828700be224c80995250e3a518c0ed85110951003e0ad80af02da2a2a002c00100da0014007802300061f842398029214e072a014c1c5032e05f40848b3f11a2075a011c03b00da0c7404380af2bc1003e07186570266429c03381a8800b01b418e8087015e0004007800308e600a401d8159004650d403f85d50a264e5c00281511b2500a6036847301c60614099400f8172003c36e806d063a021c057800107c6056c014803b0046509ca1a807f04ea144c211841d082e00148e980db02a219dc5118ad3047e17845834029810e056c036831d015e000429480e30cae04cc0a380291515003e000800f00da0c74043827909fe02bc00089a30a52038c32b8af1005312ec338400f81c607c40e5400585620bd2000c0010a46))) (q (ReplayFast.packedGroup 6 0x11607180590036072a012c059008a0c2c2a580251a7601442508053058a01a6055822304022a7410f405380b20c2c1a382810156038c069820126525072028c059120a312a022c059071a2634022919c805700ac071404780b206fc3928152804b01640418725031608c2010c02500b1007e6198058802f01642ea81b50a9200b404c8097003e005c023805700a64f1c09b8013061648f4034809f0afe1664850802109fa025404e86271056014475c903f06821ac437c80a0813b1d143a085130dea1352010c0590132025c0298057005a175400980690b3215240da830b013e42842bf923d003e4f1c09b8055008e008400b809d099e134c289874524320bd420a86b101e2014415e8341014302840178073113e228c49690b50146137c10240a383ca103c09440a1847a079411a409d80b2026400985d5036a48f4294872681370bfc02c4099aae6016204bc05901a20c2c01e409580b2015c27b408fa58a0a34afb401180222662044c1470045018e2de8094808b1c6436b4041897240d201ad521283900b602c8041005a025c2a480350136172433490e728b6148c3f38837071e442402b8599214218240cd8ca8806b01145bf8034808b025c022803d0082439c0a6802d012e1524053916524ea0222022c31d0069010604b8635007900b669d81ad0cd6590404b8549013a00f42e494bd00c600b402081691731010607a83b7180900b6031802d0a9206b404b803d226a5a04020824d05ce039400185c9297a19ac898804520123f2c00f89890572516c0e54045807a01141f240638a9206b404b803d2d0203942e494bd0cd644c4b2084a3066630148b281f90a46072a022c26b048207cc080860507e501060d68097007a02740b7880d093a510ca6b80d52ac6110421d82b1225500b669d802d013a0104ab18045035a19acb208549175e028c05393e503950106020866b035a152404e809716fe00f489888290b9252f42c98045005a1554b2081fb00c61e1413887af01ca07040fb874f2c52070a031c1fb0a92027404b803d0b9252f40d6859300ae00b433596412cc6032406294d709463012022c09d005a06b433596410a92011404d9131245a20a404781fb00c5023e2aa80f921420e2c0298a8e805b02740d6866b012e023c02296410a9200f42e4922d0a4602642c6802c811f06b433596410396023c072409d8cd606b4a1b809b807a025eb1e80968133502ca914097a1d6014c02a8021002e007c9f581ad0a92025c2888d3d267a47e404c831305ce0e846024099a1d600848fc831520be4fac2a482d90411025e2a484bd0a3e148404d90eb00aa015c010801727d6026469d81f5012d026628f8521013643ac02a80570042005c04c80eb04a6025e04b921f20820c5497440978ba2147c04b40998132032c071802f21d6011c66a88a3216a2e0c2e8851f0a42026c8758021002e095c69d8223012f488426a84d12852025c344409ba7d600d204cd3eb01ca072c87386690b9243ac0298057035a148c2cc90a10ee6066c4d28608812f1b3436184fc812b18fca3a4089906e06e40444093859e0b0c86e83c081174cdc106408988ca027a043c2a7011a2c6a041d591025902060a2814903d101fe63881c280ef44aca2880b103de54c2000c00105e501b600082f880c3057411c405f84461d6406140598002039a015cc33015600bca0e88a3216a103c011938f0401008ea0e88a5227e008a00dc0e5186602ac02c80010056519445189250036515c5e3821f258a088a02cc0d326da0802015cc3300b208f40448149005501660a5802b0021012618a871d0a6a161431f854b0b7a24b448380830c4205ec40e80a10e92011c92a403d8002006a013c28704fd006e073801381c6004c619801a804b097439282008037004c00d80ab004e0094017941d114642d42078200804f004c01e8657028e009a01ec01b01a500ae9968002804f0424a44941c804b0cd412740238cae46e200dc0a71a76009c24c8023004e02ac00d8141034d006e17f819f04ca00bc053849921720a0417f819f247200940bd8029009e006c449806502062d6c31e8c2303fd00a691c8200804f029c93882692d0202ac05382ff247207fc132863f0402308c0bd8025805e027c04c851900420af416280790036227a011c1a1054a0f54181825729e5004e00980e2802b0b2c60940138186004c00a8035267200d400a80d30046009462d8036804b02ac04480b1004a15240848657005e507445188a5216a44fc20781d902f636fc04d8181008e08ba012c0b102125074012889f0036015c2a280f3079d0096058815e802b030c001802501a602ac0728015004e15d416d81cb17c2149404b871f0e421494084872b119e42d490982571a76088ca14940a804f000c084872b119e42d410f8027040100560728025005207ec05581cb002a04c412e40158a4a564400a8036804f0a1c027805e804b000c5a080c31772000c03b88a5227e1cac069401381c6004c01280e5004d00a6021803b01ed009e0e5825f015500960098167006a00941b88043159a11c4ae082d90d461a9434e802705561e14a149536804b0974061949b004a00a40d19311031d00a60148287043d00a60178cd5114642d46f28200803724b400d81fe804b04c401a84f5005e00d401481a7183e010c0fd959100ae) (q (ReplayFast.packedGroup 6 0x72c8d3938100ea4104034402f80ce002c9c0802304ba178c111400b807a004c069802f00163722009c02d002601dc01e8083001601240c681de809300bc01680650006052c03c889f009207fa041c06700ae02aa03bc01309ae20cc033402b807600aa009c01300cf01340e5401380ae019c0838013005a0c7c0ed4067809e019c011405981060162000c059000201da043c001010d0126024805880bb000402e4081800246b2007c001001d01f603e805880eb030402c4073a64a0162037c00100e9017e000805e80d70004046406986320162032d5bd00b1018e095805880c300042fd405b9fe2016202bcd9900b101560fd805880a71f7402c4051a67a0162026c05900020392025d0e900b1011e8958058808b514402c40419b7e016201fc96500b100ce14f80588057446402c4029800202c2012c54b00b1008e00080c2804300040fb401d862a016200dc00105cd0066000814e802f00041534013800203ba008c54500b1003602b8058801752c402c400180b2002c91c8059002200f4069800d03fe172400580010396148c0638d3b2b2215141a691a70aee491c34180410c12199c01281fc801b00340d38b790039004602c8001039600340d3800b00ae007418584c104a2034c0bd81390046038c00881ff002e41e42e291bd119a15dc45e937d0025004602c80010396007400681a70016130406981390616015c128817b00460064071400b80b2000400e800b039608040ff802d01a600845de870f01c5002e02c801d001634ec1008e3f02e2034a005c25d0066171410095050c9224d40fe889d00b200f4010866d094a080402780a704ae34ec005924100b2029c00e802f0035002e00090df0395000602c800b01a600340d3801d0272477c452913f237a07fc01788a3216a103c10091bf0502095c0008d3b05fe033c01f80b5043e016c04782228017016400e800d034e00440718257000234ec017806b005a029c64086b502d207fc100825d11a6171402781210b0a192438892c903fa157ca2184a50cda0bfc049808b1c21000602c80111a7600341c2838106fe069c071800101a600b4053849f02d248ec0ff9477040e171431e817b184600a2000c059001a069c00e813923be042445188a5216a44fcaa391bd040207fc000825d032a088c04782108003016400e8109001a069c8ef88a3216a551c10094f5009601340058139114a44fc8de91bf113e4044453897d179a0984124839b063a026c895817b023a02640eb811b0a0614242e38663088a0dec28089731366000436087b50e6d0046006801d002200ac019c00d034d00ae016801d005e050403181fe803f4b2c02c401d803e02aa00dc28105420a6403290dd2361005e1c1937a8027016402b91a700864d3c0ba850f01c1003600f80ab00b200cc001800d005e004c00b80d3028a01cc452913f003605ec0da81fd06c607fa00dc013002e00748918044802f215402c40138026016400b81a1036a05ec0178033000607fc06981452d260d8a00bc01d2246005c0e5805900365a44023401780b200cc001800d005a029c06c8233131e005a00ec059003a06848fd89690079007600e80590066000c00f80510056034a028cb41010208f2019cd3f00b2203c01e402584ba1d2c111401784aa08ac3218104802707f4006c059063a34ec41f80170026003401e86710e46152c185835100a601840448097004a1b74019848f22da20b47fa805107361f2c04888850b36419440c8b3d0f0e098c6308c27088e099c11682288067016414c8055061d009602c800d007a0c2c04b80950112000c00b801300c234ec1a8854b00a619c4034863920c6009419f8343006609cc81f403380a6014424083c30b52419440c87731669009602c8013001a00f40198095004901a602c800d007a02540198089002634ec18583510a96014c00b806101421c7481f82c5013a025c338809f00d226b41678c0902f62414247806f110a4e848328c7d09fe138c4bc8b3d051a035c0838115026e0582050c05906160d4469d8347091e088473a409d80b2003401e830b0112004c0508347019a0272050c05901120254a678013001a00f4001801700c2152c338913b105a03345438625013f01640198089001a0acc162806900ae01f4191852880d302540198068813b01644b6803c812f01642a5898a812b0034a2b803c812301642a5898b0d8e1f2c384890f110902260068d3f007900969468965004901be0f180ed01120622030c10d035e18fc0e6403380b234ec006803d06160d442a580530026005c33880a52a2e4a6c91e8965012225240d9809500a10036009800d0c7a00740e5803300060164891817b00c22e84055406181a604240a280988067203c02c400d8026034c02c809d039634ec04b830b06a2152c0298017006607fc084864b1c7e0804891805702f601bc04c92d7028a0032019c059013a072c019801f012e34ec18583510a96014c00b811303b6192c9c8815500ae01bc2cb92d70f02018430684dd207e2f1c674953b09c631ca04ec0590182025e00980d3002e007c0ff80ab0212192c00e91232732072c0bd92e10132051404b8002813308640ec40978936203444040959fea18e41e187d88027016405381a1094a47ec00981570cda0832048c05900aa0244b54405380b20e0c1c781b11895) (ReplayFast.packedGroup 5 0x1201340e5800100b6491c01e4001802600040018005000e05dc00c8153006a0812003c0130002001c006803d0052012a001c00701550006011800121be00140058001801e001c00081c7005201141748011001a014c020800500b201340e58017000602ac2398bb902c6005200bc04300aa090c074400f851e088a000c0170002001402c804d003601ac147800f0385006e00b8001051e062200bc00509fa44dc005c04d0391000600380010016004e016805f00dd002e08c823c8003002c000800500b2034c10f800f802215dc29181690a3a010c02a91a7001a48b403d8ba30d3a19b47d381348017002c0268c70801701340e140018002010c033400180021a2c8d380668003089400b8055000213fc2588bd08003005c0038001154e017c014802d00dd00062bb800500b2006c1218001003a00da000c045008e000401481e70435001e003802b01a6001c02681cb0aee57f48d3942d0a4e05cc01d800500b2002c012851d06aa087c003800500b200ec0b9942d009a072c8d385772bfa149c00580250a3a0d54035868b058a00c4009800f0031004e00980070076002c0128759167601340e594eb00dd004e0038031000a016401d8173285a01340e591a70aee57f4293800b004a14741aa806b0d160b140bb800fa37e225446b823b04264ce403e807280170184011874f04b9001e003804d001601fc010400b8046000c02b80d301c6045c1114009840200160028022800f013499c81ca800b0014003803c800b004c06980670012149426b800b000a4ce4031800308e601ac00b84fd1796020408480868017001c01e801d001632bc02e400b80ce00240098007007a001499c801f001604dc007401f8b86087a005c0130012019c99c8007007a007c8cb80510a4a010c042800b058a1dbc09787e1001d002e005804321e21864a14862b080a0ab405d86f5024a1572005c04321e214942ad94290c5602fc05d93848013002c0554007801602ac003942d05b6087a003c02f02e6019c2bb801301a60a1c8d3868b285a0b1489b804f2526225446b800706c2037c08180310476085c10a8893125a002446788f5190651b426b9339000600cc239802717820bac35f897711e201b422881d703ba04ec31e825b036e06949138338805f50b41628067234e1a2c00980d3009e4a4c449892d001223d4885933900061cb4013400b805e002c00980d300722ef40874039a622008a017c0230026034c027804d039600bc14382c91ae600e4001813916a2069a017c21f0017004c038802909ae002c017803f009a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40019 : (runProg 6 (evenMask 217) (s40019,get4 s40019 0) p40019).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1307 := (m.sepC 25 (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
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
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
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
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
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
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6097 := (m.poolC false [5, 63] [24] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [58] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6281 := (m.poolC false [12, 53] [24] 0 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6283 := (m.poolC false [12, 53] [58] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 53] [58] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6517 := (m.poolC false [29, 51] [24] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 51] [58] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 53] [24] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 53] [58] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6661 := (m.poolC false [45, 53] [24] 0 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6663 := (m.poolC false [45, 53] [58] 0 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6691 := (m.poolC false [51, 53] [58] 0 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6695 := (m.poolC false [51, 54] [58] 0 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6705 := (m.poolC false [53, 63] [24] 0 0 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6707 := (m.poolC false [53, 63] [58] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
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
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h4 h8 h36 h38 h44 h54 h56 h68 h74 h85 h104 h108 h118
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s40019 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3184 u54 54),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z821,Z4320,Z821,Z821⟩,⟨Z1515,(R Z5454 u36 36),Z1515,Z1515⟩,⟨Z2371,(R Z7012 u104 104),Z2371,Z2371⟩⟩,⟨⟨(R Z295 u69 69),(R Z3314 u120 120),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z989,(R Z4756 u8 8),Z989,Z989⟩,⟨Z1630,Z5789,Z1630,Z1630⟩,⟨(R u121 Z2516 121),Z7310,(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨Z560,Z3575,Z560,Z560⟩,⟨(R u85 Z1178 85),(R Z4875 u8 8),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u37 Z1878 37),(R (R Z6339 u54 54) u118 118),(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2688,(R (R Z7487 u54 54) u118 118),Z2688,Z2688⟩⟩,⟨⟨Z728,Z3828,Z728,Z728⟩,⟨(R u91 Z1380 91),Z5140,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u44 Z2171 44),(R (R Z6680 u54 54) u118 118),(R u44 Z2171 44),(R u44 Z2171 44)⟩,⟨(R u121 Z2942 121),(R Z7733 u104 104),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3231,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z4476 u36 36),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1533,(R Z5544 u36 36),Z1533,Z1533⟩,⟨Z2403,Z7058,Z2403,Z2403⟩⟩,⟨⟨(R Z352 u69 69),Z3373,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1033,(R Z4781 u8 8),Z1033,Z1033⟩,⟨Z1650,Z6066,Z1650,Z1650⟩,⟨Z2582,Z7357,Z2582,Z2582⟩⟩,⟨⟨Z643,Z3632,Z643,Z643⟩,⟨(R u56 Z1205 56),Z4957,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u101 (R Z1904 u69 69) 101),Z6472,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨(R u101 (R u85 Z2746 85) 101),(R (R (R Z7543 u54 54) u104 104) u118 118),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨Z752,Z3868,Z752,Z752⟩,⟨(R u27 Z1397 27),Z5175,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u44 Z2226 44),Z6895,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 Z2975 121),(R (R Z7766 u54 54) u118 118),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3265,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z910,(R Z4560 u36 36),Z910,Z910⟩,⟨Z1552,Z5656,Z1552,Z1552⟩,⟨Z2437,(R (R Z7115 u54 54) u118 118),Z2437,Z2437⟩⟩,⟨⟨(R u65 Z450 65),Z3451,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u85 (R Z1093 u69 69) 85),(R Z4804 u8 8),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R (R Z1733 u36 36) u38 38),Z6099,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2618,(R (R Z7392 u54 54) u118 118),Z2618,Z2618⟩⟩,⟨⟨Z680,Z3691,Z680,Z680⟩,⟨Z1241,Z5036,Z1241,Z1241⟩,⟨(R u101 Z1995 101),Z6536,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R Z2854 u120 120),(R (R Z7649 u54 54) u118 118),(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨Z774,(R Z4020 u8 8),Z774,Z774⟩,⟨(R u91 Z1428 91),Z5320,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u37 Z2285 37),Z6936,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R (R Z7805 u54 54) u104 104) u118 118),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩⟩,⟨⟨⟨(R (R (R u4 Z163 4) u8 8) u36 36),(R u56 Z3282 56),(R (R (R u4 Z163 4) u8 8) u36 36),(R (R (R u4 Z163 4) u8 8) u36 36)⟩,⟨Z934,Z4676,Z934,Z934⟩,⟨(R u91 Z1592 91),Z5735,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u44 Z2453 44),(R (R (R Z7149 u54 54) u104 104) u118 118),(R u44 Z2453 44),(R u44 Z2453 44)⟩⟩,⟨⟨(R u74 Z509 74),Z3510,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨Z1133,(R Z4848 u8 8),Z1133,Z1133⟩,⟨Z1791,(R Z6262 u104 104),Z1791,Z1791⟩,⟨Z2649,Z7447,Z2649,Z2649⟩⟩,⟨⟨Z706,Z3756,Z706,Z706⟩,⟨Z1307,(R Z5092 u36 36),Z1307,Z1307⟩,⟨(R u44 Z2118 44),(R Z6612 u104 104),(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨(R u56 (R Z2881 u54 54) 56),(R (R Z7686 u54 54) u118 118),(R u56 (R Z2881 u54 54) 56),(R u56 (R Z2881 u54 54) 56)⟩⟩,⟨⟨Z805,Z4164,Z805,Z805⟩,⟨Z1496,Z5394,Z1496,Z1496⟩,⟨Z2345,Z6982,Z2345,Z2345⟩,⟨(R u121 Z3136 121),(R (R Z7840 u54 54) u118 118),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3196,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z825,Z4364,Z825,Z825⟩,⟨Z1519,Z5463,Z1519,Z1519⟩,⟨Z2376,Z7023,Z2376,Z2376⟩⟩,⟨⟨(R Z321 u8 8),Z3319,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1002,(R Z4760 u8 8),Z1002,Z1002⟩,⟨Z1635,Z5850,Z1635,Z1635⟩,⟨Z2537,Z7318,Z2537,Z2537⟩⟩,⟨⟨(R u44 (R u4 Z583 4) 44),Z3589,(R u44 (R u4 Z583 4) 44),(R u44 (R u4 Z583 4) 44)⟩,⟨Z1183,(R Z4887 u8 8),Z1183,Z1183⟩,⟨(R u37 Z1885 37),(R Z6369 u104 104),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R Z2695 u120 120),(R (R Z7509 u54 54) u118 118),(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨Z734,Z3835,Z734,Z734⟩,⟨(R u91 Z1384 91),Z5146,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u44 Z2179 44),(R (R Z6692 u54 54) u118 118),(R u44 Z2179 44),(R u44 Z2179 44)⟩,⟨(R u57 Z2947 57),(R (R Z7738 u54 54) u118 118),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3240,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z887,Z4512,Z887,Z887⟩,⟨Z1538,Z5587,Z1538,Z1538⟩,⟨Z2415,Z7071,Z2415,Z2415⟩⟩,⟨⟨Z393,Z3380,Z393,Z393⟩,⟨(R Z1039 u68 68),(R Z4785 u8 8),(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨Z1654,Z6078,Z1654,Z1654⟩,⟨(R Z2589 u118 118),(R Z7362 u104 104),(R Z2589 u118 118),(R Z2589 u118 118)⟩⟩,⟨⟨Z656,Z3639,Z656,Z656⟩,⟨(R u56 Z1214 56),(R Z4981 u36 36),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R (R Z1957 u104 104) u118 118),(R (R Z6483 u54 54) u118 118),(R (R Z1957 u104 104) u118 118),(R (R Z1957 u104 104) u118 118)⟩,⟨(R u56 Z2810 56),Z7555,(R u56 Z2810 56),(R u56 Z2810 56)⟩⟩,⟨⟨Z757,Z3879,Z757,Z757⟩,⟨(R u27 Z1401 27),Z5214,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u44 Z2233 44),Z6917,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z2979 121),(R Z7772 u104 104),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3270,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z918,(R Z4580 u36 36),Z918,Z918⟩,⟨(R u27 Z1559 27),Z5675,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u44 Z2441 44),Z7122,(R u44 Z2441 44),(R u44 Z2441 44)⟩⟩,⟨⟨(R u74 Z492 74),Z3467,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨Z1107,(R Z4815 u8 8),Z1107,Z1107⟩,⟨Z1752,Z6122,Z1752,Z1752⟩,⟨Z2627,(R Z7403 u104 104),Z2627,Z2627⟩⟩,⟨⟨Z687,Z3726,Z687,Z687⟩,⟨(R Z1250 u120 120),Z5072,(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨(R u101 Z1999 101),(R (R Z6558 u54 54) u118 118),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2858,(R (R Z7657 u54 54) u118 118),Z2858,Z2858⟩⟩,⟨⟨Z778,(R Z4048 u8 8),Z778,Z778⟩,⟨Z1447,Z5354,Z1447,Z1447⟩,⟨(R u101 Z2304 101),Z6942,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3093,(R (R (R Z7809 u54 54) u104 104) u118 118),Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R (R (R u4 Z167 4) u8 8) u36 36),Z3293,(R (R (R u4 Z167 4) u8 8) u36 36),(R (R (R u4 Z167 4) u8 8) u36 36)⟩,⟨(R u27 Z945 27),Z4700,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1603,(R Z5754 u36 36),Z1603,Z1603⟩,⟨Z2465,(R (R Z7164 u54 54) u118 118),Z2465,Z2465⟩⟩,⟨⟨(R u27 Z522 27),Z3536,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1148,(R Z4857 u8 8),Z1148,Z1148⟩,⟨Z1811,Z6280,Z1811,Z1811⟩,⟨Z2656,(R (R Z7458 u54 54) u118 118),Z2656,Z2656⟩⟩,⟨⟨(R u74 Z710 74),Z3776,(R u74 Z710 74),(R u74 Z710 74)⟩,⟨(R Z1331 u10 10),Z5100,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R u44 Z2129 44),(R (R (R Z6619 u54 54) u104 104) u118 118),(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨(R u57 Z2923 57),(R (R Z7694 u54 54) u118 118),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z809,Z4212,Z809,Z809⟩,⟨Z1503,Z5403,Z1503,Z1503⟩,⟨(R Z2353 u38 38),(R (R Z6989 u54 54) u118 118),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u121 Z3143 121),(R (R Z7847 u54 54) u118 118),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3205 u118 118),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z829,Z4428,Z829,Z829⟩,⟨Z1525,Z5487,Z1525,Z1525⟩,⟨Z2380,Z7027,Z2380,Z2380⟩⟩,⟨⟨Z331,Z3341,Z331,Z331⟩,⟨(R u4 Z1009 4),(R Z4765 u8 8),(R u4 Z1009 4),(R u4 Z1009 4)⟩,⟨Z1642,Z6030,Z1642,Z1642⟩,⟨Z2561,Z7339,Z2561,Z2561⟩⟩,⟨⟨(R (R Z616 u68 68) u108 108),Z3603,(R (R Z616 u68 68) u108 108),(R (R Z616 u68 68) u108 108)⟩,⟨(R u85 Z1188 85),(R Z4895 u8 8),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u101 Z1891 101),(R (R Z6389 u54 54) u118 118),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2700,Z7522,Z2700,Z2700⟩⟩,⟨⟨Z739,Z3854,Z739,Z739⟩,⟨(R u91 Z1389 91),(R Z5152 u36 36),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2211,(R (R Z6701 u54 54) u118 118),Z2211,Z2211⟩,⟨(R u57 Z2951 57),(R (R (R Z7745 u54 54) u104 104) u118 118),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3251,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z896,Z4524,Z896,Z896⟩,⟨Z1543,Z5601,Z1543,Z1543⟩,⟨Z2429,Z7085,Z2429,Z2429⟩⟩,⟨⟨(R (R Z405 u68 68) u104 104),Z3386,(R (R Z405 u68 68) u104 104),(R (R Z405 u68 68) u104 104)⟩,⟨(R u85 Z1070 85),(R Z4792 u8 8),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1658,(R (R Z6089 u54 54) u118 118),Z1658,Z1658⟩,⟨Z2594,(R Z7372 u104 104),Z2594,Z2594⟩⟩,⟨⟨(R Z668 u69 69),Z3645,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1228,(R Z5013 u36 36),Z1228,Z1228⟩,⟨(R u37 Z1961 37),Z6512,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2819,(R (R Z7561 u54 54) u118 118),Z2819,Z2819⟩⟩,⟨⟨Z761,Z3884,Z761,Z761⟩,⟨Z1420,(R Z5269 u36 36),Z1420,Z1420⟩,⟨(R u44 Z2242 44),Z6923,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨Z2998,(R (R Z7784 u54 54) u118 118),Z2998,Z2998⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3274,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z925,Z4596,Z925,Z925⟩,⟨(R u27 Z1570 27),(R Z5710 u36 36),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2445,Z7132,Z2445,Z2445⟩⟩,⟨⟨(R u74 Z499 74),Z3472,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R (R Z1119 u21 21) u54 54),(R Z4827 u8 8),(R (R Z1119 u21 21) u54 54),(R (R Z1119 u21 21) u54 54)⟩,⟨Z1761,Z6150,Z1761,Z1761⟩,⟨Z2639,Z7428,Z2639,Z2639⟩⟩,⟨⟨(R u74 Z698 74),Z3743,(R u74 Z698 74),(R u74 Z698 74)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5079,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u57 Z2067 57),(R Z6570 u104 104),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u56 Z2867 56),Z7673,(R u56 Z2867 56),(R u56 Z2867 56)⟩⟩,⟨⟨Z787,Z4088,Z787,Z787⟩,⟨Z1470,(R Z5376 u36 36),Z1470,Z1470⟩,⟨(R u101 Z2313 101),Z6953,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R Z3102 u108 108),(R Z7813 u104 104),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩⟩,⟨⟨⟨Z247,Z3300,Z247,Z247⟩,⟨(R u91 Z970 91),Z4728,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1619,(R Z5765 u36 36),Z1619,Z1619⟩,⟨(R (R Z2483 u104 104) u108 108),(R (R Z7171 u54 54) u118 118),(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩⟩,⟨⟨(R u91 Z544 91),Z3543,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1168,(R (R Z4861 u8 8) u36 36),Z1168,Z1168⟩,⟨Z1815,(R (R Z6284 u54 54) u118 118),Z1815,Z1815⟩,⟨(R u56 Z2665 56),(R (R (R Z7465 u54 54) u104 104) u118 118),(R u56 Z2665 56),(R u56 Z2665 56)⟩⟩,⟨⟨(R u74 Z714 74),Z3786,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u74 Z1350 74),Z5120,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u74 Z2150 74),(R Z6628 u104 104),(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨(R u121 Z2932 121),Z7703,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z813,Z4272,Z813,Z813⟩,⟨Z1507,Z5432,Z1507,Z1507⟩,⟨Z2358,(R (R Z6998 u54 54) u118 118),Z2358,Z2358⟩,Z3158⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3209 u118 118),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z852 u21 21),Z4460,(R Z852 u21 21),(R Z852 u21 21)⟩,⟨Z1529,Z5493,Z1529,Z1529⟩,⟨Z2388,(R (R Z7035 u54 54) u118 118),Z2388,Z2388⟩⟩,⟨⟨(R Z347 u69 69),Z3355,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1022,(R Z4770 u8 8),Z1022,Z1022⟩,⟨Z1646,Z6060,Z1646,Z1646⟩,⟨Z2570,Z7349,Z2570,Z2570⟩⟩,⟨⟨Z625,Z3616,Z625,Z625⟩,⟨Z1194,Z4914,Z1194,Z1194⟩,⟨(R u101 Z1896 101),Z6396,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u101 Z2738 101),(R (R Z7536 u54 54) u118 118),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z747,Z3861,Z747,Z747⟩,⟨(R u91 Z1393 91),Z5165,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2220 u108 108),(R (R Z6706 u54 54) u118 118),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u57 Z2955 57),(R (R Z7760 u54 54) u118 118),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3260,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z905,Z4544,Z905,Z905⟩,⟨Z1547,Z5618,Z1547,Z1547⟩,⟨Z2433,Z7093,Z2433,Z2433⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3403,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u85 Z1083 85),(R Z4797 u8 8),(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6093,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2606,Z7383,Z2606,Z2606⟩⟩,⟨⟨Z673,Z3663,Z673,Z673⟩,⟨Z1233,Z5022,Z1233,Z1233⟩,⟨(R u37 Z1971 37),(R (R Z6521 u54 54) u118 118),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2847,Z7634,Z2847,Z2847⟩⟩,⟨⟨Z770,(R Z3996 u8 8),Z770,Z770⟩,⟨(R u91 Z1424 91),Z5282,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u44 (R Z2249 u36 36) 44),Z6928,(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7794 u54 54) u118 118),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u56 Z3278 56),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z930,Z4652,Z930,Z930⟩,⟨(R u91 Z1585 91),(R Z5716 u36 36),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2449,Z7136,Z2449,Z2449⟩⟩,⟨⟨(R u74 Z505 74),Z3491,(R u74 Z505 74),(R u74 Z505 74)⟩,⟨(R u85 Z1126 85),(R Z4840 u8 8),(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R Z1786 u36 36),(R (R Z6160 u54 54) u118 118),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2645,Z7438,Z2645,Z2645⟩⟩,⟨⟨(R u74 Z702 74),Z3750,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5086,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u121 Z2102 121),(R (R Z6590 u54 54) u118 118),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u56 Z2877 56),(R (R Z7679 u54 54) u118 118),(R u56 Z2877 56),(R u56 Z2877 56)⟩⟩,⟨⟨(R Z799 u8 8),Z4148,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u85 Z1482 85),Z5383,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨(R u101 Z2322 101),(R Z6974 u104 104),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u57 Z3112 57),(R (R Z7834 u54 54) u118 118),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨(R Z272 u38 38),Z3309,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u91 Z979 91),(R Z4752 u8 8),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1626,(R Z5773 u36 36),Z1626,Z1626⟩,⟨(R u57 Z2490 57),Z7301,(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨(R u91 Z554 91),Z3564,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R Z1174 u21 21),(R (R Z4866 u8 8) u36 36),(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R (R Z1867 u68 68) u104 104),Z6333,(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨Z2681,(R (R Z7476 u54 54) u118 118),Z2681,Z2681⟩⟩,⟨⟨Z721,Z3805,Z721,Z721⟩,⟨(R u27 Z1363 27),Z5131,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u74 Z2162 74),(R (R Z6663 u54 54) u118 118),(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨(R u121 Z2936 121),(R (R Z7724 u54 54) u118 118),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z817,Z4296,Z817,Z817⟩,⟨Z1511,Z5443,Z1511,Z1511⟩,⟨Z2366,Z7005,Z2366,Z2366⟩,(R Z3179 u54 54)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3187,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z822,Z4328,Z822,Z822⟩,⟨Z1516,Z5457,Z1516,Z1516⟩,⟨Z2372,(R (R (R Z7013 u54 54) u104 104) u118 118),Z2372,Z2372⟩⟩,⟨⟨(R Z296 u69 69),(R Z3315 u120 120),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u4 Z992 4),(R Z4757 u8 8),(R u4 Z992 4),(R u4 Z992 4)⟩,⟨Z1631,Z5793,Z1631,Z1631⟩,⟨(R u121 Z2519 121),(R Z7312 u104 104),(R u121 Z2519 121),(R u121 Z2519 121)⟩⟩,⟨⟨Z565,Z3577,Z565,Z565⟩,⟨Z1180,(R Z4876 u8 8),Z1180,Z1180⟩,⟨(R u37 Z1879 37),(R (R Z6340 u54 54) u118 118),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2689,Z7503,Z2689,Z2689⟩⟩,⟨⟨Z729,Z3829,Z729,Z729⟩,⟨(R u91 Z1381 91),Z5141,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u44 Z2172 44),(R (R Z6689 u54 54) u118 118),(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨(R u121 Z2944 121),Z7735,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3233,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u85 (R u65 Z875 65) 85),Z4480,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1535,(R Z5548 u36 36),Z1535,Z1535⟩,⟨Z2404,Z7062,Z2404,Z2404⟩⟩,⟨⟨Z381,Z3375,Z381,Z381⟩,⟨(R Z1036 u68 68),(R Z4782 u8 8),(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨Z1651,Z6068,Z1651,Z1651⟩,⟨Z2583,Z7358,Z2583,Z2583⟩⟩,⟨⟨Z644,Z3633,Z644,Z644⟩,⟨Z1206,Z4959,Z1206,Z1206⟩,⟨(R u101 Z1936 101),Z6480,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2806,(R Z7545 u104 104),Z2806,Z2806⟩⟩,⟨⟨Z753,Z3873,Z753,Z753⟩,⟨(R u27 Z1398 27),Z5177,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u44 Z2227 44),(R (R Z6898 u54 54) u118 118),(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 Z2976 121),(R (R Z7767 u54 54) u118 118),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R u56 Z3266 56),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z911,(R Z4564 u36 36),Z911,Z911⟩,⟨Z1553,Z5660,Z1553,Z1553⟩,⟨Z2438,Z7116,Z2438,Z2438⟩⟩,⟨⟨(R u74 Z488 74),Z3458,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u85 (R Z1094 u69 69) 85),(R Z4806 u8 8),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R (R Z1734 u36 36) u38 38),Z6100,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2621,(R (R Z7395 u54 54) u118 118),Z2621,Z2621⟩⟩,⟨⟨Z681,Z3692,Z681,Z681⟩,⟨Z1244,Z5039,Z1244,Z1244⟩,⟨(R u101 Z1996 101),(R Z6538 u104 104),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R Z2855 u120 120),(R Z7652 u104 104),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨Z775,(R Z4024 u8 8),Z775,Z775⟩,⟨(R u91 Z1429 91),Z5329,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u37 Z2290 37),(R Z6938 u104 104),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z3052,(R Z7806 u104 104),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R (R (R u4 Z164 4) u8 8) u36 36),Z3283,(R (R (R u4 Z164 4) u8 8) u36 36),(R (R (R u4 Z164 4) u8 8) u36 36)⟩,⟨Z935,Z4684,Z935,Z935⟩,⟨(R u91 Z1596 91),Z5736,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u44 Z2454 44),(R Z7151 u104 104),(R u44 Z2454 44),(R u44 Z2454 44)⟩⟩,⟨⟨(R u74 Z510 74),Z3512,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨Z1135,(R (R Z4849 u8 8) u36 36),Z1135,Z1135⟩,⟨Z1799,(R Z6264 u104 104),Z1799,Z1799⟩,⟨Z2651,(R (R Z7450 u54 54) u118 118),Z2651,Z2651⟩⟩,⟨⟨Z707,Z3757,Z707,Z707⟩,⟨Z1318,Z5094,Z1318,Z1318⟩,⟨(R u44 Z2119 44),(R Z6616 u104 104),(R u44 Z2119 44),(R u44 Z2119 44)⟩,⟨(R u56 Z2884 56),Z7688,(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨Z806,Z4180,Z806,Z806⟩,⟨Z1500,Z5397,Z1500,Z1500⟩,⟨Z2348,Z6983,Z2348,Z2348⟩,⟨(R u121 Z3137 121),(R (R Z7841 u54 54) u118 118),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3197,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z826,(R Z4384 u36 36),Z826,Z826⟩,⟨Z1520,Z5474,Z1520,Z1520⟩,⟨Z2377,(R (R Z7024 u54 54) u118 118),Z2377,Z2377⟩⟩,⟨⟨(R Z322 u8 8),Z3321,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u4 Z1003 4),(R Z4761 u8 8),(R u4 Z1003 4),(R u4 Z1003 4)⟩,⟨Z1636,Z5851,Z1636,Z1636⟩,⟨Z2541,Z7333,Z2541,Z2541⟩⟩,⟨⟨(R u44 (R u4 Z585 4) 44),Z3596,(R u44 (R u4 Z585 4) 44),(R u44 (R u4 Z585 4) 44)⟩,⟨Z1184,(R Z4888 u8 8),Z1184,Z1184⟩,⟨(R (R u37 Z1888 37) u38 38),(R Z6371 u104 104),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R Z2696 u120 120),Z7510,(R Z2696 u120 120),(R Z2696 u120 120)⟩⟩,⟨⟨Z735,Z3837,Z735,Z735⟩,⟨(R u91 Z1385 91),(R Z5148 u36 36),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2196,Z6693,Z2196,Z2196⟩,⟨(R u57 Z2948 57),Z7739,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3245,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z888,(R Z4515 u36 36),Z888,Z888⟩,⟨Z1539,Z5591,Z1539,Z1539⟩,⟨Z2418,Z7076,Z2418,Z2418⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z3382,(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨(R Z1040 u68 68),(R Z4787 u8 8),(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨Z1655,Z6080,Z1655,Z1655⟩,⟨(R Z2590 u118 118),Z7364,(R Z2590 u118 118),(R Z2590 u118 118)⟩⟩,⟨⟨Z660,Z3641,Z660,Z660⟩,⟨(R u56 Z1216 56),Z4984,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z1958,(R (R Z6484 u54 54) u118 118),Z1958,Z1958⟩,⟨(R u56 Z2811 56),Z7557,(R u56 Z2811 56),(R u56 Z2811 56)⟩⟩,⟨⟨Z758,Z3880,Z758,Z758⟩,⟨(R u27 Z1402 27),Z5215,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u44 Z2235 44),Z6920,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u121 Z2980 121),(R (R (R Z7773 u54 54) u104 104) u118 118),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3271,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z920,(R Z4584 u36 36),Z920,Z920⟩,⟨(R u27 Z1560 27),Z5677,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u44 Z2442 44),Z7124,(R u44 Z2442 44),(R u44 Z2442 44)⟩⟩,⟨⟨(R u74 Z495 74),Z3469,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨Z1109,(R (R Z4816 u8 8) u36 36),Z1109,Z1109⟩,⟨Z1755,Z6130,Z1755,Z1755⟩,⟨Z2630,(R (R Z7408 u54 54) u118 118),Z2630,Z2630⟩⟩,⟨⟨Z691,Z3727,Z691,Z691⟩,⟨(R Z1251 u120 120),Z5073,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u101 Z2000 101),(R (R Z6559 u54 54) u118 118),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u56 Z2864 56),(R Z7663 u104 104),(R u56 Z2864 56),(R u56 Z2864 56)⟩⟩,⟨⟨Z780,Z4052,Z780,Z780⟩,⟨Z1450,(R Z5363 u36 36),Z1450,Z1450⟩,⟨(R u101 Z2307 101),(R (R Z6943 u54 54) u118 118),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3096,(R Z7810 u104 104),Z3096,Z3096⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3294,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u27 Z954 27),Z4704,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1606,(R Z5755 u36 36),Z1606,Z1606⟩,⟨Z2471,Z7165,Z2471,Z2471⟩⟩,⟨⟨(R u27 Z524 27),Z3539,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨Z1156,(R Z4858 u8 8),Z1156,Z1156⟩,⟨Z1812,(R (R Z6281 u54 54) u118 118),Z1812,Z1812⟩,⟨(R u56 Z2658 56),(R Z7462 u104 104),(R u56 Z2658 56),(R u56 Z2658 56)⟩⟩,⟨⟨Z711,Z3778,Z711,Z711⟩,⟨(R u74 Z1345 74),Z5115,(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R u44 Z2131 44),(R (R (R Z6620 u54 54) u104 104) u118 118),(R u44 Z2131 44),(R u44 Z2131 44)⟩,⟨(R u57 Z2929 57),Z7695,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z810,(R Z4216 u36 36),Z810,Z810⟩,⟨Z1504,Z5405,Z1504,Z1504⟩,⟨(R Z2354 u38 38),(R Z6993 u104 104),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u121 Z3144 121),(R (R Z7849 u54 54) u118 118),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z3206 u118 118),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z830,(R Z4432 u36 36),Z830,Z830⟩,⟨Z1526,Z5488,Z1526,Z1526⟩,⟨Z2381,(R (R Z7028 u54 54) u118 118),Z2381,Z2381⟩⟩,⟨⟨Z332,Z3351,Z332,Z332⟩,⟨Z1011,(R Z4766 u8 8),Z1011,Z1011⟩,⟨Z1643,Z6038,Z1643,Z1643⟩,⟨(R Z2562 u54 54),(R (R Z7340 u54 54) u118 118),(R Z2562 u54 54),(R Z2562 u54 54)⟩⟩,⟨⟨Z618,Z3613,Z618,Z618⟩,⟨(R u85 Z1189 85),(R Z4901 u8 8),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u101 Z1892 101),(R (R Z6390 u54 54) u118 118),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u37 Z2712 37),Z7526,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z740,Z3858,Z740,Z740⟩,⟨(R u91 Z1390 91),(R Z5154 u36 36),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2214,(R (R Z6702 u54 54) u118 118),Z2214,Z2214⟩,⟨(R u57 Z2952 57),(R Z7746 u104 104),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3257,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z898,Z4528,Z898,Z898⟩,⟨Z1544,Z5605,Z1544,Z1544⟩,⟨Z2430,Z7089,Z2430,Z2430⟩⟩,⟨⟨Z406,Z3388,Z406,Z406⟩,⟨(R u85 Z1073 85),(R Z4793 u8 8),(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z6090 u54 54) u118 118),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2597,(R Z7373 u104 104),Z2597,Z2597⟩⟩,⟨⟨(R Z669 u69 69),Z3647,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1229,(R Z5014 u36 36),Z1229,Z1229⟩,⟨(R u37 Z1962 37),Z6517,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2821,(R (R Z7564 u54 54) u118 118),Z2821,Z2821⟩⟩,⟨⟨Z764,Z3886,Z764,Z764⟩,⟨(R u91 Z1421 91),(R Z5270 u36 36),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u44 (R Z2244 u36 36) 44),(R Z6924 u104 104),(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7788 u54 54) u118 118),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u56 Z3275 56),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z927,Z4616,Z927,Z927⟩,⟨(R u27 Z1571 27),(R Z5711 u36 36),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u44 Z2446 44),Z7133,(R u44 Z2446 44),(R u44 Z2446 44)⟩⟩,⟨⟨(R u74 Z500 74),Z3475,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R u85 Z1122 85),(R Z4831 u8 8),(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1762,(R (R Z6157 u54 54) u118 118),Z1762,Z1762⟩,⟨Z2641,(R (R Z7431 u54 54) u118 118),Z2641,Z2641⟩⟩,⟨⟨Z699,Z3745,Z699,Z699⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5081,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u57 Z2074 57),(R Z6572 u104 104),(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u56 Z2868 56),(R (R Z7675 u54 54) u118 118),(R u56 Z2868 56),(R u56 Z2868 56)⟩⟩,⟨⟨Z790,Z4092,Z790,Z790⟩,⟨(R u85 Z1475 85),(R Z5377 u36 36),(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R u101 Z2316 101),Z6954,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R Z3103 u108 108),(R (R (R Z7815 u54 54) u104 104) u118 118),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),Z3302,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u91 Z971 91),Z4732,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1620,(R Z5768 u36 36),Z1620,Z1620⟩,⟨(R Z2485 u104 104),Z7172,(R Z2485 u104 104),(R Z2485 u104 104)⟩⟩,⟨⟨(R u91 Z546 91),Z3546,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R Z1169 u21 21),(R (R Z4862 u8 8) u36 36),(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨Z1817,Z6308,Z1817,Z1817⟩,⟨Z2675,(R Z7466 u104 104),Z2675,Z2675⟩⟩,⟨⟨(R u74 Z715 74),Z3789,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u74 Z1352 74),Z5125,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u74 Z2152 74),Z6656,(R u74 Z2152 74),(R u74 Z2152 74)⟩,⟨(R u121 Z2933 121),(R (R (R Z7709 u54 54) u104 104) u118 118),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z814,(R Z4276 u36 36),Z814,Z814⟩,⟨Z1508,Z5436,Z1508,Z1508⟩,⟨Z2361,(R Z7001 u104 104),Z2361,Z2361⟩,Z3168⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3210 u118 118),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z859 65),Z4464,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1530,(R Z5532 u36 36),Z1530,Z1530⟩,⟨Z2389,Z7036,Z2389,Z2389⟩⟩,⟨⟨(R Z348 u69 69),Z3357,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨Z1026,(R Z4775 u8 8),Z1026,Z1026⟩,⟨Z1647,Z6061,Z1647,Z1647⟩,⟨Z2571,(R (R Z7350 u54 54) u118 118),Z2571,Z2571⟩⟩,⟨⟨Z639,Z3617,Z639,Z639⟩,⟨Z1199,(R Z4942 u36 36),Z1199,Z1199⟩,⟨(R u101 Z1898 101),Z6460,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u101 Z2740 101),(R Z7540 u104 104),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z749,Z3862,Z749,Z749⟩,⟨Z1394,Z5169,Z1394,Z1394⟩,⟨(R Z2221 u108 108),(R (R Z6707 u54 54) u118 118),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u57 Z2956 57),Z7761,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3262,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z906,Z4548,Z906,Z906⟩,⟨Z1549,Z5625,Z1549,Z1549⟩,⟨Z2434,Z7094,Z2434,Z2434⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3441,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u85 (R Z1089 u69 69) 85),(R Z4800 u8 8),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6094,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2613,Z7384,Z2613,Z2613⟩⟩,⟨⟨Z674,Z3665,Z674,Z674⟩,⟨Z1235,Z5026,Z1235,Z1235⟩,⟨(R u37 Z1972 37),(R (R Z6522 u54 54) u118 118),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2850,(R (R Z7640 u54 54) u118 118),Z2850,Z2850⟩⟩,⟨⟨Z771,(R Z4008 u8 8),Z771,Z771⟩,⟨(R u91 Z1425 91),Z5285,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2276,(R (R Z6929 u54 54) u118 118),Z2276,Z2276⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7795 u54 54) u118 118),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u56 Z3279 56),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z931,Z4664,Z931,Z931⟩,⟨(R u91 Z1586 91),Z5718,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2450,Z7140,Z2450,Z2450⟩⟩,⟨⟨(R u74 Z506 74),Z3495,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R u85 Z1127 85),(R Z4842 u8 8),(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R Z1787 u36 36),Z6237,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2646,Z7440,Z2646,Z2646⟩⟩,⟨⟨(R u74 Z703 74),Z3752,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5089,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u121 Z2106 121),(R (R Z6592 u54 54) u118 118),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u56 Z2878 56),(R (R Z7682 u54 54) u118 118),(R u56 Z2878 56),(R u56 Z2878 56)⟩⟩,⟨⟨(R Z801 u8 8),(R Z4152 u36 36),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1483,Z5387,Z1483,Z1483⟩,⟨Z2329,Z6976,Z2329,Z2329⟩,⟨(R u57 Z3116 57),Z7836,(R u57 Z3116 57),(R u57 Z3116 57)⟩⟩⟩,⟨⟨⟨Z285,(R Z3311 u120 120),Z285,Z285⟩,⟨(R u91 Z980 91),(R Z4753 u8 8),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1627,(R Z5774 u36 36),Z1627,Z1627⟩,⟨(R u57 Z2493 57),Z7303,(R u57 Z2493 57),(R u57 Z2493 57)⟩⟩,⟨⟨(R u91 Z555 91),Z3568,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u85 Z1175 85),(R (R Z4867 u8 8) u36 36),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R (R Z1868 u68 68) u108 108),Z6335,(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨Z2682,(R (R Z7480 u54 54) u118 118),Z2682,Z2682⟩⟩,⟨⟨Z724,Z3823,Z724,Z724⟩,⟨(R u27 Z1377 27),Z5136,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u74 Z2163 74),(R (R Z6664 u54 54) u118 118),(R u74 Z2163 74),(R u74 Z2163 74)⟩,⟨(R u121 Z2939 121),(R (R Z7727 u54 54) u118 118),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z818,Z4304,Z818,Z818⟩,⟨Z1512,Z5447,Z1512,Z1512⟩,⟨Z2367,(R (R Z7006 u54 54) u118 118),Z2367,Z2367⟩,(R Z3180 u54 54)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3188,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z823,(R Z4332 u36 36),Z823,Z823⟩,⟨Z1517,Z5461,Z1517,Z1517⟩,⟨Z2374,(R Z7015 u104 104),Z2374,Z2374⟩⟩,⟨⟨(R Z298 u69 69),(R Z3316 u120 120),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u4 Z995 4),(R (R Z4758 u8 8) u36 36),(R u4 Z995 4),(R u4 Z995 4)⟩,⟨Z1632,Z5799,Z1632,Z1632⟩,⟨(R u121 Z2523 121),Z7315,(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨(R u44 (R u4 Z574 4) 44),Z3579,(R u44 (R u4 Z574 4) 44),(R u44 (R u4 Z574 4) 44)⟩,⟨Z1181,(R Z4882 u8 8),Z1181,Z1181⟩,⟨(R u37 Z1880 37),Z6355,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2693,(R Z7504 u104 104),Z2693,Z2693⟩⟩,⟨⟨Z732,Z3830,Z732,Z732⟩,⟨(R u91 Z1382 91),Z5142,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u44 Z2175 44),(R (R Z6690 u54 54) u118 118),(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u121 Z2945 121),Z7736,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3234,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z883,Z4488,Z883,Z883⟩,⟨Z1536,Z5552,Z1536,Z1536⟩,⟨Z2406,Z7064,Z2406,Z2406⟩⟩,⟨⟨Z382,Z3376,Z382,Z382⟩,⟨Z1037,(R Z4783 u8 8),Z1037,Z1037⟩,⟨Z1652,(R Z6070 u104 104),Z1652,Z1652⟩,⟨Z2587,(R (R Z7359 u54 54) u118 118),Z2587,Z2587⟩⟩,⟨⟨Z647,Z3635,Z647,Z647⟩,⟨(R u56 Z1208 56),Z4963,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u101 Z1938 101),(R (R Z6481 u54 54) u118 118),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u56 Z2807 56),Z7552,(R u56 Z2807 56),(R u56 Z2807 56)⟩⟩,⟨⟨Z754,Z3874,Z754,Z754⟩,⟨(R u27 Z1399 27),Z5184,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u44 Z2229 44),Z6899,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z2977 121),(R Z7770 u104 104),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3268,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z913,(R Z4568 u36 36),Z913,Z913⟩,⟨(R u27 Z1554 27),Z5661,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2439,Z7118,Z2439,Z2439⟩⟩,⟨⟨(R u74 Z489 74),Z3463,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨Z1095,(R Z4810 u8 8),Z1095,Z1095⟩,⟨(R (R Z1735 u36 36) u38 38),Z6105,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2623,(R (R Z7396 u54 54) u118 118),Z2623,Z2623⟩⟩,⟨⟨Z685,Z3696,Z685,Z685⟩,⟨Z1248,Z5065,Z1248,Z1248⟩,⟨(R u101 Z1997 101),Z6556,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R Z2856 u120 120),Z7654,(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨Z776,(R Z4040 u8 8),Z776,Z776⟩,⟨(R u91 Z1430 91),Z5341,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u37 Z2291 37),Z6940,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3074,(R Z7807 u104 104),Z3074,Z3074⟩⟩⟩,⟨⟨⟨(R (R u4 Z165 4) u36 36),(R u56 Z3284 56),(R (R u4 Z165 4) u36 36),(R (R u4 Z165 4) u36 36)⟩,⟨Z936,Z4688,Z936,Z936⟩,⟨(R u91 Z1597 91),Z5737,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2455,Z7159,Z2455,Z2455⟩⟩,⟨⟨(R u74 Z511 74),Z3530,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨Z1138,(R Z4852 u8 8),Z1138,Z1138⟩,⟨Z1800,Z6272,Z1800,Z1800⟩,⟨(R u56 Z2652 56),Z7451,(R u56 Z2652 56),(R u56 Z2652 56)⟩⟩,⟨⟨(R u74 Z708 74),Z3763,(R u74 Z708 74),(R u74 Z708 74)⟩,⟨Z1329,Z5095,Z1329,Z1329⟩,⟨Z2122,(R (R (R Z6617 u54 54) u104 104) u118 118),Z2122,Z2122⟩,⟨(R u56 (R Z2885 u54 54) 56),Z7691,(R u56 (R Z2885 u54 54) 56),(R u56 (R Z2885 u54 54) 56)⟩⟩,⟨⟨Z807,Z4184,Z807,Z807⟩,⟨Z1501,Z5400,Z1501,Z1501⟩,⟨(R Z2350 u38 38),Z6986,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u121 Z3138 121),(R (R Z7843 u54 54) u118 118),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3200,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z827,Z4412,Z827,Z827⟩,⟨Z1521,Z5478,Z1521,Z1521⟩,⟨Z2378,Z7025,Z2378,Z2378⟩⟩,⟨⟨(R Z323 u8 8),Z3322,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u4 Z1005 4),(R Z4762 u8 8),(R u4 Z1005 4),(R u4 Z1005 4)⟩,⟨Z1640,Z5852,Z1640,Z1640⟩,⟨Z2551,Z7337,Z2551,Z2551⟩⟩,⟨⟨(R u74 Z592 74),Z3598,(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R u85 Z1186 85),(R Z4889 u8 8),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u101 Z1889 101),(R Z6372 u104 104),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R Z2698 u120 120),Z7512,(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨Z737,Z3839,Z737,Z737⟩,⟨(R u91 Z1387 91),(R Z5150 u36 36),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2207,Z6695,Z2207,Z2207⟩,⟨(R u57 Z2949 57),(R Z7742 u104 104),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩⟩,⟨⟨⟨Z35,Z3246,Z35,Z35⟩,⟨Z890,(R Z4516 u36 36),Z890,Z890⟩,⟨Z1540,Z5595,Z1540,Z1540⟩,⟨Z2421,Z7078,Z2421,Z2421⟩⟩,⟨⟨(R (R Z402 u68 68) u104 104),Z3384,(R (R Z402 u68 68) u104 104),(R (R Z402 u68 68) u104 104)⟩,⟨(R Z1041 u68 68),(R Z4788 u8 8),(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨Z1656,Z6082,Z1656,Z1656⟩,⟨(R Z2592 u118 118),(R (R Z7367 u54 54) u118 118),(R Z2592 u118 118),(R Z2592 u118 118)⟩⟩,⟨⟨(R Z665 u69 69),Z3642,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u56 Z1219 56),Z4988,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u37 Z1959 37),Z6496,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u56 Z2813 56),(R (R Z7558 u54 54) u118 118),(R u56 Z2813 56),(R u56 Z2813 56)⟩⟩,⟨⟨Z759,Z3881,Z759,Z759⟩,⟨(R u27 Z1403 27),Z5221,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u44 Z2236 44),Z6921,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u121 Z2981 121),(R Z7774 u104 104),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R u56 Z3272 56),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z921,(R Z4588 u36 36),Z921,Z921⟩,⟨(R u27 Z1565 27),Z5691,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2443,(R (R Z7125 u54 54) u118 118),Z2443,Z2443⟩⟩,⟨⟨(R u74 Z497 74),Z3470,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1112,(R Z4824 u8 8),Z1112,Z1112⟩,⟨Z1759,(R Z6138 u104 104),Z1759,Z1759⟩,⟨Z2632,Z7424,Z2632,Z2632⟩⟩,⟨⟨(R Z694 u10 10),Z3729,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R Z1252 u120 120),Z5077,(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R u56 Z2019 56),(R (R Z6560 u54 54) u118 118),(R u56 Z2019 56),(R u56 Z2019 56)⟩,⟨(R u56 Z2865 56),(R (R (R Z7664 u54 54) u104 104) u118 118),(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨Z781,Z4080,Z781,Z781⟩,⟨Z1457,(R Z5374 u36 36),Z1457,Z1457⟩,⟨(R u101 Z2310 101),Z6950,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3100,(R Z7811 u104 104),Z3100,Z3100⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3296,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u91 Z964 91),Z4708,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1609,(R Z5759 u36 36),Z1609,Z1609⟩,⟨Z2477,(R (R Z7167 u54 54) u118 118),Z2477,Z2477⟩⟩,⟨⟨(R u27 Z531 27),Z3540,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1158,(R (R Z4859 u8 8) u36 36),Z1158,Z1158⟩,⟨Z1813,(R (R Z6282 u54 54) u118 118),Z1813,Z1813⟩,⟨(R u56 Z2660 56),(R Z7463 u104 104),(R u56 Z2660 56),(R u56 Z2660 56)⟩⟩,⟨⟨Z712,Z3780,Z712,Z712⟩,⟨(R u74 Z1347 74),Z5116,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2134,(R Z6622 u104 104),Z2134,Z2134⟩,⟨(R u121 Z2930 121),Z7700,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z811,Z4244,Z811,Z811⟩,⟨Z1505,Z5409,Z1505,Z1505⟩,⟨(R Z2355 u38 38),Z6995,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u121 Z3150 121),(R (R Z7850 u54 54) u118 118),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3207,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u1 Z833 1),Z4444,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1527,Z5491,Z1527,Z1527⟩,⟨Z2382,(R (R Z7031 u54 54) u118 118),Z2382,Z2382⟩⟩,⟨⟨Z334,Z3352,Z334,Z334⟩,⟨Z1016,(R Z4767 u8 8),Z1016,Z1016⟩,⟨Z1644,Z6040,Z1644,Z1644⟩,⟨(R Z2563 u54 54),Z7343,(R Z2563 u54 54),(R Z2563 u54 54)⟩⟩,⟨⟨Z619,Z3614,Z619,Z619⟩,⟨(R u85 Z1190 85),(R Z4902 u8 8),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u101 Z1894 101),(R (R Z6391 u54 54) u118 118),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u37 Z2714 37),(R (R Z7528 u54 54) u118 118),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z742,Z3859,Z742,Z742⟩,⟨(R u91 Z1391 91),(R Z5155 u36 36),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2217 u108 108),(R (R Z6704 u54 54) u118 118),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u57 Z2953 57),Z7755,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3258,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z901,Z4532,Z901,Z901⟩,⟨Z1545,Z5606,Z1545,Z1545⟩,⟨Z2431,Z7090,Z2431,Z2431⟩⟩,⟨⟨(R Z429 u10 10),Z3390,(R Z429 u10 10),(R Z429 u10 10)⟩,⟨(R u85 Z1077 85),(R Z4794 u8 8),(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z6091 u54 54) u118 118),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2600,(R (R (R Z7374 u54 54) u104 104) u118 118),Z2600,Z2600⟩⟩,⟨⟨(R Z670 u69 69),Z3651,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1230,(R Z5018 u36 36),Z1230,Z1230⟩,⟨(R u37 Z1969 37),Z6519,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2824,(R (R Z7565 u54 54) u118 118),Z2824,Z2824⟩⟩,⟨⟨Z765,(R Z3980 u8 8),Z765,Z765⟩,⟨(R u91 Z1422 91),(R Z5274 u36 36),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u44 (R Z2245 u36 36) 44),Z6926,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7789,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3276,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z928,Z4624,Z928,Z928⟩,⟨(R u91 Z1580 91),(R Z5712 u36 36),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u44 Z2447 44),(R (R Z7134 u54 54) u118 118),(R u44 Z2447 44),(R u44 Z2447 44)⟩⟩,⟨⟨(R u74 Z501 74),Z3479,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u85 Z1123 85),(R Z4838 u8 8),(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨Z1763,(R (R Z6158 u54 54) u118 118),Z1763,Z1763⟩,⟨Z2642,Z7434,Z2642,Z2642⟩⟩,⟨⟨Z700,Z3746,Z700,Z700⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5083,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u121 Z2093 121),Z6578,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u56 Z2869 56),Z7676,(R u56 Z2869 56),(R u56 Z2869 56)⟩⟩,⟨⟨Z793,Z4096,Z793,Z793⟩,⟨Z1476,(R Z5379 u36 36),Z1476,Z1476⟩,⟨(R u101 Z2317 101),(R (R Z6956 u54 54) u118 118),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 Z3106 57),(R (R (R Z7816 u54 54) u104 104) u118 118),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),Z3303,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u91 Z973 91),(R (R Z4741 u8 8) u36 36),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1621,(R Z5771 u36 36),Z1621,Z1621⟩,⟨(R (R Z2486 u104 104) u108 108),Z7296,(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩⟩,⟨⟨(R u91 Z548 91),Z3547,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R Z1170 u21 21),(R (R Z4863 u8 8) u36 36),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨Z1847,Z6316,Z1847,Z1847⟩,⟨Z2676,Z7474,Z2676,Z2676⟩⟩,⟨⟨(R u74 Z716 74),Z3791,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u74 Z1353 74),Z5127,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2160,(R (R Z6661 u54 54) u118 118),Z2160,Z2160⟩,⟨(R u121 Z2934 121),Z7719,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z815,Z4288,Z815,Z815⟩,⟨Z1509,Z5440,Z1509,Z1509⟩,⟨Z2362,Z7003,Z2362,Z2362⟩,Z3174⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3211,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u85 (R u65 Z862 65) 85),Z4468,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1531,(R Z5542 u36 36),Z1531,Z1531⟩,⟨Z2392,Z7054,Z2392,Z2392⟩⟩,⟨⟨(R Z349 u69 69),Z3359,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨Z1028,(R Z4776 u8 8),Z1028,Z1028⟩,⟨Z1648,Z6062,Z1648,Z1648⟩,⟨Z2577,(R Z7354 u104 104),Z2577,Z2577⟩⟩,⟨⟨Z640,Z3619,Z640,Z640⟩,⟨Z1201,Z4945,Z1201,Z1201⟩,⟨(R u101 Z1899 101),(R Z6462 u104 104),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u101 (R u85 Z2742 85) 101),(R Z7541 u104 104),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨Z750,Z3864,Z750,Z750⟩,⟨(R u27 Z1395 27),Z5171,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2222,Z6890,Z2222,Z2222⟩,⟨(R u121 Z2973 121),Z7762,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3263,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z907,Z4552,Z907,Z907⟩,⟨Z1550,Z5635,Z1550,Z1550⟩,⟨Z2435,Z7113,Z2435,Z2435⟩⟩,⟨⟨(R u65 Z443 65),Z3443,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u85 (R Z1091 u69 69) 85),(R Z4801 u8 8),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6095,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2615,(R (R Z7385 u54 54) u118 118),Z2615,Z2615⟩⟩,⟨⟨Z675,Z3689,Z675,Z675⟩,⟨Z1238,Z5029,Z1238,Z1238⟩,⟨(R u37 Z1973 37),(R (R Z6523 u54 54) u118 118),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2852,(R Z7644 u104 104),Z2852,Z2852⟩⟩,⟨⟨Z772,(R (R Z4012 u8 8) u36 36),Z772,Z772⟩,⟨(R u91 Z1426 91),Z5295,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u37 Z2278 37),Z6934,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7803 u104 104),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3280,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z932,Z4668,Z932,Z932⟩,⟨(R u91 Z1590 91),Z5725,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2451,(R (R Z7142 u54 54) u118 118),Z2451,Z2451⟩⟩,⟨⟨(R u74 Z507 74),Z3508,(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R u85 Z1129 85),(R Z4846 u8 8),(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R Z1788 u36 36),Z6252,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2647,(R (R Z7441 u54 54) u118 118),Z2647,Z2647⟩⟩,⟨⟨(R u74 Z704 74),Z3753,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5090,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2112,(R Z6608 u104 104),Z2112,Z2112⟩,⟨(R u56 Z2879 56),Z7683,(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨(R Z802 u8 8),Z4156,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u85 Z1487 85),Z5388,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2341,Z6977,Z2341,Z2341⟩,⟨(R u57 Z3118 57),(R (R Z7837 u54 54) u118 118),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨Z287,(R Z3312 u120 120),Z287,Z287⟩,⟨(R u91 Z982 91),(R Z4754 u8 8),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1628,(R Z5776 u36 36),Z1628,Z1628⟩,⟨(R u57 Z2497 57),(R (R Z7304 u54 54) u118 118),(R u57 Z2497 57),(R u57 Z2497 57)⟩⟩,⟨⟨(R u91 Z557 91),Z3572,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u85 Z1176 85),(R Z4869 u8 8),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R (R (R Z1869 u68 68) u104 104) u108 108),(R (R Z6337 u54 54) u118 118),(R (R (R Z1869 u68 68) u104 104) u108 108),(R (R (R Z1869 u68 68) u104 104) u108 108)⟩,⟨Z2683,(R (R Z7483 u54 54) u118 118),Z2683,Z2683⟩⟩,⟨⟨Z726,Z3824,Z726,Z726⟩,⟨(R u91 Z1378 91),(R Z5138 u36 36),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2164 u108 108),Z6666,(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u121 Z2940 121),(R (R Z7730 u54 54) u118 118),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z819,Z4308,Z819,Z819⟩,⟨Z1513,Z5451,Z1513,Z1513⟩,⟨Z2368,(R Z7010 u104 104),Z2368,Z2368⟩,Z3181⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3194,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z824,Z4348,Z824,Z824⟩,⟨Z1518,Z5462,Z1518,Z1518⟩,⟨Z2375,Z7022,Z2375,Z2375⟩⟩,⟨⟨Z300,Z3317,Z300,Z300⟩,⟨(R u4 Z1001 4),(R Z4759 u8 8),(R u4 Z1001 4),(R u4 Z1001 4)⟩,⟨Z1634,Z5820,Z1634,Z1634⟩,⟨(R u121 Z2529 121),(R (R Z7317 u54 54) u118 118),(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨(R u4 Z582 4),Z3586,(R u4 Z582 4),(R u4 Z582 4)⟩,⟨Z1182,(R Z4886 u8 8),Z1182,Z1182⟩,⟨(R u37 Z1881 37),Z6362,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R Z2694 u120 120),Z7507,(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨Z733,Z3833,Z733,Z733⟩,⟨(R u91 Z1383 91),Z5145,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u44 Z2177 44),(R (R Z6691 u54 54) u118 118),(R u44 Z2177 44),(R u44 Z2177 44)⟩,⟨Z2946,Z7737,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3239,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z884,Z4504,Z884,Z884⟩,⟨Z1537,Z5569,Z1537,Z1537⟩,⟨Z2414,(R (R Z7065 u54 54) u118 118),Z2414,Z2414⟩⟩,⟨⟨Z387,Z3378,Z387,Z387⟩,⟨(R Z1038 u68 68),(R Z4784 u8 8),(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨Z1653,(R Z6072 u104 104),Z1653,Z1653⟩,⟨(R Z2588 u118 118),Z7360,(R Z2588 u118 118),(R Z2588 u118 118)⟩⟩,⟨⟨Z654,Z3637,Z654,Z654⟩,⟨(R u56 Z1210 56),Z4972,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u101 Z1940 101),(R (R Z6482 u54 54) u118 118),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u56 Z2808 56),(R (R Z7554 u54 54) u118 118),(R u56 Z2808 56),(R u56 Z2808 56)⟩⟩,⟨⟨Z755,Z3875,Z755,Z755⟩,⟨(R u27 Z1400 27),Z5199,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u44 Z2230 44),Z6900,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 Z2978 121),(R Z7771 u104 104),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩⟩,⟨⟨⟨Z88,(R u56 Z3269 56),Z88,Z88⟩,⟨Z914,(R Z4572 u36 36),Z914,Z914⟩,⟨(R u27 Z1558 27),(R Z5665 u36 36),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u44 Z2440 44),Z7119,(R u44 Z2440 44),(R u44 Z2440 44)⟩⟩,⟨⟨(R u74 Z491 74),Z3465,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨Z1106,(R Z4814 u8 8),Z1106,Z1106⟩,⟨Z1749,Z6112,Z1749,Z1749⟩,⟨Z2626,Z7399,Z2626,Z2626⟩⟩,⟨⟨Z686,Z3724,Z686,Z686⟩,⟨(R Z1249 u120 120),Z5066,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u101 Z1998 101),(R (R Z6557 u54 54) u118 118),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R Z2857 u120 120),Z7656,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨Z777,(R Z4044 u8 8),Z777,Z777⟩,⟨Z1446,Z5352,Z1446,Z1446⟩,⟨(R u37 Z2296 37),Z6941,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨Z3089,(R Z7808 u104 104),Z3089,Z3089⟩⟩⟩,⟨⟨⟨(R (R (R u4 Z166 4) u8 8) u36 36),Z3291,(R (R (R u4 Z166 4) u8 8) u36 36),(R (R (R u4 Z166 4) u8 8) u36 36)⟩,⟨(R u27 Z941 27),Z4692,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u91 Z1598 91),Z5751,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2464,(R (R Z7160 u54 54) u118 118),Z2464,Z2464⟩⟩,⟨⟨(R u27 Z518 27),Z3531,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R Z1147 u118 118),(R Z4856 u8 8),(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z1801,Z6274,Z1801,Z1801⟩,⟨(R u56 Z2654 56),(R Z7453 u104 104),(R u56 Z2654 56),(R u56 Z2654 56)⟩⟩,⟨⟨(R u74 Z709 74),Z3775,(R u74 Z709 74),(R u74 Z709 74)⟩,⟨(R Z1330 u10 10),Z5099,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u44 Z2128 44),(R (R (R Z6618 u54 54) u104 104) u118 118),(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨(R u57 Z2915 57),Z7693,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z808,Z4188,Z808,Z808⟩,⟨Z1502,Z5401,Z1502,Z1502⟩,⟨(R Z2351 u38 38),Z6988,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u121 Z3142 121),(R (R Z7846 u54 54) u118 118),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3203,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z828,Z4416,Z828,Z828⟩,⟨Z1524,Z5481,Z1524,Z1524⟩,⟨Z2379,Z7026,Z2379,Z2379⟩⟩,⟨⟨(R Z324 u8 8),Z3339,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u4 Z1008 4),(R Z4763 u8 8),(R u4 Z1008 4),(R u4 Z1008 4)⟩,⟨Z1641,Z5854,Z1641,Z1641⟩,⟨Z2557,Z7338,Z2557,Z2557⟩⟩,⟨⟨(R u74 Z603 74),Z3602,(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R u85 Z1187 85),(R Z4891 u8 8),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u101 Z1890 101),Z6384,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R Z2699 u120 120),(R (R Z7519 u54 54) u118 118),(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨Z738,Z3841,Z738,Z738⟩,⟨(R u91 Z1388 91),(R Z5151 u36 36),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2209,Z6696,Z2209,Z2209⟩,⟨(R u57 Z2950 57),(R Z7744 u104 104),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3247,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z894,Z4520,Z894,Z894⟩,⟨Z1541,Z5596,Z1541,Z1541⟩,⟨Z2427,(R (R Z7079 u54 54) u118 118),Z2427,Z2427⟩⟩,⟨⟨(R (R Z404 u68 68) u104 104),Z3385,(R (R Z404 u68 68) u104 104),(R (R Z404 u68 68) u104 104)⟩,⟨(R u85 Z1069 85),(R (R Z4789 u8 8) u36 36),(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨Z1657,Z6088,Z1657,Z1657⟩,⟨(R Z2593 u118 118),(R Z7371 u104 104),(R Z2593 u118 118),(R Z2593 u118 118)⟩⟩,⟨⟨(R Z666 u69 69),Z3644,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R Z1222 u8 8),Z5005,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u37 Z1960 37),Z6510,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u56 Z2815 56),Z7559,(R u56 Z2815 56),(R u56 Z2815 56)⟩⟩,⟨⟨Z760,Z3882,Z760,Z760⟩,⟨(R u27 Z1404 27),Z5265,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u44 Z2239 44),Z6922,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u121 Z2982 121),(R Z7775 u104 104),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R u56 Z3273 56),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z924,Z4592,Z924,Z924⟩,⟨(R u27 Z1566 27),(R Z5709 u36 36),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2444,Z7131,Z2444,Z2444⟩⟩,⟨⟨(R u74 Z498 74),Z3471,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R (R Z1117 u21 21) u54 54),(R Z4826 u8 8),(R (R Z1117 u21 21) u54 54),(R (R Z1117 u21 21) u54 54)⟩,⟨Z1760,Z6148,Z1760,Z1760⟩,⟨Z2633,(R Z7426 u104 104),Z2633,Z2633⟩⟩,⟨⟨(R Z696 u10 10),Z3742,(R Z696 u10 10),(R Z696 u10 10)⟩,⟨(R Z1253 u120 120),(R Z5078 u36 36),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z6564,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R u56 Z2866 56),(R Z7665 u104 104),(R u56 Z2866 56),(R u56 Z2866 56)⟩⟩,⟨⟨Z784,(R Z4084 u36 36),Z784,Z784⟩,⟨(R Z1469 u21 21),(R Z5375 u36 36),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u101 Z2311 101),(R Z6951 u104 104),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R Z3101 u108 108),(R (R (R Z7812 u54 54) u104 104) u118 118),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3297,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u91 Z967 91),Z4724,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1610,(R Z5761 u36 36),Z1610,Z1610⟩,⟨(R (R Z2482 u104 104) u108 108),(R (R Z7170 u54 54) u118 118),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩⟩,⟨⟨(R u91 Z541 91),Z3542,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1167,(R (R Z4860 u8 8) u36 36),Z1167,Z1167⟩,⟨Z1814,(R (R Z6283 u54 54) u118 118),Z1814,Z1814⟩,⟨Z2662,(R Z7464 u104 104),Z2662,Z2662⟩⟩,⟨⟨Z713,Z3784,Z713,Z713⟩,⟨(R u74 Z1349 74),(R Z5117 u36 36),(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨Z2148,(R Z6624 u104 104),Z2148,Z2148⟩,⟨(R u121 Z2931 121),(R (R Z7702 u54 54) u118 118),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z812,Z4252,Z812,Z812⟩,⟨Z1506,Z5431,Z1506,Z1506⟩,⟨Z2356,Z6997,Z2356,Z2356⟩,⟨Z3155,(R (R Z7852 u54 54) u118 118),Z3155,Z3155⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3208 u118 118),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u1 Z840 1),Z4448,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1528,Z5492,Z1528,Z1528⟩,⟨Z2383,(R (R Z7034 u54 54) u118 118),Z2383,Z2383⟩⟩,⟨⟨Z336,Z3353,Z336,Z336⟩,⟨Z1019,(R Z4768 u8 8),Z1019,Z1019⟩,⟨Z1645,Z6044,Z1645,Z1645⟩,⟨Z2565,Z7347,Z2565,Z2565⟩⟩,⟨⟨Z621,Z3615,Z621,Z621⟩,⟨Z1193,(R Z4903 u8 8),Z1193,Z1193⟩,⟨(R u101 Z1895 101),(R (R Z6392 u54 54) u118 118),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R (R Z2722 u21 21) u54 54),(R Z7531 u104 104),(R (R Z2722 u21 21) u54 54),(R (R Z2722 u21 21) u54 54)⟩⟩,⟨⟨Z744,Z3860,Z744,Z744⟩,⟨(R u91 Z1392 91),Z5158,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2219 u108 108),(R (R Z6705 u54 54) u118 118),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u57 Z2954 57),(R (R Z7756 u54 54) u118 118),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3259,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z904,Z4536,Z904,Z904⟩,⟨Z1546,(R Z5610 u36 36),Z1546,Z1546⟩,⟨Z2432,(R (R Z7092 u54 54) u118 118),Z2432,Z2432⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3401,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u85 Z1079 85),(R Z4796 u8 8),(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z6092 u54 54) u118 118),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2604,(R Z7375 u104 104),Z2604,Z2604⟩⟩,⟨⟨Z671,Z3661,Z671,Z671⟩,⟨Z1232,Z5021,Z1232,Z1232⟩,⟨(R u37 Z1970 37),Z6520,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2832,Z7633,Z2832,Z2832⟩⟩,⟨⟨Z768,(R Z3988 u8 8),Z768,Z768⟩,⟨(R u91 Z1423 91),Z5278,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u44 (R Z2248 u36 36) 44),Z6927,(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7791 u54 54) u118 118),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3277,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z929,Z4648,Z929,Z929⟩,⟨(R u91 Z1584 91),(R Z5714 u36 36),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u44 Z2448 44),Z7135,(R u44 Z2448 44),(R u44 Z2448 44)⟩⟩,⟨⟨(R u74 Z504 74),Z3489,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u85 Z1124 85),(R (R Z4839 u8 8) u36 36),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z1765,(R (R Z6159 u54 54) u118 118),Z1765,Z1765⟩,⟨Z2644,Z7435,Z2644,Z2644⟩⟩,⟨⟨Z701,Z3749,Z701,Z701⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5085,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u121 Z2096 121),Z6582,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u56 Z2876 56),Z7678,(R u56 Z2876 56),(R u56 Z2876 56)⟩⟩,⟨⟨(R Z798 u8 8),Z4140,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u85 Z1481 85),Z5382,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R u101 Z2320 101),Z6958,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 Z3110 57),(R Z7817 u104 104),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),Z3306,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u91 Z977 91),(R Z4744 u8 8),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1622,(R Z5772 u36 36),Z1622,Z1622⟩,⟨(R (R Z2487 u104 104) u108 108),Z7297,(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩⟩,⟨⟨(R u91 Z550 91),Z3550,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1173,(R (R Z4865 u8 8) u36 36),Z1173,Z1173⟩,⟨(R (R (R Z1866 u68 68) u104 104) u108 108),Z6328,(R (R (R Z1866 u68 68) u104 104) u108 108),(R (R (R Z1866 u68 68) u104 104) u108 108)⟩,⟨Z2677,Z7475,Z2677,Z2677⟩⟩,⟨⟨Z717,Z3792,Z717,Z717⟩,⟨Z1355,(R Z5128 u36 36),Z1355,Z1355⟩,⟨(R u74 Z2161 74),(R (R Z6662 u54 54) u118 118),(R u74 Z2161 74),(R u74 Z2161 74)⟩,⟨(R u121 Z2935 121),(R (R Z7720 u54 54) u118 118),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z816,Z4292,Z816,Z816⟩,⟨Z1510,Z5441,Z1510,Z1510⟩,⟨Z2365,Z7004,Z2365,Z2365⟩,Z3177⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3219,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z866 65),Z4472,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1532,(R Z5543 u36 36),Z1532,Z1532⟩,⟨Z2401,Z7057,Z2401,Z2401⟩⟩,⟨⟨(R Z350 u69 69),Z3372,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1030,(R Z4777 u8 8),Z1030,Z1030⟩,⟨Z1649,Z6063,Z1649,Z1649⟩,⟨Z2581,Z7356,Z2581,Z2581⟩⟩,⟨⟨Z642,Z3620,Z642,Z642⟩,⟨Z1202,(R Z4956 u36 36),Z1202,Z1202⟩,⟨(R u101 Z1901 101),(R Z6464 u104 104),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u101 (R u85 Z2745 85) 101),(R Z7542 u104 104),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨Z751,Z3866,Z751,Z751⟩,⟨(R u27 Z1396 27),Z5172,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u44 Z2224 44),Z6892,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u121 Z2974 121),(R (R Z7763 u54 54) u118 118),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3264,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z909,(R Z4556 u36 36),Z909,Z909⟩,⟨Z1551,Z5636,Z1551,Z1551⟩,⟨(R u44 Z2436 44),Z7114,(R u44 Z2436 44),(R u44 Z2436 44)⟩⟩,⟨⟨(R u65 Z447 65),Z3446,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u85 (R Z1092 u69 69) 85),(R Z4802 u8 8),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨Z1712,Z6097,Z1712,Z1712⟩,⟨Z2616,(R (R Z7389 u54 54) u118 118),Z2616,Z2616⟩⟩,⟨⟨Z679,Z3690,Z679,Z679⟩,⟨Z1239,Z5033,Z1239,Z1239⟩,⟨(R u37 Z1974 37),(R (R Z6524 u54 54) u118 118),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R Z2853 u120 120),Z7647,(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨Z773,(R Z4016 u8 8),Z773,Z773⟩,⟨(R u91 Z1427 91),Z5316,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u37 Z2284 37),Z6935,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7804 u104 104),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩⟩,⟨⟨⟨(R (R u4 Z162 4) u8 8),(R u56 Z3281 56),(R (R u4 Z162 4) u8 8),(R (R u4 Z162 4) u8 8)⟩,⟨Z933,Z4672,Z933,Z933⟩,⟨(R u91 Z1591 91),Z5732,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u44 Z2452 44),Z7144,(R u44 Z2452 44),(R u44 Z2452 44)⟩⟩,⟨⟨(R u74 Z508 74),Z3509,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨Z1132,(R Z4847 u8 8),Z1132,Z1132⟩,⟨(R Z1789 u36 36),Z6258,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u56 Z2648 56),(R Z7445 u104 104),(R u56 Z2648 56),(R u56 Z2648 56)⟩⟩,⟨⟨Z705,Z3754,Z705,Z705⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5091,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2117,(R Z6610 u104 104),Z2117,Z2117⟩,⟨(R u56 (R Z2880 u54 54) 56),(R (R Z7685 u54 54) u118 118),(R u56 (R Z2880 u54 54) 56),(R u56 (R Z2880 u54 54) 56)⟩⟩,⟨⟨(R Z803 u8 8),Z4160,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u85 Z1493 85),Z5390,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2342,(R (R Z6979 u54 54) u118 118),Z2342,Z2342⟩,⟨(R u121 Z3132 121),Z7839,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3313,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z985,(R Z4755 u8 8),Z985,Z985⟩,⟨Z1629,(R Z5780 u36 36),Z1629,Z1629⟩,⟨(R u57 Z2499 57),Z7308,(R u57 Z2499 57),(R u57 Z2499 57)⟩⟩,⟨⟨(R u91 Z558 91),Z3574,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u85 Z1177 85),(R Z4874 u8 8),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R (R (R Z1870 u68 68) u104 104) u108 108),(R (R Z6338 u54 54) u118 118),(R (R (R Z1870 u68 68) u104 104) u108 108),(R (R (R Z1870 u68 68) u104 104) u108 108)⟩,⟨Z2687,(R (R Z7486 u54 54) u118 118),Z2687,Z2687⟩⟩,⟨⟨Z727,Z3826,Z727,Z727⟩,⟨(R u91 Z1379 91),Z5139,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2170,(R (R Z6678 u54 54) u118 118),Z2170,Z2170⟩,⟨(R u121 Z2941 121),(R (R Z7731 u54 54) u118 118),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z820,Z4312,Z820,Z820⟩,⟨Z1514,Z5452,Z1514,Z1514⟩,⟨Z2369,(R Z7011 u104 104),Z2369,Z2369⟩,(R Z3182 u54 54)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40019 ok40019)

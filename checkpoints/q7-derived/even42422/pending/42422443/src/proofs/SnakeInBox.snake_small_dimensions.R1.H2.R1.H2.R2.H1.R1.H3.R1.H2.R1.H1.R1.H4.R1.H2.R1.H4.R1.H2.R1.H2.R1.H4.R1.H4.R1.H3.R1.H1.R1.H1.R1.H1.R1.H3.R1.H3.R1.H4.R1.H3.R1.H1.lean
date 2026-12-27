import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3_R1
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
private def s20212 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 136352865214584) (lf 57349) (lf 57349)) (node (lf 131404458745999) (lf 114360215797796) (lf 131404458745999) (lf 131404458745999)) (lf 139103053717661) (lf 2105473)) (node (node (lf 7527046286980775231620) (lf 6862999529118679597084) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 33539064438813) (lf 8707854109065387671632) (lf 33539064438813) (lf 33539064438813)) (lf 128108474425509) (lf 3424567)) (node (node (lf 51131384569883) (lf 9150593984532266614870) (lf 51131384569883) (lf 51131384569883)) (lf 21743960068) (lf 1135037413930598572) (lf 3441021)) (node (node (lf 99517145063587) (lf 8560136003903971360780) (lf 99517145063587) (lf 99517145063587)) (lf 15101206733) (lf 136905641238713) (lf 1026913083346157608))) (node (node (node (lf 1335443) (lf 1026938372113596502) (lf 1335443) (lf 1335443)) (node (lf 516135) (lf 122058407919676) (lf 516135) (lf 516135)) (lf 123710025162911) (lf 8658034785)) (node (node (lf 1269907) (lf 9150593952646429409308) (lf 1269907) (lf 1269907)) (lf 139100906021037) (lf 131407143526599) (lf 3162439)) (node (node (lf 14832345229) (lf 114358336749576) (lf 14832345229) (lf 14832345229)) (lf 114362699792520) (lf 7449976937) (lf 963877532842246168)) (node (node (lf 8412490009117514285188) (lf 84671925010446) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 16443482325) (lf 17114816699) (lf 1116987274916986924))) (node (node (node (lf 1006706695) (lf 1117018065000661092) (lf 1006706695) (lf 1006706695)) (node (lf 8120705081) (lf 122058407919676) (lf 8120705081) (lf 8120705081)) (lf 6510338129) (lf 9482770506747171569856)) (node (node (lf 954862087519223940) (lf 9150593959243499175976) (lf 954862087519223940) (lf 954862087519223940)) (lf 8523358271) (lf 128108608659657) (lf 3277149)) (node (node (lf 14966579343) (lf 8781289767206029213708) (lf 14966579343) (lf 14966579343)) (lf 1794243) (lf 1666398940121808978) (lf 954848892238331932)) (node (node (lf 22542605918217) (lf 8707863079980758712334) (lf 22542605918217) (lf 22542605918217)) (lf 6510272537) (lf 139105067180253) (lf 963877535123947578))) (node (node (node (lf 11342651529) (lf 1008916277895102488) (lf 11342651529) (lf 11342651529)) (node (lf 1414197357364871227) (lf 127558247841886) (lf 1414197357364871227) (lf 1414197357364871227)) (lf 17248821469) (lf 3162383)) (node (node (lf 10268893321) (lf 8265006138411358617658) (lf 10268893321) (lf 10268893321)) (lf 1581121) (lf 16040943843) (lf 3457393)) (node (node (lf 1843353) (lf 120955675049996) (lf 1843353) (lf 1843353)) (lf 7449731143) (lf 7852564533) (lf 1008893187278503966)) (node (node (lf 1044936279962452104) (lf 8191291202118238208026) (lf 1044936279962452104) (lf 1044936279962452104)) (lf 14967070875) (lf 9335178535360133824700) (lf 1026927930309902400)))) (node (node (node (node (lf 1106053) (lf 1008922874092453972) (lf 1106053) (lf 1106053)) (node (lf 1387141674337476644) (lf 130852890460196) (lf 1387141674337476644) (lf 1387141674337476644)) (lf 9298167940976811278492) (lf 70927023841345)) (node (node (lf 11745353871) (lf 9297969746852769595420) (lf 11745353871) (lf 11745353871)) (node (lf 35738221977629) (lf 9445732879214366670928) (lf 35738221977629) (lf 35738221977629)) (lf 134706081079461) (lf 3350935)) (node (node (lf 14832345243) (lf 9372081032898448162936) (lf 14832345243) (lf 14832345243)) (lf 1468229558850871302) (lf 1135037413527748780) (lf 3408255)) (node (node (lf 125906229436579) (lf 8560226075896518934540) (lf 125906229436579) (lf 125906229436579)) (lf 14430150867) (lf 140754200461496) (lf 1116999921246863400))) (node (node (node (lf 1089541) (lf 1135024766928781398) (lf 1089541) (lf 1089541)) (node (lf 1515671) (lf 114362497499206) (lf 1515671) (lf 1515671)) (lf 122610245099679) (lf 141304359002361)) (node (node (lf 12147957907) (lf 9298275991627431346204) (lf 12147957907) (lf 12147957907)) (lf 139101174472861) (lf 1044962122311188646) (lf 3342663)) (node (node (lf 52228882915343) (lf 129751499767816) (lf 52228882915343) (lf 52228882915343)) (lf 745551) (lf 7449944145) (lf 1026927927625547800)) (node (node (lf 1368103) (lf 114358739402766) (lf 1368103) (lf 1368103)) (lf 122609976631495) (lf 2072701) (lf 878304193998700596))) (node (node (node (lf 11208302727) (lf 1144039662764933220) (lf 11208302727) (lf 11208302727)) (node (lf 12953526453) (lf 127556637229126) (lf 12953526453) (lf 12953526453)) (lf 8657838173) (lf 3162371)) (node (node (lf 5838725143) (lf 6862999537914772619308) (lf 5838725143) (lf 5838725143)) (lf 8523341871) (lf 136904835899561) (lf 3277151)) (node (node (lf 122606218043535) (lf 8191048000041778364428) (lf 122606218043535) (lf 122606218043535)) (lf 1925259) (lf 2056403) (lf 1035935127148740636)) (node (node (lf 10920940896786378440712) (lf 1261594) (lf 10920940896786378440712) (lf 10920940896786378440712)) (lf 8120868889) (lf 141304224719069) (lf 1035935129162006586))) (node (node (node (lf 1138699) (lf 9150539907251877609496) (lf 1138699) (lf 1138699)) (node (lf 137451705696443) (lf 130857453863016) (lf 137451705696443) (lf 137451705696443)) (lf 7181492323) (lf 3391763)) (node (node (lf 12416393353) (lf 9298167925027583557696) (lf 12416393353) (lf 12416393353)) (lf 1441222253865320504) (lf 68726792478765) (lf 3424627)) (node (node (lf 1335331) (lf 130851279847436) (lf 1335331) (lf 1335331)) (lf 7449731087) (lf 16712114389) (lf 1144001176099864606)) (node (node (lf 59927477723149) (lf 9445723842328297963546) (lf 59927477723149) (lf 59927477723149)) (lf 1810525) (lf 14093889002893577404478) (lf 1135012668542779456)))) (node (node (node (node (lf 1597573) (lf 1035944475614822484) (lf 1597573) (lf 1597573)) (node (lf 103916265447589) (lf 1704016) (lf 103916265447589) (lf 103916265447589)) (lf 53332690001951) (lf 8658083937)) (node (node (lf 1712271) (lf 9297996768450533867548) (lf 1712271) (lf 1712271)) (node (lf 68723839311901) (lf 9445777922907221852254) (lf 68723839311901) (lf 68723839311901)) (lf 1892455) (lf 3522881)) (node (node (lf 121508719730843) (lf 78074452492296) (lf 121508719730843) (lf 121508719730843)) (lf 127008023044231) (lf 7449927727) (lf 702645114081869848)) (node (node (lf 125906229469349) (lf 8781641047976964751372) (lf 125906229469349) (lf 125906229469349)) (lf 14698569875) (lf 8523849851) (lf 878300894926897196))) (node (node (node (lf 2483134469) (lf 1035951068926492768) (lf 2483134469) (lf 2483134469)) (node (lf 104465954029718) (lf 122059750096976) (lf 104465954029718) (lf 104465954029718)) (lf 9371954918371161194654) (lf 141304358969537)) (node (node (lf 14295474329) (lf 1117002670025932840) (lf 14295474329) (lf 14295474329)) (lf 139100905906333) (lf 57731273498665) (lf 3260747)) (node (node (lf 10551960982613777399830) (lf 120955406614536) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 1679555) (lf 8657903697) (lf 1116999920173121560)) (node (node (lf 11745435815) (lf 108861181181966) (lf 11745435815) (lf 11745435815)) (lf 122060220809366) (lf 114852675792889672658419804) (lf 1026927929504596020))) (node (node (node (lf 13355901063) (lf 1135043454868357240) (lf 13355901063) (lf 13355901063)) (node (lf 12953526441) (lf 120960238452816) (lf 12953526441) (lf 12953526441)) (lf 123710025212113) (lf 3178761)) (node (node (lf 14429642899) (lf 9297996777246626889772) (lf 14429642899) (lf 14429642899)) (lf 12953575583) (lf 1117020816129425576) (lf 3457381)) (node (node (lf 1302681) (lf 90169349013516) (lf 1302681) (lf 1302681)) (lf 15906611405) (lf 8389599349) (lf 1144021518205829148)) (node (node (lf 101716168319113) (lf 108861986488346) (lf 101716168319113) (lf 101716168319113)) (lf 6241869851) (lf 141304224522429) (lf 1135014320964337722))) (node (node (node (lf 1155211) (lf 900812294920142876) (lf 1155211) (lf 1155211)) (node (lf 1548349) (lf 8191345269503022563398) (lf 1548349) (lf 1548349)) (lf 15504007331) (lf 3375401)) (node (node (lf 85232590831888008332066826) (lf 9372081002112122585152) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 12953559225) (lf 68726792429613) (lf 3424633)) (node (node (lf 1351717) (lf 114358605185036) (lf 1351717) (lf 1351717)) (lf 14966972615) (lf 16980549813) (lf 878304193193394216)) (node (node (lf 130304812884109) (lf 108862657576996) (lf 130304812884109) (lf 130304812884109)) (lf 68725718556701) (lf 141304358887647) (lf 116561655914580)))) (node (node (node (node (lf 1597575) (lf 1135023667417153620) (lf 1597575) (lf 1597575)) (node (lf 16443220149) (lf 1933420) (lf 16443220149) (lf 16443220149)) (lf 105784551419033653416149022) (lf 70926889590849)) (node (node (lf 1712265) (lf 9298023790048298139676) (lf 1712265) (lf 1712265)) (lf 106115557187757) (lf 128108608643271) (lf 3227973)) (node (node (lf 12684861581) (lf 90169080578056) (lf 12684861581) (lf 12684861581)) (lf 8486466157489704943750) (lf 1144045712696983758) (lf 109961364463640)) (node (node (lf 125905692565637) (lf 8781650055176219508748) (lf 125905692565637) (lf 125905692565637)) (lf 6241820755) (lf 16980599019) (lf 1008900883859898412))) (node (node (node (lf 11074084997) (lf 1135030264486920288) (lf 11074084997) (lf 11074084997)) (node (lf 3825639449) (lf 127558113624156) (lf 3825639449) (lf 3825639449)) (lf 1843297) (lf 141304224555201)) (node (node (lf 810733705035399300) (lf 8265096200508301541416) (lf 810733705035399300) (lf 810733705035399300)) (lf 9298023808194401632412) (lf 7047258153) (lf 3260753)) (node (node (lf 14966579355) (lf 8560289124092278980616) (lf 14966579355) (lf 14966579355)) (lf 1695939) (lf 1657395038999347280) (lf 878294296783290396)) (node (node (lf 11745419399) (lf 129751902421006) (lf 11745419399) (lf 11745419399)) (lf 6510272597) (lf 114852675792886373586534460) (lf 864793392365174842))) (node (node (node (lf 1188963496369373188) (lf 1144052853146370172) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 16711622825) (lf 122060555403356) (lf 16711622825) (lf 16711622825)) (lf 15101321425) (lf 3178765)) (node (node (lf 7895918115861830975622) (lf 9297996781644673400884) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 17114325179) (lf 7449976939) (lf 3244397)) (node (node (lf 1581213) (lf 1146892) (lf 1581213) (lf 1581213)) (lf 6376005711) (lf 8389566565) (lf 783713205909569566)) (node (node (lf 828755251310133384) (lf 127553684439066) (lf 828755251310133384) (lf 828755251310133384)) (lf 16846135515) (lf 139104127525053) (lf 963877535526600768))) (node (node (node (lf 1206980094170578948) (lf 6641602571436743295004) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 68723839311931) (lf 8781650087062056714310) (lf 68723839311931) (lf 68723839311931)) (lf 7047258149) (lf 3391797)) (node (node (lf 8043618172539877081226) (lf 1117018065336205412) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 1630403) (lf 139104127590573) (lf 3187075)) (node (node (lf 55528894308389) (lf 129751768203276) (lf 55528894308389) (lf 55528894308389)) (lf 14966972559) (lf 9298276040562678857908) (lf 954855489308098600)) (node (node (lf 129754989961356) (lf 127554355527716) (lf 129754989961356) (lf 129754989961356)) (lf 12839492372788973043740) (lf 140204578824383) (lf 125357748478052))))) (node (node (node (node (node (lf 155655) (lf 138551888470140) (lf 155655) (lf 155655)) (node (lf 104465350049934) (lf 120957285662756) (lf 104465350049934) (lf 104465350049934)) (lf 9298167940976811344076) (lf 70927023841401)) (node (node (lf 1171471) (lf 7084360458003596869660) (lf 1171471) (lf 1171471)) (node (lf 68723570860077) (lf 9445723872015111913552) (lf 68723570860077) (lf 68723570860077)) (lf 130307497681061) (lf 3522871)) (node (node (lf 51131384569869) (lf 9298276029010826690656) (lf 51131384569869) (lf 51131384569869)) (lf 21744091140) (lf 1067481769849749676) (lf 3539325)) (node (node (lf 125905424130211) (lf 8117459182130410602508) (lf 125905424130211) (lf 125905424130211)) (lf 15101206729) (lf 141303956185273) (lf 1026927928699289640))) (node (node (node (lf 1597587) (lf 1026938375871692886) (lf 1597587) (lf 1597587)) (node (lf 1396149973103722518) (lf 127555966140476) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 140202833862863) (lf 8658034753)) (node (node (lf 1728659) (lf 9298167905236374257692) (lf 1728659) (lf 1728659)) (lf 106115557138605) (lf 131407143297191) (lf 3211591)) (node (node (lf 14832607389) (lf 120955406614536) (lf 14832607389) (lf 14832607389)) (lf 127556839325832) (lf 8657952877) (lf 1008889888743620632)) (node (node (lf 8412526037914533249156) (lf 90169483231246) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 134155184283858) (lf 16846250171) (lf 109964250431534))) (node (node (node (lf 4764803079) (lf 1135032459752079460) (lf 4764803079) (lf 4764803079)) (node (lf 3825541145) (lf 129754989428796) (lf 3825541145) (lf 3825541145)) (lf 8657838175) (lf 1157564759124213952)) (node (node (lf 954862087519273092) (lf 8486529186987256873000) (lf 954862087519273092) (lf 954862087519273092)) (lf 4228341807) (lf 136904835915977) (lf 3342685)) (node (node (lf 14966841503) (lf 84671790792716) (lf 14966841503) (lf 14966841503)) (lf 1925315) (lf 2056437) (lf 963856091493089308)) (node (node (lf 31338833158153) (lf 8781650056275731136526) (lf 31338833158153) (lf 31338833158153)) (lf 8120885273) (lf 139105067180221) (lf 1008908580441292858))) (node (node (node (lf 13490135177) (lf 1117002668952191000) (lf 13490135177) (lf 13490135177)) (node (lf 11585104751533025091610) (lf 129757271130206) (lf 11585104751533025091610) (lf 11585104751533025091610)) (lf 17248821457) (lf 3211535)) (node (node (lf 1253513) (lf 9298023806540972556346) (lf 1253513) (lf 1253513)) (lf 11806492703664705601592) (lf 16846282987) (lf 3482023)) (node (node (lf 15101075609) (lf 122055186694156) (lf 15101075609) (lf 15101075609)) (lf 5302181903) (lf 7852433461) (lf 1026907585788018718)) (node (node (lf 1417261) (lf 8191345245313766752282) (lf 1417261) (lf 1417261)) (lf 14698569883) (lf 9445872510601273245884) (lf 1035935129564659776)))) (node (node (node (node (lf 1138821) (lf 1008922877850550356) (lf 1138821) (lf 1138821)) (node (lf 11363716799950966136868) (lf 140748495257636) (lf 11363716799950966136868) (lf 11363716799950966136868)) (lf 9298154428528259072156) (lf 8658083961)) (node (node (lf 7600842271574514024582) (lf 7084387479601361141788) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 68723839311925) (lf 8560289170271767347292) (lf 68723839311925) (lf 68723839311925)) (lf 1099008067021611234) (lf 3375425)) (node (node (lf 10537361549) (lf 76974940848136) (lf 10537361549) (lf 10537361549)) (lf 12027736550504854511622) (lf 1957999) (lf 3441023)) (node (node (lf 99517413531813) (lf 8191345237617185357836) (lf 99517413531813) (lf 99517413531813)) (lf 14698586323) (lf 136905574121656) (lf 1135014319756378152))) (node (node (node (lf 872488965) (lf 1144031966183538774) (lf 872488965) (lf 872488965)) (node (lf 1564839) (lf 120959567364166) (lf 1564839) (lf 1564839)) (lf 140202699579551) (lf 141304359002337)) (node (node (lf 12147990675) (lf 900822191330246696) (lf 12147990675) (lf 12147990675)) (lf 103915996946589) (lf 1071983720075411622) (lf 3162443)) (node (node (lf 52231030431771) (lf 130851011411976) (lf 52231030431771) (lf 52231030431771)) (lf 876635) (lf 8657952849) (lf 1035911486507892760)) (node (node (lf 3154452519) (lf 127552879132686) (lf 3154452519) (lf 3154452519)) (lf 118211661586583) (lf 70926889492573) (lf 878307492533633076))) (node (node (node (lf 13355786375) (lf 1117019164512288870) (lf 13355786375) (lf 13355786375)) (node (lf 12416622761) (lf 129755660517446) (lf 12416622761) (lf 12416622761)) (lf 70925010313297) (lf 3195139)) (node (node (lf 10671562903) (lf 7084360466799689891884) (lf 10671562903) (lf 10671562903)) (lf 8523341855) (lf 128108474212521) (lf 3318163)) (node (node (lf 122608365592719) (lf 8559982881516640485388) (lf 122608365592719) (lf 122608365592719)) (lf 8634058124478226382986) (lf 1859795) (lf 1116978478823964700)) (node (node (lf 92919941079177) (lf 114359544709146) (lf 92919941079177) (lf 92919941079177)) (lf 8120967193) (lf 141304224719037) (lf 1116994971498381370))) (node (node (node (lf 106507) (lf 8265105198911463276568) (lf 106507) (lf 106507)) (node (lf 1126004373065261210) (lf 130857722298476) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 15504023779) (lf 3162395)) (node (node (lf 1269787) (lf 9371954901322555981888) (lf 1269787) (lf 1269787)) (lf 1441222253865304120) (lf 8389501029) (lf 3252619)) (node (node (lf 11208532131) (lf 140746884644876) (lf 11208532131) (lf 11208532131)) (lf 14027448519) (lf 16712114357) (lf 1144021518340046878)) (node (node (lf 103915460010125) (lf 8560289133987883630618) (lf 103915460010125) (lf 103915460010125)) (lf 68725987057749) (lf 14093889002893577273406) (lf 1135014321366990912)))) (node (node (node (node (lf 1138823) (lf 1117009265149542484) (lf 1138823) (lf 1138823)) (node (lf 12685090997) (lf 1802332) (lf 12685090997) (lf 12685090997)) (lf 69825498701855) (lf 8658083905)) (node (node (lf 1155209) (lf 900825489059872796) (lf 1155209) (lf 1155209)) (node (lf 33538661785629) (lf 8781713150650979549278) (lf 33538661785629) (lf 33538661785629)) (lf 61029942616135) (lf 3547567)) (node (node (lf 1286285) (lf 8707502788712033533960) (lf 1286285) (lf 1286285)) (lf 8486466157489772093634) (lf 8523735087) (lf 878294296514854936)) (node (node (lf 125905424130181) (lf 9445723834631716569100) (lf 125905424130181) (lf 125905424130181)) (lf 8043744303020015894674) (lf 8389615675) (lf 878304193461829676))) (node (node (node (lf 106501) (lf 1117015862219309152) (lf 106501) (lf 106501)) (node (lf 1515577) (lf 127557308317776) (lf 1515577) (lf 1515577)) (lf 9371954918371161129118) (lf 141304358772929)) (node (node (lf 12147957893) (lf 1135017068535447592) (lf 12147957893) (lf 12147957893)) (lf 7084401006900703232156) (lf 8121032807) (lf 3178833)) (node (node (lf 10671579287) (lf 122054918258696) (lf 10671579287) (lf 10671579287)) (lf 1794253) (lf 13577380159482921549904) (lf 1135014318682636312)) (node (node (lf 15503532199) (lf 120955809267726) (lf 15503532199) (lf 15503532199)) (lf 118211594469526) (lf 114852675792889672658419772) (lf 1116991672963498036))) (node (node (node (lf 13356032135) (lf 1135043458626453624) (lf 13356032135) (lf 13356032135)) (node (lf 12953526425) (lf 122059750096976) (lf 12953526425) (lf 12953526425)) (lf 141302345490653) (lf 3211529)) (node (node (lf 10671546503) (lf 9298023798844391161900) (lf 10671546503) (lf 10671546503)) (lf 17114341567) (lf 1049465172316979368) (lf 3359079)) (node (node (lf 1581215) (lf 6936714439023520940044) (lf 1581215) (lf 1581215)) (lf 14832738445) (lf 8121131109) (lf 756691608145297438)) (node (node (lf 128105521160357) (lf 114359544709146) (lf 128105521160357) (lf 128105521160357)) (lf 6376087579) (lf 139104664527069) (lf 1144021520219095098))) (node (node (node (lf 1171595) (lf 8412471988117571960860) (lf 1171595) (lf 1171595)) (node (lf 35738222026805) (lf 8707854103567829532742) (lf 35738222026805) (lf 35738222026805)) (lf 8634112179769926238370) (lf 3408169)) (node (node (lf 6862900449933387776138) (lf 1008922878186094676) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 17248559293) (lf 13429788191944845590572) (lf 3449251)) (node (node (lf 55528088969251) (lf 120955675049996) (lf 55528088969251) (lf 55528088969251)) (lf 16040714439) (lf 16443547861) (lf 878307491728326696)) (node (node (lf 103365704188044) (lf 114360215797796) (lf 103365704188044) (lf 103365704188044)) (lf 12839492374438441861204) (lf 141304358887615) (lf 117661167083606)))) (node (node (node (node (lf 1204363) (lf 1144030866671910996) (lf 1204363) (lf 1204363)) (node (lf 16443154597) (lf 1949806) (lf 16443154597) (lf 16443154597)) (lf 105785658228184424664121374) (lf 8658067553)) (node (node (lf 114358739894408) (lf 954873082634993692) (lf 114358739894408) (lf 114358739894408)) (lf 103916399665325) (lf 131407277777095) (lf 3260741)) (node (node (lf 14832345229) (lf 1114120) (lf 14832345229) (lf 14832345229)) (lf 128107132035271) (lf 1076488969238724782) (lf 109964250251288)) (node (node (lf 125906229436549) (lf 9445732841830971326476) (lf 125906229436549) (lf 125906229436549)) (lf 761941) (lf 16980599003) (lf 1008913530458210348))) (node (node (node (lf 1155205) (lf 1144037463741677664) (lf 1155205) (lf 1155205)) (node (lf 8120639541) (lf 129757136912476) (lf 8120639541) (lf 8120639541)) (lf 6510338141) (lf 141303956119745)) (node (node (lf 954848893111255172) (lf 9150539916047970631720) (lf 954848893111255172) (lf 954848893111255172)) (lf 9298023808193998979228) (lf 66527500738601) (lf 3342673)) (node (node (lf 10671546511) (lf 78074720927756) (lf 10671546511) (lf 10671546511)) (lf 1794255) (lf 1657395038865129552) (lf 878304192388087836)) (node (node (lf 15503581351) (lf 130851414065166) (lf 15503581351) (lf 15503581351)) (lf 8120885333) (lf 141304224768237) (lf 878307492936286266))) (node (node (node (lf 1188972292462395396) (lf 1144052856904466556) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 16711622809) (lf 127558113624156) (lf 16711622809) (lf 16711622809)) (lf 17248821471) (lf 3195149)) (node (node (lf 1253401) (lf 8265006135112823734324) (lf 1253401) (lf 1253401)) (lf 12819226783) (lf 16040960235) (lf 3285391)) (node (node (lf 1843357) (lf 103363488743436) (lf 1843357) (lf 1843357)) (lf 7449747535) (lf 8389566549) (lf 810734803673841694)) (node (node (lf 1044936279962468516) (lf 129752707727386) (lf 1044936279962468516) (lf 1044936279962468516)) (lf 14832853147) (lf 9445872513900345131196) (lf 1008911878976176192))) (node (node (node (lf 1206988890263601156) (lf 6862963500321660567580) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 33539064504365) (lf 8781695123058330501190) (lf 33539064504365) (lf 33539064504365)) (lf 7315693605) (lf 3424565)) (node (node (lf 1286173) (lf 8265105231896812109908) (lf 1286173) (lf 1286173)) (lf 1728707) (lf 130307497500845) (lf 3219847)) (node (node (lf 55528894341157) (lf 130851279847436) (lf 55528894341157) (lf 55528894341157)) (lf 16040714383) (lf 2039929) (lf 954870334661230632)) (node (node (lf 1062952877763625100) (lf 130852890460196) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 139103322218709) (lf 140203773386943) (lf 125357748936804))))) (node (node (node (node (node (lf 286727) (lf 139651400097918) (lf 286727) (lf 286727)) (node (lf 130853629116558) (lf 122056797306916) (lf 130853629116558) (lf 130853629116558)) (lf 8265136760400524181660) (lf 8658083965)) (node (node (lf 9961593097067773902854) (lf 900818891990007836) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 68723570860061) (lf 8707863116264642429008) (lf 68723570860061) (lf 68723570860061)) (lf 134706081112293) (lf 3359035)) (node (node (lf 1286299) (lf 9372063005305799114848) (lf 1286299) (lf 1286299)) (lf 1630279) (lf 1135037413930401964) (lf 3359103)) (node (node (lf 99517413499043) (lf 9445624755439914237964) (lf 99517413499043) (lf 99517413499043)) (lf 1008921229322191048) (lf 140754200461544) (lf 1035935127954047016))) (node (node (node (lf 1597603) (lf 1035945575126450262) (lf 1597603) (lf 1597603)) (node (lf 1564857) (lf 129754989428796) (lf 1564857) (lf 1564857)) (lf 140202833862815) (lf 70926620958785)) (node (node (lf 10403111059) (lf 9150611967044938924060) (lf 10403111059) (lf 10403111059)) (lf 139101174472885) (lf 1071984270166999238) (lf 3227975)) (node (node (lf 1302559) (lf 122054918258696) (lf 1302559) (lf 1302559)) (lf 1044949476249747592) (lf 7449976913) (lf 1008913529116033048)) (node (node (lf 8412526040113556504708) (lf 90169483231246) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1761367) (lf 16846119099) (lf 1008901983371526190))) (node (node (node (lf 4764852231) (lf 1135032463510175844) (lf 4764852231) (lf 4764852231)) (node (lf 8120639529) (lf 120959567364166) (lf 8120639529) (lf 8120639529)) (lf 70925010329681) (lf 1157564758855778496)) (node (node (lf 2080579607) (lf 9150611973642008690728) (lf 2080579607) (lf 2080579607)) (lf 8523341883) (lf 136904835915945) (lf 3162463)) (node (node (lf 105014032031887) (lf 7674539165976971395084) (lf 105014032031887) (lf 105014032031887)) (lf 1925339) (lf 2007251) (lf 1008892087766876188)) (node (node (lf 57727112224777) (lf 8781713106670514438158) (lf 57727112224777) (lf 57727112224777)) (lf 8120967253) (lf 139105067049149) (lf 1026922978950807610))) (node (node (node (lf 13490266249) (lf 7896161310237346398232) (lf 13490266249) (lf 13490266249)) (node (lf 105016045559963) (lf 130856782774366) (lf 105016045559963) (lf 105016045559963)) (lf 1153045214564942032) (lf 3244303)) (node (node (lf 1515673) (lf 9298167921729048674362) (lf 1515673) (lf 1515673)) (lf 11806492703664705601592) (lf 1941613) (lf 3539313)) (node (node (lf 1843393) (lf 127552744914956) (lf 1843393) (lf 1843393)) (lf 7449862223) (lf 16980582645) (lf 1116979578335592478)) (node (node (lf 33538124849165) (lf 8560280126788628873242) (lf 33538124849165) (lf 33538124849165)) (lf 16846119067) (lf 2089087) (lf 1116998270033264704)))) (node (node (node (node (lf 1204357) (lf 1026937272601968724) (lf 1204357) (lf 1204357)) (node (lf 1387172460931514421) (lf 1540156) (lf 1387172460931514421) (lf 1387172460931514421)) (lf 9298167940976408625308) (lf 70927023808609)) (node (node (lf 1171597) (lf 900822190524940316) (lf 1171597) (lf 1171597)) (node (lf 35738221912093) (lf 8707863122861712195676) (lf 35738221912093) (lf 35738221912093)) (lf 1099005867797004452) (lf 3408193)) (node (node (lf 12684861595) (lf 76974940848136) (lf 12684861595) (lf 12684861595)) (lf 127008023060679) (lf 7449960495) (lf 3473791)) (node (node (lf 95119098552453) (lf 8560280119092047478796) (lf 95119098552453) (lf 95119098552453)) (lf 14698602707) (lf 140754200363192) (lf 1144021519011135528))) (node (node (node (lf 2483101701) (lf 1026943869671735392) (lf 2483101701) (lf 2483101701)) (node (lf 1564823) (lf 129755660517446) (lf 1564823) (lf 1564823)) (lf 9371954918371161194702) (lf 141304359002305)) (node (node (lf 14295670931) (lf 1008916278968844328) (lf 14295670931) (lf 14295670931)) (lf 139100905971885) (lf 1908841) (lf 3195211)) (node (node (lf 52228882882575) (lf 140746616209416) (lf 52228882882575) (lf 52228882882575)) (lf 1486246157188972554) (lf 7315726417) (lf 1035935126880305176)) (node (node (lf 6912548903) (lf 129751902421006) (lf 6912548903) (lf 6912548903)) (lf 122609976533143) (lf 70926889361469) (lf 109964250480692))) (node (node (node (lf 11208351879) (lf 1135033563021803622) (lf 11208351879) (lf 11208351879)) (node (lf 12416622745) (lf 130855172161606) (lf 12416622745) (lf 12416622745)) (lf 8657838161) (lf 3252619)) (node (node (lf 14429659287) (lf 9297969755648862617644) (lf 14429659287) (lf 14429659287)) (lf 12953575611) (lf 136904835670185) (lf 3539297)) (node (node (lf 8191210140077751713934) (lf 9445426597056309575692) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 14832771277) (lf 137455329886418) (lf 1134992877333479452)) (node (node (lf 128104447402149) (lf 120956614574106) (lf 128104447402149) (lf 128104447402149)) (lf 1794139) (lf 141304224653533) (lf 1116999922454822970))) (node (node (node (lf 122891) (lf 9150548914451132366872) (lf 122891) (lf 122891)) (node (lf 137451571470490) (lf 8191291226307494019142) (lf 137451571470490) (lf 137451571470490)) (lf 15772459235) (lf 3440927)) (node (node (lf 17044376608787) (lf 9298276011418640646208) (lf 17044376608787) (lf 17044376608787)) (lf 12953575613) (lf 7315693613) (lf 3375481)) (node (node (lf 15235063971) (lf 103363488743436) (lf 15235063971) (lf 15235063971)) (lf 14966989007) (lf 16980549861) (lf 878296496611885096)) (node (node (lf 130304812884133) (lf 1343524) (lf 130304812884133) (lf 130304812884133)) (lf 53332555767837) (lf 141304358985967) (lf 1144019867797536832)))) (node (node (node (node (lf 1204359) (lf 1117009268907638868) (lf 1204359) (lf 1204359)) (node (lf 12416622757) (lf 1818718) (lf 12416622757) (lf 12416622757)) (lf 69825364418591) (lf 8658067577)) (node (node (lf 14026907785) (lf 8265006121918684200988) (lf 14026907785) (lf 14026907785)) (node (lf 68723570810925) (lf 8781713156148537688168) (lf 68723570810925) (lf 68723570810925)) (lf 13208364209916567371814) (lf 3178821)) (node (node (lf 1548445) (lf 84671522357256) (lf 1548445) (lf 1548445)) (lf 7896134315035445444742) (lf 69826438291503) (lf 774702708119928856)) (node (node (lf 99517413499013) (lf 8560289126291302236172) (lf 99517413499013) (lf 99517413499013)) (lf 1744981) (lf 8523833403) (lf 878307491996762156))) (node (node (node (lf 303109) (lf 1117015865977405536) (lf 303109) (lf 303109)) (node (lf 4362543157) (lf 140751448047696) (lf 4362543157) (lf 4362543157)) (lf 9371954918370892693662) (lf 141304224751841)) (node (node (lf 14295670937) (lf 1144024267790204968) (lf 14295670937) (lf 14295670937)) (lf 9298023808194401697964) (lf 7047274537) (lf 3211601)) (node (node (lf 10671579279) (lf 127552476479496) (lf 10671579279) (lf 10671579279)) (lf 1925325) (lf 1657395038999380072) (lf 1144021517937393688)) (node (node (lf 11745419427) (lf 122055320911886) (lf 11745419427) (lf 11745419427)) (lf 122060220711062) (lf 114852675792889672658288700) (lf 1135014320561684532))) (node (node (node (lf 7305658333200028598407) (lf 1144050654123114616) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 16711688377) (lf 127557308317776) (lf 16711688377) (lf 16711688377)) (lf 15101321437) (lf 3227913)) (node (node (lf 14429708439) (lf 7084387492795500675124) (lf 14429708439) (lf 14429708439)) (lf 12819325103) (lf 1117020815994978472) (lf 3408231)) (node (node (lf 1843359) (lf 7305649320498383061004) (lf 1843359) (lf 1843359)) (lf 15906480269) (lf 8121131093) (lf 878294296917508126)) (node (node (lf 128104447385737) (lf 120956614574106) (lf 128104447385737) (lf 128104447385737)) (lf 14967087323) (lf 139104664527037) (lf 109964250579008))) (node (node (node (lf 1269899) (lf 8486258964412544385052) (lf 1269899) (lf 1269899)) (node (lf 35738222026797) (lf 9445723866517553774662) (lf 35738222026797) (lf 35738222026797)) (lf 1876069) (lf 3424553)) (node (node (lf 8043492070650799079562) (lf 1117015866312949856) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 17248559289) (lf 139104127639781) (lf 3473785)) (node (node (lf 29140078370853) (lf 122055186694156) (lf 29140078370853) (lf 29140078370853)) (lf 13893165199) (lf 16443547829) (lf 109962438205480)) (node (node (lf 129754989961380) (lf 120957285662756) (lf 129754989961380) (lf 129754989961380)) (lf 12839366271999406669852) (lf 141304358756543) (lf 117661167542358)))) (node (node (node (node (lf 1335435) (lf 1008923973604081750) (lf 1335435) (lf 1335435)) (node (lf 1098981675520925860) (lf 2097280) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 140202833862875) (lf 8658067521)) (node (node (lf 1234031379621265427) (lf 1117002669220626460) (lf 1234031379621265427) (lf 1234031379621265427)) (lf 103916399665309) (lf 131407277777063) (lf 3293509)) (node (node (lf 14832607389) (lf 103363220307976) (lf 14832607389) (lf 14832607389)) (lf 128106595147913) (lf 1144045712696787118) (lf 954846693215076376)) (node (node (lf 6641602578041397330052) (lf 9445777877827245113356) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 958549) (lf 16980598971) (lf 1026915282369413164))) (node (node (node (lf 11074117765) (lf 1035953271707844708) (lf 11074117765) (lf 11074117765)) (node (lf 4362543145) (lf 140753058660456) (lf 4362543145) (lf 4362543145)) (lf 53332690051153) (lf 1157564759124410592)) (node (node (lf 954862087519273106) (lf 8265105207707556298792) (lf 954862087519273106) (lf 954862087519273106)) (lf 4362592315) (lf 8121032745) (lf 3195229)) (node (node (lf 14966579351) (lf 78074720927756) (lf 14966579351) (lf 14966579351)) (lf 1925327) (lf 1007733) (lf 109961632899100)) (node (node (lf 8486285992611741450374) (lf 8707800029585975410702) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 5839167513) (lf 141304224768221) (lf 109964250529850))) (node (node (node (lf 1188972293469052934) (lf 900805697581842456) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 9150449853405299277976) (lf 129757136912476) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 141302345474257) (lf 3244301)) (node (node (lf 1253527) (lf 9298023803242437673012) (lf 1253527) (lf 1253527)) (lf 17114325167) (lf 15906726115) (lf 3408241)) (node (node (lf 15101075613) (lf 108861046964236) (lf 15101075613) (lf 15101075613)) (lf 5436465167) (lf 8389566517) (lf 837756401438113822)) (node (node (lf 1044928033423917192) (lf 130852219371546) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 14967070931) (lf 9445872513900345000124) (lf 1008913531800387648))) (node (node (node (lf 9887652997285959254020) (lf 7084324429206577840156) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 33539064504349) (lf 8781713137456840015942) (lf 33539064504349) (lf 33539064504349)) (lf 107598678076773038304280612) (lf 3359031)) (node (node (lf 33537051025421) (lf 9150548947436481200212) (lf 33537051025421) (lf 33537051025421)) (lf 1859779) (lf 139104127393965) (lf 3391869)) (node (node (lf 88255274378863047984037892) (lf 140746884644876) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1712209) (lf 13872528070710125199416) (lf 963877533915988008)) (node (node (lf 1433647) (lf 140748495257636) (lf 1433647) (lf 1433647)) (lf 123709890928797) (lf 1153061709118554334) (lf 126457260564582))))) (node (node (node (node (node (lf 9518673074317735018500) (lf 963886881576763476) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 130854635823246) (lf 129753378816036) (lf 130854635823246) (lf 130854635823246)) (lf 9298167940976811344028) (lf 70927023841377)) (node (node (lf 9961593105863866925062) (lf 9150395794262824747036) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 35738221977645) (lf 8781650092559614853200) (lf 35738221977645) (lf 35738221977645)) (lf 130307766132901) (lf 3391803)) (node (node (lf 12684861595) (lf 9150621013826612281444) (lf 12684861595) (lf 12684861595)) (lf 1468220762757849094) (lf 9298226494919463764140) (lf 3383707)) (node (node (lf 125905692565667) (lf 8117504218126684389388) (lf 125905692565667) (lf 125905692565667)) (lf 5839167571) (lf 1153058410180968632) (lf 1116985075893731368))) (node (node (node (lf 7158066364012550996100) (lf 1117010368419266646) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1515687) (lf 140750105870396) (lf 1515687) (lf 1515687)) (lf 140202699612375) (lf 8657838145)) (node (node (lf 14161207443) (lf 9150620974244193681436) (lf 14161207443) (lf 14161207443)) (lf 106115557073053) (lf 1071984270166999206) (lf 3260743)) (node (node (lf 52228882915351) (lf 127552476479496) (lf 52228882915351) (lf 52228882915351)) (lf 127557309112456) (lf 8657952873) (lf 1026904287253135384)) (node (node (lf 8412526040113757855876) (lf 1163278) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 6376054855) (lf 9372081034554964132026) (lf 1026916381881040942))) (node (node (node (lf 10134560903) (lf 1144039659006836836) (lf 10134560903) (lf 10134560903)) (node (lf 8120639513) (lf 122059079008326) (lf 8120639513) (lf 8120639513)) (lf 6510321745) (lf 1157563659344150720)) (node (node (lf 5838675991) (lf 9150620980841263448104) (lf 5838675991) (lf 5838675991)) (lf 4228243487) (lf 136904835899593) (lf 3211615)) (node (node (lf 122606218076303) (lf 8117261023746805940236) (lf 122606218076303) (lf 122606218076303)) (lf 1794187) (lf 2056419) (lf 1026906486276390940)) (node (node (lf 10920940896786378440740) (lf 90170288537626) (lf 10920940896786378440740) (lf 10920940896786378440740)) (lf 6510256153) (lf 141304224719085) (lf 1026927929907249210))) (node (node (node (lf 7379454317793297612932) (lf 8265096191712208519192) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 104466222637210) (lf 129757942218856) (lf 104466222637210) (lf 104466222637210)) (lf 6913040483) (lf 3326223)) (node (node (lf 12416393353) (lf 9150593972437638709312) (lf 12416393353) (lf 12416393353)) (lf 1441222253865320508) (lf 8389501035) (lf 3391859)) (node (node (lf 1008911880251736216) (lf 129751768203276) (lf 1008911880251736216) (lf 1008911880251736216)) (lf 6375989263) (lf 16712114405) (lf 1134993976845107230)) (node (node (lf 59926403915789) (lf 8707854079378573721626) (lf 59926403915789) (lf 59926403915789)) (lf 9224371956933029675162) (lf 70927023726687) (lf 1116999922857476160)))) (node (node (node (node (lf 1335429) (lf 1026937276360065108) (lf 1335429) (lf 1335429)) (node (lf 1387172460663054372) (lf 1622086) (lf 1387172460663054372) (lf 1387172460663054372)) (lf 1826911) (lf 70927023808577)) (node (node (lf 1171593) (lf 8264979100320919928860) (lf 1171593) (lf 1171593)) (node (lf 68723839311917) (lf 9445732885811436437596) (lf 68723839311917) (lf 68723839311917)) (lf 1099008066820260004) (lf 3440961)) (node (node (lf 121506572230797) (lf 6051171642093026263048) (lf 121506572230797) (lf 121506572230797)) (lf 127007083520135) (lf 8523735143) (lf 3539327)) (node (node (lf 125905692598437) (lf 8707854071681992327180) (lf 125905692598437) (lf 125905692598437)) (lf 14430134419) (lf 2056315) (lf 810742500255236140))) (node (node (node (lf 73733) (lf 1026943873429831776) (lf 73733) (lf 73733)) (node (lf 1368215) (lf 120960238452816) (lf 1368215) (lf 1368215)) (lf 8265145767599913156766) (lf 141304358969569)) (node (node (lf 12147990681) (lf 1026930677478359080) (lf 12147990681) (lf 12147990681)) (lf 139100905971869) (lf 7047274597) (lf 3244363)) (node (node (lf 52231030431759) (lf 108860778528776) (lf 52231030431759) (lf 52231030431759)) (lf 1695949) (lf 8657936465) (lf 1116976279800709144)) (node (node (lf 6912598055) (lf 103363622961166) (lf 6912598055) (lf 6912598055)) (lf 122060220809414) (lf 68726792364093) (lf 1026919680415924276))) (node (node (node (lf 13355835527) (lf 1144040762276560998) (lf 13355835527) (lf 13355835527)) (node (lf 16711622837) (lf 140750776959046) (lf 16711622837) (lf 16711622837)) (lf 12987084341976450695248) (lf 3547567)) (node (node (lf 10671546515) (lf 7084387488397454164012) (lf 10671546515) (lf 10671546515)) (lf 12953575599) (lf 1117020816129425608) (lf 3391845)) (node (node (lf 1302685) (lf 90169349013516) (lf 1302685) (lf 1302685)) (lf 15906513101) (lf 2007157) (lf 1144000076588236828)) (node (node (lf 128104447402121) (lf 103364428267546) (lf 128104447402121) (lf 128104447402121)) (lf 6376104027) (lf 141304224653501) (lf 1135009370007896122))) (node (node (node (lf 221195) (lf 9150593950447406153752) (lf 221195) (lf 221195)) (node (lf 137451705688218) (lf 8781587036667273412678) (lf 137451705688218) (lf 137451705688218)) (lf 15772475619) (lf 3309861)) (node (node (lf 32437673631771) (lf 9372062987713613070400) (lf 32437673631771) (lf 32437673631771)) (lf 17248559295) (lf 8389500973) (lf 3408249)) (node (node (lf 15235080355) (lf 108861046964236) (lf 15235080355) (lf 15235080355)) (lf 16040730831) (lf 16980549845) (lf 878300894658461736)) (node (node (lf 130303739076749) (lf 103365099356196) (lf 130303739076749) (lf 130303739076749)) (lf 68725987057693) (lf 141304358985951) (lf 1144021520621748288)))) (node (node (node (node (lf 1335431) (lf 1135023663659057236) (lf 1335431) (lf 1335431)) (node (lf 12685058213) (lf 1900648) (lf 12685058213) (lf 12685058213)) (lf 105785658228184424664186958) (lf 70926889590881)) (node (node (lf 1712269) (lf 9150449837458353291292) (lf 1712269) (lf 1712269)) (lf 106115557187765) (lf 131407277777123) (lf 3195205)) (node (node (lf 1810589) (lf 84671522357256) (lf 1810589) (lf 1810589)) (lf 8486430125394151096454) (lf 140203773452463) (lf 878307490654584856)) (node (node (lf 125906229502117) (lf 8707863078881247084556) (lf 125906229502117) (lf 125906229502117)) (lf 696403) (lf 17114833147) (lf 109964250415148))) (node (node (node (lf 1122437) (lf 1135030260728823904) (lf 1122437) (lf 1122437)) (node (lf 3825639465) (lf 122060555403356) (lf 3825639465) (lf 3825639465)) (lf 9371950412022486253726) (lf 141304224751809)) (node (node (lf 14295670941) (lf 7896161319033439420456) (lf 14295670941) (lf 14295670941)) (lf 9298023808194401697948) (lf 8121032805) (lf 3244369)) (node (node (lf 12819095707) (lf 129751499767816) (lf 12819095707) (lf 12819095707)) (lf 1679499) (lf 1657395038999380048) (lf 711654512359882780)) (node (node (lf 15503515811) (lf 127552879132686) (lf 15503515811) (lf 15503515811)) (lf 999917328870719638) (lf 114852675792889672121417788) (lf 1144021519816441908))) (node (node (node (lf 1122313) (lf 1144050657881211000) (lf 1122313) (lf 1122313)) (node (lf 12416524441) (lf 129756331606096) (lf 12416524441) (lf 12416524441)) (lf 141302345490641) (lf 3326217)) (node (node (lf 14429642887) (lf 8264979113515059462196) (lf 14429642887) (lf 14429642887)) (lf 12819325087) (lf 1925227) (lf 3539303)) (node (node (lf 1286297) (lf 9445471633052583362572) (lf 1286297) (lf 1286297)) (lf 5436465223) (lf 8121131061) (lf 774706006654812190)) (node (node (lf 128105521160329) (lf 122056126218266) (lf 128105521160329) (lf 128105521160329)) (lf 14832853203) (lf 139104664395965) (lf 954870336271843392))) (node (node (node (lf 1155085) (lf 9150341751067296202780) (lf 1155085) (lf 1155085)) (node (lf 35738222026781) (lf 8707863110767084290118) (lf 35738222026781) (lf 35738222026781)) (lf 7315726437) (lf 3457321)) (node (node (lf 8043618171440365453450) (lf 1144037464077221984) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 1153027620231151800) (lf 139104127590605) (lf 3539321)) (node (node (lf 55528357437477) (lf 127552744914956) (lf 55528357437477) (lf 55528357437477)) (lf 16040845519) (lf 16443416757) (lf 109964250382376)) (node (node (lf 129753983254668) (lf 122056797306916) (lf 129753983254668) (lf 129753983254668)) (lf 12839492374438441861148) (lf 140204578824415) (lf 123158725681248)))) (node (node (node (node (lf 1597579) (lf 1008923977362178134) (lf 1597579) (lf 1597579)) (node (lf 516153) (lf 114361826410556) (lf 516153) (lf 516153)) (lf 140202833862871) (lf 70926889394241)) (node (node (lf 1237139) (lf 1135017067730141212) (lf 1237139) (lf 1237139)) (lf 139100906021045) (lf 128108608413863) (lf 3342661)) (node (node (lf 12684861581) (lf 108860778528776) (lf 12684861581) (lf 12684861581)) (lf 127557309112518) (lf 9372022478413690945710) (lf 954870333587488792)) (node (node (lf 8412526040113757855906) (lf 8781713105571002810380) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 14832804051) (lf 17114816731) (lf 1026927928967725100))) (node (node (node (lf 1351813) (lf 1117018061242564708) (lf 1351813) (lf 1351813)) (node (lf 4362543129) (lf 120958896275516) (lf 4362543129) (lf 4362543129)) (lf 70925010329693) (lf 1157564759124410560)) (node (node (lf 954862087250788484) (lf 9150548923247225389096) (lf 954862087250788484) (lf 954862087250788484)) (lf 4362592287) (lf 136904835916005) (lf 3244381)) (node (node (lf 12819095695) (lf 7305550241306580729868) (lf 12819095695) (lf 12819095695)) (lf 1695883) (lf 1007715) (lf 109964250284060)) (node (node (lf 1384489) (lf 8707854072781503954958) (lf 1384489) (lf 1384489)) (lf 8120967255) (lf 141304224768189) (lf 954870335869190202))) (node (node (node (lf 1188972293469052932) (lf 9150287705672744402968) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 1531963) (lf 130856648556636) (lf 1531963) (lf 1531963)) (lf 15101305041) (lf 3326221)) (node (node (lf 10268893321) (lf 9298167918430513791028) (lf 10268893321) (lf 10268893321)) (lf 17114325151) (lf 16846266603) (lf 3441009)) (node (node (lf 1581209) (lf 114358605185036) (lf 1581209) (lf 1581209)) (lf 6375989319) (lf 7852564565) (lf 864777999202385950)) (node (node (lf 1044936279962468488) (lf 8117504225823265783834) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 16846151899) (lf 9445872513899808129212) (lf 1026926277485690944))) (node (node (node (lf 11611119757) (lf 8264916049926136627228) (lf 11611119757) (lf 11611119757)) (node (lf 68723570860085) (lf 8191345275000580702288) (lf 68723570860085) (lf 68723570860085)) (lf 130307766132963) (lf 3408183)) (node (node (lf 51129237069837) (lf 9150593983432754987092) (lf 51129237069837) (lf 51129237069837)) (lf 21744091220) (lf 1135037413930598604) (lf 3416479)) (node (node (lf 95119098552483) (lf 7305757406889440149516) (lf 95119098552483) (lf 95119098552483)) (lf 184724396580942) (lf 141303956283625) (lf 1008898684836642856)) (node (node (lf 131403384938639) (lf 108862657576996) (lf 131403384938639) (lf 131403384938639)) (lf 139103322218653) (lf 1153061709118423230) (lf 136352864755832))))))
set_option maxRecDepth 524288 in
private def p20212 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x172c2a646cd85de0bd4118469182762a7a33dc447131519862238a8a8c83050421746258c4a19042208447151d19063128a8308762a22312c443089a112453f413f83ae039c033413b827604fc1184435835a0632218c435067610c2307c0d1076113be16c8ad6889f09640ef42198b22181428985e880d3002c00d80fb0e6e01a410980e5017101a639b8271052e01cc312860f0c0208643af876716260b9c34587070e0a01a427787690b2217a428585130eb101a63078601052e189410c875f0e6e09c458982e70d221a4c366876701f60d1c19b807100d201cc204876107de059c4b989b301b6038c04d893106fa00ac020844f06ce198210cc6410c1e189458c873701f60a5c1a3833700e20cfc03980ef0fd210240b380e301360864219876484330d2419b8071067e2bac15c82b70f96085c10c858b03ee13fc26383848c83183c3128b19052e15ec381867b0ebe03bc3f486410f711c0e307862516320a5c3b380ef0fd21f3c320caeb0c8119ee30786010e6e09c412082eb0d221a4c381868f0de619ec2bd862516320a5c2a8820d0eba2bac32087e90eb61da410b829b0b221d5c2d984e515951fa6039845b08c21d963b280ff136604a452c476580e201cc49e812912e91d7630786010c4a2c6439b827101f60a5c038807305720adc10b81f709ca16e42d980ff07de164c49e87c30eba04a422d89748c1f189458c8297143a21443b280ef0c1e2bac3dc87cf0c321f2a307c8550c1e1fa430187ec90a31cdc07d800b0036162410c85690181183e307861910b11f9657687e50c3a2142330c08500b2198437c86508c4b2c7c3128b0e840f2c741034b0f80e22562312cb1901fe284a103cb0f0c4a081c4194b1f866e0d1c07d815508112c760aa87658ebe1d9c30c8764963711542044b1980ea272258bc04115e301ec32d86fb0ca60162520c033147f0dfc18089cf8d2e1ad239bc0750e6e27224d7c03300f60dfc32f86890d751d3e12780b88e6f01c43a7833701f60d1c2048455052e01cc0aa873701fa24f44ba81290ebe0a443b34737866e0d1c204816102aa118450e845508160a5c005801b00e626bc520812901720e843af87670c321d94378c24f0b110a5e1a3833700e205940ac8409052e1bc439b874f8e9e040407f896c8e9f25cc07e8a3e8e6f01d403889ce8de30a5c0a9815f02b205943a287110de2287439b863107961d2a39bc7370e8a0d1c19f84330e9e104c50a46f18e9a180458b86f104aa0b4c17b429782ca05640af800b00360bcc1788a1d052e2bc43a585890ad202ea14bc29705e6287419b8165068e05642048153163211245094b1980ea1d8458c87c2852f05640af8296963303bc4e442978016006c14b80b88cab1bac32a4b1795e21d2a3acc2050eb1273e4e789430206275258acad904191d4e12d8aaa8de31d14303874e89df2c4c300807115d618bc3ae87650b2609e4120855105c61a3c34886f30d261bc4381857d0b6612f425b84e509de1d4c3b18757031e07da589c2bd05821d74575876896231c1c3824b0f8c4a1f92078c3d3025203c234bc6fb0d2d2c3601987a100f12c2e266886c961303541c483b2960f01ec3d0c3010cbe1a2434f47158f321e841e58714960b1a9437586648d8b1b1437c86b296071a44349870296031bcc33d46858e0e1a1257fc2db04052bf603a829f158d2bee0d984a895f311fc2a64af78992161a57ac5490bb92bce16e851a95a32b4431186210fb519f60e382230cfa19c2578c7450c2e1d32575c2d915d52bbe2cb85fc95db185431187e895d701d42d0826e95d31a3c573c6f30de12b962b685dc95bf01d456f46778cee1b8c37a4ae38cf21bba312c625106e18643ed46258c2e18943f44ae18ae21772327c64f0d212b7e166826695bb15ac127858695b711ac2544ad98d1a19e637f867895af16842ff4ad58d1e19d637986748da71c1c36946e18dc61b82569c5970a992b463f2862710652b3e06c8230959b16842a6478f8f1e05dc0ba87ae8f1f1e740bc878e959701c4564c9ed1432079c4ac485590a2215430487e48c3f07a450642618b260982103c61f10a10816102822b040d06f60b581bc8bc70f6c07a45df8bc6150c2ef4ac78b3a09b23c3c0cd0eff0e241d847798efe1e1c1e28778958b0ba4111867d0d152b0e2e68647080622fe12c85690b1522f62b9848a9177095c0ef48b98be6191236cc6d90d331bac34c486f84aa163218bc2f9062d21b612c858c83c3150c2a483a283bb077411381e090d309642c5486790ce21a443683b910dd22de12d858a90d721ac45f88c1077222ea435c86b117a0eec45c486b877e0f1445b486790ca21ac1dd886690cb0efc1e288649583159c2c24abf88ee00bc1814abd80f6193632e864d0d320c0a55dc6db0d812ae623d803506052ade1c5854c956b06dc0da851a8d97136c1a5466f8d9619ba559c3dd0a992ac626d8502955f0f841a5407b80d601ea556c04300b52aae2b28588955301b404341d984b20762350c6f90d4119f6383867c954f01140434aa58cb22a8e37c866081c30384118466b8df219aa2dac3eb0ab616d2550c1b3046109ae16c85a104d52a7e1bd808a8327060c0c98026953b06ec25548c7895e12e44634a9b895e119c23e4a99819a0ec254bc23504e60b8a0c6c467092905fe0bf818d004d) (ReplayFast.packedGroup 6 0x11f25e9c3450a052f461ed84048ce71aac3394bcf868a10125e6c45316952f2e01d812101012f261ed80f6978f0f342024b4b86ee2d2a5a4cb490ca12f16082813916192f0e0f38a24865b2d0c1e7832c978317342308409068a13fa5dfc65b177e1ad41bf4bbf8086196432e86a10caa01641e083068d772d24359409d86ba02741bf464b8cce1aea04ec6b315462192003c007013a192a5dbcbb706112eee1ab8bba977317342014b8386ae00ac5c18bb8977b1a9435b4bb98086194c3518bb89777010c03c86590cba1a8432a8bb9861212d458d4b5d82822d725dbc4b115592ed624f8230975f00540334737805e2cda34ec4db0a39051e0a387368cdf15d45d7417d813e08c2002c3030d3a1a7c337865702fa001402d4bb38cae016a5d8c04506c60212340c6a50d011f2e017830100b20e543e54baf832e087216bc0f705ae03d25d6c23b0af92eae20484050ade16642a6432d95760cb25d4c3b9060d075e06a83b4839f073c0eb436586ca19a25d3c1ff040208c25c0c39f17012e960a5823097470e3c1d94ba181462e7e1d48392973b0624013449386c2124a5cdc01703452e2617c8b889733014c1184b97810a2a9403c4b9586a2174c1d0840a955f136c03a8aae85af0b5c3b24b93838a2ab25c8c64d00f11bf61b986fc971f00ec0404b8d8936134a5c5c35503de00f40404b8989b62c9a378c56b0de12e1e05c857701752e1623084089707196c03d4b8189be13742a64b7f861207f4248851a8d7f1a9435f4b7d874e0c1a5bdc01b01752de6543854d09be0d2a363c67f0d8d2dde0df805a8e0b136c3824b6986ce2da25bac16d093211ca5b9c0a307252c1601081a081870c245828aa6817b030c00680bc96e300ac0e28b5516521c0a5b7c3e30a992db636a86ab08f9278e2e985c1150e278c2a64135826a2ce25b5c2d50ec92d4e33186650cb61a5c32a8b530e0d2da6094808496cf171c2a64b6586a2173427f4b63871a109c1d84b61829e022a57cc48515f12d7e31485dc867b0cbc19e850296bb0de421940e981d203825adc3ad01b12d0e1e78b4296b3197c03c4b5786021a8434a4b5588f20c0a5a9c03316362d460bb83028833106436486a6969f15bc2ee4b4d8d42194259ec5cb0be22cf25a5c5f10859034e06780d3004d2d265518084968f152c2474b4589360c4a5a1c43b07e92abe1bb8aae96832ca41814b3f849a087259ec3450a311ee60b687b8967712e402d4b39820a2c32185c491074a0c2a59bc39b06012cd60b5802685b3041416c4b3387c2172a598c5f10c852cae01f8b2a8927124c1844b2f80820162586c0a101e92b0e0158078952f00cc1804a89874e1bea382c3730e092196020808490b3037407282308fd30dcc18a47b98902125c239476980822aa23acc375009e022a16cc0a1017501be2d082d904d1000e094806f0006021237fc02101711bf624d83168df7011418346f9874a0c1a33ec02b0cf91bce1a88ac28d2301cc34846eb80d62162374c06b16191b9e1bd8a88827f00dc09f46e386ee1da22e5c3770b9503c61bb87b880df01bc07846d187962192042c06d01091b3e15e8a9680f301ac03c407d80d601f2349c69306ae1fa2344c3770eb11506379854084471bcc11146678d12199a33fc6fb0cfd001e37d80068d631b8c36846af8dfe1b9a04ec6ff01391ab637f86fc8d571bfc36746878dfe1a1a352c6eb0d4919a637c86688c931be432445418dd21502196c6b106591a06357832c8cff1ab419646698d560cb2111c6810445192e33f8222813b19a404e40078c96001a324c649000d2a9e1b1806d154d086616482188c1f0e3c3074af784b22bda2f1c0750bc503ce03a80f281ef01d407b40f980ea03e218cc2f906310c4e17c8312953f01cc54f408b80e6022a07ac07501e90e4e17d8392810301c4040431585f20c52239c2fd08e52cb61e686db872a1012364c6db0d912cae11880e5042a02e2594c6970ca52c9e1b9834a950f0f645434b25874e0cb418386ad0df61a8a320c37907aa115432040c7807e0682043c04500da194c33186a300b2016c0428087060e031c16381ab0cf92c8e01981e708f62af2024c04700912c8624884d280930124118467d8e060164121867c963f0ddc1ea8455085d2c761de80588caf1a2432b4b1b80861c0a58cc1d30461069e0fc819f834e003c0cf4b138ada1782129c24904a602e2587c38b07cd2a1e1eb854c8fdb00cc55e46938fda0d7c1b08a8683af075c118468384461a4c34147678c861d9c3224aed8afe191a56bc39f0a99196e37d865a951f063c0ee49e385f60d2a39bc0750e6d1b0636086db0d3525264f1898b020225224f1c0fd0206278a545c59f0bfd2a262f982010a392a0e2a6885105fa0d2a53fc3890a991b9e373854094f300ec08580a1018129be0198477157929b61fa805f8d7a1ad202ec05f0002017242cc39b161921561ea8b1a90a3138c270854c8fdb1fa4537836514d91fa61ad835914f11f3e08b84048f97036c05d45cb88b6172a3dcc5fb08651da62f8851c8ecf15942f047658b3a09a23b0c2fd0a991d7e12882f68ebb039c118465f8d12197a3adc0e301751af637d86bc8eb30f542f8845308651d5e2b785da8e6f02841f080f48e0f00ac03d47058936146a2c0c5810a991c0e015805a8b9717c421945bf8b7e)) (q (ReplayFast.packedGroup 6 0xb8c345868d0d0a1ab4343882d04c61d8c1a4801d02a2053c39383cb078e0f0441f87f9101a2084127856b106e23ec1c482b908e616fa131c82d04ea0af417082630e8e055c2da8727106e0f2c41f4263824a20b407d80ef02ce2f9c13188470b2602d4421880d0c5231a22dac82d04ea180415788430b2616d43d3468784ea0af434381550ec603bc0ad87468f4f02dc406468797ce1e9c131426180e201cc130882d0ff20e0c032809a8c73082c005801d08270684343863908251e9e42385930c56210a343c0650ff118e6038807308c6026a209c82d04c31fe46318869099a20fa105c1fb08261a1c31c868b0d0a0af43478b0104160984421470f8aa212f42be420b80e218a441f82410e1e0ab43d78557041605c40fb470f80e207e2343c27904e609dc42187af0e8e18ac31480af105a31bc41f4639857a180403881f90c7201a415586cf0f5d18e6038860103f20ab43d7823505c901a603487468b2b157410644138c02211c2ca870f0c9e1c2434382e10c721d1c0ad882d0c860ac42094639857a09dc31c41fb8c020d2419b807509fe173c56387c503f620fc31b86290c6a1f7c423882d057a104c3a382770b2a1c2438786870c9e18e65f382e501de08fc3b181510e4d16562ca82bd00e62fc42f487a70a160812209c075158e1f142ca82bd02ae053c3938763047e104c2f5870f0c9e0ba20fdc07506920cdc27f85cf158e1f1428186010c721f7c0fd874702b6055c63841fb857a090413b82e50d1e1a2c5808ae70d0a31cc131853d041a15f43d784bd03f61e02639c0ef0ec605540a88c708c730d2419b84ff0c7231ca63bc7df18eb0594639c15f18e320b4637c3cb0e4d31b6120855104f2164c1728c6b960616ca5e1c557041508762b8821c8c6f18dc12a8aaa92b727bc5e1895a98d30f1441f4c67823a31625f8c5130c2616545f84c6585aa09ba434cc63107e15ac4344c63878a0f2c40680b50e4d2b2e0388acb03ee1e7256cc20b15b20b92630c2d50a3921b600e800b0de221b40d14c5f80ea0a845634c5d962217a262dc45502cd31662e8840898af0a8c0fc4c5582b60e12629c47517211bf618d86fc96ff15ac5bf459b847a166c0e34b7f849e162a41bc24f0ad608723a6c36316fd07ee1a4833700e2092c0c581fb043a15d42b884fe87e31d3441b83f11011314633a81c6902f1764282474d8e9a0fb41f788168e9b1d041f5874c989f0be417d8b9a989b17d40a1843290f7073424f81bc8baf175c2a643f7881210141a585d70b8a0e7c3b041eb86ce21ea01ec03d03d6020202fc05f07ed2d265a480588bc7028459c83e30bc62e4e5c383a301752d360168b92955b012c18b449380862ab45a68492814b029409980f49897085c0ce4147821a051a624c11505e60aea623c09f01be02fa622c489090615325e9c33317a5310e193836b064531061bd804f09420c5a5dbc02f0d6a1acc35b86970d4219545db83028df70d8c37d4c3f89b60d445eb8a8b069530f6243835503de2ac25bfc04515461a845bf8aa8987700bc1804c07889a0dfa37dc6a11546011437d8085074a301a5b8c04116e130e602183088db703ec36d46c186021b041f94c3781aa0ec25acc4870a011b0e5ac86c2986b03fc3754bd18b9e14025dcc3d508a62ee25ccc0511731043e0878bd08007000c32c4c3382a210ba618c021001e02fa617c07f03f130b613480f68d731ae41bf4b2785f22c9a5a2c37316892e6e06683b2801300245cd4af1808200ac5784c2b807e02fc614c0210345309e1b186fa91970d741bf487d87b62ce243dc12910c90a4e09180bc851b0ec44334281851a0a4c14088d490f321ec13e887904e621f213ec87b04ee09f44654c2580822d2402d4c1986b2233e220837e9193126c28d8203009e0ec418c487b90f6232414488ce981b187c50c4aed95da187c4ac4aed983225e2469cc0d12dd23462e48aec919b309446988cd04e62342612cc25119e09fc4654c2584f20a2c4644c23805e0162610c03300f5307e1ae8aa88cd704742e88406800719ac55183670005307623f8a86972300cc5c84c1b89420c6260cca4303ca281a60bc5c90ae6101a60ac345066613fa5d6c55717592c1e0198b0698270114020892e9823010402d4c0f80a20c5a480c03f017123fe04f80b891fb26dc537893c91f7130c2c5486790ce1b4447cc8f907820ef447f48f991fa0f1c48046d187921b441e188fa82fb00fc0be80ba915f22bc25c84bd11f122be45884b7115d30361d389749817196403d4c0986de0e12603c125085d30161cd83f298070f3c1ac867e9803197432d86990d6a0c041bf83950872101a206c0450611101e203833308192ffe223837e97fb179c20d467d87c204e421743f98d820fe20d5c3010d820fd2062c02b00821da4042870300b20b1c06281ab0cf92fee10980b897f311045204bf780860c1a51fc447073628fa5fac0ff17e700cc03c4ad5847a2b52284c4cd10d1140628083350a1106d601381b504612b560e4859b95aa0ba22ccc5990b360d2a5f8c2c90bd12fbe004801703492fb618e804b0df92fae1a9811b08092fa632286430aca21a25f3c59504c52f962c885e897c70a2c1064be18c120b041724bdf8d8a105a5eec4db0a092f6e2cb85fe97b30d3c1c24bd787aa0ddc1a54bd58c962a9a339c1c70ce6) (ReplayFast.packedGroup 6 0x2c8c583814b0a4a0e6c5028a091406322c2978a0a80bb28446488a6f00ae01cc01f814903c6069c02783750a4a286c63e861f042e045402e84751722022c30782970d2202e2045c115009e05042a7808b075a27240ff8ba701fe1a441788c5b1425069e0198c7f18f20dfc27683030d2a1a7c350865718e2283a0a4ca11192229bc02b852d160e1fb40a5839508ea0524027837518ae31f450a81a7142d05266488a1114de00cc03d865d0d321954583839b0a4a052c2968a4f089a0f1c3d78149148d31e663c8a0e98af284460dc525143529be047891a949f3244019807b0cba1a645088b070736149453789af0a5e0d5c62b8149992229245228a4d0292293a0d3c04f17c20eb40458ba7163208540728c2a82970d6422089ae829300fc019830308ea01dc344814902962c6460d8017034d329e1ab89ae994b045c2034ca383ce27b2650c39b07f21cda64fc0a30745327622a83d501e1326e58c81a281170de40a0808a9933145c2684c9786b628fa64acc770e4d324e10a80bc992302344ac4c8f977a098a646ca3f12e5322e0a086888d23039442c82010d2116061188b190b021342644c2f102cd076e0d881da990f0b3c17b46d9843a02f2279c3030db213ca642c6a107e9320e1c48a990171317e2b983a2974b008448041a7974a085462f81a6990328fc5224c7f86ae283a2d1c5a304d931f618a831909360c9a63dc4a3063131e635a869718761adc32a86b30d420d5c5fb83bd0f5d31de35a86970e6d31d60178c7386ae28fa638c7af07822fda637c16d08e531b6118858309a131a62fb85a698c7030401081a496db119c5b684948d5f1abc36a843498bf048c10b830106060e5423a82930182095c6144c4781ce311a5d2cba7153e06f45d2423b851608ea62bc35706b2291a62ac035147d313601b80df013e02ea625c1d1039608c2623c2151201306e0d181a1042e07e25f8c0df013e03625dac52d0a4a29a209fc31d027e2ed418b4be780420672149c21705252f860a58bcb84021d6258cc1cd163106f624e81bc8217028408580ba821b02840868900978b2eac1a54bc382160a62436c35310d92e760cd8b9c960b00345824bc183ca27ca5ddc333068a14123d0c389074501f63d0807c96f30d445bc4bb786a213fc1a2840296530d845fb49e180862eda067c3d1079e2782065c0cf0196240202ec03f033e06940df80211202030406d839500ba2ca461d4bb387362c1a5b7c3e516dd2e4e1ac8a3e96fb04dc14b8b2a96d70d6c3b14b5b864e0c5a59ec211033d2cd62a1854709192cce2e78bda939f0d442ec811d10a921a64e787268c13034443442618c1209822f1c1050bc508262ac820885031864636427d850209f258ec35117812bf60158bba853b0ddc59e423b84760a721f8c0fb07e12bde22d8c4c8e1f18543874a8986c62a22368c0db0da12bce01a8b5495db00b45aa4ae380a22d6a11ac4af04692b7e01b8c46881b0d8c20648fb86e6306a335c56911f512c6230866a827304e45994435896210d256cc35317952b2e31a87528f7313843dc4ac78ace2bda521c217033d205e1a8881692db0be41a5486d87b62c9a362c35d089a2902084c3db0212102220dc6c508351f7e01f87de90d303341d58b92908f2e1c1d14843869e2ac216cc03701c60b6241fcaf30a3120b622a8404904300cc406c35d147d1fe601f8c4a8fbf085c14b885912011b6e54b86db17e51f1622e83848f5f010c61147a786ae30e2132c10704ca04dc079479d89b6146a12dc25b0b111e3e0f98ab08f030d745ff4763806628fa3b0c37106951d1e58e83068e4f0d6421e837e8d730bec3b04687805e28fa342c10b01421f2a31cc32906fd16d62b485848aaf1d34328454f87c22f12209c3570caa1adc5ff43f58086098a1b2c3f506b22aec35c410f86a6043a042c36701090d265d9869e867f0e241d742e5879e0d92150c2a116d50a765e18ae317590a6605080f2852f0be40298b3484c70d7c5be42618b2231ac5f0424f8ab2164c27585b2846b06bc288818c84130a3c27885b283f7154c25d82450af9053606a814c83ef085c0d2406980d20d2419b850303f620fc0fb8c7683f707dc3ef8637052d07de03481fb003a002c0fb883f0de20982034c069107e08d43ef81f783f60822034c1fb0016006c378824f00d21d4c15880b880d307ec3788349066e01c400e800b067e01cc27f81f7034621b40348b0b03aa315404d424f8de20d2419b8071003a002c0fc81f30346096455584fe846b07ec1a4833700e208d463a883f0c6e09542c48569049e13fc0fc424f8016006c15380c0846b07ec3788c75107d08263118a1c83f718040fd82090f8a093c575884718be210c03881f903ee09c414c829b02e21f7c3d782c1046a157456c424f84121f140fd807500e21e741278adf158e1f7c421828f12da187c521424f84121f140fd801d0016093c130c1a51595093e57e829d00d1082e16a8202841308243ef82f303f608243ef820b049e1e74038801d0016104c576424f80e2315a105c2090fbe07ec038820b05e607e2105c2090fbe07ec00e800b0f3a069403882f315d90826105879d04ea093c15e87af046a1804172868f16020834104854f0aae1e3c41f87810a121fe212fc5690a11093e105879d04ea0af4170825f0c0218e41308781047a))) (q (q (ReplayFast.packedGroup 6 0x188430d88a899db169c35c440b8816205a4bec2d30bfd16ae4be85ab12f133ae1a38341004d33a64868977038a254239fc4490876266a39ec73d0e7e009a0f8c4eb03e214d2673c4c716fd33961aa84fe98f70cdc1a38404944728340818101128527961978333086525264a48a208e831d043a5498180a60dcc63d48a38c2a228a3a0c741078a1d124a5c7410e960eec3a148a7914e252c4c081011319229e4538a22920f0cc41a08404914f03f408189e488170cd420548a39152188445144a7852e129a43ac8a7097a12cc43a48a790ee12d445348c781c60c9a461c475096e1e2425c88408a7314e446388c3120d1be637c867c984f2ef4613407981fe01e2665c0e31995338e271834a99c300d44064ac582522b125a5c363184e33741d28345169511461ea84508c9b00bc3268706818701141b180c2997f1614560856509fd32a61ae86950d322a8c35086b71762309c208837e85d7062c17545538aa612dc2be4bcf873632fc51f4b0386a20f542e6847108120e5458149a181fe2682365c07306f61b2a46fc335179d23165018a5b038a24c2210c8df04e623a20ebc42103ad151e2a5854707cd13ce01a84f2918712d44624539897a12cc25b88c2898b131457d43118a1e14e206bc60f004e0c4406b83b4970b144c29cc5e90a7207c6370870c823f047c0f84079806601e43ffc6e90cb61ffc5c2464b9762192c6294b858d6a314a581c0fb0dd11f7e13287de958b110404e4a9f8df623e61a2874c91ab0db41c247ff995219622dcc201153d07c61aa81f08b6f3044329869715d914f630e827905c62c0c127423b897605e411d42eb84960872173c5b70a7a16e214ac23d035a2b1210fc2eb043e0b9a141c295050623523f9c7ff07861fca46cc275051e0a1c46c41cd86a22e12026c1cd009921b603a886c85030af414046d18da223e264ec45519c105b6241816c97430f745d04bf182863272023c04717e12e8e2b487a08e1f091438740d181a22e8a043c363010d23261b988c887ef048c1fb47df822a1f7a5d5c345175533861ea8bea99531a846544cdf8822288266ec0450be20ddc061c51d0a3207f424880c2985b0d746164c8f86be010c2208c8e827f012c09f4b7988fe2de20b6c16d0942137266dc11317152d4601786550d322d446084cd9832e02fa66bc83f0405335628c883f151530262318c0899a707845a74cd186363022667c2250405333609484189213188c48448ed8c16184c30288ec921318744844ccb806e178a663c3db0e8d323e647837e985b11041bf8bbd15112e162e68b84971f017404d476187c201d417c876083e307c45c74bb98cc61a8c6454b3188b62cc2561c5cf17b924160918408911703fc561447186a22ee20dbc1b708e212a220cc367074e1064613461984aa159c31d85888477186411d46af88ce1aba43cc34f0a0901260508c4700ea078401c804910f202d406f8231189605ac0d180270ae61ae243cc0a103c22e1c08683a3071630b213ec87904fa222c44082751105222e143827b111523ae4758cc711ce184c4824cc983ca2832663c6110c4e23ba475c6230c42182c47541f7807e07da26ec4dd08e52c261ea8b4b16121a22211c423083a0d2a662c3510b9a2f7203cc0ff00f102160208084998715a42c4411982322e2a660c58909a105060a087589803136c1a88bd680f700cc5c8807b01f6300265fc329035532f61e0837e99770d445c44899913209fc4454b79890a2de22fac6470c86160c2fa8230997315d42a64c1d890a307265bc02b042e00fc0218b1b00b206fc06d86ff8dfe1fe25dbc475176d0d861b083a707ea179c35386c9082d124e01681c509251a0634083f4990b09fc513479f8f2205e43cf40cd819a0ed257ac54515e9175e0198697190917162e285d68567045410b82b298c70e7c05180ba9673085c59c47cf86a21f3a59dc6630cca1a5c32a8b3b06052ce601f8c628db715cc1d1854b0919029608b80a488a30d3459c84510cb21a5436d4c6386060c0423a839518c532d658287ca990b0c0c23a850097832f0450f4c5386ae0dfa0dac1b5037208c2621c3510a022eec6298408967f030459f80ba92db310c4b6832296730db42288b389417282c583400f8042003c6188157018120b61ea811710592efe1ab8bbe88170d1420549c386b6270a590c47516412af60198abc962f2c1c0198b1706ba3212629c0fb18a532ce0508105017132c618e8314995f1acc6034cad8d6e301a5fec36907a604a45fe4cab85a61472654c3b9184d0ad613782b4992304945d84c8b954e14442064b298b6a09720decb290d421962026c04d0379322631a86f0990b0f1c4d749df820603f44ef4ba9820a2ea23e2c7c50e6d13ce23d84f298ff0d9c3344c7d97320eb418c4c7988be0d342044b4980822d22638c3cf07e511de23d847713f12df610b8b7c98af008400780c0971b0c6c5c64ba981422caa5becba50ff12ce61ea86fa957b01ec1ae80450cb226bc58386a1175102961ed80a5022e00fc03a83db167202845be4a6f88ea2af2527c30d10cd291e3518a888d4b19943528a8894170e6c51747c5990a1a523a3c65b0d2e1b6a348c033080610241ca80fb00f904461ed81110811043610b810c834f010c3a34149869a1f12045c8591911017650c8c9100ba328c02e8a111922) (ReplayFast.packedGroup 6 0x8f43b54221847a08840d68ae904f21f223b6cae70cea1c3c0e481ad10951dae15e827915d107c625680810c020bf417c8a9d097e142c3fd81f10bd11b5615e827905c518e63b7828b0ee5186617e8d3285930b245c24613887232aa303c3c51a35180e04f8d188ac7047462c420d8ac608321b6c2fb06d915ae1698aa4898b114c31c417986fa05e2141c28f050512063098908885300cc18143b789022dd2168c36f17b1042e01d810a809b07fc026405380a621ea166c38d08510a9e1b98cf6810316a404040878056021a11bc36319b9083e1148c7c82f70cd45d5417989ca01720bbc453161105d617e82f90989058e031832082bb05d43c1876f02f61db2040c523010228740ae861b0fb90576040852302f21d3c0bb87ef11861f640b087d7077a1c5a040c179010205743a780230022058c05d408182f205dc1a082fb06720be4040822d05a60b44166820f05da20ec3e9876b086615ac1db87b7105609fc66f408182f20a9c0408a1d0c060d0c1988505046e2b22301c61b0f350a9e0bc825505ee0a9c1518794846f1bc469841799a8a34dc50e41778a4628742f2817902ee08dc30181650fcd08de2f28a1d02f2148c30387ea841f0d0c1a082cd19d905e650e87b10fa21d3c10786f1046e1ed42b1886f0c3205e440142378c0a28720bccb0b098605e2107c605103105e650e8605108a1ed43c5884d046e05e42878435041e1b523e8c6050c2220e23d8c523143a18143f5452385c228742918d2c8ce32b343e845239a5e28742918d491006131c6a645239a5e28744228d490e9e20642af88031a9a2c2c25684c30f161bc4426823d035a1ed42338179038e19cc29186708e9f00440118c0519861d3c1fec2fb07fa1ec26a6c2f91a970e0c18f4cab9a7632aa6a4c61d0c4e20e26a3c56f05f60e8a6a2cd2d143934ee3138613107534c601280111a620692695c6271a5534be30e8a1c995718443f748c385f60be469d448f8aea123a291c6d30a4610d23d8c56907451e7e17e8567091d1e5650e8011004602e40608163180a34ba30bc2cf1955020619880110101183646187948c0f05940bbc1770c0e20ec30188388c0f183430b885a82ef214c42b8607106902060ac808082eb1e7c0ba81770f61350e1a1833105fa141427f81ed1a6535060088023017d0eee1dd881e87f715bc1fd4d3f82be056405c4d3d87861c4a69dc41f075d34e642584b7107912ae255884a9a6f05946974d358b2e1ae2699c567091934c6563819c9a5f34bc41a8615107134be30d862110a534b669687eb0c2a1f9a696c6230c3a214a695c623106934a638d83cb1001349e40583830fe1322e55186a11915349625984b50f1112ae25e8784836706cc25547ab8f5609fc3dd47958f0612f442047918f221e5413d87aa8f2309d413987909a471f9c38b83c30fb11ffe3ff8bf29a430be418f4d1f8fd61ed413987d09a3b0044011815b02c202ea40ac80b102a346e17d82f907960efc38f8b9b100d338e6718827077a1cc2671c3bb07921c821bcc37900e60f7c6714d1981be2b8a0cac185032a009a658c04b19612266297852b14d5224644c82730516224268bc07507b632ea68ac6990d6e314a689c5ed0b4d344626d836f0a39343e20180b70811327e05e8c9f0171343624389648dff00fc10b81ed022a1bfa3b0c3b10ec20eca21fc3cf087e1b02685c531143922fe0dd8adb0a31176e1ee8c448a7f0f7c62243078d2e0c1a278cb7f117e02fa25dc4670a8111f62cb85650c52176a200c401169d0fae30d83ea841305dc2788559097607ec37a86ef0d621ab423e853f041117862ce85e096270e2c1d1420f8cf2083a1f5c3eb05cd2ba630e82e28aa713e458942eb855a0baa174c24105d22ba42a94d09835a07222cacb990631158600d800b017108e611c85948953158410742a384920a8c17b41bb8a3206ec28e41b7836e12a417e80269a0f136c28c4a83873e0e845414c4987361b025a8c5cf042e07b4624440b8bb2205c5a8840a9a0b085c62b8c6698b3118462c4b1d963a0732681c2f316612c7660e8b1c9a030f3463c4bc5950e2f1267fc36b06362f6267ec34f0a0513d627a84f7069533ee1eb834706762de2633c1ed03ed30de2dd85c70d712aee2e185d50d71001601780048eaf16643ab4a6f845608940ef45158066176440b84ff03c629ba214c429186d06360d7851503191a6e26d834f197d18e61ea8c6687e71a6c34c8abb0d6e18e41f946bb86ba20345ff80010d7523e6017804300b612d43d34365887a0f3c1b246fb86ee1a5447c86fa99f3012c18e806699e70c9c6204c1f871a109c1f346fb8d2a1a6437d86b70872314a5cac3a906310db61b683dd06952e061a7848519e614125a8c345172a2e02581c453160519960208b510cca307a605c03318152d060178b41182133de02984a3062d302e3a68c0a99eb11d45b245b7838a16da2abc0430aae016a0d5c03301fe0f440d54cf38b86153263fc06d18fd33c63148bda818f031c41b4c058ad2096a157c2af15c12a9631682a505ed1fce195843b18090d86221836087f70fec1d147198fe61c62042caa5010933be2968a8b805e2af40438697151523c6476890911e12d6e027837516b52a2e2768302860f01041ae86530d461ad45978cbd060d22a62138a8a914722a445188a09153)) (q (ReplayFast.packedGroup 6 0x317a030c2ab185d006603087f701021f543138a1d02ea190c3228565100a0b0419c8331070a0bf4012801105f600640118c370b7e15342c7859d0b7a1ef440f87ad101609dc39e80af108105d604080610fee1f543138a1d06860cc417e802500220bec00c8023031a200c323817509ca13fc26485670eee2b342a6823d0f7a163c13c86d50d1a1ab42d983eb05ce15743f883ef0f5a02dc39e4175810201843fb87d50c4e28740c6864710060bf417d81750992159c245879f0eee2b3425684bf02e208f43de87fd0daa06b4628868e82eb063404080610fee1f543138a1d0c8e200c19c8331070a1fec27581750eee12e40d94175831a200c275808100c21fdc3ea8627143a191c19c8331070a05d43fe84af03670bf417d82f900ba295c5338a4b137215fc2a68c2d0bde298a0c6c0810faa01843fb8627143a18a440082fd05f634d42df857109561eb40d98bad0dee193c367408180c21fdc040818d0c5a34d450e85650c422002040c8030102063431880610fee057c69441b380de1ef20c6c0610fee1ec43fa83c1036501860db81c7100201840c68241048e1f540d9c15f0e3506363988801100a182c50e81db05fa0bec170863f0aaa1bb437b86d30c9e07c40fd87bd0b3a063443787ac831b07ec3de859d04e220141a180250022006419c802305120a1c39e879707fe0a842a9851d0f461fec0d9818d0ff907ee13982750f5a0bac3cb41f18582182c1714061836e071c40081db048a1804315863310061f542a882410afa1bbc33c80610496095c3d6871b051608e20edc2fd05f212b42598afb0ff901860db81c710020d0c17e833905f2076c03081f115f622ec3fe81b10966146c3d1851114d107c60db81c71002091431987d5048218ac40185510c020bf417d84ad0afa1bdc32781f103f6121410441fb836e071c40082450c56200c31987d50aa2090430084ad0afa1bbc33c81f10dee193c0fd8797051e087a0fdc48f17c61eb20f8c8010aa20904256857d0dea1b840f841db838e20040db82450c661f54120862b1006154430081fb0fe2076c256857d0dea1b8410681f18ff613ac0f8420d838e2004122862b1006154431987d504821804256857d0dee193c17e82fb0ae6082656686d50f79076e401855106860cc417e82f915f61ff4259857d0dda1bd436986b103b61fec2b988bd091a063c28241db85f20bf457d87fd09d608d454d87a302e2076a0fdc71b079220020f8c4ad099e06cc2858534838f071c402862f010221ec40141c7836e09640e388030c6a2aaa0e3c1b702ea1ff428784390b5202043028591099218ec3fd87d509d6156425782c117ca1c2438686ab0d5a1b8454d85b30b6214cc01a8291179d06de21c82f90eee07ec400820910060204300863b0c5e1f54402823d0b220b040f884a5036e1ff428784b5035a0c445f28a7b18a61c2c38686b50cea1b8434b81c7157214d20f8c1fb1002082440180810c761f543178805058216443bb823d0c020834574868b162208642f487a30a1e07c43fe420d8eee082440181fb1002020431d87d50c5e20142c882c1041a1eb42c184ad0c0210e41a180250022006419c802305f209c41478291106e1f443cb873d032e01fc3fd84d309d607c428e87a30a260b244cf8ca714f9083611e855d05162c54574420983f620040088023159618d43a78c89017d07ee3bb857b041a13543fd820910060914300862b03f6201425286ed086a1ff2104c7fb097a0d0c19885a90102185438784eb09fe1bdc32785a10c661f5411d82090ed61eb43cb87bd053601ba2d0c805094a06dc3fe850f152908361068245943a188c398420d8e6218043bb8245097a0bf417d820d100615b431588050582155437b864f05c630dc2a685bd04e215b42d087ad091e17843cb82750f791686138856d04e60a1c3de879709f217822aac57d0aaa0fec3f8420d85c209142bd82fd05f616a4387863f0dde1bdc33c864f0ed61ef42d08acd0f2a15cc3d687f105160832398c1650fa912ae25682fd05f215b439884aa90f7159469a486f8ae215323c9c2870f25212e2cb856516bd21063d88d470e4120ee3ec83b90fad202e50f880b043d207e13986cf143e202e512868b0a4a31723f3cd2b0fba18843f346138c2634ec3ee43bb8c0e205462783c50775094e008802304a51846308860b10690fee17d83fa8c1b15bc69a44ab85fa0bec255860d094a15b456948078c16188441d44a585fa0be40db84a4886b1b4c28784348aef0bec2bb83a2891f065c24747d186860cc427f866f0a091f36292897a8c7318e43c544ab9a4a12aa3dbc2211a3d1eae275878a836f0d0c008801f00320ce401182f9037606dc28c473195f61cc2247c2fd091d1e5617e82fb1971088611087aa8edb210439483c310451cc669c84af09662102264c4c90ed906ce17e82f903651c96114822f03bd181e40a860707920f1c41a46078e4a181c39847218f6e1c843ca871e8f6f1edc3ca83c110151ede40f83c7100d1ed63d8879b8f6a1e6c40f83cb104d1ed63928731077e1c823d8c34105f60ce417c83af07660354219479b87860f0441a4795877a0ee4392476f8aea1232291c52301021faa3b6c34306620bf430c8567031e14142454677857a14f2110c28b04f21ea20e4c23d0eda1a3c3b582210f9a072433b870e8ed7) (q (ReplayFast.packedGroup 6 0x4317801102560064261838303f6015c09382cb095a18043ec877d012a2092095c21f00c2031c29180010c5e0d0419c8125074a10dc21c802500220cc41a1808109fe0be400c81fb00ba130c02b8519024e105453b8a93150a27042898bd518a5049e00884ad00c2031c29186010fde1e3442782bf012b06b456a4023812a008c07cc061018e148c000862f087200941988343010213fc17d82f9073603e41d7845708a601745398a81137e309c62940f9873a0e5c1cd8025000200440408061018e148c3008829104620ac2c880190b62130c38084bb1049008e04a8395024a00940088061018e148c000857f06620d0c04084ff0c020d0417e82fb00460be400c86430806130c56680f90736279c35c85ef075e2a343ec877d104a049c0958294812b0e6c1c38395024a004403080c70a4600042bf8081012a18bc00c84c302ea1ae42c783bd073a1c4c39687350e52063628786ae812b0e94012806106620d0c04084ff06820ce417c8403085e29cc1d38a8c804b00942758094804b009405882f905f62e6c0c6815d00490636040880f10460ee441740b1802201840638523000215fc1a0833105f60e8c058840902bb05d400c402580c20bec17c8011018e148c00080250afe1ae41d785ef08b6190a012c18d000200440408095036605740d684eb004a20f20d9c081018e13ac3f0415d812a063403080c70a460044000857f01020bf417d815d05820af42758849159a1f1a0c6c08100c206320aec081012a06cc0088061018e148c000857f095a0204300834305f60ce417c86b90b1e057441183c1077a0064417880f05fe130c1c1862f07461a6441e85191092114c35b83110d260dfa0aec011095a018406385230c0206da04ac08100c2031c2918011000215fc25686010fd61e2c422809502ba06de23d859a82bb0bf417d82c1057a19c442d409580c21e2c0008011035a2134012c4c3003100060408061018e148c00c86470c7e05d4461876d004a13ac008808109a2124400c8061018e148c323863f118605d421c80950002057462986b50d2e338c180415d8032018406385230c8e18fc4618175046a0cc41a1808109fe01744de8ce316ae1032000c011012a0204268849100c2031c2918647087208d4198834309fe000452b835718a62ef4184409580c20cc41a1808109fe0be4525402580c2031c291863f0032191c4618175036d004600c83310686020403084ff018e148c1a082fd004a004417d801f038e25b411a8383012a2dfc32181a303920e542b48acd07460864204812312b62c1c0ae41c9838e08d45bf801f06860d04198801912da018c6a040818442082403080c70a460ce404081c9046a131c0a441c985fa08842b982fb03f22b3410484ad00c2031c29182f9003207c419084cb098e130402b8647118608e411d81c903b61e2211dc0c71a4508e603081b683f3082403080c70a4607e431f423580c2031c29180190706191a110c061018e148c1048019098e34743234219818e01843db420980c2031c29182f90412186400c8d4b0c8d082600c81c704120184063852306860d0419882fb003e0be41c1896d0c8e018c2b3858b04520ecc390420985f2082418f801884130bec2b983a305fa22f41ca8061018e148c1a1834106620be422e88790812343c32386431a861bcc0f1807f0b162b345838d0d044e2b6c50682210c7212d442640c780c2059406380110046082469f420d85f60be421583ae84130d0419880b7081215da0edcd3d0ef906de414885307861cca0d9c4eb0e5105d61c181f082c706c428d40f780320e0c0fd40c78022008c0af8159017501860b1806100320e0c063856f05f60be41dd88150c0e20d41dc8b9b104d031e0b1806100320e0c0638d350365031e0b1806100320e0c063862d0f62057c3cd40c782c6018400c8383143a06dc69a80c702c6018400c8383143a1f9c2b78159120d031e0b1806100320e0c50e81b70b2e05d43f381db0022008c2ef8d4705520302030c6370aca34d40308a1d02c6087c30940618476058c11a86350c02076c23e820d0ece163c0308a0d0682008c12080f70aca0cc419c838506fa0d0c42088b7095a130c28c80c7043208e42878208848b20ec3ee42398fde09dc3e942198fc609dc3e4420994be04044ee40c78ea21cec11c874880c315940b18331046a18d419c83850a12076c1238241004a082403080c68413076c012801103460824122420d846a16f410c41f9898e00620aec0250022068c0fc815d041a254a11cc2c5062108d60ed847d143a08e410f816283b7058c0ed821f870600620edc1db0b2e086461b8a1d03b61f9c1698abb02b2094c17b41db986e28740db82391439058e0ed821f02c608d43098a1c846b00640ed821f02c606cc0fd82190b7a08d2123c2fd098e122a122c20d02ba27ba120c59d043108ee17e82fb0b7d058e0ac8162847318dc309416380320044011816303e208e405c81750b7a1bc211cc21f003207c40ed87b482c7006417c8163043e076c420423580c6210210fc02302b600640f8801107f602ea10cc5650d7108363c887bb0f261ea2104c2b1185d076e30681da83f70be419041f185f2058a0edc01905f2058c2cb81751a81071e6908018836f1844403885683671f9c3228a1c831b1eac3c1417585fa0bec437408185f6) (ReplayFast.packedGroup 6 0x1c9c2db8a6b140e298c50e8439007903e609880f881930aac0988113171608240648a39124600bc2db8a028413285c294892b036f00bc2db8a0881f331d449340c989b603241bb81f90e9a1acc629844b1439032626d8113019203e43938a1481f30d5c35989e101f1032626d8113171627e4064872714c1032628586b3019203e2098c093036e04c4089828709b60a7463a820901f32a8c3a68bb106760ddc0928b0d124a03e448a429d92460a1c0db82a9005e047c09884db06aa0114089807106ee07e414d86fb0e9a30ec1818651072a11d46118ce501b62b8405e4287853a0a1c63a8928855330b452c4287853a28ea0dbc357011a0aa4046829d026226cc0db8c3d06ae0df41828321050e315448741b7860a06dc48942bf89ca0df402e82a8857b0ccc19785fb028610da01ec113046e17c419a834509c600f42e581530ecd0a7609882ab053a284a158c54f122d0a7614e8c2d14290a763c086b315461a845d8840d024a124414e852f14390a6e1bb829a855702344d341c787be08e2098c2ab0262024c0e38936855704c42928093125504c660d81311431071e48d8131895a044c5c5808d038e269c50981310f01071e5048a5f038e26ea154cbff13650a7e0f68a4285370f7c271823883670d4426d81b304a509b60398246836706cc60e826c852b0ddc1ea835300e208ec27181211506237a148c37d051f01744d64289801a2eba143c6b70caa010c0178b770d6a1acc34b86a106062c84184427386ee08f41264271892e13720dbc6b70caa010c0178b77036d09361bb8ab3047108760858a79049a0872136c5d909fd065605a81a2800300040ca426180020de212fc00109e909660008bc484af00043ab40d38002034a129c0010d95035e00080d6849f0004557424b8002108a123c001180109160008b78848300045ce423f800230fa11ec0010b3108ee0008bd6832700040c9423980020d2a0bfc00102fd009e0008026846b176403dc357046a078c58389af00f60e5421c8bb6846b175c35a8c530872310a0d9c00106a21b2c67d81b284470d5c62a422187f20bfa10fc5cd143908661e98ccc841b1114325415d82ba0c02104c6b30f0107ee2238a6d0f0107e626d823680bf16b4225805f119503e609480f883e3169413641db872231120e3c0c9038d075e1ca8307187506be2088bf68263322c35940c980da00b402183570d6a1acc35b8aa30d4219545538bb10f4e2fdc02d81af058e03240e182230d0619b436b849508d219fc60183d102610726169862d17b5071e1ab8bfe836f00bc02b837d0d6a1acc34b86a106061e9c1908b20836b0f545e6417583c605d20d9c1f317a5063665e8bf682eb331450e415d99161a52095c44707360fcc39b41278a8a0f9a088c5bb16cd03de138826d04f9031e156821c816317341a88c4303c61a4403d834519e902561c6838f1712129a040c57314fd018e02e89b480c32f2414f8110804b000416e81b480470f3c592401f8be2234a00cc02b0aad004617986468003000400880650031004607b800100c2031c29180190c8e097c26681c88003020403080c70a460bf417d82f9002200042bf80950046190c566801f173602c4122823d004a20a441186770f81009603080c70a460044000857f004a02540118019003e018c35c858f05f20bec5cd80b103f609141be82fd0c862b3425686010a761b7437286ad0c9e049c1dc839b073a16c441c412790321dac3df401f818e018429180230c860044000857f05f60be435c85ef075e007c39040f9887a192a00fc2fd00c2031c2918011000215fc17d80230c862b3401283310686020427f8341003e0ce41d18d0f07ee08645124023802201840638523000215fc17d802308c20e8a011c15d00c2031c29180010c5e0254008808100461c6c39987350e521c7c26185910ab60e5c0c6872c804701840638523000218bc21c8023004a004425683310686020427f860106720be407c88190fae206c2c882c10032349c261805d0a3220442878311138a192c53e40f9877a03e204ac02305f21d5404a81d70efa049c3bd801902ea0ef4389412780c2031c2918001012a18bc3c6878b01021e0c2ac8773004a02c41fe87130e7208fc1488260812b01843c580810f0615640118755018e1dcc01280110a4600042bf8331068613fc300834105fa0bec00c864309862b3410687850ee21df4233859304f2289412787010a820e1c3bd89050745008e012801100c2031c29180010afe0cc41a1808109fe0d0417e82fb003e0ce401180950c862b34093812b0f161dc43bd827907460fdc5124127824e025401180c70fae1f7405883c10e2d04ae11e812701920bf403080c70a460044000857f05f602543218acd0032130c01286010d72163c09581b304f206dc36a855918d506de15f808100c2031c2918601052a20f20d9c2bf00c2031c2918601052a2132095c2bf0192018406385230c020a543e4412780220184063852300020bec17c8127075e0bf42bf80950c862b3404087d910521df441187c1057e08f429e4127818e018429180950c860044000857f0bde1ae204ac023002201840638523000215fc256860105f60be4317801909860e0c0fd80570d72049c2c782cb012a0ebc20784530bd60e8c385877b0fae204433a823d1a11025603080c70a46))))) (q (q (q (ReplayFast.packedGroup 6 0x5f400cc019010601e41604019807a0df40bc8135051e057400c807b0b9a28742958a1a82f30d5c32986a30d6a06343d7413586fa0a3c0ae8697085211d432d8c2103c60064076c351156100f603c891a803304d401e80ed02ba006400f817119de297200cc15d0ffe03ec022801f043e006401f8a5f162e2ee411181e30d2e2c6c3e581bf160900660ae821f0ffe03ec022801f09b600fc58b81e3067a00643a681bf0ca21a5465a413598ea03b60768079124500f601e815d034204d40bc8a0d020626ca09ac26d034200f40ae837d026a075c0818a24826b057400f817118ea087c50689b301fa275409a8bd303c61c1c5c181ac84db068401e815d00f2090e4988103123906860ae835717e6196c35a82bf02ba2fcc03c801f02e203b40d08930807b00f4272815d06ae0df4019805d061500f601e80fb00f2057400f837d006603b40eb81ed16721a7c32b8cb71261087e0ae801f08ea121c21486950d3e1a8432b88f914b500f603c837d02ba007c01e86e917220e5423a81151a0a2e3a0d0cafd035901e610f801f0342075403c815d01c6090c07d8abd03d3078c0f4826396fa2832121c15d0ffe087e03c817d89ca0df40be41a1942e14b403c410d842e04544804079821a01e400f815d06fa068407d828f00662ee455e869703c62ce460641a1821a05741be87ff051d043608681a100f10436086821f003e121c0ea829f02ba28340818a12843f05743ff86e9011e0c220d0c15d00f614ac10f40ed86220572068c11518ce085c0718ba480f301e40ae80ed01a203b4148416981c60be2076c0790486057403d85cd003e0d5c50e8a1b090e0d4455881e3060101e61be80ed00ba01e44dc40ed82ba00cc00f824303aa00e4035848704c601143ff8abd01f6078c58281a102d209b455186a10c922a9c5d8840d03fa0494076849117a60cf407a879d13b909b60ae87ff0d2a1acc54b8c5307da284a131c15d00660d5c18f4243821a098c121815d01a31ffc53580d1144a03f44ed854f185a298a068c15d0ffe03ec00f830501c6085c1498901072a30b406886c514c606d450e42438486285a131c10d0522098c121c15d00f61734685410d848609b403cc15d0ffe007c52e8079020604344ed426d84da05743ff801f14b601e408189d9021b2834071810c84db284c685801f02ba1ffc0818b511419098e04789aa84130b2450e41f9873e045c3ad41c7887a31c20d7c00d1851057601e89588087137c0e34035871a0eba00fc01f03f20aaa00fc1f902ba00f41ab80350a5a124c5a6865115461a845fb83a5003e2ec40928043041206bc4cf8997163e263a0d7c04302ba00d45a686511546007c55381fd06ae1a8461c849103f200f40d784db0a360ddc4b1420982ba00d42098b4c835f07e40ae8035092600f44b4404382ba00d45a68651003e0d5c32a86b7035e0dfa00fc15d006a2d3432a86b70a62015c182837d095a0d5c5ff86510d420fd41048bf7074a30e4248852d038a010c0fc803d03ba026c00f82630c82263a00fc37d095a0c943ba826d09b60df404d837b003e1462136c99b048e264a104c15d006a2d341ab86510d422fdc1d286550d6e124c0fc803d12820fd45ff89990c82264201ac15d006a111c1364035806a07e4104426d9a2a2bca01ac26d058a07e401e896103f200d2163c08f12790b1604781f9058d09b619881f9007a259a0fcc26d010607e41be8057007a026a136c2e703f209b40158bbf059509b60ae852905ce282416282fd134a09b450142c583f20b9c6478a0483f30c1c16282fd0642136c173835713ee0ddc0fc874d195e27f2190c2e706420572198c52d02b90c8629489fa860f30b4162c2e71346023c48c4243811e269a11ac4750851088e6458650835f2a8c35081af176108360748ace835b0d5c32c865d0d42195434c8c3916361ebc54b8429035a090c233855f0ce507ee1e881fa82bb00f41068951060e0574111897282bb00f449e8951046a00d601a803d06ae30b44ba815d143a14ac603897b0d66136c162415d807a11c40fc839502ba25ea183c20d007a254401a897706ae323401e8951046a06cc4bd852b05f6287211ac03d06fa25e402e8ab9127a1f3465486fb12e908361ab803305ce0bf418389a506421ffc03d82350b9a283450e80fd138e153c43e8a05024a0832183c2fd05ce27e40198357060e0c8651f8a02860f00f403d81b30b9a0b8c50442fd85ce0df4503805d134a328c55e42e785fa00cc1ab830705cd0c7e047830a862300cc639430b947e26ca184c39b13650c1e1ab807b0bb217345068a1d03ca0c0622689ae85fb2c8c01e837d051e2b2455e42fb822e2c7217cc1b50d12045c631813d07650b9e51f8a1285c714ac50e42dd822e073216bc5bb0c7d0b2e647888b05522812164c4db16c90b1e01e893a858b0ddc0228aa30d422aa45d881fd024a146c1858b1e858300f41be809a84c7098c4cb42ab807a253a154c54f138d0a7626d86e2850f0bcc0f94209807a242a0ebc05d137d05f602e89a681f314a44dd40c98a5a14a4535406190fa02841ed812106a600ec0a881550172102403082d6807b02344d38c2d019200f450a802f03ae3272064c093123500f60498a1301f203241be805d007a14b44dc4131992605f201ec0f901920d5c294891b13c200bc296853118a6) (ReplayFast.packedGroup 6 0x2be40b78ce4838701bc630826882df171c0b78b6e828b089c25081ac80ff01c41aa8b8907c60f941b984db0e0a126c57c820117a63394683826900fe05140388355171201fc26d84f90b8e070a0dcc1430bf610c2002c005000e06e400f807106aa2e241e68373020e136c0fe817303ba0c9c0e28cbf1162342c0f28a3d0896182c456824b116907f61b984db00e20d545c483dd05360a742f8851903761284101854d059e171c31f856719c9071646281c513b2283450e810100be26da0e0c8eb143906e60038005003e01c41aa8b8906e6136c01d8113034233940b9826c834308f40d083e704c2171c1c58b3e82e71c1424d80eb037206b2075c3730936341c18c859f183d001e046801e800b007c26d807106aa2e241f183e507c203ac083800708ea2be40b981c10ada14140f18004838305cc00f807106aa2e240038b6f08d60d540388b8907c20dcc26d83e3036706b40bac22f076226020b9c01f000e06cc00f810700e20d545c483e507c6001c57c8cf316dd001e00f800709b601c41aa8b8919ca087426d801f19ca03ec0388355046a2e22003c37309b6007c038835517120f8c1f283e101d60f3408380070a062eec23a8af90ada2dbc235851b03fa33cc0ba80050cca26ca003c4db003e01c41aa8b8907c605cc11f829909420702002c005038a001a14cc373035a08bc3b08980800f001400388c4847f05cc00f84db00e20d545c48ce5043b05bc10e8b6e800f26dc0038a6082df0dcc250847302de06b20b9c01f00e20d545c484db00fe05cc27c8235838608762b7821c83cb342c52d41c386e60f942ee8b6f0dce128423987650a36008404480f282e7007c03883551712136c0838ce502e633cc0e0cb6f036715d42b98a7882eb16a41108395043905ce242847f09f604e65b78b8881170d9c612401f94220a4404589ff0116007c4a7412f805e2cea018c9c703d6269200fc1070062026c039824706e60d4426d8515027211d4214869f0cbe30840f18505003e12844f1408b820e022c148891f011604bc018810702e600c4083808b1a2e0d4448b84db126a11e45c880fd0a2a2832045c031020e022c0b9c1b30135022e0458031020e33a44bb853108f205d4002408b820e022c04d414d93b207ac4db412b89b60d4411c823f183a0b22045c031025606cc045413986a21e3a045c4db01160c041ac89af087211140588a3c825700c40398247142900c60838031123200c44fa8031129e04ac018829113e104ae018802b172600ac095880d134904ae09589f913ee1bac07f8d0b0272271a095c04f06e6126c683831913ee17dc1d48af91766078c28085a90255051e277829882830d6420d837e811707945764031942600c4083809a8063022c1e7843d025a25640188141029a285a0a0c359009e0dcc24d8d07063217941d28bdf06fd022e0968959028e013c1b98a1517c205040ff8089142e126c683820f0632107c5d38bb30dd6332407d808a828f041c48d8959142a071423c8b91000a03fc6648147139104be083890a825b0a445074007805a0104036843d0e4e027435a86b7025a04bc34b865518760c0c6088399038607040b9800684270e842034107811e041a0f2c6990d6e30620a6c86916a9041e049814d020e0794190897083cb08d40a68bed12e2280450f8a3308f207943f641078426053411a82ab12e2287452884490736041a155c2cb12be2944529839b0876041e0d5810713a5084e0a6895f1782282a0a6c23517da012c109830b0556053418f42ab861608d41098bed05560c7e68589b6861708d41098bed00960c7c185832186a2136c28a430b861605362ec811d139e345c164846105e6305c3218647091a22dc2f988fb029a059a18fc23504260aac1ae8bed0616342c4fc8cc91842196c35a814b063e091c22a81f30f32113451e431f980e2a42185cd0b12c90bf609e8ae285b3159c2c54213846a0bf4185821313662fb44db8107134a11e44d08b9084270c2c17e82130469000e4ec8a6101fe000c5fa421397da208452d803314062d5434c8d0b0d6e0b2c60c8a58820f041c01b80e30bc632cc16c80a1170e04dc09982130f420c464c0823086170bf411a831113660c2c5d9431197da20841838c210cba1a6451c803316aa280a185ccc913490c1e6648a02860b04a435d42fd92a224f46708972846b0bf4148895d06a2136c28a8291046a33244ff423586a2308432e869903e608d4558430183c6205c66442fd85fa0a441808291148a0a4441089b0860324fc4c18ce112a90bf61488a2885f300fc10b811501ba23fa0e3c6b50d7a071a09acb35026a17fc45f42e781a608c2165c5cf1a050b160f68b3c809300e407182d9020a178c09b8048858304044a242bf8c42225a149c04505250aae0f98cc4821b07b4086802103ed03c60a180f0849b0a6c12642938d4a2da2148c019142109b659a854707ce15142464261814602841f3422380ea0284013421f8c562f6a0ebc5e5018506b666b851a834308f4093c1270bb9063643984b710ed05f60be8920828b093c2ff81450b720054079415d88f205720beca55038a28020bcc25304c2176a0aec02f06920c0a09ac22b15b620fa064c0c914cd01ee0f68ab080f303fc48a403d8106026a00fc35109b633141bd8cd504a500660ae803d003e05c400c852d1516)) (q (ReplayFast.packedGroup 6 0x62e00a815b02b202b4002803f06e6136c024808f020a099c071804b01f6019c0cf81a31856078c010816b072a283410181ad0d3a0c34106825d1096047e0c0811f0dd219ec1b289728303060421088e483030604145827f11c1060646b827911b5047e5058970819712e425b88c080930dcc26d80cb000a0054024821b042a02ac05b80af17322dfc08f416389fe140419b8000823f0dcc002816d0136056c0398b6101de00045d383ab0a020eb42a683270b76189447a88f307922182024c00506e6136c01f817302c6047c22780491855047e08f801482c7089c0b580890345047e1b9809b02b2056c0278b6116b6145c32281c081eb23ac51a40d38376080c28e40ad829e0052054c6470bda2d9a024c44f0012063200ac37309b600140b68015043601240ae80d301ea028405180ad015215342fc851d059e059c5bf82d7023e01940b188a71a16044a0b1c85d113a0f2444d411f80360dcc41f8289061a119415e824c81eb001400a837309b6034c025804902ba085410d803f02da03d406f8b7f01c6019c05d839507460e2c100811f12920484089814186b205740b3843908ca0dfc2f9863f0d6a16a434b81c5152e258208fc11f01c30384374898881c31ba44ca83651319000e52d8977000626da06fc1810316009c19b850281a7012426d8373019705745e5809a8093001400a821504360dcc26d816d0092027c05182310a9a26040dd85f70c1d012600a8005007e0dcc26d82150196034c0718b990092099c0478b7f043602ec1ca81e10f4226041068b2b0406049409e815302aa1a742f285ff0c02191c2d480df000203844a48113027707142208c1902821ad41e98697152e251a070c11f01c228cc220866081bf01a4083894901be1104089c1f1143d037e3d287db10661f0c16182e881a708545cc821b007e0604625818b01be31342818337013e034c0d040e18226283206bc231064e0a9a065c015000a085404d804786e6136c0028047013e08c45d384a30a35011e039803f052e04ec02340898e4a058c0ef4015800a00fc044801501ae00fc1b98a6f04410056002837309b6032c07087250112287c01f816d09ca05cc6598561120202f40f880150042028c0c68267034a07940fe84fd0ade08f42a640e1800a00fc0d181731749032e0708c4b009600fc06540e1807e068c010816b0172311c0704221833e00240d181e318ae0c9c1ca818d115e2c1c4c4408986e6136c002803f0112057411080d781c6240401081a300ca035a090c2ef190e0b4c34e40d781c602f42b08cb300960dcc26d883f09ca1fa45d181e10256035c0e184ff0bf60ccc28e8af7059e01fc513812103f90886112822b03be00242dc809a84030dcc0ae85fb0215057616f82db0a390226002837309b600fc0b98cb3120202f413380150042027c05181a3189606340f2808901361d641008327062e1fa428b812b02ba01fc10ec121144d05760ae888d110a321444f420186e605bc3bf80ee81130dcc0c6808883cb1d7c17a86cd02c72a840b1408989ca0dcc002816d0136054c0aa80890d3a0824323820114460792090c21d0242264a10ec10301fa27a2104c56f15a5080632388a3144e07f644888871106222414088808197027c30480df019603620f8c9df0582261a0b9c8c702e503d65b780f4838f020407741a18f4203620c6cba301dd05f627b803f15ca08f400e819c82e70a9c42c416f8be2116c322415d9126188c44e412f82b2056c475412b8ade1e82090c1011299047e0c684bd09722292089c88f10fe09d444a410b86e614641868436820f1d2c3a183c30e21011e01f829704622e643048315008e0c9a077c3270629001e00388cd0506237413d88e281171e843f4407f91da23c4240861511dd00b65c88992803f30c456f875c800f0b8446c88cc800b00141488a29003e01c426d8373000e00b424d8d07107e04aa016c01f023e00140838921000a041c00f800709b621b4038824706aa2e2408581f113e601fc0be81dd064e00b44e588ab01de26a40458a3080ff05f40ee812100fd042e003801f024201c41aa8b8909b621b40f88005143e041c0be81dd00fe0c9c1b9835500e2136c62088ab13c60a14459407f864e21c2003c01f023e007c03f800681d70e6c110407f80e20d545c4807f01d6013c0b9407f80e20d545c483e100fd001e0838005124200144f98107000e00140be89a9008205745194005825a007c0388005048e0d541b98b8907ae042c0e382450591042e083810b1232007c03884db000a21b4003810b13f2091c50289a500620104097410b820e246c003810b005a16dc4d3410b803e0014003802d09b621b40388247136e276453081eb0252198c34b809d0606111423a8208800b007c08f800480bf17542834005852200144f8800513ea0014003801f021601c41aa8b89049e0f340fe8a0d134a017c4e3410b803e042c03fc07f02de05ca03fc07106aa2e24027807f01d5042e00f807106aa2e241b9803b0226042c13681a11829042e1aa80711712136c05083e307ca044c01d837303862f0c0a888470215001600f811f0009071e1b984db09363352002c291000a283a0e2c1c70e4d00160838007000a248c670891080bf2874080805e82e701c41aa8b8906e6136c0b9416f80e20d545c483e307ca0dcc26d849b19aa) (q (ReplayFast.packedGroup 6 0x7b40b684db05962b0402f816500ce06440ad82ba80cf012c01c815b02c2055415d82b900ce042c1208acd0402107c053831080bf074410882f100bd005e00680ab000a001c199833706e60b2c0788017158217dc62283a9130210bc0748089027a312c11882f104b902ae0028007001a0cdc02583730116064c30780650629022e07186fe80bf039c12e400d80be0014003800d064e0a9c0ef829e80bf0014003800d044e0b1445d810c801b0034003805f01d602ba02fc05f001a0dcc26d84f70156185c089808b01dd044e178800681570dcc26d84f70666017c00680ab0116035c077cb9901dd035e0ae85fb086d022e1b984db000a107c1d4808b0a3a311416a80de8157001c27b800503da0844055405f800a001c0f684db00be035c28140eb8232001206bc007000a046402f800d015f00140bc809a812b0f7429f408b875a035a02fc005000e017c006833303da05b41b985010baa170c2a683a9130210bc0dc813d046208445f780ee811308440c4819b05cd017e0028007001a0ccc1b980170bf617dc62283a9130210bc09e823105e2001c002800d002e17ec2fb8c45075226041b98333085e04f411882110cfa13dc0f682b4802f0ccc1b984db0376279428e8b5d15fd003602f8005000e07b40068ac306e6136c00b85070b860a944be808b033d005e002800700be07b40068ac302da0dcc26d8489015e170c01f82a512fa02240ce85190a9a005c00e809501dd02be0028007001a027e0f68bdc8117094404f405f801a001400381ed09b6140c002800703da003402f848901d602bc2e183e70722085c08a808a81d7003426d8b2701c3094c038809a80bf001400381ed02da136c03a8b8907c60f945b78c4500bd033e59980d2815f001400381ed042e02ae08a82ba8147028c31382be814722843118894813f29bc39281df154206c428f400d800e04540068007000a085c0f685d509ee07dc010808a801b0dcc26d8007000a085c0f6850105761224044800c800f001c66d8004808f012c01c802703b62e2200aca4f0a31001e0038047000a005404f804b007206241118373042a065c26d861700de0bdc0b9808f0319027e0038047000a0054244815f02b200e464f4007800e011c002801503222dfc02580390312088c1b9847509b601bc04f85a9014602bc07d80ab016e019c013815b10ce2b4407a830d0a3228742f880e1145e033c07540e188822e4433d40a3802a0014023804b000e136c1b980390312088c037809f09ee028c572823d03c2006c3ad40a3800a0054023804b000e064426d837300720624111806f013e16a45bf8215091216ec62280a3004e01cc071816f0176019c1ca87a11302041c08989490282062c10181250d3a179409d409f842a065c26d8bdd17760cdc12080a3013e311406f85a70c1e17e4188400781c2063c002801506e604140ad811f000e13dc0be8ae5158e08f45688049809228f2003c373002a136c0378007143e289c560844d025d047e02380e3000a03841b98015023e16ec622804b0072122405180bf07161e8412f8315003a01940ce411f831e056c08280e10c8609ac0cc40e1831e03ec1b980470096001401c801509b6078c0c384fb09f2088c03780e3029e056c08f80e101be12240b6837309b609341a38163188903860708a0c823f001459886430bda311405180bf072a047c506418f802a011c00280390912038c64f400d801a022e01f80c1064e240415388bb033a005c0454163875210ba023c04702b2026c0278073008e00540028163015609020b1c4db06e6026c023810500de058c027807302ae00540c78199800e28320c7c005007e0dcc26d848902da13dc12f8273047a09840e380be82c7011c0ac8047000a00541b984db09f613e40cc8197030e063c04d815b02ae01cc0278b6102c6094c0bc802703fe098404f82310b3e09743218cbe801b00345f3417389b60dcc30b8bdd17760cdc10a84db17320bdc12080a31a263112044ca6f04a20222023c4db0136058c0028015091200fc0238173042a327a09cc0750271063631680d282d7183c3f4416386e605745e5406f80de3184133412f825e240c31188e8825f187430d861511cd04864488881111209e444140f5901220cc1e4872281c318940c0407d806601f206fc3df18d102b601f807501420a5c5d440499a16284200ac00500920dcc26d80ad009620fc00a803f01c6056c07080ab016e037c0338b7f149d038600a80490096136c1b980ad02ba056c11680e100ca1fa407a8389076204ac2fd89e509fd03d6024804b01c201943f4801506e602b40ad82250242038c002803f017e183c2fd8be90b1a04bc68580f4825f04bc51e40e1802a012402584db06e602b40ad82250242038c002883f007e019c615830d03c219ac0dc81c3141a22e43128401030102b6024804b000a005407d837309b600fc0b684e5015a086c10a80ab016e02bc06f816300ce2dfc047814f02b6062c25181bb0a72165c0b5854d174203820c5c04b06e606b4186820c82d705c428581a9052e128c034855f16da1cac1e38830815b02b40028049011e038c00a81590316180c625803f034630ac0b5820304620a74594418b802a056c0ac8005007e0dcc024808f01c6012c0b6818b0396019410187e90d3a183c62580bf09e20eac0f080a90bfd) (ReplayFast.packedGroup 6 0x26e2076c3e901c6116c08a82f302ce050c09e8125011e03b41b8812f027e05bc5da40ed80321aec4d84037943a02c42a780e31422023c5068133006e25e44dc8a5d13b600641ae83d5022e03f45258bf306e2197432d8af70d321ad454b837f072a0f1c1e28c4d017a217c09f8b7e806f04cc0588a11143a256404780e3006e187c0918113164623f407689a48227048c010c35d06e2116c07180370a5a2c1c3f689af0a4a0e541e28475078e044c652882d17420f5408b85bd0b920cd457b8c4d017a02ec2a6813f16fe00842398867061a218a091c019148a048c09bc525149904ce508808f026625e441089b8826702c4508854f1446023c099893d12860e6c0fd41338c3e2eca088c31d19620444556412f86e200dc0718167027a04fc5bf80bd0ad2327a088c3ad0752126424f86cd022217d2096c30d0a31048e01b81688163024c01180b1024628744b8812d05f625ca096c975058e0f3c220812d060a250a096c0e3006e332c0928137026610640e78cf912dd048e0588023000a25c4087c9770a5225ea06fc019190102c604780231422037c50e8461000a043c1ac80b0821f02c41ae89c28217118405840e78b9a02ac0e640df9422008c0028a1d01be039c5328b6b14b1039e01b80e3088200cc1ac8019147e052c1bf8a4503c61ad40768697060e032421440df9422008c00280df14ca14a453040df9422008c1ac8005015e03460198a3f0a52296a064c47517a102be01980c91375008e0118a1880c321f44ed40318046287450a803114ae25e422083591482052c1ca84b1181900c60118a1514ae297405789788047285450e810b0246284401180611236284402e8359119e14b403886b50d661a5c5518ab918760e540188a1308c20d4c08d810f17d6237c203814d07ae0edc2e4852501be286a018ca0300621184087406180ba3254488806d07361c9c0e286b509ce300a011ca1100460174068801913622914220809d025201844e8402386b201743438359125e2444073806d1826008a073c92f01ce2442091c0930217042c5c741198032283a085ca151422042c50e811912b103be29680ee82330464258839506b22fe208cc1230a5a02bc08c412380320d643b18a44823f0cbc19d856282331494089410b942a042c508411394b62fb452f410b92b2187c0a540ef92ee2fb43e640ed83aa33e2075c35f0d0103a61cd8b571511008e273802281cf0114036835f1512008c35f87f281c3006451640df8a9a0dcc42885ed047a005c32140d78c1e320c060401188c2174400840d387420e7c12c40cf942214ac06740d1803224ba067c005143503264068a5e810b021438340af80662e4a035c06b154619a4286876881570d441a283d907ae311427f406f8b4601ba054c33b19a9029e5da80c880f7121c03d409f8d360012045c371041d020623f827080cf09242b5406588fe2e02027c35113c50136091840a8093111c5e7403992fa005a00fcbb3130900366758392800b0014096400987221532003cb0712fd00160028007001a0dcc24d8d070b2e136c41f848702da007c10785f116321344378856500122e542a6401f86e6136c24d883f1a0e121c382816d17b6087c678862d193202a40e98b1907561652006c00709b6001424384ff066e0dcc24d8d07107e05b4006820f0be217dc58c84d10de206bc0048319075200e42c0400d800e136c002848709fe0cdc5ac83730936341c41f816d001a17b400f81ad1302183c01cc03f052d007e24d8373009e013418c860f02fe13442c1857f04620eac2a6400d86e6126c41f85ff0a92150c0d98373093620fc027804d06322324307822902fe3302003c007003e091c002800d0b82174c00d83d502da15341cf8b9e801b001c1a88005003e091c00e801b001a345c0b684db139e2fc413380df07aa1154201885517e200e40ab814f05fa2c7c6258d0f0102068a00fc00d000a001c0b6801f0092174c2e0854d007205640af8c628093001c00f83510092017e0ac8165081101260038005003e05b4543815902ca084a00fc00d000e01242e9800502da17042a6801f003600e40fc404b844e06b2024c0070092007c1a382dc8093001c1a884db09fe0014244801f0b0a1f94024401f800a00341b9804b000e0d4426d816d13c62c9c1ec83d7188a0b242838a87003e05fc032816a803f0f641eb8c45003e086c1d08578803f0f641eb8c4500722b742c685b50346089c112801e802f185c069400d801a017c00384db06a2005c2e984fe802f00140f7800706a205b400b405f81da001a00bca8704a6026a006c0050912001c0b68a87000e0d440708cba800f00140068007002e0342023c38d10cd005e002800d002e001c0f68ac300be019c02382ed014e136c0af809518962c9c09e801b15c5011e00280470116072c1b9804b011e136c04a8b270036027c2e18c450752035c106842501a5011e002816d091204e40f6808b0306136c28285c3008e0d1c078826f0565022e0f684db012a2c9c00e87f880cf001c00b800d00ce00141b982ed011e022a053c15f0dfd022e0f684db019e1412033c005000e07b400b8ac308ca001400381ed002e2b0c006848900be161c26d85050b86019c0c1804701132b4450e4067800e0014045800c80bf2b0402f4017800a00340038337066613dc05580170912)))) (q (q (ReplayFast.packedGroup 6 0x39c67f8a1d141e014c077403d822e01cc50b4023813a008c50c402b94ba24dc22f834d022e00ac4ed83db014a1d1c5238a4a805701040198129010a2e5c0158c2503c603f406d81bf16fa2892011c083004200dc1b4806d09b2022c011839b007a00cc50a832d05ca03a408186950e6e24bc506807900d70be40508265015900f604180210116008c26c803700da25d417286950e6e2432011c0e301da029c0118a1309b201c401b83690a16117c1a6811701de03e401e8a1d0886179c507836b0636023403588f681f3187c06a8b070cb20e545e38c7e8047038c07680a709b201c41b4893108be0d3408b80ef125e0dac18d80a50292245c0118a1c81df01b454486a30d2e19fc5968a9681db00dc50a40e38a42285a070c45f069a0e1201ec46305e60d3408f8563002223440a483450986131c6378a86806f027401b839b010625640198021152e1a7c32b80e3006e256461a808b056100de01e80e108b2020c0108959011600dc67f8a1308a2283a070c08312b2022c070839b0066008454b869f0cae246c071c0410dd62c1c02c870301f6040c0f180db037e098a070c08312b200f401080cf0082284c06fc03308b20f541a68117105a1d1c1ca8653160e016438181e3181a02c606d80b0819f022c48d403d811600f2054c345015101ee067807a8193032468340d7819e2f72062cd110009026e4218004810f0b44002406580ca33f201bc17106d2026c22c8037126a296c1a683d50e8e194c33180c4806f11642a78087142627241ea89cf0f9e28341ca803681ab187c38340878a422862035caef0bfa167c2014021804201c4043836912b2284c04c8a15079e246c39b806b0d29024e57c8cfc810f00840538a130a9e30d44e4404d94061bac07f82a88043008406b84ad014e117c06a809319fe021c50780df03c6013466440df960e1c1c57883bd0379021e22f834d13fe021c228874707b6018a049c0a7022e27b40498a1880c32d4c228886514c6049414980608127079c04940d78042029c06a89ed16e2285a069ca611492034c54483db0e8e1a8a06ac0991235034e5308a4905262762031c9ff138e0a4c502402b80562d22010c02100ae026a010c02100c5033e1a7800481930dbc00240a792b2027604b807081270da403684d9157213cc34a85a91a0219a2046c03f022e0e7c04680d70f0e0ec410a8217045a035417b8166811b0c5418980130932034a00cc0190a6d022e04c802080e7039c2938a1c80e30064508406380322482011c3690886008a02ec37107aa08e2029c32b06c1008e1e9802280330df4010801880930c34216403b859a059a018c49b06e62d1460783b0804701b426c86c717f9006648d80490046006450e806301be0df41478a6300821114465809d0d6a1adc09486970caa00ec4ed402380621154011829500c5008e00c8a1d0092226200cc60106fa012401880630046046c1a9846106fa01741ea8c9d098a038400c8371014e2bdc03883d506a60dc411c8ad901a611bc23681f5040a022c58c805318d9018e1be8049171d006600c813714950126024837d01910126018804900c60df4002811b17162c7450b8529036e03e2031c08d00930124018806306fa03241be8005021e0d4423085cd021604244ba8943158a24f2031c049003200c4031896f06fa001400c8a4d021e042c171406386fa00c4064811706ea01cc1a8837d08c217340e68b1d194a0d145ad80d308d62d92024c04900620f541be80050236327404681cd072a024c50e8c3b0d3232b2024c031139e28341ea835106fa001441681170a9e0e540e68a1d0a5625ec4ee803781fa1ba2018ca13006e00c40178049147d00de018802f00c61a1c1be805d06520d741478309088e1b0429785a90b5e287401b8b3080c70df402e802f00c500c6018837d000a00bc0468063812628fa024c37d06ba0d64031403181de012450e802f06fa00c44b98975073610fc06785aa806303bc017803114b230640a586b50d2e0c0c07184ed14b9038e1be80490193033c50e403181de032463b8030819300bc077837d000a043c51f404981c603bc1be8005021e00bc07680490d0e296460c814b0d6a078c34b80c90605043e1ad835914c90126506802f0092284a077c37d01c6001401780ef01db03b44b940ef94260df40718005005e28fc1ad854f0dd603fc4ee40ed992e25ea071c37d171d0126081804881c30d4c08d8855193a01c41bb825701c205da01dc03b0d0903861a98071047613841b9811b193a115442a817b04ae0ea40da40318e4e00c453140df86fa14bc011403186fa14bc018409386ba024a068c26510b102c60df8b7c815f199c648409386b626ea047c9810c1e0a5a010c08f019e0082047c021011e295c04980af17da2262057c6011a16299a049ca1101c2023e508852f0043024c010403785e62832010ca1d1422008400280b1011e037c01b810f160602bc1ad80d081bf00644d8896f06ba00cc58180de806f0dc422d8110804302c450e845b01c6284401b811505e6059c09e8143003203b40108a5d1496174408f813f1662029a010c019004203bc4b7402181c6116c08a82f302ce050c09e8119011e0dc409f80e31646008447e8113134900861b8813f01c614b401089f90227312c0f440ed81c6116c08a82f302ce049404780ed0d76) (ReplayFast.packedGroup 6 0x260402380fb016e06740df8b911682242a023c85900ea041c506804714460292029c0110ada00ac041800506de02c42e7808701320c8c016803d0082120c2dd84db0a9a0d1c03a84750b522dcc186851b035a06c4506808f01f6055c02980f50876275c0198932811f023c506800310ea040c052c0fd13a9023e6868875008f288c4b9403d800a021c04c80610be616ec2e7856d06460104002834f09b60dbc11c856d09f200fc241808f0046153442c8b0f008d00b6008802b0162021c00280990646020c08b85d90ba61704016809b007a31ec0f9839f02da153201ec5c10ba61734002836f09b60d3c11c83d7015212842a6402d8b82174c2ec85cd010e001404c8323005a1f3c020839f188900b61eb80a908d61532008c02b0162021c002809906460dbc1a784db0106035c27f81e308ea004403c803d01f6041408a815702b2029456881f300de00b45138197030224b4326873e814b021c002836f069e136c11c80a904da151c186803f0912061c43381e1001100f626d8005069e0dbc06b84ff002201e401e815f014900f626d8005069e0dbc06b84ff002201e404c803d00ea2b4403f81e10db601440f680aa80ff002c00d8a8f0ef203040cb88c500d70fc4035403d802200141a784db09fe0dbc11c803d09b600141b780d7069e13fc0088239010e026419180790152128c18680d110ce037407281510cde315c03f826d028e02b203fc005069e136c1b7823901520c3c27f846b094600fc2448223001201bc11885f900fd03460f68b350db609b413080d110cd01e632382f305ea05640af866f0ac202f411c803d8ae62c4a008c005069e136c27f808701320c8c08b8ca518f20e841a38011015200f403c4011822e001463c83d9068e0d3c26d84ff01ae0dbc00881f3007e120c0c380088163056c05840cf933a11e44ab40a5800a0dbc26d8617015e2cd436d897d0376146423580a4816300ac002846308be0dbc1a784db010602c404d84ff02c2033c0698561017a08e406ac56f1625034e15681f2819f00fc0868cd3017a02ec570801b047902c6002846308be0dbc26d838302c202bc09a86db054e02f40d6857509421232057c00506de0d3c01f8489193e085c0cb80d715ca07845bd823c815b136c002836f018a06ec28c84a1010a123406b857504160adc0f9407f81ae01fc055c197144e087409040a783da0aca052c1310ede02f2051c005069e235404f85f1004e01ca036ca751816264a035c0a31439018e002836f069e136c26184c7019220fc67884fe80c3136c002836f00e6009c02dc0170c8901660f98005069e136c27f8c0901320c8c231836f05e6191c2b3848d028a162a022c84b0089015e002836f09b6146441f8b3280a72e444b9405189de3194062404d8c52011626180c8804f171c002836f09b618a42c580c50376333a004c239011e06b41878009004d0106002836f09b607cc04d8085091a06b42a58174807b00141a784db06de02ac11c4037946e273410c8a2a805701c404b802a80670f440808ca080630ddc2f885cb007a1b8a017c36700da24344b788d301d62a2435384d70d92075c20b402b80e200ac22c80cf12b20dbc018802f1496114401b8032805f00c45918041005e016c026402f88b200bc1b7869f0d521cdc54b8a4506c62a7c32881a68083010422880df13fd00c6018854f13b6011461a8a5c808b1164020834d01be33445038b7114cd00c65918031009a116402d869f157e1cdc2148a5b08ea1bf46688b8d00a2016458c403188b20d3466880a50082037a015c0cf12b201c4018802f00ae011452580a714c60d8c1f480610056281a022cb23008a27fc50280630f8a0fd450186a308be0d346634045808a016c34f86a90e6e29141fa8a58808b117c1a680450d3e2afc54b80d3072a1ee401f8117194a014c20283d7150e17142b2861f0da22bc2018c0cf12b2015c038806b015a281c5b8803114cd02b6035802f164628140568a0307361cdc5d9843b079e1a5436084e918fd02b622f834d19a2029623b8ac90c9901ae02b80a514c60d9c01586eb01fe040c4ed806b14490296052805b0d3e1cdc509405b805e010432f86570e0e03545f98b2f00b6078c07d80b0814b00bc22f834d19a20294331865b0d2e1c1c06a81e3023a2ce2052c0450d3e2afc53081eb014a2762022c02f0082197c32b870701aa2cbc02d81e3023a02c2018c31b008a00c42a28b46808b0c6c153849b171a076426740338066292c52e8a1d06c601141cd8b3708921a540d586a10df2276a053ca4b14ba03a453140a1822a2fea01bc36f006d02761b7849b06360c4c28c8c0f16c5008e03a802304bd023606d8395078e03d2045c427025901260248518810b15b403cc46b091901de20e842710cd012e025858880e700141b784db0a320d3c27f86430c7a130412a82d880b317ec19a836f070205744f24053875e0334631403d83762bfa01bc5f108ae08dc5a583450d5202bc219402387c60f946228bd28043020c011803d014e01dc0108033073600dc02087370dd21a7c0818657141a1c0c02c81bf01b61bfa01bc03d0736029c019808300ee00841f4803701d2022c029807900ea028448f87df048500de01b807101322492029c6c3168500f6509802300e20d3c04180a700ee008401b836908be033c08b8a15007a)) (q (ReplayFast.packedGroup 6 0xc57c84fe800f091c002834f09b60dbc11c845911aa0b2c2f8816f00e606ec17a82ef02b2057c06a81310db1000601580050006136c1b780830002004c00e86fd010200440438007002a005c5688029001a0e540f08b4f00ae25ac260809b03c62c1a006c34700ea002c00d802f02ae033400680251296019410e4029822e174c2e08ad718f50056003802b0022021c002836f0006000400986fd068e0d3c26d808301ae13fc0f18487098207cc064883f035a04542ff822f18f215240f083b5051a252c0af83f115a201b2003c02b00220014001836f0002007404080130dfa0d1c03a800b0036136c04180150b9e17342dd85c700de005c32285f3005a0e5419f8029000e055c0a780b701b21c5427c8c9b03e500b61a3800b003600b40ab802f81ea00bc40983cb0e3900be04683c50e5d00b6012854c802f072400b4029800a0dbc26d81e3141e026c3a684750d2a0bfa003c075000e00a421d89490e960efc3a14029960e260c4a382931315001e03a87450f8620743ed8949074e09dc0034025817603345b94015800a0dbc1a784db01ae13fc323805f00f1004601580050006000400986fd0016006c1c1815b02c202ec19f8718800300ac002834f000602641b784db010608e41e6809d006a00442d4823d002a021c01680d504c2219c0ab80dd004a02a424e84c100aa026c00081e301a60304014802f17661cfc624402f805600141a7800309b60dbc11c809d00220054043802d004a035401a886702ae08f413081510152130404d802f01e6078c0368037088629c4605898a805f0a8427780c4804b00ac00a8005069e136c1b782390006027401a8011005a0354433815f01ca03740ab823d04c2020c02d85cf0b8e17cc0178859093a146c012803f016607cc07b8a0c805f136c002836f10b22dbc55a8080805b00ac002834f09b60dbc11c85cd0152125c0274015805600141b7834f002208f42d484db0472000c04e83cd0872117c23180d504c202a424b802302c202f405d857100522dbc00a4023820a04540934015989200da008c02b000a0d3c26d836f0472000c06b84ff090e004404384c101520a1c3234011805600141a784db06de08e4001802b000a0d3c26d84ff090a11fc22f8b6f0872035c0f1802b000a000c26d809d079a02641b78037176600bc4ba40038056136c002836f069e020c001845911aa026419180110036002c1a380490bee17c400a80230066045c01640338ade03c43d08b4f085e26040a8813d014208c2016c00506de11641a788d509b60d1c0248013073e00b42b080670412316c21588fa805b273c002836f08b20d3c46a84db068e012457585f1003a002c0af8151016a2b4458f8a27061a09f428d81ad09f207cc0d881a2804700540028459069e235404c832306de136c1a380490be217dc005801b0f9e008c0ab82af017d008e005801b017600660af8088802b001422c834f11aa0264191836f09b60d1c02485f101ae13fc00a85730032045c0a787a1085d0066002834f09b613fc2b9845911aa0264191836f009217c442a86db0f4230cc0574015868e002c00d87cf002a04540ab8cd903e50056005801b0176057c03f4011800a11641a788d501320c8c26d836f0472017400c80d5002a022c0dc80108033001426d834f06da116446a8099064601741b7823909fe00640ab8c5f002b01dc00a401989b600141a7836f08b2035c46a80990646017427f80790472025436d800508b20dbc26d8019001e02f430b82a28033001422c834f11aa0264191815f015a17ec454801193022162001c0b1002200b4011803b0006006408a815719a600ca00cc003004600ec034802b0136078c0168011016200141b784db010600341ca81e1169e00e40f68ad1160e033a006c0750016006c06080bb02be0ab4568821d0e81000e01580230136004401d80690026006c01680b1010e001404c832309ca008404186010b9e07cc0b8800d02ae053c0ac86450be600cc09580b713020364118823300ea000c00c84b70dbe1ecc58084a8807b01f44b0403380ea002c00d802b013616a4043800501320c8c43380f5017e0c341758539147210ec51089eb006624e2006c02b0162021c00280990646008c04d803b0022173c0f9816d0b8e16ec0348075003a002c0f1802d0a9a00341ca812b130200f42b0810705d6252445380cb08762c1c4b0403d91760652006c075003a002c009801b01820034175830d0a72229c3a0403b8056008c04d802d002202c4043800501320c8c1b7834f09b6020c11c803b01520c3406a886702ae00b4008802b000a0dbc1a7823d09b608e413080230136020c058803b010e026419180a9061e0004186886701ca031c060802903ba21ac46283cd0b5228742248c48800300fc0f6800119a6030201dc00506de0d3c11e808701320c8c2e785c700120102007c03b10cd0026002834f09b60dbc11c803f02da00240c28ab7001d008e0168011005602c4043800501320c8c041856d007a008c0288047010a015c020405182b20222023c075015e057c568804715ea334c10e8a991295011e2e18051014d008e27c84db000a0dbc1a78239047a02a41308ae5010a045401f821700462c3c060403d802215b401584f908ea00b40588087000a0264191808300c2173c2f9803d0016007402080530256) (q (ReplayFast.packedGroup 4 0x118c12d8c891626008c05e4003800a0d3c26d836f0472035c27f856700062c4c00380870132131c673809f0146018445b8323017a17b4004810504d9001e002834f09b611642318cbf097e02a2001c005069e136c27f856701ae0dbc11c845f07aa038465283d90132018c19185b500120162000c02b09b600141b780830006000422c8007003a0d1c0188081001a00a4007856f0f4210bc0a98088801f0064017400d8106001c1a3802b000a000400184db006211641a7836f01ae13fc0f18487090a07cc4e7800d072a1e84217812502a6081c583896a801b001c01580050002035c001834f09b613fc24381f3022a273c22c81e301060d1c0188cff06de00bc0af8ad100d601b2003c02b000a000422c834f000633fc1b784db0472091c0218007001a0354007811502ae05645728077013623ac06181e3003e01b2007c02b000a0d3c26d836f04720004123800d01aa001c021800f02be02f41528ae0801f00ac002834f09b60dbc11c8001048e003406a800706da010c001845919fe003c06e80e5173606e40088ae50462127428d81b109a10046015800509b600041a7836d06de010c0018093005600342ea800300f60004002834f08b2136c1b78239048e035400780e5018e315c040824c801b00ac000800509b60d3c1b6836f0086) (ReplayFast.packedGroup 3 0x809100e100064d380010042286a000c02b0002025c0024001805600141b784db01060004001801b001600342b28007010e0024261804d00950036001800b003600040158005069e136c04180d709fe078c2b38007010e131c673809f0146162c45b80610ac202fc12a80a115d603ec08b8395007a28340c0843b1429001e002846304b61bc40ad80b880070004015800506de0d3c26d80830472000c2b2823d000e021c006824701462c4c022804d022a1bc43a980bc801b00ac0028001069e136c1b782390106000c11e8007010e018c004c027013d001e2b2845f08b2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20212 : (runProg 6 (evenMask 217) (s20212,get4 s20212 0) p20212).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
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
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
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
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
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
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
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
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6401 := (m.poolC false [20, 23] [24] 0 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6403 := (m.poolC false [20, 23] [58] 0 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [58] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h21 h24 h36 h38 h44 h56 h72 h74 h80 h85 h88 h98 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u16 := (R u80 Z777 80)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6401 u21 21) u24 24) u85 85) u88 88)
  have u89 := (R (R (R (R Z6402 u21 21) u24 24) u85 85) u88 88)
  have u59 := (R (R (R (R Z6403 u21 21) u24 24) u85 85) u88 88)
  have u123 := (R (R (R (R Z6404 u21 21) u24 24) u85 85) u88 88)
  have u34 := (R (R (R (R (R Z7568 u21 21) u24 24) u85 85) u88 88) u98 98)
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s20212 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4580 u36 36),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1194,(R (R Z7504 u24 24) u88 88),Z1194,Z1194⟩,Z2374,Z3264⟩,⟨⟨Z298,Z5115,Z298,Z298⟩,⟨Z1508,Z7805,Z1508,Z1508⟩,Z2571,Z3575⟩,⟨⟨Z681,Z5820,Z681,Z681⟩,(R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38),(R Z2801 u120 120),Z3876⟩,⟨⟨Z911,Z6988,Z911,Z911⟩,(R u72 Z2052 72),Z3093,Z4290⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4626,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u27 Z1371 27),(R (R Z7583 u21 21) u85 85),(R u27 Z1371 27),(R u27 Z1371 27)⟩,Z2415,(R u56 Z3281 56)⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z5175,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,Z1535,Z2632,Z3642⟩,⟨⟨(R u74 Z715 74),(R (R Z6810 u21 21) u85 85),(R u74 Z715 74),(R u74 Z715 74)⟩,(R (R Z1866 u98 98) u108 108),(R u56 Z2860 56),Z4092⟩,⟨⟨Z932,(R (R Z7056 u24 24) u88 88),Z932,Z932⟩,(R u74 Z2162 74),(R u121 Z3144 121),Z4358⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4684,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u27 Z1401 27),(R (R Z7638 u24 24) u88 88),(R u27 Z1401 27),(R u27 Z1401 27)⟩,(R u44 Z2440 44),Z3313⟩,⟨⟨(R u74 Z510 74),Z5400,(R u74 Z510 74),(R u74 Z510 74)⟩,(R u27 Z1560 27),Z2676,Z3746⟩,⟨⟨(R u80 Z759 80),Z6899,(R u80 Z759 80),(R u80 Z759 80)⟩,(R u101 Z1898 101),(R (R u57 (R Z2929 u25 25) 57) u59 59),Z4154⟩,⟨⟨Z992,Z7164,Z992,Z992⟩,(R u44 Z2230 44),Z3192,Z4484⟩⟩,⟨⟨⟨(R u72 Z184 72),(R Z5014 u36 36),(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R (R Z1469 u21 21) u25 25),(R (R Z7678 u24 24) u88 88),(R (R Z1469 u21 21) u25 25),(R (R Z1469 u21 21) u25 25)⟩,(R u80 Z2477 80),Z3382⟩,⟨⟨(R u80 Z596 80),Z5656,(R u80 Z596 80),(R u80 Z596 80)⟩,Z1606,(R u101 Z2738 101),Z3829⟩,⟨⟨(R u80 (R u72 Z821 72) 80),(R (R Z6965 u21 21) u85 85),(R u80 (R u72 Z821 72) 80),(R u80 (R u72 Z821 72) 80)⟩,(R u37 Z1970 37),(R u57 Z2955 57),Z4226⟩,⟨⟨(R Z1041 u88 88),Z7372,(R Z1041 u88 88),(R Z1041 u88 88)⟩,(R u101 Z2317 101),Z3209,Z4532⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4594,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1328 u10 10) u25 25),(R (R Z7510 u24 24) u88 88),(R (R Z1328 u10 10) u25 25),(R (R Z1328 u10 10) u25 25)⟩,Z2379,Z3268⟩,⟨⟨(R u72 Z334 72),Z5125,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1512,Z7811,Z1512,Z1512⟩,Z2585,Z3613⟩,⟨⟨(R u80 Z701 80),Z5872,(R u80 Z701 80),(R u80 Z701 80)⟩,(R (R Z1788 u33 33) u36 36),(R Z2805 u120 120),Z3882⟩,⟨⟨Z918,Z7012,Z918,Z918⟩,(R u121 Z2093 121),(R (R Z3101 u108 108) u123 123),Z4304⟩⟩,⟨⟨⟨Z35,Z4644,Z35,Z35⟩,⟨(R u91 Z1381 91),(R (R Z7597 u21 21) u85 85),(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2421,Z3291⟩,⟨⟨(R u74 Z488 74),Z5190,(R u74 Z488 74),(R u74 Z488 74)⟩,Z1542,(R Z2644 u123 123),Z3651⟩,⟨⟨Z739,(R (R Z6815 u21 21) u85 85),Z739,Z739⟩,(R u37 Z1879 37),(R u56 Z2865 56),Z4100⟩,⟨⟨Z936,(R (R Z7099 u21 21) u85 85),Z936,Z936⟩,Z2207,Z3158,Z4424⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4692,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u91 Z1421 91),(R (R Z7656 u24 24) u88 88),(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R u44 Z2447 44),Z3317⟩,⟨⟨(R u27 Z531 27),Z5431,(R u27 Z531 27),(R u27 Z531 27)⟩,(R u27 Z1571 27),Z2688,Z3754⟩,⟨⟨Z768,Z6927,Z768,Z768⟩,(R u101 Z1903 101),(R u121 Z2940 121),Z4172⟩,⟨⟨(R Z1014 u24 24),(R (R (R (R Z7320 u21 21) u24 24) u85 85) u88 88),(R Z1014 u24 24),(R Z1014 u24 24)⟩,(R u44 Z2239 44),Z3196,Z4496⟩⟩,⟨⟨⟨Z194,Z5026,Z194,Z194⟩,⟨(R (R Z1495 u85 85) u89 89),(R (R Z7683 u24 24) u88 88),(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,(R u57 Z2499 57),Z3403⟩,⟨⟨(R u80 Z608 80),Z5736,(R u80 Z608 80),(R u80 Z608 80)⟩,(R (R Z1631 u16 16) u24 24),Z2762,Z3837⟩,⟨⟨Z830,(R (R Z6969 u21 21) u85 85),Z830,Z830⟩,(R u37 Z1974 37),(R u121 Z2975 121),Z4250⟩,⟨⟨Z1115,Z7387,Z1115,Z1115⟩,Z2329,(R Z3233 u59 59),Z4546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4604,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1344,(R (R (R (R Z7570 u21 21) u24 24) u85 85) u88 88),Z1344,Z1344⟩,Z2389,(R u56 Z3272 56)⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z5136,(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨Z1516,Z7845,Z1516,Z1516⟩,Z2594,Z3619⟩,⟨⟨Z707,(R (R Z6736 u24 24) u88 88),Z707,Z707⟩,Z1811,(R u56 Z2813 56),Z4050⟩,⟨⟨Z924,Z7025,Z924,Z924⟩,(R u121 Z2109 121),(R u57 Z3106 57),Z4320⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4654,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R Z7607 u21 21) u85 85),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,Z2431,Z3297⟩,⟨⟨(R u74 Z498 74),(R Z5379 u36 36),(R u74 Z498 74),(R u74 Z498 74)⟩,Z1546,Z2651,Z3666⟩,⟨⟨(R Z747 u16 16),(R (R Z6823 u24 24) u88 88),(R Z747 u16 16),(R Z747 u16 16)⟩,(R u101 Z1890 101),(R u56 Z2876 56),Z4112⟩,⟨⟨(R u91 Z967 91),(R (R Z7109 u24 24) u88 88),(R u91 Z967 91),(R u91 Z967 91)⟩,(R (R Z2219 u108 108) u123 123),Z3179,Z4448⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4722,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u91 Z1425 91),(R (R Z7661 u24 24) u88 88),(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2463,Z3351⟩,⟨⟨(R u91 Z554 91),Z5452,(R u91 Z554 91),(R u91 Z554 91)⟩,(R u91 Z1585 91),(R Z2695 u120 120),Z3780⟩,⟨⟨(R u80 (R u72 Z808 72) 80),(R (R Z6947 u24 24) u88 88),(R u80 (R u72 Z808 72) 80),(R u80 (R u72 Z808 72) 80)⟩,(R u101 Z1939 101),(R u57 Z2947 57),Z4188⟩,⟨⟨Z1029,(R (R Z7334 u24 24) u88 88),Z1029,Z1029⟩,(R u37 Z2285 37),Z3200,Z4508⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),(R Z5078 u36 36),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1500,Z7782,Z1500,Z1500⟩,(R u121 Z2529 121),Z3508⟩,⟨⟨Z640,Z5752,Z640,Z640⟩,(R u80 Z1644 80),Z2771,Z3860⟩,⟨⟨Z883,(R (R Z6974 u24 24) u88 88),Z883,Z883⟩,(R u101 Z1995 101),(R u121 Z2979 121),Z4268⟩,⟨⟨Z1141,(R (R Z7492 u21 21) u85 85),Z1141,Z1141⟩,Z2348,Z3245,(R Z4556 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4616,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u74 Z1352 74),(R (R (R (R Z7575 u21 21) u24 24) u85 85) u88 88),(R u74 Z1352 74),(R u74 Z1352 74)⟩,Z2404,Z3277⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z5146,(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,Z1528,Z2623,Z3635⟩,⟨⟨(R u80 Z711 80),(R (R Z6793 u21 21) u85 85),(R u80 Z711 80),(R u80 Z711 80)⟩,Z1817,(R Z2853 u120 120),(R Z4082 u36 36)⟩,⟨⟨Z928,Z7029,Z928,Z928⟩,(R u34 Z2122 34),(R u121 Z3136 121),Z4342⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4668,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u27 Z1397 27),(R (R Z7619 u21 21) u85 85),(R u27 Z1397 27),(R u27 Z1397 27)⟩,Z2435,Z3306⟩,⟨⟨(R u74 Z506 74),Z5383,(R u74 Z506 74),(R u74 Z506 74)⟩,Z1550,(R u56 Z2660 56),Z3692⟩,⟨⟨(R u80 Z754 80),Z6874,(R u80 Z754 80),(R u80 Z754 80)⟩,(R u101 Z1894 101),(R u56 (R Z2884 u24 24) 56),Z4128⟩,⟨⟨(R u91 Z979 91),(R (R Z7115 u24 24) u88 88),(R u91 Z979 91),(R u91 Z979 91)⟩,(R u44 Z2224 44),Z3184,Z4470⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z4730,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u91 Z1429 91),(R (R Z7673 u24 24) u88 88),(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R u80 Z2470 80),Z3372⟩,⟨⟨Z560,Z5596,Z560,Z560⟩,(R u91 Z1592 91),(R u37 Z2703 37),Z3813⟩,⟨⟨(R u80 (R u72 Z817 72) 80),(R (R (R (R Z6959 u21 21) u24 24) u85 85) u88 88),(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,(R u37 Z1960 37),(R u57 Z2951 57),Z4198⟩,⟨⟨(R Z1036 u88 88),(R (R Z7339 u24 24) u88 88),(R Z1036 u88 88),(R Z1036 u88 88)⟩,(R u101 Z2310 101),Z3204,Z4524⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),Z5089,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1504,Z7789,Z1504,Z1504⟩,(R u34 Z2557 34),Z3564⟩,⟨⟨Z670,(R Z5776 u36 36),Z670,Z670⟩,(R u101 (R u65 Z1698 65) 101),Z2797,Z3866⟩,⟨⟨Z898,(R (R Z6979 u24 24) u88 88),Z898,Z898⟩,(R u101 Z1999 101),Z2998,Z4278⟩,⟨⟨(R (R Z1145 u85 85) u88 88),(R (R Z7497 u21 21) u85 85),(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,(R Z2354 u38 38),Z3252,(R Z4566 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4584 u36 36),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z1195 u85 85) u88 88),(R (R Z7506 u24 24) u88 88),(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,Z2376,Z3265⟩,⟨⟨Z300,Z5116,Z300,Z300⟩,⟨Z1509,Z7807,Z1509,Z1509⟩,Z2574,Z3579⟩,⟨⟨Z691,Z5850,Z691,Z691⟩,(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38),(R Z2802 u120 120),Z3879⟩,⟨⟨Z913,Z7003,Z913,Z913⟩,(R u72 Z2055 72),Z3096,Z4292⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4628,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R Z7584 u21 21) u85 85),(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,Z2416,(R u56 Z3282 56)⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z5176,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,Z1537,Z2639,Z3644⟩,⟨⟨(R u74 Z716 74),(R (R Z6812 u21 21) u85 85),(R u74 Z716 74),(R u74 Z716 74)⟩,(R (R Z1868 u98 98) u108 108),(R u56 Z2861 56),Z4094⟩,⟨⟨Z933,(R (R Z7082 u21 21) u85 85),Z933,Z933⟩,(R (R Z2164 u98 98) u108 108),(R u121 Z3149 121),(R Z4384 u36 36)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4686,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u27 Z1402 27),(R (R Z7640 u24 24) u88 88),(R u27 Z1402 27),(R u27 Z1402 27)⟩,(R u44 Z2441 44),(R Z3314 u120 120)⟩,⟨⟨(R u74 Z511 74),Z5403,(R u74 Z511 74),(R u74 Z511 74)⟩,(R u27 Z1564 27),Z2681,Z3749⟩,⟨⟨(R u80 Z760 80),(R (R Z6920 u24 24) u88 88),(R u80 Z760 80),(R u80 Z760 80)⟩,(R u101 Z1899 101),(R u121 Z2931 121),Z4158⟩,⟨⟨Z1003,Z7165,Z1003,Z1003⟩,(R u44 Z2233 44),Z3193,Z4486⟩⟩,⟨⟨⟨(R u72 Z185 72),(R Z5018 u36 36),(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R Z1470 u25 25),(R (R Z7679 u24 24) u88 88),(R Z1470 u25 25),(R Z1470 u25 25)⟩,(R u80 Z2481 80),Z3384⟩,⟨⟨(R u80 (R u74 Z602 74) 80),Z5661,(R u80 (R u74 Z602 74) 80),(R u80 (R u74 Z602 74) 80)⟩,(R Z1628 u24 24),(R u101 Z2740 101),Z3830⟩,⟨⟨(R u80 Z822 80),(R (R Z6966 u21 21) u85 85),(R u80 Z822 80),(R u80 Z822 80)⟩,(R u37 Z1971 37),(R u57 Z2956 57),Z4230⟩,⟨⟨Z1095,Z7383,Z1095,Z1095⟩,(R u101 Z2320 101),Z3210,Z4536⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4596,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1329 u25 25),(R (R Z7511 u24 24) u88 88),(R Z1329 u25 25),(R Z1329 u25 25)⟩,Z2380,(R u56 Z3269 56)⟩,⟨⟨Z352,Z5127,Z352,Z352⟩,⟨Z1513,Z7833,Z1513,Z1513⟩,(R Z2588 u98 98),Z3614⟩,⟨⟨(R u74 Z702 74),(R (R Z6718 u21 21) u85 85),(R u74 Z702 74),(R u74 Z702 74)⟩,(R Z1791 u33 33),Z2806,Z3883⟩,⟨⟨Z920,Z7022,Z920,Z920⟩,(R u121 Z2096 121),(R (R Z3102 u108 108) u123 123),Z4308⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4648,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u91 Z1387 91),(R (R Z7599 u21 21) u85 85),(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2427,Z3293⟩,⟨⟨(R u74 Z491 74),(R Z5353 u36 36),(R u74 Z491 74),(R u74 Z491 74)⟩,Z1543,(R Z2646 u123 123),Z3661⟩,⟨⟨Z740,(R (R Z6816 u21 21) u85 85),Z740,Z740⟩,(R u37 Z1885 37),(R u56 Z2867 56),Z4102⟩,⟨⟨(R u27 Z941 27),(R (R Z7103 u21 21) u85 85),(R u27 Z941 27),(R u27 Z941 27)⟩,Z2211,Z3172,Z4428⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4700,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u91 Z1422 91),(R (R Z7657 u24 24) u88 88),(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2449,Z3319⟩,⟨⟨(R u91 Z544 91),Z5432,(R u91 Z544 91),(R u91 Z544 91)⟩,(R u27 Z1572 27),Z2689,Z3756⟩,⟨⟨Z770,Z6928,Z770,Z770⟩,(R u101 Z1904 101),(R u121 Z2942 121),Z4178⟩,⟨⟨Z1018,(R (R Z7324 u21 21) u85 85),Z1018,Z1018⟩,(R u44 Z2242 44),Z3197,Z4502⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z5029,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R Z1496 u89 89),(R (R Z7685 u24 24) u88 88),(R Z1496 u89 89),(R Z1496 u89 89)⟩,(R u121 Z2516 121),Z3441⟩,⟨⟨Z618,Z5737,Z618,Z618⟩,(R (R Z1632 u16 16) u24 24),(R u56 Z2764 56),Z3854⟩,⟨⟨(R u65 Z859 65),(R (R Z6970 u21 21) u85 85),(R u65 Z859 65),(R u65 Z859 65)⟩,(R u101 Z1985 101),(R u121 Z2976 121),Z4252⟩,⟨⟨Z1138,Z7388,Z1138,Z1138⟩,Z2341,(R Z3234 u59 59),Z4548⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4610,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u74 Z1345 74),(R (R (R (R Z7572 u21 21) u24 24) u85 85) u88 88),(R u74 Z1345 74),(R u74 Z1345 74)⟩,Z2392,(R u56 Z3273 56)⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R Z5138 u36 36),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨Z1517,Z7846,Z1517,Z1517⟩,Z2600,Z3620⟩,⟨⟨(R u80 (R u74 Z708 74) 80),Z6745,(R u80 (R u74 Z708 74) 80),(R u80 (R u74 Z708 74) 80)⟩,Z1812,(R u56 Z2815 56),Z4060⟩,⟨⟨Z925,Z7026,Z925,Z925⟩,Z2112,(R u57 Z3112 57),Z4324⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z4662,(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨Z1394,(R (R Z7608 u21 21) u85 85),Z1394,Z1394⟩,Z2432,Z3300⟩,⟨⟨(R u74 Z499 74),(R Z5380 u36 36),(R u74 Z499 74),(R u74 Z499 74)⟩,Z1547,(R u56 Z2652 56),Z3689⟩,⟨⟨(R u80 Z751 80),(R (R Z6824 u24 24) u88 88),(R u80 Z751 80),(R u80 Z751 80)⟩,(R u101 Z1891 101),(R u56 Z2880 56),Z4116⟩,⟨⟨(R u91 Z971 91),(R (R Z7112 u24 24) u88 88),(R u91 Z971 91),(R u91 Z971 91)⟩,(R (R Z2220 u108 108) u123 123),Z3180,Z4458⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4724,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u91 Z1426 91),(R (R Z7662 u24 24) u88 88),(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2464,Z3352⟩,⟨⟨(R u91 Z555 91),Z5462,(R u91 Z555 91),(R u91 Z555 91)⟩,(R u91 Z1586 91),(R Z2696 u120 120),Z3784⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z6948,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,(R u101 Z1940 101),(R u57 Z2948 57),Z4190⟩,⟨⟨Z1030,(R (R Z7335 u24 24) u88 88),Z1030,Z1030⟩,(R u37 Z2291 37),Z3201,Z4512⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z5082,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1501,Z7784,Z1501,Z1501⟩,Z2537,Z3509⟩,⟨⟨Z665,(R Z5754 u36 36),Z665,Z665⟩,(R u80 Z1648 80),(R Z2778 u38 38),Z3861⟩,⟨⟨Z887,(R (R Z6976 u24 24) u88 88),Z887,Z887⟩,(R u101 Z1996 101),(R u121 Z2980 121),Z4272⟩,⟨⟨(R (R Z1142 u85 85) u88 88),(R (R Z7493 u21 21) u85 85),(R (R Z1142 u85 85) u88 88),(R (R Z1142 u85 85) u88 88)⟩,(R Z2350 u38 38),Z3246,(R Z4558 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4620,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u74 Z1353 74),(R (R (R (R Z7576 u21 21) u24 24) u85 85) u88 88),(R u74 Z1353 74),(R u74 Z1353 74)⟩,Z2406,(R u56 Z3278 56)⟩,⟨⟨(R (R u72 Z402 72) u88 88),(R Z5148 u36 36),(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,Z1531,Z2626,Z3637⟩,⟨⟨(R u80 Z712 80),(R (R (R (R Z6806 u21 21) u24 24) u85 85) u88 88),(R u80 Z712 80),(R u80 Z712 80)⟩,Z1850,(R Z2855 u120 120),(R Z4084 u36 36)⟩,⟨⟨Z929,Z7030,Z929,Z929⟩,(R u44 (R u34 Z2128 34) 44),(R u121 Z3137 121),Z4344⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4672,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u27 Z1398 27),(R (R Z7620 u21 21) u85 85),(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R u44 Z2436 44),Z3309⟩,⟨⟨(R u74 Z507 74),Z5387,(R u74 Z507 74),(R u74 Z507 74)⟩,Z1552,Z2662,Z3696⟩,⟨⟨(R u80 Z755 80),(R (R Z6888 u21 21) u85 85),(R u80 Z755 80),(R u80 Z755 80)⟩,(R u101 Z1895 101),(R u56 (R Z2885 u24 24) 56),Z4144⟩,⟨⟨(R u91 Z980 91),(R (R Z7116 u24 24) u88 88),(R u91 Z980 91),(R u91 Z980 91)⟩,(R u44 Z2226 44),Z3186,Z4472⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z4732,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u91 Z1430 91),(R (R Z7674 u24 24) u88 88),(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R u80 Z2471 80),Z3373⟩,⟨⟨Z565,Z5601,Z565,Z565⟩,(R u91 Z1596 91),(R u101 Z2729 101),Z3823⟩,⟨⟨(R u80 (R u72 Z818 72) 80),(R (R Z6960 u21 21) u85 85),(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,(R u37 Z1961 37),(R u57 Z2952 57),Z4202⟩,⟨⟨(R Z1037 u88 88),(R (R Z7340 u24 24) u88 88),(R Z1037 u88 88),(R Z1037 u88 88)⟩,(R u101 Z2311 101),Z3206,Z4526⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),Z5090,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1505,Z7792,Z1505,Z1505⟩,(R u34 Z2560 34),Z3566⟩,⟨⟨Z671,Z5789,Z671,Z671⟩,(R u101 (R u65 Z1703 65) 101),Z2798,Z3868⟩,⟨⟨Z901,(R (R Z6980 u24 24) u88 88),Z901,Z901⟩,(R u101 Z2000 101),Z3052,Z4280⟩,⟨⟨(R Z1146 u85 85),(R (R Z7499 u21 21) u85 85),(R Z1146 u85 85),(R Z1146 u85 85)⟩,Z2367,Z3257,(R Z4568 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4588 u36 36),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R (R Z1197 u85 85) u88 88),(R (R Z7507 u24 24) u88 88),(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,Z2377,(R u56 Z3266 56)⟩,⟨⟨(R Z322 u8 8),(R Z5117 u36 36),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1510,Z7809,Z1510,Z1510⟩,Z2578,Z3589⟩,⟨⟨(R u80 (R u74 Z698 74) 80),Z5851,(R u80 (R u74 Z698 74) 80),(R u80 (R u74 Z698 74) 80)⟩,Z1765,(R Z2803 u120 120),Z3880⟩,⟨⟨Z914,Z7008,Z914,Z914⟩,(R Z2058 u120 120),(R (R Z3099 u108 108) u123 123),Z4296⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4632,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u91 Z1379 91),(R (R Z7585 u21 21) u85 85),(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2418,Z3283⟩,⟨⟨(R u65 Z443 65),Z5180,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1539,(R Z2641 u123 123),Z3645⟩,⟨⟨Z724,(R (R Z6813 u21 21) u85 85),Z724,Z724⟩,(R Z1869 u108 108),(R u56 Z2862 56),Z4096⟩,⟨⟨Z934,(R (R Z7083 u24 24) u88 88),Z934,Z934⟩,Z2170,(R u121 Z3150 121),Z4394⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4688,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u27 Z1403 27),(R (R Z7654 u24 24) u88 88),(R u27 Z1403 27),(R u27 Z1403 27)⟩,Z2443,(R Z3315 u120 120)⟩,⟨⟨(R u27 Z518 27),Z5405,(R u27 Z518 27),(R u27 Z518 27)⟩,(R u27 Z1566 27),Z2682,Z3750⟩,⟨⟨Z764,Z6924,Z764,Z764⟩,(R u101 Z1901 101),(R u121 Z2933 121),Z4162⟩,⟨⟨Z1005,Z7170,Z1005,Z1005⟩,(R u44 Z2235 44),Z3194,Z4490⟩⟩,⟨⟨⟨(R u72 Z186 72),Z5021,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1476,(R (R Z7680 u24 24) u88 88),Z1476,Z1476⟩,(R Z2482 u108 108),Z3385⟩,⟨⟨(R u80 (R u74 Z603 74) 80),Z5691,(R u80 (R u74 Z603 74) 80),(R u80 (R u74 Z603 74) 80)⟩,(R Z1629 u16 16),Z2753,Z3832⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R (R Z6967 u21 21) u85 85),(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,(R u37 Z1972 37),(R u121 Z2973 121),Z4242⟩,⟨⟨Z1112,Z7384,Z1112,Z1112⟩,(R u101 Z2322 101),Z3211,Z4542⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4598,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1330 u10 10) u25 25),(R (R (R (R Z7567 u21 21) u24 24) u85 85) u88 88),(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,Z2381,Z3270⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R Z5128 u36 36),(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨Z1514,Z7834,Z1514,Z1514⟩,(R Z2591 u98 98),Z3615⟩,⟨⟨(R u74 Z703 74),(R (R Z6719 u24 24) u88 88),(R u74 Z703 74),(R u74 Z703 74)⟩,Z1799,(R u56 Z2810 56),Z3884⟩,⟨⟨Z921,Z7023,Z921,Z921⟩,(R u121 Z2102 121),(R (R Z3103 u108 108) u123 123),Z4312⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4650,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u91 Z1388 91),(R (R Z7602 u21 21) u85 85),(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2429,Z3294⟩,⟨⟨(R u74 Z495 74),(R Z5375 u36 36),(R u74 Z495 74),(R u74 Z495 74)⟩,Z1544,Z2647,Z3663⟩,⟨⟨Z742,(R (R Z6817 u21 21) u85 85),Z742,Z742⟩,(R (R u37 (R Z1888 u33 33) 37) u38 38),(R u56 Z2871 56),Z4104⟩,⟨⟨(R u27 Z945 27),(R (R Z7104 u21 21) u85 85),(R u27 Z945 27),(R u27 Z945 27)⟩,Z2214,Z3174,(R Z4432 u36 36)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4704,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u91 Z1423 91),(R (R Z7658 u24 24) u88 88),(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R u44 Z2452 44),Z3322⟩,⟨⟨(R u91 Z548 91),Z5441,(R u91 Z548 91),(R u91 Z548 91)⟩,(R u91 Z1580 91),Z2693,Z3764⟩,⟨⟨Z776,Z6931,Z776,Z776⟩,(R u101 Z1933 101),(R (R u121 (R Z2945 u89 89) 121) u123 123),Z4182⟩,⟨⟨Z1019,(R (R Z7326 u21 21) u85 85),Z1019,Z1019⟩,Z2276,Z3198,Z4504⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z5033,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R (R Z1498 u85 85) u89 89),Z7771,(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,(R u121 Z2519 121),Z3463⟩,⟨⟨Z619,Z5750,Z619,Z619⟩,(R u80 Z1635 80),(R u56 Z2766 56),Z3858⟩,⟨⟨(R u65 Z866 65),(R (R Z6971 u24 24) u88 88),(R u65 Z866 65),(R u65 Z866 65)⟩,(R u101 Z1986 101),(R u121 Z2977 121),Z4256⟩,⟨⟨Z1139,(R (R (R (R Z7489 u21 21) u24 24) u85 85) u88 88),Z1139,Z1139⟩,Z2342,Z3239,Z4550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4612,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u74 Z1347 74),(R (R (R (R Z7573 u21 21) u24 24) u85 85) u88 88),(R u74 Z1347 74),(R u74 Z1347 74)⟩,Z2401,(R u56 Z3275 56)⟩,⟨⟨(R u72 Z392 72),Z5141,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1518,Z7849,Z1518,Z1518⟩,(R Z2616 u59 59),Z3632⟩,⟨⟨(R u80 (R u74 Z709 74) 80),(R (R Z6766 u21 21) u85 85),(R u80 (R u74 Z709 74) 80),(R u80 (R u74 Z709 74) 80)⟩,Z1813,Z2824,Z4062⟩,⟨⟨Z926,Z7027,Z926,Z926⟩,Z2117,(R u57 Z3118 57),Z4328⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z4664,(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨(R u27 Z1395 27),(R (R Z7611 u21 21) u85 85),(R u27 Z1395 27),(R u27 Z1395 27)⟩,Z2433,Z3302⟩,⟨⟨(R u74 Z501 74),(R Z5381 u36 36),(R u74 Z501 74),(R u74 Z501 74)⟩,Z1548,(R u56 Z2654 56),Z3690⟩,⟨⟨(R u80 Z752 80),(R (R Z6825 u24 24) u88 88),(R u80 Z752 80),(R u80 Z752 80)⟩,(R u101 Z1892 101),(R u56 (R Z2881 u24 24) 56),Z4120⟩,⟨⟨(R u91 Z973 91),(R (R Z7113 u24 24) u88 88),(R u91 Z973 91),(R u91 Z973 91)⟩,(R (R Z2221 u108 108) u123 123),Z3181,Z4464⟩⟩,⟨⟨⟨Z139,Z4726,Z139,Z139⟩,⟨(R u91 Z1427 91),(R (R Z7663 u24 24) u88 88),(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R u80 Z2465 80),Z3353⟩,⟨⟨(R u91 Z557 91),Z5587,(R u91 Z557 91),(R u91 Z557 91)⟩,(R u91 Z1590 91),(R Z2699 u120 120),Z3786⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z6950,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,(R u101 Z1941 101),(R u57 Z2949 57),Z4192⟩,⟨⟨Z1031,(R (R Z7337 u24 24) u88 88),Z1031,Z1031⟩,(R u101 Z2304 101),Z3202,(R Z4516 u36 36)⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z5083,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1502,Z7786,Z1502,Z1502⟩,Z2541,Z3510⟩,⟨⟨Z666,(R Z5771 u36 36),Z666,Z666⟩,(R u80 Z1651 80),Z2784,Z3862⟩,⟨⟨Z894,(R (R Z6977 u24 24) u88 88),Z894,Z894⟩,(R u101 Z1997 101),(R u121 Z2981 121),(R Z4274 u36 36)⟩,⟨⟨(R (R Z1143 u85 85) u88 88),(R (R Z7495 u21 21) u85 85),(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,(R Z2351 u38 38),Z3247,(R Z4560 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4622,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1355 u89 89),(R (R (R (R Z7577 u21 21) u24 24) u85 85) u88 88),(R Z1355 u89 89),(R Z1355 u89 89)⟩,Z2411,(R u56 Z3279 56)⟩,⟨⟨(R (R Z429 u10 10) u25 25),(R Z5154 u36 36),(R (R Z429 u10 10) u25 25),(R (R Z429 u10 10) u25 25)⟩,Z1532,Z2627,Z3639⟩,⟨⟨(R u80 Z713 80),(R (R Z6807 u21 21) u85 85),(R u80 Z713 80),(R u80 Z713 80)⟩,Z1854,(R Z2856 u120 120),Z4086⟩,⟨⟨Z930,Z7033,Z930,Z930⟩,(R u44 (R u34 Z2131 34) 44),(R u121 Z3138 121),Z4346⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4676,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u27 Z1399 27),(R (R Z7629 u21 21) u85 85),(R u27 Z1399 27),(R u27 Z1399 27)⟩,Z2437,(R Z3311 u120 120)⟩,⟨⟨(R u74 Z508 74),Z5390,(R u74 Z508 74),(R u74 Z508 74)⟩,(R u27 Z1554 27),(R u56 Z2665 56),Z3743⟩,⟨⟨(R u80 Z757 80),(R (R Z6889 u24 24) u88 88),(R u80 Z757 80),(R u80 Z757 80)⟩,(R u101 Z1896 101),(R u57 Z2915 57),(R Z4150 u36 36)⟩,⟨⟨Z985,Z7149,Z985,Z985⟩,(R u44 Z2227 44),Z3187,(R Z4476 u36 36)⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),(R Z4911 u36 36),(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨Z1446,(R (R Z7675 u24 24) u88 88),Z1446,Z1446⟩,Z2475,Z3375⟩,⟨⟨(R u80 (R u74 Z592 74) 80),Z5606,(R u80 (R u74 Z592 74) 80),(R u80 (R u74 Z592 74) 80)⟩,(R u91 Z1597 91),(R u101 Z2732 101),Z3827⟩,⟨⟨(R u80 Z819 80),(R (R Z6962 u21 21) u85 85),(R u80 Z819 80),(R u80 Z819 80)⟩,(R u37 Z1962 37),(R u57 Z2953 57),Z4206⟩,⟨⟨(R Z1038 u88 88),(R (R Z7341 u24 24) u88 88),(R Z1038 u88 88),(R Z1038 u88 88)⟩,(R u101 Z2313 101),Z3207,Z4528⟩⟩,⟨⟨⟨(R Z272 u38 38),Z5091,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1506,Z7794,Z1506,Z1506⟩,Z2563,Z3572⟩,⟨⟨Z679,Z5793,Z679,Z679⟩,(R u101 (R u65 Z1704 65) 101),Z2799,Z3874⟩,⟨⟨Z906,(R (R Z6981 u24 24) u88 88),Z906,Z906⟩,Z2011,(R Z3074 u59 59),Z4284⟩,⟨⟨Z1148,(R (R Z7500 u21 21) u85 85),Z1148,Z1148⟩,Z2368,(R Z3258 u123 123),(R Z4572 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z4592,(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨(R (R Z1198 u85 85) u88 88),(R (R Z7509 u24 24) u88 88),(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,Z2378,Z3267⟩,⟨⟨(R Z323 u8 8),Z5124,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1511,Z7810,Z1511,Z1511⟩,Z2580,Z3591⟩,⟨⟨(R u80 Z700 80),Z5854,(R u80 Z700 80),(R u80 Z700 80)⟩,(R (R Z1787 u33 33) u36 36),Z2804,Z3881⟩,⟨⟨Z916,Z7010,Z916,Z916⟩,(R u57 Z2067 57),(R Z3100 u123 123),Z4302⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4640,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u91 Z1380 91),(R (R Z7587 u21 21) u85 85),(R u91 Z1380 91),(R u91 Z1380 91)⟩,Z2420,(R u56 Z3284 56)⟩,⟨⟨(R u65 Z447 65),Z5184,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1540,(R Z2642 u123 123),Z3647⟩,⟨⟨Z737,(R (R Z6814 u21 21) u85 85),Z737,Z737⟩,(R (R Z1870 u98 98) u108 108),(R u56 Z2864 56),Z4098⟩,⟨⟨Z935,(R (R (R (R Z7095 u21 21) u24 24) u85 85) u88 88),Z935,Z935⟩,(R u44 Z2175 44),Z3155,Z4398⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4690,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u27 Z1404 27),(R (R Z7655 u24 24) u88 88),(R u27 Z1404 27),(R u27 Z1404 27)⟩,(R u44 Z2446 44),(R Z3316 u120 120)⟩,⟨⟨(R u27 Z522 27),Z5409,(R u27 Z522 27),(R u27 Z522 27)⟩,(R u27 Z1570 27),Z2687,Z3752⟩,⟨⟨Z765,Z6926,Z765,Z765⟩,(R u101 Z1902 101),(R u121 Z2939 121),Z4166⟩,⟨⟨(R Z1011 u24 24),(R (R Z7308 u24 24) u88 88),(R Z1011 u24 24),(R Z1011 u24 24)⟩,(R u44 Z2236 44),Z3195,Z4492⟩⟩,⟨⟨⟨Z191,Z5022,Z191,Z191⟩,⟨(R (R Z1494 u85 85) u89 89),(R (R Z7682 u24 24) u88 88),(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,(R u57 Z2490 57),Z3390⟩,⟨⟨(R u74 Z605 74),Z5735,(R u74 Z605 74),(R u74 Z605 74)⟩,(R (R Z1630 u16 16) u24 24),(R u56 Z2755 56),Z3835⟩,⟨⟨(R u80 Z826 80),(R (R Z6968 u21 21) u85 85),(R u80 Z826 80),(R u80 Z826 80)⟩,(R u37 Z1973 37),(R u121 Z2974 121),Z4246⟩,⟨⟨Z1114,Z7385,Z1114,Z1114⟩,Z2325,Z3219,Z4544⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4600,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1331 u10 10) u25 25),(R (R (R (R Z7569 u21 21) u24 24) u85 85) u88 88),(R (R Z1331 u10 10) u25 25),(R (R Z1331 u10 10) u25 25)⟩,Z2382,Z3271⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z5131,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨Z1515,Z7836,Z1515,Z1515⟩,(R Z2592 u98 98),Z3616⟩,⟨⟨Z706,Z6734,Z706,Z706⟩,Z1801,(R u56 Z2811 56),Z3886⟩,⟨⟨Z922,Z7024,Z922,Z922⟩,(R u121 Z2106 121),Z3105,Z4318⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z4652,(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨(R u91 Z1390 91),(R (R Z7606 u21 21) u85 85),(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2430,Z3296⟩,⟨⟨(R u74 Z497 74),(R Z5376 u36 36),(R u74 Z497 74),(R u74 Z497 74)⟩,Z1545,(R u56 Z2648 56),Z3665⟩,⟨⟨Z744,(R (R Z6820 u24 24) u88 88),Z744,Z744⟩,(R u101 Z1889 101),(R u56 Z2873 56),Z4110⟩,⟨⟨(R u27 Z954 27),(R (R Z7107 u24 24) u88 88),(R u27 Z954 27),(R u27 Z954 27)⟩,(R (R Z2217 u108 108) u123 123),Z3178,Z4446⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4708,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u91 Z1424 91),(R (R Z7659 u24 24) u88 88),(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R Z2459 u16 16),Z3339⟩,⟨⟨(R u91 Z550 91),Z5443,(R u91 Z550 91),(R u91 Z550 91)⟩,(R u91 Z1584 91),(R Z2694 u120 120),Z3776⟩,⟨⟨(R u80 (R u72 Z805 72) 80),(R (R Z6946 u21 21) u85 85),(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,(R u101 Z1934 101),Z2946,Z4186⟩,⟨⟨Z1025,(R (R Z7332 u24 24) u88 88),Z1025,Z1025⟩,(R u37 Z2278 37),Z3199,Z4506⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z5039,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R (R Z1499 u85 85) u89 89),Z7774,(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,(R u121 Z2525 121),Z3495⟩,⟨⟨Z621,Z5751,Z621,Z621⟩,(R u80 Z1642 80),(R u56 Z2768 56),Z3859⟩,⟨⟨(R u65 Z872 65),(R (R Z6973 u24 24) u88 88),(R u65 Z872 65),(R u65 Z872 65)⟩,(R u101 Z1987 101),(R u121 Z2978 121),Z4264⟩,⟨⟨Z1140,(R (R Z7490 u21 21) u85 85),Z1140,Z1140⟩,Z2345,Z3240,Z4552⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4614,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u74 Z1350 74),(R (R (R (R Z7574 u21 21) u24 24) u85 85) u88 88),(R u74 Z1350 74),(R u74 Z1350 74)⟩,Z2403,Z3276⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z5145,(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,Z1527,Z2621,Z3633⟩,⟨⟨(R u80 (R u74 Z710 74) 80),(R (R Z6767 u24 24) u88 88),(R u80 (R u74 Z710 74) 80),(R u80 (R u74 Z710 74) 80)⟩,Z1814,Z2850,Z4080⟩,⟨⟨Z927,Z7028,Z927,Z927⟩,(R u44 (R u34 Z2119 34) 44),(R u121 Z3132 121),(R Z4332 u36 36)⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4666,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u27 Z1396 27),(R (R Z7618 u21 21) u85 85),(R u27 Z1396 27),(R u27 Z1396 27)⟩,Z2434,Z3303⟩,⟨⟨(R u74 Z504 74),Z5382,(R u74 Z504 74),(R u74 Z504 74)⟩,Z1549,(R u56 Z2658 56),Z3691⟩,⟨⟨(R u80 Z753 80),(R (R Z6826 u24 24) u88 88),(R u80 Z753 80),(R u80 Z753 80)⟩,(R u101 Z1893 101),(R u56 (R Z2883 u24 24) 56),Z4122⟩,⟨⟨(R u91 Z977 91),(R (R Z7114 u24 24) u88 88),(R u91 Z977 91),(R u91 Z977 91)⟩,(R Z2222 u123 123),Z3182,Z4468⟩⟩,⟨⟨⟨Z141,Z4728,Z141,Z141⟩,⟨(R u91 Z1428 91),(R (R Z7664 u24 24) u88 88),(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2469,Z3359⟩,⟨⟨(R u91 Z558 91),Z5591,(R u91 Z558 91),(R u91 Z558 91)⟩,(R u91 Z1591 91),Z2700,Z3792⟩,⟨⟨(R u80 (R u72 Z814 72) 80),Z6958,(R u80 (R u72 Z814 72) 80),(R u80 (R u72 Z814 72) 80)⟩,(R u37 Z1959 37),(R u57 Z2950 57),Z4194⟩,⟨⟨Z1035,(R (R Z7338 u24 24) u88 88),Z1035,Z1035⟩,(R u101 Z2307 101),Z3203,Z4520⟩⟩,⟨⟨⟨Z247,Z5085,Z247,Z247⟩,⟨Z1503,Z7788,Z1503,Z1503⟩,(R u34 Z2553 34),Z3512⟩,⟨⟨Z669,(R Z5773 u36 36),Z669,Z669⟩,(R Z1654 u88 88),Z2796,Z3864⟩,⟨⟨Z896,(R (R Z6978 u24 24) u88 88),Z896,Z896⟩,(R u101 Z1998 101),(R u121 Z2982 121),(R Z4276 u36 36)⟩,⟨⟨(R (R Z1144 u85 85) u88 88),(R (R Z7496 u21 21) u85 85),(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,(R Z2353 u38 38),Z3251,(R Z4564 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4624,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u27 Z1363 27),(R (R Z7580 u21 21) u85 85),(R u27 Z1363 27),(R u27 Z1363 27)⟩,Z2414,Z3280⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R Z5155 u36 36),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,Z1533,Z2630,Z3641⟩,⟨⟨(R u74 Z714 74),(R (R Z6809 u21 21) u85 85),(R u74 Z714 74),(R u74 Z714 74)⟩,(R (R Z1865 u98 98) u108 108),Z2858,Z4088⟩,⟨⟨Z931,Z7034,Z931,Z931⟩,(R u74 Z2150 74),(R u121 Z3143 121),Z4348⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4682,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u27 Z1400 27),(R (R Z7637 u24 24) u88 88),(R u27 Z1400 27),(R u27 Z1400 27)⟩,Z2438,(R Z3312 u120 120)⟩,⟨⟨(R u74 Z509 74),Z5394,(R u74 Z509 74),(R u74 Z509 74)⟩,(R u27 Z1559 27),Z2675,Z3745⟩,⟨⟨(R u80 Z758 80),Z6892,(R u80 Z758 80),(R u80 Z758 80)⟩,(R u101 Z1897 101),(R u57 Z2923 57),(R Z4152 u36 36)⟩,⟨⟨Z989,Z7160,Z989,Z989⟩,(R u44 Z2229 44),Z3188,Z4480⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z4918,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1447,(R (R Z7676 u24 24) u88 88),Z1447,Z1447⟩,(R u80 Z2476 80),Z3380⟩,⟨⟨(R u74 Z593 74),Z5636,(R u74 Z593 74),(R u74 Z593 74)⟩,(R u91 Z1598 91),(R u101 Z2734 101),Z3828⟩,⟨⟨(R u80 (R u72 Z820 72) 80),(R (R Z6963 u21 21) u85 85),(R u80 (R u72 Z820 72) 80),(R u80 (R u72 Z820 72) 80)⟩,(R u37 Z1969 37),(R u57 Z2954 57),Z4210⟩,⟨⟨(R Z1040 u88 88),Z7371,(R Z1040 u88 88),(R Z1040 u88 88)⟩,(R u101 Z2316 101),Z3208,Z4530⟩⟩,⟨⟨⟨(R u72 Z287 72),Z5095,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1507,Z7803,Z1507,Z1507⟩,Z2568,Z3574⟩,⟨⟨Z680,Z5799,Z680,Z680⟩,(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38),(R Z2800 u120 120),Z3875⟩,⟨⟨Z910,Z6983,Z910,Z910⟩,(R (R (R Z2033 u8 8) u36 36) u38 38),Z3089,Z4286⟩,⟨⟨Z1193,(R (R Z7503 u24 24) u88 88),Z1193,Z1193⟩,Z2371,(R Z3260 u123 123),(R Z4578 u36 36)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20212 ok20212)

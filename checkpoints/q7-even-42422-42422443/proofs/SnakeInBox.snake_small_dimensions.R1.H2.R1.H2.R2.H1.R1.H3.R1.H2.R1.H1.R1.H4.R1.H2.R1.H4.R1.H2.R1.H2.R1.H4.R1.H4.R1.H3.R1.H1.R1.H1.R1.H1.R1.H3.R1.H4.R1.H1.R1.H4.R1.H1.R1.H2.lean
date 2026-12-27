import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1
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
private def s20914 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8265006130714777223212) (lf 57349) (lf 57349)) (node (lf 132504104607889) (lf 8781541988576371720240) (lf 132504104607889) (lf 132504104607889)) (lf 68725718605853) (lf 9335178535360133824700)) (node (node (lf 1204243) (lf 9298185950421209350228) (lf 1204243) (lf 1204243)) (lf 35738222026805) (lf 15638241507) (lf 3490079)) (node (node (lf 1279072875734867994) (lf 8117197971152999383048) (lf 1279072875734867994) (lf 1279072875734867994)) (lf 869299194305118384) (lf 1639370194860933164) (lf 3211631)) (node (node (lf 15637815465) (lf 8707863078881247084556) (lf 15637815465) (lf 15637815465)) (lf 184724396580942) (lf 16980582645) (lf 8265105198911463276568))) (node (node (node (lf 1105927) (lf 9150611975841031946284) (lf 1105927) (lf 1105927)) (node (lf 12685090997) (lf 8781713150650979549278) (lf 12685090997) (lf 12685090997)) (lf 139103053717661) (lf 70927023841345)) (node (node (lf 14295474329) (lf 12013600776) (lf 14295474329) (lf 14295474329)) (lf 68723570810925) (lf 61029942616135) (lf 3375413)) (node (node (lf 10671579287) (lf 9127460872) (lf 10671579287) (lf 10671579287)) (lf 12027736550504854511682) (lf 69826438324271) (lf 123154966773827)) (node (node (lf 4094042157) (lf 8781641055673546145818) (lf 4094042157) (lf 4094042157)) (lf 1745107) (lf 2023655) (lf 7084387479601361141788))) (node (node (node (lf 1188972293469052932) (lf 1008916279774150708) (lf 1188972293469052932) (lf 1188972293469052932)) (lf 2023615) (lf 140202833862815) (lf 141304224686305)) (node (node (lf 14429642899) (lf 12013928496) (lf 14429642899) (lf 14429642899)) (lf 7084401006900703232156) (lf 66527500755045) (lf 3260743)) (node (node (lf 12148121769) (lf 8560289124092278980616) (lf 12148121769) (lf 12148121769)) (lf 876623) (lf 140203773255855) (lf 1026913083681701928)) (node (node (lf 12684992653) (lf 129754989428796) (lf 12684992653) (lf 12684992653)) (lf 1108007568553853078) (lf 17114816747) (lf 9298185919634883772444))) (node (node (node (lf 94568470151309) (lf 1144046259633373248) (lf 94568470151309) (lf 94568470151309)) (lf 16711622825) (lf 8657838161) (lf 3178765)) (node (node (lf 10404369013426501148690) (lf 16577708126) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 12819226783) (lf 8855486620552901755048) (lf 3277149)) (node (node (lf 15503581351) (lf 7305703363693911605260) (lf 15503581351) (lf 15503581351)) (lf 14832738445) (lf 1085498367919587504) (lf 7084252369413516525592)) (node (node (lf 1071961176731410598) (lf 127558113624156) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 6241869907) (lf 139105067180221) (lf 8265096200508301541416)))) (node (node (node (node (lf 155655) (lf 1035937877001551916) (lf 155655) (lf 155655)) (node (lf 434227) (lf 8707854098070271393852) (lf 434227) (lf 434227)) (lf 68725718556701) (lf 115457138711704186634747966)) (node (node (lf 1269907) (lf 1117024664016584800) (lf 1269907) (lf 1269907)) (lf 33539064504365) (lf 1876195) (lf 3195179)) (node (node (lf 103914386186381) (lf 8781280757807751200776) (lf 103914386186381) (lf 103914386186381)) (lf 581699) (lf 139104127639781) (lf 3391859)) (node (node (lf 101716705222793) (lf 96767358402586) (lf 101716705222793) (lf 101716705222793)) (lf 22549364817) (lf 16980549861) (lf 7822176177757792567324))) (node (node (node (lf 11208302727) (lf 9372080991117006307372) (lf 11208302727) (lf 11208302727)) (lf 16443220149) (lf 9298154428528259072156) (lf 70926889590881)) (node (node (lf 116558702772370) (lf 12013633548) (lf 116558702772370) (lf 116558702772370)) (lf 106115557187741) (lf 131407277777095) (lf 3424567)) (node (node (lf 14966841503) (lf 129751499767816) (lf 14966841503) (lf 14966841503)) (lf 127008023044231) (lf 13503584176538449985582) (lf 1008898681950724136)) (node (node (lf 7315365933) (lf 108863462883376) (lf 7315365933) (lf 7315365933)) (lf 1761367) (lf 141303956283577) (lf 7896071240443822080028))) (node (node (node (lf 110512261177481) (lf 9298023806540972556346) (lf 110512261177481) (lf 110512261177481)) (lf 1515577) (lf 8265145767599913156766) (lf 141303419248833)) (node (node (lf 1253401) (lf 12617441340) (lf 1253401) (lf 1253401)) (lf 9298010295745849426076) (lf 1621353597059760168) (lf 3244363)) (node (node (lf 125355869667490) (lf 84671790792716) (lf 125355869667490) (lf 125355869667490)) (lf 1486246157188972610) (lf 9372026984762365821102) (lf 131952939237420)) (node (node (lf 1062952877965025420) (lf 122059079008326) (lf 1062952877965025420) (lf 1062952877965025420)) (lf 8120967255) (lf 16846119099) (lf 8264916051025648255006))) (node (node (node (lf 10671497351) (lf 131956429357152) (lf 10671497351) (lf 10671497351)) (lf 4094124059) (lf 17181712604) (lf 3293453)) (node (node (lf 837756402579759250) (lf 16577822828) (lf 837756402579759250) (lf 837756402579759250)) (lf 35738356260913) (lf 7449976939) (lf 3318163)) (node (node (lf 26940786663433) (lf 8781442889593360089100) (lf 26940786663433) (lf 26940786663433)) (lf 6376005711) (lf 111830139851395718072385586) (lf 7822194189957278826520)) (node (node (lf 1369121227842879528) (lf 127558247841886) (lf 1369121227842879528) (lf 1369121227842879528)) (lf 14967087323) (lf 141304224719037) (lf 1080987067146305576)))) (node (node (node (node (lf 548883) (lf 8265105209906579554348) (lf 548883) (lf 548883)) (node (lf 1482931) (lf 999920069864292432) (lf 1482931) (lf 1482931)) (lf 12839492372788973043740) (lf 141304358887647)) (node (node (lf 14161240211) (lf 1117024664285020260) (lf 14161240211) (lf 14161240211)) (lf 68723570860077) (lf 16443580645) (lf 3359023)) (node (node (lf 14832345229) (lf 693629114774667272) (lf 14832345229) (lf 14832345229)) (lf 15369609417) (lf 139104127590573) (lf 3187075)) (node (node (lf 8560118009301034123400) (lf 120956614574106) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 14295916691) (lf 16443547829) (lf 6862963500321660567580))) (node (node (node (lf 1630343) (lf 1080987067548958766) (lf 1630343) (lf 1630343)) (lf 1515699) (lf 69825498701855) (lf 14167680482238421270592)) (node (node (lf 2080579607) (lf 1112497969007476748) (lf 2080579607) (lf 2080579607)) (lf 139100906021037) (lf 131407143526567) (lf 3277117)) (node (node (lf 1368227) (lf 8191201120230085984264) (lf 1368227) (lf 1368227)) (lf 1035945575462789254) (lf 140203907735783) (lf 131954280783936)) (node (node (lf 59926672416781) (lf 127555160834096) (lf 59926672416781) (lf 59926672416781)) (lf 5839052823) (lf 1121531563521933496) (lf 9298023790048298139676))) (node (node (node (lf 900812294115631238) (lf 1008916280579457088) (lf 900812294115631238) (lf 900812294115631238)) (lf 3825541145) (lf 6510338141) (lf 9482770504547611443392)) (node (node (lf 12416393353) (lf 655411) (lf 12416393353) (lf 12416393353)) (lf 4228341807) (lf 136904835916005) (lf 3178833)) (node (node (lf 3154452519) (lf 108861046964236) (lf 3154452519) (lf 3154452519)) (lf 1794255) (lf 141303419363565) (lf 16107765904)) (node (node (lf 7449485359) (lf 140750776959046) (lf 7449485359) (lf 7449485359)) (lf 6510256153) (lf 68727732019261) (lf 8264916056523206393896))) (node (node (node (lf 113261375783046) (lf 136355549610104) (lf 113261375783046) (lf 113261375783046)) (lf 138001528627387) (lf 15772475619) (lf 3195163)) (node (node (lf 981886983952621714) (lf 990895284127760444) (lf 981886983952621714) (lf 981886983952621714)) (lf 11806492703664705601592) (lf 15906726115) (lf 3228009)) (node (node (lf 10920940896786848227366) (lf 8191246158425383026700) (lf 10920940896786848227366) (lf 10920940896786848227366)) (lf 7449862223) (lf 2023651) (lf 1080969473886257176)) (node (node (lf 97318524493969) (lf 130857453863016) (lf 97318524493969) (lf 97318524493969)) (lf 14967070931) (lf 139104664527069) (lf 1117024660258488360)))) (node (node (node (node (lf 1335431) (lf 1080987067414741036) (lf 1335431) (lf 1335431)) (node (lf 1482805) (lf 8781650099156684619868) (lf 1482805) (lf 1482805)) (lf 139103053766869) (lf 9445881521099734106334)) (node (node (lf 12147990675) (lf 1144052859924365436) (lf 12147990675) (lf 12147990675)) (lf 35738221912093) (lf 16443613413) (lf 3211569)) (node (node (lf 1302559) (lf 8781343808202534502408) (lf 1302559) (lf 1302559)) (lf 15302492360) (lf 9298240007368015970476) (lf 3383707)) (node (node (lf 1342130966965370924) (lf 130852219371546) (lf 1342130966965370924) (lf 1342130966965370924)) (lf 981902380739747986) (lf 974951) (lf 6862999529118679597084))) (node (node (node (lf 9740061028098481635332) (lf 9297996781644673400884) (lf 9740061028098481635332) (lf 9740061028098481635332)) (lf 1466535) (lf 105785658228184424664121374) (lf 141304359002305)) (node (node (lf 10671562903) (lf 10335739930) (lf 10671562903) (lf 10671562903)) (lf 139101174472861) (lf 9076843046387410583718) (lf 3547567)) (node (node (lf 15369314467) (lf 1071931485487497224) (lf 15369314467) (lf 15369314467)) (lf 128106595147913) (lf 140203773485287) (lf 1008892088102420508)) (node (node (lf 15906250925) (lf 12617121852) (lf 15906250925) (lf 15906250925)) (lf 122609976533143) (lf 17114833147) (lf 8486511165991677591580))) (node (node (node (lf 147337511018500) (lf 9150593972437638709312) (lf 147337511018500) (lf 147337511018500)) (lf 12953526441) (lf 70925010329681) (lf 3318163)) (node (node (lf 10404224882845128286226) (lf 14764703795) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 12953575583) (lf 136904835899561) (lf 3342673)) (node (node (lf 15503532199) (lf 127552744914956) (lf 15503532199) (lf 15503532199)) (lf 1810637) (lf 141303419363505) (lf 131956428898400)) (node (node (lf 131404458762415) (lf 15838576720) (lf 131404458762415) (lf 131404458762415)) (lf 1549291054145634328) (lf 68727329366109) (lf 1008916278968844328))) (node (node (node (lf 11879456909) (lf 9150548947436481200212) (lf 11879456909) (lf 11879456909)) (lf 1126004373065261234) (lf 1876069) (lf 3375389)) (node (node (lf 51131384569883) (lf 135805658841168) (lf 51131384569883) (lf 51131384569883)) (lf 106115557171377) (lf 1126030764565946594) (lf 3244397)) (node (node (lf 97318121824393) (lf 990868890010124300) (lf 97318121824393) (lf 97318121824393)) (lf 16040845519) (lf 1859795) (lf 1144024266716463128)) (node (node (lf 132503030849681) (lf 8117414165925346115632) (lf 132503030849681) (lf 132503030849681)) (lf 16846119067) (lf 9445872513900345131228) (lf 9297969755648862617644))))) (node (node (node (node (node (lf 155653) (lf 9150449846254446313516) (lf 155653) (lf 155653)) (node (lf 7084346957107568115856) (lf 1062946276331094064) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 68725987057749) (lf 9445872510601273245884)) (node (node (lf 1812127763) (lf 1080987070233313366) (lf 1812127763) (lf 1812127763)) (lf 35738222026797) (lf 15638241507) (lf 3375401)) (node (node (lf 10537361549) (lf 8190984947447971807240) (lf 10537361549) (lf 10537361549)) (lf 1153027620231151792) (lf 1639378441399517228) (lf 3244399)) (node (node (lf 12416524425) (lf 8781650055176219508748) (lf 12416524425) (lf 12416524425)) (lf 22549241934) (lf 16712114405) (lf 9150548914451132366872))) (node (node (node (lf 4764803079) (lf 1117024660526923820) (lf 4764803079) (lf 4764803079)) (node (lf 1515701) (lf 8781713156148537688168) (lf 1515701) (lf 1515701)) (lf 9298167940976811344076) (lf 70927023808609)) (node (node (lf 14295670937) (lf 16577003528) (lf 14295670937) (lf 14295670937)) (lf 95509714830349899919687724) (lf 108203214782563847118798886) (lf 3391797)) (node (node (lf 12819095707) (lf 120955406614536) (lf 12819095707) (lf 12819095707)) (lf 12027664488512300269574) (lf 69826438291503) (lf 16107307075)) (node (node (lf 3288702989) (lf 8781650062872800903194) (lf 3288702989) (lf 3288702989)) (lf 16443482325) (lf 2023639) (lf 8264979100320919928860))) (node (node (node (lf 84122371432583) (lf 1080987067951611956) (lf 84122371432583) (lf 84122371432583)) (lf 1368215) (lf 122610245099679) (lf 141304224686273)) (node (node (lf 14429708439) (lf 16577331248) (lf 14429708439) (lf 14429708439)) (lf 9298023808194401697964) (lf 57731273498665) (lf 3293511)) (node (node (lf 15369347241) (lf 8707863076682223829000) (lf 15369347241) (lf 15369347241)) (lf 745539) (lf 9372026984762366017742) (lf 1035920282936459304)) (node (node (lf 15906349229) (lf 130854501072956) (lf 15906349229) (lf 15906349229)) (lf 6510272597) (lf 17114816731) (lf 1080990364875931676))) (node (node (node (lf 112160656195725) (lf 1008923977697722454) (lf 112160656195725) (lf 112160656195725)) (lf 16711622809) (lf 141302345490653) (lf 3195149)) (node (node (lf 87421711769747) (lf 15570108467) (lf 87421711769747) (lf 87421711769747)) (lf 17114325167) (lf 9150634525732254580904) (lf 3342685)) (node (node (lf 15503515783) (lf 792710505600253964) (lf 15503515783) (lf 15503515783)) (lf 15906480269) (lf 1153054011731837104) (lf 7822176175558769311768)) (node (node (lf 1450033) (lf 129757136912476) (lf 1450033) (lf 1450033)) (lf 8255152219) (lf 139105067049149) (lf 9150539916047970631720)))) (node (node (node (node (lf 286727) (lf 7896161321232462676012) (lf 286727) (lf 286727)) (node (lf 483379) (lf 8707863105269526151228) (lf 483379) (lf 483379)) (lf 12839492374438441861204) (lf 115457138711701987074490430)) (node (node (lf 1728659) (lf 1135039062526099552) (lf 1728659) (lf 1728659)) (lf 33539064504349) (lf 134706081112293) (lf 3260715)) (node (node (lf 121506572230797) (lf 9445363544462503018504) (lf 121506572230797) (lf 121506572230797)) (lf 680003) (lf 139104396091597) (lf 3539315)) (node (node (lf 128105521225897) (lf 103364428267546) (lf 128105521225897) (lf 128105521225897)) (lf 6107619411) (lf 16980549845) (lf 8264898035527627112476))) (node (node (node (lf 13355786375) (lf 900825490267832366) (lf 13355786375) (lf 13355786375)) (lf 2007221) (lf 1826911) (lf 70926889590849)) (node (node (lf 116560313385106) (lf 9396215820) (lf 116560313385106) (lf 116560313385106)) (lf 103916399665309) (lf 131407277777063) (lf 3359035)) (node (node (lf 999903581552459926) (lf 130851011411976) (lf 999903581552459926) (lf 999903581552459926)) (lf 1035945575865450695) (lf 13503584176538181550126) (lf 1008900880973979692)) (node (node (lf 7315234829) (lf 11811815472) (lf 7315234829) (lf 7315234829)) (lf 5839151175) (lf 141303956185273) (lf 8265006121918684200988))) (node (node (node (lf 110512261243017) (lf 1008916280176803898) (lf 110512261243017) (lf 110512261243017)) (lf 3825639465) (lf 9371954918371161129118) (lf 9482770506747171700928)) (node (node (lf 1677910025) (lf 16577429564) (lf 1677910025) (lf 1677910025)) (lf 4362592303) (lf 1621361843598311464) (lf 3260747)) (node (node (lf 125356406538402) (lf 6493947545257412608012) (lf 125356406538402) (lf 125356406538402)) (lf 1695949) (lf 9372026984762097385646) (lf 131953073455150)) (node (node (lf 1433647) (lf 127556637229126) (lf 1433647) (lf 1433647)) (lf 6510272537) (lf 9372081034554964132026) (lf 9371720695450234617886))) (node (node (node (lf 11745353873) (lf 1117015866312949856) (lf 11745353873) (lf 11745353873)) (lf 4228341787) (lf 6913040483) (lf 3326221)) (node (node (lf 981871590655615122) (lf 15973376110) (lf 981871590655615122) (lf 981871590655615122)) (lf 35738222010417) (lf 893035) (lf 3514795)) (node (node (lf 57727112241161) (lf 7305757406889440149516) (lf 57727112241161) (lf 57727112241161)) (lf 7449747535) (lf 2056437) (lf 7895981166252251250712)) (node (node (lf 1369129474381430828) (lf 129757271130206) (lf 1369129474381430828) (lf 1369129474381430828)) (lf 14832853203) (lf 141304224653533) (lf 9150593959243499175976)))) (node (node (node (node (lf 548899) (lf 1080981569856520236) (lf 548899) (lf 548899)) (node (lf 1532083) (lf 1153042459476590672) (lf 1532083) (lf 1532083)) (lf 12839492374438441811996) (lf 141304358887615)) (node (node (lf 10537345171) (lf 1117024664419237990) (lf 10537345171) (lf 10537345171)) (lf 35738221977645) (lf 16443580645) (lf 3440943)) (node (node (lf 14832607389) (lf 8117261021547782684680) (lf 14832607389) (lf 14832607389)) (lf 15369674953) (lf 9298240007368016167116) (lf 3219847)) (node (node (lf 7181131821) (lf 122056126218266) (lf 7181131821) (lf 7181131821)) (lf 14698602707) (lf 16443416757) (lf 7084324429206577840156))) (node (node (node (lf 13355901063) (lf 7084387492795500675124) (lf 13355901063) (lf 13355901063)) (lf 1564857) (lf 69825364418591) (lf 14167680481138641207360)) (node (node (lf 5838675991) (lf 135799081926668) (lf 5838675991) (lf 5838675991)) (lf 106115557138605) (lf 131407143297191) (lf 3350935)) (node (node (lf 1859747) (lf 8781496930589865377800) (lf 1859747) (lf 1859747)) (lf 1035945575865442438) (lf 132507192058031) (lf 131956428505155)) (node (node (lf 59927477723149) (lf 129754184122416) (lf 59927477723149) (lf 59927477723149)) (lf 122609976631495) (lf 1153058410315186360) (lf 1008916278163537948))) (node (node (node (lf 900812294652502150) (lf 1144024269400817728) (lf 900812294652502150) (lf 900812294652502150)) (lf 12953526453) (lf 53332690051153) (lf 9482761497348356702400)) (node (node (lf 101165338640520) (lf 1466448) (lf 101165338640520) (lf 101165338640520)) (lf 8523341871) (lf 128108608659657) (lf 3211601)) (node (node (lf 6912548903) (lf 9395896332) (lf 6912548903) (lf 6912548903)) (lf 1925327) (lf 132507192107185) (lf 131955757809750)) (node (node (lf 11142328850567662002214) (lf 14764703824) (lf 11142328850567662002214) (lf 11142328850567662002214)) (lf 8120868889) (lf 70926889492573) (lf 8412490009113151242280))) (node (node (node (lf 113261375897744) (lf 1144050658216755320) (lf 113261375897744) (lf 113261375897744)) (lf 138001394393243) (lf 15504007331) (lf 3277083)) (node (node (lf 1286173) (lf 1112510066856788028) (lf 1286173) (lf 1286173)) (lf 11806492703664705568816) (lf 16846266603) (lf 3309929)) (node (node (lf 11879653543) (lf 8707754992490189996044) (lf 11879653543) (lf 11879653543)) (lf 14966972615) (lf 2056419) (lf 963880281621315608)) (node (node (lf 132503030849705) (lf 140753058660456) (lf 132503030849705) (lf 132503030849705)) (lf 16846151899) (lf 139104664527037) (lf 6862999537914772619308)))) (node (node (node (node (lf 1335443) (lf 9298167914032467279916) (lf 1335443) (lf 1335443)) (node (lf 1387141674337476658) (lf 9445732885811436437596) (lf 1387141674337476658) (lf 1387141674337476658)) (lf 121510733455517) (lf 9445881521099733975230)) (node (node (lf 14295474323) (lf 630578718045208584) (lf 14295474323) (lf 14295474323)) (lf 68723839311917) (lf 1941733) (lf 3244337)) (node (node (lf 1288063580369010710) (lf 96766150443016) (lf 1288063580369010710) (lf 1288063580369010710)) (lf 15302557896) (lf 9298226494919463764140) (lf 3408255)) (node (node (lf 1342130966965354530) (lf 140747824168986) (lf 1342130966965354530) (lf 1342130966965354530)) (lf 1744981) (lf 974935) (lf 7084360458003596869660))) (node (node (node (lf 1188963496369373188) (lf 900825490670485556) (lf 1188963496369373188) (lf 1188963496369373188)) (lf 1466519) (lf 105785658228184424395685918) (lf 141304358969585)) (node (node (lf 10268893319) (lf 16577151002) (lf 10268893319) (lf 10268893319)) (lf 103915996946589) (lf 9076870068535266164902) (lf 3162439)) (node (node (lf 12148121763) (lf 8191345235418162102280) (lf 12148121763) (lf 12148121763)) (lf 15638012041) (lf 131407411994799) (lf 131951865495580)) (node (node (lf 103915728511117) (lf 120958896275516) (lf 103915728511117) (lf 103915728511117)) (lf 1108007568553951430) (lf 16980599019) (lf 1080987066340999196))) (node (node (node (lf 147337511141389) (lf 9298167925027583557696) (lf 147337511141389) (lf 147337511141389)) (lf 12953526425) (lf 6510321745) (lf 3211529)) (node (node (lf 10404368998033204142098) (lf 14765416540) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12819325103) (lf 132506789159081) (lf 3227993)) (node (node (lf 11745419427) (lf 129751768203276) (lf 11745419427) (lf 11745419427)) (lf 1941709) (lf 141303419347177) (lf 1117015862554853472)) (node (node (lf 16040468655) (lf 15972810832) (lf 16040468655) (lf 16040468655)) (lf 1549304248956256280) (lf 68726792364093) (lf 131954818482216))) (node (node (node (lf 11879456905) (lf 8412724220483030745172) (lf 11879456905) (lf 11879456905)) (lf 1126003273486450842) (lf 59930430972003) (lf 3440925)) (node (node (lf 51131384569869) (lf 140754065293392) (lf 51131384569869) (lf 51131384569869)) (lf 141300197728441) (lf 1941613) (lf 3260781)) (node (node (lf 128104984289447) (lf 1062926485121794060) (lf 128104984289447) (lf 128104984289447)) (lf 1827023) (lf 9224480056518695862450) (lf 7896161310237346398232)) (node (node (lf 106114751766673) (lf 8191201142220318539824) (lf 106114751766673) (lf 106114751766673)) (lf 9224371956933029675162) (lf 9445872513900345131196) (lf 7084387488397454164012))))) (node (node (node (node (node (lf 286725) (lf 9298023798844391161900) (lf 286725) (lf 286725)) (node (lf 8855301943827497320616) (lf 8707863098672456384560) (lf 8855301943827497320616) (lf 8855301943827497320616)) (lf 53332555767837) (lf 2089087)) (node (node (lf 10109185075051814371347) (lf 9150593984532266614870) (lf 10109185075051814371347) (lf 10109185075051814371347)) (lf 35738222026781) (lf 15906676963) (lf 3408169)) (node (node (lf 12684861595) (lf 8559919828922833928200) (lf 12684861595) (lf 12684861595)) (lf 1153027620231119024) (lf 13429788191944845590572) (lf 3285391)) (node (node (lf 15637881001) (lf 8707908114877520871436) (lf 15637881001) (lf 15637881001)) (lf 184724396580942) (lf 16712114389) (lf 1080987066072563736))) (node (node (node (lf 1122439) (lf 9298276000423524368428) (lf 1122439) (lf 1122439)) (lf 16443187381) (lf 8265136760400524181660) (lf 70927023808577)) (node (node (lf 14295670941) (lf 1044933528968298504) (lf 14295670941) (lf 14295670941)) (lf 95509714830349899919622172) (lf 131407277777123) (lf 3359031)) (node (node (lf 14966579355) (lf 122054918258696) (lf 14966579355) (lf 14966579355)) (lf 12027736546106338197510) (lf 13503584176538450182222) (lf 1008892084880957468)) (node (node (lf 7315267629) (lf 8707908122574102265882) (lf 7315267629) (lf 7315267629)) (lf 1810645) (lf 2039929) (lf 1080966175619760156))) (node (node (node (lf 92919001391241) (lf 9298167918430513791028) (lf 92919001391241) (lf 92919001391241)) (lf 2023575) (lf 140202699579551) (lf 141303956250849)) (node (node (lf 14429642887) (lf 12616958003) (lf 14429642887) (lf 14429642887)) (lf 9298023808194401697948) (lf 66527500754985) (lf 3162443)) (node (node (lf 15369412781) (lf 8781650052977196253192) (lf 15369412781) (lf 15369412781)) (lf 876611) (lf 9372026984762366017710) (lf 131952670801960)) (node (node (lf 15906218125) (lf 13288210502) (lf 15906218125) (lf 15906218125)) (lf 8120885333) (lf 17114816699) (lf 1117024659453181980))) (node (node (node (lf 112161729937549) (lf 131955758268502) (lf 112161729937549) (lf 112161729937549)) (lf 9150449853405299277976) (lf 15101313244) (lf 3244301)) (node (node (lf 102815008792731) (lf 16577790056) (lf 102815008792731) (lf 102815008792731)) (lf 17114325151) (lf 9150666052578913616040) (lf 3162463)) (node (node (lf 8486285992611741450374) (lf 8191147079233580695564) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1695823) (lf 1153054011731804336) (lf 7895963151853741735960)) (node (node (lf 35737416622121) (lf 130856648556636) (lf 35737416622121) (lf 35737416622121)) (lf 6241869851) (lf 141304224719085) (lf 8265105207707556298792)))) (node (node (node (node (lf 548871) (lf 1080980470344876076) (lf 548871) (lf 548871)) (node (lf 417827) (lf 8781650087062056714310) (lf 417827) (lf 417827)) (lf 12839366271999406669852) (lf 141304358985967)) (node (node (lf 10403111059) (lf 1144046261780856928) (lf 10403111059) (lf 10403111059)) (lf 68723570860085) (lf 15906709733) (lf 3309867)) (node (node (lf 121508719730843) (lf 84671522357256) (lf 121508719730843) (lf 121508719730843)) (lf 811075) (lf 139104396091565) (lf 3252619)) (node (node (lf 128104984289417) (lf 108861986488346) (lf 128104984289417) (lf 128104984289417)) (lf 14430150867) (lf 16980549813) (lf 1080956280014962716))) (node (node (node (lf 1237127) (lf 1008916279371497518) (lf 1237127) (lf 1237127)) (lf 466983) (lf 69825498701911) (lf 70926620958785)) (node (node (lf 116560313417874) (lf 16577036300) (lf 116560313417874) (lf 116560313417874)) (lf 139100906021045) (lf 128108608413863) (lf 3522875)) (node (node (lf 1335331) (lf 140746616209416) (lf 1335331) (lf 1335331)) (lf 963883583378350214) (lf 140203907735787) (lf 1008901980485607470)) (node (node (lf 33538393350157) (lf 120958090969136) (lf 33538393350157) (lf 33538393350157)) (lf 6376054855) (lf 1153058410315284712) (lf 1080969474154692636))) (node (node (node (lf 756688309946753158) (lf 1080987068354265146) (lf 756688309946753158) (lf 756688309946753158)) (lf 4362543145) (lf 9371950412022486253726) (lf 9482770506747171569856)) (node (node (lf 3825410057) (lf 13289021510) (lf 3825410057) (lf 3825410057)) (lf 4362592287) (lf 1621361843598295080) (lf 3293515)) (node (node (lf 125356406571170) (lf 96766418878476) (lf 125356406571170) (lf 125356406571170)) (lf 1794253) (lf 9372022478413690945710) (lf 131954281414720)) (node (node (lf 3288719399) (lf 129755660517446) (lf 3288719399) (lf 3288719399)) (lf 8120885273) (lf 2072701) (lf 1080987066475216926))) (node (node (node (lf 95668115996806) (lf 131956697792612) (lf 95668115996806) (lf 95668115996806)) (lf 8254873627) (lf 15504023779) (lf 3358995)) (node (node (lf 981886983952629915) (lf 16577839214) (lf 981886983952629915) (lf 981886983952629915)) (lf 70922862567473) (lf 909419) (lf 3408231)) (node (node (lf 57727649128457) (lf 891789697402585100) (lf 57727649128457) (lf 57727649128457)) (lf 6375989319) (lf 2007251) (lf 1080958478769815576)) (node (node (lf 1369129474381414440) (lf 130856782774366) (lf 1369129474381414440) (lf 1369129474381414440)) (lf 16846135515) (lf 141304224653501) (lf 1080989266169593896)))) (node (node (node (node (lf 9518817198302440767492) (lf 9150548925446248644652) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1466531) (lf 1153043558988234832) (lf 1466531) (lf 1466531)) (lf 123709890978005) (lf 140204578824415)) (node (node (lf 12147957907) (lf 1135043461646352504) (lf 12147957907) (lf 12147957907)) (lf 35738221977629) (lf 1908965) (lf 3506479)) (node (node (lf 121508719730829) (lf 8191047997842755108872) (lf 121508719730829) (lf 121508719730829)) (lf 15369674957) (lf 9298240007368016167084) (lf 3416479)) (node (node (lf 1342104577880981538) (lf 127553684439066) (lf 1342104577880981538) (lf 1342104577880981538)) (lf 14430134419) (lf 9298276040562678857908) (lf 1080958479038251036))) (node (node (node (lf 13356032135) (lf 8264979113515059462196) (lf 13356032135) (lf 13356032135)) (lf 1515671) (lf 105785658228184424664186958) (lf 141304359002361)) (node (node (lf 2080563219) (lf 10335182874) (lf 2080563219) (lf 2080563219)) (lf 106115557138589) (lf 9076870068535266394310) (lf 3375425)) (node (node (lf 11611218083) (lf 891787498379329544) (lf 11611218083) (lf 11611218083)) (lf 15638012103) (lf 140203907735759) (lf 131951597060120)) (node (node (lf 12685025453) (lf 130853695766576) (lf 12685025453) (lf 12685025453)) (lf 122609976631447) (lf 8523849851) (lf 8412670146501176623132))) (node (node (node (lf 1155085) (lf 1080980471687053376) (lf 1155085) (lf 1155085)) (lf 12416622745) (lf 6510338129) (lf 3162371)) (node (node (lf 1269787) (lf 974928) (lf 1269787) (lf 1269787)) (lf 8523341855) (lf 128108608659625) (lf 3244369)) (node (node (lf 6912598055) (lf 120955675049996) (lf 6912598055) (lf 6912598055)) (lf 1925339) (lf 141303419363561) (lf 1026943870007279712)) (node (node (lf 11879702695) (lf 14898937936) (lf 11879702695) (lf 11879702695)) (lf 8120967193) (lf 70926889492541) (lf 8264952085320225423400))) (node (node (node (lf 113261375897734) (lf 8265105231896812109908) (lf 113261375897734) (lf 113261375897734)) (lf 138001528610971) (lf 15772442787) (lf 3293467)) (node (node (lf 33537051025421) (lf 129754385449040) (lf 33537051025421) (lf 33537051025421)) (lf 141300197744829) (lf 16040943843) (lf 3178861)) (node (node (lf 11342766217) (lf 8781541968785162420236) (lf 11342766217) (lf 11342766217)) (lf 16040714439) (lf 2056403) (lf 1008916277895102488)) (node (node (lf 106114751783057) (lf 130857722298476) (lf 106114751783057) (lf 106114751783057)) (lf 14967070875) (lf 139104664395965) (lf 7084360466799689891884)))) (node (node (node (node (lf 10872832134) (lf 9371954890327439704108) (lf 10872832134) (lf 10872832134)) (node (lf 1387172460663054386) (lf 8707908158857985982556) (lf 1387172460663054386) (lf 1387172460663054386)) (lf 123709890928845) (lf 2105473)) (node (node (lf 14295670931) (lf 806221308240166920) (lf 14295670931) (lf 14295670931)) (lf 68723839311901) (lf 2007269) (lf 3260721)) (node (node (lf 1288081172555055126) (lf 103363220307976) (lf 1288081172555055126) (lf 1288081172555055126)) (lf 15302557900) (lf 9298240007367613317292) (lf 3211649)) (node (node (lf 1342130966965370914) (lf 8707709964190497603610) (lf 1342130966965370914) (lf 1342130966965370914)) (lf 14832804051) (lf 2040055) (lf 8264952078723155656732))) (node (node (node (lf 1188972292462395396) (lf 8265006135112823734324) (lf 1188972292462395396) (lf 1188972292462395396)) (lf 1564839) (lf 123710025195679) (lf 141304358904001)) (node (node (lf 14429659287) (lf 846761396367941658) (lf 14429659287) (lf 14429659287)) (lf 139100905971885) (lf 9076870067985174806694) (lf 3211591)) (node (node (lf 15369347235) (lf 8560280116893024223240) (lf 15369347235) (lf 15369347235)) (lf 127556839325832) (lf 140203773485231) (lf 109962438246440)) (node (node (lf 130304812916909) (lf 122058407919676) (lf 130304812916909) (lf 130304812916909)) (lf 1108007568553951382) (lf 16980599003) (lf 9371954881531346681884))) (node (node (node (lf 1206988891270258692) (lf 1117024661869101120) (lf 1206988891270258692) (lf 1206988891270258692)) (lf 16711688377) (lf 8657838173) (lf 3227913)) (node (node (lf 10404369013426501156891) (lf 14764925020) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 12819325087) (lf 136904835670185) (lf 3178845)) (node (node (lf 15503515811) (lf 130851279847436) (lf 15503515811) (lf 15503515811)) (lf 1679501) (lf 132507057856689) (lf 131956831551590)) (node (node (lf 16040452263) (lf 17180917840) (lf 16040452263) (lf 16040452263)) (lf 1794139) (lf 141304224768237) (lf 1144024267790204968))) (node (node (node (lf 97316510998665) (lf 1080987070099095636) (lf 97316510998665) (lf 97316510998665)) (lf 1126004372998078618) (lf 64328745951333) (lf 3359007)) (node (node (lf 1279055281468424204) (lf 76974940848136) (lf 1279055281468424204) (lf 1279055281468424204)) (lf 141300197728433) (lf 68726792478765) (lf 3309933)) (node (node (lf 12416589993) (lf 8191345237617185357836) (lf 12416589993) (lf 12416589993)) (lf 1958095) (lf 2007157) (lf 8265096191712208519192)) (node (node (lf 132503030833297) (lf 8707709976285125509168) (lf 132503030833297) (lf 132503030833297)) (lf 1810525) (lf 9445872513900345000124) (lf 9297996777246626889772))))) (node (node (node (node (node (lf 548869) (lf 9371810775139363586092) (lf 548869) (lf 548869)) (node (lf 8855301943827497287824) (lf 8707755018878469062716) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 68725987057693) (lf 70927023726687)) (node (node (lf 1237139) (lf 9298185957018279116896) (lf 1237139) (lf 1237139)) (lf 68723839311931) (lf 15906676963) (lf 3162411)) (node (node (lf 14832345243) (lf 8707493781512778776584) (lf 14832345243) (lf 14832345243)) (lf 1153027620096901296) (lf 1639378441399468076) (lf 3309935)) (node (node (lf 15637749897) (lf 8781713105571002810380) (lf 15637749897) (lf 15637749897)) (lf 184724396580942) (lf 16712114357) (lf 9150593950447406153752))) (node (node (node (lf 10134560903) (lf 9372062976718496792620) (lf 10134560903) (lf 10134560903)) (lf 1548469) (lf 9298167940976811278492) (lf 70927023611969)) (node (node (lf 98966516727954) (lf 9395658764) (lf 98966516727954) (lf 98966516727954)) (lf 95509714816837451367415836) (lf 128108608643271) (lf 3408183)) (node (node (lf 14966579351) (lf 127552476479496) (lf 14966579351) (lf 14966579351)) (lf 127008023060679) (lf 13503516619794991923246) (lf 131951999082526)) (node (node (lf 4094009357) (lf 103365904662576) (lf 4094009357) (lf 4094009357)) (lf 2007253) (lf 8658034793) (lf 9297996768450533867548))) (node (node (node (lf 110511187435657) (lf 8265006138411358617658) (lf 110511187435657) (lf 110511187435657)) (lf 9076653869361316282518) (lf 9371954918371161194702) (lf 141303956250817)) (node (node (lf 7895918115861830975622) (lf 12617932860) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 9298023808194401632412) (lf 66527500738601) (lf 3195211)) (node (node (lf 98967590600866) (lf 8781713103371979554824) (lf 98967590600866) (lf 98967590600866)) (lf 876635) (lf 8855513644349823500462) (lf 1116985076229275688)) (node (node (lf 130304812884109) (lf 120959567364166) (lf 130304812884109) (lf 130304812884109)) (lf 5839167513) (lf 16846250171) (lf 7895981169550786134046))) (node (node (node (lf 112161730035853) (lf 1117010368754810966) (lf 112161730035853) (lf 112161730035853)) (lf 1531963) (lf 17181712606) (lf 3260685)) (node (node (lf 120407194837147) (lf 15839158380) (lf 120407194837147) (lf 120407194837147)) (lf 1581121) (lf 1925227) (lf 3277151)) (node (node (lf 1384489) (lf 8707655913298387664908) (lf 1384489) (lf 1384489)) (lf 5436465223) (lf 1153054011597586608) (lf 9150341748868272947224)) (node (node (lf 35737416605737) (lf 140752253354076) (lf 35737416605737) (lf 35737416605737)) (lf 6376087579) (lf 141304224719069) (lf 9150548923247225389096)))) (node (node (node (node (lf 286739) (lf 9150539918246993887276) (lf 286739) (lf 286739)) (node (lf 417811) (lf 9445804931310846591046) (lf 417811) (lf 417811)) (lf 12839492374438441861148) (lf 141304358985951)) (node (node (lf 14161207443) (lf 1080990369707769956) (lf 14161207443) (lf 14161207443)) (lf 33539064438813) (lf 15906709733) (lf 3326251)) (node (node (lf 12684861581) (lf 6936669400828223897608) (lf 12684861581) (lf 12684861581)) (lf 14295867593) (lf 139104127590605) (lf 3449251)) (node (node (lf 128105521160329) (lf 10335420442) (lf 128105521160329) (lf 128105521160329)) (lf 14698586323) (lf 16443547861) (lf 6641602571436743295004))) (node (node (node (lf 1368199) (lf 1144024268192858158) (lf 1368199) (lf 1368199)) (lf 93696104730989123072213014) (lf 53332690001951) (lf 14167680482238421467200)) (node (node (lf 116560313417880) (lf 891811141905858572) (lf 116560313417880) (lf 116560313417880)) (lf 103916399599773) (lf 131407143526599) (lf 3195197)) (node (node (lf 319523) (lf 8117414143935113560072) (lf 319523) (lf 319523)) (lf 1035941177416278150) (lf 132507192090799) (lf 1008911876090257472)) (node (node (lf 59927477755949) (lf 122057602613296) (lf 59927477755949) (lf 59927477755949)) (lf 6376054807) (lf 1153058410315284664) (lf 9150449837458353291292))) (node (node (node (lf 900803498022609030) (lf 9298167921729048674362) (lf 900803498022609030) (lf 900803498022609030)) (lf 4362543129) (lf 1843297) (lf 9482770506746634698944)) (node (node (lf 10268893321) (lf 16577511494) (lf 10268893321) (lf 10268893321)) (lf 8523358271) (lf 132506789404901) (lf 3342667)) (node (node (lf 125356406571176) (lf 103363488743436) (lf 125356406571176) (lf 125356406571176)) (lf 1925325) (lf 132507192107241) (lf 123158725263456)) (node (node (lf 4228259887) (lf 130855172161606) (lf 4228259887) (lf 4228259887)) (lf 8120967253) (lf 68727732019293) (lf 1117024659587399710))) (node (node (node (lf 113260302041222) (lf 131956832010342) (lf 113260302041222) (lf 113260302041222)) (lf 94905178124558541550665754) (lf 15772459235) (lf 3162395)) (node (node (lf 981886983818403986) (lf 1112497971423395888) (lf 981886983818403986) (lf 981886983818403986)) (lf 96718788228421268288241712) (lf 16040960235) (lf 3211625)) (node (node (lf 57728185999369) (lf 8117459182130410602508) (lf 57728185999369) (lf 57728185999369)) (lf 7449731143) (lf 2056439) (lf 9150359763266782461976)) (node (node (lf 97318524526737) (lf 129757942218856) (lf 97318524526737) (lf 97318524526737)) (lf 14832853147) (lf 141304224522429) (lf 1080990365681238056)))) (node (node (node (node (lf 1204359) (lf 9371909854331165917228) (lf 1204359) (lf 1204359)) (node (lf 1466515) (lf 8707863122861712195676) (lf 1466515) (lf 1466515)) (lf 123709890977949) (lf 140203773386943)) (node (node (lf 14295441555) (lf 1144050660901109880) (lf 14295441555) (lf 14295441555)) (lf 68723839311925) (lf 16443613413) (lf 3178801)) (node (node (lf 990895282651873420) (lf 8707556831907562078216) (lf 990895282651873420) (lf 990895282651873420)) (lf 14228750536) (lf 8855504637150434525356) (lf 3359103)) (node (node (lf 1342130966160048162) (lf 129752707727386) (lf 1342130966160048162) (lf 1342130966160048162)) (lf 14698569875) (lf 1040503) (lf 8264925057125391384604))) (node (node (node (lf 1122313) (lf 1080966177230372916) (lf 1122313) (lf 1122313)) (lf 2023609) (lf 105784551419033653416149022) (lf 141304359002353)) (node (node (lf 10268893331) (lf 12013748250) (lf 10268893331) (lf 10268893331)) (lf 139101174472885) (lf 9076870068535266394278) (lf 3440961)) (node (node (lf 12148088995) (lf 999873890375827464) (lf 12148088995) (lf 12148088995)) (lf 13490512009) (lf 140203907735727) (lf 837755302262030364)) (node (node (lf 11879686285) (lf 108864268189756) (lf 11879686285) (lf 11879686285)) (lf 118211661586583) (lf 8389615675) (lf 8412724189696705167388))) (node (node (node (lf 147336437276676) (lf 1080987068756918336) (lf 147336437276676) (lf 147336437276676)) (lf 16711622837) (lf 8657838175) (lf 3195139)) (node (node (lf 50031738724379) (lf 2023504) (lf 50031738724379) (lf 50031738724379)) (lf 12953575599) (lf 132506789404841) (lf 3293521)) (node (node (lf 11745435815) (lf 122055186694156) (lf 11745435815) (lf 11745435815)) (lf 128657491869900) (lf 132507192074417) (lf 1035951069262037088)) (node (node (lf 12819243183) (lf 15570108496) (lf 12819243183) (lf 12819243183)) (lf 1549304248956272724) (lf 70926889361469) (lf 8264979106917989695528))) (node (node (node (lf 9731940489) (lf 1080981572540874836) (lf 9731940489) (lf 9731940489)) (lf 855787295844221082) (lf 1053968771944571042) (lf 3326235)) (node (node (lf 51129237069837) (lf 135805524607056) (lf 51129237069837) (lf 51129237069837)) (lf 141300197744817) (lf 16846282987) (lf 3195245)) (node (node (lf 15637749927) (lf 9445624755439914237964) (lf 15637749927) (lf 15637749927)) (lf 1695943) (lf 2056371) (lf 1117002668952191000)) (node (node (lf 132504104607919) (lf 140753327095916) (lf 132504104607919) (lf 132504104607919)) (lf 14698569883) (lf 139104127525053) (lf 8264952087519248678956)))) (node (node (node (node (lf 872488965) (lf 8486529189186280128556) (lf 872488965) (lf 872488965)) (node (lf 12685090997) (lf 8707908159957497610334) (lf 12685090997) (lf 12685090997)) (lf 123709890928797) (lf 70927023841401)) (node (node (lf 12147990681) (lf 630578722608611336) (lf 12147990681) (lf 12147990681)) (lf 33538661785629) (lf 1892455) (lf 3309873)) (node (node (lf 1288081174635470870) (lf 108860778528776) (lf 1288081174635470870) (lf 1288081174635470870)) (lf 1630279) (lf 1957999) (lf 3277185)) (node (node (lf 1417261) (lf 1153006175592775706) (lf 1417261) (lf 1417261)) (lf 14832804051) (lf 2089207) (lf 9297969746852769595420))) (node (node (node (lf 1188972293469052934) (lf 9298023803242437673012) (lf 1188972293469052934) (lf 1188972293469052934)) (lf 1564823) (lf 123710025162911) (lf 141304224751857)) (node (node (lf 10671546515) (lf 135800021450778) (lf 10671546515) (lf 10671546515)) (lf 139100905906333) (lf 1908841) (lf 3227975)) (node (node (lf 15369412771) (lf 8781641045777941495816) (lf 15369412771) (lf 15369412771)) (lf 745551) (lf 140203773452463) (lf 1008898685172187176)) (node (node (lf 130304007577741) (lf 127555966140476) (lf 130304007577741) (lf 130304007577741)) (lf 1108003719927611542) (lf 16980598971) (lf 1080989265364287516))) (node (node (node (lf 95118293082253) (lf 1135039060378615872) (lf 95118293082253) (lf 95118293082253)) (lf 12416524441) (lf 70925010313297) (lf 3326217)) (node (node (lf 10404369013426366930962) (lf 16577691740) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 17114325179) (lf 9150666052579048063144) (lf 3195229)) (node (node (lf 11745419399) (lf 140746884644876) (lf 11745419399) (lf 11745419399)) (lf 15906611405) (lf 141303419314353) (lf 136355549151352)) (node (node (lf 16040583343) (lf 122060555403356) (lf 16040583343) (lf 16040583343)) (lf 6376104027) (lf 141304224768189) (lf 7896161319033439420456))) (node (node (node (lf 96766755176584) (lf 9150593983432754987092) (lf 96766755176584) (lf 96766755176584)) (lf 1548349) (lf 130307766132963) (lf 3440927)) (node (node (lf 1279072873654468620) (lf 6936606350433440595976) (lf 1279072873654468620) (lf 1279072873654468620)) (lf 141300197695665) (lf 1639378441399517284) (lf 3342701)) (node (node (lf 11879653513) (lf 8781641047976964751372) (lf 11879653513) (lf 11879653513)) (lf 184724396580942) (lf 8389566565) (lf 9150539907251877609496)) (node (node (lf 132503030800529) (lf 8707755012281399296048) (lf 132503030800529) (lf 132503030800529)) (lf 68725987057755) (lf 9445872513899808129212) (lf 7896071249239915102252))))))
set_option maxRecDepth 524288 in
private def p20914 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4945624973835e06b44b94ac184d20a92335c6b30cd52abe07a805a8e2f1c5c4db4a898c220fa41b0811108c610941df84468e2f0da438b89c8940f155430685488e2f281c38b89d115822aba34bc6870e221a5a503ca07158604641b2833f155e247c3bc86f5004a1c443438ad900e201dc4a880f515111c5e56f87168dbf1c4c36f47179586046419f8aaf0ef2271c37a80f90e2d2b7e5618ae115be2abc1b0861106ca0fa423184470dea2b8e388866f0b460fa40938119067e1de413480dd01e610941dfc39f077d2b8650389cd13ce254256fc36b139d2b0e56189b695bb168c1df4a5f8dee1c4c52f4acf8df629442074ac386d6281c561836906ca274455789c9139e184437a86f70df61c4438987050d0e1b4c3708acf08962b6e2278388959f0d941b489c906d6273c3088acf138e233c19f834d06aa0fd44c680f908220e6c56c80750a921534017855514820c7256cc34103962b5e134819895ab01d4569c02500fd2b361f4861115992b461b4836b06ca0d044e889c9139e20bc30889c7159f0fa4566c4630895281e0d081a5140d2b2e012807700dd2b261ae8ac7892a0c62562c0890bfd2b0e1a089cd0a062b0637b87130da62afa4f3c01f13cd2afe2308388957b022455dc3f501d52ae602d8ab78cd61acc36c8388955f0d044e689b7035e140a556c01f00b12aae1c481ed151b1a7c36b4a5f8da60e224f3c341156d23762d1859f089923662d1859f088d21ce09482e300e9214e0c180529077015c33086630e221c4c337865b01b6002401e404586b2116c022846113cd19ce00f803c808b0114339482f939a2ad44a8467388b619ca3bcc125131919ce1ac8367138d17a63828672808b2aac2f4804506b60dac3bc8ab89057116c4f2477986b2113c1a6834b0c22112c415845b105e03d43bc482f824a2642415c45b13751de619f834b069a113c308844b02320d6422d877913c51f762ac8548823f0a1c0cc40b581ba037c05a8a5f023d1de60d9805b0cc21c5e388866f0c1709a406e45e986b20d74167c45b12a909862ef85e90af5086e0158337065d0116227836b15560d6c22d8369069a0d2c55d86110896111c093812900622af42d1803100aa09fc30e834f06960d6446e89e311b62abc2598327048e2ab412482fb00d615242ac807f135a0b3c02282d30c161c5c10d404590a607943ee804504c21de41ea88728437092413f86a10d6a0bc412488d904fe087c10d883a859f20bc41582cf0c162a341784aaf86b200c41a7834b065e153419b81cb03b6248c55789ac957b0d641a58aa713c12aee1b58ab988b60d644f24a898dea1bf438886e90cde19a45444ab79562016255ac5db036603ec2818a399472016a559c217042a0072558ca390a052abe0d88a56955b01c4299875095570d641b48aa988b6277a4bec45b12f9295e00f816d14ad2a9e2548335065d286e2e68502942b194c29b864c8d3f1ba434f4a138db21b8c1c0833f081928465088a1308aa116c50d4a139422284c2288a149423115c230845d1421063e0c780d100a52a961ac83a5062d2a8e0a984a295431ba437e453586ba019a12fc25f01a514b629a852d06ad2a7e06083bc8c37167c30d4a9d8112007254dc261032109de10982769533253407b89ac952f016454ac66b0d661b641c146cf8d9e0d22549c0590d570e0433cc66b0d661b6213bc2dd04ed16be2ce85ae82031aac38c867902012a4601e865d8e1a1972547c7130ded09be105826e951b1ad438bc7190e2d2a2e11f83049513015c00180da950f1aec37a4a8594761982541c0c315030e341df4a7f8dca1c443684a7d81ee243253dc2e30a8d297e1178a5f0cfd29e62cf85b90c3129de2d084cf148129d62dc85fa94e716342fe424b84d6092a520c46d09711a8e38a86a28497092c104816b148208722bbc577048d29c6113814a8c0713ac2814165826205922ffc3ef01d515ae301856b0bfd29be2d180bd071a0ef23bfc59d0b061dfa536c21304ed299e2ce8a6694d7162c3004a6985960bce17986a5845e1a9435a47e18b3a1f82183c5a102ba11cc25b4303860e08cc1814a6784c216142d8489590ba2254310889694cb022407546f384be064217bc2ff05ee091a32cc6590de5298e0e2836300c929861b0811100c51a4e0e9822f0d26297e38786a88b6716742d94a5d86ba01922d9c2610b651fae0db80648f0f02f4069478382b212ea3bfc2610b611df63be877f0f060f0c3c347e584c616ca3f0c2630b611e063c087e70fd60f0c3f147818f021f941e287e08f030f241e787de8efb1dec3c083c50ef91dee1e483cf0ef5296e0b0846d096d29662c185ac94af016451ac1e90cc61c4c34c404f80de01c4028804f01860b8412f8a3494ab1c443434a538cce294638286e08d1b19643464a4f89de0d5a526c3f10af51a26389868894970fd41ab4a49804600f2523c4ed03a2065a0c6c18d00a1291638a87088d771c4435d4a4389d61402520c22f0d421a9638c86a4947f05fc0284a3d8d0e1c443304a3b8e2219ba51cc6fd0dd219a2049c093003928de1bc854a946b16840ac824694670df403a4a3182720072517c35d063128b612d80d28a7f167c29f889382c212f23f8c89309861fc2515c159096d28a605e83bc944f062c0bd8246944b00cc19944a388d6128a09ac1350039) (ReplayFast.packedGroup 6 0x13a387c36716151c361b383828d0f0df4343470b89ee281a382c37915d11bc62cc8aa28c130f543bd44a38b32128a192c5970c110c861848320843b0c24192420984120872191c309064516fe10985be8dcb0dec38b46db86ce2bba35cc375154d1ace1bc8acc8d5b1ae4356422f8e1e08ba347c6b30d1d19de35986768d531c4c35440158e260052153c715054d021638c80848d231c64348467d8e3219f2366c7050e3d1b2e38686f08d931c3436d46bf8e1a1afa32bc7110cad195638886548d8f1c4437245698e1615a21a4c6cb06911b1636483488d531b1c1a4466d8d9a0d2232bc6c5069108be354822e810b19b404240158cae005232ac65500292a7e1ca8a9e9483168452047e58b3a1f9252cc59d14b1296e2d08a5a8f0716843c146198b3e186213ec21304f909ee109827a8b6316742d845ad8b3a16b225cc5a10971224e2d08892897b168425e44b58b4212d2515c5a1145512de2d084b68977168425d4a298b4628a21ddc5a307750ef62d183bc8783168c1e0477f86fa2b8226cc4d90efd1b9e38286e696530d641d18b27893a0c72592c37506ad2b0e1f68ac2964705fc0264b2186960d442124b1f83aa0592383c1d5048d1ba63748706963b1204248857a96370d6458cc33d06312c5e3038528962b0df40ed85468cc71c4c3318b128053009c0144b1383560162588c33d154900a60148246961f06ac02e4b0d8356016a585c01f1615197e359865e96172a5402b4b098b1217ea583c5db081d291601186728d4f08bc2b48a450d4d1a2e19f868a960b07240a74ae1805e07740384ad18b121802567c121048d2b0e1f5857a9583003c06f4abd92a603d44c74a898d1a19d22c0c64f0b021942338c7130ce129d64e980f9131d292600d80aa8e2f0fd40928716933f253c468c9bb01ee262a32dc65b10771c4c33142e9803e0ba23d4c3e908491c761e884108e2f03ac384c01700dd1bee2e1861a8def176c28146eb803e20ea370c47902951ac6012804c8d0f184c0ef85488d031a0407d80f912911a064aa80f5132114b61a0833f0bb614b2337c5d708ba216a318c005032d18be1c6857a85d71554175460b88f21332296cacf0a050bae2d5864a85d305b452440398e2e0d9c01c89b8854f1c242b440398e2e0db41b389d50e2e0d9c01c89d8854729d406f421982060224056416984d2267a05ac019029100e60d782a30e2e0d9c1a0833f13a6176c28186f50dee1bec38887130e0a19bc32d86b10dc200e408c8125131e03e430540398e2e0d9c1b789db0546274c29681e306ca0cfc05a840f0072113c152826704d2263c1fa80ed089603c43088017060615ac037805f100902d607980f9157a263a01cc71706ce0dbc4ed82ed13ba184415189d30a5a0d9419f8411081e0e6c227844b07ea0d9c4c782e905d60d9456589210046234446a836d067e09a415380b501be08640b48081000600e4055452d8e2e0d9c151852c8a731bac340452d868227644e98ab512a50a8e2968a8908ce2a2438b852d054618ba1dfc3cd0f510a8e227836706ca0d0419f89d913ba06bc2ea82ed0a061bd437b86fb0e221c4c382866f0d0e1a6438e86b10c62181429c82a505460efc08c8125131e038453ac00f03350efe10c80f311ae0fa422681eb039601d400b802d077e02b229cc3e904ce09a44c781250a711bf6002819a8c5f2c1423186fc8a5b1c5c544852c8a73042c076452d86da0d9c4ea836713b206bc1f48ac303c60c0c1b7836706ca0d044ee89db0baa0bb428186f70df61c4c38286990e3a1ac42968125131e0d8456080f3074a1092296c3e906c22b2c22589210c0a18bc2d283e9089607b40b3816d13ae0d5c296853910be137c2c48a7495872c1437ec367068227644ee8953035e175428186fd0dd219a402d80f301ea2b0c4c74a898e2e0d9c4ec871715a20db41b389d506de0d9c1b288d713b62b340938a8895a31c5c5828717035e0d045688503160e0d9c1b28acd023204944a9898f01ea2b82583c36f06ce276a582c36706da2752581c4790a012b4638b83590b9a0dbc1b6836713aa0d9456889da96030e2457fc40d15fb1b7c3694afb824a2af257cc6f70e261b4a568cacd024e2b42507cab700b11c5e38b89b680830d64507403f8082000401f4af1847e0c02571c3a50639283e507842295070e8c1ce8aae941f0e8c1ce8ad692e7168c541415782ae078213cc21304f11c5e38b89c48ef3009403b80708e2f1c5c3bc89cd0bb6271a3bcc3690ef22722417c07714c11de61b587790e2e17344b98127141e0d841b2882f15a2274256bcaaf06ad2b461f484630c22108c2238a818b462a02557c4f709ea15ea4b9c7790e2e17344b98a0f8baa27324b9c36512e62b344e8497386d620be1f48361141e118c08884268ef31de41a0882f138d1a2e56b82690d1617a406e477995e227144e687170baa0d644b9836b07d20d94568895113a2273c3bc8aaf08c618443308ae3088d2bde0b3814a95eb052c579c223048d2bc64e2836913912bbe1b5836914192bb60d2850294eb0fa45668a7508952bae0b6803c95d3185c2254ae78c2215222c0c5810c0116fe2df82788073032401c46af8e261aba572c25b06012b8619f86f50dfa1c44374866f0cd2036c001805c95af0d0456b4adf81a2091a56cc1c90e911c5e38b89c49587)) (q (ReplayFast.packedGroup 6 0x98c0694c5d8032053262dc1d10331316619c802b04d9299e1ac835689b31364533831a8b6b00c41bb8070864b16d41924c5789de146262ac5b90c35314e1f4837906ad31461c183410a01313e1b58382987f0c2461f4a378c2228da626c023184f2c2c5d2cc370e192d3e27385cd0a312bbe32b86f50a0504be0978155032d282e1aa8516941300b417b49fb88c623c24fcc3a117452676088806691e70e9c59841b7892a060418e81b7029e029403347a9823209e407841bf8cd6284a00ac0151372309c19e89b7134e26e43d4830907021b445e889bb00f22cf452e8103037e262c4e083e515991ea6227845b08aa26ec4de8111074a1ea2478c379169d005600a891c917b12342ae831d074e0e840dc8ba08dfb1a2441d84eb03561aa402c83dd000a2bbc07740d78d1220ec27581ab0d52016c02c80d70df900564db8015129d0eae1a48a51081500564dc8c27067a007c0118309097e310c02b805901e6067c0d588f108b603dc1c086d30da21b5435d865d06460874522803b07620eb41d5849f02ce054c064825102e21a0c00a808901522e9405383130742084450588bd0aba2bec4fd48bd974202162ce84de802b267445e848d02920214096801491e328242468ae3063a27e447988f1074e0e842ae8ba18a3a145c2dd8ba094132f445044c4b891a2d725f9cb4907be2fca624c4950639310e41d8c430da60e02623c4f309e20e8c622c39d0af5310e01186610cca1aec32e803b07960c8a620caa10a0130fe58584e90d891b66368837e8cbf197c36c4a0b933a2bec5054c3d8bd6108a5e4c49b179130ee24d8b1a987316fc0784c378d7e1b5261ac37b089130ce2808c3195f21c32617cb8d155d30b636b83829857007c33cc70d0cf20162614c3e50d51309e1b389b690a703444294c2580ee018a611c145015d308627785489437067c50d4c1f885216ec27c4c0b954a302c5714c1d830605d409a8c1b810e091a50dca1b08512d0603c8b4098330cd45644c17867a28ba60ac1df00e52e4e1b78b9298271c1c608c12700dd303e00b80aa981b0d7418b831d1817125419e4c0987e6301e1f88bf48d8b1afc3624c0596f20d5a10cc219028a14d2601c4eb0d512e3e19d8b8e95972b2c170877898030dec0948aca97ff0dd456b4bfd89d606940cb4bfb89d6065a5d9c0ef176603aa027c37700560cbc027832c97f3090c0f04427884e10942c585bb0af501f603e81bf00c92fde1fc83f717eb121424b857a940f01e45034bf394a20d221e1c3c306452fbe19b8aa482f3009403d870702f22fba5f8c24717df03443584bed86e2195a5f5c089003a04c4123812303ae01b2383c06f0e0e01c25f4c3990af52f9e16d827897cb07740ef82469647009403d8b2297c7049c09482468e0f0b843834a3f804a01ec51f4be1872a2b725efc3dd06ad2f760838bdb811203ba5ecc35701de171c13c4b4d969a02b21dac3b507312f5e04583b307312f5623c8bd3835614025e8c49515c51ab609f801c8ad309bc3568568979f00b4017824697630d6c5d84bcd869a0fe41fb8bcb965e0c72585c36f16152b3e0918ace976b02245da8a64979306e40a74bc797460d5a5e2c50109ce0d5a5e1c5c508992f061d08b2e94972abc5254a3d89d606ac0cd8a3d00b52efe2268449177b18442344bbb806a091a5dcc4e90a012ede2778a4a976b10a40778bb385ba16fa5d8c49b16bd2ebe19b83a5175b02a405680b9169b0954069471588f22d32136c3750e2909ae135826d0d4d2eae1b181c500cd2ea62778b248b5f161c2d74321875a0c825d3c089014e04dc00e4ba5814e164c054432186de12841904ba389e62e86278857a973f127c2a34b9d8b9a102a5cdc3ad06452e66561857b09e60d5a5cbc48d15c52e561ad8356972713b43544b9182ce00f25c7c35b091a0c625b7c35b16dd16be12b85ae971b022c1cc4b8b80360522339caad0cb619ca5c4c83b170f068c02c4b8586b6121424b8313158610a4284835697070fdc2bd45f186be144c2f88ac306ad2e0616d85be96ff2dfc1744b5f89de06e45af4b7f8cb62ab25bec49b15c52dee1be8aca96f30fcc2bd4b77801608725bac35f16e717ac2894b7186b60cdc5b7c49b06312db60df8a5c96d7198402e4b6989360c725b3c46d096d202619e880896cb11e458c4b63871a0ef25b0c0a5029d2d7e2a9851696bb13bc2a7851696930f7c5a44b5b8cd6015a5acc35b092e146c2c5831c96af162c2fe4b5586b62d4e2ae848d0a2d2d4628d842106392d3e3088446969b17342824b4b8ba6141a195c4a906552d26228840c94970de45254b4788f20e6c18e4b458ba6140a5a1ca6f06592cfe59f8196968306dc0304b3f8d1e1b3a59ec35d00c52cee07b805a890704cc2414b39862602aa59bc2a70dd91a9612786a4966b04c400e4b3387ca0372598c3a10af52cbe244849d0af51a9635282f0965728ec1f28b2b01b52cb651d83e501be2cae00886569617128410e46c38a4e1ba43614aef84ce066a574c01f00ad2b8e1ac8ae295c304b400e4acd89d6195a553c33515492a8e0d88aac940f076c039477b86ea0cb2241c483094a11da38fc377006201d238cc3eb07da12242bd45c58b8a0b7c13c47178036029a38ac4a9065d062601886b882f305e40c482468e270ddc018806e8e230d6418c404f804a) (q (ReplayFast.packedGroup 6 0x59269dc089020a029a076c10b07de03b2666c3f51999109e213835698e31c4c63885b49a73214c1234d3783a2149a5eec3ef17b934d60128ab29a6705f4698c223029d2e460108b91016932660128c9891a3015434088d09a5f03ec4e94d2d999a045a529ca5300b930460168c109a570f9407b840e9a53069c4994d278b42168c692c0310665348e4e180fb13c924561f283df122928661b58369143134861b58367139d347e2d08332998f06f46634b9986be2e6268ec36f0645346e1b483e70cad07ce0a78c5d03fe07cc0384bed87be13b45f64c898aba3222585c0231615341e0be8d069a330dec012807b1825345e05f80b9014d1c1e03781210e0d34561bd812500de07bc03a4d138112041411380ac97070fe45c14d11824a2b12686c83b1a19343e1a683550a35343636983869a1704c40a44d0986f601d2683c21f029d34161998d038b46030c12340858b42021258bc371162d340606786b0993301ec0384b2d81f22cb25d7c1b31931079612681e495132ebc55247f583422a2206dc0f701b50a3e14787f48433086467f4ca987ca32a21a1c013068506de1ae81b696a706e45a94a7b88ea29ea679c36319e51dce1ba8772944b0dd45124c5f817a317a503c37d140d1bc626186f090e70dec439499d86c2267267fc35d0639120e27a8482953f168c54f4cfd844e053a663c35f198d29fe1ef843694f7171c27c443994fe10e2515ca7b0a8511b623684d5145533ee56184290b9a141a67cc49506352b160838ac499ef0cdc18c4c8f86ce323a67ac3ef021a10a2679c1c700c9063619d818c99e30dcc1ab4cef8702300c3694ced812a0072579cac115e533ae0d18a5699d3071428d4ce780f231aa672c10315f5324e23c8c928fd70d743f545858b0a16b220ac39d082a2b5a671c479177133861b583830cc61b4a66fca57039616d266ec83b0da6326a32dc1ab18550ba600f82e90cb6323266dc30907be0db432b4cd9838a2d845d54cd786b60c7266ac0230a81334e01186610d761502668c40d06d231a263ac83b18e92da61ad8b68999f0cdc18b4ccd811203c2665c38d077533261ef8bec992b009403d8c6a8a9711e457142b185622e022a2c54b06a615125cdc36300cd2cd62298c830dba3252560c035166915061b68b9a8a7b14f42a08356933f1a044cf45b7844e0532137c5b704dd066616d827c832b295451d8199032a0d1c5604a8584c2193206dc3e501b62a1402d47f38aa61fca2c3c2bb0391095e2c382570b61331e2fb8518998b16143f04a8987ca09a46548a8918b5330e0e082989983042c0334cbf835a03ec02d4cbd8e1a2e265c486d29977007c65cc05910761b4c62745f58bea15ea65bc4b3048d32d60818062996707040324cb18382019a152c2ed0549316e2768c5a8cbf008c32f870c8a5700c436b852b0dd20d1c292405180560142596c26909da2cb2657cafd081d32b6079805a99571b2436a4c6b83b631aa51ac019060e0cba361c36f0d86323a25ac46d0969197e32f803c868b28d402d42a58bae0a921a1c34300220d1465482690cea1a340cd4ca984d203e406f4ca7844e051a136c03104d932960828afa994705d409881469943021c06780aa81b703dc06d4c9f94a6016a64ec37b00dd14ae1bb86d70da21ba43638439086a04641d480750666072c24f852a870f114c1c34c9b870601141c44a0b869a282a64cc5db09d22ac264bc37d006212bc1974b5d86d60e12336c48f06c607145ae42298292053c09982290af50d2627581a904d20d2433685e90d1a037c0078c6c992b0f7c5834c93834a13ac1c28af90a01324619d8318894704bc2514c8f80460872646c1b100b1121624284971586108a645c0c307793226247851496b7103c371cb5b0dc502460488398958f0cd45634c3d87d2118c61e474f8e2610fc3a74c7d98fa016a5ddc33516dd00ce0198bba990f0d7418b47a3824a03c23cec7a30f560a043ce4c8594920532616c6ab00ad303e018837706590cae1ba832a94d308fc11980d28ffb02ac3fdc01b02951e4e607804c8f1f0d6418e429f822602ba14cc361022a019a04bc09700390a3e14c829f051e20ca14ac2950fea1e3c14087928feb0a54142828b0fe91fce0dc8c56852b1e443f982950ff51fe653488050ff20a043fe4a6994d21fec14687f494d30a1c14b87f2817702ec05b801c90d7084410b80ac90cf154462b4777818200723b9c4af06650f2e1aa83510b42167c2a643c98ee60f2c3ba83c90eed0f2e1e683cb10d51dce431877307aa219a0f2c1e502a229a2512c4af1449221622a838786d20e1a43fc355069a154428947c3898a1f0a43cc35506a221d62d0859f0a851df6019832e8c1307ac01c869f18590f463be860907a20f2c1e3887e87a321e41e888848c130f4c30483cd10e9306e05780a90422306a014c02900a521b63ed886d098e21c2641c4e906d6195a3eec6110fb910ee08c83a9087532063308b1298ff03dc1f280da98fb294c2064c7b8da60e0a63cc36918ef31cc63ac6d318dd31ce1ef83690d5131c617081e098df116c1c04ab195620172027c337009d31b6275819a8647008c1914c6b86fa01c2634cafd070901f61b1807c8a3b0df43bc45158a2a0d3c28e4c678a6631960b084b698c70fd40764c61803a2acc0ad82468b7716ec2de835698bf) (ReplayFast.packedGroup 6 0x12461ad81130bee2a941d28ae3170a0d44214448182260e945718359090212445908ac3183e299a64cc01f044e008c522803b02ce03246d54c95830212545d74c3f8302371a61acb3513d1304e36b838697ab36a41bf4b77824a01d2591c31f13ae2c2c35e8a8f187627642748bd5163528fe18f807b13471b144ec47038352253a373c37b18251b861fa812518691b1619e8b6e8d83340466a41f180ea07c4037432186de0eb466a86070d821b9c21a42c387ea0494075425b80f22db2101c267031b0494666417f80460dbc61f417986120f7c0a3c6c519a9034623784f880f701ec0a38c9511d901ee03d8147147e325419b89ce80f701ec0a3817f1646325419089f480f7051c03d8c950fd625740128ab302f206ac0c683670612051c64a80d107062a5c36986d10002035c35d8541134506360a38c9513b5051e0a38d27119e2c8c0bf8147064223a40a3807b0fd622b403d8025028e063446b88e50942362c0d5819d11c2072c6ab41bb835631020cec4e906de149c38087030d121afc5bb8bfa828f05fc591807b04061fac0a3832112b5051e101807b0fd613b40dd8025031a256451f833712a21284559817f1646362c4ab837b1a32326412d8255039636543808a8f0d121b840cf81a9129e051c0a7812d08f2067427f82670585080e0bf8b23147e375419b820306422732370ca8f0d122ee43708bfa9bab06ec591817f004a01ec0c68ab3040637540bc832113d537562158dd7064237526efcba31b89375e19089ee84070094559807b037605fc5918c4f0da620ec5478179019e03446eb806d02560b64101819f036a016c5dc854b11a137760798ddb81121bf20ddca3f066e27140dd8025156605e44ea4dd782fe01ec6eb432196d206e424d80a3029d06ee1848ddb06421af45c983e7131e034659180d1019e009455981ba9bb7009403d818d13ad37660818b3c9baf07540eb887096430e945904dd593d6362e1908d018d7e362a620c36b152e00046134c1188f231025f8c5750bf52fae05e83c095f32be45dc41bb80f62faa030c1bb00c1260e1bd8c109043255c1ef895484bb09741e8481f86d60da44c147d3903e1f4c26288208dc304b437048719a022fc22fac3930779178e21f83bc8aef178c2fa456f8ade15da437c87110de13143ed40d9860e0522007c0d901ba003c1a3819a9b47368c4cb4dd382fa05cc1234dd1834e2702630c9c101f6278a154c2a901e1057e630815f048d373e134833f06820a8a6e6c1bd0a2a17cc5d04c4386ce310a6e5c355085137264f180f7132d0ab615680ac9b8f123c5d74dc58bee0d7c28d4a7d94fa248a590c113164105e668c837b046a08cc0bc4a65820a29926e1c211042a051a57ac37b024a01ba00ccd61003200b457a4b1f806205cc2598b1e969b041c0908b4d015116be0da814f040a0bf42d74165805e05926e0c2fd04092dae5f680fb16d50b0e2e682c29a0f06d46834dbf9b2a36f637486d7189d36ee0da82049b7300ac1984db780660ee41994db58b3e15126d9c3df081536c624f8d949b5f089c6d54dad868e102a498c3df126136ae38b8ca69b531b4c5478d6e975f06d467e45bf83562ab219cc5bf0b8a193a028c33900a1163607d8bae8927124c2c6814e9b4f076430985449b4b09a407a819516d5165e018832c8a4b165c2cc85249a77089c69d4bb5820e0fbc5da4b2186960d441bd8b21085217bc2334da381ea27026bec0871af93686567871e9b3f04cc00e4d9d8392087c12347bf898e1efa25dc1610975099610f82649b2b0dac6ca4b899712313a26bc4d70ac128861b48a209b3700c41bb832f1b3316d40b08c709b2f09a462d4b3f801e2cfa6cac4e90a4d364e1d4811914fd02be11180ae9b23116c6b386d986d61b6261bc885186e15026c7caf906fd33be22d8cee95df0f945774505835e14126c6c5db01f2103a6c5c6d51109362654f83328a0b176c27585049b0f0bb44ee4a29871a28a40534449889e112269fc10f044e1c5c69f4c0589d20dbc32b4a1b955e3012085c36b1369019e1b0810b07de286c0334d8587be300a6c1c5c704f5360609d801c9aff12cc1994d7d811204aa6bdc11108491e1e54f80ad015209543c34d79826611da576c4eb15d935de486810315f631cc4924d7588b60e226b9c453124935c60d785db1adf13a42814d6d8c2a172a6b5c361022210a2671c02100e12f6e0818bda8de306bc67146ed854e1bb43784d698576052a6b3c3e519052fe611f8bf8966b0f7c59a4d65811a00726b1c13103c1358610882150295357e0e080609abb0e0c546ca8d03d1018608780609ab7033c04380a89ab3128469b4183830605d412340ef820a03ba6abc37b00e1355623c8a42818f033c04380c6966f04944ab44a3844e32821c5c38b166e128a6a9c6d70dd234da6a8c6d3151e290a1a4c3e501f20d226a7c46510d134de2768d369a9b006c0a34cb7865a0cbc42983b9196d352e0948d4983be1c7a579c107158a0224056812102462bca171c2e30e3e0b64172864c85c70b8c16b864c9a4f0ddc6934d479542290a6a2c1af0ded1c261bd81250e1203c26a1ca9f0039290e0d28a4295df13a457745ff844e0b0a034c01706c2042c2ff806900c533061b08cc09a83077c0948a329a7f07046534d3d811a03c2255c36102160fbc21441658956)))) (q (q (ReplayFast.packedGroup 6 0x2241fc8bd88d8713b436146ff85461bfa40ecc09178d205e1d08811874e2e823e5cc0914151f260878cb08f8f13bc1bc8b948db315242a18161097110ce5fa83188863320c36c442f955e3202179c1df1465054e2cc824d02a60bca148c2a1052220ca216c42d10221f24219881c885b10bc3e3842d0f9510be2178431102d20e6141829b052620e2302c605112a22644304de986ba3092644c07f0b6927f619b802b00a5217e0d389fc8c0b181442f416582ee059210cc10304312e4e1848b9288ef121c23b4bd787e22f5a027cd35009d031e01380c697c306e464448f581822f82469c04311a5182602188f4883b13ec3044415883a1052135c20b04d514ae1b8852a845335841144de78b820d5a0c9c495030e0c6c0a780a300a5037e02b805b07ca000c354819301bd1f761bc87dc9bcb20ec3698d7493fb06ac0d189fc8407080c51e4de398d2103257fc38507362bfa5a1c3370056061c24a805319ee0c6c1a58b429bc3068c54b4dd786762b226eac07714c5122e1b1849b0cda2c6223fc47f091537460e2899c9b9f007c6214477826612bc23b4a0998d61dfc5044dcd838a145a361c4a103a21b0a3bec77d16c5371e25084e906de149a6b4cd690291217e44a885f1133189444c485f8c3e217a44cc62b1131370e29d816108e103be1fc80ee99eb022454442ad855a33d2668c45307be33426d5c47919fd36a667f85350a2210a25ceccff0a260e6c5ce4cf18a96290a4b9c3790a9a151c308856686a713cc1a9802b199e25cc1c6832c98c734b4631429987ea33c20e3c1c7053134760128af49a330a8c3674d098b7629aa541c1250895219e5418c808bdb17b44334cef866614cc3ac4ce181ee2ba264ac36b18dd323e0848cb0987b0d7c61e4bdd804a3422376c15d08e612e2156c11301120ab45ee42958b3211ac376428f852a0a3c647879905061e6a647c29305121e8223bc4f108ed25ce5fa8cf691e30fa447889730d6532061ac8c52986701c4170806e9823126c0a4468f86be17ac433467781ee015a151c6770d1e0a8a5d2cba5191d035e41d8b13000e035a590c03106ee0cba573cc4f11cf1b4c54b8689119b001452348a986f22b9a41bc1b90302123c0a7469789de0d7c62941bf837e2ba206cca4703a21a5c0f44043906e239c69a80d9008606c4118823b0422085c45486d31076016c0798b2091531c345aa88cc8087010c4544ad386fa28cc569807296470d6c246851291b7039c08b4837906e231e0e188a0906f231c06c8043115206b441b805b10761b4c5be8d7511b520de10980fb01ea236c5ee88b6808720dc1ae8ab31646084410b810f1966010c0534b23964620da602c10f0a692f560b6865e906f20dc5cd84eb11cd20de46380d915662e6c4738d35106e00c44664837835e078c11c8231042a084c1088c330e1a11e436986d7145e052c547869f02ce064426d850303da0a5c1438836973707144504b99868e1042475c1ab1183007c54b48a1842a084424d814c81b323040bf807b114222a400f8ab30062233406c8c4311d62c4c5d888e696d70d7c5d4486b822221aa5aac03115652d360158ab28e130fd43844b2d8f620a343d04b23846208ec1088217021e2c8606980a69617071c5cd4255815209540564a87834e2daa245c48b1731165e01883770b2d24c6498892e8b2f165c51a8d42947f003464149a385ee194245ec01f19c11e0e3348c1115c505ce01883771a4e05cc0be878290430e94571835902260fa45eb8a67085211bc2bb480988f20e6c18d47eb947606a46e78b2c81df022413980ee8f072f8c0f8470383de1c7a25ac4b50e251afe1cd8d128bff06d42ff44b583f21c7a238c471096d120624a8710875703640bfc0790fd503661d5817f063e01ec25a817f00f60c7c240851f075606d406c892711fa06ac250831f1011120603d817f075623f448e892709420c7c6668923090212d6362892889030dbc0d9858d0bb600046b78a8704390eae64a807b02fe2284451891d075612d449443ab80f605fc47e8921036612541d54449874a12021d5c36f15c6248c2ed845b17a905fe1d5844902fe30ac62681a7137e30ac0cf8c4f0e1e124e36a80f30cba32620bfc07b13ae124c4dc8a3f063e05fc3818c0b13a5124e18f807b1346007c2c68b2313a511261d5895916161afc36a870d12a50eae1d58449185632540d5819f1ba2126c0c08c8916aa2da424983a1117912060448b4d1589112646b88d30756007c184851f08922c8424089d913a61c0c6028c808e070f7c1f289d5194a263a224c4ed11ae234c00f836f061226e40d3844913b20d6c246831d15c60e841d389d31a5e2e8c5b5805d13aa19841bd87030cad11264dc801f17a216344e943ab92a622b4454836f0612147c27683ab12b611242408955104233ba1d5c8ad11520c241ad855d091a0c74571839b07420e9c4aa845b1746144c0bc85cd12ae1e0c1d5470387ba2e52224c94f06de0c243818bd112aa176c6b786f515421aec6b38bed180a1b5c68e894912ae0f741bf83a9024a0dec224482192aa20841f28ca512912d060818b40917b15740c08dc31a311e0e1ee837b172912d61ad88bc81b31e0c25a80d89aaf126c58c4d19810a2e8a680c089022d333618f8b10983f022c0564b8587522e32590c35b091a157418e83a11b99) (ReplayFast.packedGroup 6 0x5b436a865d007e0f4c1e3818484db0f7c5a4829d081505de571814313390556028899500b226240b683830dae196436886bb0daa197401f835d02aa263445c88b5019a032c34f81e903da0b2c1d8822f0d6e1b4c547837302ee06142d3826d05e2264413f8b08876301640e6898884db0b2c02c8989117622dc35b82f103a21bdc4cc87c7132d061602c898902da1b5436486d70cb2133423c8cff15c60e6c4c8845b07ad05de4c68051132a01644c4816d0daa197436b8659075218d424f8d2482ab00dc18f8323163204761e6860a80a301644c488bb116a22e445b8051131a09b4486898f06ce2adc4a48ac907062e9436086d70da21b544c9869f0d76197419183b11722059c26d818502ee13740f481ed007e2f8c0aa82cb019a0f3411787cf0cfe04725c8c98f156e2524136890d00b22624028898d06ce0e0c36986890d82264c24a8cff06ba008c45d88b7172200145238999111e0e842418a1b86f2286a5c8ccff07061b4c36a8a8f0cba00ec0648ae31a7e26444c586f719b2265a55bc051131a263c1368c2b121909b66eb826d171e265a136c94900b2262424a833b09020c644c782f519ba016a028c26d030e014462c899900b226244c7836b00ee25245b88997154e264417a8c7500b509b660c8949121a2eec4cb805913122a8c41d86d3131e0cd4627826d1331266e22d8a9280b3016403d890c80b301640bf89488def13ac0d486f6919b2abc5ef4793883e106c2108040837f22544c5405980b2266c4cb4059803e2c4c4668059132a06fc553898c837f373c4c74059931e007c45d88b7172226343c9805910761b4c627899906ea266c4cb8a9707120da44f3844f132617340df899107d201024cdc98f003e1e4c02c883b0da6313c5d88998919b266c4c84793931e015445d88b7033e23344cc8c4f0da620ec5748793156e265c0d3898b09362da46238dc4956f263c46688bd133123364c78ab711992e464c78055189a1c3c61589990f262ade0d581a7132e262c2778553198d10561d18414902f126c40b8b6893f3162c4fc499b837e263a3c9c9490f2606ac6e447939292264445b8d468e2f252417a8dc9133e03cc11381c309362dbc0a6814f00961c5a17ac949133e264445d88b701e606c455b8a7d0f261b4c41d8a8f0d1201640028007044e2bb427585bd033617342e9840118e61aa44cc8267058a266c4c9836506ce009417a898d066e32da55bc949119b06fc4c847939aea26422dec1a3119a2e1a27ec3e501ee116c18483810da620ec36f86a900b613f469541bf97221e4c2de8ab700aa00dc03f836706d206fc4e489af0b6a2eec0d181cb14ae27a20dfc5bd17222adc02a803700fe1e4c5b4839b037e03dc6184b918f2616f41b5836906ca010c69089ed11da2e440df839b18ab0d6c5d9ccd717ae0c125c8c0f301ee2bec4cc4ab797621e4a507c5db16b51e4e3c985bd06d2116c1fe81ab034e27ac4e08ca51b922ada3c9c01f08b6283a2dec043003e116c54983810da620ec5748ce118aa351c07986d50cba067c1fe80551b561e4c1ad8b6909360e9c1d0808917222e8c6cf851b0af616f45d94dab8086007c22d8a9307021b4c41d8ae919c231546a386d50cba067c69d8227019200fc0b3849b029d351e0cf83fd00aa22ec4cf835b16d2126c1d383a10b6e2e8c099851b0bc215ea62ac04308b6007c54983810daa1974369883b15d2338462a808901e6067c1fe81ab11d231840778c991a2627341d383a10062342e6cf857a98ab06ac4cb4c3181e62da41ad804306d60d9c37288bb131a26641d383a108ee2de444c488186d2068c54947778346283a31ac03f079a132a08dc63518a902c6058811a81cb039413b40c5818a1dda40ec00500b91f060d08c5a8f472eac1b0849b16d2311c2108ce888af0e6c6d540a9815202ac11381168643115c19046cf89da0dbc36742178302053a109c213042e0fd43d147b781ae31ea3a3cd470cd11d0e6188a428e831d1c3a184c10e810c1624b881c85af26bc44089ac83ef0b5c0fb83048c9310fc23244058c92159a036c2d905ae01b2201c405080505d60ba8d0a8f6b26544f080f712b1100e3e087b508061eda554c5750c0101b6012806c910f11943d9488188a626aa43dc3630a2510264f189c101f2265a203c455155110162048405080e2202204c87b0812221a497c1330af5244e489890101ea24ba4a5c9a701f603e44a5434b86960d342254def803e36960d38da49bdb0b640954d7f806a0dd46bf4da39b46256a6e5c3ab123d36e64ae83ab12a12af61a78dca91232af44dc44e5944e13923f8cdb9065a0dd418347c38f8a1f0c3c644c5898a1fc44484793915a237c07d88ca809f01dc02745b384ae16cc2c287929bd713dc1ab4ab7956e2ba20dfc45b037d1c761f2871d1a5536a622e85d31a5535ee57c8c4e9ad72f5c5e547c78f8e13bc0e2847707e20fcc5ac857a99630dcc584c3e906c2044457183a51b5210946b584630b762c22641c1ab152532066be8a88978f0e946bd4ba194563152527c689180607440098bfc80cb01dc032489986fa293a447c3a719fd1fbe422828110b515ce2bc857307f51fb64c882691375131e4e08269132d05e61b68178898b13143f684c10fdd131626384c5111d0ca654f801d065203141e04895821e2c2a419ca6d04f2)) (q (ReplayFast.packedGroup 6 0x37844ac4a9586b6010c2468ab7003e0c744568a94956f0d9c55b81a313352ade02188ad16d22a563608ba512ae127c1bd83a707422e8c6bc8b791729272e4aa88b91359136e26d8037091519ce672805089b70d8c1b280371aae136c1b381c50ce51b0e133818d00a119ce2468cff073619cc29a44db8086237c4f289ad038a2eac24d8b6916de1b0c4f084db139619ea26dc4db16c127e607d8b068be3134c18b45b789de0df41af85b70be127462ed85030a5a363a4e5c9f90a2919ce54a8c6e8cab34844e78af907050d9601b8655135227444a8807f03462ab441d86d306ca272c5e88d75138d0d960d18aad10761b4c0b68a57070619cc0e5836519c52a66647805093a319544d48a99006e2adc54c89cd06ba12545e8831d138e0e6c22d83890da61b7c54789d1104a1bdc4db4ab7939a0d743e48b19007211e46a883829533233c01b87a316d22eac4e3839b0916273c6278a958da61b7c4e8c0f308b6103408183e500a120de099814c8d9b00dc362465582fe195234ec3830da62a3c37b465592a218e44e78bb1139a06ac275865513961254556883b0da6007c64d8a9707120c741b489c9157e116c4e888f1138d1956556883b0da619a4550807b097e326c5b285008c7318e40bf86548c73147c31c8db90d3a1b3231cc3ab00f218e234ec0550d391b3632a851f1b720eac36681ab13991b3603d86c48d3b195428f8db9075606ac4e68c3f034e26da32ac51f197636e231cca63139a06a46af89b68b7301ec6e5892a8b270df42a784ef106e076c0dc81810a9208142dc8c3f0c7229ca26ac149029e04cc2c9857a841f1b3434e420d841a083c32a415982b213545204a8b8a6a029467f462f89e22e522c7c58f0c5d2a0e232875894eb07044d346fb870a058e57e840a82bb05740b1801c8c371bec6f3861a94b32a640284a53806216d41bb81cb1b620cca4fbc337181d26660fa864a932f08d4578499594ea26e24c9c109161526460d7822e931f08dc1208300931b08d4121819088972b74061844a921b25542ed894e8fd703e43f5423b847624321cfc4f3073d262e0d08d9681630b3405846cf86121b3a3d1cb9b0f4526261b18ce88fe300ac3f8429185360a424a4c35b189505960ee8164853b0e4c14e403586ea00d2497c363173920861b9882086a70d3c1a947eb94aa1faa00cc02f0031243611a8db68e9f1d3c60741938676064a478c46311e10d460d18350881f294c20748bb84d2003a45cc01f197922de1bd83f31bd50c161ad8304916b08d454547a7965a0a0414b87a6905315b45f845438cfe29042a143d986ce0f64655838086570cd4195445f951e1b7c22f85d31b5a2d12413c95f035627da412c1c10a69201e4d6880588b626aa401c1a512991f3e0d589d88f8f06ac4a74027804e35923c9c3f506f62a0a318c1ab0c622c4a3c8c33b066e12e22f1c0c30bc514462888ad08f13108453540e5855e039238bc2cb05dd09be54a805a8203040413740c78776031a35bcbcf00e91aae22e89dc82c316840b082468cff150c0b085488cf70d6c24d851688670d6c219462b8dda0072310c4ef0a9e150a30fc35d00ee32ca1cfc55b0bba144a1a8c39f06a1182e277835f06fa21d456188988b6f0d0444c450f825a2bda284c1c31bbd13765718059165d13361f685bb08510cbe57183a506b2016459784890aee0fb421442c58bc217cc5b4849b074224bc19742718af609c416244b394b216143c7447f8d563232213c39d1586109a221c4af1af10f5e561839d155e299a1d8c5090a1e0d5a1cfc39f100a187c401439f8c4a188441243519052201c3158826855b0d641d282ac86830fac1a8847e865f070c2db42f5847a08cc0c842f184ee1e4214ec443191509b636f86a9169e103a103cdd3040d08be11781a1138108be0d1895b033e301202cc08b00b106fe1d98332830b349c46740598226089c1cf80ac80a3014402c8989034606940d08949037e265a07fcc3302550146028898e806b00d4259832e819b116c6f1405180b2262445d88b7019a252407f899700a2263438686d310762a3c02d80f305ea0d6459483a515c611e42448cfa80a3033407f899700a20614066805100b226244a480ff132e016c5f782f4830b19a441d8aa10da60e0c64d8341160633da07fc0cd01fe26345b88051929201444ca8059131224340bbc07f19bd03fe02c8989019a2524615870d121a1b4c41d8b6900b60e9438b40cd819a24341ae80ff038a01920aac4a103a2067207fc99706ba03344868051132a01644c488bb116e01dc0278de9196626344c5870d0da61b5c2758a8f0dd2140437b8479132233fc07e899903a2371a07ec37d0f25033602c898900a226540b68055117622d445c88b701fe0cfc1b2836906d60d9c4c98999131a05544c8845b07121b4c36b86d50dbe2a3c34f865d03d200fc1d881cf019a032c3e38185045e265c206867b0dee03f20aaccc3161103fe02c898900a226540b68055116a22e41c186d30dae1b5436f869f0cba07a40f6803f0596032406680cb076208bc33d8155030a05dc4c98d3f08aa262c136899101fe0e94088878882ef22e445a8059131201444ca816d07061b5432e803f019a032c36b869f03d207b416583b1045e19ec36986df00aa05544c9845502ee26440c28b4904da03f20c2c0591312) (q (ReplayFast.packedGroup 6 0x42403b891f054a01441b388a306ba010c44c83dd07ee0fe42098bf516310a96152892307ca0d9c1848895125210766018c7a854b246c48e892301f20d9c184837d03420d24134892909de1c3436986d10ce21abc35d819519520a940e58009125a08742a88b9e882713bc491848d0a9e071c634892e84a72dec1b1889901ce018a0e3c45b1245047e2e4827a8213047c0e38d2104a604244d489cf082629844e3441394ba107452786d30826014468e83871391104e0cf81c10c3e26da0e0c343069104265308309167a03cc52e81c1136a26b420980511a3a04244d78b35134d104e1a48a7483830c2459e80f30382109c68e81091bae104c0aa8c35137d109e02883091bae3644209c15513c107061848a5d13ca13ac0e080511a3a31dc4f641c1869207044e14253823e071c69080151256247c184825305472984491425386ba104c6374155834a05520e3c11f14c2047c21381c7023e348412982a303a2298c6eb89ef0ac212843a584bb0eb90a8e2768309167a03cc52e819f136626b467989a7054631dc0288d1d135d071e08f8015038d109e53189cc883b0f941ef80511a3a27220e3ca631251047e00a8077123624ac0e380151252247c14a84271246330c48e81d109d2313c20e86d3151e1a2408f8d6e884f0d741848c4f08271b4c3688a8f1ace1bdc028838b991e24720e3c01500ee246c495891f1a4201dc0e284ed06120e0c369868917260e2c49181c7198224744c5805087170f946bb436596520d641be8319062e122407e8415084d0d0627783631132153c1be86970b6e0d04252887b16ea2e8431042a389da0f9413482a30d9d094e53189f4823b16846da408586c22f1a00ac11d06ca021400a8253006e2c42129c70d0da61b5441d865d04a60e2c3878c2b01e603ec0cf8c990f8d0e2e1b3870d0da62a3c18484eb18061bdc63983e50a81094e2df8954823b021400a8365006e047461d895b18561c3c1b38383034e27040cf8492823b021408e83650e1a1b5432e82531762256c3878c2b01e631840cf8c9884a7005408e8365004600dc1298c270d8a27d2129c3ab13e106de4f08c2713c902d65de844c810b05fc08e4015836e0e2c08e8bb10aae0d940b281db06fa021400a801f092a06045d28679093e06cc26f85af0f8d00561b2811d030212542ab8bb102ca076c1be808503c600dc3868ba50da6127c5478b1509be13845e8834f0b5e255437b8014810b12540c080850086256c00f86c1188627ac556819f042e02d4102807504a62f8a1c5c1b7023a0d9431c8db9003e104c1c589f4882723b424a8181008615740dc867b16d213cc1d084d4836f06dc08e43e38c22150a1c5cc43162508365f186b6825f164c5f0411d823a04bc4a6820d1366196c1b2412f823a0d94097820d1986269c4d980370e1a1b4c5478bd1182e11e427581a90a010c8e1f489fa823b0d9445c812f06ce0e2c38686d70da21b5432c86bb0cba0c8c5e8895902da00fc08e8ae2871704bc1b2820d0716330c01180370e1a309c3698a8f07c62f444df86f1182d0f8e5e889ee87170d94097870d0daa19741c5816d007e03241f0c99d074a04446118ae2871704bc661836506ce1c3436886bb06461b4c3448a8f174a1664106830907c2238c4f789bf035e13ac5768a43180615fc2e8846b07150f865e8812e852b0694117424f85da07b2106cb7d025f0d94209820d025e25342c589ac825f0d9c18483e30e1a2e9436986d70da21b542cc883b151e1a2434f86bb0cba2a8c19188a712aa136c0028569100613ac14a8aed14862ff40978c0303da00fc2ec85cf08d6073c1f0824f01661a9a2b4c30909d235c46b38cc90a83253c0288ca512ad136e38686d310762a8c4aa88a706ce1b443448ba5006e01fc184865f052a0c246b3805110062fb462d895704ce1c221f1c36712b608bc4f1801f133508361b2841306ba08344d689b306ce0c2438686d3151e300c37b83e51532269a106c36508260d741b38309041a001426d870d174a1b4c2cc8a8f0d1215040d286f718062bb45218bfb18da0f8c1f083e50bb211ac0e7820b0ad1150634487c9034a300c4dd8c6d07ba099c1348bdb00a1136e106835d00460d9c4f187c918de270400186d30da219c435d8ca900a233942a089ea841b136c28f8bd500460d9c184865f0e1a2e9436986d10d021b34106829598060f845478c0315da290c1f182948d9b0d7402188e913de120c24a8cff0d8227ac44783a114351a0638686d306ba0d9c184804311be278c4f0849519fe1b044ef8c0306f2223c1d088cc89b70d74184870d0da61b4454784db0d021b346b38d7100a2323c3608ce513791b3638686d3151e0d7437b87c913851a0638686d30d120d744fa822f0d8227ac62d8ce50f92131a26dc70d0da61a241ae89e313ca1b044ef81a519ca1f243f68c5a852b176414a441386ca136c4e58413129a162e00f8367100e31bc6218a930daa2ba40cf865d01e603ec64c89a688270d9426d89cb006e01fc54a86cd09de0d6c021854f091a144c209801f063a22b42c58483074215ec22d839f08d21d62209c949033e0d9c4cd84ef06b612342a785130b9a25241b38043115a2da40e1839b0b16253c22d8c6f0da61b4436f86bb082633541d086811496255a54ac023152a2adc00f895d184e256255bc36717aa) (ReplayFast.packedGroup 6 0xabc1024067831a329413c401586f221d452683568003000400a891f00f600044d488cf008605544e680fd138e2ca40c3806706d200e44e48059085d019e000818700ce25440d188cf00860e0c54b86d3000e0aa20c3c067000225440d1854b0ca903f600080fd02ab00040aa8b7d138d0556033800112a226a40d188cf008605541be84ef08b60e245ca86d31076016c07d849b136e070c1628d0e82ab019c0008951034634844e788e7192903f64d489cd00ce25440d1845b01fa0da401c89c90203329402880f7157103f6000806712a2068c23f8385000a001c369883b00b603ec08040cf8aa603f2000c00100f6033a07ec1bd0bc2315a067c00100ce005447e80cf06ce0c245d889290e1a06ac13786d301e6035c6ed8050819f03f400040a38b760fea000c00101460df40aa8043019e061c4d9870d0da62a3c5718b2906b2230c23c848915860d5c2738bd2830f2df4067c001002a246c01280a302aa0d9c18480670086201c4d683810da620ec36f80cf136613f40288089035632b437e40cf935a230c1ad889916d20f741cd838f074e103452c808907f2342a000c0a302aa061c0008ae308f21d0a000c1a30cf200041b38309019e063c27e870d04de01446ee86d2819f0d9c38680cf04dd061e0d1837d030e19e40008b2906b20d9c0218ae3074a126c244826f11d203cc5618c37099a109421489eb165e13742318828830f068c33c800106ce061c61b826f13d603cc57d8dc8830f0d9c021835b113213bc5b4849b071e0e9c386826f0da21aec10e849f1af2061c0c780f700a20fe42bd8c3711c1063e61b89de830f2edc45b80510af603dc46f40cf8da603cc57d80d700a1028e00a8155033a0a8c01284fb019e26d405181bb1361028e03380a2819f06740aa836700ce068c0678187036e19e4627826f00021b4c0798c37151e27a45dc8afb08f22b8c3da418786921c3433c83590da600045478c3713da2b8c1bd83e908f22f12067c19d02aa005403382a3004a13ec051c0430676061c0298495063602840c78097074e0e8406780a3026204cc0a784bd0392138427185630b3a191c31f8271048d0d261b389e50cf213f4137800100a2348c61b8ca513d90a8e1b3891b1256068c0db89270cf209bc00080f3186e12544928ae315f629f20dbcc27000232f20cec15500ce00540ce802506ce010c15181b7118626cc4da89b116d2362c2508c270e1a26bc00086d30dae13b41bd883b17261ba4293805707ba072c5ca807115aa311c0928a58836f0a8c0d181b713ea31044f741b783460d9c24d8a97070609bc00086d30da203cc35d821d0692128461b89ed15c62bec0db838b81ee01421a4c689107616f44f842a386ce2e3c19d8481136608bc33c826f000237246308c37194a27aa0cec3671252246c03f81a309362a5c137800101e62b8c53e8c370dca24920aac15500ce253415188ad06ce0c24021870d0da60674154ca8f06fa300c5218aed07ba11e42e6878f082a01020cec06712aa019c00a88fd05460554401870d0da61a24547837d004a0d9c18484eb180631dc5a283dd07ca255c4af80510c220494569844d039623d4570819682ab0a8c033895d129a06740aa8958833b005403388fd054625744a6836706120cec24a8187090232444aa834f100607446378d91033a1b54028849f0d9235e4033801511fa0cec388895508b60c6c1cd802500a603241ec83db075a16944ab84e3024a224c5ee42a380ce256c1518067002a23f41b3849b09de0d6c5c788ad00860094154834183860b1428d42a996d20d6c44c838f07ba0e6c24d84ef115a010c154855110fe2dd42f285dd12aa15ec22d8de302662a744cf42a9929e0df44ac894d115a010c4af83030b0a0bb423085a710b2105423442a380ce005447e8b8f12b22574250894d06ce36f469b41018d122a3c57680d718062fec6368401039e0402129c3f505522aea08acc4f02131b4c41d86890b7903f600a85b881c713b40e881a10fea0f941a18b3e80cf0054033807b00f20a8c00a806700f601e42dc8b6d1252281c48f80e300c22472071c4eb06ce0c241a48051024a249466d86f50ded019e0338a6101fa187c084837d01fa2b2c012851d16f6019c1ae8a5d167a045412980e701c60d5c29e801d026a375c27b8dc30a5e04f4026831d15ca33143c484c50c9618144f9411582120df407e8acb00ce29743bf804300a2045415288cf11be23a4465830906ce0d22152c025183a21c208ac06714c503f60338b3d0212005402188a3022a03f4606411580ce0d7465980151246019c1ae8109123e0df448e8115054a24a427586f70dea336c4928709024a22dc60a8278854b0d744518b3d01e6010c44c8bb707ee0fe44928bf5063a0e6c6684115802a2474491891f06ce0c2408480510692122c494406782120df400a804300ee246c451891f06120d9c152834112520e0c3698a8f022a24741c5805107de299c27384f509ee2ca46228066822b2a3c451835d022a300c57683dd0b9a010420a84288717005403b891f06ce0a94021810911460d04494891b07061b4c54786d1002a247c184835d09d62bb45218d1b0baa11e4492892d11e20c721a0c35d11320d041f583ed17ea305a152c01500ee247c1ae8109054a01441c5801500ee247c491841312520d9c34e4413802a))))) (q (q (q (ReplayFast.packedGroup 6 0xdcc11d43f189ee121a1f5c5591b4d0ae61f882b8879700cc4b943b59a4e2bca1c7c4eb0c610d4e19b83528573023c1da42b786c6373211ccd9f11e504be04e87fa806700cc0978231800227120ecc7fb0b2a070e6cf8be8829b05344d381a312d505360d081a712c100ce5dd803281cf35fc54f8ac08067234c0198d2708ee2dac5948ac2819f00c41f5403396e200cc07381c308ee13bc1ad80cf0a36234c2f985e1029a349c2bd414d87e22c92067c03306b6039c5d881d91a4e16fa019c0e7112a039c067835b046200cc0e185ed06ea00c445a83ca819f00cc073835b08ee0dd42778553019e2d7c3f988d310ea126415c82b7091e15ea019c35b006608c407381c309de126c0a6423181ce070c23b84ef1752349c1fb83f903b22e0c5fa841a83b3070c10a823104720644653414d8a3617845d483fb071e2da2019c37509de154c43a88d306b62d7c07380cf17ea022c1ba84ef0aa621d446981d9006605320fbc2dd1a9105360ed8dba81cf039c6ea849b01ce0d8c0e2837509de26245af85170b7615440fb8b5714e6053409886f31909142e14789b889fb16c432544db81323532247c08b015a0e3c1d840e78936039a1f5c37500de30cc1f541f78a1a142c0fb814e877f1d841df87ae854b0dd415242878f4e1e643cf82870f35121e1f98d6c886b048c17943ed8b46347a073cb7101cd0fae46983750b6a1dfc2998d0481cf00c45d8807f01ce1c4a14bc0890869039e0738bb100fe0dd427785b50a660fac19940e796e2039a146c28d0fde213a146c3ed052e0a3442343ed906a0a1c41e4211880e1d62073cbb100fe1c4c108811706ea13bc0738b94854b121c6a44211854a08441f642a596e20a946b083ec890f0b94170854887db0dd4277887508ee0fb2152cbb100fe1cec4cf8089014e2b0437941d98aa60dd40ec82a50e3d10d65c180ea85432234444862510ad0a6e3c687bf0f890a4621a87f9052220fc1448848806705f40198a308527121c14d88450526216a14dc2a1053620f2243c7f710360a5c40044399492328456f443585ce20e43fc441b8be6146a20cc5c904f1087610e838687db0d6c2ce851287d70a745ca43cb80fe03fa1afc45b0eed0d461b4843907010bb607b83e50dd509ee1d4843481ff03fc037427186b617f467b421d8da61b7c26d41f78b7629ca0b4c515141630e2097c16911a6154c097835106be1502097c4ef16a60d7c097416982d219b46e8835082d3117c4a983cb043a169c1af805508be13bc012889918a60fbc1f68d3504e207dc4dc889104f617741818b8f16d212cc233841908361eac3d887a10f5e18a40b4427184e2154424341f786be22641f683eb00aa13bc2fb81c309fa1a3c28c8bf505da07da10ec45f043a26aa1b3c0f70e3908761b38569063e08721b3c45f1242117c1fe8351091e007c2a784ef06fa2e1c33286670cba29441ad8b23063a2e542e6839b07ba10445228d2f02ce0d9c4dc459d8b3a0c722d3cb8f06a116762dd88f28ad3117c4e94015916e005222ec67700a10d465d883510797117c4d5435186a20c7c277837d10ea0d6c5b7849b0b6e0cf42898d350ad10d4627d85d50aa2234c277845f06fa2e541ee81a313a61aac5b4839b18fa03ec4dc88d706810bb61be85370ba201c20fbc2370b3a23ec1e581f706a1093e2b98356841f0bb42eb845d0b4e093c10786328bfb2fdc1ab45d58baa117c4ec406586ba0df403245dd8bfa26e22eac45f063e17740e285d48bfb361c4d54019826600646cf814b19da026404e80ae8bcb02ac68080ae8bbb117c4a945d589de2d641ad837d093619ec450851b0aa20aa42dd85fd11660d022e8c37d0a6e186c1728ad48b7f226445b8c068b7b08f45208a2a8b7313345e545b789de070c33d45af8112234c0da822701de367c2448c5c81bf19c441d80f701bd167e02880f71225166600f86628b271ab4056458b804a02246cf80ee8b0b021c356457f83462b9a077c0ef11e6344a1a0cb69074e0e845d1835b09360d022b4cb69074e00941be84ef06b6126c2dd85fd11e6154434381331b3e19ec60e809d02950ab61568bb48ac70e945618c2f14cd15761ac848a89bb0e9426684dc8a832d7c243c499090e182a29ec39b170913f60e18dc489c70fe447944e1867a01fc3a844c18eaa13043ad447d8bb211f427f427186be154413844db88a636ca25ec3e51b190e761ce8b68882713cc209439387260eea25dc2e505e5083601b8ccc83170464595417b86f605ec0c5820c8943176c5cc8ab48927099c636448b86fa0d94210833c88d7185c2a4446187be114c657838682bb05743c844219652120c24a83d70639107e661836117562da424d81c50f46107c2108b510b3a167c4c7851509de19345e8856487c7051460f8b2e815f02bc60d437986f20f8a22fc31f000110a62e98602884f2a3c5a58b4708bd10962ed8dad1a89104e1f9835687b70dec5bb43d98ab228da1c1cca5031a0fd40928bc286cf070c67e42a585ca3082032c077159601943bf82a486931f244d3410f821e2092162c7c919ca243a154ca6316de01dc19e42a38da62a3c2738111133a0e945718abd033e1c52138c4ef16e508765528b97067906ee1b083e906f60d5a0dbc3851b0a1b4a0cec1db0239063e1bc887911b1061e67f888f166105560e88bfc81fb) (ReplayFast.packedGroup 6 0x7c1fe8ae908ba16bc630451786d2114c53f450b86d2320a195c1b306550cfe195833f1525087645b8d6a83c30d7447289f104320e841cd83a7149608744f441c1835207020adc37b004a0d8c03b8c010ef230940f081570d62056c04944e387ea318a270cacd0cc22c3a250c1ab0941123e07d81ad00b619a43338aa114a2123a250cab5068e0caa1bfc5db08b60dfa247c0fb0a0a2024250414d829a2a5a240c567006615921e1c7e50b650dfe4e8852d068e32bc1bf436d847a2d9a108c5db06120f9461486570d7a1b741e1410982120e22042c071010a26ca0cdc13d19fd02160cd80850422234c1bb8d27009e115a108c82f18150216038808504220db21f6c35d0f92040c04482191b3e138c5ec421188ca0b5c1b4850b1359066e1b6819b07da01fc00085b50e260b841088443822632021f6c08506da00045f7833708ca110a14fc8850da620ec275829f16250db603889aa833701c404289a7033626ac1b6807f03522b621b6cbef08be26a2198c5a106610a2e57183a5020e02242c9419b935625344d389ad03560f7c229832a828f13ac1b488850da610743448013033505163998430826b0db40a3407187da04d4042814500e22fbc19b84251a9d01c6038828b026a18241bb8d2708af0e94240428b80e230640388135010a05144f7892906ba115423287c900620da40b682110fd2263412f89e3045e0f7c40c805f05162e9c20441418a6a308c67f407182822fbc0a08aa7026a256c0a281350282021403f860908aa1d642338071082b00c41bb8c711b323624560407180620ddc61987131a4e2ca41ac877f082a1e3c2448ac300e22ffc00d813d02720e643a487451a06217c0f382fb0e99109622989e2828304d44f181450282021422984e08283145c0a28455010904d60a08135105e04d40a2814108ca101c03b8758828305041f6c00102890a7e0038c7885170d7457f829e836f141422b842482830504042814506d211542a54141828a04d42038377010a084423281b706ba2b1c49189e102da1fa417a87c9137606bc40c805f028220cc14541b78e660da40db4135828a00042a78135028a02142478b43066e010c69383ed12a9123e22983fd066e0da41c386d70da21a7c363852b0396069419b8b2113ee07a40b389fd08ca29bc40c831b027a0ca209ac1450002153c5a1833703620514021808513ee349c5908455091e0ca41b284650269153e0a2808508aa01fc10883690a97324c571454199ea2b12295cc0f1b261c7a285c3df0e661072221c45510d10e460158391071a1fc400e4145828a2762156c3a506b20ab209ac819026a04f418d43bb8d160702056ca9f145202b2195c0fb193e27e20a2c085065605141dd84430a160e9446988d706ee1202285c9d7124205b4221835d08ca274c22883770fd21f244dc81af0bb620644458d09053d12065948cff09122b0c1ae81110f0e2e342dc4443867a321c665848110c90eee0a2808500ee298423283bb0eb105161958085028a110c4a9852b074a142a295c1b100fe1d242858b2906b21e3c244813d00e3349c1bb803100e22d5400e8ac3153e14361ab8dc30665142e1dd851689c3119419b8868888705145f78442826b00ac40c89f714de2a7c09a89fc8887051419b808508ca110a1ddc45113a50516195814509c10a7e0a1831c828b0eec1d2895307760cac04281b1004a0d6418b878f04620eb4594850b0a1a204c3a98145008e0a7c0e4450d97d60f0411a80c50b6204f441183d30ed9142e4068877027a350a1ddc0850776332c4e9845108ca220c240c3ad04610eee232832b010a274c228848112da0eb443e888317d60eec1e087850ada08d41e985b1111112060d8881910fa1d640e4822719420f0444183c70f0a011c434440b8582142a195c32b18320cac2408085092a302c490823106ba0c741cd8cd50d7a1b7c3e489b913a60f7c22885db08150cae24080850a1a2a9c195897908a2145e03f8a8286570cd424a831b06562a9c03f8921154619844ed89d309d21c8c664450d8902021449089530462334c5514481810a0cec24084650676110e4e9845110d1021604289ae87db0d9424741cd839e073406586a487c32abc221408593d627541f6850d0a2e2494470804307c2113c2038b2915c61c6404243e182da0d741c486d30daa2a3c32e803f01921f241f089bd0dee277a28bc04f0001143628689e887db27ac1f6850d12ae01fc27085b5039606c44f48a5712490fb64ea850d07da123c22f89710db615fc50643ed80020dd4015833707da010c1b285168a3729bc18d432b866a12a41ba877d065514666f28aa28a2f1194203886884231194108450d93aa143428acc190001144e03f8d9a8a1b2754286807f0a26000419a8d9a8a270624000450d93aa2d0c00044ef954e302a24ccaa10a962ee21e1c4bd07861042247c377066e27dc10d8a350651121e2dd860114d62c9a22cc1a7117510ee381871284f70ddc018860706d21164368827b0a561b1c0e5849f0e3e10ec199427b86ee00c422c83710c0e1b5c368852b0dd21b1c24f8b1706660d1c13d428b8f762134145884285430a84243862d0c4e225a243c2a110c2188c42e441988320d5a235c37d03be11aa23bcd271b41106e02a859e87f7015452c438386f60e0a1a0c8c706810fe62d1858e8477)) (q (ReplayFast.packedGroup 6 0xc542f240fb83ae247447e892501f607962c680071669075e1fe8929038300c454e808906ee349c5dd830701d20ccc0e0870702d2048c0988d0282d30d6c1bb8d27096a1c7c0eb81ef014e05a45fb8d2c83830d6c1bb8d270372126c40b822303e5058e1fe89071382245c20d84ed034e09a41a18d1882a724740e08050828b20ec0d58b3a81bf1b4c00380de81c31bdc48340b3897a014200dc3850da620ec22e401186d610c40038c2c801305fc004400d8e260ddc01882828013002400088d3003602cc000816308b6329402883e509d207941b583fd16ba10c436986d70da21b54003830d001a0044185883b151e19c4374865d19c21494453803b007a032412880cb02a6046459580e101e6051421f8c0f066a256423e816b04d505160b3814503fa36ba0a9cb5d0dae1ba421884e906d612d438f8727028a072c0fa84690a52149c398861d05aa054a0b1c45b000202cc65288d306ee349c1b581ff037a315412a839b07ba302468785cd02c6313a0f2cca503ca01441f2845b0e262d7421886d70e421ba421f8a5283cb116c01888d31a4e1b9c11082f906ee30cc652836b03ca07fe4ad801f18ea11720f2c35b037a104c62a825504fa0e6c1ee82c101e6378a059c001052e13a41fe8465080e0dac28f824f16ba1b4c36b86d10daa20ec37486c70cba149414d811900d608ec02883e51ace33840a28a3f000e1cb44538957040207fc13d85170e5e1ca401d80b303c90a6e25a871f0e6607bc63c88190356255a14bc00106d60ff42038d27050e0e04369883b0a56256a147cd270b5d0a1e693834082fb05f4199428382c203fa127c377006230cc3898d7d003a08ec07f80c3049d08ee0828282842f2a7c1de801d0742088c524401b803613a41b5851f07fa085c63786d30da220ec11d80f3133e0a0e090837700622bec54e81f9049f303c1998335060d08ee08c83fd15d22cac486805108c22cda10bc36b0e2612d438f81cb03ae07d40f78c6f0dae1ba46ca849f16420cd41b5851f07fa085c0798c4f0da620ec574869d129d085e074899f14da1eb43ca87a505061f1a0bec4b708e215cc5ca40cd86ee00c428f840708ca1ce4035879702c204ac11e82e50f7a148c06687b882c3090c0618333019b12dc238824e814f09e42e38418803700c469383fd02fa045c4cf80cd066a2eec5908c0f095a085c1dc83b302c209dc094829d087e11145f18a27003600740538495025d029e18b831b069e13442678b1d0b96268c2b5401b888a0a741dc84a717760cd400d8bad158e125411188f3069e029c2e58c5f0ad6157c272416193822c84389871f03ae07d40f7816114da088c1474217880e221a066c3fd02fa267c08b80310a3e085c11d8119050e007404080cd1382256c02881a701b503361fe899f06ee349c1b58c5504aa0e6c1ee80cc850f09dc1bb80311a4e006c1838a3506660a7412a89c1175a0c3c189835708ea23cc2dd8297050e131c39b429782622f8a143c2231a6607ec143425586b6104c62a862f11e508ee1bb80311a4e1c4c25a871f03e2072c0ea81d703ea07bc536823b003a022c12a89c1051e095c14b87c314b60a6a14bc9851bde269212ac35b18aa0c14408423b80360c1c51a823b048e09541898d32842f0ff44cf811706ee00c41b5851f080e119425087390e4a007454f838106661b4c41d8ae9042e01ac6be8797047a0b9425b84710f7a15cc5ca852118f2260210bc4b50f7507e65b1878682fb147c1fe817d01e603a45dd8c6112b503a657d808900622a741bb8307146a0ccc3c3830f07420ef411f8121106603a20bec51f06d600c41bb8d27052e05f419a8b21181e12b467c84950742029410b8d15077a08d438381ef08ed05f60188a9d06ee147c1838a35066605f409282d31a2a06341dc871f0b8e09d40ea82990ade0c44699417d80622a7428f837706d60ff420383810da620ec57480891a4e04c40be870708ee2b3c0eb81ef03f2256c24d816882fb2a741838333011208d4119822302fa0ef45e4857507ee1ea41d7429780622a746938afb09420cd45908c0f095a11cc3c380ad04460e9c567829689430ff4203837700620c1c19983810f0e1b4c1cd883b19a22ba44ab43af860e0ccc1c083a90da61b4441d86c715d229fc4c0416f87422f5a004c009000205bc19fc17f12b905be0b7801f08b6142c4f6833f138632942a5433f83660cfa0b7c16f12ba096c4fa416f91a6007c1bb8d2713ea0d6c22d816f13da104c169845d00a219ac07b8a1307362eca169c125031a32945f3871e82df0ff444286d310762ba41a08d228013002400084a103b600c4673871f1a4e00cc469816f12ae352c092812700a2116c6ba86d30dbe2a3c25e894f163e374c5f18baf09d60be423c84ff0a0236ec2e98559104d05be0c4803119ce256445388ab03b61c7c08c837d07fa10ac1b4845307be0e1c1a886d30dae1b4436a86590d8e197428b83a90666119424f83af0c6a05bc0b58c030e5a0b4c34944a1803e076c38f8d270a5a12842a5cde508b912861fe8125080e16bc25089bc8a5b007c6868b12801300cc000803119ce256c0ed80010e3e349c019852b1a1a14b422d803307fa37240ed8d270062339c29586650cba198451d866b003e1c7c08c8051142631fc1cd8081001200ec06480a88a5b00cc09289ea8a57) (q (ReplayFast.packedGroup 6 0x26b2081ccc3196102ae000817f020600244698923015605a20afcb291a4e00c41ba8359074a2b8c1da84891586158c5ff83b7072a05bc0af416991a6040c004892302d22df4494416991fa05cc5718479154e05a407981ab1af609bc1b4894482e705bc1f4837315c611e41d28d2714ce139c0d581610a02113c52f4107820e15020b1c4551275047e08f8d831649040e0bf810282832b8c4ce8479033e35ea081c00111a600240a08163006605cc0be810306d227aa081c03303b61c7c0be8103003e2a4c1c0819f0da620ec574819b00660ab44f1419b81e637246d18d2700620e942218a890f0e07dc16c808b0ee615dc163417d8066349c4f1835910ce08720b9c1411a4e234c0b1837d02e605f44758b2915c61c64020417d880e0e242cc86d28083007c0d58b1313ce20ec2e686d315b601020b9cd27003e2c4c41d816f0da6326c45b809882c70504004895502c6234c22f88b10ab9058e46980ab8156076c38f8d2700620df41d28ae3055a2ca42448563153e030c0afc01d0d5a04ac5348a4881570d6445b8d2706b202aa0a0c0010012234c0a0815f154e058c0b98b7d02fa040c1c086d310762ba4079816986ee00c41d28ae30f0e05a41998a5b0e3d05a61d28787151205a4199417d86d628820b9cb7d12b5058e693837707d2299c0b98163003e349c4fa836b152e069c41089c082e70ddc1f48a671a4e256c0b1cc4718a9057e0a08d2706ee00c446984fb154e057c0b98b29074a2b8c0b184890e3e2b0c53384f90aea05842f18333060e05a400e41639652349c1bb8031074a2b8c2448a5b15860ccc533816309f2119c2ba816082e7007c1bb83e914ce139c58981ab0f05057e0af833f09f60ddc0188957110a1b5c13d86e912be058c199849f060e365400e81cb0e3e05a6571836d1af9058e59483591a4e0ddc0188a9f1b3e2b0c53384f90aea16ec2e083bd046a030c2d884b50e26266438f415f867e349c0af416186b22f2c2dd842282bf313c3698a8f15c6208423c894f03522ee20a0c8d3028225540af89e31432101c1c086d310762ba414381c111a1057e6938377006205cc0b089e306b6104c0af41619776278a0afc1b916d2126c60884d5060e06fa0a0c9e5117a255209fc60f0c9d04ee2d18330820711544f540ff88aa287a06fc455142d033622a897c816722dc055406390762cea004c009123600040048062815b2cbc114406381be0d740598063116e349c46980ab82de02665e58b2f074e0f84479406380c60ff423280df06ba2014059818900660ddc01888d301ca02ac6078333015a1c7c3e4835d134e09dc0a280950132017c066812b1bda0bd4534828d1a9a040a066c98d017202fc04ecb39029d026668b8ded0f39025607f8099012a02740a040ad806614cc04240ab81ca0d740188d27153e0074056829d01862c9409583bd09ee13d453483a1030e04fc05540ad80622a7c1ae83771a4e1c7c6a487c9134e29b40668be5060202f407f80ad051a040e05585bb0f1103fe6c086ad151503361ae87c9046a085c11180cd077a2b94149856d155103961bb80311a4e10d41f6406387fa119406f88050166234c1ae80630e262974072803106ee30cc6938dd91afa32cc07f801d134e030c5128997027a04ec14685bb030d037e0598377006201fc2da87130232037c57a8d7507fa1b4c41d894d07f62ba206fc80507fa11946ba86d10d8e037c1d48cee81bf145c4d740cd953e0ef400e838d033502ce0598335159202cc5dd83351642127c607807f0b6a1c4c0e580c3019a20143a740cd83f235d407986d30dae20ec3748ae912d236544b340b381be040c1ae80cd01660d220a9c7130b6a0ddc018843d0bc61432059c80507121b4c36f80b31365037e08180cd01be20141bb8d2711a6225462a8255134e0e6c1ee8b01028b03e4028410381be20141bb803100fe1c4c0b781450ac21d642f18102828b1c4c1bb80311a4e234c12a829d0207366419940df81f60ff406680df11a60d741bb80311a4e0036006837700621c7c0b0812b047a05f41de83a116d1037e1fe846505ae033403f80df1296045c39c40cd8062033457a8ce500fd033606680fb8ac20212066c0cd01d3264c08180e881bf01fc12740cd80620ddc03f8c33191200c46b18a9c803704bc6cf401185ea055a006cbf9001a2e542b98c650bea0cca006c4f309e223cc5b44009800205fc004800d002223f422d8033125201441c481450da5004601881db146604940198d2711fa16bc1fe8011068e24c41ef8ab5128500466b9891d065624a2006c00901f6234c495800d07fa033422d88fd14fa01441f28d2706ee0dac0a98011122e006c06f838482a705bc12a81bd18aa0c141ee8d0f0736173437d40cd801a0a1c47e83fd14fa24546b9801112510036006845b07fa267c1bb8d27019a242448c893307ca0cac4a38c55073634a463e40cd88b60ff44cf83771a4e0dac0668153122e0f940b140cd86d6095462a83dd15fd003649589151ae60ff44cf8117001a033448e88fd03ca2492066c36b122a058a006c36b07fa0d6c5dd8465001a1c940668381096a1c7c36981ef04d903ee4698009051e24ac0188d2707fa022454e80fb1a2a2bd4092818d15f60b4c25a871f02d217145c08a7b04ea0e0c0ea81f50f260a641dc846902be192c1118d3304c6) (ReplayFast.packedGroup 6 0x17e008805f127e0266004800d189e1b5c37486d3151e0dac0d28a4303a234dc2618d5c80bf116c1c486d300220034004809907ca017c4954099801a2a3c004801108b61b7c0db835d0589017e1b58a4e807f00fc19a8011124d00fe6938011001a0024607803f0312325c452890506ba28bc643836508f20fe449e8a43116e2a846098940807f004400481e3007e05a4482403f8022306449340118002026401f8009001a078c27d801100be2d5404ecc8901d2021202fc0110012017c006804183c613ec07d40118132010401f805f001200340f180111652010c0a9401183c632240b684fb0ac2004403f874481330104004803f001a078c04c81b102ed0266020800902da00fc04c80cd07121b5c34f800d03c601fc2da81cb100607a204cc09916aa349c020800902da00fc00681e31912072c0d281e90d3e1b5c64d80b281330104004816d007e00340f18c89039602644bf836b034a357204cc03f0012078c6448041001a00240e581a5001205b4055404180822ca4021803f00be002400681e312b206c400f8a9719720da44f8815313d1010601f800900be00344ac851913c100fe000809906ea349c0188ab3007e330c5848456807f026401f810f1376003400481a500622acc1ae8d2701ca014413480b313be0f9c0a3403f821e01040068009034a0d740b6845b1aea2aac36986d70daa1b7c54784270d3e19740db81e9007e231446481cc8083349c018809900be2acc04e8b2901be221455f89e913e6010421740df8da62a3c0068cf100110276006800900be026408781a500622acc28f89e1137e176c1bf81e10289026600083770132017c004800d03c613ec6618b0901f5026600684fb00be00240f18561010a0d74004809913ca313c369868919ca1f24028898b137502661ae8099189e1b4c36886d50cba00340048a8f1ae2017c04e867306d60034274800907ca30a451f800715d502763e489be813300240068ce50f92270c0d7814506fd017e22f805f0a2a037c0c48099001a13ec00481e308be017c04e851501be06240738971034a25bc1c386d3151e10a2073c07112ed037e02f8515013a207c22f80e712ea125406f8ae312dd037e28a805f08be027406f897081cf145404e800903c60cd46078cf9071a0ef403f80c30e25037e006800907be0e1c52786d2813b000428a8aa7066a017c0c4809c81572a346ba409d8012078c03f8b21093e00240f18c89039600346df874f0137116c4bf4099916222bc2ae40958dbe2a3c0db40718aaa021202fc001001a0024551883b0da6326c563400d801a000200dc1150011003600689290086349c1bb801b00be115c00d810300bf0024006801b013201c41ae8ac700620ddc02181e301be039c232809b02da03943e489c1012a102408f805f03220964243828c80bf1cfc3ea878b0fae017c14487d08137006c006835d158e27ba038c35d158e078c2b080708133006c1ae8d27008602cc006801b06ba2b1c018800903c615844f7816d01321b4c36a86710d12197401f80c919ca1f2404a84090136004438f8119052a02aa04dc7db0e8a1e3402f84db013902666ba89e28037003401883770012010c0f1807f00de16d400d815f001200340f1807f006216d400d86b903ba02641bb80710a660ccc54f809b01be119400e816d0eae1cfc09c8a9b098103a6594803106ee349c299852f0666299c54f8d9f1585026e4c28a1f01fe007c44040998012010c0f1809b013202be594815281330024006803101361ae402180e902da349c00481e3191207741bb803100fe01bc5f189831a961ae404c822302ae097c54d825902c62c84199843f088a05cc2978481164a1934188830f190a02bc15f85e482e71cd43af83d50eb1058e29987510e6a1d7c1e683270ea5055e01883770e8a1cf4299852f06662c94188830f0e82317c3fe409982de0d341f9809881d3261450e801f06bd026e00481e31912003403f801b839600c41bb81e31866366c0ab83350ac2026c3a2816d0035026e4c38ceb1445006e4c2801f17110036021801b0136003469387a2801b00240f1803317760d6c01883771a4e03a4006409b803600cc00481e300fe105200dc35b00620ddc69380430826006c5b48bab013608e200dc37706b6104c01980090086078c644849b16d22b1c00880311a4e006c47940df88b6037a0a6c45b02c505064918145123902ae02884c7001d016608c835080130024055891a80830ecc19140098156234c020835d00b200240a0845f11de122a0a0c8d31a4e0df4081845680b30104055800908be107c02c8a01028227fa02cc41f19860d745638cb101f501060558009029a2ca402c837d00660d64469845f12c223bc4ff84211636122456181ab0082230202ccd2706fa00cc469805912ce007c5948153140a221422a83690da62a4c41d885f15d203cc0b0c35909b9016602c81ab155a20ec369866915422b8c23c8c5080b3349c4698b2902a6259444286d3151e2ca4275835915c611e42448501158606a45ff8059134d054e693803106fa0d646298c89085e14ec0df414d801202ac0a98b2911a6117c4b088ef1402007c1b588bd13fe126c1ce85090299054e055800916fa2a9c07d88d300620ddc5538c8907d2299c6e183330766349c1ac83a502c201fc0a94169866a144a004c0ab0012)))) (q (q (ReplayFast.packedGroup 6 0xc43f58155001a0142022c09b007208c40118cd5012e33940a640058012000c05580b3019a00141b180b300ee01f465a809700a20dc4071400586c600ac0028045012e0dec20982a9091a335c02f80cd00b211a418180e916ae19ba02fc8d3013a12342ad818709e20ada022c23106c6234c04e83df0642016424d8b6905522eac0e2839f0149001606681a100562eec00280428007033406f80030012068c066805b0cd22a84020c0b31ae2026a001c009019a037c0d6805b0cd21ba40bb8003016608c45c7811f0085000e0bb80cd01be06b402d86690d1a19840a0805f00820c2400187c117da0114133818d00c505de06680df02820ddc693802b169a05dc1a9827082ef02cc00180508283002400f80570cd21a340598b690736050400187c10d86025a06cc22700170744550869f0d1a2ee40f48a4708f2143a002c16d0016001406c400b83a205b40f480d90d36002c548400383a21fd40018da4814b061c052883682e70cec67c4169835e07b20b1c74700b504fe2ef813e82c3150c2de861a81df176c0d980ef1562199c1a38a5113f1057e1f783568147028c1ab415b869e13dc27a88f3063903f607580f104a603f20abc1470199054e3e58254829b03341fe805101ce08420a3c5af1a76091411b80d2828b299406641418dc62d2209dcd6103b101f603e815a826b0c2409a413981ea116208fc36f1ab102461fb8090822b2acc0e1410b87460f5a084c215087100662b88018820729e430c85c30845040624b83a719ad03fe2ed8367007503be0d9805c8003000420540e980021772073c0011329039600087ce81c3000444840df800234ba06bc001117d033e00088f6819b00044dc40b5800225ea059c00113b502be00088d4815700044a940a1800223e204ec00111ad026e00089d881330004501409780022752031c001126d017e000893880b300044ee40558002274a022c0011221010e00089d68083000449a402b80022482009c00112c5004600088b2801300044d5400782262af2000c001000e002419b8c97004a04ec0208033008a004c008802b008608bc4f583870da620ec65f8b3b138203bc0284013802600ac0038033136500460158009000e00cc0088000808300ac0048043000e00cc000804113c500ae02a8059053e01540048001000e011402c845b066e017c24781b106ea086c257802b0276010c4de838901de1b4c031805080b3001c004804500020154021804106ea086c2578337006a31644ef8369001200ac02184550f6e1194434805900a2319c23b405f8026011402a805f053e26ba02fc0090026001c0218001008226b202cc85300110156004800700860004020804508ca013c167805506ea086c257802b066e1dec62c838910d21b4c6338a8f0e3e030c1de839100b101160048001000e010c02240599aaa0c6a02ac0090002013c009894c808b00ac19b877b027600d46a083b91a710106015833702760d9201fc11302c1006e1be8125016a1b82006c12d1539001e000800917de00040068009066e001c5c78596800f006c009800d000e27ac4d989f5084a042200dc00916e2001c0048011809e256a006c0070022278c0088013000e00344d989f508b60422006c00d0023002419b802b06e60cb41d980430276006a006c009001a0b3c1b9821b093e004c003898712ce0dac008401b86b6104c219401380f60022003c4fb001201ec0038013001201ec27d8084800f002403d80070216002403d8007003626b42748009066e2c8424f807b009e00ac4028b5d0da61b5c41d86e90a4e072c1ed894d07f62c3200dc00900f6001c4da401380120cdc59089f70056158426b84cf0a36014a003c00700120cdc5a185968023354c5ae4007800e002419b802b06e6086c00880450632333c2368053012e0c1c09e819280230694003836b00120cdc00889e506d6123c08089c28023001c1b58009001a2572003c009001a0dcc10d849f000e004408a882a802313ac0d2809b1a6e1c045478a4f0a060ffc4aa400789d60694004800d06e6086c24f802b070a1b4c36b883b151e1a2437485031a6e257423f80d700b60e3c00381cb0d520f6c20089a0801b0cdc0158373043628bc643846d00a6028404b813d0a690026008845f123e003400d8009002601540f1807f0086057c389400d81560024009805503c6003464481cb07121b4c41d8689071d006e066801b00270004008800d0012078c27d803f097e017c04c889d0082004c04e8900802700fc25f805f0132010428f80111206226c44f800d00120e1c3698689151e0f7c2298369034a13ac5218aed083a2d1423e847b0b9e004c1858bfd054e072c0e7871b0e3e0c9402c40998132004422a89248133026406f838881330024008814d07121b4c54786df013200345218479021e33fc1cd803115660d7469380e50742223c0a08bff07ba10344914099897e010600680410011017e01f80110012078c02f889d013202bc01f805f002200240f18c890396003404c84eb034a12fc27d890108b60e2436986d7151e1a2434f8a4315da03845a2819703d207ac23c85cd11fe242c096816705ce18440a58257043e01fc067864a813300fc008805f0132242202fc05f00622acc1ae8d27016502ae00881c680bf003402f81bb054602aa066c011125502ae0088c4f1255) (q (ReplayFast.packedGroup 6 0x6257803500f600942408c671466192469380251a72009409482d905ba0b8c54f83290b9a1ab409e800101e6018404d80ab036228e4283406d800e000a027c61100e100a626c85830fc2014a013c007000609140038d3506fa009c09382b900522efc1a683f3179500a60138d35024e09144c18077057205cc5b48007004a030406283b91b3e04b4014804900720c741a6806d1ab609140378d2d009e08a2037c245047e09e4157822880db0d3c1a68127130601dc1be807b0c2a1b641a584810c82172c1338d5b01e6026c51e80aa80730c4445b8b2e805302f40608245047e08d418d8a310051009e01c834d00da0484013808d1a7a03ac650823f055604dc13c809f13fa15d4063406d80720d7400384a3022e356a02ec6ed0291013e15d8ca080730df40b98b69048a090c11a80071a6a01ec667831d1482127423285b100720d545e68393009e021402e86430c7a1534036806f027a02ec1e8406f80f6265c11a8173063a12742d8800708ca01bc15a8ca080df009416486ad016e0f42036c5c9033101760b98ccf063a34d45b4849d000e119411a85b100720d540278245179a0df4012805d142a28cc28e80b9017e02a202ecd35048a2f341aa831d004a028c1cb86ad1941013e1be807b0902058201cc37d048a01ec0128357155e023c1cc80c3146614bc0424007800e1e3c01285851941001e1ac83170676333c3c78d3500f6009401c8241009e0f04003805d00da03ec2f5848480db0d64667831706761e3c11e8a41048234d4012837d03be12ec2a6835508de108c2f3856280bb0d64667831706761e3c01c823d1482009403d848100ba077c25d854480bb0d6418b833b096601ec2408007199e00943c78039009e0f0408183d1008e01b41508058800f00943c78359199e00e4027800708cd013e1bd8d4107d221cc0948a67089a11bc56e857516d213e2003c359009e333c18b833b0f1e00e411e8a411a6a01ec2f7846300ba0b84172806f01f60df4003854c80df0904248405d86b2118c027803904820c5c19d8d3500f60094179849101f5013e01c8359062e0cec667807b004a013c23183c100ba0bcc5b480fa80bb013c23180cd06b2333c18b833b0f1e08f45208233048234d403d82d905c20b9416e805d0c82126c07d837d0a3a153423781c9052216442b1405d810a17ac24b84fc809f01641ac831706761e3c03d80250c3a0c0c07484810966119c42a885d00ba01f201cc359062e0cec3c7807b004a013c01c861d060603a424084b310aa217403c806f08ce01f664e804707a61dc2037c07b0c3a0c0c074806f10b901e603d861d060603a442e885500ba01be1e7885680bb01ec30e830308ce11041bd83e90c0a16ec2c483b10bf500e6012805900ba00e4145812a80730d64667878f1a6a0dec1f484630072299c21188d908de179c2bd808b004a018e00e86ad00bf04c4084405d80b20d64667878f00ba0dec1f486b308c630f401c80d114cd01761ac8ccf078201640278317067601ec012805f00c600245b480fb010a0df45bd864500de0724024804700b9018e0668359062e0cec03d80250012025c5b480fb010a26445198b7b00f1017e0668359062e0cec667807b0012017c5b480fb00fa26445bd806303921ffa03ec33b06b201ec01280fb010a0df45198b7b080a1914297806f02be299c02380e1082e0efa03cc1c90a6e10b2031cae504ba0c02027cd35013a013a030c07b0011017e11883ad012d017602e805f078e0f143b381e70edd017e02f83cd101e079c3f1405f8ec6079c3b4405d80ba017c1e987df03ce202a02fc7e703ce205202ec76503ce1daa027c113065d011633a85e90d1a199c40e8c6c808300cc00140398aea0fcc01c844b088d00e61f98de6801b06ac04c400380060152005c3e70269000e001800b000a01e42da81cb0e26046412d806101362d0406681a900a2039c1dd400b800602ac0028003001601ec059809b001a00e406f8156807300c454e812d040601ec015801f08ca025c22883df06e2283c06681050e4a1382006c07b0056026c00f838b00a20f9401c86610cce29446d48059001a05bc2c680cd05fa011438f804101ca072c2278b5b032a173413385fe808b0bf451d809b09d201ec015801f02322ccc13380e5156217342ff404185fa349c1bb803111a610ec25a81f1027e02b2006c09b0072198402883e5071613a4232809708a20dc40c5800c807301ec015801f08b9003603d802b003e026c21d80e50e561382005c005015601ec0158d27001602cc00680df06820332006c01f001a119404b803908a20dc4082872509da1afc5f9400d8062049468a800c80730334693837711a6119404b845107be0dc40d38a8700ba1cac39286610cce10ec46d86c714a2040408c8b95086e2d2429e8ba2801702ac002807b00560a1c005400d9a4e0dec46984b502a5002e08b8051003e0e2c0668da504d2069c0e5871f03720bc2002c231075602ca001c055001200140068d35000602cc04e809b0c3e02ac00580f70b160142005c61f0156068c113805b001619a2006c003000a02cc04d810f005602ac0d18aa301b219a2002c003013a0d02001c009000a000c06680ab0166026c4c885db06ba003403b804f196a00e4118805106122bba006c0cd00821bd435d8a550166026c274802b008a) (ReplayFast.packedGroup 6 0x15402584650716008406d82ed0fee003c2ec8083049500e600b8050806b03d4134804501b900be0bf80aa804f00cc5be8002802f01ec2248041005e2d0400b8027089e00e45084027968200bc066807b0056026c01a80ab004e015201ac0df015500be03d814680330df43068052802f01340668017008e012c46980030ab2076c08e837d007a00cc232801900621c7c58f8435159e0bdc6e98339040a00bc021803504ae16a414686010236014e27b8548806b15640ed82050492147c03d802b03c6194c328860d14d6144430084c510da15f411283270f0205ac42182090d421a4441881d305a20b2c423402f86fa1c2c25485ab09be14443294019808e000c2ac81db023a078c4698019009a005c025837d007a00cc28f8465078200bc25f870b0302059417b85810c26171401a82490b56194c53586010f0215f4112883102a205c434186850d221a8c0e9820905a220d2017c0cd0ab2076c08e851f11a601ec017833d1ba620b43ec88630b36014c17f8a2d03f60f2412b85b10b06053a029c15100f600ac0f1833910a2212c165824d04160a1414086930f662104065809f0ee90136026804700060df40ed801711a6156408e803d05fa09fc025851f08ca187406a885710620b3403d81e300a6074c34a86910a721ad405887170f0a09240694053859a01ec0f1822d02a20bbc3f486b504be19f40588784809b013400b80470096000c2ac84650f99013602381230006234c2ac81db023a0df401e81b51ba63702025c05508a2025a023c07b089100f611a823f02421ada01acacf0d6d00be11e8687008e0faa016c185075606740504027803e03ba010c45107be007c207401b802e0dec1fa812511ba084c00d8359004e0004010802d00fe1c24372810d006900b625580ed05623302010c12506f62b4c03480748037339405583f50066049404d805509d62ad40a2401787ea04941bd807b1a22012c00b8031005a03c400181db00362b74540857500420cf42ab802f05be0132017c5490a8a0d3c269831c80433444025802d00620fd4001801b15ba15e42b68a8106f604940ed8073140e005c16180f301e200bc01088dd0426014c25c83d908d21e4c38286b70156000c0ed83d90b5a01ec015837b003e015c332865d062e00f401d834f02ce03242a3820104ca1712029cd11009600b401883f50006006c56e857503b62a0400b8557062e0d3c235804d824a0fd4078837b11ba084c0bd80fd04f1012e1ed81db0005002e275800a802b03e40d4801480931264334404789ea12e201cc1250f2617142714035814e048c16d807280270cf418b88d311e500360068012802b09a400a402980663744001402782160d6427a815e803b35042758ab30a022bb423c801c801b068c006401d8b9a00740438183025d00766cf801d0af604b424983f0803315640ed837d18d601cc504802d0246081a00ac4eb0dee0f9437f401185f60baa003cb031a0d0006012800100ee37a467f8a5d027a050c049804c800305cc021800108f20c6c19b831d069e01b40b98b69004e34d403d80070392005404e8010802b0df401282f303be30cc172854d00920172008c175030634c41234007800211e418d831d069e01b40b980271a6a004404e800680230cdc1be802505e6077c61982e5009215343768a70800f060c113805f02950006003805500f600245b4809b01560694000838b02c500065b4806d0022027403d8173090200a4000837d004e001c69a8025086a2f340c1801508ca0f040488035003218ec29886370c1a1f4c2018587027500665e68091006a060c0b98b6900321fec5c5825703920af4159864c806b12741888ad6803302440c18bcd02e62da400e8d9f02ba04c4123801904ae18fc2d48aaf0af60d5c2e5831104e62c1200ccd9f16d2006427b835706221f4c0e482fb150900666cf8b69165e04543e982250392098409d4015804a10d40c1807b0902184457a83db024a006c3c9804717ca2b7447a8645080a15d4078826504f10046000806d06fa05cc5b480271a6a01ec0128015010a3504308801110ea00d436c867f03060062008c06d16d201ec04280251a8200a4000834f06aa13dc18e8067004a01b46a0837d16d2001c69a804b0152020447a808b177e00e408c80cf0022035c0d580da8097011c025877f013a21c2009c013034a02d200acb6900f60214003846900da34d40128d41031e00541a784f7063a2f2c0458062802b01ec003802908d201b40c78d35004e00946a0818316d2005402981331af212c40a58d9d0291014e69a806d0052005418e834d00f6001c234818f004e00946a0818300020df40b986d90c2a014c2b68add177e01840ae8547098a01ac1e1406184561fea029c17316d216b42fc84c5080605743768d6903922e2a00ac49d09120c4400a403586f20212014c317069e0c6c000806d06fa05cc0138d3500f600940148481006a02740298a33079615341e084bb0c1a04ac0488b2e80a701b4013809d004a34d44298be4806b05cc18d848900da00940ac86ed0c5629dc6338053010228cc0448ced0232328c0cf80ab01b60142014c025005212241be8d3510ea1b642de818310de14fc3158a33011635f430a8b2e800301b41be817316d2009c0038d35004a27dc667821b066e349c01a834f063600a400082a51a71))) (q (ReplayFast.packedGroup 4 0x234c02a8aad16fe1984332866700861aec32e8a51092a000c019815b19aa026c01d80970036260c0288da906ce03fc02c85cd019a003c2aa88a900222f9200bc0130156000600083a5000600cc04d88d3013a0154275800707420e9c1cd802503462ad4066858b00a20e2c1f2805b18fa19a40258aa10d1a0072009c09d11a6004c015882f0019004e01b801309de0834009c0290136015401b84eb06ba0274469831f000605e404b88b700260cf4624848311e5004e04e88d3145e2f04643400d80ca000a002c0050019003e002804e801700146444009800a01fa003c009000b009c00588d3005e026c03d802b003e005c002818500a208c404b80310042076c6a58a330232049c58f80e5048e13ac58986690cc22a843468a3b0272001c0664005802e014418f8005005e026c03d802b003e2c4c04d802f00f6002c04b800f00b2027418f88d30cce29446d4855d00a9003e2ac802d03b6006446987dd069e13d4007807b063e004a007c55703b600641ec87dd094a0d3c0ad88f30be1002e03d802b001e00e4005809a801f08c40078021805e026c059800300f600ac00f80e500922c4a007c02f00f6026c0c481db006228cc08c8d2706ee00e41f3842b11a600ac00f8017015e010c0728035162603343348661044e06d43468a3b007e) (q (ReplayFast.packedGroup 3 0x6140068111133a0d8457183a510d608c41bb84cd07c50036020800d021e004a006c00f030a34d40064013819a00445aa802b001e06141ae8003002633fc447815b07360e845ff83dd000e010c02a809b132205b400a86990dde0154001803106ee003c0c2820f00b205a40f482e703961c7c14e83330ee6127c47984cb0b7622dc30685a508ca193200ac0cd0bb60d7436f80950822012c14c80e68027001c23c80cd002200ac0218055013605b428286f90d96132424f8b210626086400a8050802308c4007c0170056004c0558007001e2df4277809b05d2010a007c0130156005c015801f0046002400381a3013a) (ReplayFast.packedGroup 2 0x110002062455380028003003c11880090026003400080370016072c002800714ae010a000c013000200aa009c00d01550026020800700222fbc0088009005605b40214009801a00240d180aa801300345aa8bef020e0ddc0078185001202ac2da803f039603841a2400d801e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20914 : (runProg 6 (evenMask 217) (s20914,get4 s20914 0) p20914).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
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
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4287 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6235 := (m.poolC false [12, 15] [58] 0 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 29] [58] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 45] [58] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h16 h21 h36 h38 h44 h56 h71 h74 h80 h82 h85 h98 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u7 := (R u71 Z300 71)
  have u10 := (R u74 Z459 74)
  have u18 := (R u82 Z883 82)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s20914 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5457,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1247,Z7658,Z1247,Z1247⟩,Z2339,Z3209⟩,⟨⟨Z406,Z5805,Z406,Z406⟩,Z1501,(R u98 Z2570 98),Z3465⟩,⟨⟨(R (R Z694 u10 10) u16 16),Z6725,(R (R Z694 u10 10) u16 16),(R (R Z694 u10 10) u16 16)⟩,(R Z1653 u80 80),(R (R Z2776 u38 38) u56 56),Z3820⟩,⟨⟨(R u82 Z1028 82),Z7028,(R u82 Z1028 82),(R u82 Z1028 82)⟩,(R (R (R Z2033 u8 8) u36 36) u38 38),(R u121 Z2973 121),Z5029⟩⟩,⟨⟨⟨Z88,Z5496,Z88,Z88⟩,⟨(R u74 Z1345 74),Z7846,(R u74 Z1345 74),(R u74 Z1345 74)⟩,Z2374,Z3268⟩,⟨⟨(R u74 Z498 74),(R (R Z5970 u16 16) u80 80),(R u74 Z498 74),(R u74 Z498 74)⟩,Z1518,Z2600,Z3563⟩,⟨⟨(R u71 Z761 71),(R (R (R Z6785 u16 16) u80 80) u104 104),(R u71 Z761 71),(R u71 Z761 71)⟩,(R Z1786 u36 36),Z2821,(R Z4023 u8 8)⟩,⟨⟨(R u21 Z1097 21),Z7386,(R u21 Z1097 21),(R u21 Z1097 21)⟩,(R u98 (R u74 Z2152 74) 98),(R u121 (R u91 Z3040 91) 121),Z5127⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R Z5610 u36 36),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,(R u91 Z1389 91),Z2418,Z3304⟩,⟨⟨(R u91 Z554 91),(R (R Z6302 u16 16) u80 80),(R u91 Z554 91),(R u91 Z554 91)⟩,Z1547,Z2649,Z3647⟩,⟨⟨(R u82 Z920 82),Z6874,(R u82 Z920 82),(R u82 Z920 82)⟩,(R u37 Z1880 37),Z2852,(R Z4793 u8 8)⟩,⟨⟨(R u82 Z1138 82),(R (R Z7441 u16 16) u80 80),(R u82 Z1138 82),(R u82 Z1138 82)⟩,(R Z2221 u108 108),(R u121 Z3142 121),Z5181⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),(R Z5749 u56 56),(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,(R u91 Z1429 91),(R u44 Z2452 44),Z3372⟩,⟨⟨(R Z644 u5 5),(R (R Z6332 u16 16) u80 80),(R Z644 u5 5),(R Z644 u5 5)⟩,(R u91 Z1596 91),Z2696,Z3746⟩,⟨⟨(R u91 Z980 91),Z6973,(R u91 Z980 91),(R u91 Z980 91)⟩,(R u101 Z1940 101),(R Z2908 u104 104),Z4910⟩,⟨⟨(R Z1196 u85 85),(R (R Z7475 u16 16) u80 80),(R Z1196 u85 85),(R Z1196 u85 85)⟩,(R u37 Z2281 37),Z3193,Z5383⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z5468 u36 36),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z7720,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,Z2348,Z3233⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R Z5847 u56 56),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,Z1505,(R u98 (R u82 Z2577 82) 98),Z3519⟩,⟨⟨Z705,Z6729,Z705,Z705⟩,(R u37 (R u1 Z1672 1) 37),Z2784,Z3835⟩,⟨⟨Z1032,(R (R Z7295 u16 16) u80 80),Z1032,Z1032⟩,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R u121 Z2977 121),Z5079⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5508,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1351 82),Z2380,Z3276⟩,⟨⟨(R u74 (R Z507 u66 66) 74),(R (R Z6042 u16 16) u80 80),(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,Z1529,Z2626,Z3575⟩,⟨⟨(R u71 Z770 71),(R (R Z6790 u16 16) u80 80),(R u71 Z770 71),(R u71 Z770 71)⟩,Z1811,(R Z2830 u56 56),Z4287⟩,⟨⟨(R u21 Z1104 21),(R (R Z7425 u16 16) u80 80),(R u21 Z1104 21),(R u21 Z1104 21)⟩,Z2170,Z3091,Z5140⟩⟩,⟨⟨⟨Z186,Z5661,Z186,Z186⟩,Z1394,Z2430,Z3310⟩,⟨⟨Z565,(R (R Z6307 u16 16) u80 80),Z565,Z565⟩,Z1551,(R (R Z2670 u36 36) u56 56),Z3665⟩,⟨⟨(R u82 (R Z932 u66 66) 82),(R (R Z6917 u16 16) u80 80),(R u82 (R Z932 u66 66) 82),(R u82 (R Z932 u66 66) 82)⟩,(R (R u37 (R Z1888 u5 5) 37) u38 38),Z2856,(R (R Z4809 u8 8) u56 56)⟩,⟨⟨(R Z1145 u85 85),(R (R Z7456 u16 16) u80 80),(R Z1145 u85 85),(R Z1145 u85 85)⟩,(R u44 Z2229 44),(R u121 Z3150 121),Z5215⟩⟩,⟨⟨⟨(R u71 Z331 71),(R (R Z5770 u36 36) u56 56),(R u71 Z331 71),(R u71 Z331 71)⟩,(R u21 Z1455 21),(R (R (R Z2487 u80 80) u104 104) u108 108),Z3378⟩,⟨⟨(R Z665 u69 69),(R (R Z6340 u16 16) u80 80),(R Z665 u69 69),(R Z665 u69 69)⟩,Z1608,(R u37 Z2703 37),Z3756⟩,⟨⟨Z995,Z6980,Z995,Z995⟩,(R u37 Z1960 37),(R u57 Z2929 57),Z4957⟩,⟨⟨(R (R Z1224 u8 8) u56 56),(R (R Z7479 u16 16) u80 80),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,(R u101 Z2304 101),Z3197,(R Z5399 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5481,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z7803 u104 104),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,(R Z2354 u38 38),Z3245⟩,⟨⟨(R u65 Z450 65),(R Z5857 u56 56),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1509,(R u98 Z2581 98),Z3536⟩,⟨⟨(R u74 Z715 74),(R Z6771 u104 104),(R u74 Z715 74),(R u74 Z715 74)⟩,(R u98 Z1750 98),Z2797,Z3866⟩,⟨⟨Z1040,(R (R Z7301 u16 16) u80 80),Z1040,Z1040⟩,(R u121 Z2100 121),(R u121 Z2981 121),Z5090⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5568 u56 56),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u91 Z1378 91),Z2392,(R Z3288 u56 56)⟩,⟨⟨(R u27 Z518 27),Z6068,(R u27 Z518 27),(R u27 Z518 27)⟩,Z1535,Z2633,Z3602⟩,⟨⟨(R u82 (R u65 Z859 65) 82),Z6834,(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,(R Z1815 u97 97),Z2837,(R Z4539 u56 56)⟩,⟨⟨Z1111,(R (R Z7430 u16 16) u80 80),Z1111,Z1111⟩,(R u44 Z2179 44),(R Z3102 u108 108),Z5146⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z5710 u36 36),(R Z190 u66 66),(R Z190 u66 66)⟩,(R u27 Z1402 27),(R u44 Z2436 44),Z3315⟩,⟨⟨(R u74 Z605 74),(R (R (R Z6317 u16 16) u80 80) u104 104),(R u74 Z605 74),(R u74 Z605 74)⟩,(R u27 Z1564 27),Z2675,Z3689⟩,⟨⟨(R u27 Z941 27),(R (R Z6937 u16 16) u80 80),(R u27 Z941 27),(R u27 Z941 27)⟩,(R u101 Z1895 101),Z2887,(R (R (R Z4864 u8 8) u36 36) u56 56)⟩,⟨⟨(R u21 Z1152 21),(R (R Z7460 u16 16) u80 80),(R u21 Z1152 21),(R u21 Z1152 21)⟩,(R u44 Z2236 44),Z3167,Z5320⟩⟩,⟨⟨⟨(R u71 (R Z349 u69 69) 71),(R (R Z5783 u36 36) u56 56),(R u71 (R Z349 u69 69) 71),(R u71 (R Z349 u69 69) 71)⟩,Z1477,(R u121 Z2525 121),Z3443⟩,⟨⟨(R Z670 u69 69),Z6510,(R Z670 u69 69),(R Z670 u69 69)⟩,(R Z1629 u16 16),(R u101 Z2732 101),Z3795⟩,⟨⟨(R Z1011 u18 18),Z7004,(R Z1011 u18 18),(R Z1011 u18 18)⟩,(R u37 Z1972 37),(R u121 Z2936 121),(R Z5008 u56 56)⟩,⟨⟨Z1233,(R (R Z7484 u16 16) u80 80),Z1233,Z1233⟩,(R u101 Z2313 101),Z3201,(R Z5412 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5490 u56 56),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1307,Z7835,Z1307,Z1307⟩,Z2361,Z3258⟩,⟨⟨(R u74 Z491 74),(R Z5871 u56 56),(R u74 Z491 74),(R u74 Z491 74)⟩,Z1514,(R u82 Z2585 82),Z3546⟩,⟨⟨Z724,Z6777,Z724,Z724⟩,(R u98 (R (R Z1761 u66 66) u97 97) 98),Z2803,Z3881⟩,⟨⟨(R u21 (R Z1066 u5 5) 21),(R (R Z7305 u16 16) u80 80),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,(R Z2112 u97 97),(R u57 (R u27 Z3014 27) 57),Z5115⟩⟩,⟨⟨⟨(R Z162 u8 8),Z5596,(R Z162 u8 8),(R Z162 u8 8)⟩,(R u91 Z1384 91),Z2406,Z3294⟩,⟨⟨(R u91 Z544 91),(R (R Z6235 u16 16) u80 80),(R u91 Z544 91),(R u91 Z544 91)⟩,Z1542,Z2644,Z3620⟩,⟨⟨(R u82 Z913 82),(R Z6861 u104 104),(R u82 Z913 82),(R u82 Z913 82)⟩,Z1854,Z2843,(R Z4761 u8 8)⟩,⟨⟨(R u82 Z1134 82),(R (R (R Z7436 u16 16) u80 80) u104 104),(R u82 Z1134 82),(R u82 Z1134 82)⟩,Z2214,(R u121 Z3132 121),Z5173⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z5735,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,(R u91 Z1425 91),Z2443,Z3326⟩,⟨⟨(R Z639 u5 5),(R (R Z6325 u16 16) u80 80),(R Z639 u5 5),(R Z639 u5 5)⟩,(R u91 Z1585 91),Z2688,Z3696⟩,⟨⟨(R u91 Z971 91),(R (R Z6942 u16 16) u80 80),(R u91 Z971 91),(R u91 Z971 91)⟩,(R u101 (R u98 Z1936 98) 101),Z2894,(R (R Z4885 u8 8) u56 56)⟩,⟨⟨Z1183,(R (R (R Z7465 u16 16) u80 80) u104 104),Z1183,Z1183⟩,(R u44 (R Z2245 u36 36) 44),Z3175,(R Z5375 u36 36)⟩⟩,⟨⟨⟨(R u71 Z382 71),Z5793,(R u71 Z382 71),(R u71 Z382 71)⟩,(R Z1495 u85 85),Z2541,Z3451⟩,⟨⟨Z681,(R Z6624 u104 104),Z681,Z681⟩,Z1643,(R Z2748 u85 85),Z3813⟩,⟨⟨Z1021,(R Z7010 u104 104),Z1021,Z1021⟩,(R u101 Z1998 101),(R u121 Z2942 121),(R Z5020 u36 36)⟩,⟨⟨Z1237,Z7637,Z1237,Z1237⟩,(R u101 Z2322 101),Z3205,Z5441⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5461,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1248,(R Z7664 u104 104),Z1248,Z1248⟩,Z2341,Z3210⟩,⟨⟨(R u1 Z417 1),(R Z5819 u56 56),(R u1 Z417 1),(R u1 Z417 1)⟩,Z1502,(R u82 Z2571 82),Z3508⟩,⟨⟨(R u74 Z702 74),Z6726,(R u74 Z702 74),(R u74 Z702 74)⟩,(R Z1656 u80 80),(R (R Z2777 u38 38) u56 56),Z3821⟩,⟨⟨(R u82 Z1029 82),Z7029,(R u82 Z1029 82),(R u82 Z1029 82)⟩,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R u121 Z2974 121),Z5033⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5503 u56 56),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u82 (R u74 Z1347 74) 82),Z7849,(R u82 (R u74 Z1347 74) 82),(R u82 (R u74 Z1347 74) 82)⟩,Z2376,Z3270⟩,⟨⟨(R u74 Z501 74),(R (R Z5972 u16 16) u80 80),(R u74 Z501 74),(R u74 Z501 74)⟩,Z1522,Z2616,Z3564⟩,⟨⟨(R u71 Z764 71),(R (R Z6787 u16 16) u80 80),(R u71 Z764 71),(R u71 Z764 71)⟩,(R Z1787 u36 36),Z2824,(R (R Z4035 u8 8) u56 56)⟩,⟨⟨(R u21 Z1098 21),Z7390,(R u21 Z1098 21),(R u21 Z1098 21)⟩,(R u98 Z2160 98),(R u121 (R u91 Z3041 91) 121),Z5131⟩⟩,⟨⟨⟨Z172,(R Z5634 u56 56),Z172,Z172⟩,(R u91 Z1390 91),Z2421,Z3305⟩,⟨⟨(R u91 Z557 91),(R (R Z6304 u16 16) u80 80),(R u91 Z557 91),(R u91 Z557 91)⟩,Z1548,Z2651,Z3649⟩,⟨⟨(R u82 Z922 82),Z6875,(R u82 Z922 82),(R u82 Z922 82)⟩,(R u37 Z1882 37),Z2853,(R Z4794 u8 8)⟩,⟨⟨(R u82 Z1139 82),(R (R Z7442 u16 16) u80 80),(R u82 Z1139 82),(R u82 Z1139 82)⟩,(R u44 Z2224 44),(R u121 Z3143 121),(R Z5183 u56 56)⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R Z5761 u36 36),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,(R u91 Z1430 91),Z2464,Z3373⟩,⟨⟨Z645,(R (R Z6333 u16 16) u80 80),Z645,Z645⟩,(R u91 Z1597 91),Z2697,Z3749⟩,⟨⟨(R u91 Z982 91),(R Z6974 u104 104),(R u91 Z982 91),(R u91 Z982 91)⟩,(R u101 Z1941 101),(R Z2909 u104 104),Z4943⟩,⟨⟨Z1201,(R (R Z7476 u16 16) u80 80),Z1201,Z1201⟩,(R u37 Z2284 37),Z3194,Z5387⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z5473,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z7724,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,(R Z2350 u38 38),Z3236⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R Z5848 u56 56),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,Z1506,Z2578,Z3522⟩,⟨⟨Z706,Z6730,Z706,Z706⟩,(R u37 (R u1 Z1677 1) 37),Z2793,Z3841⟩,⟨⟨Z1033,(R (R Z7296 u16 16) u80 80),Z1033,Z1033⟩,(R u57 Z2076 57),(R u121 Z2978 121),Z5081⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5532 u36 36),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 (R u74 Z1353 74) 82),Z2382,Z3277⟩,⟨⟨(R u74 (R Z509 u66 66) 74),(R (R Z6043 u16 16) u80 80),(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,Z1532,Z2627,Z3589⟩,⟨⟨(R Z773 u80 80),(R (R Z6791 u16 16) u80 80),(R Z773 u80 80),(R Z773 u80 80)⟩,(R Z1812 u97 97),(R Z2831 u56 56),Z4343⟩,⟨⟨(R u21 Z1105 21),(R (R (R Z7426 u16 16) u80 80) u104 104),(R u21 Z1105 21),(R u21 Z1105 21)⟩,(R u44 Z2172 44),Z3096,Z5141⟩⟩,⟨⟨⟨Z187,(R Z5665 u36 36),Z187,Z187⟩,(R u27 Z1396 27),Z2432,Z3312⟩,⟨⟨(R u44 Z574 44),(R (R Z6308 u16 16) u80 80),(R u44 Z574 44),(R u44 Z574 44)⟩,(R u27 Z1558 27),(R (R Z2672 u36 36) u56 56),Z3666⟩,⟨⟨(R u82 (R Z933 u66 66) 82),Z6920,(R u82 (R Z933 u66 66) 82),(R u82 (R Z933 u66 66) 82)⟩,(R u101 Z1889 101),Z2857,(R (R Z4822 u8 8) u56 56)⟩,⟨⟨Z1148,(R (R Z7457 u16 16) u80 80),Z1148,Z1148⟩,(R u44 Z2230 44),Z3155,Z5221⟩⟩,⟨⟨⟨(R u71 Z334 71),(R Z5771 u36 36),(R u71 Z334 71),(R u71 Z334 71)⟩,(R u21 Z1461 21),(R u57 Z2490 57),Z3380⟩,⟨⟨(R Z666 u69 69),(R (R Z6342 u16 16) u80 80),(R Z666 u69 69),(R Z666 u69 69)⟩,Z1617,(R u37 (R u21 Z2710 21) 37),Z3763⟩,⟨⟨Z999,Z6983,Z999,Z999⟩,(R u37 Z1961 37),(R u121 Z2931 121),Z4958⟩,⟨⟨(R (R Z1225 u8 8) u56 56),(R (R Z7480 u16 16) u80 80),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,(R u101 Z2307 101),Z3198,Z5400⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5484 u56 56),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z7807 u104 104),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,(R Z2355 u38 38),Z3246⟩,⟨⟨(R u74 Z486 74),(R Z5863 u56 56),(R u74 Z486 74),(R u74 Z486 74)⟩,Z1511,(R u82 Z2582 82),Z3539⟩,⟨⟨(R u74 Z716 74),Z6773,(R u74 Z716 74),(R u74 Z716 74)⟩,(R u98 Z1752 98),Z2800,Z3868⟩,⟨⟨(R u21 Z1051 21),(R (R Z7302 u16 16) u80 80),(R u21 Z1051 21),(R u21 Z1051 21)⟩,(R u121 Z2102 121),(R u121 Z2982 121),Z5091⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5587,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u91 Z1379 91),Z2401,(R Z3290 u56 56)⟩,⟨⟨(R u27 Z522 27),(R Z6072 u104 104),(R u27 Z522 27),(R u27 Z522 27)⟩,Z1537,Z2639,Z3613⟩,⟨⟨(R u82 (R u65 Z866 65) 82),Z6837,(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,(R Z1817 u97 97),Z2839,(R Z4659 u56 56)⟩,⟨⟨Z1115,(R (R Z7431 u16 16) u80 80),Z1115,Z1115⟩,Z2207,(R Z3103 u108 108),(R Z5150 u36 36)⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z5716 u36 36),(R Z191 u66 66),(R Z191 u66 66)⟩,(R u91 Z1421 91),Z2437,Z3316⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R (R (R Z6318 u16 16) u80 80) u104 104),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,(R u27 Z1571 27),Z2676,Z3690⟩,⟨⟨(R u27 Z945 27),(R (R (R Z6938 u16 16) u80 80) u104 104),(R u27 Z945 27),(R u27 Z945 27)⟩,(R u101 Z1896 101),Z2889,(R (R Z4879 u8 8) u56 56)⟩,⟨⟨(R Z1173 u7 7),(R (R (R Z7462 u16 16) u80 80) u104 104),(R Z1173 u7 7),(R Z1173 u7 7)⟩,(R u44 Z2239 44),Z3172,Z5321⟩⟩,⟨⟨⟨(R u71 (R Z350 u69 69) 71),(R Z5787 u36 36),(R u71 (R Z350 u69 69) 71),(R u71 (R Z350 u69 69) 71)⟩,Z1483,(R u121 Z2529 121),Z3446⟩,⟨⟨Z671,Z6512,Z671,Z671⟩,(R Z1631 u16 16),(R u101 Z2734 101),Z3799⟩,⟨⟨(R u82 Z1016 82),Z7006,(R u82 Z1016 82),(R u82 Z1016 82)⟩,(R u101 Z1995 101),(R u121 Z2939 121),(R Z5013 u36 36)⟩,⟨⟨Z1234,(R (R Z7485 u16 16) u80 80),Z1234,Z1234⟩,(R u101 Z2316 101),Z3202,Z5431⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5492,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1328 u10 10) u18 18),Z7836,(R (R Z1328 u10 10) u18 18),(R (R Z1328 u10 10) u18 18)⟩,Z2362,Z3260⟩,⟨⟨(R u74 Z492 74),Z5953,(R u74 Z492 74),(R u74 Z492 74)⟩,Z1515,(R u98 (R u82 Z2586 82) 98),Z3547⟩,⟨⟨(R (R Z745 u7 7) u16 16),(R (R Z6781 u16 16) u80 80),(R (R Z745 u7 7) u16 16),(R (R Z745 u7 7) u16 16)⟩,(R u98 (R (R Z1762 u66 66) u97 97) 98),Z2804,Z3882⟩,⟨⟨(R u21 (R Z1067 u5 5) 21),(R (R Z7306 u16 16) u80 80),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,Z2117,(R u57 (R u27 Z3015 27) 57),Z5116⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R Z5598 u36 36),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,(R u91 Z1385 91),Z2407,Z3295⟩,⟨⟨(R u91 Z546 91),(R (R Z6236 u16 16) u80 80),(R u91 Z546 91),(R u91 Z546 91)⟩,Z1543,Z2645,Z3642⟩,⟨⟨(R u82 Z914 82),Z6869,(R u82 Z914 82),(R u82 Z914 82)⟩,(R u98 Z1860 98),Z2845,(R (R Z4764 u8 8) u56 56)⟩,⟨⟨Z1135,(R (R Z7438 u16 16) u80 80),Z1135,Z1135⟩,(R Z2217 u108 108),(R u121 Z3136 121),(R Z5174 u56 56)⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z5736,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,(R u91 Z1426 91),(R u44 Z2446 44),Z3352⟩,⟨⟨(R Z640 u5 5),(R (R Z6326 u16 16) u80 80),(R Z640 u5 5),(R Z640 u5 5)⟩,(R u91 Z1590 91),Z2692,Z3727⟩,⟨⟨(R u91 Z973 91),(R (R Z6943 u16 16) u80 80),(R u91 Z973 91),(R u91 Z973 91)⟩,(R u101 (R u98 Z1937 98) 101),Z2896,(R Z4886 u8 8)⟩,⟨⟨(R u71 Z1184 71),(R (R (R Z7466 u16 16) u80 80) u104 104),(R u71 Z1184 71),(R u71 Z1184 71)⟩,(R u44 (R Z2249 u36 36) 44),Z3178,(R (R Z5378 u36 36) u56 56)⟩⟩,⟨⟨⟨(R u71 Z385 71),Z5796,(R u71 Z385 71),(R u71 Z385 71)⟩,(R Z1498 u85 85),Z2542,Z3454⟩,⟨⟨Z691,(R Z6628 u104 104),Z691,Z691⟩,Z1645,Z2753,Z3814⟩,⟨⟨Z1022,(R Z7013 u104 104),Z1022,Z1022⟩,(R u101 (R u71 Z1999 71) 101),(R u121 Z2945 121),Z5021⟩,⟨⟨Z1241,Z7638,Z1241,Z1241⟩,Z2325,Z3206,Z5443⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5462,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1249,Z7679,Z1249,Z1249⟩,Z2342,Z3211⟩,⟨⟨(R Z429 u10 10),Z5820,(R Z429 u10 10),(R Z429 u10 10)⟩,Z1503,(R u98 Z2573 98),Z3509⟩,⟨⟨(R u74 Z703 74),Z6727,(R u74 Z703 74),(R u74 Z703 74)⟩,(R Z1657 u80 80),(R Z2778 u38 38),Z3823⟩,⟨⟨(R u82 Z1030 82),Z7031,(R u82 Z1030 82),(R u82 Z1030 82)⟩,(R (R (R Z2035 u8 8) u38 38) u56 56),(R u121 Z2975 121),(R Z5038 u56 56)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5506,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u82 Z1348 82),Z2377,Z3271⟩,⟨⟨(R u74 Z504 74),Z6014,(R u74 Z504 74),(R u74 Z504 74)⟩,Z1524,Z2621,Z3572⟩,⟨⟨(R u71 Z765 71),(R (R Z6788 u16 16) u80 80),(R u71 Z765 71),(R u71 Z765 71)⟩,(R Z1788 u36 36),(R Z2827 u56 56),Z4163⟩,⟨⟨(R u21 Z1099 21),Z7392,(R u21 Z1099 21),(R u21 Z1099 21)⟩,(R u98 (R u74 Z2161 74) 98),Z3052,(R Z5134 u56 56)⟩⟩,⟨⟨⟨Z184,Z5636,Z184,Z184⟩,(R u91 Z1392 91),Z2427,Z3307⟩,⟨⟨(R u91 Z558 91),(R (R Z6305 u16 16) u80 80),(R u91 Z558 91),(R u91 Z558 91)⟩,Z1549,Z2656,Z3661⟩,⟨⟨(R u82 Z927 82),Z6876,(R u82 Z927 82),(R u82 Z927 82)⟩,(R u37 Z1883 37),Z2854,(R (R Z4795 u8 8) u56 56)⟩,⟨⟨(R u82 Z1140 82),(R (R (R Z7453 u16 16) u80 80) u104 104),(R u82 Z1140 82),(R u82 Z1140 82)⟩,(R u44 Z2226 44),(R u121 Z3144 121),(R Z5187 u56 56)⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R (R Z5764 u36 36) u56 56),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,Z1446,(R (R (R Z2483 u80 80) u104 104) u108 108),Z3375⟩,⟨⟨Z647,(R (R Z6336 u16 16) u80 80),Z647,Z647⟩,(R u91 Z1598 91),Z2699,Z3750⟩,⟨⟨Z985,Z6977,Z985,Z985⟩,Z1958,(R Z2910 u104 104),Z4944⟩,⟨⟨Z1206,(R (R Z7477 u16 16) u80 80),Z1206,Z1206⟩,(R u37 Z2285 37),Z3195,Z5390⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z5477 u56 56),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z7789,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,(R Z2351 u38 38),Z3239⟩,⟨⟨(R u65 Z443 65),(R Z5849 u56 56),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1507,(R u98 Z2579 98),Z3524⟩,⟨⟨Z707,(R (R Z6764 u16 16) u80 80),Z707,Z707⟩,(R u37 (R u1 Z1678 1) 37),Z2794,Z3854⟩,⟨⟨Z1034,(R (R Z7298 u16 16) u80 80),Z1034,Z1034⟩,(R u121 Z2093 121),(R u121 Z2979 121),(R Z5084 u56 56)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5544 u36 36),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u27 Z1364 27),Z2388,Z3283⟩,⟨⟨(R u74 (R Z510 u66 66) 74),(R (R Z6044 u16 16) u80 80),(R u74 (R Z510 u66 66) 74),(R u74 (R Z510 u66 66) 74)⟩,Z1533,Z2630,Z3596⟩,⟨⟨Z830,(R (R Z6792 u16 16) u80 80),Z830,Z830⟩,(R Z1813 u97 97),Z2834,Z4395⟩,⟨⟨Z1109,(R (R Z7428 u16 16) u80 80),Z1109,Z1109⟩,(R u44 Z2175 44),(R Z3099 u108 108),(R Z5144 u56 56)⟩⟩,⟨⟨⟨(R Z188 u66 66),(R Z5689 u56 56),(R Z188 u66 66),(R Z188 u66 66)⟩,(R u27 Z1399 27),Z2434,Z3313⟩,⟨⟨(R u44 Z585 44),(R (R Z6314 u16 16) u80 80),(R u44 Z585 44),(R u44 Z585 44)⟩,(R u27 Z1559 27),(R (R Z2673 u36 36) u56 56),Z3668⟩,⟨⟨(R u82 (R Z934 u66 66) 82),(R (R Z6934 u16 16) u80 80),(R u82 (R Z934 u66 66) 82),(R u82 (R Z934 u66 66) 82)⟩,(R u101 Z1891 101),Z2858,(R (R Z4855 u8 8) u56 56)⟩,⟨⟨(R u21 Z1149 21),(R (R Z7458 u16 16) u80 80),(R u21 Z1149 21),(R u21 Z1149 21)⟩,(R u44 Z2233 44),Z3158,(R Z5294 u56 56)⟩⟩,⟨⟨⟨(R u71 (R Z347 u69 69) 71),(R (R Z5775 u36 36) u56 56),(R u71 (R Z347 u69 69) 71),(R u71 (R Z347 u69 69) 71)⟩,(R u21 Z1467 21),(R u121 Z2516 121),Z3401⟩,⟨⟨(R Z668 u69 69),(R (R Z6344 u16 16) u80 80),(R Z668 u69 69),(R Z668 u69 69)⟩,Z1621,(R u37 (R u21 Z2716 21) 37),Z3786⟩,⟨⟨Z1008,(R Z7001 u104 104),Z1008,Z1008⟩,(R u37 Z1969 37),(R u121 Z2933 121),(R Z4962 u56 56)⟩,⟨⟨(R (R Z1227 u8 8) u56 56),(R (R Z7481 u16 16) u80 80),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,(R u101 Z2310 101),Z3199,(R Z5404 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z5485,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z7811 u104 104),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,Z2356,Z3251⟩,⟨⟨(R u74 Z488 74),(R Z5869 u56 56),(R u74 Z488 74),(R u74 Z488 74)⟩,Z1512,(R u98 (R u82 Z2583 82) 98),Z3542⟩,⟨⟨Z717,Z6774,Z717,Z717⟩,(R u98 Z1755 98),Z2801,Z3875⟩,⟨⟨(R u21 (R Z1063 u5 5) 21),(R (R Z7303 u16 16) u80 80),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,(R u121 Z2106 121),Z2998,(R Z5098 u56 56)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5591,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u91 Z1381 91),Z2403,Z3291⟩,⟨⟨(R u27 Z524 27),(R (R Z6233 u16 16) u80 80),(R u27 Z524 27),(R u27 Z524 27)⟩,Z1538,Z2641,Z3614⟩,⟨⟨(R u82 Z910 82),(R Z6848 u104 104),(R u82 Z910 82),(R u82 Z910 82)⟩,(R u98 Z1847 98),Z2840,(R (R Z4747 u8 8) u56 56)⟩,⟨⟨(R u82 Z1132 82),(R (R Z7432 u16 16) u80 80),(R u82 Z1132 82),(R u82 Z1132 82)⟩,Z2209,(R u57 Z3106 57),Z5159⟩⟩,⟨⟨⟨Z247,(R Z5721 u56 56),Z247,Z247⟩,(R u91 Z1423 91),(R u44 Z2440 44),Z3317⟩,⟨⟨Z618,(R (R (R Z6319 u16 16) u80 80) u104 104),Z618,Z618⟩,(R u27 Z1572 27),Z2677,Z3691⟩,⟨⟨(R u27 Z954 27),(R (R Z6940 u16 16) u80 80),(R u27 Z954 27),(R u27 Z954 27)⟩,(R u101 Z1901 101),Z2890,(R Z4883 u8 8)⟩,⟨⟨(R u71 Z1180 71),(R (R (R Z7463 u16 16) u80 80) u104 104),(R u71 Z1180 71),(R u71 Z1180 71)⟩,(R u44 Z2242 44),Z3173,Z5345⟩⟩,⟨⟨⟨(R u71 (R Z352 u69 69) 71),Z5789,(R u71 (R Z352 u69 69) 71),(R u71 (R Z352 u69 69) 71)⟩,Z1489,(R u121 Z2532 121),Z3447⟩,⟨⟨Z679,(R Z6618 u104 104),Z679,Z679⟩,Z1636,(R u101 Z2738 101),Z3810⟩,⟨⟨(R u82 Z1018 82),Z7007,(R u82 Z1018 82),(R u82 Z1018 82)⟩,(R u101 Z1996 101),(R u121 Z2940 121),(R Z5014 u36 36)⟩,⟨⟨Z1235,(R (R Z7486 u16 16) u80 80),Z1235,Z1235⟩,(R u101 Z2317 101),Z3203,Z5432⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97),Z5493,(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97),(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97)⟩,⟨(R (R Z1331 u10 10) u18 18),Z7837,(R (R Z1331 u10 10) u18 18),(R (R Z1331 u10 10) u18 18)⟩,Z2366,Z3264⟩,⟨⟨(R u74 Z495 74),Z5954,(R u74 Z495 74),(R u74 Z495 74)⟩,Z1516,(R u98 (R u82 Z2587 82) 98),Z3548⟩,⟨⟨(R (R Z746 u7 7) u16 16),(R (R Z6782 u16 16) u80 80),(R (R Z746 u7 7) u16 16),(R (R Z746 u7 7) u16 16)⟩,(R u98 (R (R Z1763 u66 66) u97 97) 98),Z2805,Z3888⟩,⟨⟨(R u21 (R Z1068 u5 5) 21),Z7350,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,(R u98 Z2148 98),(R u121 (R u91 Z3029 91) 121),Z5120⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z5601,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,(R u91 Z1387 91),Z2412,Z3299⟩,⟨⟨(R u91 Z548 91),Z6249,(R u91 Z548 91),(R u91 Z548 91)⟩,Z1544,Z2646,Z3644⟩,⟨⟨(R u82 Z916 82),Z6870,(R u82 Z916 82),(R u82 Z916 82)⟩,(R (R Z1869 u104 104) u108 108),Z2847,(R (R Z4789 u8 8) u36 36)⟩,⟨⟨Z1136,(R (R Z7439 u16 16) u80 80),Z1136,Z1136⟩,(R Z2219 u108 108),(R u121 Z3137 121),Z5177⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u38 38),(R Z5747 u56 56),(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,(R u91 Z1427 91),(R u44 Z2447 44),Z3353⟩,⟨⟨(R Z642 u5 5),(R (R Z6327 u16 16) u80 80),(R Z642 u5 5),(R Z642 u5 5)⟩,(R u91 Z1591 91),Z2693,Z3742⟩,⟨⟨(R u91 Z977 91),(R (R Z6944 u16 16) u80 80),(R u91 Z977 91),(R u91 Z977 91)⟩,(R u101 (R u98 Z1938 98) 101),Z2898,(R (R Z4894 u8 8) u56 56)⟩,⟨⟨(R u71 Z1193 71),(R (R (R Z7467 u16 16) u80 80) u104 104),(R u71 Z1193 71),(R u71 Z1193 71)⟩,Z2276,Z3186,(R Z5381 u36 36)⟩⟩,⟨⟨⟨Z391,(R Z5798 u56 56),Z391,Z391⟩,(R Z1499 u85 85),Z2552,Z3460⟩,⟨⟨(R (R Z692 u10 10) u16 16),(R (R Z6716 u16 16) u80 80),(R (R Z692 u10 10) u16 16),(R (R Z692 u10 10) u16 16)⟩,Z1647,Z2762,Z3816⟩,⟨⟨(R u82 Z1026 82),Z7022,(R u82 Z1026 82),(R u82 Z1026 82)⟩,(R u101 (R u71 Z2000 71) 101),Z2946,Z5022⟩,⟨⟨Z1243,Z7640,Z1243,Z1243⟩,Z2329,Z3207,Z5452⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5463,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1252,Z7702,Z1252,Z1252⟩,Z2345,Z3219⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z5841,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,Z1504,(R u82 Z2574 82),Z3517⟩,⟨⟨(R u74 Z704 74),Z6728,(R u74 Z704 74),(R u74 Z704 74)⟩,(R Z1658 u80 80),(R (R Z2779 u38 38) u56 56),Z3824⟩,⟨⟨(R u82 Z1031 82),Z7034,(R u82 Z1031 82),(R u82 Z1031 82)⟩,(R (R (R Z2036 u8 8) u36 36) u56 56),(R u121 Z2976 121),Z5039⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5507,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 (R u74 Z1350 74) 82),Z2379,Z3274⟩,⟨⟨(R u74 (R Z506 u66 66) 74),(R (R Z6041 u16 16) u80 80),(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,Z1525,Z2623,Z3574⟩,⟨⟨(R u71 Z768 71),(R (R Z6789 u16 16) u80 80),(R u71 Z768 71),(R u71 Z768 71)⟩,Z1799,(R Z2829 u56 56),(R Z4239 u56 56)⟩,⟨⟨(R u21 Z1103 21),(R (R Z7423 u16 16) u80 80),(R u21 Z1103 21),(R u21 Z1103 21)⟩,(R u98 (R u74 Z2163 74) 98),(R u44 Z3069 44),Z5136⟩⟩,⟨⟨⟨Z185,Z5656,Z185,Z185⟩,(R u91 Z1393 91),Z2429,Z3308⟩,⟨⟨Z560,(R (R Z6306 u16 16) u80 80),Z560,Z560⟩,Z1550,Z2662,Z3663⟩,⟨⟨(R u82 (R Z930 u66 66) 82),Z6881,(R u82 (R Z930 u66 66) 82),(R u82 (R Z930 u66 66) 82)⟩,(R u37 Z1885 37),Z2855,(R Z4796 u8 8)⟩,⟨⟨Z1141,(R (R Z7455 u16 16) u80 80),Z1141,Z1141⟩,(R u44 Z2227 44),(R u121 Z3149 121),Z5214⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R Z5765 u36 36),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,Z1447,(R (R (R Z2486 u80 80) u104 104) u108 108),Z3376⟩,⟨⟨Z648,(R (R Z6338 u16 16) u80 80),Z648,Z648⟩,Z1606,Z2700,Z3754⟩,⟨⟨Z989,Z6979,Z989,Z989⟩,(R u37 Z1959 37),(R Z2911 u104 104),Z4949⟩,⟨⟨Z1212,(R (R Z7478 u16 16) u80 80),Z1212,Z1212⟩,(R u37 Z2291 37),Z3196,Z5394⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5478,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z7796,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,(R Z2353 u38 38),Z3240⟩,⟨⟨(R u65 Z447 65),(R Z5853 u56 56),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1508,(R u82 Z2580 82),Z3525⟩,⟨⟨(R u74 Z714 74),Z6768,(R u74 Z714 74),(R u74 Z714 74)⟩,(R u98 Z1749 98),Z2796,Z3861⟩,⟨⟨Z1035,(R (R (R Z7299 u16 16) u80 80) u104 104),Z1035,Z1035⟩,(R u121 Z2096 121),(R u121 Z2980 121),Z5089⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5550 u36 36),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u27 Z1377 27),Z2389,(R Z3286 u56 56)⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z6066,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,Z1534,Z2632,Z3599⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z6833,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,(R Z1814 u97 97),Z2836,Z4527⟩,⟨⟨Z1110,(R (R Z7429 u16 16) u80 80),Z1110,Z1110⟩,(R u44 Z2177 44),(R Z3101 u108 108),Z5145⟩⟩,⟨⟨⟨(R Z189 u66 66),Z5691,(R Z189 u66 66),(R Z189 u66 66)⟩,(R u27 Z1400 27),Z2435,Z3314⟩,⟨⟨(R u74 Z593 74),(R (R Z6316 u16 16) u80 80),(R u74 Z593 74),(R u74 Z593 74)⟩,(R u27 Z1560 27),Z2674,Z3670⟩,⟨⟨(R u82 (R Z935 u66 66) 82),(R (R Z6935 u16 16) u80 80),(R u82 (R Z935 u66 66) 82),(R u82 (R Z935 u66 66) 82)⟩,(R u101 Z1892 101),Z2886,(R (R Z4861 u8 8) u36 36)⟩,⟨⟨(R u21 Z1150 21),(R (R Z7459 u16 16) u80 80),(R u21 Z1150 21),(R u21 Z1150 21)⟩,(R u44 Z2235 44),Z3166,(R Z5307 u56 56)⟩⟩,⟨⟨⟨(R u71 (R Z348 u69 69) 71),(R (R Z5779 u36 36) u56 56),(R u71 (R Z348 u69 69) 71),(R u71 (R Z348 u69 69) 71)⟩,Z1470,(R u121 Z2519 121),Z3441⟩,⟨⟨(R Z669 u69 69),Z6460,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1628,(R u101 Z2729 101),Z3794⟩,⟨⟨Z1009,Z7003,Z1009,Z1009⟩,(R u37 Z1970 37),(R u121 Z2935 121),Z4963⟩,⟨⟨Z1230,(R (R Z7483 u16 16) u80 80),Z1230,Z1230⟩,(R u101 Z2311 101),Z3200,(R Z5408 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5487,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z7834,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,Z2359,Z3257⟩,⟨⟨(R u74 Z489 74),(R Z5870 u56 56),(R u74 Z489 74),(R u74 Z489 74)⟩,Z1513,(R u98 Z2584 98),Z3545⟩,⟨⟨(R Z721 u80 80),Z6776,(R Z721 u80 80),(R Z721 u80 80)⟩,(R u98 (R (R Z1760 u66 66) u97 97) 98),Z2802,Z3880⟩,⟨⟨(R u21 (R Z1065 u5 5) 21),(R (R Z7304 u16 16) u80 80),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,(R u121 Z2109 121),(R u57 (R u27 Z3012 27) 57),Z5108⟩⟩,⟨⟨⟨Z141,(R Z5594 u56 56),Z141,Z141⟩,(R u91 Z1382 91),Z2404,Z3292⟩,⟨⟨(R u91 Z541 91),(R (R Z6234 u16 16) u80 80),(R u91 Z541 91),(R u91 Z541 91)⟩,Z1539,Z2642,Z3616⟩,⟨⟨(R u82 Z911 82),(R Z6858 u104 104),(R u82 Z911 82),(R u82 Z911 82)⟩,(R u98 Z1848 98),Z2841,(R Z4756 u8 8)⟩,⟨⟨(R u82 Z1133 82),(R (R Z7435 u16 16) u80 80),(R u82 Z1133 82),(R u82 Z1133 82)⟩,Z2211,(R u57 Z3112 57),Z5172⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R Z5734 u56 56),(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,(R u91 Z1424 91),(R u44 Z2441 44),Z3319⟩,⟨⟨Z628,(R (R (R Z6320 u16 16) u80 80) u104 104),Z628,Z628⟩,(R u91 Z1584 91),Z2680,Z3694⟩,⟨⟨(R u91 Z967 91),(R (R Z6941 u16 16) u80 80),(R u91 Z967 91),(R u91 Z967 91)⟩,(R u101 (R (R Z1904 u69 69) u97 97) 101),Z2892,(R Z4884 u8 8)⟩,⟨⟨(R u71 Z1182 71),(R (R (R Z7464 u16 16) u80 80) u104 104),(R u71 Z1182 71),(R u71 Z1182 71)⟩,(R u44 (R Z2244 u36 36) 44),Z3174,Z5356⟩⟩,⟨⟨⟨(R u71 Z380 71),(R Z5792 u56 56),(R u71 Z380 71),(R u71 Z380 71)⟩,(R Z1494 u85 85),(R Z2537 u97 97),Z3449⟩,⟨⟨Z680,(R Z6620 u104 104),Z680,Z680⟩,Z1641,(R u101 Z2740 101),Z3811⟩,⟨⟨(R u82 Z1019 82),Z7008,(R u82 Z1019 82),(R u82 Z1019 82)⟩,(R u101 (R u71 Z1997 71) 101),(R u121 Z2941 121),(R Z5018 u36 36)⟩,⟨⟨Z1236,(R (R Z7487 u16 16) u80 80),Z1236,Z1236⟩,(R u101 Z2320 101),Z3204,Z5436⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5494,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u82 Z1344 82),Z7843,(R u82 Z1344 82),(R u82 Z1344 82)⟩,Z2368,Z3265⟩,⟨⟨(R u74 Z497 74),Z5955,(R u74 Z497 74),(R u74 Z497 74)⟩,Z1517,Z2594,Z3550⟩,⟨⟨(R (R Z749 u7 7) u16 16),(R (R Z6784 u16 16) u80 80),(R (R Z749 u7 7) u16 16),(R (R Z749 u7 7) u16 16)⟩,Z1765,Z2806,Z3890⟩,⟨⟨Z1095,(R Z7376 u104 104),Z1095,Z1095⟩,(R u74 Z2150 74),(R u121 (R u91 Z3038 91) 121),Z5125⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z5606,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,(R u91 Z1388 91),Z2415,Z3301⟩,⟨⟨(R u91 Z550 91),(R Z6264 u104 104),(R u91 Z550 91),(R u91 Z550 91)⟩,Z1546,Z2647,Z3645⟩,⟨⟨(R u82 Z918 82),Z6872,(R u82 Z918 82),(R u82 Z918 82)⟩,(R u37 Z1879 37),Z2850,(R Z4792 u8 8)⟩,⟨⟨Z1137,(R (R Z7440 u16 16) u80 80),Z1137,Z1137⟩,(R Z2220 u108 108),(R u121 Z3138 121),(R Z5179 u56 56)⟩⟩,⟨⟨⟨Z287,(R Z5748 u56 56),Z287,Z287⟩,(R u91 Z1428 91),Z2449,Z3359⟩,⟨⟨(R Z643 u5 5),(R (R Z6328 u16 16) u80 80),(R Z643 u5 5),(R Z643 u5 5)⟩,(R u91 Z1592 91),Z2695,Z3743⟩,⟨⟨(R u91 Z979 91),(R (R Z6945 u16 16) u80 80),(R u91 Z979 91),(R u91 Z979 91)⟩,(R u101 Z1939 101),Z2903,(R (R Z4898 u8 8) u56 56)⟩,⟨⟨(R u71 Z1194 71),(R (R Z7474 u16 16) u80 80),(R u71 Z1194 71),(R u71 Z1194 71)⟩,(R u37 Z2278 37),Z3188,Z5382⟩⟩,⟨⟨⟨(R (R Z405 u80 80) u104 104),Z5799,(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,Z1500,Z2568,Z3463⟩,⟨⟨(R (R Z693 u10 10) u16 16),Z6720,(R (R Z693 u10 10) u16 16),(R (R Z693 u10 10) u16 16)⟩,Z1650,(R (R Z2774 u38 38) u56 56),Z3817⟩,⟨⟨(R u82 Z1027 82),Z7025,(R u82 Z1027 82),(R u82 Z1027 82)⟩,(R (R (R Z2032 u36 36) u38 38) u56 56),(R u57 Z2951 57),Z5026⟩,⟨⟨Z1246,Z7657,Z1246,Z1246⟩,Z2332,Z3208,Z5456⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20914 ok20914)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s38349 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260721) (lf 57349) (lf 57349)) (node (lf 10805813401) (lf 9150296715071022415900) (lf 10805813401) (lf 10805813401)) (node (lf 4362592317) (lf 12013830180) (lf 4362592317) (lf 4362592317)) (node (lf 1099008067021611234) (lf 9445471644047699640352) (lf 1099008067021611234) (lf 1099008067021611234))) (node (node (lf 13490266249) (lf 3309933) (lf 13490266249) (lf 13490266249)) (node (lf 128105521160357) (lf 9298023791147809767454) (lf 128105521160357) (lf 128105521160357)) (node (lf 15906513101) (lf 8190993954647226564616) (lf 15906513101) (lf 15906513101)) (node (lf 2080942) (lf 120959567364166) (lf 2080942) (lf 2080942))) (node (node (lf 10268893319) (lf 13087604776) (lf 10268893319) (lf 10268893319)) (node (lf 93091568025198314593337380) (lf 116559775957036) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6510256153) (lf 9445426597056309575692) (lf 6510256153) (lf 6510256153)) (lf 16980598971)) (node (node (lf 85837127663781805736280076) (lf 1135033563021803622) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 68723570860085) (lf 16913072252) (lf 68723570860085) (lf 68723570860085)) (node (lf 122610245099679) (lf 7305757407988951777294) (lf 122610245099679) (lf 122610245099679)) (lf 141304358969537))) (node (node (node (lf 1597575) (lf 3277117) (lf 1597575) (lf 1597575)) (node (lf 29140078370853) (lf 94568469331996) (lf 29140078370853) (lf 29140078370853)) (node (lf 141300197728417) (lf 16577708126) (lf 141300197728417) (lf 141300197728417)) (node (lf 9076843046387410583718) (lf 9445624766435030515744) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 918828892453707908) (lf 3375485) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1417261) (lf 7822230227550390878248) (lf 1417261) (lf 1417261)) (node (lf 184724396580942) (lf 8191093033839028895752) (lf 184724396580942) (lf 184724396580942)) (node (lf 1859763) (lf 140752387571806) (lf 1859763) (lf 1859763))) (node (node (lf 101715631349897) (lf 13087703092) (lf 101715631349897) (lf 101715631349897)) (node (lf 1466519) (lf 1117002670428586030) (lf 1466519) (lf 1466519)) (node (lf 14698569883) (lf 103363488743436) (lf 14698569883) (lf 14698569883)) (lf 141304224768237)) (node (node (lf 1302559) (lf 7084261376612771282968) (lf 1302559) (lf 1302559)) (node (lf 95509714830349899919687708) (lf 126459138850916) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 70925010329681) (lf 8191291195521168441358) (lf 70925010329681) (lf 70925010329681)) (lf 3383707))) (node (node (node (lf 1105927) (lf 3178833) (lf 1105927) (lf 1105927)) (node (lf 125905424130181) (lf 9150449837458353291292) (lf 125905424130181) (lf 125905424130181)) (node (lf 12027736546106338197510) (lf 1153030368271532102) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 136904835899561) (lf 122056797306916) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 14027071631) (lf 878307490654584856) (lf 14027071631) (lf 14027071631)) (node (lf 103915460010125) (lf 116559507521576) (lf 103915460010125) (lf 103915460010125)) (node (lf 696403) (lf 8191246156226359771144) (lf 696403) (lf 696403)) (node (lf 16443547829) (lf 9445795924111591833670) (lf 16443547829) (lf 16443547829))) (node (node (lf 102814874558611) (lf 1116999922857476160) (lf 102814874558611) (lf 102814874558611)) (node (lf 8120639513) (lf 9298023806540972556346) (lf 8120639513) (lf 8120639513)) (node (lf 121510733455517) (lf 8560181039900245147660) (lf 121510733455517) (lf 121510733455517)) (lf 9445872513900345131228)) (node (node (lf 122606218076303) (lf 6862999526919656341528) (lf 122606218076303) (lf 122606218076303)) (node (lf 106115557073053) (lf 806222408020246540) (lf 106115557073053) (lf 106115557073053)) (node (lf 141302345490641) (lf 8707601877799440515098) (lf 141302345490641) (lf 141302345490641)) (lf 3260687))) (node (node (node (lf 13356032135) (lf 3211615) (lf 13356032135) (lf 13356032135)) (node (lf 15503515811) (lf 136349911810076) (lf 15503515811) (lf 15503515811)) (node (lf 114362699792520) (lf 5682227753418909384712) (lf 114362699792520) (lf 114362699792520)) (node (lf 1639370194860933164) (lf 108864268189756) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 14161240211) (lf 1026927927893983260) (lf 14161240211) (lf 14161240211)) (node (lf 4362461229) (lf 7084360466799689891884) (lf 4362461229) (lf 4362461229)) (node (lf 122609976631495) (lf 78074720927756) (lf 122609976631495) (lf 122609976631495)) (lf 141303956283625)) (node (node (lf 1946378253) (lf 1008923977362178134) (lf 1946378253) (lf 1946378253)) (node (lf 12819341499) (lf 139650862661696) (lf 12819341499) (lf 12819341499)) (node (lf 69825498701911) (lf 7305604285601620901902) (lf 69825498701911) (lf 69825498701911)) (lf 70927023841401)) (node (node (lf 53330676293663) (lf 8265105198911463276568) (lf 53330676293663) (lf 53330676293663)) (node (lf 4228341807) (lf 12013649934) (lf 4228341807) (lf 4228341807)) (node (lf 15504007331) (lf 9445624763136495632410) (lf 15504007331) (lf 15504007331)) (lf 3244321)))) (node (node (node (node (lf 548869) (lf 3391797) (lf 548869) (lf 548869)) (node (lf 12953329817) (lf 7822176177757792567324) (lf 12953329817) (lf 12953329817)) (node (lf 35738222010401) (lf 16577429564) (lf 35738222010401) (lf 35738222010401)) (node (lf 1099008067021611172) (lf 108862389141536) (lf 1099008067021611172) (lf 1099008067021611172))) (node (node (lf 122891) (lf 3359091) (lf 122891) (lf 122891)) (node (lf 1044936279962468516) (lf 123155906297886) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 15906480269) (lf 7305604282303086018568) (lf 15906480269) (lf 15906480269)) (node (lf 111830139851395718072385586) (lf 140750776959046) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10671546503) (lf 954870334929666092) (lf 10671546503) (lf 10671546503)) (node (lf 9002857885867424759972) (lf 123156845821996) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1549304248956256280) (lf 7674566187574735667212) (lf 1549304248956256280) (lf 1549304248956256280)) (lf 1144052860663316666)) (node (node (lf 103914386186381) (lf 17047249022) (lf 103914386186381) (lf 103914386186381)) (node (lf 35738221977645) (lf 123159530176596) (lf 35738221977645) (lf 35738221977645)) (node (lf 1008928926708973726) (lf 120955809267726) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 141304224555201))) (node (node (node (lf 873787397950718084) (lf 3375425) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88253503491431971867082756) (lf 7084360458003596869660) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1153027620231151776) (lf 16577790056) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 66527500754985) (lf 9445669802431304302624) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 9961593097067773902854) (lf 3359103) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 4094009357) (lf 102265856147496) (lf 4094009357) (lf 4094009357)) (node (lf 15101206733) (lf 8117414143935113560072) (lf 15101206733) (lf 15101206733)) (node (lf 8121131109) (lf 8117504250012521594950) (lf 8121131109) (lf 8121131109))) (node (node (lf 101165338640520) (lf 878307492936286266) (lf 101165338640520) (lf 101165338640520)) (node (lf 1368215) (lf 9150422829054728552500) (lf 1368215) (lf 1368215)) (node (lf 68725987057749) (lf 8560136003903971360780) (lf 68725987057749) (lf 68725987057749)) (lf 139105067180221)) (node (node (lf 52229017165839) (lf 86871619387416) (lf 52229017165839) (lf 52229017165839)) (node (lf 106115557187757) (lf 138555109113976) (lf 106115557187757) (lf 106115557187757)) (node (lf 8657838173) (lf 9445732842930482954254) (lf 8657838173) (lf 8657838173)) (lf 3260681))) (node (node (node (lf 4764803079) (lf 3293521) (lf 4764803079) (lf 4764803079)) (node (lf 6641602578041397330052) (lf 13423050780) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 118210990497927) (lf 990906275217506384) (lf 118210990497927) (lf 118210990497927)) (node (lf 1117020816129425576) (lf 7674737337554715590692) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 14027071625) (lf 1008913529116033048) (lf 14027071625) (lf 14027071625)) (node (lf 1062952877763625100) (lf 9150548923247225389096) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 7852499029) (lf 8117504215927661133832) (lf 7852499029) (lf 7852499029)) (node (lf 1040503) (lf 9445723872015111913552) (lf 1040503) (lf 1040503))) (node (node (lf 120409073901723) (lf 117661167542358) (lf 120409073901723) (lf 120409073901723)) (node (lf 16711622837) (lf 954873085050912832) (lf 16711622837) (lf 16711622837)) (node (lf 139103322218701) (lf 8191291194421656813580) (lf 139103322218701) (lf 139103322218701)) (lf 9335178535360133824700)) (node (node (lf 7010483411371519295630) (lf 900825488791437336) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 139100905971885) (lf 9396215820) (lf 139100905971885) (lf 139100905971885)) (node (lf 123709890896033) (lf 108861986488346) (lf 123709890896033) (lf 123709890896033)) (lf 3227925))) (node (node (node (lf 1188963496369373188) (lf 3342687) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 8486285992611741450374) (lf 9372080982320913285148) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 127557309112456) (lf 7305541231908302716936) (lf 127557309112456) (lf 127557309112456)) (node (lf 139104127590573) (lf 127555966140476) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 5704491033) (lf 878300893987373086) (lf 5704491033) (lf 5704491033)) (node (lf 167128854790184) (lf 7084387488397454164012) (lf 167128854790184) (lf 167128854790184)) (node (lf 1108007568553951430) (lf 8559928838321111941132) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 1153058410315284712)) (node (node (lf 51129237069837) (lf 1117010368419266646) (lf 51129237069837) (lf 51129237069837)) (node (lf 16845873339) (lf 1008923977697722454) (lf 16845873339) (lf 16845873339)) (node (lf 105785658228184424664186958) (lf 6051252710184853962766) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 70927023808577)) (node (node (lf 10625612834976808796184) (lf 125354526933016) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 8523341871) (lf 12013748250) (lf 8523341871) (lf 8523341871)) (node (lf 59930162520101) (lf 8707800036183045177370) (lf 59930162520101) (lf 59930162520101)) (lf 3195173)))) (node (node (node (node (lf 286739) (lf 3408183) (lf 286739) (lf 286739)) (node (lf 1335331) (lf 9297915703657241051164) (lf 1335331) (lf 1335331)) (node (lf 4362543137) (lf 13960110160) (lf 4362543137) (lf 4362543137)) (node (lf 13208400238713586335782) (lf 127554087092256) (lf 13208400238713586335782) (lf 13208400238713586335782))) (node (node (lf 1206988890263601156) (lf 3252619) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 11745468579) (lf 138549069316126) (lf 11745468579) (lf 11745468579)) (node (lf 5436465167) (lf 87970057289736) (lf 5436465167) (lf 5436465167)) (node (lf 2007251) (lf 129756331606096) (lf 2007251) (lf 2007251))) (node (node (lf 1253401) (lf 13087653934) (lf 1253401) (lf 1253401)) (node (lf 93696104730989123072213014) (lf 125355869110316) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 6376087579) (lf 9445453618654073847820) (lf 6376087579) (lf 6376087579)) (lf 70926889492541)) (node (node (lf 121506840682637) (lf 6346382606463792283672) (lf 121506840682637) (lf 121506840682637)) (node (lf 68723839311917) (lf 9150593984532266614870) (lf 68723839311917) (lf 68723839311917)) (node (lf 1843297) (lf 140747018862606) (lf 1843297) (lf 1843297)) (lf 9482770506747171569856))) (node (node (node (lf 2483101701) (lf 3547567) (lf 2483101701) (lf 2483101701)) (node (lf 99517145063587) (lf 7084387479601361141788) (lf 99517145063587) (lf 99517145063587)) (node (lf 581699) (lf 17181892736) (lf 581699) (lf 581699)) (node (lf 1621361843598295080) (lf 9445732852826087604256) (lf 1621361843598295080) (lf 1621361843598295080))) (node (node (lf 11745222791) (lf 3211649) (lf 11745222791) (lf 11745222791)) (node (lf 59926403915789) (lf 9150449844055423057960) (lf 59926403915789) (lf 59926403915789)) (node (lf 102157552558725185994768402) (lf 114358336749576) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16980582645) (lf 9445669823322025230406) (lf 16980582645) (lf 16980582645))) (node (node (lf 32437673631771) (lf 13087752250) (lf 32437673631771) (lf 32437673631771)) (node (lf 4362543157) (lf 105565196386356) (lf 4362543157) (lf 4362543157)) (node (lf 12839492374438441861204) (lf 120955675049996) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 141304224719037)) (node (node (lf 88521357615255) (lf 8264898033328603856920) (lf 88521357615255) (lf 88521357615255)) (node (lf 103916399665309) (lf 806222407751811080) (lf 103916399665309) (lf 103916399665309)) (node (lf 70925010313249) (lf 7674566195271317061658) (lf 70925010313249) (lf 70925010313249)) (lf 3195149))) (node (node (node (lf 9597689991) (lf 3211609) (lf 9597689991) (lf 9597689991)) (node (lf 8412526040113556504708) (lf 117658213859356) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 963880284776317062) (lf 1062963873282097232) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7315742819) (lf 9445624768634053771300) (lf 7315742819) (lf 7315742819))) (node (node (lf 114359947870344) (lf 13087473688) (lf 114359947870344) (lf 114359947870344)) (node (lf 11745419407) (lf 9298167911833444024360) (lf 11745419407) (lf 11745419407)) (node (lf 16376307922) (lf 9445669789237164769288) (lf 16376307922) (lf 16376307922)) (node (lf 2089207) (lf 9445795929609149972560) (lf 2089207) (lf 2089207))) (node (node (lf 981886983952629915) (lf 963886881576763476) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12416524441) (lf 1117002671636545600) (lf 12416524441) (lf 12416524441)) (node (lf 9298167940976811344076) (lf 8191345237617185357836) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 17249067259)) (node (node (lf 8191210140627843072142) (lf 963880281621315608) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 9298023808194401697964) (lf 1112503466565697548) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1013431976714698912) (lf 127553684439066) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3195163))) (node (node (node (lf 11342520455) (lf 3359079) (lf 11342520455) (lf 11342520455)) (node (lf 7046766629) (lf 7084324430306089467934) (lf 7046766629) (lf 7046766629)) (node (lf 647179) (lf 8707493781512778776584) (lf 647179) (lf 647179)) (node (lf 138554371768492) (lf 8117459208518689669180) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 10182981046451145162756) (lf 13087522846) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 483379) (lf 105564659515436) (lf 483379) (lf 483379)) (node (lf 9076798001593970114710) (lf 6936669403027247153164) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1153058410315186360)) (node (node (lf 6241394717) (lf 15033983072) (lf 6241394717) (lf 6241394717)) (node (lf 9224227824150620029082) (lf 1026943873765376096) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 105785658228184424395685918) (lf 6936714440123032567822) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 70926889394241)) (node (node (lf 10625756967207516225560) (lf 6346391615862070296604) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 17114341567) (lf 936847139119169562) (lf 17114341567) (lf 17114341567)) (node (lf 13134604255219359170596) (lf 8560289133987883630618) (lf 13134604255219359170596) (lf 13134604255219359170596)) (lf 3326245)))) (node (node (node (node (lf 1335429) (lf 3506491) (lf 1335429) (lf 1335429)) (node (lf 1368227) (lf 900814493943431196) (lf 1368227) (lf 1368227)) (node (lf 106115691421857) (lf 14764925020) (lf 106115691421857) (lf 106115691421857)) (node (lf 15638257831) (lf 8117459193125526880288) (lf 15638257831) (lf 15638257831))) (node (node (lf 11610988677) (lf 3449251) (lf 11610988677) (lf 11610988677)) (node (lf 11678351522) (lf 94569274638376) (lf 11678351522) (lf 11678351522)) (node (lf 1712209) (lf 90169080578056) (lf 1712209) (lf 1712209)) (node (lf 2056419) (lf 129757136912476) (lf 2056419) (lf 2056419))) (node (node (lf 204809) (lf 963877534721294388) (lf 204809) (lf 204809)) (node (lf 1515671) (lf 954873083842953262) (lf 1515671) (lf 1515671)) (node (lf 14832853147) (lf 7674584201973245181964) (lf 14832853147) (lf 14832853147)) (lf 114852675792889672658419772)) (node (node (lf 990879889489084556) (lf 7822122132363240767512) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 68723570810909) (lf 139653010145376) (lf 68723570810909) (lf 68723570810909)) (node (lf 53332690051105) (lf 8560181040999756775438) (lf 53332690051105) (lf 53332690051105)) (lf 3195139))) (node (node (node (lf 9463472261) (lf 3260743) (lf 9463472261) (lf 9463472261)) (node (lf 95119098552453) (lf 7822284264148849655836) (lf 95119098552453) (lf 95119098552453)) (node (lf 1859779) (lf 999907980940656710) (lf 1859779) (lf 1859779)) (node (lf 136904835915977) (lf 8707709969688055742500) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10805698701) (lf 878294296514854936) (lf 10805698701) (lf 10805698701)) (node (lf 15906218149) (lf 1026930677478359080) (lf 15906218149) (lf 15906218149)) (node (lf 14698569875) (lf 129751499767816) (lf 14698569875) (lf 14698569875)) (node (lf 16980549861) (lf 9445723866517553774662) (lf 16980549861) (lf 16980549861))) (node (node (lf 85232590957988797898440714) (lf 1008913531800387648) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 4362543129) (lf 13423247412) (lf 4362543129) (lf 4362543129)) (node (lf 12839492374438441811996) (lf 140746884644876) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 139104664527069)) (node (node (lf 88521357582479) (lf 7822194189957278826520) (lf 88521357582479) (lf 88521357582479)) (node (lf 139100906021021) (lf 12013600776) (lf 139100906021021) (lf 139100906021021)) (node (lf 70925010214945) (lf 7305649328194964455450) (lf 70925010214945) (lf 70925010214945)) (lf 3326221))) (node (node (node (lf 10134610055) (lf 3244381) (lf 10134610055) (lf 10134610055)) (node (lf 6912548903) (lf 9298167905236374257692) (lf 6912548903) (lf 6912548903)) (node (lf 114912455614601) (lf 1153035865829670992) (lf 114912455614601) (lf 114912455614601)) (node (lf 68726792478821) (lf 9445669804630327558180) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 679955) (lf 878300893853155356) (lf 679955) (lf 679955)) (node (lf 1433743) (lf 138549740404776) (lf 1433743) (lf 1433743)) (node (lf 6376054867) (lf 9445777875628221857800) (lf 6376054867) (lf 6376054867)) (node (lf 8121131113) (lf 9445777921807710224476) (lf 8121131113) (lf 8121131113))) (node (node (lf 2214830107) (lf 14228676692) (lf 2214830107) (lf 2214830107)) (node (lf 1531963) (lf 9371954901322555981888) (lf 1531963) (lf 1531963)) (node (lf 9298154428528259072156) (lf 8707908114877520871436) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 17114816735)) (node (node (lf 35736342749213) (lf 7896161310237346398232) (lf 35736342749213) (lf 35736342749213)) (node (lf 9298023808193998979228) (lf 1062926485121556492) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1153045214430625952) (lf 8117459189826991996954) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3440927))) (node (node (node (lf 13490004101) (lf 3441003) (lf 13490004101) (lf 13490004101)) (node (lf 89464347826474012186542088) (lf 9371720695450234617886) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 1794253) (lf 6936615357632695353352) (lf 1794253) (lf 1794253)) (node (lf 17114652847) (lf 9445624781828193304636) (lf 17114652847) (lf 17114652847))) (node (node (lf 2080563219) (lf 954870334661230632) (lf 2080563219) (lf 2080563219)) (node (lf 1466531) (lf 1026930677746794540) (lf 1466531) (lf 1466531)) (node (lf 8120967255) (lf 8117261023746805940236) (lf 8120967255) (lf 8120967255)) (lf 8389615675)) (node (node (lf 4093878285) (lf 15302418532) (lf 4093878285) (lf 4093878285)) (node (lf 35738222026781) (lf 1144037464077221984) (lf 35738222026781) (lf 35738222026781)) (node (lf 140202833862871) (lf 8117306060842591354894) (lf 140202833862871) (lf 140202833862871)) (lf 141304359002361)) (node (node (lf 10805829785) (lf 7822131141761518780444) (lf 10805829785) (lf 10805829785)) (node (lf 12819226783) (lf 12013797408) (lf 12819226783) (lf 12819226783)) (node (lf 134706081112293) (lf 7305649331493499338784) (lf 134706081112293) (lf 134706081112293)) (lf 3457327))))) (node (node (node (node (node (lf 90117) (lf 3309873) (lf 90117) (lf 90117)) (node (lf 106113677893785) (lf 9297870667660967264284) (lf 106113677893785) (lf 106113677893785)) (node (lf 4362592289) (lf 16577232932) (lf 4362592289) (lf 4362592289)) (node (lf 1062977070778040484) (lf 103364830920736) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 110512261243017) (lf 3342701) (lf 110512261243017) (lf 110512261243017)) (node (lf 128104447385737) (lf 13423067166) (lf 128104447385737) (lf 128104447385737)) (node (lf 14027432077) (lf 8707502788712033533960) (lf 14027432077) (lf 14027432077)) (node (lf 17047535790) (lf 122059079008326) (lf 17047535790) (lf 17047535790))) (node (node (lf 14429659287) (lf 878300894926897196) (lf 14429659287) (lf 14429659287)) (node (lf 103916265447589) (lf 9150539918246993887276) (lf 103916265447589) (lf 103916265447589)) (node (lf 8120868889) (lf 6936696424625011425292) (lf 8120868889) (lf 8120868889)) (lf 17114816731)) (node (node (lf 88521223397517) (lf 1144040762276560998) (lf 88521223397517) (lf 88521223397517)) (node (lf 33539064438813) (lf 17047289982) (lf 33539064438813) (lf 33539064438813)) (node (lf 140202699612319) (lf 8560136005003482988558) (lf 140202699612319) (lf 140202699612319)) (lf 141304358772929))) (node (node (node (lf 1335443) (lf 3309885) (lf 1335443) (lf 1335443)) (node (lf 55528357437477) (lf 900815593455075356) (lf 55528357437477) (lf 55528357437477)) (node (lf 141300197695649) (lf 15570108467) (lf 141300197695649) (lf 141300197695649)) (node (lf 1908841) (lf 8117504229121800667168) (lf 1908841) (lf 1908841))) (node (node (lf 1171471) (lf 3391869) (lf 1171471) (lf 1171471)) (node (lf 4094009381) (lf 8264952085320225423400) (lf 4094009381) (lf 4094009381)) (node (lf 184724396580942) (lf 8707601867903835865096) (lf 184724396580942) (lf 184724396580942)) (node (lf 1728691) (lf 129757942218856) (lf 1728691) (lf 1728691))) (node (node (lf 828750302635278472) (lf 1116999922052169780) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1564839) (lf 7084387492795500675124) (lf 1564839) (lf 1564839)) (node (lf 16846119067) (lf 7305757406889440149516) (lf 16846119067) (lf 16846119067)) (lf 141304224768221)) (node (node (lf 18144022454287) (lf 900806797093486616) (lf 18144022454287) (lf 18144022454287)) (node (lf 95509714830349899919622172) (lf 136354743648356) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 53332689952801) (lf 8560226076996030562318) (lf 53332689952801) (lf 53332689952801)) (lf 3178761))) (node (node (node (lf 1006706695) (lf 3211601) (lf 1006706695) (lf 1006706695)) (node (lf 125906229502117) (lf 9298023790048298139676) (lf 125906229502117) (lf 125906229502117)) (node (lf 12027736550504384708614) (lf 1153057307581481030) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 128108474212521) (lf 127554355527716) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 10805682313) (lf 109964250251288) (lf 10805682313) (lf 10805682313)) (node (lf 130304812884133) (lf 9150539916047970631720) (lf 130304812884133) (lf 130304812884133)) (node (lf 6241820755) (lf 8560181037701221892104) (lf 6241820755) (lf 6241820755)) (node (lf 16443416757) (lf 8191345275000580702288) (lf 16443416757) (lf 16443416757))) (node (node (lf 120407060603027) (lf 1135014321366990912) (lf 120407060603027) (lf 120407060603027)) (node (lf 12953526453) (lf 13423296570) (lf 12953526453) (lf 12953526453)) (node (lf 139103053766813) (lf 8707754992490189996044) (lf 139103053766813) (lf 139103053766813)) (lf 9445872513900345131196)) (node (node (lf 122608365592731) (lf 7084360455804573614104) (lf 122608365592731) (lf 122608365592731)) (node (lf 139101174472877) (lf 806229005090111500) (lf 139101174472877) (lf 139101174472877)) (node (lf 123710025113761) (lf 103364428267546) (lf 123710025113761) (lf 123710025113761)) (lf 3293455))) (node (node (node (lf 7305658333200028598407) (lf 3244383) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11745419399) (lf 138548935098396) (lf 11745419399) (lf 11745419399)) (node (lf 1044949476249747592) (lf 6051162634893771505672) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1639378441399517228) (lf 114361826410556) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 945853788618670227) (lf 13087506460) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 4362461225) (lf 8264952087519248678956) (lf 4362461225) (lf 4362461225)) (node (lf 122609976631447) (lf 7305550241306580729868) (lf 122609976631447) (lf 122609976631447)) (lf 141303956283577)) (node (node (lf 4093878299) (lf 1026938375871692886) (lf 4093878299) (lf 4093878299)) (node (lf 105016045559963) (lf 1008922878186094676) (lf 105016045559963) (lf 105016045559963)) (node (lf 53332690001951) (lf 7674539167076483022862) (lf 53332690001951) (lf 53332690001951)) (lf 70927023841377)) (node (node (lf 35736342732825) (lf 9150548914451132366872) (lf 35736342732825) (lf 35736342732825)) (node (lf 4228341791) (lf 9530433550) (lf 4228341791) (lf 4228341791)) (node (lf 1035953273856082082) (lf 8117504225823265783834) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3277089)))) (node (node (node (node (lf 155655) (lf 3424565) (lf 155655) (lf 155655)) (node (lf 15100813465) (lf 8264898035527627112476) (lf 15100813465) (lf 15100813465)) (node (lf 4362575905) (lf 13289021510) (lf 4362575905) (lf 4362575905)) (node (lf 1892455) (lf 114359947362336) (lf 1892455) (lf 1892455))) (node (node (lf 221195) (lf 3391859) (lf 221195) (lf 221195)) (node (lf 1044928033423917192) (lf 125354929586206) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1062970472298815628) (lf 8191047997842755108872) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 2023669) (lf 120960238452816) (lf 2023669) (lf 2023669))) (node (node (lf 14429708439) (lf 1026927928967725100) (lf 14429708439) (lf 14429708439)) (node (lf 1098981675520925874) (lf 9150593961442522431532) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 1794139) (lf 8117288045344570212364) (lf 1794139) (lf 1794139)) (lf 2072701)) (node (node (lf 121506572230797) (lf 1144050657881211000) (lf 121506572230797) (lf 121506572230797)) (node (lf 35738221977629) (lf 9150593983432754987092) (lf 35738221977629) (lf 35738221977629)) (node (lf 1144037465621479582) (lf 122055320911886) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 141303956119745))) (node (node (node (lf 1089541) (lf 3440961) (lf 1089541) (lf 1089541)) (node (lf 88255274414894044227608610) (lf 900818891990007836) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1153027620231119008) (lf 15839158380) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 66527500738601) (lf 8191345248612301635616) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 9961593105863866925062) (lf 3383707) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 7315365933) (lf 9297996775047603634216) (lf 7315365933) (lf 7315365933)) (node (lf 15101206729) (lf 8560136001704948105224) (lf 15101206729) (lf 15101206729)) (node (lf 8121131061) (lf 8191291226307494019142) (lf 8121131061) (lf 8121131061))) (node (node (lf 828750302635278472) (lf 954870335869190202) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 2023575) (lf 9297996781644673400884) (lf 2023575) (lf 2023575)) (node (lf 53332555767837) (lf 8707709956493916209164) (lf 53332555767837) (lf 53332555767837)) (lf 139105067049149)) (node (node (lf 52228882915343) (lf 9297870665461944008728) (lf 52228882915343) (lf 52228882915343)) (node (lf 106115557187741) (lf 139654620758136) (lf 106115557187741) (lf 106115557187741)) (node (lf 6510321697) (lf 8707908115977032499214) (lf 6510321697) (lf 6510321697)) (lf 3293449))) (node (node (node (lf 1543626759) (lf 3342673) (lf 1543626759) (lf 1543626759)) (node (lf 8412526040113757855906) (lf 1135017067730141212) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 127007083520135) (lf 999913478498795600) (lf 127007083520135) (lf 127007083520135)) (node (lf 1049465172316979368) (lf 8117459195324550135844) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 87970460827784) (lf 1026927927625547800) (lf 87970460827784) (lf 87970460827784)) (node (lf 1433647) (lf 8412724196293774934056) (lf 1433647) (lf 1433647)) (node (lf 134155184283858) (lf 8191291192222633558024) (lf 134155184283858) (lf 134155184283858)) (node (lf 974951) (lf 8560289163674697580624) (lf 974951) (lf 974951))) (node (node (lf 120409073868947) (lf 123158725681248) (lf 120409073868947) (lf 120409073868947)) (node (lf 12953526441) (lf 1008916280579457088) (lf 12953526441) (lf 12953526441)) (node (lf 139103322218653) (lf 8560226075896518934540) (lf 139103322218653) (lf 139103322218653)) (lf 9445872510601273245884)) (node (node (lf 8191075032088930599054) (lf 7822284261949826400280) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 139100905971869) (lf 16577036300) (lf 139100905971869) (lf 139100905971869)) (node (lf 141302345474209) (lf 114359544709146) (lf 141302345474209) (lf 141302345474209)) (lf 3277077))) (node (node (node (lf 1188972292462395396) (lf 3514795) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1384489) (lf 6346436652957855711262) (lf 1384489) (lf 1384489)) (node (lf 647235) (lf 7674476113383164837896) (lf 647235) (lf 647235)) (node (lf 130307497500845) (lf 129754989428796) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 5704687641) (lf 878307491057238046) (lf 5704687641) (lf 5704687641)) (node (lf 167130062766124) (lf 102266124582956) (lf 167130062766124) (lf 167130062766124)) (node (lf 1108007568553951382) (lf 8707502790911056789516) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 9445854497302812360888)) (node (node (lf 51131384569883) (lf 1026943873429831776) (lf 51131384569883) (lf 51131384569883)) (node (lf 138001394393243) (lf 1026938376207237206) (lf 138001394393243) (lf 138001394393243)) (node (lf 105784551419033653416149022) (lf 87970459942926) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 70927023611969)) (node (node (lf 10625756950164884652056) (lf 136349643374616) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 12953575611) (lf 16577151002) (lf 12953575611) (lf 12953575611)) (node (lf 64328745951333) (lf 9445669799132769419290) (lf 64328745951333) (lf 64328745951333)) (lf 3227941)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424567) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11208532131) (lf 6641602571436743295004) (lf 11208532131) (lf 11208532131)) (node (lf 8657575993) (lf 16577593424) (lf 8657575993) (lf 8657575993)) (node (lf 15638257891) (lf 129753110380576) (lf 15638257891) (lf 15638257891))) (node (node (lf 1206988891270258698) (lf 3375481) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 12550791341) (lf 900814494748737576) (lf 12550791341) (lf 12550791341)) (node (lf 6375989319) (lf 7305631303900850290696) (lf 6375989319) (lf 6375989319)) (node (lf 2007219) (lf 140751448047696) (lf 2007219) (lf 2007219))) (node (node (lf 1677910025) (lf 878304193998700596) (lf 1677910025) (lf 1677910025)) (node (lf 1515699) (lf 136350985551916) (lf 1515699) (lf 1515699)) (node (lf 14967087323) (lf 6936714439023520940044) (lf 14967087323) (lf 14967087323)) (lf 70926889361469)) (node (node (lf 121508719763613) (lf 6641530511643681980440) (lf 121508719763613) (lf 121508719763613)) (node (lf 68723839311901) (lf 125359358771296) (lf 68723839311901) (lf 68723839311901)) (node (lf 6510338141) (lf 7674737325460087685134) (lf 6510338141) (lf 6510338141)) (lf 1157564759124213952))) (node (node (node (lf 106501) (lf 3162439) (lf 106501) (lf 106501)) (node (lf 125905424130211) (lf 102265050841116) (lf 125905424130211) (lf 125905424130211)) (node (lf 680003) (lf 936857586157355078) (lf 680003) (lf 680003)) (node (lf 136904835916005) (lf 103365099356196) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 11745353871) (lf 3277185) (lf 11745353871) (lf 11745353871)) (node (lf 59927477723149) (lf 9371810772940340330536) (lf 59927477723149) (lf 59927477723149)) (node (lf 14430150867) (lf 120955406614536) (lf 14430150867) (lf 14430150867)) (node (lf 16712114405) (lf 8191345269503022563398) (lf 16712114405) (lf 16712114405))) (node (node (lf 85231410240267290920763402) (lf 1144021520219095098) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 3825639465) (lf 9298023803242437673012) (lf 3825639465) (lf 3825639465)) (node (lf 12839366271999406669852) (lf 122055186694156) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 141304224653533)) (node (node (lf 88521357615247) (lf 8412471985918548705304) (lf 88521357615247) (lf 88521357615247)) (node (lf 139100906021045) (lf 806229004821676040) (lf 139100906021045) (lf 139100906021045)) (node (lf 8657838161) (lf 8117288053041151606810) (lf 8657838161) (lf 8657838161)) (lf 3244301))) (node (node (node (lf 10134560903) (lf 3227993) (lf 10134560903) (lf 10134560903)) (node (lf 8412526040113757855876) (lf 8412724189696705167388) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1035937878814244998) (lf 1062963869255565392) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 8255283307) (lf 8117504231320823922724) (lf 8255283307) (lf 8255283307))) (node (node (lf 114359947853960) (lf 1116999920173121560) (lf 114359947853960) (lf 114359947853960)) (node (lf 1433767) (lf 125355600674856) (lf 1433767) (lf 1433767)) (node (lf 134155184283858) (lf 8560280116893024223240) (lf 134155184283858) (lf 134155184283858)) (node (lf 2023655) (lf 8560289170271767347292) (lf 2023655) (lf 2023655))) (node (node (lf 981886983818403986) (lf 1008922877850550356) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 16711622825) (lf 123158187999296) (lf 16711622825) (lf 16711622825)) (node (lf 8265136760400524181660) (lf 8560280119092047478796) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 141304358985951)) (node (node (lf 8191210140077751713934) (lf 1008916277895102488) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 9298023808194401697948) (lf 999897532962947084) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1153045214564941984) (lf 129752707727386) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3244315))) (node (node (node (lf 13490004103) (lf 3506535) (lf 13490004103) (lf 13490004103)) (node (lf 57728185999397) (lf 7895981169550786134046) (lf 57728185999397) (lf 57728185999397)) (node (lf 876635) (lf 5682236760618164142088) (lf 876635) (lf 876635)) (node (lf 130307430383788) (lf 8191246184813662093372) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 10182981059645553180690) (lf 878296496611885096) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 417811) (lf 9298023798844391161900) (lf 417811) (lf 417811)) (node (lf 6510272597) (lf 84671790792716) (lf 6510272597) (lf 6510272597)) (lf 2056315)) (node (node (lf 33537319477261) (lf 1117015865977405536) (lf 33537319477261) (lf 33537319477261)) (node (lf 1548349) (lf 15034024032) (lf 1548349) (lf 1548349)) (node (lf 123710025195735) (lf 90169483231246) (lf 123710025195735) (lf 123710025195735)) (lf 70926620958785)) (node (node (lf 10625756967207516209176) (lf 6641539521041959993372) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 12819325103) (lf 999897533902471194) (lf 12819325103) (lf 12819325103)) (node (lf 130307766132963) (lf 8707908122574102265882) (lf 130307766132963) (lf 130307766132963)) (lf 3457321)))) (node (node (node (node (lf 1597573) (lf 3522875) (lf 1597573) (lf 1597573)) (node (lf 1859747) (lf 7822194192156302082076) (lf 1859747) (lf 1859747)) (node (lf 141300197744801) (lf 14898937907) (lf 141300197744801) (lf 141300197744801)) (node (lf 15504007367) (lf 8191246169420499304480) (lf 15504007367) (lf 15504007367))) (node (node (lf 11611119757) (lf 3473785) (lf 11611119757) (lf 11611119757)) (node (lf 12483674284) (lf 8264925063722461151272) (lf 12483674284) (lf 12483674284)) (node (lf 184724396580942) (lf 7305649318299359805448) (lf 184724396580942) (lf 184724396580942)) (node (lf 2056403) (lf 140752253354076) (lf 2056403) (lf 2056403))) (node (node (lf 2214797321) (lf 1008913530995081268) (lf 2214797321) (lf 2214797321)) (node (lf 2023609) (lf 963880283097710638) (lf 2023609) (lf 2023609)) (node (lf 14967070931) (lf 8191093036038052151308) (lf 14967070931) (lf 14967070931)) (lf 114852675792889672658288700)) (node (node (lf 990895282853224602) (lf 8264843990133075312664) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 68723570745373) (lf 9298276029010826690656) (lf 68723570745373) (lf 68723570745373)) (node (lf 6510338129) (lf 8707754993589701623822) (lf 6510338129) (lf 6510338129)) (lf 3227907))) (node (node (node (lf 11074084997) (lf 3342663) (lf 11074084997) (lf 11074084997)) (node (lf 125905692598437) (lf 7896071240443822080028) (lf 125905692598437) (lf 125905692598437)) (node (lf 1630279) (lf 1112511167039520838) (lf 1630279) (lf 1630279)) (node (lf 136904835915945) (lf 108862657576996) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 14026924173) (lf 878296495538143256) (lf 14026924173) (lf 14026924173)) (node (lf 12684992653) (lf 13423149096) (lf 12684992653) (lf 12684992653)) (node (lf 8043744303020015894674) (lf 140746616209416) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16980549845) (lf 8560289158177139441734) (lf 16980549845) (lf 16980549845))) (node (node (lf 85232590957989897410068490) (lf 1035935129564659776) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 8120705081) (lf 123157382692916) (lf 8120705081) (lf 8120705081)) (node (lf 139103322218715) (lf 7674737324360576057356) (lf 139103322218715) (lf 139103322218715)) (lf 139104664527037)) (node (node (lf 122606352326807) (lf 8264916047727113371672) (lf 122606352326807) (lf 122606352326807)) (node (lf 106115557138605) (lf 9127780360) (lf 106115557138605) (lf 106115557138605)) (node (lf 123710025212113) (lf 7674584209669826576410) (lf 123710025212113) (lf 123710025212113)) (lf 3162383))) (node (node (node (lf 11208351879) (lf 3277149) (lf 11208351879) (lf 11208351879)) (node (lf 11745435815) (lf 9371954881531346681884) (lf 11745435815) (lf 11745435815)) (node (lf 128106595147913) (lf 1153035862407045200) (lf 128106595147913) (lf 128106595147913)) (node (lf 59930565189677) (lf 8191345250811324891172) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 1812127763) (lf 878307490923020316) (lf 1812127763) (lf 1812127763)) (node (lf 11745419407) (lf 9298275998224501112872) (lf 11745419407) (lf 11745419407)) (node (lf 5839151175) (lf 5682236762817187397644) (lf 5839151175) (lf 5839151175)) (node (lf 8658034793) (lf 8707908159957497610334) (lf 8658034793) (lf 8658034793))) (node (node (lf 18143888236557) (lf 1117009268907638868) (lf 18143888236557) (lf 18143888236557)) (node (lf 11585104751533025091634) (lf 125357211287616) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 9298167940976408625308) (lf 6051225688587089690638) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 17114587327)) (node (node (lf 53328528793629) (lf 8265096191712208519192) (lf 53328528793629) (lf 53328528793629)) (node (lf 4362592315) (lf 1062926485860220940) (lf 4362592315) (lf 4362592315)) (node (lf 6913040483) (lf 8191246166121964421146) (lf 6913040483) (lf 6913040483)) (lf 3490079))) (node (node (node (lf 92919001325701) (lf 3178861) (lf 92919001325701) (lf 92919001325701)) (node (lf 92919941079177) (lf 98966650126366) (lf 92919941079177) (lf 92919941079177)) (node (lf 1794243) (lf 78074452492296) (lf 1794243) (lf 1794243)) (node (lf 2080998) (lf 8560280145480326545468) (lf 2080998) (lf 2080998))) (node (node (lf 5838725143) (lf 963877533915988008) (lf 5838725143) (lf 5838725143)) (node (lf 1466515) (lf 13423181868) (lf 1466515) (lf 1466515)) (node (lf 6510272537) (lf 8191048000041778364428) (lf 6510272537) (lf 6510272537)) (lf 8523833403)) (node (node (lf 6241361933) (lf 1117018065000661092) (lf 6241361933) (lf 6241361933)) (node (lf 68723839311931) (lf 15302459492) (lf 68723839311931) (lf 68723839311931)) (node (lf 123710025162911) (lf 8191093037137563779086) (lf 123710025162911) (lf 123710025162911)) (lf 141304359002337)) (node (node (lf 106113677910169) (lf 7895918118056491204636) (lf 106113677910169) (lf 106113677910169)) (node (lf 17114325167) (lf 10738393120) (lf 17114325167) (lf 17114325167)) (node (lf 130307766132901) (lf 7674584212968361459744) (lf 130307766132901) (lf 130307766132901)) (lf 3178801))))) (node (node (node (node (node (lf 155653) (lf 3326257) (lf 155653) (lf 155653)) (node (lf 12953329821) (lf 6346436651858344083484) (lf 12953329821) (lf 12953329821)) (node (lf 8657575999) (lf 12617932860) (lf 8657575999) (lf 8657575999)) (node (lf 1099005867797004452) (lf 7305757417884556427296) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 7379454317793297612932) (lf 3285391) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 128105521160329) (lf 8265096195010743402526) (lf 128105521160329) (lf 128105521160329)) (node (lf 15906611405) (lf 6936669400828223897608) (lf 15906611405) (lf 15906611405)) (node (lf 17047535790) (lf 127556637229126) (lf 17047535790) (lf 17047535790))) (node (node (lf 10671546515) (lf 878304193461829676) (lf 10671546515) (lf 10671546515)) (node (lf 134702591025317) (lf 8265105209906579554348) (lf 134702591025317) (lf 134702591025317)) (node (lf 8120967193) (lf 87970325725196) (lf 8120967193) (lf 8120967193)) (lf 17114816699)) (node (node (lf 103914654638235) (lf 16644595832) (lf 103914654638235) (lf 103914654638235)) (node (lf 68723570860077) (lf 8265105231896812109908) (lf 68723570860077) (lf 68723570860077)) (node (lf 140202699579551) (lf 108861181181966) (lf 140202699579551) (lf 140202699579551)) (lf 141304224751841))) (node (node (node (lf 1597587) (lf 3326269) (lf 1597587) (lf 1597587)) (node (lf 55528894308389) (lf 95667980976156) (lf 55528894308389) (lf 55528894308389)) (node (lf 869299194305118368) (lf 15570722920) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 66527500755045) (lf 8191291205416773091360) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 43433863667727) (lf 3416479) (lf 43433863667727) (lf 43433863667727)) (node (lf 3020201997) (lf 98967321215016) (lf 3020201997) (lf 3020201997)) (node (lf 22549364817) (lf 103363220307976) (lf 22549364817) (lf 22549364817)) (node (lf 9224480056518695862450) (lf 140753058660456) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 87971199107208) (lf 1135014320561684532) (lf 87971199107208) (lf 87971199107208)) (node (lf 1564823) (lf 8264979113515059462196) (lf 1564823) (lf 1564823)) (node (lf 9224371956933029675162) (lf 8117414146134136815628) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 141304224768189)) (node (node (lf 52229017165851) (lf 7822131139562495524888) (lf 52229017165851) (lf 52229017165851)) (node (lf 95509714830349899516968988) (lf 138553766936676) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 70925010329633) (lf 8707800029585975410702) (lf 70925010329633) (lf 70925010329633)) (lf 3211529))) (node (node (node (lf 1543577607) (lf 3244369) (lf 1543577607) (lf 1543577607)) (node (lf 125905692565637) (lf 954873082634993692) (lf 125905692565637) (lf 125905692565637)) (node (lf 98531217821735768159698950) (lf 990906273405468723) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136904835670185) (lf 129753378816036) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 14026907785) (lf 954870333587488792) (lf 14026907785) (lf 14026907785)) (node (lf 130303739076749) (lf 9298113868637915480104) (lf 130303739076749) (lf 130303739076749)) (node (lf 7852499029) (lf 8707754990291166740488) (lf 7852499029) (lf 7852499029)) (node (lf 9298276040562678857908) (lf 8560280156475442823248) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 120409073885339) (lf 1144021520621748288) (lf 120409073885339) (lf 120409073885339)) (node (lf 12416622761) (lf 8265096210403906191418) (lf 12416622761) (lf 12416622761)) (node (lf 139103322218709) (lf 9445624755439914237964) (lf 139103322218709) (lf 139103322218709)) (lf 9445872513900345000124)) (node (node (lf 122606218043535) (lf 900818891721572376) (lf 122606218043535) (lf 122606218043535)) (node (lf 139101174472861) (lf 9395658764) (lf 139101174472861) (lf 139101174472861)) (node (lf 141302345490593) (lf 7305757414586021543962) (lf 141302345490593) (lf 141302345490593)) (lf 3326223))) (node (node (node (lf 1122313) (lf 3277151) (lf 1122313) (lf 1122313)) (node (lf 15503581351) (lf 9298275991627431346204) (lf 15503581351) (lf 15503581351)) (node (lf 127556839325832) (lf 6936606350433440595976) (lf 127556839325832) (lf 127556839325832)) (node (lf 1639378441399468076) (lf 120958896275516) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 5704458259) (lf 1116999920441557020) (lf 5704458259) (lf 5704458259)) (node (lf 4362444841) (lf 98967589650476) (lf 4362444841) (lf 4362444841)) (node (lf 118211661586583) (lf 7674485122781442850828) (lf 118211661586583) (lf 118211661586583)) (lf 136905641238713)) (node (node (lf 6241361947) (lf 1035945575126450262) (lf 6241361947) (lf 6241361947)) (node (lf 138001528627387) (lf 14228717652) (lf 138001528627387) (lf 138001528627387)) (node (lf 69825498701855) (lf 8559982882616152113166) (lf 69825498701855) (lf 69825498701855)) (lf 70927023841345)) (node (node (lf 53330676293661) (lf 123155503644696) (lf 53330676293661) (lf 53330676293661)) (node (lf 8523341883) (lf 16577052686) (lf 8523341883) (lf 8523341883)) (node (lf 1876069) (lf 8191291202118238208026) (lf 1876069) (lf 1876069)) (lf 3293473)))) (node (node (node (node (lf 286727) (lf 3522869) (lf 286727) (lf 286727)) (node (lf 15101075617) (lf 8412471988117571960860) (lf 15101075617) (lf 15101075617)) (node (lf 8657575997) (lf 13288529990) (lf 8657575997) (lf 8657575997)) (node (lf 57731273482311) (lf 120957017227296) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 1155085) (lf 3424627) (lf 1155085) (lf 1155085)) (node (lf 1044936279962468488) (lf 126454441230366) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 5436465223) (lf 8559982879317617229832) (lf 5436465223) (lf 5436465223)) (node (lf 2056437) (lf 122059750096976) (lf 2056437) (lf 2056437))) (node (node (lf 14429642887) (lf 11543273516) (lf 14429642887) (lf 14429642887)) (node (lf 1098979476296319140) (lf 9298167914032467279916) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 6376104027) (lf 8191075021639542636556) (lf 6376104027) (lf 6376104027)) (lf 68727732019293)) (node (node (lf 121508719730843) (lf 5829873772398985314328) (lf 121508719730843) (lf 121508719730843)) (node (lf 68723839311925) (lf 9371954912317672259668) (lf 68723839311925) (lf 68723839311925)) (node (lf 1144037465621446814) (lf 127552879132686) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 1157564759124410592))) (node (node (node (lf 872488965) (lf 3473729) (lf 872488965) (lf 872488965)) (node (lf 88255274378863047984037892) (lf 98966515908636) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1153027620096901280) (lf 16577822828) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 1621353597059760168) (lf 8560280130087163756576) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 9961593105864873598986) (lf 3441023) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 7315234829) (lf 900825489865179176) (lf 7315234829) (lf 7315234829)) (node (lf 123159329734856) (lf 8707709954294892953608) (lf 123159329734856) (lf 123159329734856)) (node (lf 8389566517) (lf 8560226107782356140102) (lf 8389566517) (lf 8389566517))) (node (node (lf 101165808427144) (lf 1008913531397734458) (lf 101165808427144) (lf 101165808427144)) (node (lf 9076653869361316282518) (lf 7822284277342989189172) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 68725987057693) (lf 108861046964236) (lf 68725987057693) (lf 68725987057693)) (lf 141304224719085)) (node (node (lf 86441664369572614550798358) (lf 6346436649659320827928) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 139101174472891) (lf 139654889193596) (lf 139101174472891) (lf 139101174472891)) (node (lf 70925010313297) (lf 87971265249306) (lf 70925010313297) (lf 70925010313297)) (lf 3326217))) (node (node (node (lf 2617368583) (lf 3195219) (lf 2617368583) (lf 2617368583)) (node (lf 8412490009117514285188) (lf 8265096193911231774748) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 127008023044231) (lf 1112511167710609488) (lf 127008023044231) (lf 127008023044231)) (node (lf 1117020816129196200) (lf 8191246171619522560036) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 114358739894408) (lf 1035935126880305176) (lf 114358739894408) (lf 114358739894408)) (node (lf 3154436111) (lf 123156577386536) (lf 3154436111) (lf 3154436111)) (node (lf 14765695186) (lf 8560226073697495678984) (lf 14765695186) (lf 14765695186)) (node (lf 974935) (lf 8707863116264642429008) (lf 974935) (lf 974935))) (node (node (lf 837756402579759250) (lf 1638595) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12953526425) (lf 1026930679088971840) (lf 12953526425) (lf 12953526425)) (node (lf 139103053717709) (lf 8707800028486463782924) (lf 139103053717709) (lf 139103053717709)) (lf 2089087)) (node (node (lf 8191210140627843104918) (lf 8265006119719660945432) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 139100905906333) (lf 936847138179645452) (lf 139100905906333) (lf 139100905906333)) (node (lf 141302345375905) (lf 120956614574106) (lf 141302345375905) (lf 141302345375905)) (lf 3326229))) (node (node (node (lf 1188972293469052932) (lf 3391845) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 2751782921) (lf 7084306415907579953182) (lf 2751782921) (lf 2751782921)) (node (lf 745551) (lf 8190984947447971807240) (lf 745551) (lf 745551)) (node (lf 139104127393965) (lf 140750105870396) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 5704687645) (lf 954870333990141982) (lf 5704687645) (lf 5704687645)) (node (lf 167130062749736) (lf 9297996777246626889772) (lf 167130062749736) (lf 167130062749736)) (node (lf 1108003719927611542) (lf 5903651734897633214476) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 1153058410315284664)) (node (node (lf 2214830093) (lf 1035951072684589152) (lf 2214830093) (lf 2214830093)) (node (lf 138001528610971) (lf 14362935382) (lf 138001528610971) (lf 138001528610971)) (node (lf 105785658228184424664186910) (lf 7305631307199385174030) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (lf 70926889590881)) (node (node (lf 87046201075363972919820312) (lf 138548666662936) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 12953575599) (lf 891811142845382682) (lf 12953575599) (lf 12953575599)) (node (lf 59930430971941) (lf 8191345245313766752282) (lf 59930430971941) (lf 59930430971941)) (lf 3260709)))) (node (node (node (node (lf 1106053) (lf 3522871) (lf 1106053) (lf 1106053)) (node (lf 1351843) (lf 6862963500321660567580) (lf 1351843) (lf 1351843)) (node (lf 8657575969) (lf 14764703795) (lf 8657575969) (lf 8657575969)) (node (lf 128108608643271) (lf 140748226822176) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 9887652997285959254020) (lf 3408249) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 12550774947) (lf 8264916056523206393896) (lf 12550774947) (lf 12550774947)) (node (lf 5302181903) (lf 8191075019440519381000) (lf 5302181903) (lf 5302181903)) (node (lf 2056439) (lf 122060555403356) (lf 2056439) (lf 2056439))) (node (node (lf 2214797321) (lf 878307492533633076) (lf 2214797321) (lf 2214797321)) (node (lf 1564857) (lf 138550008840236) (lf 1564857) (lf 1564857)) (node (lf 14832853203) (lf 90169349013516) (lf 14832853203) (lf 14832853203)) (lf 68726792364093)) (node (node (lf 121508719730829) (lf 7084252369413516525592) (lf 121508719730829) (lf 121508719730829)) (node (lf 33538661785629) (lf 136354475212896) (lf 33538661785629) (lf 33538661785629)) (node (lf 53332690051153) (lf 8117459183229922230286) (lf 53332690051153) (lf 53332690051153)) (lf 1157564758855778496))) (node (node (node (lf 2483134469) (lf 3211591) (lf 2483134469) (lf 2483134469)) (node (lf 125906229436579) (lf 9297996768450533867548) (lf 125906229436579) (lf 125906229436579)) (node (lf 1630403) (lf 1112503470458011718) (lf 1630403) (lf 1630403)) (node (lf 128108608659657) (lf 7305757420083579682852) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 95668115988614) (lf 3309953) (lf 95668115988614) (lf 95668115988614)) (node (lf 12684992677) (lf 963880282695057448) (lf 12684992677) (lf 12684992677)) (node (lf 14698602707) (lf 122054918258696) (lf 14698602707) (lf 14698602707)) (node (lf 16712114389) (lf 8560280150977884684358) (lf 16712114389) (lf 16712114389))) (node (node (lf 85232590831888008332066826) (lf 954870336271843392) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 8120639541) (lf 954873084245606452) (lf 8120639541) (lf 8120639541)) (node (lf 12839492374438441861148) (lf 127552744914956) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 141304224653501)) (node (node (lf 105014166282395) (lf 7084324427007554584600) (lf 105014166282395) (lf 105014166282395)) (node (lf 103916399599773) (lf 846775145363636232) (lf 103916399599773) (lf 103916399599773)) (node (lf 6510223393) (lf 6936714446720102334490) (lf 6510223393) (lf 6510223393)) (lf 3260685))) (node (node (node (lf 11208302727) (lf 3178845) (lf 11208302727) (lf 11208302727)) (node (lf 1368103) (lf 123155772080156) (lf 1368103) (lf 1368103)) (node (lf 1035945575395639430) (lf 1112518864292118608) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1630370142566047842) (lf 8191291207615796346916) (lf 1630370142566047842) (lf 1630370142566047842))) (node (node (lf 1204243) (lf 1135014318682636312) (lf 1204243) (lf 1204243)) (node (lf 12819226767) (lf 126455112319016) (lf 12819226767) (lf 12819226767)) (node (lf 16376365269) (lf 8560289124092278980616) (lf 16376365269) (lf 16376365269)) (node (lf 2023639) (lf 9445732885811436437596) (lf 2023639) (lf 2023639))) (node (node (lf 981886983952621714) (lf 1026937276360065108) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 16711622809) (lf 9150593972437638709312) (lf 16711622809) (lf 16711622809)) (node (lf 9298167940976811344028) (lf 9445723834631716569100) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 17249067231)) (node (node (lf 1318945) (lf 13423018008) (lf 1318945) (lf 1318945)) (node (lf 9298023808194401632412) (lf 1044933529236733964) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 9445746397716005126304) (lf 140747824168986) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3277083))) (node (node (node (lf 92919001325703) (lf 3228009) (lf 92919001325703) (lf 92919001325703)) (node (lf 57727112224777) (lf 8264916051025648255006) (lf 57727112224777) (lf 57727112224777)) (node (lf 12175328519692063621130) (lf 5903597689503081414664) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 138554371571884) (lf 8560181066288524214332) (lf 138554371571884) (lf 138554371571884))) (node (node (lf 10182981059645553131524) (lf 878300894658461736) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 1482931) (lf 954873083708735532) (lf 1482931) (lf 1482931)) (node (lf 8120885333) (lf 7305604284502109274124) (lf 8120885333) (lf 8120885333)) (lf 8523849851)) (node (node (lf 51129505521677) (lf 1135030264486920288) (lf 51129505521677) (lf 51129505521677)) (node (lf 35738222026805) (lf 1117015866312949856) (lf 35738222026805) (lf 35738222026805)) (node (lf 140202833862875) (lf 7305649321597894688782) (lf 140202833862875) (lf 140202833862875)) (lf 14167680482238421270592)) (node (node (lf 10805829789) (lf 6862900449926877265948) (lf 10805829789) (lf 10805829789)) (node (lf 12819325087) (lf 1112479278651703328) (lf 12819325087) (lf 12819325087)) (node (lf 128108474425509) (lf 9445777885523826507802) (lf 128108474425509) (lf 128108474425509)) (lf 3359023)))) (node (node (node (node (lf 1204359) (lf 3178813) (lf 1204359) (lf 1204359)) (node (lf 1351717) (lf 7895981168451274506268) (lf 1351717) (lf 1351717)) (node (lf 106115557171361) (lf 14899634270) (lf 106115557171361) (lf 106115557171361)) (node (lf 15504007335) (lf 8560181050895361425440) (lf 15504007335) (lf 15504007335))) (node (node (lf 13758603405) (lf 3187075) (lf 13758603405) (lf 13758603405)) (node (lf 12483657890) (lf 6862999535715749363752) (lf 12483657890) (lf 12483657890)) (node (lf 184724396580942) (lf 7674584199774221926408) (lf 184724396580942) (lf 184724396580942)) (node (lf 2056371) (lf 127558247841886) (lf 2056371) (lf 2056371))) (node (node (lf 3825410057) (lf 1026927929504596020) (lf 3825410057) (lf 3825410057)) (node (lf 1564851) (lf 1008916279371497518) (lf 1564851) (lf 1564851)) (node (lf 16846151899) (lf 8560027917512914272268) (lf 16846151899) (lf 16846151899)) (lf 114852565098911132447113276)) (node (node (lf 990895282651873420) (lf 85772107743256) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 95507501207548606221221916) (lf 9372063005305799114848) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 8657838175) (lf 9445624756539425865742) (lf 8657838175) (lf 8657838175)) (lf 3318163))) (node (node (node (lf 11074117765) (lf 3162443) (lf 11074117765) (lf 11074117765)) (node (lf 99517145063557) (lf 8265006121918684200988) (lf 99517145063557) (lf 99517145063557)) (node (lf 12027736550504854511682) (lf 1062958375723958342) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 128108608430249) (lf 114360215797796) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 10805698697) (lf 878300893584719896) (lf 10805698697) (lf 10805698697)) (node (lf 15906349229) (lf 7896161319033439420456) (lf 15906349229) (lf 15906349229)) (node (lf 1744981) (lf 7674737322161552801800) (lf 1744981) (lf 1744981)) (node (lf 16980549813) (lf 8707863110767084290118) (lf 16980549813) (lf 16980549813))) (node (node (lf 102815008792731) (lf 12885450816) (lf 102815008792731) (lf 102815008792731)) (node (lf 3825541145) (lf 9298167918430513791028) (lf 3825541145) (lf 3825541145)) (node (lf 123709890977949) (lf 8117459182130410602508) (lf 123709890977949) (lf 123709890977949)) (lf 139104664395965)) (node (node (lf 122606352326799) (lf 94568200896536) (lf 122606352326799) (lf 122606352326799)) (node (lf 106115557138589) (lf 16577003528) (lf 106115557138589) (lf 106115557138589)) (node (lf 141302345490653) (lf 8117306067439661121562) (lf 141302345490653) (lf 141302345490653)) (lf 3211535))) (node (node (node (lf 13355835527) (lf 3342685) (lf 13355835527) (lf 13355835527)) (node (lf 15503532199) (lf 125354795368476) (lf 15503532199) (lf 15503532199)) (node (lf 128107132035209) (lf 1044956071842349148) (lf 128107132035209) (lf 128107132035209)) (node (lf 68726792478765) (lf 9445723847825856102436) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 10403111059) (lf 954870333855924252) (lf 10403111059) (lf 10403111059)) (node (lf 12819226767) (lf 9372080988917983051816) (lf 12819226767) (lf 12819226767)) (node (lf 6376054855) (lf 6051171644292049518604) (lf 6376054855) (lf 6376054855)) (lf 8121032761)) (node (node (lf 33537319477275) (lf 1135023667417153620) (lf 33537319477275) (lf 33537319477275)) (node (lf 94905178124558541550665754) (lf 136352327729216) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1826911) (lf 6936669404126758780942) (lf 1826911) (lf 1826911)) (lf 9445881521099733975230)) (node (node (lf 35736342749209) (lf 116558433779736) (lf 35736342749209) (lf 35736342749209)) (node (lf 4362592303) (lf 1153057303689166860) (lf 4362592303) (lf 4362592303)) (node (lf 15504023779) (lf 8560181047596826542106) (lf 15504023779) (lf 15504023779)) (lf 3178785))) (node (node (node (lf 11342651529) (lf 3195245) (lf 11342651529) (lf 11342651529)) (node (lf 128104447402149) (lf 102265185058846) (lf 128104447402149) (lf 128104447402149)) (node (lf 14631403714) (lf 7305550239107557474312) (lf 14631403714) (lf 14631403714)) (node (lf 17047535790) (lf 8707908141265799938108) (lf 17047535790) (lf 17047535790))) (node (node (lf 10268893331) (lf 1026927928699289640) (lf 10268893331) (lf 10268893331)) (node (lf 1482805) (lf 8265096202707324796972) (lf 1482805) (lf 1482805)) (node (lf 8120885273) (lf 8559982881516640485388) (lf 8120885273) (lf 8120885273)) (lf 17114833147)) (node (node (lf 6241624093) (lf 15436636262) (lf 6241624093) (lf 6241624093)) (node (lf 33539064504365) (lf 15436677222) (lf 33539064504365) (lf 33539064504365)) (node (lf 140202833862815) (lf 8707601871202370748430) (lf 140202833862815) (lf 140202833862815)) (lf 141304359002305)) (node (node (lf 12953329823) (lf 8264852999531353325596) (lf 12953329823) (lf 12953329823)) (node (lf 17114325151) (lf 16577200160) (lf 17114325151) (lf 17114325151)) (node (lf 134705812644005) (lf 8117306070738196004896) (lf 134705812644005) (lf 134705812644005)) (lf 3211569))))) (node (node (node (node (node (lf 286725) (lf 3375413) (lf 286725) (lf 286725)) (node (lf 15100813469) (lf 900812294920142876) (lf 15100813469) (lf 15100813469)) (node (lf 4362575929) (lf 12617441340) (lf 4362575929) (lf 4362575929)) (node (lf 1099008066820260004) (lf 8117414157129253093408) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 106507) (lf 3482023) (lf 106507) (lf 106507)) (node (lf 828755251310133384) (lf 8412724190796216795166) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 14832738445) (lf 84671522357256) (lf 14832738445) (lf 14832738445)) (node (lf 1007715) (lf 129755660517446) (lf 1007715) (lf 1007715))) (node (node (lf 14429642899) (lf 878307491996762156) (lf 14429642899) (lf 14429642899)) (node (lf 134702859460773) (lf 9371909854331165917228) (lf 134702859460773) (lf 134702859460773)) (node (lf 1549291054145634328) (lf 7305631306099873546252) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 16846119099)) (node (node (lf 121506840682651) (lf 16913031292) (lf 121506840682651) (lf 121506840682651)) (node (lf 68723570860061) (lf 9150548947436481200212) (lf 68723570860061) (lf 68723570860061)) (node (lf 1144037465621479638) (lf 114358739402766) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 141304224751809))) (node (node (node (lf 1597603) (lf 3350935) (lf 1597603) (lf 1597603)) (node (lf 55528894341157) (lf 6862999529118679597084) (lf 55528894341157) (lf 55528894341157)) (node (lf 1153027620231151800) (lf 15570231400) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 57731273498665) (lf 8707800039481580060704) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 9961448981879698046982) (lf 3539325) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 7315234853) (lf 9297969753449839362088) (lf 7315234853) (lf 7315234853)) (node (lf 14027432137) (lf 7305757404690416893960) (lf 14027432137) (lf 14027432137)) (node (lf 8389599349) (lf 140753327095916) (lf 8389599349) (lf 8389599349))) (node (node (lf 101165808427158) (lf 1144021519816441908) (lf 101165808427158) (lf 101165808427158)) (node (lf 2023615) (lf 102266661453876) (lf 2023615) (lf 2023615)) (node (lf 1810525) (lf 8191201122429109239820) (lf 1810525) (lf 1810525)) (lf 139105067180253)) (node (node (lf 18144022421519) (lf 8264852997332330070040) (lf 18144022421519) (lf 18144022421519)) (node (lf 106115557187765) (lf 136354877866086) (lf 106115557187765) (lf 106115557187765)) (node (lf 6510321745) (lf 9445669792535699652622) (lf 6510321745) (lf 6510321745)) (lf 3227913))) (node (node (node (lf 2617319431) (lf 3260753) (lf 2617319431) (lf 2617319431)) (node (lf 125906229436549) (lf 1008916278163537948) (lf 125906229436549) (lf 125906229436549)) (node (lf 127008023060679) (lf 990906279244038224) (lf 127008023060679) (lf 127008023060679)) (node (lf 1117020816129425608) (lf 140748495257636) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 14027071629) (lf 963877532842246168) (lf 14027071629) (lf 14027071629)) (node (lf 130304812884109) (lf 8265105207707556298792) (lf 130304812884109) (lf 130304812884109)) (node (lf 761941) (lf 9445624753240890982408) (lf 761941) (lf 761941)) (node (lf 991351) (lf 8707854109065387671632) (lf 991351) (lf 991351))) (node (node (lf 102815008776339) (lf 116561655914580) (lf 102815008776339) (lf 102815008776339)) (node (lf 12416622745) (lf 125356808634426) (lf 12416622745) (lf 12416622745)) (node (lf 123709890928797) (lf 8117504218126684389388) (lf 123709890928797) (lf 123709890928797)) (lf 9445872513899808129212)) (node (node (lf 122608365592719) (lf 7084387477402337886232) (lf 122608365592719) (lf 122608365592719)) (node (lf 103915996946589) (lf 12013633548) (lf 103915996946589) (lf 103915996946589)) (node (lf 141302345474257) (lf 8117414153830718210074) (lf 141302345474257) (lf 141302345474257)) (lf 3195157))) (node (node (node (lf 9740061028098481635332) (lf 3318163) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 15503515783) (lf 9372062967922403770396) (lf 15503515783) (lf 15503515783)) (node (lf 1044949476249747592) (lf 76974940848136) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 139104127590605) (lf 122058407919676) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 3557007385) (lf 1135014318951071772) (lf 3557007385) (lf 3557007385)) (node (lf 1369129474180087848) (lf 9297969755648862617644) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 122609976533143) (lf 8190993956846249820172) (lf 122609976533143) (lf 122609976533143)) (lf 141303956185273)) (node (node (lf 33537051025421) (lf 14362894422) (lf 33537051025421) (lf 33537051025421)) (node (lf 12685107355) (lf 1135023667752697940) (lf 12685107355) (lf 12685107355)) (node (lf 69825364418591) (lf 8707556835206096961550) (lf 69825364418591) (lf 69825364418591)) (lf 70927023808609)) (node (node (lf 53330676293657) (lf 9150593950447406153752) (lf 53330676293657) (lf 53330676293657)) (node (lf 4228243487) (lf 1112497969141694478) (lf 4228243487) (lf 4228243487)) (node (lf 57731139264549) (lf 8560226083593100328986) (lf 57731139264549) (lf 57731139264549)) (lf 3326241)))) (node (node (node (node (lf 548871) (lf 3359031) (lf 548871) (lf 548871)) (node (lf 8265006124671624773784) (lf 92369446043676) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 70922862567457) (lf 16577511494) (lf 70922862567457) (lf 70922862567457)) (node (lf 57731273252903) (lf 122056528871456) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1206980094170578948) (lf 3539315) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1044936279962452104) (lf 136350046027806) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 6376005711) (lf 8707556831907562078216) (lf 6376005711) (lf 6376005711)) (node (lf 2007267) (lf 127557308317776) (lf 2007267) (lf 2007267))) (node (node (lf 7895918115861830975622) (lf 13087637548) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1098981675319574692) (lf 9371954890327439704108) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 6241869851) (lf 8560009903114404757516) (lf 6241869851) (lf 6241869851)) (lf 70926889492573)) (node (node (lf 103914654638221) (lf 6198808653873847435288) (lf 103914654638221) (lf 103914654638221)) (node (lf 35738221912093) (lf 123159664394326) (lf 35738221912093) (lf 35738221912093)) (node (lf 1144036915530088606) (lf 129751902421006) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 1157564759124410560))) (node (node (node (lf 73733) (lf 3522881) (lf 73733) (lf 73733)) (node (lf 88255274414894044227608580) (lf 9297969746852769595420) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1597507) (lf 17181335680) (lf 1597507) (lf 1597507)) (node (lf 1621361843598311464) (lf 9445723845626832846880) (lf 1621361843598311464) (lf 1621361843598311464))) (node (node (lf 10671480967) (lf 3539327) (lf 10671480967) (lf 10671480967)) (node (lf 33538124849165) (lf 8265006128515753967656) (lf 33538124849165) (lf 33538124849165)) (node (lf 6107619411) (lf 108860778528776) (lf 6107619411) (lf 6107619411)) (node (lf 7852433461) (lf 8707800060372300988486) (lf 7852433461) (lf 7852433461))) (node (node (lf 1269787) (lf 1035935129162006586) (lf 1269787) (lf 1269787)) (node (lf 1515577) (lf 8265006135112823734324) (lf 1515577) (lf 1515577)) (node (lf 68725718556701) (lf 114358605185036) (lf 68725718556701) (lf 68725718556701)) (lf 141304224719069)) (node (node (lf 86441664369572614550765582) (lf 6641584554839210524696) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 103916399665325) (lf 806221308240166920) (lf 103916399665325) (lf 103916399665325)) (node (lf 53332555735073) (lf 7305631313796454940698) (lf 53332555735073) (lf 53332555735073)) (lf 3178765))) (node (node (node (lf 4764852231) (lf 3539287) (lf 4764852231) (lf 4764852231)) (node (lf 8412526037914533249156) (lf 116558702215196) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1035945575462789314) (lf 1062963868517138483) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1117020815994978472) (lf 8707755005684329529380) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 114359947870348) (lf 10201096216) (lf 114359947870348) (lf 114359947870348)) (node (lf 1360121175480778766) (lf 9150593959243499175976) (lf 1360121175480778766) (lf 1360121175480778766)) (node (lf 134155184283858) (lf 8707800026287440527368) (lf 134155184283858) (lf 134155184283858)) (node (lf 2040055) (lf 9445732879214366670928) (lf 2040055) (lf 2040055))) (node (node (lf 981871590655615122) (lf 136352865214584) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 16711688377) (lf 13423345728) (lf 16711688377) (lf 16711688377)) (node (lf 139103053717661) (lf 9445669791436188024844) (lf 139103053717661) (lf 139103053717661)) (lf 14093889002893577470014)) (node (node (lf 8191210140627843104910) (lf 954873082366558232) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 7084401006900703232156) (lf 936825696293617676) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1153045214564942032) (lf 122056126218266) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3162395))) (node (node (node (lf 10268778631) (lf 3457381) (lf 10268778631) (lf 10268778631)) (node (lf 2751766537) (lf 92369580261406) (lf 2751766537) (lf 2751766537)) (node (lf 876623) (lf 8559919828922833928200) (lf 876623) (lf 876623)) (node (lf 138554371768524) (lf 7674737350748855124028) (lf 138554371768524) (lf 138554371768524))) (node (node (lf 10182836931263069306884) (lf 10603749406) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 434227) (lf 8265006130714777223212) (lf 434227) (lf 434227)) (node (lf 1108007568553853078) (lf 6051225687487578062860) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 1121531563521933496)) (node (node (lf 4093911069) (lf 15033172035) (lf 4093911069) (lf 4093911069)) (node (lf 16845856923) (lf 1117010368754810966) (lf 16845856923) (lf 16845856923)) (node (lf 105785658228184424664121374) (lf 7674566188674247294990) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 70926889590849)) (node (node (lf 10625756967207516225564) (lf 139648178307096) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 12953575583) (lf 1112497969947000858) (lf 12953575583) (lf 12953575583)) (node (lf 64328477483045) (lf 8560280126788628873242) (lf 64328477483045) (lf 64328477483045)) (lf 3309861)))) (node (node (node (node (lf 1204357) (lf 3359035) (lf 1204357) (lf 1204357)) (node (lf 15235063971) (lf 7084324429206577840156) (lf 15235063971) (lf 15235063971)) (node (lf 96718788228421268288241696) (lf 14765416540) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15638257863) (lf 7674737335355692335136) (lf 15638257863) (lf 15638257863))) (node (node (lf 10537246853) (lf 3424633) (lf 10537246853) (lf 10537246853)) (node (lf 102266259734690) (lf 8412490009113151242280) (lf 102266259734690) (lf 102266259734690)) (node (lf 6375989263) (lf 6936714436824497684488) (lf 6375989263) (lf 6375989263)) (node (lf 2023635) (lf 127558113624156) (lf 2023635) (lf 2023635))) (node (node (lf 270361) (lf 954870335466537012) (lf 270361) (lf 270361)) (node (lf 1515687) (lf 139649520484396) (lf 1515687) (lf 1515687)) (node (lf 16846135515) (lf 7305649320498383061004) (lf 16846135515) (lf 16846135515)) (lf 114852675792889672658419804)) (node (node (lf 846764701413228684) (lf 900805697581842456) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 68723570810925) (lf 138553498501216) (lf 68723570810925) (lf 68723570810925)) (node (lf 70925010329693) (lf 8191246159524894654478) (lf 70925010329693) (lf 70925010329693)) (lf 1157563659344150720))) (node (node (node (lf 303109) (lf 3227975) (lf 303109) (lf 303109)) (node (lf 99517413531813) (lf 900825489059872796) (lf 99517413531813) (lf 99517413531813)) (node (lf 1728707) (lf 1112510067527876678) (lf 1728707) (lf 1728707)) (node (lf 128108608659625) (lf 8560136017098110894116) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 9597722761) (lf 878287699444989976) (lf 9597722761) (lf 9597722761)) (node (lf 11611185293) (lf 1008916278968844328) (lf 11611185293) (lf 11611185293)) (node (lf 14430134419) (lf 127552476479496) (lf 14430134419) (lf 14430134419)) (node (lf 16712114357) (lf 8707854103567829532742) (lf 16712114357) (lf 16712114357))) (node (node (lf 85232590957989897477251082) (lf 963877535526600768) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 4362543145) (lf 1008916279774150708) (lf 4362543145) (lf 4362543145)) (node (lf 12839492372788973043740) (lf 129751768203276) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 141304224522429)) (node (node (lf 122606352326811) (lf 900814493674995736) (lf 122606352326811) (lf 122606352326811)) (node (lf 139100906021037) (lf 9127223304) (lf 139100906021037) (lf 139100906021037)) (node (lf 8657838113) (lf 90170288537626) (lf 8657838113) (lf 8657838113)) (lf 3293453))) (node (node (node (lf 13355786375) (lf 3195229) (lf 13355786375) (lf 13355786375)) (node (lf 3154452519) (lf 9150593952646429409308) (lf 3154452519) (lf 3154452519)) (node (lf 128107132035271) (lf 1153035862406725683) (lf 128107132035271) (lf 128107132035271)) (node (lf 1941613) (lf 8707800041680603316260) (lf 1941613) (lf 1941613))) (node (node (lf 221203) (lf 878288799225069596) (lf 221203) (lf 221203)) (node (lf 1564847) (lf 136350717116456) (lf 1564847) (lf 1564847)) (node (lf 1761367) (lf 8707863076682223829000) (lf 1761367) (lf 1761367)) (node (lf 2039929) (lf 8707908158857985982556) (lf 2039929) (lf 2039929))) (node (node (lf 1286173) (lf 1035944475614822484) (lf 1286173) (lf 1286173)) (node (lf 9150449853405299277976) (lf 9298167925027583557696) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 9298167940976811278492) (lf 8560289126291302236172) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 17249067199)) (node (node (lf 18144022470681) (lf 1117002668952191000) (lf 18144022470681) (lf 18144022470681)) (node (lf 9298010295745849426076) (lf 1112516660705427468) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1153045214564843680) (lf 7674737332057157451802) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3490077))) (node (node (node (lf 11342520453) (lf 3309929) (lf 11342520453) (lf 11342520453)) (node (lf 7046766601) (lf 94568603549726) (lf 7046766601) (lf 7046766601)) (node (lf 1679555) (lf 6051171642093026263048) (lf 1679555) (lf 1679555)) (node (lf 1135037413527748780) (lf 8707755018878469062716) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 10182981059645553180676) (lf 878307491728326696) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 1532083) (lf 1008916279237279788) (lf 1532083) (lf 1532083)) (node (lf 5839167513) (lf 7674539165976971395084) (lf 5839167513) (lf 5839167513)) (lf 8389615723)) (node (node (lf 51131384602653) (lf 1144037463741677664) (lf 51131384602653) (lf 51131384602653)) (node (lf 35738222026797) (lf 1135030264822464608) (lf 35738222026797) (lf 35738222026797)) (node (lf 123710025195679) (lf 7674584203072756809742) (lf 123710025195679) (lf 123710025195679)) (lf 14167680481138641207360)) (node (node (lf 106113677910173) (lf 7084261378811794538524) (lf 106113677910173) (lf 106113677910173)) (node (lf 17114325179) (lf 10737836064) (lf 17114325179) (lf 17114325179)) (node (lf 130307497681061) (lf 90170691190816) (lf 130307497681061) (lf 130307497681061)) (lf 3440943)))) (node (node (node (node (lf 1335431) (lf 3195197) (lf 1335431) (lf 1335431)) (node (lf 29140078338083) (lf 8264916049926136627228) (lf 29140078338083) (lf 29140078338083)) (node (lf 141300197728441) (lf 14899142750) (lf 141300197728441) (lf 141300197728441)) (node (lf 15503777959) (lf 8707755003485306273824) (lf 15503777959) (lf 15503777959))) (node (node (lf 13758734477) (lf 3219847) (lf 13758734477) (lf 13758734477)) (node (lf 12483674274) (lf 7084360464600666636328) (lf 12483674274) (lf 12483674274)) (node (lf 22549241934) (lf 8117306057544056471560) (lf 22549241934) (lf 22549241934)) (node (lf 1859795) (lf 129757271130206) (lf 1859795) (lf 1859795))) (node (node (lf 88520954929289) (lf 1035935128759353396) (lf 88520954929289) (lf 88520954929289)) (node (lf 1466535) (lf 13423198254) (lf 1466535) (lf 1466535)) (node (lf 14967070875) (lf 8707601870102859120652) (lf 14967070875) (lf 14967070875)) (lf 114852675792886373586534460)) (node (node (lf 990895282853224588) (lf 6346391613663047041048) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 95509714830349899919687724) (lf 9372081019704308629600) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 6510338081) (lf 8117504219226196017166) (lf 6510338081) (lf 6510338081)) (lf 3547567))) (node (node (node (lf 90169349832837) (lf 3195211) (lf 90169349832837) (lf 90169349832837)) (node (lf 125906229469349) (lf 105563585773596) (lf 125906229469349) (lf 125906229469349)) (node (lf 12027664488512300269574) (lf 1112518863621029958) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 136904835899593) (lf 120957285662756) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 14026924169) (lf 878304192119652376) (lf 14026924169) (lf 14026924169)) (node (lf 15906218125) (lf 8265096200508301541416) (lf 15906218125) (lf 15906218125)) (node (lf 6241820755) (lf 8117459179931387346952) (lf 6241820755) (lf 6241820755)) (node (lf 16443547861) (lf 9445732873716808532038) (lf 16443547861) (lf 16443547861))) (node (node (lf 120407194837147) (lf 13087801408) (lf 120407194837147) (lf 120407194837147)) (node (lf 8120639529) (lf 125356405981236) (lf 8120639529) (lf 8120639529)) (node (lf 139103053766869) (lf 8191246158425383026700) (lf 139103053766869) (lf 139103053766869)) (lf 139104127525053)) (node (node (lf 122608365609119) (lf 9150359763266782461976) (lf 122608365609119) (lf 122608365609119)) (node (lf 139101174472885) (lf 999897532694511624) (lf 139101174472885) (lf 139101174472885)) (node (lf 123710025212065) (lf 8191093043734633545754) (lf 123710025212065) (lf 123710025212065)) (lf 3244303))) (node (node (node (lf 13355901063) (lf 3162463) (lf 13355901063) (lf 13355901063)) (node (lf 11745419427) (lf 126454307012636) (lf 11745419427) (lf 11745419427)) (node (lf 127557309112518) (lf 5239505895649074839560) (lf 127557309112518) (lf 127557309112518)) (node (lf 68726792429613) (lf 8707863092075386617892) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 14161207443) (lf 1008913529384468508) (lf 14161207443) (lf 14161207443)) (node (lf 3154485289) (lf 6862999537914772619308) (lf 3154485289) (lf 3154485289)) (node (lf 103367511432038389123694614) (lf 6936615359831718608908) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 113643749955258445950943288)) (node (node (lf 51129505521691) (lf 1144030866671910996) (lf 51129505521691) (lf 51129505521691)) (node (lf 11585104750433446281242) (lf 138551351017536) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 53332690001999) (lf 84671925010446) (lf 53332690001999) (lf 53332690001999)) (lf 2105473)) (node (node (lf 53328528793625) (lf 9150539907251877609496) (lf 53328528793625) (lf 53328528793625)) (node (lf 4362592287) (lf 9529876494) (lf 4362592287) (lf 4362592287)) (node (lf 15369789603) (lf 8707755000186771390490) (lf 15369789603) (lf 15369789603)) (lf 3211553))) (node (node (node (lf 13490135177) (lf 3260781) (lf 13490135177) (lf 13490135177)) (node (lf 101716168319113) (lf 8265006123018195828766) (lf 101716168319113) (lf 101716168319113)) (node (lf 14832771277) (lf 7674485120582419595272) (lf 14832771277) (lf 14832771277)) (node (lf 1884334) (lf 114362497499206) (lf 1884334) (lf 1884334))) (node (node (lf 10671562903) (lf 11274838056) (lf 10671562903) (lf 10671562903)) (node (lf 4094074917) (lf 8412670155297269645356) (lf 4094074917) (lf 4094074917)) (node (lf 8120967253) (lf 8707556834106585333772) (lf 8120967253) (lf 8120967253)) (lf 16980599003)) (node (node (lf 51131384569869) (lf 1117019164512288870) (lf 51131384569869) (lf 51131384569869)) (node (lf 33539064504349) (lf 16644636792) (lf 33539064504349) (lf 33539064504349)) (node (lf 140202699612375) (lf 103363622961166) (lf 140202699612375) (lf 140202699612375)) (lf 141304358969569)) (node (node (lf 15100813471) (lf 86871887822876) (lf 15100813471) (lf 15100813471)) (node (lf 1581121) (lf 936836691409895456) (lf 1581121) (lf 1581121)) (node (lf 134706081079461) (lf 8191093047033168429088) (lf 134706081079461) (lf 134706081079461)) (lf 3244337))))))
set_option maxRecDepth 524288 in
private def p38349 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x23c3d787b1113a227c3e787a5026a002c03541af8b663f540d7848f092236447508fd70b6a38527ebc05d037a3ea2372c6e50d493f560d7848d0b663a227e9c02d00d53f461b381509f83387c7db8d069b5f06f40e08dae9f47056c7e041af835e3e8c24684910b2211e46c287550b1606f42da8e089f833e4406b8f608fab22143ea4fa785b21a027d0c215059106be7d1859108f23e7c7d18fa71f823e84248847108de11b42c88479035e363c6bf87551f7e16d4159858b1b1a35ac0d081b71abe059c7b180930cc619843db87af0bda219c44e8d7310061f3c09b835906f6085414f87d985960baa0d7cfa30b2211e47e88fc481f304dc09c80f90fb206ba7e8cfa71f423e8c7e0847108de11b40d08585037a07042da8e131b5a380c7df8167056638447b180930cc21ebc2f6889d1bee1f3c09b83591f9f0b647e6c215053d3e9e7d184910b2211e47d3848719c21d542c581bd1f9716d46824fa79f4e3e8a7e4c5a71f8f16d47064fc58eaa162a7e0cfa31f4212442c88499011a3f042da8fc509151c9639287310d493f1623c87550b0e1cdc6b5842103261e442aa86b50e953f062c88fa31f42126423c87550b16161c0de81c5038e13842da808d0b22122c39b8fc101661a127e1c2711e493f065fc86d508f2186c30f832d083e1e4437186a506d21c227dfc6170cf53ef615a8fbb842a09327b1c87b1102227443387cf0f6e3d8a7dccfab01213ede38a82b302fe3ed63318fb39de6024a7d8c41b08460cb27d7c4771f5b0bec17c80289f573bcc3314e2b8b4e16d47154f23805a09dc7914fa3891a123c2488d8b1d0601747d18fa985b202d27d1c48f091a3a0c2488d8b00ba3e8c610849908ee19fc30b85b51c1e06e405e81f908d22754228850109d612cc5b24fa3891e124416c8d8a9f4312342478491091212147d18fa11f52362c74a8e831a6601742d78e0f05b202d40d981f51b9e05a45244fa99f4612147d3c4910b2211e43aa858b0d0202cc2d38d889f4712142d385b31d353e86242848f1f423e8a7d2c86710053e86242848d0922164423c8fa10eaa162c33d84471b0a3a040de85af1c113e8e2d38e949f43164423c8f9f8eaa161a7cec1bd0b113e6e425885d093a11b42994f999f323e6c2cd85a71da93e6e7cc8ec90b263b3a7ccc59d0b6616a47614f97802e3e5624480a09f27121423e4f91810e00cc0b6808e9f1f16bc2524f8d90ce22027c5c35102551c1608384ea87ef1b441fb87048ebb1b443ae4f8986a60a327c3c2f5068e0c2a7c2c0691f071eec44e87a29f030c6418a81d29eff16fc2ab4f7d81223dee24e8f798f72209c4254f7787e2109a26ac6cf09a93dd644887a69ee7227c43e4f098d9e3c227b8c3551e110d76178813106b93dbe178835c9edb0c6418a81c8915322ac4544f6b8a2206ac09a4f69864a10aa7b3c20508513d9606b81349ec7023c00281349ec304d47afcef70f5d135632284d49ebb042c7adc4b309d93d6641b88910f7d3d5e42f889d1081202e44c880a902f22ac40b4f55862a0a227a9c25d0c413d462f986a49e9f06ac74e4f4d8d9e19043754f398d9e3ce27a5c3ef08553d2634d874493cf0fec33f47d98622279c3ec480d82fa33e23cfc79f101938de0b28dac8fe7221c3f948979132225a68ece37055234727a3c6b90e890c3e17a830e9e8b1bf43a1480985ea0d0c18541cf901222520e5c1cb064a073a676c16519d93d0e0f587b11e83227c3ef4f3f8d7a1d12417c79f105d3cf636786b31e760c5c37548898d9e1adc1a486ea8f431e8444486889e7717743104809914a2022382c7050eb9203e3d0880f062121c645588709e731ac43754f378d820c3279ac2f70da21c14352430985ea0c22186c2f506190d6e178835a9e67085414c4ac381fa04a24dfc9bf09fe26e23e5c8850f951d2e25984d08e8f14640a746098e961a343a346038d9e1acc4f0442d8d9e2b0a096c6030d1e1822092c12d06320492214c42d062a10a2558cab3155e1d9c5584f3196ba2ea43b28baa9e5f1afc3004f2d8f060fc43ae487786a20a320fdc34d03f604aa3cec79d10ed2b2619184268fef1fdc4f3c8991025114e21a84528de31b3c26ac3530de11336266869109a91fe644387f893c70bec0828eea851f1d54340428b85160c5c14749e186a61bba4efc9e113be278c27989e6958f0d543784ac386aa1bba55ecabd15922b3c2798ac2957b2af456384f5157d2af627c84ff157927864ec89e109ea276a4ecc4f909fe2762795c5c30b193ca635986e89e4f042c2c283fd09d61a6c3ae4f25806a0a94791c09105d23c863d8889f0ff93c7e3da8f1d910a216a78dc03104ea01aa78cc4811e2f009c23e4f15857e19ca3f7c8670fdd3c4e28d86a49e230afc33a4f0f8a3e11f2778c0351de2024604380909e1b09bc785c04900d53c2635886ec815702240554f0786a60a1a782c34d085520ce44e88329e070c4440388ab101d3c0608a81ea9dff013c0554eed87fa1bf47764efd8f5e3bee44e87ba9df3047c1964ef7913a1f3a77ac7d1113e1ef2779c88110ce1eda778c22d0f661fae44887ea9ddf17b43304eed8da215f43bd875c9dd71b4c12e832c9dd30fdc773c70506e13b96119824100512e9e1a682090255189e5d3862715ad3b8e04d82c89dc3040c2754edf80be115276ec5db0c21) (ReplayFast.packedGroup 6 0x36bc7b2c87b113a1f3c7b250559cf2381482b90450816415282bc2ab20ad415673c905520b5417628f8154a0b702dc05d8cbca0ab11bc82a90598cc6415e05d8eaea0ab21f443f889f110a1ff441082eb05da0e8c165826f06b202d405d801f1c920adc14b50459c0a39e47fdc0bb1c2d38167fd903d1c0a05b4691503d82f205bc6834ffb88e211bc7fd8e771a460ab47da4ffb9cf211bc8008fb308163fec0d0903d1a76350c331887d113e1f7c0f4811b017e31a281ed0011f66102c73c847108de024c3db87b110ce227c44087df0cc607a4757811b017e33127fdcffb20030aac1548d429ff711c42378ffb113e1ff47d9840b05d60b2c05a8051200231a47da8cc4a00334b48048e869f6711c47f78fb31a0d3d8e41387b89cf311bc24890171cf23d8c6cd8d810cc621ec44e87cf0922123c6cb90011ada06dc6b081630922123c6cb81b71ac20684817503788e2059c049500182de102c43e889f0fbe3fc60d08ff09fc711c48004f639cf20684247847108da3f8c0de81b31ce63fb46ed80b91ec634fa7f1ce790342124480b848f1fc639cc73b8e0503823714237866310f622743e78159205f11c42368f649fff10540f74fe38922405c24784711fc6386c7f6888110ce1edc7ff8cc1016e400469f4fff9fc6123c70d8fed10fe221442d8fff1d66102c248901710fa227c3fe82ed0fbe3af473c81a1201209bc69f8e4d090e00f48218157201b0adc0504fe39cf20684248901708de070481b903d205e4034822815d1bbe37847f18662a08b102c23790451bbe378433185b910fe07bc827c8850fc54116205847108de11b4822866310f621f444e889f0f9e1f7c3fe813703de0bac17683590b720b2c1378e51208f0adc14d5045881611c42368ec10b7207bc82387dea01b40dc8178e21201a3fba81bc491202e39e40d081c1208a413c644815d206d322605b8c88a0a71ff4175503788de40dc33180b7198940de2059036a09f102c73c81a10922405c827905182e6057467a504f88e211bc8278cf51f6a377a827c47108de413c3318d43201f024c80787b0a09f11c4236887b209b22743e7813705b241261ac8fa1853e3e8414d50459cf20684238846d1fde324c6d780b71a0e3d8e0b38f62a05f1d5482290490816124480b846f205e198c75b902d1ffe1ff4825c89f10ad412673c81a108e211b47f78daf1c3221ec43e816b113a227c3e787a5026e04d416c8359000a002c035829f04de08546fc50459cf2070481e8491202e06843aa847108de11b482286631fde377c205815d205a1ff4823c89f0fa23d92822c487034221ec43e889d113e1f7c820840b02de410e08a81e8a0831f3c28981a108e211b46d782d9207e035c09d503f86b23c5e78b829ea07b019481dc49901a540de43e900f913e1f7c7f8c5b503dd39e62489017091e11bc2368ff11cf2366c6cb8d9d1b0240643aa86631b2a21fc442885b1ffe35b42e2858b0a3e35840b585a70a693ffe236900e9cf3124480b8ff1091e11bc7ff8e731cf239dc331901910fe39c4442885b206e381405e8ca7201202e4691503788da16bc0b885349fff124480b8ff1091e11c42378fff017a40dc662901b197e3edc05c8c68a073016427650379ffe124480b848f206e40d475e9009017234fa81bc491202e3fc405c9032a06b1d547d350339d8240246a24fff891e38247ff8fed10fa227c818c843204316d42524fff9c12124480b8ff108de11b48108fff0cc621fc442885b2062403c75c503188de124480b8fff0cc61d548174fff9d6e16bc7ff502f881621f444f87fd205b0bac1658680a01f16bc8074fff9ffe3ada815c87f1e3a14d2810ce090816124480b8ff1204211bc243851320323b04331887d113e1ff4814c2eb0596409e05a802108f9409615b8248a047144c2c5502189323f042058ffb113e1ff4175901f8596407605a805101a53fee237887d0cc63fea80dccc1198e4066289875520313f06247847108de388470d8fc10eaa386428990198b7a162a80bd0171b360aac6c050178542405c73b82a7202a38d280bc2a105460aac727901585b23cca808c5bf20213f8e43e889f1fc5404e2dc84a4a023121c0c885130b16154c2ab87590d761d0a807c1770a693f8e2dc8fe29fe311bc7f88663201b21f444f900b9086400a804c02d1fc13fc62488d9b1cee103480480b91cee10347f8875f0852387c2dc8b52a01339dc6a18ffb113e1ff417582cb016a007400f8051198a00b404887b710ce208c803815702fe059c75b87471bbd401e1d1900586b20a7a801c5b309493fee6a184710f623fac0498173017a387a7f8ce77091e3af43af84710b223ffc75b85bf1ff610a470f88811fe2219c6a187b7200305cc0494fff9cee05f423685351ffb216c442884709493fee2c8846f0cc639dc3af848f1fda11c42df8fef08523fc46a1817301263fe63dc8ff7904e212c2524ff18b2210347f88ff58a963fce04d8af29fe312446cd80b7198a046c25288491096219c41388030fce0bac0f982cb02ba02d46ef801d0e8d3fb62378ebd1fda39ca7f7c46f1c3e38147f6c2ab0cc53fae3d8887d08de198c6628d431fd300b40484fe7894a0bb47f2cfa510913f8e42184a49fc311bc7dc4fdf8daa1b442c74fdd8b2206bc2ab4fdb88f23f6636a86d10b0d3f5e10a80289fab)) (q (ReplayFast.packedGroup 6 0x22443e787c9206d3f060de80bd0a261574238846d1f82406c049802d0f5e1ecc44e88910f9e1f2480c8de101ae40de09c838101e9310662090788dcf3ec419686e70f2d31066838e7f1d0e12442df8fdb08f21d243858711188236747d9875503ea06ec2c38f5b0aa931063a487110b7e3f6c2ae847920021c2c0de80bd0b12406c7e0802d188202440ab83930f6e155443384b310060bac1658fdda07202d27e0cfb31a893106800847101261ee4413884b0b7e11e40de858b0e921c4438582d9016a007c80c8c41094a3f740c38ee9053d341e8008d07210240047e04ff1868610927e0c48f1c36417c69f4d079cfe341c0698e1f081640046a18fe30f6e219c40182eb05961ec444f87df0922366c81e80511fe139e66ce85bd20321d542a88daf9eba161a683c7490e2239e4800870b019e034c0288d071b5e144c6a285bd2032403c2ab4daf881640f483f8fe29a0f3f046838daf206e1ebc44e9040a0f339fc2478e829cf3400406780d31cf241e4840cd3b1c2e417e0b9905ea0f340042478e1b1a7e05cc8404e799cfe033c81e907901a6014423c90010e921c2c2388e791c3e350c20580931fba1edc3d88867113e200c3ef82eb03de421616581a1016939e6067903d01a601443a487111f520684704840b200239e283cd00102ae41e482fc0cf01a6014423890811a76385c755809308161edc3d88867113e200c3ef82eb059602d40d0905ea1030144238848f1c3634fc205809320ff1edc3d88867113e200c3ef82eb05963fc67f880b4a0f3033c06980511f52403e0e081969cf340d4238900f1a891d263a48e608f77147423e47499cf21eec3a482ab2002031c75747498f7641e40638748a0f339e473f507184ee01aa831c14f20b3009423e504786b20a727f6c51f02a13fae10d829e9f8b02941754fb38b8a3f12737c3590535393e18c831b09d938162138cc587d60b5c14f4c938eb6162a644cebd1f6e3aca46bc47108de35147608fb71d711d2673c8c890f76324c0648feb113e1ff472784971c0a170c3a4815711ae0bac16580a5051e39bc66285130aae154c23e86bb004e1d0c380829e9cdf11fc662c60916be07f454848d78f7639e46448c930192393c46b84971c0a170c7f5889f0f7a11c41ff840d1cde411c0d080a715030b2c14748d78002010c66247498f7639e46448c930192393c24b8e051fd6227c3fe8fb315021d2417582cb014a235c23e8513051e182452181fd1405235e46b81fd11b51d2673c8c890f76324c72784971c0a170c1ff840d1cde1d544718a630f2a1ac423e851d0a261d22540cfb31cf232243dd8c930192393c24b8e050b863fac44f87fd040a07d48238e6f081a0bac0528a8111d63fb2823c75520321e4c2c587950dfe403635887489f6739e464984a71f662922662cc691fc233127d9ce7919121eec649847f08f2032472784971c0a170c10281f50b161d543048b5f081a39ba727cd9b19c6402463e4c939a7605e482c47bb9cf23ecc3dd815719260a8c1558eaf1c9e120c7f74c938f7605bc6494fef807a403270ec4390d49324e7d98c891cf2385c6b68fef10fa227c3fe8e1d018a324a70ec4831c3a0bac17682cb04de41f46fc47bb8f760aac7434fed88fa150c304481f8a2611f23ddcfb3191239e423790790816418c24180c50f760b2c8238497014a4204838889f10fa207c3318fed0746377c1ac851f1e2d41c6205846f0fbe1ff40f482ed20fe198c43f888510420e8c1d2835905360adc08a9070a1034204841c89f0fa240ba840c40b08de1ff4176907f1ecb3d94331507f998a09bc727907d856e3cca823c46f1b3631f4331887d10fe227c44287fd10420bb41d1826f06b2411c6ba47bb881611c423782eb0ffa1fec44f889d10fa207c3dd86630746366c6628359092e010c75e80a70342068c6ef851f08fa00940aa5063881611bc757866310fa21fc44f88850ffa208417683a504d60bf417f9062a0f7167c08d81f2a0f33ecc6448e791c2e35b47f78483018a21f443f8c93113e22143fe88211c3a0bb41d2826b04de0bf48308df8a09308541244e1d892e386c1ff840d1c421d542e084ad0f2a1a0433d82cb0c720ba413b8e1c9f6740f4800846f1f66102c83c889f0ffa0bac165907b0cc621fc4428821209141ee6a18fe30f6e219c4119049a0920e8a83cc47108de21f43d886630126350a83bc7cf205d41d63fe9073913e207a838c2ff193541be1a68424a0db165c29a506b8696109a73bc47108da21ec440889d10ce1f3c3db8135000a0252644cc89017239da834c66310fe419e442885b20af131c29b4ffb805e01a273bcffb1cee348c15680331fc1415669f81671bb53fee6448e792002030405e8ffaa08b0b2c819c3ff05d53fee7578d3b201232f2737d033198d381675e8d3f20123302644ce791c0a39bc7028e79191205bc7fd4c899cf23814644904520aa068405d9056a0cb005c0a950578816415c2378eab1d5e198c43e889f0fbe417e2cf81eea0b311c42378eaf1f6a34ea644ce791c0a322473750439c2e05746eb4c89991205bc8224c899c0a39e46448e6f817639ba644ce051cf211bc82b90550342070482f840b20b232246ef866310fa227c3ef9042a0b339e482b846f20b23d96238846d1ec9418e7249061807a0854812505fa0aa0684238846d1fde) (q (ReplayFast.packedGroup 6 0x1d546ce4f7f898e14ca7aec4151dcf12ac5a74ec1823630fa75bc117005e03c2757c5331c43412c4214e1f90fa227c4214d9d8f261e341a784251adb0b743404cc78f2641143404c7da03207147e04c3d95e20b2416c8215053e407434081c11dd102960528e6097cf10941928128938303c43e3c7a50f4f227c3e3406d8816046c036474991221e9c61f40a5814a3a1a2afc04100d502963a480a50e2a3a02052c55f0e9202944e08cc717ce1c4461e80c7018a3a0c24b8d6d18fa102c2cf811b16a627945d3cba7069a350e1928424998f270405d855e80db00bc03682ed164b1e9c44887fe938302944e08b24987b171c6ce84971d7d2f9e6cd84971d792c9674184971b0927067439001014a157c3a484710e2227042e485c71c42351475f840b02e6024c3d8889f0fbe41ec05f8cc693831d2480080a50abe1c2c0608e0908162c9428c9051081627020fdc0ff03f52c9623f855702ae270605f8d2d08e2024c3d88e83195e227c3ef907a83871ed482781f2814b157c23f87490e1616ec289855702ae2f9c05281910316070c6cd8e1f1bbe068c205902f0f9e22743ee88eb822e07a20e1c7111d121c2c2dd847f0a26154480c87550b0e1b547ae40f5822e03c2052cbe70e921c2c2af85bb08fe144c2a884bd0aae055c23890010386366c61e8d4301261edc3d88867113e200c3ef80f51c3e102c17582cb014a07bc147847d08523b0401388eb0ec60a7c4a283f5027a3b9a07acd4302ae11c480080930f5e22743e787b710ce200c0c38ddf0066035c81780f51f89070e38587111382075474485bb08fe144c2ab819720321d540e187930f1a0d3c21249c18b7611fc38585130aae38240fa89c11c1103d61bd838d164a03d4594c8910f912c96238846d0f661f4c0498cf5138f035c09c49c18e1616ec23f85130aa21624259858b1fbe155c0c3871109da1d2c19081030d861ad477489c10b76144c2c48fdf0e1611fc2a884b309da040c2ab855d019208144e381192035271e4e18381138d27061bd838d164a27042828b2897cf157c05d8be69b5f09dc65fc119187f00bc0364be78abe030480087490e16157c2dd847f0a2615442ab815708e22f9c70f8d430816024c3db886710060bac165900f187e144c2dd8589016a12cc81c4be78e921c2c2af85bb08fe144c2ab900f17cd32f610a824e97cf1d24800855f0b7611fc38585130aae15442c48e09017e12cc2898fdf097a055c0cb8fdd081611c423782cb05d61ff43ff889f112221f43d887c70f4e198404985e518d2045401780f101ee035400582fd05fe05540338d1704d60854149824a91af086c014455f8e921c2c46b8be71d5e41541558711197e3aac24b8d9301723aac24b8d93090e1c2c70b840b0abe068465e818b0a32155c2c8905b023636bc0f84cbd8342385c20584971b26410c6eb80b71d6e32f26d7c7e510ce200c176826f1b5d3ade08a902f1cf307a46ecc7cf113a1f722afc487207a3aac24b8d931c2e30d48218dd7034a0b6405a80590abe16448134daf9fde39222afc48714ee026c2ab89fd0a2a157c27889fa997f3ac424385130b7a15442de8513186a40643aa8dae97cf235c3a48491091e2f9c81b8dd9017232fa6ecceb30e2a3af265fc74909222f9c81b9077202e32fc0d081c11bb2387c75b8ec1081616bc0bb87551a0e1f9443388032059376638a8e191bb205742da9062997f1d242488be7206e41dc46b80b7197e40d47604e1b9fca3e3a65fc7151d72386465f87550816386c6ec851f0b1605bc73c4e1b9c32102c3aa815d1cf2162c2c6851b1c3230dc27685b502360c641928103084a27325f3c48f0922235c3a4870b090e2f9c0c88c410172365a620c5131efd2f9e46b84870922405c24787490e162f9c70d8ebd1882068482f8ddb031614642ab85911fee41fe0b78d06a0bf102c248848f1b2e057482f50639a0e3fde7fb87e6a0bf40bc3e7889d0fba07a408a80b7198131062478e1b090e31046ed903d831614648314c41891e12446208d969cf3164408d84a503e6212c6f0c8270fcd31060ae80b71982102c238846f08da035c08a802f188222443e480ef05fa0e0417f81391c9a1f3c01e889d10f61fec33082eb05da1794165826b207a093a620c7ff0fa6417a5f3c8d7090e12443a4870b0a2631046cd8be70e2239e2620c8d70e921c2c62081a1038207146f087111c3e377c2dc815d204f341c84187de9bc3121c7e08e211bc2102c0ae902f0f9e22743ee81e9022a02dc6634fc18a2616f43aa85510b0e3d6e36a8f5a99130b643424c4191ae144c24382d9204d235e3a48c411f824154248848f206e41dc46b903508e211bc6445079837a3eca83bc7110e263ada82aceaf0e2a3aa281bcd9b0e2a36527e0cd430e2a34f2683c40b03dd31063a48d0718823f0473f900108e212442478d971a7e3af43888ebf0b9640dc28c90551bb6024c3db87af10ce227440187cf20bf11c423680d7205e04e40d0835906f60bac1659041853e40f600f80b4a06f1c2c238846d0aae15440ab8187097a024c81b8dda9f834004385847108da144c2df85570aa2055c0c384bd1f8234ec81e8dd69f83144c800847109223f046cd8ce31ac21c440498d9d0f5e3ecc44e81a120ed3f06800847108da3f043888d431bbe40f604990378066035c3d787b3113a) (ReplayFast.packedGroup 6 0xcf41d18825104e217429a85b1051e3b4219ec48d0e263b442468755092a3e9c6d2406d84ae036c0528495091a11bc23682ab067a102c03681a108d6367c38a81770cc621f443f889f110a1f7c410885b074a1f6429b446b80da12340e0846b02ba05dc6f1446b80da068420582ab091a11bc236846b0cc621f443f889f110a1f7c3fe882110b60e8c3c5853708160e943ecc0eb03d11e2e1ac840b05b20a6c05b82b71992394c13782ec88d71c4438a90351d9101b620582ab092a1234237846d02de01b46cf87150cc621f443f889f110a1ff442d85350b62369c3aa902c80db102c155846f1102147c036866310fa21fc44f88850ffa20841d1835902aa00743ec80b480db123405b88810a3e102c155846f08d61c4438a887b1d9233242c887550092163c08d806d09ae07cc13582770fbe1f9c762889f104e21f441d8bcf0cc2110c3c585e50c161922458c01d02a9220620582ab08de2144246819b016e102c15587151992046c5e78ba7133921ee24687150e223b243858d9c90a3198c43f88851042214219ec2ab01b60294246846f1c461c54331887f110a216c052848d01b6388c0be833c90a30e8c3f1c3590fb70b64820433d814a123406d8e2308da415a12bc0db014a124c246847108de095c199cec31a923edc766425781b6029424a848d08e211bc12b8ce51b3e3edc6d24257814a123424a80db04ae102c19980a5091a036c24a825708de0aac61e81a103820cf438a866310f6220444e88670f9e1edc7ee433d989231146a3833d1bc50e7e43587da84af11c42378e271c463edc68440db81b62ffc2eb8bff014a036c12b8591073e102c428816f092a12346d287e3016e333a428c0a501b6095c5ff8429073e102c2898495091a21446d38711116126d627e8a3a916305bc2438c5b090e152c4584851814a036c12b8bff073e05bc05280db04ae2ffc1cf848d10a122c64a1847c90a3102c2898429090e02dc62d82ab0816049442887111fe92146668811b013626d21cfc591092a12342378e271c5235bc1558711081a198c43e887f113e221442888b110421dd43a68c5707460e7c63e81c102c636c263ec5130b1e135c07680e70a0d315e2898dea97ff029406d8257092612342de8e2502de123424985bd1c4a16442058493091a12546d080b719961f8e024811b03e61f8c44287a91ff5095e067859117fe16f42468fc10816315c6a682a902e6095c7f14c57891a16445ff85bd1f82125423782ab187a06840e08c570e22198c43e8881113e219c3ef87b71fc6341c0ae8cf6987b0b6480e4bff892a124c2468d491d9a368471282ad02e6102c7ef82578f6e1ec4433889f10061f7c17581ef0596068480e40db814a1254249848d18fa10a412b80db1b4235bc2058513090e2ffa06dc2570926123423780db1d9e3b347128711081a0aac331887b10fa21fc44e889f110a1f3c3fe8821187a06840b78493091a0e8c6f58519205e37926f5c359090e3c5a62dc8db08f930f617582cb016a007461e815702ba1d1c6f24c3d874a0bf480b40db81b630f262cc2a10546405472b481d874604dc77b881c987b12347484bff927e11f206dc51304ae11bc15580db07c2198c43e887f113e22143fe8821090e403a5e7d00115e10f8624687111d25036e1558257091a11bc7148711081a198c43d887d10fe227444f88850f9e1ff441083e1034207046d8848d17fe0bb4175816301b50f8624385132051095e24a848d08de0f8412b8ce51b4a35bc6d382ad0e223eac7f143e1892612342378d491d9e3b3415687111f563f7a12bc495091a3f0420582570667313c6298d4d05523f8c3db886710060bac165901d0342070419e8de884af102c24a848d08de0aac61e81a10382315c388866310f621f443f8881113a227c44288670f9e1ff441087b71fc60bb41758bcf19ee057406dc257092a11c423683a3074a0bc419983e1026a036c3fb4c579a9e316c62b833d1bd530f6155840b091a11bc80e82cb187a1c44331887d113e414a61ec42918b230f27e0c46f1c4e38a468482ab0e22198c44088670f6e05e4238809298fb029424a8493091a3f046278c511d9a314c6d28e270a2640640d081c7038237a419e8d4d090e31f439183711e2d0cf60ae840b08e211b41548fe30f6e1ebc3d88867113a227c40187cf0fbe0bac1768135026e07a412b83e101b60cf43fbc3110fee0b3a7e0c0a5092a124c246846f05563f04331887b10fe227444287cf10423f142438ff71b4235bc2899019081606840b7902f0746358c1ac818b203741640a94ff788de0aac331887f110a208443e889f0ffa1f7c249848d1fee38940b7840b074a0bf480b81a103d202dc08d8ccaa02f102c05b8ccb05d60bb4165826b04de02d472a8015003e40927fbc48708de0aac331887f110a208443e889f0ffa21ec44e87cf0a26403c7fb4f1785b23c5a807c16f08160bac165903f0745400604d8a3e9fef123480c81a1038236c40b1902e9f8b11bc1558fc10cc6220443387b7014a12542468fdf1f8a33947f18d6e9fbf124c2468d491fc638927e2c0a5055611bc7e086631102219c3db887d113e1ff42468d9d20321c8c0d081c703823f142058fe305d62f3416583711f413f767f18cf702ba40ba7e2cd091b62059c73b4fc1814a12542468d870e16124c2468e8d1b3b)))) (q (q (ReplayFast.packedGroup 6 0x229443647f591561fd242fc8671169208e433882290a72214459479b91221e6a426c89110e920fe4488852906f224441b4811913a204241ec89d10bd1a26447868890272234344465590f21952258c84d096111d641f8474902320f423a431190260c423ccc8110621004e3cc80128f371e6c0094eff892a022477f4f3b8d9e3dc2796c6d31ea51c1625b87049e530d4c7a64f278c663cf278bc6d31e753ba63688f2c9dc31b447934ac78d9e2b1a76fc6cf1e51278636789e088ab10d422a444f886a113a768c4351dbd12ee21b84ba8ddf1b3c37746eb8d9e1baa374c6cf0dd1038e17d80e28ddb1b3c376430b85ea0c2a310c6d30c41114621a84508bc710e42f14ecf8daa3b82274c6d509d113c636a84f089d71b5427544ef8daa13ba766c2b91e65180e320860290cb22144324ec7810e058406b8f6101293b16011829502a53b0e36d8630904b02443d8c7b1113e2092664c517199139de01d8fd69caf0dbc3524e538bbe00a26f5c5130b7e3e726f4c701053901560298055065936c628985bf0b1136760178d9c8f5b209c3d647b98f72209c425849e9b4f061c3a34da58f62227c3d28d9d823201a26b6c7150a6935360248fd299a3046c2d581f2999f0124052425385020cb2125c2530032092a664c5150d4931f67748fa6902b0c44418881498b71e4c80687948fa3227c3e84c59856e405242bcf4110ad2f3e1568bce98af09dc61f4c558f4a314e44f87b098a308ec1454c4f803211c2626c43708f931260248c47805e0292622c02d06792ffe732870f1cd92f3e15082a7202a344a5d3c4151cd92b7617b8ee895b7144c2a94a3b8a0214da4e3c9c71aa205ac67d49c782ce05fc6f648eb8e061d72445c7150cc522060168277012221fe79082ec90fb00b47ea487b95b62b443b38adc90b70c5409442d585aa0cb2428c7571ad920963d28068880f0fbc20381d086e30bdc1fa8370903b06844754803803a3ea23ecc46f08da1c543ec47e784e208b23e7c5b10a6913b617b837088e30b6414c4407863210921f0c6d509d90cce20582ea81f31ec444f87a5014b046c034406d814a1f9c03680a5092a124c24680f91b42369419981b71ac6058c2468495092636840db8d6303420aac23783e11b3e1c547b243e1891a12542498da107c206dc6b181a1055611bc243819118821c2c7b243e1836e358c0d082ab08de339473b86630e22369c3aa847108da024c3db87af10ce227440187cf026e0dec8164333814a125424680f909263684036833302f23394203817d1b3d0cce0528495091a03e46d282ab09263684036846f08da0ccc672840707c2367a1d1c40d0745201615b87c9842a0a72203d01920210cce155847108de0ccc7db8d9e866711c423790190666369a07cc06d017203e21f0c71520d103e603680a50926123407c81a1037a06cc6f2881d1a92059c238846d012641343d740f9814a01b4249848d017a03e420083e102f231aa200c17902fa351a1f0c3e1080205e46a444018f92144c80c840708011f260bc8d4c880f207423787110cc6402444184070dcf209c402440782ae207417582cb016a00740a7816319ed10060bc8d4e87c302f420683e118d6332c668817f203233221f0c393081a207420083e1080e40240bf8ec6880f351c6a7816b20f2147c67b44019a92402476643e1a032353c8048ed081f301b405e80a5091a2074249847108de03e46358ccb199e0f847db8cc887c302f4238846f20323344199c7111f6903e607c80a5091a01b440e849306660f847618d491d9a1c5480443e1814a01b407c8333091a207423883e118a231547638d4d01261edc433880310460bac16580b5003e016c02c90070e263b447d8882487c3029403680f90666123440e846f10a212343888715104a311c764841b20f2147c28e83710fb50cce246881d092611c41998d4918963134766900901261c2c38887b71d9e219c2e5880305d60bb41658277016a3b2c02d80591f621e4c3ab86e68667123480c8e91091a207423783e110a103e603680bd014a123440e847108de1f2407c8c6b19923edc66740f9814a01b4246881d017a1f24249847108de0ccc052806d091a207405e87c90802101c20683ff03aa1254249847108da209442d8c4f18a63534768802d20f2024c28f87af0f6237a444e889f0fc61f3c3d280f904da3c2a42dc0a5091a40246974825891a1c2c412871510423b42412c48d1d9220862e287550f251f262068493091a1f24665901919a120761558c588f9310341ff8493091a11c440e8d491d9a3b3c804802d0b96024c385837b0f5e1ecc44e88910f9e1f244108de5030e14642aa8747041e12f406a811101e12086238846d138d2076206848d20323a4a3f3c48d1cc51f6681586628f17131c4dc433d84ee3c2a036c0a5091a01b473142579f9e0b2206dc88b0d1101b6052849509261234237846d01b601b47618ecd1b42389438a81770556102c331887d10fe227c44287df1042216c1d283a30a6e1f8c0d087d880db095c06d80a5092a12340368ec71b4a389c0bb840b18b20cf40d081c11bd21e2c3f3835905b20a6c04f8f170b061a023f3c47108da20723c5c0a5091a01b424a8da501b63b1c38990351da10cf624684951b4a316419e8ec688d73fcc521433d891a12546d287e31c4e102c0bb846d05b2) (q (ReplayFast.packedGroup 6 0x466e24084aca0db14348365199806a0ac40484ef18bda3bc28cbc88523023bfa8cac7330f2d464e2de8f9ea3233d8c7cd518f805a46360ba808ea31745dc24e5037a06e1e8a8c4c1690a1e14ca8c3c6cf0c9146166299185108612728c2c0490f5e1ecc4198f75087e13ec0345183a06e21028c0c7c5109540ae06b902aa2ff068c054517d8b5e12723f8c7f1110545ee0188f0b22f322148bbc7ad109545d63998550a2e720dc42251719c4214e2779c6611de602428b7c02d22db22148b5cf79012145a62878474a2cf0764175516585d202b48b1cefb0ff545862ee8452a2bf16f42ab515d9df645228adc01d0109456628f81d0a2af055c7f751458d8245128aac00d00d5454e38084eca2a300c488f514f8ba229d28a6c5dd0d49452e32c8474a293013c24a80a8a28f1f1487b514584860c22899c11b2265450e21a851908f9450615f8298a27f0cd4363513ba27603c289ec519090e441289dc00b00d144e606b9112a26f21b438c510183521664880513581e21f2c3d48068a05f416c87b87c510b902960178043014a1e943d187d11df640ba899c04322052db626e8b6ca26320dc3e9502b811610c402781a3002640aa897c4850ce544b608584eea257121488251298a263e4a431c15b0a2206942b5886110c61f4441b8135001610fa893c7cd10b942c610a90b085ab0b4416a512589ee07aa0e2c1c5038e0cb2891c4b707c1416e2cc905aa243446c667511f999e01247f9c4931fe544762898550a2371e946298fc0a1df00b48778ccea23308d40145117900e0c0288ac3150399444e0d291118a2204d2887c50f034604d4886cdd903d5223628781a3111903e602180f8a05b143c0d1902d0269442e00f824ea213315466740f5898e03d2883c4e50975441621a847ca20706a42cf9101a1ee43fe0f590fda09e1f0287dc061065943de24b90f6a05f068c81780a8a1f3035c07850f7835202a287ac057113943ce02784950346056c878c0a91dfa023a785c2751e1543be3d290ed98a63e42875c5970a61438e24490e2a1d30a6400c80a0a1cf185c32550e589120b1401e80a0a1c70afc05050e1811e1f2c3da50df96521f4a86ec2a50121436e10d85e2a17f1adc85f50d98356221a86bc497035602b286ac5cb0aad434e3058454a1a31b0418750cf81ae058443550cd84361812865c249049a17fc18550c98e6619d2863c441218b0b2c861c60b0cfd216641b8858a16717ec85950c185b20a7a409c497102542fe1a486eca17b008c12650bb854a09bc847d08f1a9942e61a4830aa16f3bec8298efea16b11047accf591dfd429e152826f214d42ce7b59098a1630ae412650af854a09bc856cfe9215731547e94da59b4a3fa2854c00d1de1429e7f490a58f663dd465f50a3836602d2850ccc91f25427e02187b0a13b1484352509b85b23b3284cc4850cde425e39c8727189b332462686a4988b423c62250958342424e0b08ff4a12301243d8c02d02f604643d8808ea11f31547f44813835602a237bc2b90ce5195637b88130ca9423626e8ab4a117314c04a50898e5a1a92843c48521071ccc3375081896a15fc275507984de353283bc1f501693d462fc8f50a0d31de43a2506385960ba2259c4b309d5417e2878138a0b714342994ef982423be282cc4e7021d403e286900ea0ab3d8c047505385963b32828c3f309d941362b588651071411635d8744a08720cc3d14fbf8eaa3efa820c0d702ca04d281fc70706e140f61969039820a042401450379df602a2816c7d50f8202a2815c7bd015140a635f84d2a04f1c3c33250258d3e181a80ec617089d405e13780312023010c08c8066a01f164c299500d80ae00a2804c70f0cc51e6e06b850f01121e6c16580ab0f7a1f440098fc5200f0844823479b85320a6c10883590f361f4c09c50018bca08b27fdc03104de01aa7fbc7bd0fa23fd606b81349fe713743d18833087d3dae10b8f6a9fc71a142c684458c16135c2224fdf80ba0b2c05a4fdd9ec63f3a457c50f026d206e40d88ae9faf186c2f14fd58cc611cc29a482f8a3e3eca344c82f0d113f3e0bd8092915b0c444564fc58a1e035c09c4fc1805a023a7dac7550cf53ec628888869f47010c0544f9d855a3fa27b8c2ad179d3dae2fa86130bc53d9630b867e9ec3010c0344f53808602aa7a6c05d01693d0603f84509e7b137422242698c3209a276ec7bd1d8f314c5e7c033012127660488001015522d652a856314a122ce02788ab89ba10fa452c1ab10d6228e00580a8913f16fc811489d8c2e114a44cc04f087d224602187af1df602aa447c057086a39da446c08b1f45221e0198ec6910b123424f487985562f3a43ac2ad201121ae0458f6a90631b0c268474f8a0a276236fc6cb1db91846365861089bf1b3426f46c78d8e1b7a364c6c90e9d1116218844486bf0bc41af413b811604ea099c08b026504e60458138826f022c09b443d886210f2221c431088511062188440904f18945bf4135811604d2056c08901590c061778300814f022405340a9811202a221fc431087d023e043808e8127021c0494095810e025240dc8311035204e44c88128623226418847f1904e1fc23e6c8270f991f1641387c48963227c2584475913e11d2009c89f00251fa644f87e88faf21ac3eb486f910e21ba06dc8a501b521b645288a290cf) (ReplayFast.packedGroup 6 0x2aa6289851905422aa473e82bf0a1648124ebc51304be146400c89d303a60cac19089d7168e33242ee867a968f1cbc35f855493af097c28985190032274c0e9832b06422aa40d0850b08f21a0433d90830596275c39b872f1992184c5a382a10132335c0648c8d110e31ba5a3c2a1005602644fa80910f5e3bec5a388871ac92d1e02180a693af19ec28985191f0215543c686b5168e33224e9c3f907ea0a7a4e8c9d116de274c27c89d696df13f427d8b7493a32da44e8850516dd2aa6289851904be11ec3118aa90aaa1ccc39b872f207e33040e98321065604240828cc91722086c014829d1cfa436c33c86231f021bbc0fe879499af0264164803b0199330619391e0995b12440564ca388f23fbc04c830d053a0f6481f4c8f8bda2ae25c3c3130ddd2aa647791f09407186c76848ef8a7e097c45ac6b50e3b07f43cb468b88421e5a251ce8d0356361a1afc35f0837166c1c3c48f09450d7e8fc8d8a84bf2e1c2aa91f30d861ad4349868b041e146428b8421234e106c21185150a261e3412f8679053e008c00f8219065a043c274844714922ce407389d484bf2e1c2aa91f30d7e2a3436186b50d261a2c10785190a2e10848d3841b08460ffc28a851308f219fc16582d3065a097c7f780c3018e47f414382a10c9211a48fb8a0309d222d212fc67f05962e1c2aa91f30d7e2a3436186b50d261a2c10785190a2e10848d3841b08460ffc289825f042a0a74150835f0e3a0e1c47749f599fa035c75548efa3de3b6a38ec2a10c8e1924547826b23ce0b9c22b87fd0ff61ffc6298efb1eea23bc5e7871c91df27d4017806b11de01240b08d2c93eb31ec77f90d7198123be017806b012a0124696435f841e146428b8421234e108c20d8b8723e61a2c2aa86bf0d6a1b0c546825f042a0a74150867f05960ffc289835f0c8e192413591e705ce115c3fd8efb1b363bfc6c7435f841e146428b8421234e108c20d8b8723e61a2c2aa86bf0d6a1b0c546825f042a0a7415086930cfe0b4c19682cb07fe144c29388ef14062a3c146835f04ee335c6568c8313ea323a547c03b010232f2501c67f059614648fb8a7d14050e1e10a829d054219fc169832d059611ec0648055007600a465e810701023b4445a425f8cfe0b4c165820f0a32145c8d385150a26149c164829d003e097c2748453155243d404082c9070e2a3c68e4387841e146428b91a70a26149c477835f070e09c46be8dc10356397a554c2c9019a0a1c22b8aa91a3a328c4774d1d9a262882554c2c915522a3c651c35f04ee09c46514a8f951e344e15682a70556344a554c2c911de2a3c1538d1c951f26f40738ae491df23bc6f94a8d88f219ba537c6ab227d297e3148a5e870f2a343148a8e86bf2b645378a0f154a2aa437c86ad070e04c41af471d99ea3184024802f00d62c94173435f8e3a0d7c40bc817114148166e88d8d1a6a480e86c8e9c9d5733f46948ce91b06355a6c9cdd71a763aac86c8d92a4031b4c368867aa3ff127c237848f0cc217b46bd51fd88f2028400c829ca3f7059c04951f98922127a8fbc05f08a547d602191a0a3e72e1c2aa91f18a2a134275ecebd1ba547be06b91ef1a4233846c18d32a3df2f3c8a5c7b71f4a0baa7f5cd8d23c63a7276dcdd1190e3c8c6794ecb88f60c840318fac9d7b39ac74f8d831b1d39f6122812c97e71e0433d4bed97e62fc45f68ddf89ba37762cd8b689b5718e43774d6781ae21aa4fac1ab02c627d25a3c6130ddd280e6b38b471bbd27d650189f3070227d2477cedb1cfa37746d548b58a3222d44774da39cc6368c7658ddd81ae360e0b1886a91df23bc53e8ddd168f0bac8b18efe95233bec77f4a7b835629ea53ecb43149204c454148ef9aca29f46c148b58a32144c45a88ef1afe29f60b18a48916b370c53d8a7d0bda36dc6e78805116a05e46794a7d974a2d1c1c08b3e91df3af44774a7b952229ec1c08a7c91df0224289850b1cc6124473390d703561ef45488a8b11de452a75ec16314c628b41c08a3290d7435c77a886a97230a7c7f582f919912e2e33c878c970f083c29f872f0f0e1df433d8ebd13bf277c3a78b85970a13ec27b8b8a970b2e1c2808b908e9f140c3a784fd170947b631a8f1698733bfc61c90cf17d9097e23d8023003e0064087825ea3d7184c66451e980aa02128f3c2c9050603328f2cabb16f618ac5bf4ebd8da6145428984eb0642332430d84e89b373af46ef90d71b35478e24b8f5321ae32328f0c31d07f23fac66451df8a2e146416c91dd207e02e47d051dd841e469c3ed51db898e47428ecc185237d475e0d08588a3ab228c09a51d382d2143c09a51d182f646d478f8532a39f3dec7c844758a1a123c23a51cd8b2215528e5c4911f45156e02784408aab155423c855aa393169c24e40a582b202928e3c15b055a024a7d5cfab012941062879040a38b0afc14e51c3898e403a8e0c0431ea60b7c7e951bf88f246f61b391bb82a646e6011829ca36f210c62991b5806605ec04751b3809210fa8d8c36702a546be32289e09eb7111c7ad83290c41097e0148fad04be0cb28d6c6ff08f946ae1f486c8a1eb116c87a51a98f2a1e4c35889e09de700d42f68ef2a34f0fac27651a58d7a1c04276831507e63b3418451a387be105a34bc68b0d2e13428d0c491093e4604055519f8dfa1d728cec01508a5))) (q (ReplayFast.packedGroup 6 0x2bc2a08289052a274455a8239053a0ae41508543151a144c28c8541032606444f082cb02ae11e45e984ad019208143cb863f051603944d78d731afe2fc46c649af8bca0a2c01980950f6e1ebc7d287ef1df626bc24b89d71ea6321a4d7ce671d3a390413882e7045e0e341ba8aaa81cb146428989f5189626bc07285190a26346c6b38cee81cb09c417f80e4935f14642898d271ace33c2072ca9f154e26bc54e8aa106f60394693886b19e1312e66f8cdd17e30bfc1388a9f154e0dec54e4bd3951a144c28c89d113c20b2c5f88bc31782337c6258cdc9787144c28c8bd3178633c46778c4b99920bfc2f98c4b13e92f4e28985191ace2f4c6938d1b1992035c17f85f31d56312e1388aa5167202041454bf1951a0b2c5f88c4b0be62f846644c4b9b1a024c3db8fa505d209c46b94bf1951a179428c8c4b18d2398c6dd8bf1006a332417f80950be61edc6f387ef04e208ba634cc4b18d2125c63ec7b9012531be2f98cc898d314642898dce989700cc54682cb13ae179428980950f6e314c3f7884323f2398c72a8c4b05fe332411785f304e2368a4ebd0d710d61ef4002908a93a31b5436789de847301e40c9854305120a544f082cb08f611e428c8191015e055c28a85130a162ad414e82a1059208e412289d713a212b406482050f2e18fc377831901c600a40208edb14f6024c3d787b31df63dd461c8fd304ee3faa61ccc7b21b232d253dcd211a6629ec6704bed9d7a035c6e94b8781ae3b6a4e8c289052a01e40c88193156a0a741648239048a0a8416b82cb08f61464057854302ae145410280cd0f2e274458e8b8718d20c640718029008230e45f68c6f01ae336a637d1a11a5d30e604987af1df630e403680aa98d31464289850b08f6015401480d517da30e403680930f5e314c77d88431dfe127c6c94c39812601b46298843093e361a5f6c5190a2633845f6886b19ee465c67a4bed9a92465c69f4b1d8a2a14642898f6b0c7e33242748bed163a2ade0198ab696df18fc4ef4467820e00a211cc289052a01e40c88193156a0a7416482a10a86278428c80af0a82119c11c824f002a00ac5b790db0cf208143c94b6f859606442a1815719922dbc5c5c2050f2d2dbe18985150a32144c377832108f213ac5b786170c7212b45f68ab716392dbe22a8ab717862c765e98d6717812ade04a87af1df63bdc61c8be084730b4c28a851308f608e455b8cc906420c4c7658fad051a185c58e864509d6113a58ec6470892277a55bc2d31ed6436c7c48b8a88cf0a2403c819103262ad414e82c90a8627842338a02956b0be410d8cc89407085401d824e93c3202418583490f2d274601d85150a3211ec02b888f1f5a038c0838a031991119e141807900760a2414a854308ce436c4f08b8a88cf11ec66480711f590a5611e8b908513146428b80790326150c56e91a70f2502be16c9077003e0a7c17b8c7c80f3145c28c807905b208f405791df23ba1ccc546903f168e2e42057c0790212145428c847b08421cdc15a82bb041e155406080bd015e06840dc82890d860f4c071803f052a00a2144c2bb056a0af416c823d054214542898b9105ee33242758b6b16de0a2c233828904be274455b8d3b1a92346426e827515692ade634859b163a2adc1718b4a98d3346c8bd8d3e93a331b46348ddf18d50a2628a851309d62dac5b782890a262dbc33f85dd13a12aa62338ccd19aa377c66142898a2a144c2758b6b15520a225b7c6130cfd0a2601685190a26142c1444b6b8c361152554c5130a2a13c4311828b08ce188c0968aa91cfe3a3413b908c955345bc71d8e871d0617b42cd8b7093a3119c65b8cb9196a326465784dd0bda2daa46bc0491b391c763ea87b501290a2612f80910512314c42188870836379a144c8871be1097e2338d571a8213746ee8d4a847b1b4c368868482130b6428a851905320a6c00f82f9043602d40fe903f0e6e0f642aa86c319923cd4367879080f31464289825f1f0201e40848289207e108439b83d911ae155411e86c306190a2608480790a26146412f8f81053a0a6c17c82150432086c16b828903a60cac664872f0dc21c7245ac8b51a2623be15482a51c7122d66898d2b0546347a084c0790a26146412f810911de22d44eb48ef8a26146412f807902123e0400c8239053e0b4c03b828682133e0423d903f07ea0a5415a81d306520424082828700ee00a203cc25f0a32144c23d807913a223bc1fa82952072074a477c9d100f2097c4eb872f11de15524ebc5190a2611ec66081d3065604240828b91052200a24e8c07904be146428988d7207e0a7414d82f904360b5c0e9832b199222d639788b50aa9235e28c851308f6108439b83d907aa155417a86c307ea074c1958109020a235c66440798a26146412f8f810032274c0e98079053a40fc210873707b215543618ca3061a00ec12389d1019901e604c8aa904be144c28c801913a6074c0858f8113ae108439b855500f22746195832108f212b43cb86b51b56436c66440798a2a033403c84d10d6a27424ebc0991552275c12f85130a3200644e981d302160cac1908479207e0a7c841867905923b4486d803b19921cbc2aa86b50c9211944e84aa984be144c28c801913a6074c19583211f0209145a38cc90bba2aa42f9867f05262dbc04c82c896df108439b830d07a5) (q (ReplayFast.packedGroup 6 0xd9c14e4cbd80921102651c2ad0121323620a89c298d311bc158866098970ab47f04c39805a05d48904bf1821613aa5f6c5fb0ce12f4e29a905510b92f0e07084ba978312045dfc5c109592ed62da8b0182362c042524bb38e6a19c25d8c5130b7a45d24e9c9d303a12ebe02f90fa972300cc0478b8b9ef222125c3c07d1f152d3603f82010249284e17f82a314252cb6104807f02492c862898586963b059c4524b0b808e203a57ecb0b0a062bf258cccbd0591270e2db81f290b7216c4e180e916312c6e7bd808e9633039c59649cb808636724e1c9c31329264e08a82ff1325270e4e180ed13952c068bb8c3e95db01742284ae982060f8256fc223044a0e9255bc04309222aa68c58068953f00548854a398882285e8b9849e942b12344d7c5b5093923be011824e90d7125444c485b932a28a40758a38905b124424e47498e921eca3c8c1ab1f451c760bc86e3855e025230ecd731b1e17b46c644f1890e0654050435f89d6277a195c38f072a0e0c59141098212097c5098375142d0a56019802f18c9097e084837906fe2b82122c043206e01aa11ec0d700661c7409c4109942a2b7c1c58ae882030bdc17a89ae81cb03945798ae706ea2bb2072c0e515d20e0457040e586f60e3456f40af8556398203cc0af16021cbc37180791ed61e4203cc6e3042a2c0439b872f065602bc07280790222145428c85130a1611ec08080c9240203041048cc90f2a2b7414a829d059619e415090db048a21ac0718029008204246998ce11db634845c38d82821300cc5e787b31eea01a4477410180f2082403c8b010e6e1cbc58c86e30656150c29f80af01ca044428a85190a262a7c06682d9021208f455b80b50542332430e85dd0c360104080887709e2118c1af825f105a216a12fc25f15522096016882496331464289903f19820a5416c8b1c953f047c03780e3153d1b8e58087370e5e0cac39985170a320b24371920115692a8656e86808dc71b8c14c482d85c62af23fcc7f91059216e5a88b4d0c562ab21afcb19164213d458d432b81862c0439b80790a2e146419584ed064a216a195cb010e5e039403c8295065619e410487948657144c28c807916021cbc14a82d90a8647f414882cb08f203947f7873315420a8406187370a7e1c2c057851508f60cac66490db0bca026443580e3005201041af8cb1234231ea1afc86b13ae0d44767835f1c7a09bc55e4b1d81fe074a1afc2d905962fb43328f8d10920d7a195c32b063604a2580c07901ca08243cb4ab78a322e444facadd0d0921ae23d80fd820203f40144791a4023322371c2d7059213b414e46a1a0a20a72057c69305ee0a5416c82f9053a1a8418f80e500f211e405782890dc612b4064845704123b2c3cb82450e66181a371c69305ee0a5416c82cb0dc630445f0804313e91b8e34982f905ee0a7435080af05120a8414a82d90596145428c85130a161b8c06190f509a227446028bc702f22ada371c2a1177e2ec45d990d901ae2ebc43582bb02c62ed2057c69305ee0be414e831306420bd417d80790dc604a428a80af0f212b0e24880aa9557010c7c280aa8f23030c3c882c89543082406387970e6e0b2253dc313064204a24fad1a117c1275e16982d7065927460c987370aa926be0c984210e6e0f4a45ac27115a50a2630082b90c090396072851505121e460c9873709a21552144c0e500f20d543678ab50a2e146423d82890322030c0948ac3064a04042768029013247f2144c35506161bbc28a85131d9e1b3c55a8519051218fc319867f089e19ec56e829d116a0b643c88cc8916b3dac2f982c88f230a84319867b0ef219fc16584790c7e12b436785150f220b2458e84d102ae15523c8c5150a32144c2fd84d10aaa055c55b8bc317810a261858ab50512332417d82f706420a7409480af05921b8e3998a8c8513184c86d40e580f21cbc35a82010aa902be54f8075140501e628c85130a1601e42a081930a86064405780e5051203240fa82050f2e1e4c37086e30d6e1acc56e8a8d1f420b2c169828d0f2226bc65e82a1005622d453d8cf2916b02443d788b51e4623be61c8eda916b3bec45a8d6523c637c245ad2031b191e4645a82c9137a2c040758ae48513039434785190a2e01e40c98191015e150c28a828913ea23bc15689d71f422b7427687910d0a0c9419180cd0dc218840718057153e27424ebc07902ae27d447782ad01261edc7d2828901ca146428b8193015e150c16582d709da275c10a829d154240cc3cb4aa1855a024c3db8fa50d6e1acc174826b19ae32f24ebc079032614644fa88ef055a0a2407280af0a862e2c37089d691df146403c8193015e0a2447782cb0a262fb2477c9f50512039434785190a2e01e40c98191015e150c28a8fa115ba13b43c88685064a0c8c06686e10c42038c44788ef13ad27d628c80790326064405781570a2627d254fc47b1ced2a76420849e93eb34bc4fa859b1a6527d667084910942210467988a51a6527862f68d3493af055c28c851313a2024c3d78d8f1d3e22946e949d182ae146428980930f6e314c7c6884313a247e48ff8d8c93a3361c04987af1b963a34452cef71df6125c45247d58faa211a4d7c2151e66094412582d300760a323c8cadd234e1e42144c0e500f2150c54686b3171508e613882ff045d039628c80790326) (ReplayFast.packedGroup 6 0x94a96fc51f03820b6405a801d0042053c04e847ca5bb05bc0f9429786ce0ad414b52db834a14442b551bfa5b60bb2832c2bb06ce06248df91fd20ca028296dcf730ff94b6628c8150a5af1c1444752d587de10920a3c3f5028e0732969c41505d94b460bb859919be215c68352cf80a201742324db382c205b40bd8db2a233091c88c50bd802e42f2966c2f505f20942965c50f02d214d2458c1c1116202d2964c4790ce94b1e36986d500ba1152703c17b02f2381a8b5d16b093d38c62ca85ad1c6138b60bd8e2ca58b1b4c22a52c382ea416a960c4850cdd4afe247851110214af628881a5026d4aee17d82f702a53b562d185b91da94ae60d0874d0add4ade10a86a0a56b1afc268509d8a464272959c161011d4ac662992aca533121494c52af88f219da956c843070d4aae00d802704914aa6181824aa54f1a3434c8604a54b1b54085832ca5470f4409e83d8a5231cd48cf51878da6461a93fc29d1a824332620c4850e7e064c62052438d721812887c0ff024d08e601b8238a0571254815502d82be40b273bc15f221d218e249886293b312444ec4da382d239da21fc493087d33d624a8cf48657125c6d1425f8656097a86cc48d22f93ede28890d8847b058411e4ef385623bca043c0871f6d47ee0179290839f0cd40e748b3892a22ca66ec02d19b9416615991fa8e9f04443a74ecb863e3b2a03cc5cb00f112c602f9058886710cc258522f857249fa1b0c2bd06c1486619a92429cfb00ec73e455b892a156a66bc2b519ad27462e589d0a34b0ecc8d2482f836e20ba7e2c1651f890efe2439218877b0ef49174309877e0c22382c6d50e093ca63598f28a54312148a1529f8a32061c2ab529d882a0baa94dc5b510594a6639f8676a457121491552978a1a15aa8dcc3672372053294acf570add0bce360860085e30bcc178905e93cf279c33d52938b5a1282948c2f305de4a3e08a80eea51b00b46d2528b8b8e12b2944c7851e754a1e2468cbca50b06dc28f8185029d0d861b0829aa507002c3ef87a701e14a062cf84dd092615aa93fc03b0506085493ec5fb049949ee1aa86eca4f30ab493bd17d1ef2488a93ac491239149ce2da91468fab206c3ea9138a4e3009c14c526f8a7611f240dc48f103549b602190f69143143429a47a18f42228438d4e1d886e387289cc159227149ae1628676a4d33e6c3d687cd2275499e08a90f982b243e2932c6b50dd1498e8258f730a6611cc3305261a3de3bfa92fcd1d0f454976006822ca4b701046ce525990761eb46ce52578a2616fc44c5255809222aa929c0490f5e20cc4555251a2ee32fa927c02f023244ea8c8c5a7236a05ec2639190a49b04544c7503f84ea478a434c149207d206e2d1849c8df706a424b85990a1a21a2364c49122f91a86350829887cb0f9437d835b10361b220e7d243039e29ba455c4931155492e37c871aa4931b0c7c352478d5218ac19fc33f0d8d491608581d2a4871aac180430986861af418452418f0e0d3c784523f832648d291ec6b10dd148ee31c867aa473460486b52378b7e083a73bc50f1cee3d7c04952358e6e155a88dc02d0086446c035489d88ae2272919c6b706921bba918c3490d6e0c2268ec4951a3948be3618808a45b1cd433a522b8e7e19d27bbc435086e2ba25f3c34f0f023dda101c34d04062f9a914c2cb05353c861768f21012521a6434856aa44f0f042145225881a1c4c3ba522382ea024a910c03b060609fc124521f85d20cdc175521d9cd60aa469b521b857613c290cc19523bd485e0c580a0a1bb00d486e5215854240527f5c491008609dc7f5521385963af2908d0151b1d483e39e86a49fa314640c68fd0a41b0cb416a8361052d482e13782a505d9482628d85869b5f1ecc7ba8dae96170114585520780ba00a2902c30305020922901c179012947fe1518d12a3e709bc03351ef859641f2841d083053d479e7ba8d9c8f23125c3c851e3806241528b1d16305d1477e01e91dea3c30aec05051df858202828eec115081607ca8ebc2e103dd3c060b88f00a2eb0d44143501b8092406a8b7c329050d406e80d8884a28f045c0f5513fa36a34da1cec4d708a904ce06b87a70fa241cc077813303ba0e72890c359100938867108534a1db43b4252510b8b4e131c5b141a78096069c0545037a06e01a287dc043188d43b6876884296a31dac5a84f0b80623c2a863c05708a521a643487c50151423614b802302a5420e1fb8684a0ab1244021849f203745dc0354feb893e45dc7e94fa3910a45dc6a64f8b910a3e264228f75188d3e162878886814f068c0f787df0fba1f4477d80ad014e11b400581349db703740d8814e9da305dc6834ebd856a3cca755c05d113939f613d8213049139de0b481349cbf14d471ccf1f012537ce1618cd69bcf17fc2fb86a49bbf3dec8da4ddd83fe02d21c3c595070d06be24f81af094936ae23c86729b4706a41224d9b80ba186c2294d93840e43926c1c367053535f6291836b2035226624a88989acb17fc2fb8cc89a830ae43e44d3f890a207c69dc8eb08f934ae2fd8d278912347e16286729a3b013c77d8833218e02aa68dc3070d49344e20582ec99eb22cc0279147107510fe02484dd209a10fa677c50f02be04d266fc1770b3214346b64cdd82e6025244cc8331df6013c44c80a909ae475a66bc2151983))))) (q (q (q (ReplayFast.packedGroup 6 0x4f7a9f6c0ab1df621048e453e785ee35021ebc2f705ea1cfc0c983d6a6533b1c42149d9908621046298efb13b101ee8d0800126d901d603d80750051263e4c7849927ea033a926c2a127c9417615e93e4931f4fcc4c793ed17f230ac605848d016e2f849f2905d009e0aec0548c050f863e949948146931f4fec926809b131d49369f993fc931f0c841898123063e0a1c5fc8c01177209bc9268115182e263c9f3815917d14ff6189831f27f60a1c1908bf9185630045dc82a704de048c08a89aca7f70bdc4025159831245629fcc15924e549360b8924ca7ef00bc51ec2772035077e9fb81df03ae28f29fbc9cd03b626529fac2f705f24302994c2cb26514fce17c82f723894fc62398536a5774aec9f7c8410d914fb601c900ca5773bec77b88a2a2b30c7419082f705f605348ac92baa2bb45743d7505d85ee0bec0d081a303522fa482e8c1ca7d716d487653c7891a4f1a9f4c0331635403617c82fb086a40329f3c18b27bd3e2624680491f1245f2521ca43070228c28f3d1e710894f9617c82f705394f8e1638f94a7c3035c81653df8a324aea9eec09b033d4f6e2fc90a0a7b3046c9ebc275187d4f563ee81eaa7a71b0435253d182e234c29e7c12513214f3618285fd049526be0b989af012531be2fc8c6ea55b1ddc429884688eb11d49564f8b80923e2a924c34724914f2e0e080b4a7933c74423917ca78f00b48c54ed5890a3b529e2c1a51f614f0e3828746a31716d48c553c18a3e07040a747cf8a1e057c3e753bf86ce067a846c17d0e2a14e2456c519031a4232204c409115928567c88c53108628527e7c17b1f9e470e78f91c2a77b314c421881a8dc7059c01a86e2a777211c1c353b9935e0242485c903044a242a9dbc03702de0bfc077535d806600dc68a51cf8b6a473a426c62d109a2112921c43908ee19d492186729b8f05846e34f498d223d22907c5430ced3b5639f935c943f1cdc9ae472b8e56483a50ec5af1da927c650f89f10ac628729dacb7f16fa18a455d4c8582f2058464253b38d7e132c34f86049147068c4518ceea763015c22c8450a75f123424e53ad81c2054a846c36721194eae1b38154a37b14640c991bca75305a445253a79bd21a829d2d10508c928ae1c68a2aa74716ec9b953a1834a358a8c2c48d23090e866a0821506b219d4124870b05fa0e829cfc497206d2b6e2dd8ada9ce7125424b8e72a73b146c2c7539b88b611424d7cc53108626ba9cccdab0a423d429cbc4f310d54e561f88680a7270bd417c8248a7233c2437686b50ab14e3e22b928aa6930bd49a4538d8f5a3d826f1c17f02ce378a9c5c617203a47dc33d89e709d61a6c3ae5389892e20429c1c61b21b517d62fa9382a70f0074228538587660a729c1c61521b54e065d784e708a94dfe2e4847f0aad4df60bc8e7aa6f705e47365037808640da9bcc50d0a614dde17a82f7079d4dd62398530a1cf115c87353738a26226262acfe918aa3d829b8c44713bd4dbe36786d10f294db6248916aa6d706dc0c283671fd94da641988b2a6cf42740aa53658f7e20dc459536382ea1f3a9b0c15b034a0a5a9afc2d921851f3e38787cea6bb14640c68556a51711fc945511da58e30da372c47f0b76447216dc05d037a071c9a182db0dc94d6e56e87da8e9309bc3a490dca5db167c976512589e644929acc15b03d522862cc88a09163147c45852d9830e4b629abc421030a083a7d5c17b0e1e3eaa9a9d35305314d5620a81f2a6a70d9c16453518c5629729a7c15b22254d3635c8606a697064c2aa534986860cb23dcc7b9179d4ca617b82f9053d200e0d98803265103c608c816501e14d1e2df851319251b9630b8f6b0b7e144c27384e10b161d6435285fd0dc94d168908fc4a68706f405a53418cf2192299fd0410fc63f1299ec4d703424a5a99dcc591c954ce620d9337a2e622aa99ace1f09354cce36a86d10b194cc615587150cc94cbe0de901893eb0b6410a89f520291b9619682530dca1922996c71502d614d2995cadd1f414ca60d98da6a493492418586bd0aa94c9e70f8664a64b0fb42134e29881a38a2970c71525c14c8e6ec92eaa6431f4489c4e79834a39e489c47e383421f8a98fc11725b94c76827880093eb0ad44fa829ea367135c8d9531b834a14442b75319890e207a98bc45108aa185c234518ba316333a98ac61f08a94ae623484529fbf0b647d392b901692ae62348ab883e33f7c0f85155a2aa08a2989c2ab1a25457e289915ea623185c22a530fa3de051a7ddc03d056e3eea986c2ab0e2a3f560bb8fd4a6171d6438453098cf2115295fc08b257d4c1e36886d319114c163a68684a00b008c06a9004a607102c0ae92e50a0207a2980c3c7049d0fbe1f783c108494bfe3aa85bd0f294bf61c681ce81bb037401452fb85ea0be412752f9800a33ba97bc49f1fca0ba297ac0511f514bce26e843ca5e30c8c0e652ef84fe09ec19652ed89ba4b6a54dc2e505c22a6a199c0ff0659051e1558332820b04140a352eb834a4b92974c2b520294b9e2d18e2a9fbf06847ef52e582ba341a0e3c1c725c70b747a6488b8556222a7fac1591fe94016802813a8a67143c29952e183e6215c29c50e9890e065415d90e8a37f46fc3325217890e062c7f7453382be14ca2d2c487242d09a610c8268852f10542d281ee84fb085414b425384fa) (q (ReplayFast.packedGroup 6 0x295c529862b1415209e4138b7a9c5712243374b678b3638aa5b1cb630a5614bc5bb4b6396c614b45b34217842e1a92a46d48f291a38340ae8dcca91f39946e1815f1c0552360bb816b1b59522e0a6948980460a7aa43cabf0a5e2b429a4c4790b15271e4e38e6684c70fb4131934894d31d9c5344a5b94ae29643b08a5aa62b018498a4e7b8eda298a091c20900fe048a6e3c213049933c623b847b0aa520364068cf102f6371a678c80d19e134a6694817b1cf5521636786d10f192df65be8bff1cd52df638987111d31291e5228a4b0a52291a52fca6114be283a413c82716f92b5656a8984a9070d1c093480d82f2058c4064ad58c562402313cad50c4e2e8aa40c52f0a5a254a8d3c701234d51fe0bd81791cc9487622383e0a2df487415582ad1a412e1e1a88b8700fa45ba078c02f098e03c28b9c88522e621aa9eac159034622949ea51cf8922473aa3ecef70fba451a07cc02d01f151ee0d485990a1a4132965c48d27d128ee2878a3b25954a0e8c08ac2a20706a48819283228d51e60c590e2a73f06a49cf545d892a5172a3bc9e7233d463e15c8d41042a19cc33a85ff0bee4e9c3808e1d0d4a148423e50b5809e125485a46e98dd23b7c358866e8387463c0ba81c2a7df12440d180a91df64fbaa3ad12d0e0a13a425a8154a2e3055c87151558b5e45c48be51378d5629bc3ffd137112908be01887fd0ffe1fa47ba9154845700c40334007845e001c11554738e0e1a82655ccd31956327a669c27104de334aa38c5ed1d2d51bea368e108af715ec8964df18d3e1a642924ba18352068c6f84ad597422b4c3128ad4974318ac3148ba0a8db384c9d7c5ed1bed11363828029089a043427753ab85760a6295dc49125754ace8a49181275d49a60dd81bf25dd447e62988431edf169c2524f318d0219ec1328620906f1efc41b92549deb00b488f4b23a19e3bd43c84b0f8252083a583d18f0f662ca47ba811502da131c89d4b0583424eaa579c4c713b52b9e0b89268955301245544ae18352451a53cc5bb09591d2e35d874a94e70a7c011815485bb0b7405a439b9eea2ca489d438f871e29cc1cd8395166529ce1c78af307322b821c7c38f07260e2c57347198df21c6440b8f6e870b0e5c1c28b228acf083421245638ac62c1453a8567161d158e2b18a730ac229e22b1c5630aca2c1a595c37707220e245954bada5663cc45d68b60a8d70c5c194812aa8d306440685467a1ee460440d543580ba506e9a180d29e1b00c47864c97992e4b9e1378cab84ee390a64bccab04e2325a886c1a522194ace3a69434a4b31da492c50d5890a43521f7c033256509a6169826883ef07dc1f751b983aa4b9a718c2bd23712e162d78e308e9f1d3c5c24fd78bee3f5a9e6c48928354d1e14093cca24706fc9a34107820e448a3cdc1650f3521f6045887c826705bc099513b805e44eaa32c115220103e607c918e9eff169c7bf54638ea219ea55bc02f0b4e046455b5461805a46147e0518b891a462a9cbc833272d517e8f78ac2a8bb013c3aa90b58d0219ec165860b2169516e1658f64a85b1244a165337892601242cd93369023125c0448efb1022003c87b510da272168c0ac811522193de67bc9274a8b30b640e09410a8af480424082151a820ae433a86730d721c049d38e1d1e1d5156019936ca8a70a948b540f582e203d2a28d1ef232d508e421942310814f6e2f993da9faf085c7eb544f890e06447f7544d84de2ed2a25d1ef23415126156936ca88f09dc5da544584de406a554c48d155149a601785a7023249a2a21c67b13ce23aaa20c5cd095950fe22b84ac9387105408d89c28f930ad43e4543d906621aaa1dc3ab05394c06980824ca873278468a5437898e34c2a1acf31286a2eb63b48baca86b1d845af4bad8ede2eb292cc7610ece2d5a8b1d1630155451e2cf9146a20305c488050418356410477a9148a38746d40bd91c2a05f012492c92549ec74b0c0ba902f10ba00047b1918ca86714342cd91daa66f4cdc24e54318066424c7af92b2a85f3dd44e5542d8b3612748b988b2a1ab1ccc86a53bb9e3a4eeaa15c40f03e550a616384f0a84f0b2c8fa5425802e438a934c4c724d1508e3e88efb114550860db8da6a83f07042c5514d8a3614743aa86750ce619ec396914ca83b16bc8be884320963dcc986541b858e48b29b1c2ad24461edc3da8f8d1e3a40242399362a21300b48848ca2a61315fc984541982d23f02a0bc5e5057a19c2a0ac02d0129504e0c491de976312145d8541180a202d22f0c2610bc2188297ec1a32291413624b84dd209a21aa518c76f25f91a8e15482a51c651a4e35186930995097e2638e648213042412f8a31144e0ddc5144a3187120df45184cf19a4a0594678540f86520c5c0944e2d85b23d92687d40f1c5a343aa07c17102da354aa06c57508f9502e01d824d068a4bbc02a80dca1931214864540982d2023a9aac5b126a9501e25b810701c5501601a936ca80701742294f5398563d4c9f98bc6812f0c7c18993ff012e17ec1465207831e43927a9d24d185600cc7a9936d17c13d4e9f38c01179e1ecc7ba808d1ea62ee401f920720f2302a7a9c0bd131d0be62488f52812f0be417a82c521ca025c12854018e7e4d2a9ffc2f905ea00f4162824887af0b0c1eb53fd84de3c92903c2f905f610d490353df830e) (ReplayFast.packedGroup 6 0x1d40945515827a0fd48a9551386961092a88c221039d33e6289855690332ebc22a47d784ee09121aec2b119f10606098852d06ba206415887d70301543e07680e91179076e09881db1b5954361588d0502b233caa44d48902a5542e1a786ec9e0b0824782550986860eec21352d59eda4b52a83c67b04ca1a02a82cb4f17020dec5a1471d806a1c72a81c5e10c4210e401454238922508c2504c4b8e1e16b462554719d3251c471f55018e4219ba790c40b02e63c82a7fc5ad266a409a91cd239070d31362429201189953f61619298a9f7169ca7cc4911ef9312e62594f2a6e71f246f35235972a2e5c3b78b529b83172c91a42b1856248fc6e04f7b9ef6437291fd373173e05b40b08dad006605e4a7c85cb1ba6370c6518c531086106c0d7923f1b9d53e66e98dd51946402e629900aa9ef123c2d094f2a9eb0ab48b554f39ef6328aa13c42110414e8e6379086a6e705840bc8dc305b62e7a6dac4850ce9209615e8298856305841588c8702da05840648dac85b70af491542b1973e05b40b08dad02f20b6c6da8dcb0b92046401982b1104a37248178f611b9e4dcc3d14b9d8daa1b4c227482588fe370c15a91050a263ccc6e782cb092e2aaa158cb9f02f205840b68dad05b636d46e5847f0b9200cc1588825220a14546e1873f057a2e749a5482582323d843d18dc9205e4e8c6e742b182c236d402181191ba636dc15888249b8305846e54db585b605b40b08dad1b9603046af4c5588ae466a5cfc161173d0b6e0b082db173f05ec6e64b9da56a4aba5accb9d173e1dbc5ac42db82321264032816d02c236b40198db518aa024441287b318a646140208f75108630fc853827717d636dc6af8dc917d2374498b82db0836373a6dac16102f20a8485382ad1b8239ac6da909b1d9a509c6ae4dc1a9e648ac6e054f3a02a3ccc16591f51abd074618c831503a153c6333847ca9df1cd415e8674a9db14846f3543ba8760282a75c3430696093a662c027198953a61f6829ea9cf11dc16394e5a9ba19d21d8c3b10539518e21c84370bfa18d4a3186a4a9c71aec26554e18e421cb470e54df8c6619eaa6ec7290e763872875c50d0e1e43aa168c21905a20a62a6dc2bf05b20a6414d801f004e02d44348ff6a9b30c8c18a828c97e3121c05045818b022fc2718c1851c61535e1da8676a9ab1204374523f8a2648fa8c1c0012305142608b8508a31700c48c554d38ade0b2c3a6868088b7015c22d8084a9a345dc80854cf85b250d26cdc4691b35533625a857f0a49532e9d38674a30345248c088849fef122423e435d8df20d727afc34b04b60a1a65fc27720a92fd63c881ab0a223fda078ccbf0f8e03c2457c8af055a384a3e4c3690f9122be15482a505422fd44578f5e9bbf16546ef54c989c211527afd3e51c1637dc7018bfd1a8217fc2fb8cd706d20d646d68de71c3a3d7c1f787af1dee3f147c98e0c9ebf2ff428d8cc91c1e50cc70648af85424f945fa82a9054a12046fb8f331a8217fc2fb82cb06b2380c5fe8cd706d236b46f38e1d1bfe383c23e8cc91c1a22bc84d8d6a915f05a486b81ab0f7a1f444574dff8a3611f26f9c4810bf24e2433a4d69896a379a5fac2a1054a44bc6f98dfd17ea19dc24091911bf52fd615082a5055244bc6f98dfd1c061c2c39a8e0117ea360c7af8dac97eb37cc15282a1055244bc7018dfd0e6a38049f28bf50e761c2c019817b1ebe36b41b3829d0046086c9b381a10596023c3d787b51df63c748368dff038235a493080ad092237ea7afc17b0066143c2d48bd29be70a84154912f1c0637cc6d68d4106b238347e28f5f07dd531e35e830aa4c312043394453857e2a4a030c0610c3e114a757ceaf0935403e4208efb24c114c6286900f072614c2a62c48d09ba166c2b554c3a9560242a60c5a71ef952fe07e8126a4bf012492f806aa97b16b425253898e521a92937c5d1051e1762044c08927113c0e17783df1e0652d22a4c54924dd52ee1fd86fd233e1d148948742a9731de48cf54b7869e1baa81ec3f920790cce1fc8332a96b1ab41c68300a4f71ad493d54b387963cfa85cc20727b91ade35b90b888cf1adc1a4830c821b043423354b1958e10b43588792a2a70ee48a954af88b212b22a3c547099552b62a284ca9cef035c73b54ab9a3a1ebaa54c50f23b5529e286859517a5316e3aa8c5aa94b08145af52b981ae03c253cc47f14f1408e02e92b8956316fc0de9022912322447f4487b956221ec3b2876f0ee22e72a51c4bd24cd4a5e2cc9296902f0f842c6471b881a0baa1adc35b102e1c6a117c399045d1ee624687b8a943123c8b5549f8922458a7abc48f0b4212847ab856aa93b1244a4dc02d22d552662d685b11c15525e2bf88eaa92b34dc0b68e12a92710dc23b855709a539ee52a8e7b14c1521e560852f15b14f465278a550a52298a562cac527a23412568cdb315a233e40ac8d0a9c6f1c0c7894dc799e605946984ced8076371a5b1c1711c6d291e5b18a4695a305c46764ac582f605b47064a118412520a505c483014128265088a0b0a5a14a45044a11958a2b442958a109417521c505549188f600a2a47c03909e1371e13d8dc694cf05940b08d5487c74d2433b435d87c60d72511ca0714460b7c50c48e191c200a252bd349095904ae032812a8ec71db43b18a6694a738342d18e8a8c57))) (q (ReplayFast.packedGroup 6 0x13e457489489187230c282894e958f006c0108ac70de2021287ec07f21f7045c46850cf85b219fa555c02d155542168428d06a0db10d474448cb919634e280dc3b905393fb6172894d0c8624027bfc3b1049130c607689349197232c74980c511963a4c61880bb1b2130c665d842f1c2a10d4744849508f6009401780a5022a375481b81a1029e062c74d8125099a131c4624bd7a1b22114483cf7521f50dde1bb890706fa24521bbc37706ea240a4a5c1a11f51232e217898f12962f5c4658c3129cd2f5e2178e14929710bc70a88cb086a3a24753848d093e210c3e8894b013606540c4890f1d3637541538fc52242391a4a5c47700364782465c42f1cda10a4205893e8f373474420442f9196009c00d84351d263a24246894b085e34e43cd8d91017a32ec0168a3d1d4a45ac80d82a1055a09ac12685fb1d4d1e6e21788cb1a72252c749879b247e335c9bd479b885e34e401988cb12963a4c69c84351d12023c3d78efb1dfe0b2c7668ebd22de45b2217c0c3197600bc21a8e8901723644027894b11963a4c2468477085e3fbc15b8183032237543cd8e9a929710d474488cb1d26391c4a58d390172030c6c88cbb009e45e47fd494b9c8e10d474490bb21ba32ec3d780bd1a3a36424a3d053232d232e7bf8bd70192009c00d84351196251c6b48465217e135431f891711f2093c7f68954919710d40648cbb1efe252c232906d0232009c00d88c909fe234c85f84d50c7e22f412788b91fda232a836c0c9086a3dfc744894b08ca11ec21b8ae920da137475081f90b1141b6013801b12c213fc4b490bf09aa18fc48c824f11f6258c7f6c2251c8d252e4a584f30a0225247bb88c2959f14042818ace9eff170c21b843509d23a2475084dd095625225ebc4bd019210d40638d39099a2f5c0ab81871d1232ec6ea8049005a035c08c91349ed313ec27c88d29ad3254c4ad8d0f886e10d428284f9118a2ba44a84d038d72180262ed0cf226222ca617cc2f12d213dc4694c2f89ea140c4634bd788f610dc26684d10d764dfa5eac3191ed12d2602b939a966f33d469e4b3599ee05946a34a43948628d61ba838d14692b0628781651efd2a961b382bd237526de0c281b71fd91bfe1b78d408b2f124c02781a901520bee87e8d06851317dc2ff85fb051219d2132c2fb01c2379a120c2650cd24f941208735002a199c8828d690b2d09962fd8265007611922cbc4550da6463a120c03d0bf6090469a8241233a17ec2cb817b1d2d165e2fd8241233a3a5c75285fb184a00ac385808f0f6a3c748368ac11d3909068ce803b0036199c35c91ad04821d145528bbc8483006c333866908fa09049f286fe848326dc333801b08fa142c59a8b370482467401d802b0e162e7c5a48cb30b2e32d25a4d19d0d72199c00d91ad154a1d12120d19d048200f400d86670cd211f428f8b9f16924f94a964b498da61b3c9998a5f03ea066259bc6b9233a006c33391ad2a421d1259ac03d1a72006c3338b351bfe46b46178c311bcd2cd68ce8ea115eb470c74d46ff8dfe53b24dbc265007617ec23484ab04cb090457a89b70cd22cd43c293b527ca0992581cb0302de340a59acaf5048217ec333866927ca099437493b484cb099476649c5aa0e3c5c33d42658bf609944e28f1695eb467401e802b0bf61c2c59a8af50cae2cd47a98ac0966b26dc8ce803d003600ac2fd86670e162cd459b8b4917aa2f5ca954b499d1e16442e1847d1a1e142c5e94b37a33a17ec74b4b35936e467401d803d005617ec3858cb7166a317476989c5205e3ad259ac5911a6a3a74286817b17a526de2fd8667136e2cd42568e8e966b26dc8ce803d005617ec32b8f5315821c2c57ace971a6a2bd474e49c5a4022712560cac12a5e19ea57ac17b294d27163339519220a1bfc6f345978b2e2f4a3c3c787296d26de8ce82470bf6199c33484cd166e1ba49208735136e12b473189c5098e3a2a4e2caf5166a0e245a449b78cd2199c01d82471582467459b92410bf61ba4a588735136e133488549b79966399408c89b7138a0e244e44b37a33a13341238241007a199c32b93b5095a548c7a98b65098e34c4a978e950b36123c59b80ed27d154be369952d8036199ca95c47d235a146c6f355298a3a379aa91c4cd1d16547e2638b64a33b19a412095232a3e46749da86d30bee1ae433393e51992006c23e519d8036199c40f919d0da6006c2fb86670cd21ae423e9527a7ca33228cec5fb233a00ec74e8cb7205e3a128ced523233954961548e6caa4719a433385fb00761cfc00c93a50a324e9a58bcb13162e1d9c584551f8e6617ec33386e8958319a49f2801b0bee17ec33386690d722b04a8f83f724fd2c8e6c68e9d16463742a90c03b007a17ec69a8aa518cd547e3688735231d547626684baaa371ae493f5519802a114425a910495831b4471b847c954b09dc12086692456091c55285fb0d72133456080ed141e0ee493f4d698daa1bfc6b44e538872394a9c6d255271a20eaa8bc2c9090219ba9bacf73209616b43879009a6ea4022a0fc6fd0d621de43a1522187da41be104906e9c0f085415a92209607381c681817d1a1526fe4df85010a0a2c0a681cd0302da05c46924d039c0e340a06ec05301b9213e28f941e86670d341f68333065a040c2c7479f8f3e213a85cc3cd0a9642e203ac35101fa) (q (ReplayFast.packedGroup 6 0x238c110842f1e9e10e42a58be7269a25ac3b9897a97cf2f9c4bc4f4f92f210bc110812d0302232a1d8c3c707612c8e0c0893e8cbf238c217822116462df432f83c71e9e0ad421782211efe2f9c4bc8921044a406e5cf89009eff39143878e3e973f13544a64ad5886e10d48b6465f84423dfc7a78be7121e25e45cf865f15aa24827bfc42f04422df4013801b1efe10bc1108b7d004e006c7a78f29076209427a7c42f0e16060450a4b239646238c1108609079a009c80d4b23964638160c08a15085d371e360860697cf10e45f34b239646261a5f3c6b30c0d2e7e01383b124612c8e4718221004e182435887410e020f3414e4ad59c8a089c487491d8d621bf43a0425f8d6a13420c0c91d041a24741028181044211ec23b843704be18242a9891b8d76134212fc42f12360d3c0c08be7264a1a020c0c91d03020814013825f11be11ec0128ad503fa053a0c0c91d06e6075423d802507820ea41e188e302a624c44c381fd041a23c40c0897095ab238c23d8477099608342ab494f87da4e5248ec429123a489c1dd83a9129e10ac1a688e313b323440738920929f009ca74491d8852006c01384772876009c14e83ab06ce247246fc47700362762412c9790cbe261a320cad512f1132e5cf8dc684bf0eb414e4221885e44c412f822109963a3c32088251c2216e446f83ab1c09237e7088e8f00364f8c8768d34904b309461494dd08f611dc00d8025040a07f410693e30aae053c69a8e971ba216b40b488de8c8344c4110825f08f600942148e691ece07f40a78dd102c6238a265c25f104a0fb4782913104423094320842f08f6009426584291ece030406480c703fa32dc69a814f1646515c97344cb984a30a4135801b004253744a784cb12360b0c25592e7010a32da412c25f104a44c421a82211d0a097c23d80252376363410281fd041a053c6e890451d1e22144208efb11323d3c8a45045a262190412f8221184a11dc21c8435019219fc65b91790c424b9c33a82c31591209641284289c0b009c15e829c92170e9c14e4709886a1182110c25f08ee088433785f92a1611dc110866f0bf217ec33a825f086e381482287091ea20c9c91f47098e12242a822c25f0c82195c18e8f3926f60324215470988ee19d41d4842f123611ec38483f11e7708342154e0588ee19d412f831b0626387448583c1058e10746be891daa1a238a485c42f12360834214422184be1904135847700362474485822106360c4ca6e890f085243f44ecc2050141088612f83090c82243c49082df044224446008c0329ba4c9248ec25f078619041358669230e11dc21c80270036247434083ed264a542418994eb212e24844bc8437044a38fc26394e312b12476320826b0cd2461c12f83c308ee10e41f886fd2a12109c189834d212e411449088d101d62562485c027003649f212fc25f127d22e60988dc28447242c11082231239097e45c825f07fe10bc23b866f1197285431f894c917310bc12f83ff142a10bc898840d1cd2097c265c477087219d433782c320d9097e898842f04be30a461294dd081a39a212fc42f0996097c17a86bd1172276470e86fd119527662068c089173009c326c3c92709097e265864104d610bc79d825f117209ac32b801b00421934042845d1e72537436888ca91734deca6e8bbd04de300a326c8b904d61b4c03f864c84bf19041358f3b099610bc23b84391c0a52b46049135212e0b8c20a82e51cca380c2d489d9099a097c1058d6893b3006c010808508ba02f40618e631afe34844ec84a4a95b103421754a789ea2582265c42f08ee10e43678f090626537484b840d0d6210dc265825f12b14dee5dc826f180144d6652826f1c653cee013801b0bf6093a702c40d180922e682e94dc8c83190470286b10d9e11dc21c84371e1242fc79d831306a622e484b88f509964dea702ce050c8244d42178437294e0fec8cf89850ee625c42bc896709ea23e44ac54a7885e232c702ce05127d52661a98f0891f31aeca5646419c0a23e421789010c82285289ac901226a23e28cec769131144d633f863d1299190623b86410cdd3cfe20684151c05381601389010696381479f82bd08ee19d279fc9010696009c6628427075a0f0c14e4f399ea6304247ccf3911f23cfc1ff94989e7f10bc50a9135120123e679c919d22623094614842f08ee10e484b94dd1cd2103433d86fd1e7e411447c88f7122a24d41a880eb118123e61a5834d11ea23e407588b8a93324041a5893ea6f703ac47c4f39a6f63ce29cdc7011e7d4dee2179131184a30a4a6e8e69081a24fc0138e049e7310bc23b8f390cea2854662923f857a109a8ddc02103fa02d2412c0271049467621c84351e5a24028bcc439086a1b4c31094dd15930c5c564516d8af213a2314c629130944c631184770dd244c44c2513586a63ce2898c6db085d448636886fd1c39442e19894b48a5314a446f50fd8d4634841518d14a0db1acc30246298c52240279cc4771e721bac359866e958f526474585b91c1928564c389850ede24fa48dc971130e1db44c248cb93121da44c248c392361dac493442f919641b4461842f1c2a43bc65d48c3886a230c744494f88ee5392461c8c3119610bc70a8a151d25230e46184ab1299230e2178e1512e211dc461894988ba12b2461c437086a43f4563894f1186) (ReplayFast.packedGroup 6 0x10e421a89451e5a190227fc437086a13fc6b488c712e613cc5748968925310e46814913886a117c23080810c9124161e1842886ef0ddc4948905122539e621c934c9c6f006c1e6809b1631381621a807f08c137fe484890301d622ea6e3c47b0ea6161a179c12d05e64aaa6e0c18927c5159e3c7878d0696159a6bec313063a10aa4c5c2231c8510be4c58795085d2f9e21c843717cd346e03e91749a1f19e414c491788f6343a45ec9170a0622f23ffc6a706761ffc3634d0f8d7e524a618c1e123452ffe35c912097d7096c33f4547886e1afc2a348d3887210d44694be98c1619ea5f3c2f50d7a1a92482c38912092f2e37e86b120d12e7e14989309317262c49f4b7d8556384a27fc8c71ad23ddc27f94a68c4b1aa431286c691f310dc47c454f8d7610dc2a784d289f325b427c896496470aec6524adb8486254a51ac4770cde451433a4a1588f611dc21c8437004a054c6be83a912a21a924ecc98712420e3449f497b8c5225f24bbc901044a24824b0c01b0042009421a95072a0619ea49bc1310ebe10e421a8921130a073c3118f2d126d254e21c8dc68e3310e421b82f527a50f6e1ed871892a31b3c368878e928b261449bc97d0c4a25e2492c439004e006c21b8251259a346a469c25d0c7a1882464c31906520a32463cd69118e140c2808972918f232449288d2918b25144638937118925164a2893709f6254a4a2c9610a0225424a1c9431272258428289689287232446984f9118d042e23d8437086a13a41f0810b0b1525060328464927313f427d8972926f13dc27988c891c3009c00d8021004a2b444704933904a243a496c98708ee19d4487812d05e608744908397039d249e69087151a611cae190872a924b13fc687491b871628d248ac1931b8123d621b8dfe91e71b4471b48ed891249aa1c2c3910709230e24992ec8e031d7c38048b988fe2b6a3c3c6b10f0d160625a8580916f0bd4a0543a185720e823a1c47922991d060198faa8e570c649c0470189323e62361c02f251d1a760ac8e7884730a8c11c465f82a62b42300c4fd11a1151625580d28447088c47e88f5044e23ca297c1ab1b5906060c088bd11b203a448b41818302237407588b6879308ec09643a787d60d0c1d384268763239407388d2844310dc36184d28303543c48b80e7118904c61d88157026208841e4818111da14bc26686008a5f10bc0c08b2307620f243b28924830308840c0842f0a5e24cc49f452f917204c43678439086e230c29788b90a8a04c494483c90762060421781571e7e216a2acc2b11a42058c679452f917204c435883c90d9e0ec40ab818108f611dc21c8437251215140ff939106263874395870102ae009423d814f10b6197c34e891301ce22fa110c3c9030215642978915128604c41d88157044210bc21c843711da2df41e98f350d6a30c22acc1310762055c110847b08ee1ac437e91210e820c4c9c8452f82620ec40ab822108f611dc48d927b0ab2249c3a18e990a5e2562493c3b107922496098891b24f62494076895c92370ec41e489d891db11ec23b843704be15623a1c42f0e1e0ec41c98bff11da105470643c9a17e04c60c0842f026228521a3c29f05762b720b0c15708f611dc21b84cb10621562098c42f068e04c417a86bd2242467417a86bd22420ec40ab8181044210bc23b801b128a1d9c49c816101420f243048f870a8a2304281893482c3060421782f50d7a44844a28767127200941d8815708f608843a18153086e10d4265950d02c215142df88c1126a13a427b893682632c8c21784370ed2246c09888b891db0ec40ab847b004a232c0a9928507ed22e611086090762055c23b801b1172088430483b102ae23a623d80252361232e0ab8477003622e68f084ca82630ec40ab847b08ee154c098815708f600943008eed029e2b7432f869d122603b4495469d86f222e232fc8e901da23b2098c47b08ee055c2a98439086e009439e86010da23bb479a872b029e2fa44788131126118064af80ed124d0d1e1d88181085e250434e865f0a8a256c300842f076206044a0869d0a8a256c0ab822108f600943a1815302c203a446941618d7a0bd40ab8477087210dc1a38f87061a1cac8ef8beb02c22f2a3a1c6bd0e020ecc3a1465f886e538c11086090762009c46587010cbe0f2414e48cb92b608841d887410d7a180232fc95b0c0303b449143b187622c8c32f88e3030210bc3008a150ee6152c4b8460187622c8c32f88e3085e18042a5869d92f625ca300c3b11c090bce21c82f287631a74591865f11c6088421783b10a96507c49943b1973e0ec40c08221085e10e4013801b1196180412748cb8d6e1a765cf842f11c624b41d88181044210e4013801b2602180635988cb0c010ec634e84670d3a2c8c32f88e3044210bc1d88e050a961af47a289768763009c1d8469d830210bc34e8a150d3a2c8c32f88e3085e152c4c5c97112f71dcc4c2497792f625dc3b4897292f71dcc3b5898a8d3b2f9c34e9499120124ce4c4876b12e124b6367865f087210dc461c72b06263c2234ecbe70d62238c32f854b12f617945918221085e230c34e8c010e860f3411148c38d621b3c21c84370e563874a0f8701118608947198375125a1dac4994be7930e25ec591865f11c610bc80d8921071a08947198193082a37da4bdcb230cbe)))) (q (q (ReplayFast.packedGroup 6 0x3ba44af40eb929a23740988437086a1abc07588d507622ec42748c2e8763081c4a688dd013604c43af93dd12ea06641b983b5118204bc1ed88be82ab054c2b3894d0a9e055446e90b91bfd05560a9854f00d604c439a872d0e66159c4a681550136240c48480eb169a22ea0aac47b087210dc012819f033a08140fa842f1e6a0552035c15302ae03b43058131185630b41bb8ea300d619241d8809b1a6e0f241e086b917fe38742178723040a25d21e0c09b026210dc3cb820507820b2411785fd09a10f2621a8e87129a164425592cb1d210ec62b3890e80d703b421a8e8702a6055c2b3894d04d6020465c802f009201ac3d28c53282a34dc04d890e86ef159c31189450c5204b411d890e868b2514311894d06ee18a419ac08118a1054e076894d026211dc21c801b086e10d412c8c2b185a3a1c19a811111ba01fc6788cb91d3200bc02480690f4a314c8da8d370142133429487251cd6054c15b8e44866b03b412c8c2d1856182c0c084cd129a10dc67884ab09a21afc4894259886e09640c084d104f311dc35d86bf0cdd0966098894d11ba01fc12c87210e5a29ec596936f1c3909664a6807f11ba04c423b86750cde1e5c3c6891704120fc419780d3058e41ba101c43508be25320e7c3b11245054e17f817d11b103b60a986570ace253421c890f15b624840e786070d7e256407580ed11a22d3447141cf8cae054c4c28567121e2b6c1a2862912020964101892102621d7c537889b0fe6224c4548871066a179410e85fd039e09e403283c90e16199444186e70a8a24fc6818375173d1516098875f07fe1df4175898923561a1c30843c9924225340988439086e261c4ec8381073224c44718f35040a026c2a2878c84072484098875f14de226c3f98901066a10e4494812d1e5e261c10e8959039e09e4075837313b20e6403288d10406238a1a2c94d0c860f221a0c70912990cbe4a684ab09fd08be23d84770aa225d20a9c34502a62514305894d02621d7c499898512f21aa42ed822f0be2219c44a924714de1b1c4808921065e0d044898081046e0a1c4689517018e51aa117c345130e24cc0a989450cae182c23d8477043a0b2404d822f0c9239a43e487150aae3a5a117c3451266054c32b821d0592026c47189870ace182c4a6813108f611dc13580810f921e5c4b8855707fe14b47328cb3045e0bb2312c1311d16172c705434582a6182c0988625180a19ec3aa877b2242399c1a289710e5e398c2ca8e648c4b054c4a286570c162534098890b095625e4312877d0cf518962ed89850d5248042b3890f02621d7c49f842f06761bf43128be711362484437838b0be2238c10e8ee29217182c489894c91bf1af4890842e9197253423d84771c090d164a692010956134c27f415382a60d12412c4ab0d271a4c27f415382621cdc2b3847b004a243c1e683b711c6054c4654345928a182c1a2821d075f04c423d8477004a24cc1d788250f921e5c1e0842102a6155c7088dd11d2e057c47147c98f922532412c94d104a04c21d7c933129a04c41d78825875224921d7c933075e19244a68081004e20947af829e904b2534098879707a612ac04d820701a50ebe4a68131077624921a2c373128a182c4a68027126620947218649010224dc1a283af050e096c14f482592660dcc4a285670c1620943248237126d209649982c1129a10d47428d35104a09ac040908f196d2096160847b004e006c012824f26020ebc0a9816111c5159e30582a111be242c4a28911104a159a496c2a7055638ca2b3c2a11d4619242b3894d010204c401382991ebe24963cb87c98956244a2b3c94d010232e461682a1026211dc013801b05020a6414e83f30f9239ac2b3916f15ba02840c184251c261e5c205811511ba23023e4c7c91249244646f89450542242c30581310872009c00d8437125a19244888c2b185a1c9473582a31c8a09444a9cde917cd2446150802700360aac153895104a20a0435e8911061525460988439086e30047198c030e4925163058944925b04c421c8437185230947518725055639a2485c4770ce5237e150847711be19d446f892d04d60a84098801b086e1c844858629272617ec6148de6921704c439082a1086e490c92692011ea1237e496826b0542254c95588df12222a741508131004e242c4a849118542009c9c248df854224b4135895325560a8413582f305be3fb48b78911127e237c1f68ff092a73bb449689531cf20a8c1558e449cf304c43af89852a222482496cf4f1cf23cb4150894d02621d7c4808643125a26127a2d46312a539e6150860b129a006c4948e790c864e4c7a24f4f88ee0a8433a924d0c163d165ff867a9e7f04c439a8c0518125382796c2a11dda0dde311813108ee10e421b86290cea490c35c8735047e48044b094e10efa3cd41bb8c049ddb188c150894d08f611dc1798e0581024e926b4c2b90ced350e0b982b301252a763e487189133123444c8a9c99e311ec23b855709a633c2681cd03127d134e09884370d76134c3918e1c8c0318044c247538102191423243e18ea60f841908e1c9a070b8c488498b88f611dc2ab84cc877b081400d83c10136544c58c422188f611dc1de8557044125d61e093dc91bb12ac702452ba55604b44c545298a522574473852b12e914a6a40852911b925ce18c8d4292d3) (q (ReplayFast.packedGroup 6 0x6e035801b086a0bd460592fb183a300426e80ea821703b4098847b1f3d03b601086cf026210dc21a84e907c2042a012c131086e10d401284e90eaa042a012c021004a10dc12f88c480d700844a684350ea5009e01086cf129a04c4013801b086a18fc370824f1c3a371c0358e3b1c8213744b3406b82620084370894d0c7e10dc07584d100d503ae48c8963044a23ea035c97712d613cc4aa4025929a11ec23b807f274900864a68477086a03b4012806b004212ac337863508bd008601280210f2e04c2035c025004204c43cb806b129a2374466897f00420094098878f15aa13f44b24025804203b40358f3f004a24ec07582f505ee247c1ba892e81d701ac01280eb12da03b4098872d08f6538489086d51fb2260c4b28561184103ae035802512fe03b40988657129a12ac47c8f3912ae538436a84f512c9009607681310e66195c4a686d329c2209479c40218262008407687330f121a4c90094e0804303b44a6847701d619d4337816102a607dc010833512f50086075847701da04c4337816102a619d43c186d1129a006c0108025086a540c3a88329063e0c5c70e8279039e048c0c041f781d611dc07681310cde05840a986750f061b4423d8c250ea2387413c85511d2e14a40e7c205045d054e076865700d62534098875f087210dc31185f90c6a3cd44bf8981123e24bc37c8381226d03ae0768657026211dc0a986230cea19bc3c6816101d609620b0c34308ee19d41dd8a3482a7080c4a6813109561e32076c06b129a03b4469897c81db03b4035894d02a618d44be415381da054c21a864902c224cc74381cf24e242d416c8d8e839f009c687416182a6006c013824d01da461c0b08e4512a6088a0b0c15301da461c013895302a6006c013824d044625441b9892d121d03b60a9813111960bcc32080ed185214ac49989610ea22f9a0a9c94d0872073c255815308ba01fc0b08f2f118d05860e78153129a01fc062845d010212ac21c801b0c8203b46148c2502c213fc4a18a8f1632134c7ad83ae82a7073c035815312fe2534255896d086e10d427c850515d223320a9c221039e2534255802700361b4c46981530c6a07dc0b084ff049e07ec64883451bed07ee4a681cf095604c400d80c7178e2c64269868a83ef25340e78131095607dc33c842f0f1a042c1e19221128507de0ea894d039e04c43698221095607ec19781f70eae1a02197c09b039e02ec098847b004e0094147868103a2053c1a341f7839e253425581d511a607dc471832f076a25c468181e511ed0ed61e18424865f2534255898b065d0dde67a8e4083f707540988021178e319c06580b509fe046c26988d103f61e5a0fbc94d02a618d40e7813111a612ac010809b019602d40b081f71c6e1e5a1a2c26f12ee23f2110c06b039e25342558131086e10d41108caf068a25fc33d875509d213e21a2c4351816303c046894d039e12ac0988439003610dc469834506ee10bc3cb872517fe2c621a2c08d054210d41ff8cc5068a22047424345929a234c21a8c0b181e073c255813108f611dc013801b0c6a058427f824f16320ef42698e3b084223a42ab897711c1088615081cf00d6088423d8025068a31ec2ad8d1d10761ebc3e280932292055c0d0814f05610d1615081cf00d608841da8cb5068a0304648816d01261ebc41992f2876b2534255813108f651743aa858b051e02cc63d4345929a12ac098847b092a124c63d8cb50eaa162c1a0c0b3051d08864a684ab00d601247f4802d0f5e1ecc4198f75088624e403441cf929a10d42308341054210d40e7809b068a34b42468a170682073c04d8435054225341a28d2d091a01fc0358220868b055c4a6807f01261ebc629883310860d142528131086a16d42cd85a71c123a0c740820525fd0d16035848d087a3da424e41cf868a253403f813108ee10dc21a8181039e134426686bb22be13a446884fd12cd0d064a6806b068201fc1e484351cfe0a841e08d2f018602e46588d870092156c41d87ad07690f0621a8e7f068202f46c381550ab50d164a68435068a11840b083c11a5e0f6c0ea82070c4a05ec47143db868a10d44a6846100fe0f2687d8e0a878310d473f8131018602dc7058d8719ea517474643b59ff60adc71e437785ea04c446f8796868b253421a846100fe0ddc04d80c300d605842c883b5091a0d121dac4351c12261446888e309fa075c4b3857b11e10dde1508131086a0ddc6968161076a123c2488e83206a36121dac591076300cc7be4377891a253403f806b02c216441a2c49d108220cc110c6010879058621b883109fd0556763883481db25a4751406b81da0554035894d026212ac3cb822109fd03b60b0837701da01ac305894d12263a8c61682f5129a3d14098416182aa11dc33a806b08ee0554337824321a201ac23b81550cde090c1d887190de61b041a282f50262006c1b983bb078e4f8c50a816102aa03b4098875f11ca236c3ff88e6876311dc337831b1e6d055603582f50d7a44845f44153886a11944a6406b80d60d140a980ed026211ec23b843702aa19bc33a80eb0f2e08144ba92b50aa103ae2a3894d11ba03ac45e892281d7081c04d81310ebe03ac4ad895d0d5629bc44a886d07624f744ba819906e60ed449a812f07b624aa1d8c1310ebe149c5d8871f0e2e0e3437986f5126a) (ReplayFast.packedGroup 6 0x219e3d287a701e51c6638c8ffa835b06b43498866843f452477f81a1059629ca0d6c21f035a338424c821f035a122c43780fb10ce16bc24680510942210c420904b107a11f47d4850b03424a046999459158233ca437c21f035a40ea433c21f035a34c23e6d0650a8e399a3e4d0651cd106b63e480fb0f9a06b43ff886690db1c542d7917d1086412c7b98fd490cf1234a0e8867016e21a68328d7e90cf16bc24684a11086412c5608853816e357a418c0b71ae51f263e6883101f63914027848d27c2374c83287c8909b41947354831835a209605b8d8e8f9b1ffc3e6481f8a9e1c22400d0651ccd1ffe3cd88848ff33bec42090208f9b06b43c1c0b71b1106b607d8783035a2f5c65c80fb009e4fbc643848d0ff11f26735817705fe16bc26381171f361f3407941ad81f61e0c7c487c9035a31ea3fcd41d0fe7419465241ad81f616bc24684a110861f44246941d194a0b6483282bb035a321a3e4c0fb0f063e2465c47bb8082252a3c1c0fb0f0603ec8c58cb28f073e2c64f46f5802e456a36fc5670e110bee2f28722843f03ec10f82fb0dbe12348be8841107a20cc2d787530dea34ca3a9c50d09ba15a421e874d17d11bd6246917d1082347467080510dea516467946f5891a45f44208d1d19c2057c38b90351a711b860d092f485f703ec17d86e1091202dc6c68cf525763a742a38dd08dc312348be884b1bc221042d7898f0dea1c9437046f5891a45f4421904b0072122416393e3016e19cc33a8157031217e42f9870b0e521bd438488a10df34aec6e746e1816e34746bf42fb81f612348be88410c0e142c68e848d22fa21147ba86f31e1a31eca6d81710df1087e69880fb0dc216d42448e3f043e399405b8d8905f633d4a4685471d29087e01c80b7043e3622370c6e101f51cbe05b8d7e8e4b102c98f472389123c5238fc40b174d1c668bb84a48e2f16bc20a917d109637844a581ee8e134804789847c8deb16bc2468d5f0a1e1bd210fc03709120b1c9e693e30cea3a6c0c483cb078a10546e68af11662087c81542fb8b2e3a542a38dcd25fa068c17d46df98ce1b7c68a46f98b5e122416386f58cea1c2c9e485348de73e2464c46e1996638fc78687ab0f463dd47d28833108a4a1c30586e11cca4f34373d0131d351b86137840b05460b9c165867e8dbf43648bb8f0c8da70d641b38fc519e51b0615182ff0e260e9235ec2cb25391956825815f0a1e1aec32a85348d77022c8b440fb81f63822354c59b1ef91a4e3cd92748d0f06841658fe281bb1a0405993488037006c06e4643803653c203ac01b00e9152600d85488c83006c81c4629803640f2086c01b0219189600d94ba8c23006ca5f460780363fda07ec01b01f9113600d844c8c03006ca0645fd803622da2f8c01b2231178e00d90a08bb7006c69f457b80363eb22b3c01b2359158600d881e8a9f006c3dd454780363c3a2a2c01b1dc911f600d847c8053006c014452b882e1fe416745298eaa17421b4c01b057a53bc23e82d906c20a6c14c83690436178435286850a3607da091c01b00a211f416c8fa910d2048a07dc0fb115e1ee227fc5150a2e379c95744f9970a38ba27ac2d91b0503ee07d8d0489e7024c85b87ae89a70b2c861855a89a32e2c86e42678036121423e826727b61a3c3098ab50bc511ee00d9128873f156c56e860b0d090d1644285ed264d03ee704801b01f6121c1a2881f285a383a07dc39f01f511de24683e187c2127a1cfc39f1c1111860d58a76873f4194706834505760e7c6d64443898e3aba21cc35924510f86421904b15810e7e246849f108621043e88efb1dfe0b2c0d6ce6f1f8903ee1f084391c1a0d147048e031c261c545be804f0922127c07d91a110860b2c7b9866520fa51b2097d00f24e903ee248849f10823bec8a4883310d603ec2ad8eff059a0f9c4218f7316fa04bc70987150cca1b7c439839f285a06b221cc3e1068a382400d84891e1e383468e8841070e383a1a2c3451ad510de77d884124e910d6452884087c30d141f08e0d1c1235ac6d6948d1c06384c38a850f110a210c420904b0a6e4e5c29a442f8d2a1a821f0c3450932034401c819b21c50f6ea39829c84bf17b4138825e868b02dc1a28c90879314342ca8534878f14342ca93bb0a690f0600d9318877b006c01e8ecd1a82085469380b11fee00a438383bb8972379a1dac01b2252099c9ed86131c56421ca3b867a875f0fc43be919e87031d544e243758a26464a1a3c40d05d90d161978e08866b00bc2d3811915510cbe02491e711090bce8bb838684f305fc6b6426780364f6c84c42618e2a198c3ec933484bf1994003838d05d9096616c8fa90fb6007c9a9424f90a62002117d02f18d5077e12e86371e2d077600d8f9283b306ac24b816921e103de0ef81e103ba07644cd40f381ee00140794225809e1254816800521e5088e26b93b08443006c78783f68407006c89483f683f7006c1308267005107de00d8d3a839f17b442688848303123451c4161a3ca3c5c9da40eb806603aa0a9d19118c504c616c8123853e042e2f0867e81db006c23f847c81d70ac404a406b86ce0614a4540278b0623aa012c3c70d6d008614c8f332199006e010894d026210d400d84ab0efe48ec22f401b80d600844a68131004a18fc37080ed0216006c013896712e210dc279883112b1))) (q (ReplayFast.packedGroup 6 0x14cc7a9843b018603ec246917d108641cca28803d042a419405b801b1afe363c5f2816f081612247668d4107e64bbc1d0436f860a14cc21d836f01f60bc4246945120ca02dca0e8d7e86df030c182c533060a316435643058a660c1405c945127ee31ea182c53305e2060c7f7880506de11e476d907d042a02e4a28803d08760b4c031802901c241f440283f327f623345f282531ed6275c352830520c11bce8f780aa8d5b126406845338d5a1ffc6c480b70d5a14cc311828b19561264311843b0ff91b9e6f087248d5b1ffc21d85330d5a1b9c01c80c301f602dc246917d10923e94099827109a647fc6c78dc11afd1b9e35686230266123424c843b08c60a2c46880b901f645f442488451f4a3dd4469818902e209c450346ad906210ec6b980b90de603ea299c533011a10ec061812e8a6714cc046843b025e02e43ff88e68a67023421d812f01721ffc6b944d38bda16bc4428843085f0a9c0b8853286ef00bc9cf435b86de087a197c07912290b56243873f058e19d2099c6e706b60efc09983771b8504ce373832f0266123424f88491f4a210477d835b05aa10ec07d92fd06ee02dc1df8d7e86ef1234099849f08760cbc07d88491f4a4c3c1ad42d5877e10ec07d930f05a90d6e197843b011a0ddc2468133093e21247d288430fd23dcc32b80fb0dce134c246849f10921e747d288430fd21f447b9852701ae05643ea842f054e17b41388eef068a47fc003863105da11cc32986ad0ede100c1ad8138885f0f0472041338266214c21786e7077e0124197843b01f6311c3d4904f0f3510be37383bf00ca0cbc217485382660cbc0328499087602341bb82770c460a2c3fec46315751fe61b9840b08522ab2217c98f11a904ce0998c871ba60cbc21d80fb0dce214c027946708f6373a099c32f0dce1fe4099886b0ffa0efc4c7842e91c7483c23e486b9b1e1b9c1df8487058a237a3fec0b7197104ce21d80fb02661f543fe83c11d3d1ff605b847b196904ce21d808d06ee03ec63d8d8f0072486c15f8d731afe00dc13882a305fe47fc3fe87e90266401c11447f9865e10ec3fc80fa865f1b9c0c880c3090e0cbc7f788e2865f0cbc37380c310d602e463d486b891a127c42088331df6013c8a4886b1026068426b8db1196923c624390e3057e006491594ca91cb153c62d472f87b611f2373c2f11b9a10ec39780fb11ca32cc3c1804f25fa519c77d8e951082517437348e5809244346238e950f463dd44198845250e404c3058fb51d351cbe06182f1065e32ca23bc0b91b110bc6178847718b251446af42f191ca221442188491ee61fa47d282f108ee134a29ac5ed0a67131c93144d39ba636dc15385ed04be00dc138822d1b860ba4165821127550bc647288f1110a210441982f1016e357c261c4d3232d0bc6478843b05e2030c07d92bb10610bc644288430fa210c4246816505e2143c244865710921e74825843b04e2030c07d85af257614cc397853509861324163870b016e19dc5f185e50c5a183432a48f1a7ee11dc64348e9831e4f8a473c87118f52396046843b025e11dc06188e3990e21c46db4435886a0e1a470c3b929ad085e2a7867708fa0f2c39d851b042e094246fc2152995237615f94ca91b7168438c48d99f4a168c42484a48ff31fe497e48b784e2486c73588b723fd235624c80d1085f0b141de8215085d1cbe41888491f4a09c48ff872e91a710ec07d88d3193209dc55d48d39e1609c48ff8ca491a335cc8bd8c7a919b02e46c648cb84e247fa463c50b08f923060968c8e917b22f4a288e3e917b21c465948b79fca40823cdc8bd1cd50b567c58ca4825f0b5407d88b7035a04bc69a88c124ea1e6c460c8c1118e3382460d22f1a6d0b5616a80fb116e1e6c86c42d581f622dc246917d01f606b409788451eea0b5407d81ad025e22dc460848d119650749748c64919721147ba8c4901f5231e246941d118b4ba469048c1908a3dd40d6812f01f60b540d6812f1a6e426c0d648bf8916151a45bc1ad1a6204be45f812f117e03ec45b848d22fa210c3e8848d283a4d1462c8d7f19ae357a45fd451117522f62da8724917731646c448b781f622dc45d848d201e45f245dc8bb1dae122402794671da6151ca2e8def1db2068c2dc92b2917734ac74c48b798b236346958d8e85ab312462f427d80760854703827d00360b523f9c2c317650d063f98c8684b3122474c41ad86ee06b407d85b5091a12744208d1d19c106b607d81ad06ee22ec1a085b5091a1274420883d1066195c69984dd118610f4679860b05b20964342857183421d342b8434181f616d4246849d109637844248fa51a2a462c63382a7068222dc69c43418682406245dc8bb1ab2121423e847b0a32355c3ea8cfc9177263c1338d36916f105494e82cb282206840e0950d03dd099e900826690d3146443448a98a32077244ac2bd253121a60c68aa486ef06b407d83c110d20ddc67a929b108621043d38efb25fa45246e781a103161d1c06a8117276e2002434c3c101f6225424685b5093a2104425883d1bc222a445b88c3016e357c3928868916f02dc6c548a98b6a123424e8841107a462c2438cb51186321c44dc51908f922561e080fb091a35cc72085b5093a21044199255016e3262441d139190d0ed698383b490e7102c34e487180625112437c2bb291d) (q (ReplayFast.packedGroup 6 0x9ce10a8028825f04bc1398133068a013ca338d32868b04cc097834504e633840ea81811f1612fa097c7ff091a1424099849f109637844248fa507ce3384097827303aa04cc43c8d211f1605bc633839f03423f2c68343e782660f9c6704509868a04cc69b44bf820a319a1f3d2e903010e7e80c94110d7a34e21a2c345009e04bc139813328ce21aa1a2c133030209cc097847b091a127c42187d1068a22a489c909b19b50d1684d8ce6825f04cc69882730876075409786230932117c266951e866b4ba4735410580a200ec10a92f525d24054014810504ad09ce1398335087622f407d42738a560cd421d80fb110a2104419827324aa0f9a19ac1810266126419a804f068a195c245942d097e354444291a110820b2c75e8fcd0a8e20cc1cf44bf866a0d1493a88411066156c3058efb1dfe0b2c24c81330cae122c051818112161a0c2a7875b1d7a3f342a384ec868b04cc698833524ea210477d8eff059606040998ecd1a6d0cd60998d310266126419a8657091a060421d80fb0a12012499c848b239221041398d33106632f4305854713e90cd60998d37097e0d1419a8d30868b06049178344897f04cc69b81810a56426c25f452b826610ec07d850998ce02f467044d18b2a4de2262c5e52661130e84d8180897f4fdc674443d8a1e4cb21b5c18506d605421f3c133091a210441988fd1a650bbe00b88ee8303134409981811a29036e26284bf01b506b625a84e8830306b40c080650876188c13a828b0932188c3fe41cf898e14220c0c18108760f9c0d682ef091a169c24e88491f4a073c268813304e2338421e84c31a7240d46994181a85a060226dc2bd1019134e4f381f70cf506060e7804f05de134409984d3297a16b48cb818110862124165860b0fa2217c342874d244a348415e86d30535134e26881331a66517469c44c385de1344099848d0b2a14341c3884119c220f40288fde887b014405e82d901f61c5c8ff815f1a4233cc219c2bd1b050bbe17783e789a20d160998c6685df073c268813305de34c402784d102664ce443542ef839e1344099843b05de03ec2da84a5108220f469884850ac211f46998519118633ca177c0bd09a209ce0998ce0839f13440998433039e31c42688133110a21044198273098633aa139c1ad110a21243ce827104e64d7c3164273835a17bc2f3813309a222144248fa504e210ec24688410b4e02f407d91ff1cd620cc4218bdb17b2188c21882d9219e182c2f0843d053e136c1b3865519fd073e0d68433039e221442088330ab618348b984db0d9a013c8d0918107ce21243ce85ed04e63e9442187e91ee6123413882a709a653fc12f8631068a0bb400386d90e1a105c1778688839f06b444288490f3a17b41398433035a17b444288431ee621247d287e9091a09c415384d329fe097c0e782e905da183c1ee852a84e709cc36e8630886713440d681331a6e09c444285ed054e0d140e7884310921b2c3068f730fd23e943ce825f0cc2001c31884730ca60bbc35586db0f42136c26080d981b210ca268c4d1005a28f40d644d1a32213423ddd1b7110913463ff84d1035a126421d89110f76327c6bc888525ea02f416c884b034203ec9378de10b6a234c72d9459051e36f472e815b1ffd234e31184990876157426e912d08be2da23ddc48509a210ec4428841107a240c23e847b0a161eec65080bd11a603ea3ddd3390f765312488c4d10f723912487c84318a63dc2085c2a105b2042c23841398a1e04e4002940885bb0ff416e490b82663384a168d32921346f415848d5a4563292468d35b1f4d1f8e05e8d8e8ea71c843c7469390d20ac2220d36b056106b60d6848d08761a4c220803521760a943a987e31efa16d405e80fa8fc7123465b890129ea23423a9c1ad08820a9485d80350d2612343a98f7d017a3f223a9c48d298232ca220c1ad0d2612347218441120214cc7224441891a10ec71f85a7093a210c4208c5310661d4c05e80fb231a00049af84408ea738fc2d38133091a10ec64c8753278e390446a80fa847b144411e87e31f611d4e24693370b36327c24e8841106620f43a94693835a1a4c481c48d1ae61e6e01a9452835b1a4c099843b035a33843cd80bd18cd240632b8f5304cd23f68d98dea91f7210c47cc4c726e915c67d385711f5123de3d788e7907a3f7a46ac02d1efa127487e884326d6314ca0c8db691a3391485d8cb8919b123444cc02d29e91a4e34988cd11a210eca16889901f6234c94d88431082314c77d90dd25fa39146db84850a8d234e2468e41006a0a949dc489991a6144c2df889891a750b42688e4091a323343dcc2ad0f712336349843b035a22f6099848d285a127c6999257108121ae23d8d32888b013c77d88330156452416581a10cfe11146d8469390d61a4c71f8871806a0a94a61486ba3221a4a429cf7921b90d6e291835a8d2704cc3498d308d0f013c77d883301561a1c8a442df805a12347d1888522d6210416f8a9090630ab463e479b826621c468a4533806653d2178c00b276d04ce1788133074314641b7c48708f90d263928e6a860b3fcc7864073807a370487282c50c46085483e8d4105a60504014807300e20584830834921950bc6178808d08760c14097836f1b124fdc05b8cb286df5144299430581720bc46c480c3117a0bc6178836f060a) (ReplayFast.packedGroup 6 0x11ec09c471382d228ea386c07b19620124857807b0e261c3403d8713027232742428c7f0ac2332c3dccecd11660b2c7ac47779e120c548cf4717821a13ba389c139090a01ec81785611d191c3684d8c9c8dbb488c70546c19c1643dc7464693837e324a1f3c63913bd04e603d8e8b00f60f9c09c801287cf0f9c34980128d7b470c7464693a36a1ecc7ba807b11ae32c21f3c013236a1ebc77b807b1b0e0f9c99f8dca8863516474643e780f602f47058051236a1ebc41e94591d1a124c28685991fbd004e03d8e8b002610c41f3807b0d261af474690411b951af6244807300f6153c900847d0a361af2349c073091234ac027807b0a8e1a4c2798183057e1c8c83285f91cc60c3c0be8a128d1b3bfc16591410b2f0064871443180260f9c061807b0862013c24a8dcb27c2382a218c039091201ec06185471b82398c0be8e0b0b2e3a32045c4150b6207ba009c07b1d1601ec34686c10dba1c4c0098d7718fe1c346b1401380f610c438b80371962372c024808b01ae09bc00987a500ce045405c8e0a802700dc0098211057e11c238bc07b1c791c4e36e86c10d1a01ec68c8c6b19ee1c3613780f181ae03c236ec07b07ce1b4e05b8d868d9b153c23e851b0d551b0636083e68d9731fc8178da08d831224039807b08fa480429085230d7b3044355cf510e451a4e03d8c9d205e3952346c07300f634ac6974655a6ca204a279ccb11c165194746439f91d20342085c1a91da101ce03d8e8b00f63a3c085807b00e60f9c09cc13910e238f209cc07b09e601ec7668d4119ae0b2c1ac8dcb1dfe05a43de8c530fa204e2039c10b009e01ec0398e3d04e20e7c73182a3049e3a4ca2e8e8d19ea22cc705883b01861eb478d8cb0873f013c24a807b0caa00e41cf44f39cc60aa40bf84f28d130ee4a8d439f91d20e7c7054655814601ec06888e9005600648a082cb1dfe1efc7ba833d19610e7e6e093e11b9501ce16290e5007a122408580a300e60344474812f8306237a039c2c5091219d4872843b20fa201416b807322a5042e03d8e8f00f6361c32b812f08760e7c085807b0ca90e7e21d845f0cae04bc03d909b02163a2c046807b1c7a09c486e87b70f6a3e9482780bd1c1616ac1cf82d91cc649bc15e8af68d073f0c71e4655988a32c2306d2a70c19165e2cc85968c5712e4014460f89d212d423e460d9be2149434886048bdf01fc4ef45e787ee35022efc60103ed14ae37e877b0e8912fe3bd919e85bf1d3485a424f881a1c4c2d486db068e093c3bb413184e205f41a3840d20ea1b02097c131025e363a0c0c28911d504be0988d8d097e0afc09884bf05be031421d8181025e04c41458d7304e22a620c0c2c5030114262d5811702e21b6c9aa852b039d12fe6708131826212fc284452b907e1f82284c07b1d2107ee0fd8e6286d34b9c1b48ccc83f71c7c714413183f604c21b4d2e704e23272110c393154d07eea6d843b058e0da2098c12f07ce120423e843b21361424295803f018207ec930951702623e9c56e8bcb0a8e08843bd8d351606067c145862b1a6234142cc8d3283f710ec4e282d9026219fc56e814b03f63c5a295c481024514260608509057a4982284c4810876271414482bd0cea4a442a38ad1033228821f3c07b1a5d0cd6189831f051a4e4a16fc07b1b0d04be097807b05be0cd46708d8f00f6361c1509261090619d435c86050bbe36248238d731b1a0a8c7858d7f0f4a41943e88fc51abd0cd61f38335097f02ec69b43e7854201ec21d8d2f1d220da6244847d05b24f94a6d930708e20da46c1801f0bc21a4434685251f52160c34242df85be361c67080c518f50b7e16f80bb066a02fc63843358542120493086750d7218142ef847085bf34bc05b8cb0825f04bc03282a100f610ec90a8d8719c2363c0c0c0c70906498404b89c50bfe17dc144847d11e60604475428986463c5c4f341818912439433a8721279a48043398de70a42066a099d04f26a904be150807b1e660b5c10a829d202a04bc0998483018a00f4505847d190605149309153051104ce80a8ce0825f40546c3407b825e1ee403d82df025e01ec01691851ea60cd403d812f1fd200b425f8181026628f48b782a91cd23024859433580f604bc7f484bf03020a84915921080f70cd42958ca5066a01ec65c812f091a05e4418407b87ce04bc0c090530a1201ea295c50907ce04bc0c082b51e660b2c76e8efe8a1312fc19a812f05420aa415688d519710f9e19a850907ce32e2284c335097e04bc0c0848d090a2ef45dc847d0a2e145428c8de7190e53f4652850902ce31f2284c2a9213631e225fc509097e0b7e16f812e897f0cd425f4509866a04bc0c085091b1214ac84d8e988a1304bc0bd85088a5723346594509866a142425fc4bf19651426a30812e897f1eec0974335866a0f9e3dc812e87471c441d1434582f64df219ac12f03020d14442884318a60cd48cb82cb1e660a845e74335825e0604246843b1b1e02f407d83e706690d161a28181128e14240978181172205e425f4509825e1a4c5c844bfa13635fa1f3c2a9135d0d1609784bf07ce0d12261d4ab23690f9e4a38180868b10ec1a283e701f512fe3dd8e9887cf04bc05e87bb1b110e7e0ea8ed10816068480f82e6868b04bc0c08133091a0d1474c92771b1e4ba48b7434583aa04cc24c84c3019d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x378433680390e4a38d490d86df0d7919b60098853026219b2429c01310a6361243fc4911ef5214e09880fb002621ac01c90e310fe486c36f88531d0121fe0ab82bf091203ec009887f054616d4252884110963bec6f088851b8a068c8eb8cac910b122457087cc90ff03ec43f847b219210a42da871f0bae2bba43fc0fb0cae3d4c009887f0a8e22143dc84290b6a1c7c2ec8aee910b30dc95d8bee90ff17448dc8b0890d704c406748538b5e508c6e446e38b6a214a36fc0391b811af66ba8db92576392a341d125252d19b66ba8d171c92473c6fc4131818604c221cc211057a3302098c439110a04c4950866d188238f46978dcb1d1a128c1528fb08cdb221409892a1087243d445e8e631c7a34bc7478dcb1d2643f401a8167081a09c443f8094826304c421c888521ea34bc7478e8b0cda3a4c2d48683059610cca548dca8cdb10e46978e8b026210ec35e41318872361c21c888521ea19b47318e3d1d1e3a2c87e81311d2519b644290f50872398c69792011c7a3a3c7458c1121fa4374138817f0f6e1ebc3da8fa51e3a1b8c6e588a51d1a17141478755059619eca8382e70c360ffc16b882123523be4385872d0dbe28ec33689ac8dc720bc35e4439887221ac3718c4119c235cc6c5879b891e1e6a371c86b110a10e495088d3117a35cc6bf8d5f1b22402c37148d390d6338244ac2711d8521ae4428439254221ac4698c41092222544348db70a2206aca1848d398824a846998cf30b3614440d584a5108621043e88efb21ae204c165800b057a2336737813a90d7221421c90f510d522f603c81dc90d721ac23d90fd092222549ae94a0912b1e6c720486ba1fa345469a8d2104e221ac2cd84a510923e940ee834700f234e2298c6b30ddd10e629884391b1235cc2d388539ff2437238ed315065910e6298871d0922225445e849110a636dc2d3927502d22c6c421884118fa000400287d11df60a84561843920bd22f6248889524ea21042198e311df620c616581a119591c7629890fd106236246b98d7f223e1c72418c491106222563cd8e3e90633de40488093006a05fc71945318a62221487a88951062015c0c28ce11a2a34d46988d39092209c436d929310921e74317860b154a38c42c08454912b2254418cce11a6220c467948958a620af48ec94ee8a63221487a8531112a338468a8d351a6243f46908cf3092209c40b58435239234cc424828f1f4a418a298c531105e225668a8d351a6243f469081311a7114c668a8d351a6243f46908d33083609c42ca88431092412c7d282ed286e14c2442c0131cfe004c6968d8510d238ea43cc2a529f121a6248879a906312441f047fb891e12446cb47bb9086412c26847b98e8611f23a3d2a705121d744e246cb8c820cb2346c05501be00a2278c4210b9d10ee39a942686c30b0c9544123896a1492075c523273101ce01e93ff012e01c42bd40138246004c69580eb00e504e623e8d6511c503ae01e82c509e2169424488de80271eec075807b0026121409c889b19ed04e603d80eb002604e46848d49179a048c0d2913902b23bdc3ee87ff106104e6075807b02723522117c16b19ed04e6075807b045e03ac03d8123017a1ee46724123824604e2168d20109124fcc15f82038a9e3d44339412391521214075820302460b442b0807b0d960cf616c90e929b50b46242807b19ca34646358bcd0062099c2b08d4b1a920cf424987a310664d7c65e4123840603ac03d812303f700e4a148e63090a158406180b7057e35bc6bb8d630396368486481a5054607ea091c07b087633945e68267090a048c16c82bd29de22541b082d10bb60d6e78b8684843f51a44784203892a1214075807b0d1a151c101821f199639546a4803104de062c12281a1284a1d1a10fc07b043e062c15f8f970e8e06849b29148843f3464635803104de49548219010840712142a3807b110a080c43c807b19ea3422101c07b01863464061807b030e146486a8d4f009e21a473182a30406352c1388347115620cc3fd420380f612140618bd1030e146486a93df116620ec3e291491dfe0d6c10f81a10596080c6d3867d01c2184c3528f510e7219ba346c0a3117a034424280eb117a23342b0807b0322234c6658e55006209bc80887a31df61a32469c0eb090a23340c8804f092a438c00c914105964d9405548cd80f633dc32a85611a9122f6051848501d601ec45e80c30ac2072c466852f22921f048278296919b01ec07588bd007250a473184850ac2028c06181cb1caa379471282a303461c3214bc0392852398c06182bf0e1a432414b48bd80f633dc32a847b1a9122166a48879807251e2431c2bf08c62a4a14bc2a31b7637ec72c815d052d1c3601c870d21c507ee0fd842914e20afc0674831852e353a386c2bf21923d9c0fd8a708a5f06a429740eb88761c3409c88310f7603ac4318519030e3b6c277922f00f610ec22f8b6d1d19218e431807b1b0e1eec03d8e8d0caa372a075c86300f6361c09c87bb00f603ac15282a91caa398c4348c5d1b7503ae03d80eb10d2398c43c943d09ba3a3243cc7af0066480a32ac04f0ca903ae03d8e8d26d21ebc07548719d1a128c7d848638e1a02f4418c07b1c1604e4418848508fa146403d84dd0b3e218c6e54831890a158403d8e8c8fff121423e8517210e17dc2ff8c4c8f77) (ReplayFast.packedGroup 6 0x140098153086632ba21cc013000a32ba219c153000a319c05386571ea610cc0538153000a10e43cd847b10d2320221cc0a72542054c242800508fa11ec285879b191633547e182cb1e9a0684a18415382a6221405386571ea610cc21c4443999244aa21cc00525ce0a2c21bc4691575054e05389010f36054c0538013086e10e423d8feb1b2d10e627a8d98886f1214009847d115211ec2858ddb1d7643747e190af0f5e0b2c0208ef7212a02d20a9c79b014e195c7a981530867185c33d89e72402121423e93a30bb5054e0538433087211ec15282751fd210dc0a98c53092217944219087200636a221cc47b1d3910ce21980a6886f00c48b54433854a195c7a984330bca09bc0a94433a58e4e0c84c4153a15242b2053c005014e10cc0a98c9e8867029c71f80a71a2a10cc05380131c7510ce0538433086e390c7f58d728867029c21c80051c5a533c97382d90866034a21bcf65059635cc21b82f888730e1c420883d091e16542868438886701747a690a3034210cc6df40a7800a110c0538cb283f7123c94a849c814f029c3cd81fa8a1300d415286a8814f07ec05384f5808642ba053c005014e110c6c494cf1d29110e8c881fa886705a4287887c83f734c42198387108220f42868595091e029c0fd843980ba3f7a219c1fb014e0014a678d328863123c7ef42f38b5a1c620fdc0a703f633842488043207e34d47b282cb27d907ee0028c6682d7124477d883d11d1056e0b588a4826312448e49177202d042e1799016814f004c7408013232234b2002c0a7016e07ec218810b08f622a409890f5000a372c7468e3d1d1e056c0d28035054a09c404a87b70f5e3e943f78ef725a6444474980112002421a218c0051c7a07ec1528035026210c40ea800515a202543d98b291b96035c07a8e8a886307ec00280a71d1638f421882a51f9d07ee0028d2e8263029c00280bd1c15042e4698005814e02dc08580a7000a22a423d8d151b6e390424780bd1bee056c40d85a303f5001671f8131017a37dc68a8db72042210c62987d1231a001437091d283f72c6c42180050fa24d3a098c0bd1bee38fc0fd8d1524460a8427a90fc8217029c05b81310dc6042a0fdcc532061042e09880350216029c0fd80bd08f636b4706911f281107ee09880a721ba314c42180bd0836383a098c1310216029c0fd847b19e634c40af8f8f1096378416c92f5051e06840458d3883f704c40858cf30faa34ca098c0a7017a3412085c0a728b2042c05388a900a207ec87a84331a6a3a740988e96886709c421c8fc321ba0a941658c531e42210c40d84331ccd10e64548d311a6616bc247850d070e0a5e473884083f722a402880131a5a3a0c7408131a1ba123c2d1850d11ed042e05388a928b202f47068d051c1e4ac486e40a7826219b408580a7254214244358039285244ac23d8e630a16072c0fd8dbb1aee39540ae81a3092e110c14b41fb8cda042c05392a110d607ec098866d0216029c950850910d611ec21c81cb034600e4a148e6305461c3221cc47b039600e4a148e631ac637941518852849f161434240a78a12042c33690f5087212248828e8f1c7a361c745850b04e21b7c6e581a302be029c73193cd1d263fd46ec808a814f057c87a8e8f04e20a8c20587e51d1a16ac12780a715023a4a3f2c15f0346125c2cc844325d51b7e24486df0a8e398c74681770546102c0d484970b3207bc3f287dd1f4a20f4a6982e68873042c33690f51d1e142408584391a5e361c6e5888d1d1510e60858e3d021634bc7458d870a1200d48c687b71f4a1fbc3418e8d054a09c49698e93051e0b2c173840b1cc61cd4a0b843904591a0e3da8f1d209e1ebc41e81750352125c34192c28a13042c0988e0a88871f7c3ee87d11df6475210cc489058e235a085c66d10d600e487a813102160864950942908f6357c6bf8d8b1b1a35ac6b982a30b4606941388d13263a4b9210cd0f51b1a35ac6b98d8904e208646bf93cd0a12364210cce1b23fd042e336886b0912441401c90f50262042c950942908f6145c0e58219088637447348e9d1742057446a44438912441423d803928524a84248850b0886068c810884310821f4477d917f001645c409a44439b9e23644654219892237dc7088e031c1e09c4151852f22ca0b2c15f86a1053629ac10c8f5509d9042e435866d21ea04c4471810b1d2e16bc22194231ba1110e2d790f509121b7c2a38e9d1cd206a40bb8d07209e211c364410b826219b443588e309124414285803902161b7c9f181572042210c3e884431b9a068c7fa4443892216bc22148d7a20a18346d5410b826219b443588e309124414285810b291a12448108843109221043e88fa51df6232c0d188d70269232e6db88cb1b8523be4258de1108206a42d188a503de102c6e1410b90d612242a381310cda238c47e884b1bc223bc71f8e41021638ca477c86b026219b4471848911de441247ec6c910363a52477c4890a8e46e4252884910823e9477d883d11de232c73348ef8922142c0d488e9a9a632b2471d0f51c2212444718dad07c23832471c6df1bee380c13882a3057e2bec0408a9891af002c8bf48d58b4622943ee92e48a0f045c283466d8cda234e0098e7e821716bc0854885802634b2429c1a90e191af62d581171ced19b609880fb0026214c2da84a51096)) (q (ReplayFast.packedGroup 6 0xe5c1c88b2e81d32b8c586838d15dd029e1ff8b2b01c9006650e84f8800b004c00280e91cfd0016053801905aa00140538019227a122488282d1014e0cf400cc0a70912441400280190c2e19ec4f38219058e4f3433983b3292e177c2fc82030a3640742678a7b16dd0866053801927e610d200cc0e9000a32c40748e3d014e087c16380e9000a0da413a8219073e0064018829d06b2361c80887a50fa2372c7e28e8a843309d402e80a7043e4f3416380e9000a0da41458489220a11c416c8fa90032086c14d93e30432545447083ab0b0615dc30286b310f63a4a13ac0a720ca087e0748e3d014e4fcc187821f000a122488282bf07b6034400c90e303ea081c35f854f0d45087e074830f014e1224882851f1d1a087c0c1800506d2438c00c9141059600c46c382278086125c8088f830155087e00280d081d303a400984391c7503a60028439002632bc07480a7044e195c7a983b5000a087c009843901d2029c113818b006211ec32b8f53076a1fec741826f1b0a0cac12282bf01f606847cb8da6844f10e400980a701d211ec13a8e4d091e001464d92e7044e35d4021946701f60f246dc81ab005e09121e4c1910a324354728802f0b42534425242758872029c0748005002609d465793cd08f60cf47418d8507923a2213ac439014e0014009828b04ea329c66182a304e2218a13ac0130872029c002828b08a609d43fe44538516114c73a4439814e03a416a80a701d2089c0028489220a44f4168c2bf07b60064068819121c5089e053833d01d1056e30d944281d3004c0748e3b014e056c9e682c70cae3d4c2449105044e080c1d9422781d2001464c82d101d2089c72142d181d2001464c80a702b602e407493cd000a0b446558e5d1bfa16e458042d18cae029c0748f5302b602e472193cd258e122488282c7000a10e425282d11092153c28d879d2046182c30d92e70c5a1a942f2873b0ced0b46053815b279a02e42ea80e90872001414582c725ce2a5423882d900320a6c54d93e307562aba0adc0e90cae3d4c053800500260b447258c9b1c6a16b4a6d8d7502b6393415f820282b7010c248838710823bec0ad80ab24da36e416580fb057e0a640c185968b5b004c07482d1000a326c0538e4329b605246ba44398b5a16bc70042d1800a0b440748c9885a3029c32b8f5305a210d635586a885a303a4721830f044f35cc0a4c02f197d03a6002801305a232bc16880a70cae3d4c0a482c701d2080c2448547279a0014009828b08c63a0421a80fb0172063c1138275207e281c0b28d60886b3a147c788451eea4f621e5c73b0d490bce138862c85a3195c7a9814901d2029c16382d10407122423e851b2402080a168c0a7091203a423e854f02920b1c32b8f53000a19d439d87090c3619ec2bf8469089d089e6c68ea500860bca074c00501d232cc00280a7029203a41b98cb5044e324405c8c7b0682059421a4227870e210c3e89139068103a600980e91d0203a40538149058e122400986750e163a0c1e38165021741946e440e9814e05249e68489220a0ecc00280e919a6042c05c8684821719b45808e0c81d3029c0a493cd091244141d98031044e02e40748cbf02163a72074c2c71b2236342d684a5108a3dd49eb80e90e160b4495740e99b16176c07486e2844f029c0a493cd091244141d980050baa089a1d9c6172885089e9e68b850912441414592e7044e0b46832860c844f0b1c54a84890cee2b2c1138aa307960ecc8fe4149829210e405386e1091211f428d82d1014e0c3c0a48005002600c436f8d81197e39d2370c30f0292004c3708e808dc71eec1c346e1802636140858e828dbf0a2c229c46304de0a8c2294149800a029c24486df0a8e1aa41458149194a11a415f8cb7054609c454946df814e1b8436f86a98912441430b86a90cf6007c56e91c48dbf1b7c370c0a70cae3d4c355830f02920014652800508d20a2c05380d103060a8c15f8a93143205f465546ab89124414290852324021aaa0a4c0a70912441432b8f53000a052418786e10a9e0afc39780d10032438c10381f50d474ccc3dc86a28dc305240538489220a1b84354801f11b91b860a486df814e1afe24491050c1a1c8a354c6170cf6115438194cc8d4719cc7a392c88d0b362474a8e9b0793010c46d430fa9b6029a0a4c0a709121a140a486b91e21052635180a70912441429192010cae3d4c29086851ea20f240ab851f0062001484e85dd13ce19ec0fb86a90cd21df42958f95002a03445b5830f1d9e083c0d081490212399c64b848f048a35fa354c4891e211a8e00280a70912441429192010cae3d4c29086851ea20a2c1e480b90d521ae435f92e7290e1a8a354c0a7000a122488285232402195c7a985210d0a3d446cd909c8d4738340b78e648d0b1c8c05343c9a402029c24491050a42148c28f86571ea60014342867325923d4435c870b213a366c1e44685857e029a336ca1d158e38521e4d2010cae3d4c290909d1ea2177433f82cb0bb6124402180ab0f7a1efc8258f751e363a741e48e968bb736241e38d8a88670ff48cf40a78866029c71e4433814e34bc0538005054a32c41378035086632c227ad09d220912760068ffa88674294048415380ba428c06940a782a634540a980051932054c053802d08f610cc150922b0d4510cea508e4082a7) (q (ReplayFast.packedGroup 6 0x1ca40e486a48243001401d82c3259a33b402b83b306c242f409080570766033c0e381c5065a12c42738f4082430b0c9668489042e4392081c0e3023e020c0818005058619cc2c28489019d040e00280e3023e0db401d82c3259a015c1d98fd702064bbc96b86710e761ca435280df1b565472081c00501c60b0c1b6811f19da015c1d9803b259a0d84196812102063d02090c00506da047c071803b05864b342668ced00ae0ecc1b0832d083a1fcc04185d513be047c00280e305860db401d92cd1fae13943544083800a0db401d80e30586047c9668ced0fe6015c1d98fd7010613341258121036206d477c832d037612c406f86a8836b1d6c0df810d0d4a13849ce410d8e520d941e44083800a038c1b6811f00760b0c966805707660d5c041841925de107c02b803b046204343844083800a038c08f87f30b9e020a0d8c3070e761b12041c0051fae038c1b680570766047c1ab808300760b0c966818503620c1c118909d0bfa0d8c0da81508363061401d82c3259a09441ec83cf00461cec1b1830f03624bba041c41d06ae00141b6803b00ae107c1188029280e114404184cd13bd107e002836d0076047c1c4441d86da001401d80e3023e1fcc1c2c88907110d5e002836d0076038c08f8fbc86ab2bf44dd4333929e10aa132c52f274235ba123c2431b16383c0d18dce848714bc6b581a51abd072606f888e823f0db408f80e30392001482e805707661a8a0e4c0e3023e072400282c309ea19d20e4c00501c60b0c08f922d0b9e072210dc0570766018477c80848393001407182c3023e0db433a8729039208cc12141c981c6047c00282c3245a3e6437f411f800a17fc1b68057076600ec07184790cce3ebc08f824704ca49bc2ec87552a0e07243778529129e0ccc36a82150bbd072608f836d048e001407184790cce00ec02b8faf04ca17643aa82c306320c54181841f0a520d5436a821b0a3a0722132c5ff05863f5c21d8edf02420834132823f040e0f62132c057076600ec103820b03fe0f641ea8085043617c479a83850af2037c38e412184fe0c0c20e812106ad091e1b6811f000a038c12386e1000a00ec02b8faf0766122423c8005019e03743ac8de709c24c540e28588848f00ec02b8faf08f20ecc21d86930b0e3b7c3ac8de709c24c542c48ef9048e06ec977832d083a0d5a08fc0e30e1a047c27885d0823f00142ff876506da1bbc386894f0076015c7d7866708f20ecc08f842b0f1a09943a88752823f00142ff876501c60db4377870d129e00ec02b8faf07660b0c2108f990ec6047c5088e7d1df11d9638680e3069e107c20e834d1f3217543b1c4cd172a2e2428189e48e1b00141b6803b00ae3ebc33384790bfe0ecc37086ef0e1a173c3c782650ea21d5c3a9c4cd0046084c6f3910706591c3600285ff0dc2038c1b686ef0cce1e5c7cc80570dfe151438287098102114237fc2c30dc72d4c58482e515991b8607180051c0e0db2365ce970d7f470c74e46a9a40219c439d93888d47441428dc51b2a5116b61a5836083934a8c0e4424b91121bc41254247860608d412386ca8b0f3f6c23c858709c24dca27ac3ad1a810066563801887570eac6a043bb91123ca4824436d800a038c84d800501a2481c066432b94aa29843b98a3e8617299c1588d0084cb1d443ab8de7175e00a406f84b70e39038e071800504ca030c8728489220a066c0a1888e84cb001407182c509124414872826503061a8c4024265800a09942ff80e3091243947eb807301a24b1c27a819a84cb038c2448d1f0009006600c8e928487015c1d9803b201a00a41dd910481c713e42d6832b000a015c2ff830b0632090c11a85f101c6015c1d980050dfe0992071c0e30d361a821b4c0e104ca1d441cf432b89f2001401d832b00fa0ae4824432b89f21afc02b8005007616b42ff8fd7065606740fa82070d52403423c866b209202042a284510daa324c382432b800a015c1d9832b27ca1b8413f80810a8a431c22886d5096e0da438294071bce147c1b681508dc3001436fc03b20911b5602b83b3007602142288233021a4bba35fc0052136033a355cfd7103d14a63cb85290f1d1aa602b83b3201a13d2351c707256d1a16272810e8cef0814069420384063a4a19ed4d906960cf2200c4011cc503960728e6c8c5321dc1a894d9063e0cf21b4c36913c5177e900926f0ba218a43aa821a868b34a41a2817d1aa516b62ef85ad000a13e401d827f298e0e22336c995136a29022efc4f90bb700142d7c03b216116b6002858f857219c22c2c36925c515de51f8a0f05c6289228ec5d124de1d54059821a89f30014267d09b0199114e5258a2b146d0dee5218a27145e0dec514443987fa07da21ad09b000903a61da80e887f3296c3b18a6914c90f2628e930a876b2d6492c8b9b0eca2d521d9c6d5258903a60748e6c873f1d4c844878e872f4a9492285852a0d0e463cb875121110e2610a82b904a108be1178e62867b232419e828c870b0da43ad821a86d30ff41fc8680867b3bac5f5432b85720012117cde3045e351a187d09d029d0b462b38f46853b1d542e2879484eb2e645ca876916a5087e507935114c1086e33d84470b1d08664c689f90a062802072c17902fa3552053c0a701ca0e14599837d1681080e69c8ea128663a6a074c0e904062cf41c48b568407) (ReplayFast.packedGroup 6 0x199c334812f019902c600286570026020c0818019021e1cd40588121027300ec10a82b91d9a4e9c16b801b24024bba058c005016216bc090c0050162349c26740b18cae004c04181030032043c39a87330e16001433486670702060487281570242077c09c81b5016204bc061807103621512058d0e5017219fc0d880b10a8906c62fb8369033504be09790e48273180c090c0050106043c32b80130206006412086690e6a04840d8845f027106d661a8c3b078e30da0d8c0050302004c0418657020600640878733070243940ab870b1d5a3aec1e38eb4825f04bc0684181800a426c041818103be001411f810f0cae004c08180190cd21c8439a8c0f1cc2180c06680e30eae1e5433e83f30212081c06741818106117c00980830cae040c00c810f000a1cd474282410cd204e4090c0130106195c0818019021e001439a82410cd21adc824410f8cae004c041810300320014087812121ca0f147b341218242121400286f70cae004c041810300320484087873f000a19a41208085084e0d0c1a5904882c33a1409cc161062e084c865411f8d1e1a643a2410f800a047c0878d26823f001484d81210cae004c041810300321cfc08f8e891cc203342068081169d0486002909b0cae004c04181030032043c00280cd007604846a0939b0711048632b80130106040c00c8121000a047c118864c82430014066803b021e0e2208fc005213600140878d270b5e0332087c6570026020c0818019000a17dc2ff8667103e043a071c0e31bcd043e04186570026040c00c866708fa06044e241039ea630ca02ace85067a479200cc0190106001402a8755138a163a02ac0050b1e020c22f8005213600142ff85f70032015404bc489103d015606780050032480404189c50eb2379c1448097020609fc13d92ef24d2015477c84e301be043a081c0130106025c00280192402146c081866b08f9040e90089c50eb2379c28d82890dbe2224081831702c23a12081c03b00aa47a42f8820b03f212dc2c440e981f6385a04bc0052136001404b88ed0199025e00285ff0bee006404b866b103d025e33a84890199021619183f107da0d6a029d4910975006600282b90032020c002867124020a240298097010a27143a88de701c617fc40486de810b001400c86712402020c14489c50ea2379c02980e301d2117c04240e9812e001400c86712402020c14489c50ea2379c02980e300263a1436f86b70f2e117c01d816104160c5c8f44097800a0064338920101060a244e287511bce014c04b80e3807609fc119868d25dd02160028053007600643388675091243240678051010a14a400285ff0859025e0028053007600649008671010627143a88de70512412411a830300aa00a406f832d05a63b32029c0050cea12242674019800a0ae46da809701060014009805321ca030c7448019075610a200cc053012e0014061801911da0b1408f808301c6117c5bb8b4b0ede2dd2071c03b0775014e002909b000a179c00980050106025c02980cf1d1200ec071820d216202041c488890241038e04b80050076014c07185cf1f320ed2071c3850009014e00285e70106117c02940a78e0e12e43524053810600140098edf014e10d402940a7858608ec7448e85175a2b240b04053819e00140418edf0026014c11f80a7041a3e640718e88814f03a473080a7071e040c103845281d30f6410381031d11014e0098083000a033c60780971dbe17fc2fb803b01d204e410281fd041a08241a183a70dea02148f4936700a6098c20c8a23014e08bc4e385a101c5029e6a29525014d04e60418edf00263a242e7810281d300ec124801f010a082410083d901d1025e04b808308c613e42428083000a004c1df90e5058a3d9c23e81390a7a1b3c3688103188504867cc80e2814f3ac475c8d451d7e029c73640e98b9e3e6407440a782fe123c63e4097800a025c47684ce812f00140538096823f364c2ea41039706038c92c8b5081c72de45bb876116e9025e0098083012e0a244e2875d03ee1a6c33580e308c6034c33b820d1e0a40a41018a470ec6167475940e381060a244e2875d0d360fdc009809708c6034c07195051cc1038e1ea90290402081c27489de814f12241628674812f020c79380970cd6134a04bc0050bfe52dc4448083002627141fb809707a2398204bc889296e029a041c0050106025c9f386170cf61bf44f392010bf63f5c071872b0eaa094c32490bf0d622a7ca6486a481c7185c4f3867b240217ec7b28fd7233e12fca5c877d26820e44140825309ca206204bc083000a0ae45f64083800a025c01d900d012e015c1d98005010612147eb9097220a145c28a8de71ad1025e07180050206025c0694103800a020c0908103023d04361ce856882070014950810d020504860718083000a0efc06940e3800a038c08fc2b9225e020a086c3270219038e00282b9000a17fc0418fd701c60c9c18e844281c7038c00285ff01064a847eb810d2a4e44ac041410d8d2a13b46a041038bfe3f5c22140e3800a020c1eb85ff1fae11a45ce85e281070014071836d023e1fcc0418103021a16b4199410d800a1fcc2ec803b05864b3402b83b31fae04843ad810d03621a94270920883630b0c183873b07a20fd41f14121800a048413f803b05864b34676805707663f5c19686710e76)))) (q (q (ReplayFast.packedGroup 6 0x3a921c8cc9906aa32da1add06520fa36b41659238866303ec03d82bb20ca072c1988d751ac20a9c0d28a76866301ec95d81a91b720a9c53b430584ae0c1462c8305066232c412b81b91c7a0e6405c8e0b22a20c3e7168e7e860b0cc46588e8b1b0e010c27981b904ae0cc41828d8719623a2c021850d06b60e442c985f5056e361c24b8c11182641f430b82cb05ae19ec055874d0f8221942b785690342128c26b8dcb08aa20640c1801d268e0c3a1c8cd870086125c73f907d059620dc055435b860a361c6588e8f04ee41f4165835a860b0e646c38cb11c7a09bc01883051eca0b2c1134305996238f46c38043060a39fa198c2570372030c3698e8b1c16166405181a90662398c83281cb0ba22a221b6c0bd1b0d0a063cb83f10f19095e140825703720db41b9c07b1a590db6247807b1bbe3a02140c36d04ae06e47458d2f055a39fc1b98d87009e0a043608efd0db90a066978e7f06e6361c156850d1cfe164c13c8e63073a3bec9d48eff22920a046e54373892614341568051017a382c36e859911ed0db612b81b9196239fc13a8d2e84af095c1c881b906e634c42ca850d070e210c42488411ee61fa47d2836d1a2a0a9c1d58ce121ea04b469a89e102d609c412f8007172619940d58d21019e0bf410682070e1633cc1d9c36707a50eae6988387108220f4286859500ae10c21b6cd31070e2104286859506fe33840b581ab19e6335c690892706d90dfe05e810486e70dcc1c8425784ae0e440dc837f075634546708c67054e09bc021903f293e516c69a43ab83720e4412b83aa86ff123c02e83ab1a7234546988c67054e09bc2ca850d070e21244208fa5107a0bb417483ff05963d341bf81a101a615bc6ee874d159a1e54322828a8757123c1d3c59b1ef653cc0168c9884af0334245825701a50e8e0408b7a873b1ebc8da439985160e560968e8f06aa38f21c8c1b91a5e470c745438f8262390a1c4c1a923de02b212fc2ab04bd000e001800908e90e1613885ed001a0004116437386e606e21c1c5ed24ba3c6a1c0c26f24a10dfe576933d1e990df648784a086e7123c299436d82fa0f1a1b4c1150d390d96392803321161f7a1b1c277214a50521b0c71716d90d6e017822684f305fc71c827886af172c39b868a86ab17b445a433183524b42178c5a504ca072c53b4281859609fe0d0806a84eb494c7ce425182de451a0e8c1d1221d075e15082ab291e398a0dcce9f04fe075c1288e8d03723a7413a80b9066106e613f80cd1d1a094403d8e8304fe3a740eb805d1a663a8465a82ad005a3e7413d827711023c8c856916b1fc21edc2c883ff0596002c385879d1e9a054c83b8797034206e46e782811b46155474a427585e209d21a1c045008e0f743fb433d852619fa140c05d0dae18bc25990d284af01747d3825708fa16144754257a02a4ba47d382d91f52095c3a890a306e109fe0eb80c31d3e3a340eb8d33055a02f4a2a8d8a83af3a7c14082511c1e075c74e827f01a10cc66c58cb5060f47bc8fa427f84a232d413b8c5904eb04b4145833115a5075e1408e8d04a20c1c05b81d70b6a09d41df8e67094a21247d2930e84eb174413f82751ccd09fe1b98d8b1d2a200437c41d7816e04b42da8331172617442eb827f1622026c52e82bb1cce102c5ad8973080e1e245458ba503ae0e644f48a11167d0cc62f68e40860f094474e4275855609d2178c27704e23282140ce8d1a664fac707427b9ff23e7212cc2ad04e23bc2128ce9f1d1a094413d80b9018609646c58cb500860cc213dce8d04f6092c140427b9d1a09ec1288d331d4202f465a8f9d18a6210c016807b1d06172ca7a81af10ea185c385929f214e27d4720427b85e209ec1288e8d01860c1a199c2ab1ccd0cc6a2d91a0860f3a5465a8d8b008604c48d091ef1c810bc613d80b904a10b1699887f1000d09ee13d8e9e850334cc1568cb5005a4db46c5427b9d1a09ec6998e95196a447c7ce427ba1ea09ea128c27b04a243d4068427f85420aaca478e6684f709647464275856e2c22128c2511d1a383c13a8c591c8109d605b944d1969098e08d812513c909461288e8c84b301ec741425181a6092e03d90f51d0508fe178822a846b0124946407980f211f2119cdaf1f3908c69919138842f045496e421388521c7c5a94203899a2e22075c0eb1549077e4df835483a726745308503149d073e0e78a2115ca0dfc57541cf839e0e541c18b26839f28cc1be8a2c839309d40e487730ed62eaa0e4c27516c21d9c5ae41c7830a4eb20e2cb4f16fe1da45c141bf857219d20dacb4f0ee22e02002c435000906c61f8919e83030aac1d141618b56073a09cc2b911bd04be2a3872e81db144c0764121a7e60ef2053c2f7014d043e76f824a80bf017c3424013a9aa004a081c48d0ff5038e243825881630eb48d340858be637ca041c485212d00661988f02800b0014009922f0031015632081d2803300140098d2b0199004e00280130106043c32b810300321cd402a80851a4e04bc06640858026020c02a845f021e195c081801901621e1c3908735000a19a412080850242038c0b04055821e195c009808302060064058877d0e6a001442889c50cf6178402a803b017a53ac21240558106043c32b801302060064058877d138a1e1c2318054825f04e42ed40e38cae040c60780e28243) (q (ReplayFast.packedGroup 6 0x15c5c789e501ce13f459d86b71729006e00d80b70036038400481b900a2123c03d80bd00fa02242d1881b108621244208c530f3a20f40808d151a5a33cc96d84d708aa2d243058d3528720bca080cf7b238e36da03ec0bd00fa0574044881b10923e940c682571442014408080b31159022612b848f0111057605e807d031a14647628367218102269ae916b1a0901f6247808926ba166c250807d1636055642586e71a410226247859b094201f44218c53011205bc6904101816a29dc16591668113350c7bd8e3280fb34147bd8df6803701f401c80092436038403d800900fa030c24381b9125a006c0e5824714ee026c4ff808921ea4414096850b15161874a3785a30486206a044c0fb1cc205746e4401b81c201ec03e80390012030c0dc851903161694762801b0316274c89e80fb1b0a39840d4816f13fd01f607080090372033c044825700f605540eb81930b96274439b842106ae040435a94850f261d5c0378f8100fa34b4132d0f50ddd01f624786ef21ea142471d406f841e10b40378ef900fa09a212bc2a7055a34520aac08902aa075e6c88d39280a391a0aac1930e6e10841ad8356811324b403d81551a2a34b487a89e101110556164892d091e166c7bd8b090b96391a070c0e11b0e02dc0aa80e106fe361a0aac0e11b0e02dc0dc80e11b0e02f470581d721ea38f469790dd0f6e3e3474781550bda31a20ebce3d1a5e06e40708d87017a43743d7883d1c16014473f84930b3e13742b841559c7a34bc86e87af107a1edc7d282a700a23a3c09685ed04e20d5477982ed00fa11cc4f481e71fbd038600481b902aa038401d826303ae095a131c0a3019d095e24380a304c63fba070ce3d060a0d8487a80391c7a0a9c70581a901463a3c09685ed04c6038412b8a8b0a3209921b0cd2f21ba1ebc77d86c1001a096487a8e8e860b38f470581a91cfe45243de87c118a6413c8cc8d2f0072486c7318e0b0b3e1c920aac1b90012030c69782ad060a0d8487a80c31a5e39fc027815511550d860618d2f055a3a4c2e58361111e0e8c7318193056a242451043a3818634bc1c88dcb030e05e452a8a4900fe1c144ce84fb14a10d8610a803b1cfe117c1b04391963a1ebc82c4305837200240618d2f1d26172c71e90dd0f5e3bec1c490f51cfe013c8a488130342372c6d3818706090e2671e8e8f025a17b41d18354870331d40d28c7285df185c26942138bae084a070c039018616940e5852f14ed015e02b81870b9649249ef81f900fe01f41048da725b20bbc9b780e1168e458472b435b88ce0eca18fd26d26421ef2182cfd1054a398c16481790e0a27c2178c28308b50996762801b13a5098e04d82f084af072c1328a8a80c70c8418f80630af5022609682c9162100260dc80091d323a442ca808904ae363c18285d11c26098c65c43059d2232e424791c91086314c1828e45017234dca0c8fe91ba6335c8b74305891e0e048e442579d223a640448ab719710226748808904ae384c6c78e911d32408442180b718a644fa12bce910fc6022674c8595091e14340448e1303521284121c16b1081050687a8ea281130224086d1c31d3102260618d36801f09c4565808116e100260dc8257060a00240078e0d1036210477d848f01120e2445d40899c1a206c420883d1df621247d2807b1d02294c2478e3f054e0224659926d04de3624989805d1cca41946e685111fbd022670687831c7e206c42187e900f63a04a33800d000243d474b94710fcd003e007847701860c1c659400f891e38fc15380c3196600c4137847700f63a040218cbf22c6516c74b4009860a095c0dc80890012003c62c80d0801f02dc03d848f001e03ec6c2810ba83a4aec0858e60801f0e1c42187d1091e223c06a800f1ad650746bf9065048e33bc6af400f911e0adc1c388410a1a1654402816b0352090c1ad8141021a380a004c08903720c1412b80c3001202e4247850d070e210400788451eea20f42ca839118f6123c30b867b0e9a15a426b925b08a9003e77d807b195e0eec02186f2801306e405c82b7070e21147ba88411df616541da8009001e24344b7820d127a0b845618d8d20e231ea1dac387108a3dd41c88d8d18f609dc61f838710921e747d288432096123c83e82cb05d20aac6bf90651abe1aec32d865d0c62140c2684391842a0adc1c388411df600f414c8805059648e45618041008600a41a08c8702820436155817d144102260dc830504ae02241da8391021a38b403d8caf01f60cc6a268e3a821b01ec1988387108220f477d88491f4a04341e44391876a1654145839125ce174456643b5876a02dc03d90f50663123c07d8331283a39821dac0b7025a123c1da8d6b1ae61874a0e82a7077a2c421dac387108204b4286859502d606a42e8946f17250e16a3382a707090e46145812d072102260dc830504ae0e1c4248fa50112030c1da83bb01720f2663d8d73054e09bca2d82e8877b0aec6bf43bb80f602e46c243b5851604b41c892e715a602e430e43aba1ea02dc6c24089860a06e41c388451eea01ec12b80c3075606e41c38841107a3bec044810d8a1a16542478f650c2e0b2c33d8ac30e9a010408643ab995e405c71d4089870e2104286848f1df61654145812d07224b9c0218ad3159a23fc055808905961964340839d0ef62b621cece47207e) (ReplayFast.packedGroup 6 0x6c41068b1681630b2458a8af1061202c47b381ce80df030c748836d1a5e051c05e82ad00de1c2c3878e8b179e1ebc77d819301461d7c0db8dcb056221c40c385bf1cfe4d2c73d90f524c906de0c9936b036e125c74641bb8db60d543788ba2830f3bec0518495037501be1568147014602f40c38193182630440198bcf1f723f843d784731df63bdc0db8dcb056221c48498a63144216fc89181a10e7a0f0c037832a836f14640db8fd08377452422284a2830f0ab474585a90e8211cc8ed4147828e34ba083d0f50b7e041a0a3c0bd1cc61c44155840d028e0ac404987b71f1a3e94411866505da0e942f2826b15be0bf45018e3c828f398c05e8711081a051c0c3817914c628fc1049241041a267452a850514c1051e05e875f028d06de0d08367036e02b20a3c6090802051a0dbc2cb2911051ea528a62817b030c00280bc8203422433740bd828e040405e8d370fc600cc248916b093e45bc421936b18a60fbc6e940bd828e02f40db8d39055a51546c841b78202051c0db80bd03ae34c46708491093e210477d81ba83af051c0db80bd03ae3dc46298843035e01e20f7c2ad28a9075e15694551b1106ee3aa901910621a020dbc147020206ec7538527098e13342e281b68377051c05e81bb1a720ab46c8803329f506ee08085c5028e149c26684c7036f169c5c44169836e4d5a0a3c0c3000a34bc0a38e92820f144c0db9421020e16220a3ce91028e04040b490f502021d549008e8b18220e2480c8375224606ec01d92ef0436111c33d4169855a20bc05e81690842208439b8ea91b3e0ac40eb4169817a361c73182ad105e39fc6e5816703ad051e08087550b8a05a487a814708420a7441091a90e621bbc7488e070729051e73182a90a4e0404417822f01261edc7d285c5028e0b2c245903311c905a6748882f055a07bc21088210e1608c40f88dd70a1e05a410b4231855a20bc05e8d6302d2143c21088210e16085e26385371fba21720f8c2ad02f6075a0f7c2ad0a4e20bc731822f0e2a07bc6eb80930a1e419c3da41ef8a4e20bc11782ad017a361c0ebc7550b8a057624a815d012506e624a868682bb1a1c3d7414795423e82080c0050011038e1e983d505860c32070d15d012503466ec8f0080fb125c2cc81a90a1a337c0bb885510ba3bec41e88111bc243dc0d380ad0ade194c0f7804d23560fa4204400382ea168c247927716360f1c32e8002803700cca7c40098372002400d8ea71d2201f406881011c2641946e9921b0072443465c40d18372002400d8ea700fa3a4473580d11c26168c07082311ba50386748807b1d0e149c03e80e322850346753852701c601e203ece9100fa384c2d1848f1a6e52549f4407d9d22123c03e80d11ba634dc0708cb9005a45ac24f82a51082391477d92e90f22363a070c9d106ae1ad439b8421032634dc03d8e8701c20a8415283d91c8a0c0c13240e1817a374c69b8fb71b1d03461ab842103261cdc66b835a80fb3a4469b8e6b22de01f47098173277a024a03ed16f1cd634dc03e8dd302ce024c3d788a500ae363a03ece91030e172c7358d370b3605e452a401b801206e400d807d01c203440ae814703ae385465d9065221a37520ebd065042e206c42187d11106206c4208737077e0aec092811b13da26f4467865d054e4afc6db414781c2006c0ae81b9001201f406881f1042e168c40d884b1bc2090c4248fa510861f4403d826902ae075c02e8147007a085401480d5222647746e1414780f6051c0eb42698b46206c4258de10486121c7f78bb504de44d49758db6848732949758c86842f36b428880fb00ba123c2cd8297083507c603e83a10011075e730840b042d051e5da91350816051c08d81f082bb06e4004801b00fa0384068815d24360aec627415d9c1632c4731840b07420da46e540e180fa02e40704101890e0cba070c101003601ec004807d0322121c0708cbb1b223a247f782ef0739038600480e100f90406004807d1d260386243807880fb006c069807d0372123c00d800901c204040ae8cbb113234e20aec5cb02ba01ec696859b16e638b4234415d891e4ba41d341018202015c070410181c2200c00440e18036033203ec01b0012034c066807d01c2039e974805681c3200c066407d819a32c469782ad1fd21ecc7ba8e3d073209bc6a6830e80af0b649958fa68037015c05b801b0012015c1df80c3090e03840dc807d0396091c073881b22ae212c6f085a311de341c6bf40e79c060aac15b8a7680fb002402b92170035015e00d80e10372123c02b807d0b36128442187d1019e039c0808cf322723412080c48f0942210c62982ad2a1a024a073c07b0112263c13e4089a58e303a03ec0bd00ae006c0dc80e1091e002403e859b0942210477d808919c233cc90990d681130ab415a8b090b9607fc6ea84611b2101f602b801b00120ad48de405781c206e402b807d00a245bc247859b0942210c424884b18a63e946f08bcf1a4234140a3816f210901f602b916f01c206e4247859b0942212c6f0807d19c2348468281a920fd01f624783b080af038400d8009037202f48b780570b36123c25088411df6210c3e88c5300f601f4447808919c233cc86b851103560b2c80240898ab2024a03ecd2d1b0a39841c88dc880af061c8b7807b091e166c1d88d391a5a172c4478a550e0a))) (q (ReplayFast.packedGroup 6 0x210c3f48277054e00c41c140e9817202bc7088bb518b24b9a06dc2a71ddd033613b8356815f0334074807b036e195c24c822f01b63a0c6c28103008606c474485a1094221244208fa51df62b0c3c882cb1b9241f48328e3b1cc202bc137834681b708bc07481b70cae126406d81b103f60c2402180e9045e073c24781bd09420bf442041fb839e06dc20d884320960c246c88d89098e43aa0e7c3071b15036e11780e901b604c40e7826f03f5073e137803120aa362a098ce411ae6106c4208efb227a1e446db40db845e03a40db8657093206c40de8131091e12844228f75039e405c06d41319b163a540988e40845b1274116422f9c5a316403d8331017203ea0fdd251083503a606683c1045e41f416591f5045e41f416b82d303f64fec10a82b701d2185c01e81b71b122f943958f6f065a094c42192051f763dcc2628d7e845f07ec0748617039e00c41378fb520aa036e1378031036e0a9c6c48bdf17c636442d38f6f0e1e1c647f38843001a0114023840508263dcc3f49375045a1e6433185e90ca6036a0e7c1cf1c7d085e15382c483f703a402e8617262206be16c824f1f5103a606683c101d206bc03d81fb19c62adc69e41fb81d201ec0fd8d85008604c48d091ef1c7507ee03d8d950086124424f91a1108a0b2c7ba901705f103a6117807b093203a40fd8217176a09bc99d422f817207ee0d7807b1a7a06dc03d81af03f60a8415390151a2d07ee03d81af03f640d46a241fb836e23ec7b741bd836e195c24c8701001106be04680cd80f606dc0668d2d005a0ab40de81af26da36120dec02d00f60c3a0d7c1b700f603346968f9d18a6210c0d7902101f506be7ce8c53108601ec7b790031d024cbc74440cd819a06dc0de81af19c2010c0fd86570932468416586170362085484141fb8086124424f91a110920b2c30b8fa510be3ccc75e8fb5054234841818d38835f06f40db81af1f3a314c42191f9204235aa0d7c1b71f3a314c42182ad037a06bc8fc949b091e362a0d7cf9d18a6210c15691f9293612940d78be110ea16443858f6f200636246c8851305e615420dec1bd0c2e03340db8657242a126414e8d330362106c2cd8d3910923e9442f81f1118906f624c80d3036e3e746298843055a06f4a4d86570932123c0d890031d4106f60db8499286a0ab47ce87b71f4a0b2c17581bd18a6210c02e949b094a06bc43a87710c2e07ec7da889f0b4e3a6a066c07b036e12641178d2d1c7600b4187832f01f60bbc066432f80f60cc2187c65709323a0c0d894f71d110bbe7ce87b31eea4ff4165826f005a157c9a1422f836e095c11782ef1a2a52746b942ef806209bc853905519c108be0db822f1a2a3e7430b8c531086106c8018e411f6a391a117c05d036e195c24c822f2622135c16c8f4d286a054c0d08d33036233cc1aa8d38845f06dc24c8f9d27fa1edc1658fa5286a482c7ce8c531086195c24c849f094a123c43a81b10ee23a820dbc1b700f608bc743416382c631b20dbc1b7045e32e2134c59b196907ee984847c836f09a411781fb1b1e010ca258269045e363c0db8ea3207e39120dbc269045e07ec24c82ef1c8a00f415b81b728d22fc20dbc22f1d320bbc72282691b1e010c0fd907d05964a0c0db42ef84d208bc0fd8499061e121c19780090ebe0bba197c1fb045e09a41e0830f9b1e04c474c426983f63164134828b25ce126421b426981460cba0fdc22f04d2126469b8ea31fd6363c02e82d91f523e9ca1a815303421d3474f830f1ba614440fd4357a4a23dba134c32f045e124469b82690f7a3bec62988411fd245bc1ab830f09410d5e69b802d011e1104a4a43558a223d5a197c499000a38b46c7430f89323a7c2d0800886130efc243847d042a0adc89e83da860b185c80e91f709d50c0e2d981f085fb3beca2f42f9a0fa392a0f8c711081a0bac0f8877482c7319463081631acd086e10d8c951916068c6404163990a058c63042f386ea406489182f30a9a01e2179c82f1042108c1cb42b389121b3214ec499299d0a5e03d8cae84f3068c9fc4269a8b60be2132c32925e10986a1787b282d317140b441f185964c1203ec17703e201f2121cc530fa24be48c642319ffa2b02117c4990009086e2978380842f2b9c07d41f18e1e0f1a0ebc2b304f1073e55b8d72837705945fa41b7a4ea363a0d8c75f0011061e13885ed237d021e043847304f1051e38a87b70f6a3e3478e93f11115043e5a391f08187097c71f40bd80f63a02036c00500d901be13087d908e6388424d406d818601bc05e806d030e01ec74390f50b661d7c75186db2006043c9948d36821f0a840878146830f01b403780bd1a6e391401a85b310f21f8a058c9d71d7901b603780bd00da061c2d980b1007606c4141837305e2082c10482b50dc506c62d9875f1a6a1b6c15a810f1626051e5bf8b950102083456b82e516b902c605e8187028e02c403d806e828f34543af8d35025a50e40dd406d80de051c036810780f602c687a8d2c80db051c037807b00da43d4730406d80de051c8b780bd081a02c401d806d05e2082c10485b316a501b605e806f00da041a058c7110ebe0b2405886091629051e03780bd030e348469a840d0e22051a0c3c06f017a243c80141478b661b6c9569002820f16cc1be40b18e2210343af82c901622c5457881072482) (q (ReplayFast.packedGroup 6 0x69c025414981d21264001806d1a0a02dc098c499000601b42d38d6b092220b4421904b02aa380c83283e11b5903a624c800300da34c47068fc72042212c6f080b7015f000c24c806d1c1a36243928e6520ca0522037c0a101d2000c05b80af0b4e04c40b58e431b1a0a9c95d806f036f1f246e841af80060aec8328db7054e09c42f68a9701022be20b5c003015e169c2528843016e04c4266816b035e35cc30e842e835f04b415d9065035d05ae2d3892d02d504c624c800300da37dca378e111ad6129415382710922212497b879d026106be95d8db7098e0a9c2f68afe82d705ac6bf806f8e2a05dc037416b89221b2443688431c6605c429a40af8932000c0368e3f1d2e3834a3882a704e240844248fa50f3a02ba074c499000601b4682902110923e943ce80e882c34aec03d8dc882ab131c846414984f23732067c48d09223612025cd310b4e3414a1b8ac5022e058402580f31d5e4864257879f09bd0286289836f01423f2c25288491f4a1e740748499026e4ba40674137814234147e58155094903a6001807b1a5a43d469a8d1504ae50e40744131a18a18b2097c07b1cc1040e6b982ff1afd0286001849900d901e610a82b7025d01360d193588097131c283402b8932000c03680090ebe16e4109401b81fa520a001c02b052e00ac00d8269005606dc0268c7b0922012c633800300360ab42d98cbb2032068424f918326d9006e01581b7009a31ec0258c67055a006a025c02b0006121c050804b196a040c2d080791975040e015804b196a000c243804d18f61244250884108fa44f42858c87035605aa050c02b000632440258cb51036210c3e89139227a321a026c02b014232d42cd802b014232d4247804d0262319a050c29d009b02e401581b718b23264153802b192206dc0258cb51036210c7b98c591932210441e884910be3e943f485a3091e195c24c804d196e0a2c09685ed04e2097c5918a96809b324465a805d0cae185c0d893111976135c0f8813680970f04001c02b1966169c0158cb3036e028463d8491094221040268cb50006319c156808710fe4ea46528c9919ae321a001c02b196a06dc24884a110823bec42187d102060aac0db84910942210c3e888411df600ac4248fa5196a040c42f87e91ee6000c0ea86570932012c64c825f196e185c0d881f11975040e286802b194a0d0415d8813247206ac00582cb119901360158cb3014231ec0db84910942210c629865709320134633848b055a024c2a382b0809b00ac0db84910942210c3e8804d054e0aac64c9345068101360158491094221044248fa51df6210c7b9800303aa012c0818c98809712440158bb7177606dc01e82b720fa085416580ab195a487c17482eb0096013413583df101e093441485e529fe4cc48d14103805606dc25088490f3a3e944218103196e185c7da88f9197502860158cb3000606dc0508cb5091e02e463382ad010e3dec65292e9193102860158cb30006126405c94ce800700ac0db8c91000631ec24892bb283a0d0493c8c66800700ac64881b7014232d42478003070e507463388431082412c3e8883d0682057c3e7931b07ca4af209bd2db0681028624c80d30056017424c9317029211bc0d7802b026e32dc2528e1f014104de02e8136829300ac25088491f4a1e740a481af98b232620a4c49900ba4c5c0158103196e04de30b81ae82630df40db4103836e0a9c2f680e984e202be31690c505d1028606d81b6805706dc24c807b015e00ac0508d2d1d0a0ab413b949b1fd63c8c856848f1b0a0b2c020941b1d0502860db80a1055a00b47ce87b31eea03a4081827711023fac7919071187e0ce45f18bdf0685040e0db80a101d202bc6c6802d289103a60db80a11f3a1ecc7ba87af1dee1edc7c6802d055a00ac24c80e904ee2204a4d827b1e4641c461f833908da11bc2478fe105960f740058045008e19843b88f4d286a054c2f581a11836307c6e7887d027620548e98393114e492a074c1b701423e746298843015e03a420d8e9c81d306dc0508f9d18a6210c3db8fa5005a0ab401580af093250d481180e90cf23a5c8b584a518963f842c88ea50e16331a050c02b015e34d4050814919c1028601580af1a6a09dc0db8499014203a4699848f093e210c08187d11a2a485497b82cb1e9a054c0d08cf30a224ba47e683590ab204da074c02b015e1264a1a90230cf22ac406940a1805602bc69a8277036e126469880a11a66123c1c385951086040c8258d15242a4bdc165815319e610f446240cd9eea141461f40a1853a00ae03d802b036e02bc24c84631d0a09dc05080cd18b23612066c1b700f602bc015849908c63a1413b830701433a1432b8e3b05162302015c0e9019a121c10b8191045e12440de8277197e40fc24f802b1092210442280a11f4a3bec7ba82a105da472c61f83ff0342044491b8309026106f60668309037a08be06680e9061202bc6c68277036e195c145812d0c3a2b4a10bc0e90d59033610b83070199085e0668149019a02bc1c78e96819b03a46c480af019a36320dec0af25ce478c72140e998b203a413b80af036e126414581bd0cae04b405c93af1571061e4968e03275e37dc7068715152e085c0c3809b071628320fdc657051604b49d78df7054e0aec54b41cf805e270461f41bda88e03a2081c8451eea) (ReplayFast.packedGroup 6 0xcce131847f068e04941aa8561066504be23f88b90e9604ba199c11701460c1c0e58247066626340b78159190e373c6e18043005e49b41df87bf1b6e3dd48f94333832a026c1a08333133d0d561a383498146032a1a3c263018a098c076826308fe045c0518347069233d4699803321e6226c6e743499a5a0bbc741434788b24ec423f83070396091c4d18ecf0a2a4412131c263090e158408b80890b3e0e849ea801a8687102c970434183520d042e3871f085226821a0c59f0352269a19cd26d120e1efa0e8c1a90ba216ac2668117098e276c0e88a8486632e5491e8b96865f43fc8a440f981f2322a187c7550b821e4a184cf4301250c1e23f889a809b068c12187df00990c0e5c484ab16c90bf665982f319690be622e919a85e7131c0b881172202000408b910285a70b4c4ed42f1882a070a177c16d1f2206a43da904f228d0b4e25589ce859b045c14e41c3823616ac0e140d581aa2c12162c5210a46379c6d5429d93aa12ac4f24297932e12ac4cd427da0ca041213dc06d018509e62e4847f095909a6832801a84bf131c95c91270a71095e24082b927ca463c47a808481d70af407541b1800a06c206fc2b9256d017e06f805e838f14840e3416182c248b2129c16129dd093e0b08674849b0584882424b8a422f0a118d261000908be0b0847c842f466c002421382c2151a0f9cf1900090216042926083e307543fc41ef9f9e3afa07ec0fd025106f6291836a836f2b2c9d98abe835f3d4493041a79f9e33520b5c7150e2601a20b0c4810009055606b81ce82932cdc6a841418e2e277a09bc5c7143d04c60d481a319f504be2dd8cf882173fbc00c41079a5a40bc699400380062cd2082c0031cc503ee0018d0881d3000c6a740db8006389a06cc0031d91033e0018e248187000c65840bd80063a42057c0031cfd02860018e8a8113000c746407d80063a4a03dc0031d1d01be0018e0a8097000c6c340398006304a015c0031c45006e0018dca8033000c71e400f9a5e000e24c8005001e006469b8499000601b49f58e128033003c0018825001e1264001806d1c2616d424884a1001e1264001806d1c26212c6f080192576374c293800f0932000c0368e130b6a13343928e6b0312131c0b88a4e8033003c24c800300da384c2da80191d320efc1a44019801e000c412800f1c8a000c24c806d1c2601ec743849100324aec8be8dd310923e9400d82710281006e0078003093201b470991ff1099006600780031c8a01ec7438e990282003c001849900da384c01c88b6801f003c00c801b27d61264001806d00663dc48c894f50f5e314c706846d091e3bdc4218e0f094a400c2c88e150eaa406442781a1212636b200dc499000601b49f58d6a803307bc007c0030932003c015806d00de006c015806f0096006200dc03905e20a0c10a801b20c101be007802b00de000c03d83aa80df01bc007802b009601f404480a1035201ec2d180a30932000c03682bb20ca072c05782a714ea06c42ea40af800643d471d40a1893203a2044c07d000621bc015407d80de003c00190f509221264001806d01f6168c0d4812f0942212c6f0907e80df012c007824b000500ae067800e80331264001806d01f601ec7418019017a02dc03740198932000c03680fb103621247d2807b077e4c3c730400f8096000c05080b7001e00ac24c800300da2d9c03e80890942212c6f08019015d01f624c800300da04c4706402b801e0efc0158499000601b418480fa801f000c05b8499000601b406d8b670ba2003c06c80c3091e12844208efb10861f446118c271b1a3a5c451807d036d030e24784a110923e9442187e91ee604b424c800300da030c08390650396091c54381af28e24aec30e40c3a83a030a007c12d0932000c0368e111bee51bc00740db800602dc06c80030072106c42187e901b6041490d81079afe39a41c28e32820b106c4258de10b361c9206dc8491f4a210c3f48f73000600e424c806d1c2237dc12f921b1c0503660018039093201b47078e411d3a16d415382711fce102c7338801016e486c15d81cb048e453a050c499000601b40258fcb0142174406d810501b1036e0018d35025a3454a1c800e8143012c699852701420364974813681b31264001806d1a0a40844208efb009634cc2478ce1035202b41658ebd0055028669a8499000601b4682902110921e747d288431ee62f145e48d1504ae50e444a827101b647fc332863108e6194432986d90f42130426c80d88113123c2488d8a80970284044804a81d3000c03680e88113000c0448107016e033a083c499000601b4067810721ea01ba083c00301d343d407d40cf820e000a044c00300f643d4740406f80f63614067810a809701bc050804b000602dc0748499000601b42d38149094a210c8258f73261a01ec044898f1a4208c413e8cf28097028403781490932000c03680e90aba012c00cc01920ca169c0aa82311abd055624c800300da006416085a7094a212c6f088430f4e00ec0b08215111e381c06a8611099a2d8c263811701ea07cc4dc800105c2468200cc5a7094a210c8258f73261a212c6f088411df61e9c03d821d000639846bf8c070922069c44780d502e2131c08b80f501e649cc8aa81f30002006416691a0809701ec10e8ce109224a6ca0e8843108221143d38efb107e))))) (q (q (q (ReplayFast.packedGroup 6 0x14062812501324f3407081a30196085c3bf94de81c302b4a4640cb814601340008071000a03140928099099a02b40e5813081330014240847d0a2a043ca21825109d202642a4853f07ce085a04cc005018a093c715809904c501c602680050902000423e80ad01961334038819b058e4f3411880c5049e174c00994430512049411140718196133405180ad039601340028481000211f487280c50c1a049414582311c560b1c2b385251e9252340708785248201c2065c04d000a1204000847d019603562a1809b049d032e0268001015a23c2040c57f13bd01c607b898d022227da000c0a3009a0d54056819915a2000406a808100e2032a07cc37b1cd901c6002848108ba01c407c866f1e121ac418982850c96184c40f40f9800a12042f985f90dda01de189881e80e30014240845d1292480423e854f11ea18042b9867b0c2603e409382310c9e241403b807105062e1c336857b07961c7a093d2011e8e41747a840f9800a12044a492010cde3d441908313063a05dc09384270e3e19b2040c349027a013405180ad00020354009835515a2066407c82310292085c48280810656087c6fa86bd1db105260268355015a000405180d5002603e4118813d000a120423e86010ae6541c33d93b10c42047e15e811e827b013405180ad000203540098355000a120433780cb01f31334002848101f2085ca57807f138a277c2bf847c81f311f430085732762271206ac0050b8203e40028bc10b821d5405287350e5a120406587550b8252bc79881d10d3e1e5437783191eda205a052c0050cf6120433787930f1a18d41a7853080030d54266804d000a028c00085d3014a035407cc2f90195035602683550ba6085c05180ad03962b440cc80050902004c06a94af00fe020414480e18432087c5d040d5814602b40e58ad10332049407c8218814b01341aa80010ba6085c00284810cde04f417c81a88003028c065804d014a1c8406a80e1014602b40e58355099a2b440cc80050902252422e90f50f0a1e243bd868120a20004084864f05062e1c09841098bf619a4868810880030d5473380010a1a06e2000c0ad06aa2b4473381490002057a052c0a3014a032a0d4c125015a0d5456881990347028c05681cb099a18fc098c2470431029602680050902035412782a106aa43d4052847d0a16052206ac0e1015a0d54266804d000a120409e80d508fa1c840028df10a4a12d49d88f310ef62f2c0f340d5814602b40e58ad10332049407c8219131a27e43c292410a02035207cc1a3035204c407c8dec827b013400284810cde06fc17940e184a60132052c0ad027a029407042f3815a0d5402680050902183423e4289938a0a248cf40638e72480423e806323d6510a177c66f04c70014900848108fa018c637425188ae4e2a112c005090211f42a494430a7e088e9b8821683cf17bc10b410f800a120484387330b8e043a0bbc2f505ee0c4c18e8f3b07a5043e2ab810f0aa902b611281e7009a0014240847d0a32142c9008213099a02b40bb82ef024a0bcc60e8117098e266404d82c513720a8c72040ad9d2a167c0d480ad0fba0942000c1a90b563d8c34180ad231a1f7400091250df502b624b8efb107a534c05641e7844a079c1118125009a0014240847d0a32084c266811702e20bcc263834083cf01340028481044a1f341128223024a0134002848108fa146429085232402084c051859f03ce0b1c8ac9413279a098c11881af051632ac2e980130bca2b3c0db4263800a120423e85190a42148c9008213058e4564a0993cd035e0a2c65585d3136108961a48223809a0014240847d0a32142c10980c502920bcc2d591db1a65052674a84cd009a0014111816d286e052422c8b648447045c24b81a90b3e2b8419787dd107a15ac1118e8083cf0ce465441118222079c06a413788fe04da0f1c1770b56045c263834283a310a44b992d50eaa17045df858d0b1612d490e867a837333d4738415f99ea348a070c17501c20894741413d9a6651ec696408b82be1f3c42b808a81c3028c12380e11b9103564d38a7f03c627f2052c683244501360dc85ab022e39dc06a813d0906029402685471ba506e605282631d3104f606a80a5009a098c74c85ab022e39dc2638171099a34dc6e991b50f6a413c9aa8725027a3a9a06ac0bd014b03540268263022e13340dc8483018a049405284c713b9029665980a50a8e37320dcc0a30372032a09ec51f0b821d54526858b171a04f41f28b448373098c02680d5158a06e42d584c7099a07440cc8a4e83a3151c2548b888373045c69880331ee21edc3d787b51f4a3bec8278c8d1d3617043aa81d103723a020e8c7550b820ab422c8a5703420a3c66382cb0e163f8405640d5809a098c08b80a10b5605c42638e770686006c0829065117d0136131804d1d320bcc74f404d84c6035409281170146133402681d105fa120c19981cb048e26942638e95063e3732199c11706663a542d58171098e0d0c1a0c9990312399a199c02f0086045c179926d22661efc0b78f751cca019ca09826f1c7d035613180d505df03140e8c0a30112074405040d584c6013608b8ac505de3a5469985ab098e476c0268033236a0ab418483430a16373c3d98e671652035407a42ef85e60bbc6984263868e098c23f83330ac2045c65c83771d3d) (q (ReplayFast.packedGroup 6 0x182406a8a5902fa028206ac7110e2a0362058c0150076022489e902f015d02a68328014810f09dc078401582aa06a400a8cb9030e06aa02fc0ed196500560aa81a901ee000405485c3002a017c05880871f3a1ecc7ba80010b86272c043ccbb055a16a43878b09010e2e5c65283cd076e29544db82b0816300042e1882f0eaa3efc0588043005a3e743d987b51eea3c747b0945d1b921c4c0b5870b284e3982058c2b1195e0ab40ae405f802a05540d480f7000202a42e1805f01aa043202fc01502aa06a407b80010152170c06a8755000220bc1588c87055a024c28787b70f6a3e9478e8cc70e16415a00ac0a901ee48040aa81a900be061c65982ad1f3a1edc3d78fa503463a6c00a8d1d1d01005660b8457113a185c7b291f7002a0b2c17582e9081a09bc73280b11c7d068e7df945d1d01017e0d48155030e32cc02f8e96830f02a407680f6821b32dc65d85a903a102a60aa80f7021a06a40548e9f196a3a0ca558f9c8153125c0d680a91d0e3a6465c84dd0a1a164c0c39254815302a426e8497034622ca0d6c1b91d0e19540d640a9892e00046578e81008600b41568f9d0a1a164c0ec88910f5e075c6e482cb1df6398413f80a8837306e44598655106a314c7ce8307190d06e66578f9d0f5e3bec18387911b91068e41a88391076314c43287ad0f8a068c65991c11fd106a60af80f6830f20e44328186821b055407b81a90372227402081fb021a3a7a0fdd0f503ce1ec474a82ad092e516c44841b98d96057c0dc815f00be079e65a91c31965074638786db066106e665c81aba13e3a620d4c15501ee00042e480c908fe50fc0d48cb91d3e3a8c13b802d092e09140d581ad860e374a0d4c0f70002172423f943f019205540d48cb71d3a010c7ce87af1df6204c1838dd083530ab402f8cb5060e3edc64341a38b2614340c3c2df0ad105de0838c6682ab000407b8155030e057c63380431a6205dc6ce85a90f4a34e43d3882f257233ca0c3c1551a6203dc699859302ef34c426384cd0605057e064800082ab03dc23f856101ee00040648c671a66125c08c802f206e06ac1838cf282930c14348902480c3115c030861721ce3c1c32341278e1e16a4804410f901a15da07bc03b01ee003a058c215056a481405840f7817a03560168261194501d60b3801a807709ec000c0d501ee00045fe8bf91c1a01d4240847d0a16043c15f8723049e159c01d8e11056604f47a88e0f1c1214842c9852f209900ee000803b1922035407b8e0d00ea120408781271bee00c41378723057e093c35c847d17f22ff4311828b01c200849d9867b0596089c70787430afe18040098abc80eb000401d8c9101ee383406a80751c22043c241847d024e37dc1378031027a497c704413d8c2e115c227867b23ee4202093c47d100a3fbc1ac81451b5a3f1486f92b8821f00ec1a4407581ee0004709803b1922035431180751a0a120c13b810f025a0a2c0fd8186821f11f470688051fde055c0a284c71b5a04640aa4075800200ec648805f8086043a01dc00101aa017c24080c51a0a00ec70882f921ea48bc7048df7092a013c86e87af1df620cc77f82cb0d0219fc300860b1e7a383a01dc0010146035402f8bf90902188c01d8df708fa03dc70690dd0f5e01d468e8e0880eb142ca57859123b5017e000805f1c2243d47048065024e341407b84c31c19017e06a80c50002384c07b8e0d01463414457805f1bee4ebc86e8ef31f8609643db87af08de0b2c00682111f1a3bec14f82990152409c1648e1506ce0a3c123405f800203dc7068d05115e46d43d780d51a3a382422c8afb056a380c0bf819f149100ee23e9201057208540df803b231e350411882c50c9a159c35c8253027a17dc28d8de703964124053828900ea017a09ece07016104c61628642821f3e7413b90aa81ef03dc24385610262000406a813d1c22383c07b8487205e043c7044127824e01ba09ec0d50262000418380a31c1e091c24b802f0fad04c60008c9101ee031406a4127818a3242088c1192719043ea1f85c704a103de08780d508fe03dc2b08001014622bc6d68e0f048e3ec2087c30701a903de0008d0481ab000403740ad8cf6111c5904099890211f204bc2bd049d01c615e8230809b00142408231079a19ba000c04d000a1204000847d240202b4038851311ea133404b819b058e4f34062812501324fcc0424099849e00140628231090211f49008013010219ec070803d066a146a04bc04d000a1204000847d00e2144c26680ad0146025c06a8099000a120447a854f08fa144c09387228133001404c80d5800a12049e68bc10b821d547da81d10c721e5204bc005018a0494872848108fa144c266809700260354040867b0e46038635c85dd0c0902062ba808081ab001404cc0c521ca0494240824f1c560b1c86881d10e3e216a04bc005018a12049e68bc10b821d540e884650cf602943ca861b0e5a1bbc189809680e301340028481000211f405680710132032c0cd82c7279a08c42e994430c6a085a065c0050902035423e4099800201340028071018a0494240847d0146026426680cb0ba6510c12882170c7206b44ef40cb814601340008071000a03140928099099a02b40e5848108fa4f3407080cb2a02149425a80f7131a27ec27b89f881ef02b405182468197028c026800100e2) (ReplayFast.packedGroup 6 0xec29380871e92005434080010026133404183ed084e0c641a6820d06bd020e01e803b0a4e021c00a80530462001433d8681000212040648013099a0ae401f828b08fa0a44226850b014e164404b91e5068a020a053c28b03922af407292e7043e336204bc01509560012043c01500a601c202ac8c70105014e0218015000a19ec00084810192480433480e104820cd48c780430d720054334803b0002028c02a8053075a49fa02ac015008619a43444053800a480433d80e10cd212040648241066a1ca46f381310d72186ca8386810a4e13346a0821508fa0b5c2268055234a029c285824900a621dc225820f0b22132c041c52723b6013e26694371489010e00a80050cf61a040008481019200f4009803b0a4e1334127866f0086013c01f90d105ae0a4c148844d005201ec213834d041a277a03dcbad01ca03e2014c005090200a42258063840e085a027c097002900f600a800509020004a20804f007a18fc03d866e807b005400280010b9a013c62a80c90076149c266809d007a08c4031803f010619fc07b8648810700540028481007a19bc39a800108fa1cb401d8527099a17340278c55010e5104064920101e1018e00a8083007b00ec29384cd002a001400085cd090203240278c55010e48042fd85f90be600fc0558735075e11f4031819d15ba042414a803c813b0ca4a0784ef13bd021e3ca82090c1e277a027c001002a001424080c928824804232804f046219bc390872d010e1de437786810cf60ae423e83130522186c225803f0c561a92043c015000a1204027866f0e5a1c8439a823105420004a2080c908ca173401d8527099a480403c8083051611f4043867f21b6189c16580631c86149425a8abd04de069c0b1408788ca186c1d78465099a187c223867913be080453d88770d4a092c0874079800a1204a2085cd0cf61e54223820913bd013e0008015000a1204a2080c908ca173401d85270bca01e402792330ef21acc8d78781049e0ae412986050c3619fc149808702ae02740f392e72235027668a8d350a4e50dc1388d330b2606da043c527099a282464b80fd06f5013e00a8001000a12042e69441019201e4232803b0a4e1334043824f02c21cb4027803f0516038423e80a924fe183464b8145013a03f60bf834504e2345204eca5f0d7e34d2027c161049e00149008481009d021e3a88005090251042e686690f2e07f4104820513be1c14223867f05260534091847c80f300149008481014a19ec39a866901c2013e1208335231d00ee01d8087002a001404e82510002032403c8e81009e34743d18d311c7e3fec0f3409d810e01e401d8015002602741458e9719563a6c36d8ad681b3178414f4029833a11f40a18028810f01e401d84cd002a0014900848100021734a2080c9007e021c62a80ab0e6a1c84396807b01b208c4740847d216a03c433f864904b603de1488d1b028103c61d7863d0c2619e4031819d021d036600a800518aa480424086690be618d433d867f075e0b2c23e93e500c606bc0ce8add096a04243a78d25195239cc55540ab800a173462a84812882093c33786350c7e19fc3cb820913be0a4438b408780f2000400a80050902032401f94410b9a00ec266920105163a5c6558465010e1cd4390872d08fa02a411880ab0ef21bbc340867b06260a4430d844708961a9425c805281572af4223862681530014240847d0cd20384302860d24fe19ec0a58bcb1ca6112455e40878076000400a80050902032403c8e95092e51042328cab05161734266824f0cde0294150825321a211f43068521010e1acc3c086050dde186c18c867f09d60b2c1498b6b0082399405587bd0f86314c7d282e70152055c0498d3081530dec48d8220810f2af43cb8705088e1604102833d029901e600a80870076005403c80430152020c002848105a102a600a803b099a000403c809d0026010c39482c304620a2412092010e7617dc19a86a5026202a410b820b03fe081c10680d907ee074c0e2830a81b3292453e835c816319ec4f3929081530054002848108fa510c25c844b04e5027600a815f0009021e2fd8083857208c203dc779247501e600284812402010c39a82b927ca463a031d09d0a420c8453d835e8087001424081be8077005400284810002028c13c80c9007601e401f804308ae018c002848105dd010e00280c904f212042328013008611f40ad807a8087004c0028279019211942e484810086080423e94430a824dc203cc001002a001403c8481113604e203dd201010629ec11240438b9212049bf866f0086155203cc5c90902500439f819326fe19bc021c515256900ee00088bd002b005401d80bc807b399c65281111cc100ee01d8015802a031c000403b807a00ec02180a9002a01e40828019078209bc08c82ff014208ac0be84c710cd01e601e803b008602a400a8001003209bc08c822b0f4a1e9c9b583c100364ae4050403d815200541e080a1099a00f408282ab098e05f415b8079013a286a01ec001002a02a401d83c1014201ec0c783bf099a0284160803d00ca4dac10a801b240a03f408c84c702ca266203dc00126d6006c043807a815300ec05480b10112006c0dd80a0816302a400a803b008600040c884870112006c3c887bf1eea3fec08540a9802a06c400081830152041405885cf1f32))) (q (ReplayFast.packedGroup 6 0x35c89c811701ea022487c8c8d014201f42de90190eaa06840f4930307fe041439b8792820702040258005001e02f4156806d00de027404987b5209e014416c8083816a4f2c04140018002040a086c0010c39042e00082ce821300046c740fd8002357207cc0011abd03de0008d5a81e300046b940eb800235c2072c00118ed038e0008d6a81bf000467040d9800235fa06ac0011b2102b60008c7a815700046c540a980023612053c0011b1902960008d88814700046bd409d8102003c036809782da01ba043c2a90b3e0d92041c1a1228e0222040c0b7009501eea3e91388097000402540799e4a003a018c0310f6501de4f6876113d501c624094ee80c70abc0b3941480c311fc2a8405585523372029c2bf0336165c1ed403184de00c47ba87eb0459013e15582ec809b001405e40439bce349a01fc613213900f63878b5e80770aac38d4029820a182421480d508d50056030845714f20522009c5c90e7e0b0c1eb819326964dfc34b84fe800300540008013018e0012009c015000a120400080290b8612b4064803b002618e431f8fb50cde3c24358831321b6207a009c005090212b400984650eaa029433d872d0c3601dc377403b802a001400080290b8612042568213007600f4100847b099a06740268635009d00f60518001002a00a401d803d000a170c62a8481095a00fc4a781fd0412010c26689df00a618648f682310cde0f0c2138f491c9d014e00a80050902013e33d808108f9010e0978db0807f028c0008015005200ec01e8213007e08c423d84db0002005401480a3007600f423d84cd007e001406485c304260cac021875900a6503c038804f01be346a027d3410aed010e0518001002a00a401d803d000a170c62a90b51d1100fe00284810192170c25685f90be618d433d847b099a014c53d881e807b00142e18c550902032425692010eaa3ed405286130e5a095c23e881f007e3b2a01dc0150052084c021804f00c6005400284810086133400080290b8612b40648465007a015400a804f0462010c26680290002001424085c3095a0324232803d0076084c029862909b60cac10f8ea480a7083c77089de809f010c26680290002005400284810b8612b40648465007a013c1008052809f010c26680290002005400284810b8612b40648465007a013c02ac20900a70204126404f808600a40008015000a12042e184ad0192119401e87590076084c02786690d723d1c02a84cb0656014c7524055a6ee001424086ab0515014e2bb867914bd013e02184cd000200540148005090203242e184ad08ca00ec109804f27a20c2c2d49234809f010c00080150052001424080c90b8612b4232803b0426132c1958e9a808700a423d8014807b170c33d80ad088e13344ef81f91e5500ee00280ed0eaa133403c4029802a0014240803b0a4e00f40148043009e014c3bb866e80a7001412884811e4e134a027c005090219ec31982310cde1ac42b382bd0e89010e0008015000a120401480c9007a00ec29380a30086014c10b820d0b22081c02a82310cde0a84385804f02f61334a1b8b64809f149c23e850b1cbe013a02ac21707ee00141289201090217ec2fc85f3007e015403d8669233e14ac18a830d079d01ee1fb847d11d63b2c18a909d01c6203202ac4d30cf218dc2bb4053807a010c1fb8001002a001401480c904a200ec29384cd00a601540028481013a080426989df23da51d4031c04d033901560008015007600f40148043040e014e00285270902014c00284810192094426684ab013a134c8f6866f233e10cc1928315161d010e0008015000a120401480c9007a094401d8527099a19ec3058043046219bc38580711e9201544a78427057211f418c834d0a160d7c2c8808328fe05da02ac0150002015403d806281074d745e98527286e34b429c88590ab5015601e8015008600ec293807100aa01ee00a8005008608c401482a1007a094401d8015000a12ac85a81c903de351202aca49038a0392021c029002a19ec340803d000a00ec2938481000217ec31a8217041a081c021805505a2093a02ad0d10cd20a4c03d4043802a00a433d86350002085c103820d0076149c90082bd26ee03ac2658029002a19ec31a8001042e081c5244029807a005400284810052010c337805507ee467c4f383fb01b1015600a8005090200ec293803d0052010c3378231023e3cc2021c00509021d1c14481be8053005401e80130076149c2668005090200040648029008619bc8cf8325062a04a402a804d1e92081c1af4055802a0014014803d0902010c337919f13ce186c192800101920c5409494d9063a0ebc21986fd07ee004c01d85272402083c2c884ab23ca01541a2873b0d4a071c26540438052000400a8005019200f4009803b0a4e13349008043049e1bf48cf8433075e1ae4192831d062a279ca6c81290c36038435282410262020ca59824903e612d404340838a4e083c25584cb1491010e0148001002a001424080c9007a004c01d8527099a010c041819d08fa07dc2908325062a13ac0948087840e277a041c0150076149c01e80290002010c16181850c1a0932029c94f03ed010e1fb800509020ae4953875d08fa0ff41fd948b0c1900a601d8527002a0004340867b00a608c4043804305720014064803f052200a2021c03d0086) (q (ReplayFast.packedGroup 6 0x11c41db90c080ef08549748371218101862e08061177d01ce22b94030c2a2bb424080c1220a12d4275806f0c6601c44b9839e80df5404080406d80f201b403780c900e501be037807700da01e42e1800101be04648da90910f6602a47ba8c5518ae029a036c06d010a01bc04180df00ee05ec037808301be0ab403c80a706c601f2042c06f021101b6037808301be0424311807900de0ab4064808500f601b2042c0790b8601bc014c0290959020e0638078810301bc03c807d819202b203dc0a708ae08d4054407980de012a03bc06f00ee1584052407780de012c037847f014901be06080b9021d000e158800280bf069403d4057815a030c03b805700da02b411780c3177a2ee402f852100dd017e0368057000e319c03c8cb3045e030c02f8cb5190e069412187df10c24d8465d81610e6a2a34161860d027a230c657407980ae0b6c036c0c3015a02ec06180ad00da01de0608c9080db32e463382ad00be32d403693c5190d01b665c805700be32d406180ad05b23e9c83292e9060e0d9c3a68c67193232cc3ed829f0a1a06840d98211003e32442cc90dd04b21ebc65b883d113a15b426e8cae80af030c0368cb3060e030c05680bb00ae030c0368cb3015a02ec6338ca505520304648805f196a22a41178c870a160694443406d818602b40608c91194a02ec63381730552017c65a8bbd177214342cc806d2446075c38587b70f6a32e43f7904f045e2a3497585e5190e14842918f511bce32dc11c8c9880bf030c02f80c3015a01cc65c80bb18ce03046489363206a32ea03acfa70a3e160c4684073815a084c117807311a2160c7d34073818602b424088f5177a2ee4037c2d921360af433f8231049e0214070403f84261cec01f80b080db488c78f88a080c31d5406e405387f607da021c07713dd001e00280bb0003122423e80530a42148c003806d00c2010c05682fb0001014e030848908fa00140378561018e014a037c061008601b40ea806f0e464394868807301ca03dc05180eb022a21ca039c1d5039601cc0b782ff13e601d44c9821a80eb0754092407383aa072c07e8e6702b206944ff406f80c2032c0cd406d800a01ae06380e280c3001406380e300c20b1c127873b04620014063848908fa48042a39159213a1774058406185aa02940b88061058e093c38593cd01aa03e42d8825e80c302b4021c0c50009001e900807300850006078826f01b200041518075000d01360d093c3048d00e62d582cc806f11fc2a983c500c100a623f80a508f200a402680ab007207e401b85a91f66035201bc481021200e424180df019202b47ce87b51e3a1edc7c6804d01560ab423f80a5006e462409380f9105e0352026c48308fe02948e180de8053120c06f847f0902042425384a9007203240568f9d0f6a3c743db8f8d055a0294014812701aa0134055859316e501367ce87b31652013406c817b028d01360b492b901f100e623f80a50952038c2d58203006f11fc01ac4c7014900a65b9850113a9006e0b68308802f0754008c04b002e4bd403780170102003c0268011020a102c7b887b5209e05b440e40118096004404b40178186013400880190096316497482d9001e01ac0144011802201bc00b80d300960b6402682bb20ca43a4238801b0142007c7d481a1011600a603e828f0361005e02580b7001e00d402682a700a202443da904f05b205b40498083003500460378011097a045c082801701860bfc0b7803701e61f2c3da804b0546025405b800e802f0bfc0b78037054609bc08a807501e608a43e5800d0f52019a008c06f00da00ec061800f005e045400b8105005200e400c826f05fe01d4114800d0022019c3e393b680eb04543f687ef0f961eac11f4039807601d400740298072012c15582a3017a048400c401780de005c044803b001e09a403680c3022a00ec0079139034a05641b480291dee105405087dd00fa065439b91cd03d500a62cc9139034a034200bc03b001e005c01480af009900a628f827d0556181c05e401780de005c082816f00da030c08a80790076003c08180291322062c04e401780de01b4061811500f200ec00780170036056404d809c802f01bc03680c3022a01e401d800f0096070428f8189029e005c08185a5132205c4050409b832a4f3a03cc03b001e027c04d8078813f00ec007851f013e11f2087c03b001d040e0368124815f00ec007804b015e0a9c62c8018815f00ec00780790052065415d809d80de01b40618115014204943c5402980de006c0ac803b0052003a03cc06f0036056401d800f00f200a6082804d05560014037840b00960f0416c828f005101e6037801b02b200ec00782bb00da030c01d800f00ea0064137806f000a02f41538a05170e04544c8407598b2012a01dc0790112012c01d903500f900ee03680c3009a3e743db8fa5055a01d4025803b05d204141378097a5d2006203ac06d0186013403c8089011a012c1659435015e0124147807d00d63af4857801880d73e743db88230cae02340828fa106b20604035807480f301b4025808d000a030c05e8f9d0f5e20cc92a80af00ba0ab416c8fa902a606847d8801a80d7025c046804b036605e40828cd700d60064165826f00f101b6036806f0102003c04e81030036024e00280bd055a024c3da904f0f662ca43d78ef70066) (ReplayFast.packedGroup 6 0x1c7c0ea8429006a03c401a811b1391030e018806301120084242831503ee030c25581bf006a0754214866f1dbe2eb4736809b25ce07c2061c485006a018c18a81f7063200c438f81d50852022401081bf0cde226c0e68edf01362eb475092e7016f2abc559856514d9018e01881d50042171c0318281232a1094454805f0185018e24285c7095a00d4010808900c619bc35980990c0a14542ee86ef063213ac063894080c702f43ff4031804200140098097006a341470188af090a06fc337889b1bee17946d6803100c5008600280210cd2077407e8035233602f439c8089128202dc9c18cc8804307742898733090a03f4009842923361ce43398103011203a401041038c7e1ba2074c0e901fb14ec11740e98e721ccc31281c9000e1ccc39c862501fa1ce439987272a4a03a45ee8099156a146435040fd8e663a84242847d013a145429f85631d9e077a066c25b01dd022605e8266808309dc7918fd3059601040524025894e033401a810301120274254847f08f2025c0098b73169e2aec541833705ca09dc1378afb01fa2e04080810514920424618882b004a225c5bf86a7067d04261499504804b20ac405910b004a2ce2082c52d1c1903f657d8a8301fa0a4c524815103b62d0a081c0cd0952129c5b98b4f03c22a0c04e8088820306d45b940fb806603ca066c0a3019903e66a68e08819b12a4253847f090200d404b801316e62d3c58f80f905c22bec06681e503c2292407d8a82819b040c135810116fe04147f480cd0f6504166888d0b051e164c68641038ee61dac5bf80e3170503e607c810116fd03e65c08b73036a2c7c5a786d70d4e0b8457d80f904ba040c04d823b104e0412081c255163e0cec1ee86230d8e224c3fa810a81f31b5c5c08b4f0206188c0828d1b01f1041610e823714622ce2081c0ef06a203e2080c0f70cfd03f61e6819e81f754541e68fcd1dc503de31d80f681f327542828b7e81132c7c0448b4e81ef09741a980ee81e70754069803501e6046c0698035099a50dc07882d281e716ac2cf8d5081db01b4069803300da03b4069c01701f5019603280d281e3019409240ef80ca0a32075c065050d026e032828a80af026c02b405180a2015a01fc03f045d00e601c80c881cf09dc76040e581463e82071c7791239037e0518f6481bb09ec00840db813e06f206cc0a30535028603680a11b59031e02e845480ff01fc1d480c681ab0fc41a5842a81a3005c06d40ab88ae02aa01ac03500ad01ce45780fa800301cc000406180c2000203bc0770001032e11e800080eb01d4000407d80fa0002064c0e70001031e8608000818b0b7400040c391a20002060d2e9000102fea018000817b4fd400040bb95da000205cd11d000102de9638000816b316400040b3a59e0002057c8b1000102b67a6800081573aac00040a9a41a0002053c7db0001029605a800080b7016c000405980b20002051c2d900010146028800081430704000409f8366000204ec0b30001026e05b8000812f02ec000405d80ba000204acfa90001024e6448000810f0c5c191842a810b08c41e1866e80ff11c4000407b915e3412035c5b72855017e18c9114809b48d402687710eda2d72026cb5f0ee62ea2025cfa7000100e684d80008067000405d8001006601b40148ad1033202fc092805702321334a1b8998806700a40008033017e015a019c06d00663834019806d1b6636b401690e1257100d605f8000806700a400080bf00da36cc0468199022e04944ce402980020b640008029060e070403680b51162007405d93bf278100a600092df000201b40e08c3c80270304000c00100260292000c00100da038c01c8057009600a4255807f0b56045c01a40298072015c02580c501be00cc0008029236a045c2e087b50266035201cc065000201b40258125007100d600984cd15e500ce0258175006500060098001014900ce06280de800302ac000803301be00d4063804a806b004c26680350096038c08b817120b6215477b913901f200cc06f804d03c60362026c0c5031204944cc4033855a3f3a000c0ab0b2614340098035021200048e880de802b056402f4013802a024c02580ab01c6172402681090026315405480c9205e015a009c04b002a038c064804d0212012c00a80e30b92015c01980df00f601ac04282a900260362035c06b282901ee15881791daa0362035cdaf014d013600a803301be0ab402580e30b9211fc0268623019212b403d8056809b012c06480a70466015a019c06b0095005600a80930212000404a80de802b024c055804b022e005404d80df02da00cc651808700be1ed406c80f9209e04dc64680d4802b045c04980ab0b3e025c053865703aa012c02b8125005e013406f809d02de03641df80f1002a4544054404d805e02ac0ea804b02da3bd402f808f015203e43da84570a32413c945914720f603540d0840f01b206340a7804d270d025e04b80df0c46195c04980ab03aa167c08b809b00ae049404f816f01b20efc086812d05164b9c4d9409f805e0276025809d03160a5a04ec0ab03aa03e40e5824701ae44e44c689a70fa63bdc0ca854b16521f7406c89ab01de0e340f6409b818a012a04bc093012b02ac025816d00be0c1c07c409381da012a045c06d002102261718aba810b0a94078404f84ee315c592804e80fb)))) (q (q (ReplayFast.packedGroup 6 0x7c240803880430054706401f802a000c3af800f0c1201d4117401d81da03ca00dc01500061d7c00780050c11003e060804b01460054368801f0036025c00980bd00a6000c3af8023045e009c02c805b001e4a4418a8021079a00740cc400f8cfe120439d822f017a084c47985dd0c2619cc042809b001d008e00a801f0036025c009805300061d7c071802301aa01448cf802b00ae0caa015c015077202bc0cc40238006007c01183c3075a0362011c577079a0ee406c40218da20cb407583f10aed007e0018021076e006c04b80130ebe01f4051804b0046007c01380368043006c04b801301b20d9ca86401d846200fc07080b08037022c001875f00fa028c00f80a50866012a007c015079a2b442bb40038042003c1a5801b010207f400180eb00b6096c05240038036003c0fe808100420d2c00180ef019a016c0524003802a006c0098083001e00ec102820d005600741fc8cd70005007600a801b001e00ec102820d0106004c3af801d000639ea015c75f0036020c0158021007618ec049801d019100ee3af801b010600ac007802120d60fac072402b8036004c002401b8ebe003c00d8087085200841a58bd51afa0ffc7a5802b009e03aa007c03d007600f40078083002100f602e8097007a34dc021841500c900f60218415007a013202ec04d006a0bc4021c0350086025c009802104d634144578fe90f663dd407c404d802a00d402180970026008413580631a0a22bc8478e188087009401a80210ebe01740358bad018a07dc021804c80d703dc26a80be80c700843af841500c613547ae810080cb0094010875f00c63ca433740639dce0132028c323062a03aa010c0210063004c03c401d813e01b40c280db07ee1d740a6801d0189008600a803100422eb43af80510bb2174c02bc4a90c01014601880210099010e255857901750086010875f0852025400f807e805700540288057006a034c00b802b00e602948da82cb22950086021803500ae0194010404380c600c408c806b0ebe3d2c1a6804280d700543af857d0baa12a421c40638ebe3d2c1a68031023227944f6876d13d500c63af803100d607f4031406b802a00c404e806b00ee020c0fa809f000615da03bc06b0021019600a81a1002e015c01580a100e63e1406940318ebe012c03b80308043001403280d300420ab4068407780d6022a010c081004101ae3af804700d600c4025406b8026011c3af80630096009421c4063869e3d2a027c215056a02a2013c0c5004e0292023c015006500de00a81570cbd008600a8017019e034c7e7802a80370c6c193842a80331abc88b401580f601dc029801b00c6046c0108195031a33cc01780151a66144c2dd80191a721cdc37284bd24ce1f2c3d48ccf18ae34b49c78d348033014c0178019003603c403b811b02ae018c2db8415138627343ef80370f4e528a010c07700a601ec00d815700c6008404680471a6e1c7c08d80ed1a4234e4699804f00d634d43ee883324aa02ac696408d80ee014c08d807b0036055c03180210112011c0768d211a66102c83d804f0fba34d4419938f24aa34b2044c0971a6d01ee03b80530036055c0318021011a00b403d808922de50543d987b51eea413c66780e713863a1c751938f1d4d022603b805300c6008403d811b005a006c0ab818d1ba6005406b8e9f0a2616ec0448ea70e6e1b9425e9267039e1f2c13b87a91d46333c9c78e8681130064029801b01e201dc08d815700c616dc20a89c3139a1f8401b84bd073501ee0298063003601ec7ce87b5209e1ecc7ba87af1dee00b403b8157199e270c07380891d4a02ac744408980a6018c00d8119031a01dc0ab8737016612f43728089271e372489c8e828113374489c8e9c80f7006c0468019016e065a03bc019008e01ec0298d0500ee08d470440778032018c063801900a6011c682807b00bf36bc7f44047812e018a020c615017d00e6025843900630fdc053401b8032014c03180970036341408d80211a6e11fc051847d060e1584285851719e634cc0d2859f087e34b409e80ad1a6a099402f807704ee00c40759439025a26ca00dc053005a018c04b80190042006c7ce9495011d006e01c801b0f6a413c0b689c300a500e600c80b71b5a018c04b807b08fe15840658e0e8037018c23f889b00c6025c00c801b00f6014c7f487b316523dd46d680390112383a01cc0530032018c7f487b31eea1ebc4198ef70f6e3e9470a8bfb17ee49542888e09271e384413b8c571fa60ba41768113023a0104005804707ba0c440d0813b105604d41bc8416803702dc00d805300c6046404b847f0ac200e43a48e40816f0c1c031401b80c60c1c029801900c6046407880972a1a006c0d280c28037018c04b80192a1a167c029801900c604640788097004202dc00d40c781563842061c59f1baa02de2e3899a81670e6c029408980c6025c00c950d00a622e425e924e80c7004400cc019289e004c08740198106014c0098019214e003a029c03501b9006e7538d39022e0ab400d403181fe04aa010c2db0062005c23d80210112018c06180530dd61acc9604053818e00d401881d500c610a40448021009a014c13b8ea480a7121406384ad011200d40598063004200c40ea8429009a3a84061871f00a6029421c868080a7014c04e80cd016d031e01880630956) (q (ReplayFast.packedGroup 4 0x70c063800b038622bc02f4017800a004c00b8c39009200b44578da4802f00548778e0c801f001400780131c25003e00a800b001e070c74c400f81120012004c097000b022c00280030011002e0058017001d006600a801c80230054698400d80e23992005c015001e075401a80970016011c08d80f1158a0a744ce81e1002206644d4813f045d002e00680ab002a0064156800f006a00b404887b31eea007c0ea8097158a104420584031652006c034801504da09bc8fd800b009201147408c0d101e44ec361880709920c0200dc01b00cd007e01a811b001d006e00a800b009203d47404019801e025c00c400d812e003c0068019802a03ea006c015006a00b40118277001e100c205841103aa025c562801b003e399460a8c19022a01c47e08e990f663dd45948067001a002c58582590d86006475b401f806a00b4011800f003e4632011c0971a6a005474b80330d7d007e3d98f7501cd006e001801b012e34e200dc0150006006c0198ea0803700540018af48023005474f85931d31003e007801300f2003e008800f012e3412007c003006a0ffc4578e151fd21ebc419800f003602ac70492551c1e170401284ac8037006c708400f802a00d4706801b1c22115c007401b915e017c01a400fa1223822001c0150036000c3af800f0c12) (ReplayFast.packedGroup 3 0x2c003c009000e007400080110466037c00f40078002001c011806d001200848848010800f000400382750021001e05a8083003645440104001801e00040038019000e009e0188d04800b0c3c0024015802a00cc002402580c20012005c00b19a1008e00a8e948007000c744401f802a3a5a00ec0151d01006e00a8e3e802f000c7234013800634e2006c5c1000900060018005002a003c00b801b01723a6c74080131c1a000474b80e70f4a314c02a800c8003000c00280bd002a3a6c22b8041178202ec04c801d096a00043818524803b001405e84810132427429085f900dd006e00b800b0062070c704800b000a))) (q (ReplayFast.packedGroup 2 0x34140178f9d0f5e1ecc3da88331eea3c7470492550092383c0348029001a00943aa8dad0e261c2c002878d0c722fca008c007160e002400c400b81be004400580311c210046005800104660024013400f8012004a005c00100161f7c6298f9d0fc23dd406f800f016a4b9c760400f81ce34d2005c00702e2) (q (ReplayFast.packedGroup 1 0x2c0048005000e42440014009800a02d40094005802a00140058001001208cc7ce8e8524a63a72004c0090016041a002c0110002002400580070062) (ReplayFast.packedGroup 0 0x14c000800b000a001c0048f9d0f663dd40019079002d0026002800e800f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38349 : (runProg 6 (evenMask 217) (s38349,get4 s38349 0) p38349).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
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
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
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
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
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
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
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
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2556 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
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
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 46] [58] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  intro h8 h10 h24 h34 h36 h38 h44 h56 h72 h74 h85 h98 h103 h108 h119 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u88 := (R u24 Z1201 24)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u117 := (R u119 (R u101 (R u85 Z2742 85) 101) 119)
  have u55 := (R u119 Z2806 119)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s38349 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3548,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u72 Z814 72),Z5070,(R u72 Z814 72),(R u72 Z814 72)⟩,⟨(R u24 Z1608 24),(R (R Z6362 u34 34) u98 98),(R u24 Z1608 24),(R u24 Z1608 24)⟩,⟨(R Z2588 u98 98),Z7410,(R Z2588 u98 98),(R Z2588 u98 98)⟩⟩,⟨⟨(R u72 Z186 72),Z3816,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1030,Z5266,Z1030,Z1030⟩,⟨(R u101 Z1934 101),Z6743,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R (R u119 (R (R Z2856 u103 103) u117 117) 119) u120 120),(R (R Z7735 u34 34) u98 98),(R (R u119 (R (R Z2856 u103 103) u117 117) 119) u120 120),(R (R u119 (R (R Z2856 u103 103) u117 117) 119) u120 120)⟩⟩,⟨⟨(R u91 Z546 91),(R (R Z4300 u56 56) u120 120),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1329,(R (R Z5477 u56 56) u120 120),Z1329,Z1329⟩,⟨(R u44 Z2236 44),Z6931,(R u44 Z2236 44),(R u44 Z2236 44)⟩,(R u121 Z3138 121)⟩,⟨⟨Z695,Z4704,Z695,Z695⟩,⟨Z1507,(R (R (R Z5784 u36 36) u56 56) u120 120),Z1507,Z1507⟩,⟨Z2421,Z7119,Z2421,Z2421⟩,Z3297⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3602,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z894,(R (R Z5098 u56 56) u120 120),Z894,Z894⟩,⟨Z1648,(R (R Z6552 u34 34) u98 98),Z1648,Z1648⟩,⟨Z2644,Z7460,Z2644,Z2644⟩⟩,⟨⟨(R Z298 u69 69),Z3873,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1095,Z5343,Z1095,Z1095⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z6801,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R u121 Z2943 121),(R (R Z7762 u34 34) u98 98),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z608,(R (R Z4456 u56 56) u120 120),Z608,Z608⟩,⟨(R u91 Z1385 91),(R Z5548 u36 36),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u101 Z2320 101),(R (R Z6982 u34 34) u98 98),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3186⟩,⟨⟨Z724,Z4926,Z724,Z724⟩,⟨Z1523,(R (R Z5853 u56 56) u120 120),Z1523,Z1523⟩,⟨Z2443,Z7147,Z2443,Z2443⟩,Z3341⟩⟩,⟨⟨⟨Z88,Z3689,Z88,Z88⟩,⟨Z925,Z5145,Z925,Z925⟩,⟨(R Z1788 u36 36),Z6598,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2688,(R (R Z7526 u34 34) u98 98),Z2688,Z2688⟩⟩,⟨⟨(R u72 Z388 72),Z4080,(R u72 Z388 72),(R u72 Z388 72)⟩,⟨Z1138,(R (R Z5386 u56 56) u120 120),Z1138,Z1138⟩,⟨(R u44 (R u10 Z2121 10) 44),Z6851,(R u44 (R u10 Z2121 10) 44),(R u44 (R u10 Z2121 10) 44)⟩,⟨(R u121 Z2981 121),Z7795,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z650,Z4544,Z650,Z650⟩,⟨(R u27 Z1404 27),Z5661,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2362,Z7005,Z2362,Z2362⟩,Z3205⟩,⟨⟨Z765,Z4979,Z765,Z765⟩,⟨Z1540,Z6030,Z1540,Z1540⟩,⟨Z2469,Z7317,Z2469,Z2469⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3752,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u91 Z977 91),(R (R Z5187 u56 56) u120 120),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R Z1866 u98 98) u108 108),Z6715,(R (R Z1866 u98 98) u108 108),(R (R Z1866 u98 98) u108 108)⟩,⟨(R (R Z2776 u38 38) u56 56),(R (R Z7688 u34 34) u98 98),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨(R u65 Z450 65),Z4168,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u24 Z1203 24),Z5432,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2207,(R (R Z6891 u34 34) u98 98),Z2207,Z2207⟩,Z3089⟩,⟨⟨(R u10 Z676 10),Z4624,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u85 Z1475 85),(R (R Z5749 u56 56) u120 120),(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2388,Z7059,Z2388,Z2388⟩,Z3265⟩,⟨⟨Z787,Z5029,Z787,Z787⟩,⟨(R u27 Z1564 27),(R (R Z6130 u34 34) u98 98),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u121 Z2529 121),Z7369,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3471⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3564,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u72 Z820 72),Z5079,(R u72 Z820 72),(R u72 Z820 72)⟩,⟨Z1618,(R (R Z6496 u34 34) u98 98),Z1618,Z1618⟩,⟨(R Z2593 u98 98),(R (R Z7444 u34 34) u98 98),(R Z2593 u98 98),(R Z2593 u98 98)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3833,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R Z1037 u88 88),(R (R Z5294 u56 56) u120 120),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u101 Z1941 101),Z6770,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u57 Z2929 57),(R (R Z7740 u34 34) u98 98),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u91 Z555 91),Z4336,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1355,(R (R Z5490 u56 56) u120 120),Z1355,Z1355⟩,⟨(R u44 (R Z2249 u36 36) 44),Z6938,(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,(R Z3155 u117 117)⟩,⟨⟨Z705,(R (R Z4720 u56 56) u120 120),Z705,Z705⟩,⟨Z1511,(R (R Z5798 u56 56) u120 120),Z1511,Z1511⟩,⟨(R Z2430 u103 103),(R (R Z7131 u34 34) u98 98),(R Z2430 u103 103),(R Z2430 u103 103)⟩,Z3306⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3614,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z904,Z5116,Z904,Z904⟩,⟨(R Z1656 u88 88),(R (R Z6556 u34 34) u98 98),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2656,Z7467,Z2656,Z2656⟩⟩,⟨⟨(R Z322 u8 8),Z3880,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u24 Z1109 24),(R (R Z5359 u56 56) u120 120),(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨(R u72 Z2052 72),Z6833,(R u72 Z2052 72),(R u72 Z2052 72)⟩,⟨(R u57 Z2948 57),Z7770,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z4472,(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨(R u91 Z1390 91),Z5595,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2341,Z6988,Z2341,Z2341⟩,Z3193⟩,⟨⟨Z733,(R (R Z4933 u56 56) u120 120),Z733,Z733⟩,⟨Z1528,(R (R Z5869 u56 56) u120 120),Z1528,Z1528⟩,⟨(R u44 Z2447 44),Z7166,(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3355⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3694,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z930,(R (R (R Z5153 u36 36) u56 56) u120 120),Z930,Z930⟩,⟨Z1800,Z6607,Z1800,Z1800⟩,⟨(R Z2695 u120 120),Z7531,(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨(R u72 Z397 72),Z4096,(R u72 Z397 72),(R u72 Z397 72)⟩,⟨(R Z1147 u88 88),Z5394,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u10 Z2136 10),Z6857,(R u10 Z2136 10),(R u10 Z2136 10)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7807,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z660,(R Z4560 u36 36),Z660,Z660⟩,⟨(R u91 Z1424 91),(R Z5708 u36 36),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2369,Z7011,Z2369,Z2369⟩,Z3209⟩,⟨⟨Z771,(R Z5002 u36 36),Z771,Z771⟩,⟨Z1544,(R (R Z6063 u34 34) u98 98),Z1544,Z1544⟩,⟨Z2476,(R (R Z7353 u34 34) u98 98),Z2476,Z2476⟩,Z3415⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3757,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z985,Z5192,Z985,Z985⟩,⟨(R (R Z1870 u98 98) u108 108),Z6722,(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,⟨Z2797,(R (R Z7693 u34 34) u98 98),Z2797,Z2797⟩⟩,⟨⟨(R u10 Z472 10),Z4204,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R (R u24 (R Z1224 u8 8) 24) u56 56),Z5443,(R (R u24 (R Z1224 u8 8) 24) u56 56),(R (R u24 (R Z1224 u8 8) 24) u56 56)⟩,⟨(R Z2217 u108 108),Z6897,(R Z2217 u108 108),(R Z2217 u108 108)⟩,(R Z3099 u108 108)⟩,⟨⟨Z680,Z4640,Z680,Z680⟩,⟨(R u85 Z1482 85),(R Z5761 u36 36),(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2403,Z7068,Z2403,Z2403⟩,Z3271⟩,⟨⟨(R Z798 u8 8),(R (R Z5043 u56 56) u120 120),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u27 Z1571 27),(R (R Z6254 u34 34) u98 98),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2548,Z7374,Z2548,Z2548⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3574,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z830,Z5086,Z830,Z830⟩,⟨(R u24 Z1623 24),(R (R Z6538 u34 34) u98 98),(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨(R Z2616 u55 55),(R (R Z7449 u34 34) u98 98),(R Z2616 u55 55),(R Z2616 u55 55)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3854,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u85 Z1069 85),(R (R Z5308 u56 56) u120 120),(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R u37 Z1962 37),(R (R Z6783 u34 34) u98 98),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u121 Z2933 121),(R (R Z7745 u34 34) u98 98),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z565,(R (R Z4408 u56 56) u120 120),Z565,Z565⟩,⟨(R u27 Z1377 27),(R (R Z5495 u56 56) u120 120),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u37 Z2291 37),Z6945,(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3173⟩,⟨⟨Z712,Z4906,Z712,Z712⟩,⟨Z1515,Z5820,Z1515,Z1515⟩,⟨Z2435,(R (R Z7136 u34 34) u98 98),Z2435,Z2435⟩,Z3313⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3620,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z911,Z5127,Z911,Z911⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z6568 u34 34) u98 98),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R (R Z2673 u36 36) u56 56),Z7482,(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩⟩,⟨⟨(R u72 Z332 72),Z3888,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1114,Z5370,Z1114,Z1114⟩,⟨Z2086,(R (R Z6840 u34 34) u98 98),Z2086,Z2086⟩,⟨(R u121 Z2973 121),Z7775,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z621,(R (R Z4500 u56 56) u120 120),Z621,Z621⟩,⟨(R u27 Z1395 27),(R (R Z5604 u56 56) u120 120),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2350 u38 38),(R (R Z6995 u34 34) u98 98),(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3197⟩,⟨⟨Z751,Z4945,Z751,Z751⟩,⟨Z1532,Z5958,Z1532,Z1532⟩,⟨Z2451,Z7299,Z2451,Z2451⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3726,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z934,(R (R Z5168 u56 56) u120 120),Z934,Z934⟩,⟨(R Z1813 u103 103),Z6618,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u37 Z2706 37),Z7538,(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R (R u72 Z404 72) u88 88),(R (R Z4108 u56 56) u120 120),(R (R u72 Z404 72) u88 88),(R (R u72 Z404 72) u88 88)⟩,⟨(R u85 Z1186 85),Z5401,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R (R (R Z2167 u74 74) u98 98) u108 108),Z6862,(R (R (R Z2167 u74 74) u98 98) u108 108),(R (R (R Z2167 u74 74) u98 98) u108 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7816,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R Z668 u69 69),Z4592,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1428 91),(R Z5714 u36 36),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2376,Z7022,Z2376,Z2376⟩,(R u119 Z3239 119)⟩,⟨⟨Z775,(R Z5013 u36 36),Z775,Z775⟩,⟨Z1548,Z6072,Z1548,Z1548⟩,⟨(R Z2483 u108 108),(R (R Z7358 u34 34) u98 98),(R Z2483 u108 108),(R Z2483 u108 108)⟩,Z3443⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3784,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R u24 Z1002 24),Z5211,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u37 Z1881 37),Z6728,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R (R Z2801 u117 117) u120 120),Z7699,(R (R Z2801 u117 117) u120 120),(R (R Z2801 u117 117) u120 120)⟩⟩,⟨⟨(R u10 Z481 10),(R (R Z4240 u56 56) u120 120),(R u10 Z481 10),(R u10 Z481 10)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z5460 u56 56) u120 120),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2222,Z6921,Z2222,Z2222⟩,(R Z3103 u108 108)⟩,⟨⟨(R u10 Z684 10),(R (R Z4660 u56 56) u120 120),(R u10 Z684 10),(R u10 Z684 10)⟩,⟨Z1496,(R Z5768 u36 36),Z1496,Z1496⟩,⟨Z2407,Z7084,Z2407,Z2407⟩,Z3280⟩,⟨⟨(R Z802 u8 8),Z5058,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u91 Z1586 91),Z6262,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2565 u34 34),Z7388,(R Z2565 u34 34),(R Z2565 u34 34)⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3595,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z5092 u36 36),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1635,(R (R Z6547 u34 34) u98 98),Z1635,Z1635⟩,⟨(R u119 Z2627 119),Z7455,(R u119 Z2627 119),(R u119 Z2627 119)⟩⟩,⟨⟨(R u72 Z285 72),Z3861,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R (R u85 (R Z1091 u69 69) 85) u117 117),(R (R Z5323 u56 56) u120 120),(R (R u85 (R Z1091 u69 69) 85) u117 117),(R (R u85 (R Z1091 u69 69) 85) u117 117)⟩,⟨Z2011,(R (R Z6796 u34 34) u98 98),Z2011,Z2011⟩,⟨(R u121 Z2939 121),(R (R Z7756 u34 34) u98 98),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u44 (R u10 Z580 10) 44),Z4440,(R u44 (R u10 Z580 10) 44),(R u44 (R u10 Z580 10) 44)⟩,⟨(R u91 Z1381 91),(R Z5542 u36 36),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2311 101),Z6951,(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3180⟩,⟨⟨(R Z719 u74 74),Z4912,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1519,(R (R Z5849 u56 56) u120 120),Z1519,Z1519⟩,⟨Z2439,Z7141,Z2439,Z2439⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3647,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z921,Z5139,Z921,Z921⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6582,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2681,Z7519,Z2681,Z2681⟩⟩,⟨⟨(R u72 Z381 72),Z4060,(R u72 Z381 72),(R u72 Z381 72)⟩,⟨(R u85 Z1128 85),(R Z5376 u36 36),(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u121 Z2109 121),(R (R Z6845 u34 34) u98 98),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2977 121),Z7786,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z643,Z4528,Z643,Z643⟩,⟨(R u27 Z1400 27),(R (R (R Z5613 u36 36) u56 56) u120 120),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R Z2355 u38 38),(R (R Z7000 u34 34) u98 98),(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3201⟩,⟨⟨Z755,Z4957,Z755,Z755⟩,⟨Z1536,(R (R Z5990 u34 34) u98 98),Z1536,Z1536⟩,⟨Z2455,Z7311,Z2455,Z2455⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3745,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u27 Z945 27),Z5176,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1851,Z6626,Z1851,Z1851⟩,⟨Z2758,Z7545,Z2758,Z2758⟩⟩,⟨⟨(R u10 (R u1 Z415 1) 10),Z4140,(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨(R u119 (R u85 Z1190 85) 119),(R (R Z5413 u56 56) u120 120),(R u119 (R u85 Z1190 85) 119),(R u119 (R u85 Z1190 85) 119)⟩,⟨(R u44 Z2171 44),Z6880,(R u44 Z2171 44),(R u44 Z2171 44)⟩,⟨(R u44 Z3066 44),Z7839,(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨(R u10 Z672 10),(R (R Z4608 u56 56) u120 120),(R u10 Z672 10),(R u10 Z672 10)⟩,⟨Z1447,Z5737,Z1447,Z1447⟩,⟨Z2380,Z7031,Z2380,Z2380⟩,(R u119 Z3251 119)⟩,⟨⟨Z780,Z5021,Z780,Z780⟩,⟨Z1552,Z6089,Z1552,Z1552⟩,⟨(R Z2487 u108 108),Z7364,(R Z2487 u108 108),(R Z2487 u108 108)⟩,Z3463⟩⟩,⟨⟨⟨(R u72 Z180 72),Z3805,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1013,Z5221,Z1013,Z1013⟩,⟨(R u101 Z1891 101),Z6737,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u119 Z2850 119),Z7704,(R u119 Z2850 119),(R u119 Z2850 119)⟩⟩,⟨⟨(R u27 Z524 27),Z4280,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5467 u36 36),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u44 Z2229 44),Z6926,(R u44 Z2229 44),(R u44 Z2229 44)⟩,(R u57 Z3112 57)⟩,⟨⟨(R u10 Z688 10),(R (R Z4680 u56 56) u120 120),(R u10 Z688 10),(R u10 Z688 10)⟩,⟨Z1503,(R Z5773 u36 36),Z1503,Z1503⟩,⟨Z2414,Z7089,Z2414,Z2414⟩,Z3291⟩,⟨⟨(R u72 Z808 72),Z5064,(R u72 Z808 72),(R u72 Z808 72)⟩,⟨(R u91 Z1596 91),(R (R Z6310 u34 34) u98 98),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2578,Z7402,Z2578,Z2578⟩,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3550,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z815,Z5071,Z815,Z815⟩,⟨(R u24 Z1614 24),(R (R Z6364 u34 34) u98 98),(R u24 Z1614 24),(R u24 Z1614 24)⟩,⟨(R Z2590 u98 98),(R (R Z7434 u34 34) u98 98),(R Z2590 u98 98),(R Z2590 u98 98)⟩⟩,⟨⟨Z187,Z3817,Z187,Z187⟩,⟨Z1031,(R (R (R Z5273 u36 36) u56 56) u120 120),Z1031,Z1031⟩,⟨(R u101 Z1935 101),Z6745,(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨(R (R u119 (R Z2857 u103 103) 119) u120 120),(R (R Z7736 u34 34) u98 98),(R (R u119 (R Z2857 u103 103) 119) u120 120),(R (R u119 (R Z2857 u103 103) 119) u120 120)⟩⟩,⟨⟨(R u91 Z548 91),Z4320,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1344,Z5478,Z1344,Z1344⟩,⟨(R u44 Z2239 44),Z6935,(R u44 Z2239 44),(R u44 Z2239 44)⟩,(R u121 Z3143 121)⟩,⟨⟨Z699,Z4708,Z699,Z699⟩,⟨Z1508,(R (R (R Z5785 u36 36) u56 56) u120 120),Z1508,Z1508⟩,⟨Z2424,Z7124,Z2424,Z2424⟩,Z3300⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3603,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z896,(R Z5105 u36 36),Z896,Z896⟩,⟨Z1651,(R (R Z6553 u34 34) u98 98),Z1651,Z1651⟩,⟨Z2647,Z7462,Z2647,Z2647⟩⟩,⟨⟨Z300,Z3874,Z300,Z300⟩,⟨(R u24 Z1106 24),Z5345,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R (R (R Z2036 u8 8) u36 36) u56 56),Z6803,(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R (R Z2036 u8 8) u36 36) u56 56)⟩,⟨(R u121 Z2944 121),(R (R Z7763 u34 34) u98 98),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z612 u74 74),Z4460,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u91 Z1387 91),Z5587,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u101 Z2322 101),Z6983,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3187⟩,⟨⟨Z726,(R Z4927 u36 36),Z726,Z726⟩,⟨Z1524,(R (R Z5857 u56 56) u120 120),Z1524,Z1524⟩,⟨Z2444,Z7148,Z2444,Z2444⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3690,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z927,Z5146,Z927,Z927⟩,⟨(R Z1789 u36 36),Z6600,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2689,(R (R Z7527 u34 34) u98 98),Z2689,Z2689⟩⟩,⟨⟨(R u72 Z390 72),(R Z4084 u36 36),(R u72 Z390 72),(R u72 Z390 72)⟩,⟨Z1139,Z5387,Z1139,Z1139⟩,⟨(R u10 Z2124 10),Z6852,(R u10 Z2124 10),(R u10 Z2124 10)⟩,⟨(R u121 Z2982 121),Z7803,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z651,Z4548,Z651,Z651⟩,⟨(R u91 Z1421 91),(R (R (R Z5668 u36 36) u56 56) u120 120),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2365,Z7006,Z2365,Z2365⟩,Z3206⟩,⟨⟨Z766,Z4980,Z766,Z766⟩,⟨Z1541,Z6038,Z1541,Z1541⟩,⟨Z2470,(R (R Z7343 u34 34) u98 98),Z2470,Z2470⟩,Z3388⟩⟩,⟨⟨⟨Z139,Z3753,Z139,Z139⟩,⟨(R u91 Z979 91),(R (R Z5188 u56 56) u120 120),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R Z1867 u98 98),Z6717,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R (R Z2777 u38 38) u56 56),(R (R Z7689 u34 34) u98 98),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨(R Z455 u74 74),(R (R Z4176 u56 56) u120 120),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u24 Z1206 24),Z5436,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2209,Z6892,Z2209,Z2209⟩,Z3091⟩,⟨⟨(R u10 Z677 10),Z4628,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨Z1476,(R Z5754 u36 36),Z1476,Z1476⟩,⟨Z2389,Z7060,Z2389,Z2389⟩,Z3267⟩,⟨⟨Z789,Z5033,Z789,Z789⟩,⟨(R u27 Z1565 27),(R (R Z6131 u34 34) u98 98),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2537 u117 117),Z7371,(R Z2537 u117 117),(R Z2537 u117 117)⟩,Z3472⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3566,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u72 Z821 72),Z5081,(R u72 Z821 72),(R u72 Z821 72)⟩,⟨(R u24 Z1620 24),(R (R Z6534 u34 34) u98 98),(R u24 Z1620 24),(R u24 Z1620 24)⟩,⟨Z2594,(R (R Z7445 u34 34) u98 98),Z2594,Z2594⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3835,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R Z1038 u88 88),(R (R Z5299 u56 56) u120 120),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R Z1957 u98 98),Z6774,(R Z1957 u98 98),(R Z1957 u98 98)⟩,⟨(R u121 Z2930 121),(R (R Z7742 u34 34) u98 98),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u91 Z557 91),Z4348,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1356 u74 74),Z5491,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2276,Z6940,Z2276,Z2276⟩,Z3158⟩,⟨⟨Z706,Z4728,Z706,Z706⟩,⟨Z1512,Z5799,Z1512,Z1512⟩,⟨(R Z2432 u103 103),(R (R Z7132 u34 34) u98 98),(R Z2432 u103 103),(R Z2432 u103 103)⟩,Z3309⟩⟩,⟨⟨⟨Z35,Z3616,Z35,Z35⟩,⟨Z905,(R Z5117 u36 36),Z905,Z905⟩,⟨(R Z1657 u88 88),(R (R Z6558 u34 34) u98 98),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2662,Z7474,Z2662,Z2662⟩⟩,⟨⟨(R Z323 u8 8),Z3881,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u24 Z1110 24),Z5361,(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨(R u72 Z2055 72),Z6835,(R u72 Z2055 72),(R u72 Z2055 72)⟩,⟨(R u57 Z2950 57),Z7771,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z616 u108 108),Z4480,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u91 Z1392 91),Z5596,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2342,Z6989,Z2342,Z2342⟩,Z3194⟩,⟨⟨Z739,Z4935,Z739,Z739⟩,⟨Z1529,(R (R Z5870 u56 56) u120 120),Z1529,Z1529⟩,⟨(R u44 Z2448 44),Z7167,(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3357⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3696,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z931,(R Z5155 u36 36),Z931,Z931⟩,⟨Z1801,Z6610,Z1801,Z1801⟩,⟨(R Z2696 u120 120),Z7533,(R Z2696 u120 120),(R Z2696 u120 120)⟩⟩,⟨⟨(R (R u72 Z400 72) u88 88),Z4100,(R (R u72 Z400 72) u88 88),(R (R u72 Z400 72) u88 88)⟩,⟨Z1148,Z5397,Z1148,Z1148⟩,⟨(R (R Z2164 u98 98) u108 108),Z6858,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7808,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z663,(R Z4564 u36 36),Z663,Z663⟩,⟨(R u91 Z1425 91),(R Z5710 u36 36),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2371,Z7012,Z2371,Z2371⟩,Z3210⟩,⟨⟨Z772,Z5003,Z772,Z772⟩,⟨Z1545,(R (R Z6064 u34 34) u98 98),Z1545,Z1545⟩,⟨Z2477,(R (R Z7354 u34 34) u98 98),Z2477,Z2477⟩,Z3417⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3763,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z989,Z5193,Z989,Z989⟩,⟨(R u37 Z1878 37),Z6723,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2798,(R (R Z7694 u34 34) u98 98),Z2798,Z2798⟩⟩,⟨⟨(R u10 Z475 10),Z4212,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R (R u24 (R Z1225 u8 8) 24) u56 56),(R (R Z5450 u56 56) u120 120),(R (R u24 (R Z1225 u8 8) 24) u56 56),(R (R u24 (R Z1225 u8 8) 24) u56 56)⟩,⟨(R Z2219 u108 108),Z6898,(R Z2219 u108 108),(R Z2219 u108 108)⟩,Z3100⟩,⟨⟨Z681,Z4652,Z681,Z681⟩,⟨Z1483,(R Z5762 u36 36),Z1483,Z1483⟩,⟨Z2404,(R (R Z7072 u34 34) u98 98),Z2404,Z2404⟩,Z3274⟩,⟨⟨(R Z799 u8 8),(R (R Z5051 u56 56) u120 120),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u91 Z1580 91),(R (R Z6256 u34 34) u98 98),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2552,Z7376,Z2552,Z2552⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3575,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z859 65),Z5089,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u24 Z1624 24),(R (R Z6540 u34 34) u98 98),(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨(R u119 Z2621 119),(R (R Z7450 u34 34) u98 98),(R u119 Z2621 119),(R u119 Z2621 119)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3858,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u85 Z1070 85),(R Z5317 u36 36),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u37 Z1969 37),Z6784,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u121 Z2934 121),(R (R Z7747 u34 34) u98 98),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u44 Z574 44),Z4424,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u91 Z1378 91),(R (R Z5503 u56 56) u120 120),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u101 Z2304 101),Z6948,(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3174⟩,⟨⟨Z713,Z4908,Z713,Z713⟩,⟨Z1516,(R (R Z5839 u56 56) u120 120),Z1516,Z1516⟩,⟨(R u44 Z2436 44),Z7137,(R u44 Z2436 44),(R u44 Z2436 44)⟩,(R Z3314 u120 120)⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3642,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨Z913,(R (R Z5134 u56 56) u120 120),Z913,Z913⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6570,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2675,(R (R Z7512 u34 34) u98 98),Z2675,Z2675⟩⟩,⟨⟨(R u72 Z334 72),Z3890,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1115,Z5372,Z1115,Z1115⟩,⟨(R u121 Z2093 121),(R (R Z6842 u34 34) u98 98),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2974 121),Z7782,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z639,Z4512,Z639,Z639⟩,⟨(R u27 Z1396 27),Z5606,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2351 u38 38),(R (R Z6996 u34 34) u98 98),(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3198⟩,⟨⟨Z752,Z4946,Z752,Z752⟩,⟨Z1533,Z5966,Z1533,Z1533⟩,⟨(R u44 Z2452 44),Z7301,(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3727,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z935,Z5172,Z935,Z935⟩,⟨(R Z1814 u103 103),Z6619,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u37 Z2708 37),Z7540,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R (R u72 Z405 72) u88 88),Z4112,(R (R u72 Z405 72) u88 88),(R (R u72 Z405 72) u88 88)⟩,⟨(R u119 (R u85 Z1187 85) 119),(R (R Z5404 u56 56) u120 120),(R u119 (R u85 Z1187 85) 119),(R u119 (R u85 Z1187 85) 119)⟩,⟨(R (R Z2168 u74 74) u98 98),Z6870,(R (R Z2168 u74 74) u98 98),(R (R Z2168 u74 74) u98 98)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7833,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R Z669 u69 69),Z4596,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1429 91),(R (R Z5734 u56 56) u120 120),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2377,Z7023,Z2377,Z2377⟩,Z3240⟩,⟨⟨Z776,(R Z5014 u36 36),Z776,Z776⟩,⟨Z1549,Z6082,Z1549,Z1549⟩,⟨(R Z2484 u108 108),(R (R Z7359 u34 34) u98 98),(R Z2484 u108 108),(R Z2484 u108 108)⟩,Z3445⟩⟩,⟨⟨⟨(R u72 Z174 72),Z3791,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1004,Z5214,Z1004,Z1004⟩,⟨(R u37 Z1885 37),Z6732,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R (R Z2802 u117 117) u120 120),Z7700,(R (R Z2802 u117 117) u120 120),(R (R Z2802 u117 117) u120 120)⟩⟩,⟨⟨(R u10 Z482 10),Z4256,(R u10 Z482 10),(R u10 Z482 10)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5462,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u44 Z2224 44),(R (R Z6922 u34 34) u98 98),(R u44 Z2224 44),(R u44 Z2224 44)⟩,Z3105⟩,⟨⟨Z685,Z4664,Z685,Z685⟩,⟨Z1500,(R (R (R Z5770 u36 36) u56 56) u120 120),Z1500,Z1500⟩,⟨Z2409,(R (R Z7085 u34 34) u98 98),Z2409,Z2409⟩,Z3283⟩,⟨⟨(R Z803 u8 8),Z5060,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u91 Z1590 91),Z6274,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2568,Z7392,Z2568,Z2568⟩,Z3512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3596,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u85 (R u65 Z875 65) 85),Z5093,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1642,(R (R Z6549 u34 34) u98 98),Z1642,Z1642⟩,⟨(R u119 Z2632 119),Z7456,(R u119 Z2632 119),(R u119 Z2632 119)⟩⟩,⟨⟨(R u72 Z287 72),Z3862,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R (R u85 (R Z1092 u69 69) 85) u117 117),Z5333,(R (R u85 (R Z1092 u69 69) 85) u117 117),(R (R u85 (R Z1092 u69 69) 85) u117 117)⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),Z6797,(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,⟨(R u121 Z2940 121),(R (R Z7758 u34 34) u98 98),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u44 Z583 44),Z4444,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u91 Z1382 91),(R Z5543 u36 36),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u101 Z2313 101),Z6954,(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3181⟩,⟨⟨(R Z720 u74 74),Z4914,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1520,Z5850,Z1520,Z1520⟩,⟨(R u44 Z2440 44),Z7142,(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3651,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z922,Z5140,Z922,Z922⟩,⟨Z1765,Z6584,Z1765,Z1765⟩,⟨Z2682,(R (R Z7522 u34 34) u98 98),Z2682,Z2682⟩⟩,⟨⟨(R u72 Z383 72),Z4064,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u85 Z1129 85),(R (R (R Z5378 u36 36) u56 56) u120 120),(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z2112,(R (R Z6847 u34 34) u98 98),Z2112,Z2112⟩,⟨(R u121 Z2978 121),Z7787,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z644,Z4536,Z644,Z644⟩,⟨(R u27 Z1401 27),(R (R Z5634 u56 56) u120 120),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2358,Z7001,Z2358,Z2358⟩,Z3202⟩,⟨⟨Z757,Z4959,Z757,Z757⟩,⟨Z1537,(R (R Z5991 u34 34) u98 98),Z1537,Z1537⟩,⟨Z2463,Z7312,Z2463,Z2463⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3746,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u91 Z967 91),Z5177,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1854,Z6627,Z1854,Z1854⟩,⟨Z2760,Z7552,Z2760,Z2760⟩⟩,⟨⟨(R u1 Z417 1),Z4148,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u119 Z1193 119),Z5415,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R u44 Z2172 44),Z6885,(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨(R u44 Z3069 44),Z7843,(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨Z673,Z4612,Z673,Z673⟩,⟨(R Z1469 u21 21),(R (R Z5739 u56 56) u120 120),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2381,Z7054,Z2381,Z2381⟩,(R u119 Z3257 119)⟩,⟨⟨Z781,Z5022,Z781,Z781⟩,⟨(R u27 Z1554 27),Z6091,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u57 Z2490 57),Z7365,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3465⟩⟩,⟨⟨⟨Z181,Z3810,Z181,Z181⟩,⟨Z1018,(R (R Z5243 u56 56) u120 120),Z1018,Z1018⟩,⟨(R u101 Z1898 101),(R (R Z6738 u34 34) u98 98),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R (R u119 (R (R Z2853 u103 103) u117 117) 119) u120 120),Z7719,(R (R u119 (R (R Z2853 u103 103) u117 117) 119) u120 120),(R (R u119 (R (R Z2853 u103 103) u117 117) 119) u120 120)⟩⟩,⟨⟨(R u27 Z531 27),Z4284,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R (R Z5469 u36 36) u56 56) u120 120),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u44 Z2230 44),Z6927,(R u44 Z2230 44),(R u44 Z2230 44)⟩,(R u57 Z3118 57)⟩,⟨⟨(R u10 Z689 10),Z4684,(R u10 Z689 10),(R u10 Z689 10)⟩,⟨Z1504,(R (R (R Z5775 u36 36) u56 56) u120 120),Z1504,Z1504⟩,⟨Z2415,Z7090,Z2415,Z2415⟩,Z3293⟩,⟨⟨Z809,Z5065,Z809,Z809⟩,⟨(R u91 Z1597 91),(R (R Z6311 u34 34) u98 98),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2580,Z7403,Z2580,Z2580⟩,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3551,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u72 Z817 72),Z5073,(R u72 Z817 72),(R u72 Z817 72)⟩,⟨(R u24 Z1615 24),(R (R Z6494 u34 34) u98 98),(R u24 Z1615 24),(R u24 Z1615 24)⟩,⟨(R Z2591 u98 98),Z7435,(R Z2591 u98 98),(R Z2591 u98 98)⟩⟩,⟨⟨Z191,Z3823,Z191,Z191⟩,⟨Z1035,Z5278,Z1035,Z1035⟩,⟨(R u101 Z1939 101),Z6768,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u119 (R (R Z2858 u103 103) u117 117) 119),(R (R Z7737 u34 34) u98 98),(R u119 (R (R Z2858 u103 103) u117 117) 119),(R u119 (R (R Z2858 u103 103) u117 117) 119)⟩⟩,⟨⟨(R u91 Z550 91),Z4324,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1348,Z5481,Z1348,Z1348⟩,⟨(R u44 Z2242 44),(R (R Z6936 u34 34) u98 98),(R u44 Z2242 44),(R u44 Z2242 44)⟩,(R u121 Z3144 121)⟩,⟨⟨Z700,(R (R Z4712 u56 56) u120 120),Z700,Z700⟩,⟨Z1509,Z5789,Z1509,Z1509⟩,⟨Z2427,(R (R Z7128 u34 34) u98 98),Z2427,Z2427⟩,Z3302⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3604,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z898,(R (R Z5111 u56 56) u120 120),Z898,Z898⟩,⟨(R Z1653 u88 88),(R (R Z6554 u34 34) u98 98),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2649,Z7463,Z2649,Z2649⟩⟩,⟨⟨Z320,Z3875,Z320,Z320⟩,⟨(R u24 Z1107 24),(R (R Z5348 u56 56) u120 120),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R Z6829 u34 34) u98 98),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R u121 Z2945 121),(R (R Z7765 u34 34) u98 98),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R (R Z613 u74 74) u108 108),Z4464,(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨(R u91 Z1388 91),Z5591,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2325,Z6986,Z2325,Z2325⟩,Z3188⟩,⟨⟨Z728,Z4928,Z728,Z728⟩,⟨Z1526,(R (R Z5858 u56 56) u120 120),Z1526,Z1526⟩,⟨Z2445,Z7149,Z2445,Z2445⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3691,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z928,(R Z5148 u36 36),Z928,Z928⟩,⟨Z1791,Z6605,Z1791,Z1791⟩,⟨Z2693,(R (R Z7528 u34 34) u98 98),Z2693,Z2693⟩⟩,⟨⟨(R u72 Z392 72),Z4088,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1140,Z5388,Z1140,Z1140⟩,⟨(R u44 Z2129 44),Z6853,(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨Z2998,Z7804,Z2998,Z2998⟩⟩,⟨⟨Z654,Z4552,Z654,Z654⟩,⟨(R u91 Z1422 91),Z5673,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2367,Z7008,Z2367,Z2367⟩,Z3207⟩,⟨⟨Z768,(R Z4981 u36 36),Z768,Z768⟩,⟨Z1542,(R (R Z6061 u34 34) u98 98),Z1542,Z1542⟩,⟨Z2471,Z7344,Z2471,Z2471⟩,Z3390⟩⟩,⟨⟨⟨Z141,Z3754,Z141,Z141⟩,⟨(R u91 Z980 91),Z5190,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R (R Z1868 u98 98) u108 108),Z6720,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R (R Z2779 u38 38) u56 56),(R (R Z7691 u34 34) u98 98),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨(R u10 Z463 10),Z4180,(R u10 Z463 10),(R u10 Z463 10)⟩,⟨(R u24 Z1212 24),(R (R Z5439 u56 56) u120 120),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2211,Z6893,Z2211,Z2211⟩,Z3093⟩,⟨⟨(R u10 Z678 10),Z4632,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨Z1477,(R (R (R Z5757 u36 36) u56 56) u120 120),Z1477,Z1477⟩,⟨Z2392,Z7064,Z2392,Z2392⟩,Z3268⟩,⟨⟨Z793,(R (R Z5038 u56 56) u120 120),Z793,Z793⟩,⟨(R u27 Z1566 27),(R (R Z6132 u34 34) u98 98),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2541,Z7372,Z2541,Z2541⟩,Z3473⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3570,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u72 Z823 72),Z5082,(R u72 Z823 72),(R u72 Z823 72)⟩,⟨(R u24 Z1621 24),(R (R Z6535 u34 34) u98 98),(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨Z2597,(R (R Z7447 u34 34) u98 98),Z2597,Z2597⟩⟩,⟨⟨Z247,Z3837,Z247,Z247⟩,⟨(R Z1040 u88 88),(R (R Z5303 u56 56) u120 120),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u37 Z1959 37),Z6775,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u121 Z2931 121),(R (R Z7743 u34 34) u98 98),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u91 Z558 91),(R (R Z4355 u56 56) u120 120),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R Z1357 u74 74),Z5492,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u37 Z2278 37),Z6941,(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3166⟩,⟨⟨Z707,Z4904,Z707,Z707⟩,⟨Z1513,Z5801,Z1513,Z1513⟩,⟨(R Z2433 u103 103),(R (R Z7133 u34 34) u98 98),(R Z2433 u103 103),(R Z2433 u103 103)⟩,(R Z3311 u120 120)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3617,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z906,(R (R Z5123 u56 56) u120 120),Z906,Z906⟩,⟨(R Z1658 u88 88),(R (R Z6560 u34 34) u98 98),(R Z1658 u88 88),(R Z1658 u88 88)⟩,⟨(R (R Z2670 u36 36) u56 56),Z7475,(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩⟩,⟨⟨(R Z324 u8 8),Z3883,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u24 Z1111 24),(R Z5363 u36 36),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R (R Z2058 u103 103) u120 120),Z6836,(R (R Z2058 u103 103) u120 120),(R (R Z2058 u103 103) u120 120)⟩,⟨(R u57 Z2953 57),Z7772,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R Z617 u74 74) u108 108),Z4488,(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨(R u91 Z1393 91),Z5599,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2345,(R (R Z6992 u34 34) u98 98),Z2345,Z2345⟩,Z3195⟩,⟨⟨Z747,Z4937,Z747,Z747⟩,⟨Z1530,(R (R Z5871 u56 56) u120 120),Z1530,Z1530⟩,⟨Z2449,(R (R Z7297 u34 34) u98 98),Z2449,Z2449⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3699,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z932,Z5158,Z932,Z932⟩,⟨Z1811,Z6612,Z1811,Z1811⟩,⟨(R Z2698 u120 120),Z7534,(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z4104,(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨(R u24 Z1154 24),(R (R Z5399 u56 56) u120 120),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R (R (R Z2165 u74 74) u98 98) u108 108),Z6859,(R (R (R Z2165 u74 74) u98 98) u108 108),(R (R (R Z2165 u74 74) u98 98) u108 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7809,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R Z665 u69 69),(R (R (R Z4576 u36 36) u56 56) u120 120),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1426 91),(R Z5711 u36 36),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2372,Z7013,Z2372,Z2372⟩,Z3211⟩,⟨⟨Z773,Z5005,Z773,Z773⟩,⟨Z1546,Z6070,Z1546,Z1546⟩,⟨Z2481,(R (R Z7356 u34 34) u98 98),Z2481,Z2481⟩,Z3420⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3776,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u24 Z995 24),Z5197,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u37 Z1879 37),Z6726,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2799,(R (R Z7696 u34 34) u98 98),Z2799,Z2799⟩⟩,⟨⟨(R u10 Z478 10),Z4220,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R (R u24 (R Z1227 u8 8) 24) u56 56),Z5452,(R (R u24 (R Z1227 u8 8) 24) u56 56),(R (R u24 (R Z1227 u8 8) 24) u56 56)⟩,⟨(R Z2220 u108 108),Z6917,(R Z2220 u108 108),(R Z2220 u108 108)⟩,(R Z3101 u108 108)⟩,⟨⟨(R u10 Z682 10),Z4656,(R u10 Z682 10),(R u10 Z682 10)⟩,⟨Z1489,(R (R (R Z5764 u36 36) u56 56) u120 120),Z1489,Z1489⟩,⟨Z2405,Z7073,Z2405,Z2405⟩,Z3276⟩,⟨⟨Z800,(R (R Z5052 u56 56) u120 120),Z800,Z800⟩,⟨(R u91 Z1584 91),Z6258,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2554,Z7383,Z2554,Z2554⟩,Z3493⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3579,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u85 (R u65 Z862 65) 85),Z5090,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u24 Z1626 24),(R (R Z6545 u34 34) u98 98),(R u24 Z1626 24),(R u24 Z1626 24)⟩,⟨Z2623,(R (R Z7452 u34 34) u98 98),Z2623,Z2623⟩⟩,⟨⟨(R Z272 u38 38),Z3859,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u85 Z1073 85),Z5320,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u37 Z1971 37),Z6788,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 Z2935 121),(R (R Z7754 u34 34) u98 98),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u10 Z576 10),Z4428,(R u10 Z576 10),(R u10 Z576 10)⟩,⟨(R u91 Z1379 91),(R (R Z5504 u56 56) u120 120),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2307 101),(R (R Z6949 u34 34) u98 98),(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3178⟩,⟨⟨Z717,Z4910,Z717,Z717⟩,⟨Z1517,(R (R Z5847 u56 56) u120 120),Z1517,Z1517⟩,⟨Z2437,Z7139,Z2437,Z2437⟩,(R Z3315 u120 120)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3644,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z918,Z5136,Z918,Z918⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6572,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2676,Z7513,Z2676,Z2676⟩⟩,⟨⟨(R (R Z352 u69 69) u103 103),Z3891,(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨(R u85 Z1126 85),(R Z5374 u36 36),(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u121 Z2102 121),(R (R Z6843 u34 34) u98 98),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2975 121),Z7783,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z640,Z4520,Z640,Z640⟩,⟨(R u27 Z1398 27),(R Z5608 u36 36),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2353 u38 38),(R (R Z6997 u34 34) u98 98),(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3199⟩,⟨⟨Z753,Z4955,Z753,Z753⟩,⟨Z1534,Z5986,Z1534,Z1534⟩,⟨(R u44 Z2453 44),Z7309,(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3376⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3742,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z936,(R (R Z5174 u56 56) u120 120),Z936,Z936⟩,⟨(R Z1817 u103 103),Z6620,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R (R Z2722 u21 21) u55 55),Z7541,(R (R Z2722 u21 21) u55 55),(R (R Z2722 u21 21) u55 55)⟩⟩,⟨⟨Z406,Z4116,Z406,Z406⟩,⟨(R u85 Z1188 85),(R (R Z5408 u56 56) u120 120),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R (R (R Z2169 u74 74) u98 98) u108 108),Z6874,(R (R (R Z2169 u74 74) u98 98) u108 108),(R (R (R Z2169 u74 74) u98 98) u108 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7836,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R Z670 u69 69),Z4600,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1430 91),Z5735,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2378,Z7026,Z2378,Z2378⟩,(R u119 Z3245 119)⟩,⟨⟨Z777,(R (R (R Z5017 u36 36) u56 56) u120 120),Z777,Z777⟩,⟨Z1550,Z6086,Z1550,Z1550⟩,⟨Z2485,(R (R Z7361 u34 34) u98 98),Z2485,Z2485⟩,Z3446⟩⟩,⟨⟨⟨Z175,Z3795,Z175,Z175⟩,⟨Z1005,Z5215,Z1005,Z1005⟩,⟨(R (R u37 Z1888 37) u38 38),Z6733,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R (R Z2803 u117 117) u120 120),Z7701,(R (R Z2803 u117 117) u120 120),(R (R Z2803 u117 117) u120 120)⟩⟩,⟨⟨(R u10 Z484 10),Z4264,(R u10 Z484 10),(R u10 Z484 10)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5464 u36 36),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u44 Z2226 44),Z6923,(R u44 Z2226 44),(R u44 Z2226 44)⟩,(R u57 Z3106 57)⟩,⟨⟨Z686,Z4668,Z686,Z686⟩,⟨Z1501,(R Z5771 u36 36),Z1501,Z1501⟩,⟨Z2411,Z7086,Z2411,Z2411⟩,(R Z3288 u56 56)⟩,⟨⟨(R u72 Z805 72),Z5061,(R u72 Z805 72),(R u72 Z805 72)⟩,⟨(R u91 Z1591 91),Z6296,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2571,Z7394,Z2571,Z2571⟩,Z3536⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3598,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z883,Z5094,Z883,Z883⟩,⟨Z1644,(R (R Z6550 u34 34) u98 98),Z1644,Z1644⟩,⟨(R u119 Z2633 119),Z7457,(R u119 Z2633 119),(R u119 Z2633 119)⟩⟩,⟨⟨(R u72 Z288 72),Z3866,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨(R (R u85 (R Z1093 u69 69) 85) u117 117),Z5340,(R (R u85 (R Z1093 u69 69) 85) u117 117),(R (R u85 (R Z1093 u69 69) 85) u117 117)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z6798,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R u121 Z2941 121),(R (R Z7759 u34 34) u98 98),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u44 Z585 44),Z4448,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u91 Z1383 91),(R Z5544 u36 36),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u101 Z2316 101),Z6955,(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3183⟩,⟨⟨(R Z722 u74 74),(R (R Z4917 u56 56) u120 120),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1521,Z5851,Z1521,Z1521⟩,⟨(R u44 Z2441 44),Z7144,(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3661,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z923,Z5141,Z923,Z923⟩,⟨(R Z1786 u36 36),Z6590,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2683,(R (R Z7523 u34 34) u98 98),Z2683,Z2683⟩⟩,⟨⟨(R u72 Z384 72),Z4072,(R u72 Z384 72),(R u72 Z384 72)⟩,⟨(R u85 Z1130 85),Z5382,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨Z2117,Z6848,Z2117,Z2117⟩,⟨(R u121 Z2979 121),Z7788,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z647,(R (R Z4539 u56 56) u120 120),Z647,Z647⟩,⟨(R u27 Z1402 27),Z5636,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2359,Z7003,Z2359,Z2359⟩,Z3203⟩,⟨⟨Z759,(R (R Z4962 u56 56) u120 120),Z759,Z759⟩,⟨Z1538,(R (R Z5992 u34 34) u98 98),Z1538,Z1538⟩,⟨Z2464,Z7314,Z2464,Z2464⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3749,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u91 Z971 91),(R (R Z5179 u56 56) u120 120),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1863,Z6658,Z1863,Z1863⟩,⟨Z2762,Z7556,Z2762,Z2762⟩⟩,⟨⟨(R u65 Z443 65),Z4156,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u119 Z1194 119),Z5417,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R u44 Z2175 44),Z6887,(R u44 Z2175 44),(R u44 Z2175 44)⟩,(R u44 Z3072 44)⟩,⟨⟨Z674,Z4616,Z674,Z674⟩,⟨Z1470,(R (R Z5747 u56 56) u120 120),Z1470,Z1470⟩,⟨Z2382,Z7057,Z2382,Z2382⟩,Z3260⟩,⟨⟨Z783,(R (R Z5025 u56 56) u120 120),Z783,Z783⟩,⟨(R u27 Z1558 27),Z6100,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u121 Z2516 121),Z7366,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3469⟩⟩,⟨⟨⟨(R u72 Z184 72),Z3811,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z1019,(R (R Z5254 u56 56) u120 120),Z1019,Z1019⟩,⟨(R (R (R u101 (R Z1904 u69 69) 101) u103 103) u117 117),Z6739,(R (R (R u101 (R Z1904 u69 69) 101) u103 103) u117 117),(R (R (R u101 (R Z1904 u69 69) 101) u103 103) u117 117)⟩,⟨(R (R u119 (R Z2854 u117 117) 119) u120 120),Z7727,(R (R u119 (R Z2854 u117 117) 119) u120 120),(R (R u119 (R Z2854 u117 117) 119) u120 120)⟩⟩,⟨⟨(R u91 Z541 91),Z4292,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1307,Z5474,Z1307,Z1307⟩,⟨(R u44 Z2233 44),Z6928,(R u44 Z2233 44),(R u44 Z2233 44)⟩,(R u121 Z3132 121)⟩,⟨⟨(R u10 Z690 10),(R (R Z4696 u56 56) u120 120),(R u10 Z690 10),(R u10 Z690 10)⟩,⟨Z1505,(R (R (R Z5779 u36 36) u56 56) u120 120),Z1505,Z1505⟩,⟨Z2418,Z7092,Z2418,Z2418⟩,Z3294⟩,⟨⟨(R u72 Z811 72),Z5066,(R u72 Z811 72),(R u72 Z811 72)⟩,⟨(R u91 Z1598 91),(R (R Z6312 u34 34) u98 98),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2582,Z7405,Z2582,Z2582⟩,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3563,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u72 Z818 72),(R Z5078 u36 36),(R u72 Z818 72),(R u72 Z818 72)⟩,⟨(R u24 Z1617 24),(R (R Z6495 u34 34) u98 98),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R Z2592 u98 98),Z7438,(R Z2592 u98 98),(R Z2592 u98 98)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3830,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R Z1036 u88 88),Z5292,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u101 Z1940 101),(R (R Z6769 u34 34) u98 98),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u57 Z2923 57),(R (R Z7738 u34 34) u98 98),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R u91 Z554 91),Z4328,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1351,Z5487,Z1351,Z1351⟩,⟨(R u44 (R Z2245 u36 36) 44),Z6937,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,(R u121 Z3150 121)⟩,⟨⟨Z701,(R (R Z4716 u56 56) u120 120),Z701,Z701⟩,⟨Z1510,Z5793,Z1510,Z1510⟩,⟨(R Z2429 u103 103),(R (R Z7129 u34 34) u98 98),(R Z2429 u103 103),(R Z2429 u103 103)⟩,Z3303⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3613,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z901,Z5115,Z901,Z901⟩,⟨(R Z1654 u88 88),(R (R Z6555 u34 34) u98 98),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2651,Z7465,Z2651,Z2651⟩⟩,⟨⟨(R Z321 u8 8),Z3879,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u24 Z1108 24),Z5350,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u72 Z2050 72),Z6830,(R u72 Z2050 72),(R u72 Z2050 72)⟩,⟨(R u57 Z2947 57),(R (R Z7767 u34 34) u98 98),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z4468,(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨(R u91 Z1389 91),(R (R Z5594 u56 56) u120 120),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2329,Z6987,Z2329,Z2329⟩,Z3192⟩,⟨⟨Z729,Z4930,Z729,Z729⟩,⟨Z1527,(R (R Z5863 u56 56) u120 120),Z1527,Z1527⟩,⟨(R u44 Z2446 44),Z7151,(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3353⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3692,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z929,(R Z5150 u36 36),Z929,Z929⟩,⟨Z1799,Z6606,Z1799,Z1799⟩,⟨(R Z2694 u120 120),(R (R Z7530 u34 34) u98 98),(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨(R u72 Z394 72),Z4092,(R u72 Z394 72),(R u72 Z394 72)⟩,⟨Z1141,Z5390,Z1141,Z1141⟩,⟨(R u44 (R u10 Z2130 10) 44),Z6855,(R u44 (R u10 Z2130 10) 44),(R u44 (R u10 Z2130 10) 44)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7805,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z656,(R Z4556 u36 36),Z656,Z656⟩,⟨(R u91 Z1423 91),(R (R Z5694 u56 56) u120 120),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2368,Z7010,Z2368,Z2368⟩,Z3208⟩,⟨⟨Z770,Z4991,Z770,Z770⟩,⟨Z1543,(R (R Z6062 u34 34) u98 98),Z1543,Z1543⟩,⟨Z2475,Z7347,Z2475,Z2475⟩,Z3413⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3756,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u91 Z982 91),Z5191,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R Z1869 u108 108),(R (R Z6721 u34 34) u98 98),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2796,(R (R Z7692 u34 34) u98 98),Z2796,Z2796⟩⟩,⟨⟨(R u10 Z471 10),Z4184,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R u24 (R Z1222 u8 8) 24),Z5441,(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,⟨Z2214,Z6896,Z2214,Z2214⟩,Z3096⟩,⟨⟨Z679,(R (R Z4636 u56 56) u120 120),Z679,Z679⟩,⟨(R u85 Z1481 85),(R Z5759 u36 36),(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2401,Z7065,Z2401,Z2401⟩,Z3270⟩,⟨⟨Z796,Z5039,Z796,Z796⟩,⟨(R u27 Z1570 27),Z6136,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2545,Z7373,Z2545,Z2545⟩,Z3475⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3572,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z826,(R (R Z5084 u56 56) u120 120),Z826,Z826⟩,⟨Z1622,(R (R Z6536 u34 34) u98 98),Z1622,Z1622⟩,⟨Z2604,(R (R Z7448 u34 34) u98 98),Z2604,Z2604⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3841,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R Z1041 u88 88),(R (R Z5307 u56 56) u120 120),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u37 Z1960 37),Z6776,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u121 Z2932 121),(R (R Z7744 u34 34) u98 98),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z560,(R (R Z4356 u56 56) u120 120),Z560,Z560⟩,⟨(R Z1358 u74 74),Z5493,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u37 Z2285 37),Z6942,(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3172⟩,⟨⟨Z711,Z4905,Z711,Z711⟩,⟨Z1514,(R (R Z5819 u56 56) u120 120),Z1514,Z1514⟩,⟨(R Z2434 u103 103),(R (R Z7134 u34 34) u98 98),(R Z2434 u103 103),(R Z2434 u103 103)⟩,(R Z3312 u120 120)⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3619,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨Z909,Z5125,Z909,Z909⟩,⟨Z1659,(R (R Z6566 u34 34) u98 98),Z1659,Z1659⟩,⟨(R (R Z2672 u36 36) u56 56),Z7478,(R (R Z2672 u36 36) u56 56),(R (R Z2672 u36 36) u56 56)⟩⟩,⟨⟨(R u72 Z331 72),Z3886,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1112,Z5366,Z1112,Z1112⟩,⟨(R u57 Z2076 57),(R (R Z6839 u34 34) u98 98),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u57 Z2956 57),Z7773,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z618,Z4496,Z618,Z618⟩,⟨Z1394,Z5601,Z1394,Z1394⟩,⟨Z2348,(R (R Z6993 u34 34) u98 98),Z2348,Z2348⟩,Z3196⟩,⟨⟨Z749,Z4939,Z749,Z749⟩,⟨Z1531,Z5954,Z1531,Z1531⟩,⟨Z2450,Z7298,Z2450,Z2450⟩,Z3372⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3724,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z933,(R (R Z5161 u56 56) u120 120),Z933,Z933⟩,⟨(R Z1812 u103 103),Z6617,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R Z2699 u120 120),Z7536,(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨(R (R u72 Z403 72) u88 88),(R (R Z4107 u56 56) u120 120),(R (R u72 Z403 72) u88 88),(R (R u72 Z403 72) u88 88)⟩,⟨(R (R Z1174 u21 21) u55 55),Z5400,(R (R Z1174 u21 21) u55 55),(R (R Z1174 u21 21) u55 55)⟩,⟨(R (R Z2166 u74 74) u108 108),Z6860,(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7811,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R Z666 u69 69),(R Z4580 u36 36),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1427 91),(R (R (R Z5713 u36 36) u56 56) u120 120),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2374,Z7015,Z2374,Z2374⟩,(R Z3233 u55 55)⟩,⟨⟨Z774,(R Z5012 u36 36),Z774,Z774⟩,⟨Z1547,Z6071,Z1547,Z1547⟩,⟨(R Z2482 u108 108),(R (R Z7357 u34 34) u98 98),(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3441⟩⟩,⟨⟨⟨(R u72 Z172 72),Z3780,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R u24 Z1001 24),(R (R Z5204 u56 56) u120 120),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u37 Z1880 37),Z6727,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R (R Z2800 u117 117) u120 120),Z7697,(R (R Z2800 u117 117) u120 120),(R (R Z2800 u117 117) u120 120)⟩⟩,⟨⟨(R u10 Z480 10),(R (R Z4239 u56 56) u120 120),(R u10 Z480 10),(R u10 Z480 10)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5457,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2221 u108 108),Z6918,(R Z2221 u108 108),(R Z2221 u108 108)⟩,(R Z3102 u108 108)⟩,⟨⟨(R u10 Z683 10),(R (R Z4659 u56 56) u120 120),(R u10 Z683 10),(R u10 Z683 10)⟩,⟨(R u85 Z1493 85),(R Z5765 u36 36),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2406,Z7074,Z2406,Z2406⟩,Z3277⟩,⟨⟨(R Z801 u8 8),(R (R Z5053 u56 56) u120 120),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u91 Z1585 91),Z6260,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2556,Z7384,Z2556,Z2556⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3589,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z866 65),Z5091,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1629,(R (R Z6546 u34 34) u98 98),Z1629,Z1629⟩,⟨(R u119 Z2626 119),Z7453,(R u119 Z2626 119),(R u119 Z2626 119)⟩⟩,⟨⟨(R u72 Z284 72),Z3860,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5321,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u37 Z1973 37),Z6795,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z2937 121),(R (R Z7755 u34 34) u98 98),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u44 (R u10 Z578 10) 44),Z4436,(R u44 (R u10 Z578 10) 44),(R u44 (R u10 Z578 10) 44)⟩,⟨(R u91 Z1380 91),(R (R Z5505 u56 56) u120 120),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u101 Z2310 101),Z6950,(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3179⟩,⟨⟨(R Z718 u74 74),(R Z4911 u36 36),(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1518,(R (R Z5848 u56 56) u120 120),Z1518,Z1518⟩,⟨Z2438,Z7140,Z2438,Z2438⟩,(R Z3316 u120 120)⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3645,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨Z920,(R Z5138 u36 36),Z920,Z920⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6580,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2677,Z7518,Z2677,Z2677⟩⟩,⟨⟨(R u72 Z380 72),Z4052,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u85 Z1127 85),(R Z5375 u36 36),(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u121 Z2106 121),(R (R Z6844 u34 34) u98 98),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2976 121),Z7784,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z642,Z4524,Z642,Z642⟩,⟨(R u27 Z1399 27),(R Z5610 u36 36),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2354 u38 38),(R (R Z6998 u34 34) u98 98),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3200⟩,⟨⟨Z754,(R Z4956 u36 36),Z754,Z754⟩,⟨Z1535,(R (R Z5989 u34 34) u98 98),Z1535,Z1535⟩,⟨(R u44 Z2454 44),(R (R Z7310 u34 34) u98 98),(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3743,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u27 Z941 27),Z5175,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1850,Z6625,Z1850,Z1850⟩,⟨Z2753,Z7543,Z2753,Z2753⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z4124,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R u119 (R u85 Z1189 85) 119),(R (R Z5412 u56 56) u120 120),(R u119 (R u85 Z1189 85) 119),(R u119 (R u85 Z1189 85) 119)⟩,⟨Z2170,Z6875,Z2170,Z2170⟩,⟨Z3052,Z7837,Z3052,Z3052⟩⟩,⟨⟨Z671,Z4604,Z671,Z671⟩,⟨Z1446,Z5736,Z1446,Z1446⟩,⟨Z2379,Z7027,Z2379,Z2379⟩,(R u119 Z3246 119)⟩,⟨⟨Z778,(R Z5018 u36 36),Z778,Z778⟩,⟨Z1551,Z6088,Z1551,Z1551⟩,⟨(R Z2486 u108 108),Z7362,(R Z2486 u108 108),(R Z2486 u108 108)⟩,Z3456⟩⟩,⟨⟨⟨(R u72 Z179 72),Z3799,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R u24 Z1008 24),(R (R Z5218 u56 56) u120 120),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u101 Z1890 101),Z6734,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R Z2804 u117 117),Z7702,(R Z2804 u117 117),(R Z2804 u117 117)⟩⟩,⟨⟨(R u10 Z485 10),Z4272,(R u10 Z485 10),(R u10 Z485 10)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5466 u36 36),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u44 Z2227 44),Z6924,(R u44 Z2227 44),(R u44 Z2227 44)⟩,(R u57 Z3110 57)⟩,⟨⟨Z687,Z4672,Z687,Z687⟩,⟨Z1502,(R Z5772 u36 36),Z1502,Z1502⟩,⟨Z2412,Z7087,Z2412,Z2412⟩,(R Z3290 u56 56)⟩,⟨⟨Z806,Z5062,Z806,Z806⟩,⟨(R u91 Z1592 91),(R (R Z6309 u34 34) u98 98),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2574,(R (R Z7401 u34 34) u98 98),Z2574,Z2574⟩,Z3539⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3599,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z888,Z5095,Z888,Z888⟩,⟨Z1645,(R (R Z6551 u34 34) u98 98),Z1645,Z1645⟩,⟨(R u119 Z2639 119),Z7458,(R u119 Z2639 119),(R u119 Z2639 119)⟩⟩,⟨⟨(R u72 Z289 72),Z3868,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R (R u85 (R Z1094 u69 69) 85) u117 117),Z5341,(R (R u85 (R Z1094 u69 69) 85) u117 117),(R (R u85 (R Z1094 u69 69) 85) u117 117)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),Z6800,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R u121 Z2942 121),(R (R Z7760 u34 34) u98 98),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z596,Z4452,Z596,Z596⟩,⟨(R u91 Z1384 91),(R (R (R Z5547 u36 36) u56 56) u120 120),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u101 Z2317 101),Z6956,(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3184⟩,⟨⟨(R Z723 u74 74),Z4922,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1522,Z5852,Z1522,Z1522⟩,⟨(R u44 Z2442 44),Z7146,(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3339⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u98 98),Z3663,(R (R Z87 u74 74) u98 98),(R (R Z87 u74 74) u98 98)⟩,⟨Z924,(R (R Z5144 u56 56) u120 120),Z924,Z924⟩,⟨(R Z1787 u36 36),Z6592,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2687,(R (R Z7525 u34 34) u98 98),Z2687,Z2687⟩⟩,⟨⟨(R u72 Z386 72),Z4076,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u85 Z1131 85),Z5383,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u44 Z2118 44),Z6850,(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨(R u121 Z2980 121),Z7790,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z648,(R (R Z4540 u56 56) u120 120),Z648,Z648⟩,⟨(R u27 Z1403 27),(R (R Z5639 u56 56) u120 120),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2361,Z7004,Z2361,Z2361⟩,Z3204⟩,⟨⟨Z760,Z4963,Z760,Z760⟩,⟨Z1539,Z6010,Z1539,Z1539⟩,⟨Z2465,Z7315,Z2465,Z2465⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3750,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u91 Z973 91),(R (R Z5183 u56 56) u120 120),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R (R Z1865 u98 98) u108 108),Z6713,(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,⟨Z2771,Z7558,Z2771,Z2771⟩⟩,⟨⟨(R u65 Z447 65),Z4164,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u24 Z1202 24),Z5431,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2196,Z6890,Z2196,Z2196⟩,Z3074⟩,⟨⟨Z675,Z4620,Z675,Z675⟩,⟨(R Z1472 u21 21),(R (R Z5748 u56 56) u120 120),(R Z1472 u21 21),(R Z1472 u21 21)⟩,⟨Z2387,(R (R Z7058 u34 34) u98 98),Z2387,Z2387⟩,Z3264⟩,⟨⟨Z784,Z5026,Z784,Z784⟩,⟨(R u27 Z1559 27),(R (R Z6129 u34 34) u98 98),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u121 Z2523 121),Z7367,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3470⟩⟩,⟨⟨⟨(R u72 Z185 72),Z3814,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1029,Z5261,Z1029,Z1029⟩,⟨(R u101 Z1933 101),Z6740,(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨(R (R u119 (R (R Z2855 u103 103) u117 117) 119) u120 120),(R (R Z7733 u34 34) u98 98),(R (R u119 (R (R Z2855 u103 103) u117 117) 119) u120 120),(R (R u119 (R (R Z2855 u103 103) u117 117) 119) u120 120)⟩⟩,⟨⟨(R u91 Z544 91),(R (R Z4299 u56 56) u120 120),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u10 Z1324 10),Z5475,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R u44 Z2235 44),Z6929,(R u44 Z2235 44),(R u44 Z2235 44)⟩,(R u121 Z3137 121)⟩,⟨⟨Z691,Z4700,Z691,Z691⟩,⟨Z1506,(R (R (R Z5783 u36 36) u56 56) u120 120),Z1506,Z1506⟩,⟨Z2420,(R (R Z7118 u34 34) u98 98),Z2420,Z2420⟩,Z3296⟩,⟨⟨(R u72 Z812 72),(R (R Z5069 u56 56) u120 120),(R u72 Z812 72),(R u72 Z812 72)⟩,⟨Z1606,Z6319,Z1606,Z1606⟩,⟨Z2585,Z7406,Z2585,Z2585⟩,Z3547⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38349 ok38349)

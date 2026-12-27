import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s37752 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260687) (lf 108862657576996) (lf 57349)) (node (lf 1384489) (lf 1144030866671910996) (lf 1384489) (lf 1384489)) (node (lf 1614019) (lf 9371900858127027437632) (lf 1614019) (lf 1614019)) (node (lf 1108016365720617126) (lf 882790193923571720) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 122891) (lf 3260747) (lf 122058944790596) (lf 122891)) (node (lf 35737416622125) (lf 1117024659184746520) (lf 35737416622125) (lf 35737416622125)) (node (lf 1728595) (lf 98417296834568) (lf 1728595) (lf 1728595)) (node (lf 9372026984762366017742) (lf 1062971565098647560) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 466969) (lf 3539327) (lf 8191246189211708604484) (lf 466969)) (node (lf 3825639465) (lf 1144046257351671838) (lf 3825639465) (lf 3825639465)) (node (lf 1117015867118911640) (lf 12013748250) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 17249018101) (lf 999876089399083020) (lf 17249018101) (lf 17249018101))) (node (node (lf 122608365592719) (lf 1008913530458210348) (lf 122608365592719) (lf 122608365592719)) (node (lf 139100906021021) (lf 9371783753541599313964) (lf 139100906021021) (lf 139100906021021)) (node (lf 9371954918371161194702) (lf 107764152664132) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 141304358887647) (lf 8781541969884674048014) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 1597573) (lf 3326241) (lf 8117414159328276348964) (lf 1597573)) (node (lf 101166882300068) (lf 131956697751652) (lf 101166882300068) (lf 101166882300068)) (node (lf 12027736546106338197510) (lf 1144030867007455316) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15906726115) (lf 1062939679260966920) (lf 15906726115) (lf 15906726115))) (node (node (lf 9961593097067773902854) (lf 3473751) (lf 129757136912476) (lf 9961593097067773902854)) (node (lf 11879686313) (lf 6862963500321660567580) (lf 11879686313) (lf 11879686313)) (node (lf 7852499029) (lf 135805524606984) (lf 7852499029) (lf 7852499029)) (node (lf 111830139851395718072385586) (lf 6936669403027247153164) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 8043618172539944263818) (lf 878288799225069596) (lf 8781713136357328388164) (lf 8043618172539944263818)) (node (lf 16711622825) (lf 7084387486198430908456) (lf 16711622825) (lf 16711622825)) (node (lf 16846119067) (lf 1153006175592538138) (lf 16846119067) (lf 16846119067)) (node (lf 17114816731) (lf 6936669404126758780942) (lf 17114816731) (lf 17114816731))) (node (node (lf 1297071879068287000) (lf 1008913530995081268) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 9298023808193998979228) (lf 1117024660526923820) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 8657838161) (lf 1112519963132674118) (lf 8657838161) (lf 8657838161)) (node (lf 70927023611969) (lf 7305649328194964455450) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 4630585349) (lf 3408183) (lf 990882084149657636) (lf 4630585349)) (node (lf 130304812916909) (lf 1144052856904466556) (lf 130304812916909) (lf 130304812916909)) (node (lf 1695939) (lf 139654084493438) (lf 1695939) (lf 1695939)) (node (lf 139104396091627) (lf 990888681219162120) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 221203) (lf 3309929) (lf 8707746005082144538672) (lf 221203)) (node (lf 1466531) (lf 7822284264148849655836) (lf 1466531) (lf 1466531)) (node (lf 14430134423) (lf 1112497969007476748) (lf 14430134423) (lf 14430134423)) (node (lf 2007157) (lf 103363488743436) (lf 2007157) (lf 2007157))) (node (node (lf 4093878285) (lf 1135014318951071772) (lf 9445804931310846591046) (lf 4093878285)) (node (lf 35738222026781) (lf 8265096200508301541416) (lf 35738222026781) (lf 35738222026781)) (node (lf 139103322218709) (lf 12616958003) (lf 139103322218709) (lf 139103322218709)) (node (lf 114852675792889672121417788) (lf 8191093037137563779086) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 88255274414894044227608610) (lf 954870336271843392) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 12819325103) (lf 8412580087702768582708) (lf 12819325103) (lf 12819325103)) (node (lf 6778806309) (lf 1062971569863491678) (lf 6778806309) (lf 6778806309)) (node (lf 141304224686305) (lf 792718202181648410) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 1543626759) (lf 3440961) (lf 108863462883376) (lf 1543626759)) (node (lf 91277957943850287122137102) (lf 7084324427007554584600) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 5302181903) (lf 1117024664285020260) (lf 5302181903) (lf 5302181903)) (node (lf 69826438291503) (lf 1153029265336860680) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10182981059645553131524) (lf 3252619) (lf 7305793462074738245692) (lf 10182981059645553131524)) (node (lf 1564857) (lf 1080990364875931676) (lf 1564857) (lf 1564857)) (node (lf 16711868569) (lf 882803942785318926) (lf 16711868569) (lf 16711868569)) (node (lf 16980549845) (lf 8707709956493916209164) (lf 16980549845) (lf 16980549845))) (node (node (lf 120958896808076) (lf 878307491728326696) (lf 8781713150650979549278) (lf 120958896808076)) (node (lf 68723570810909) (lf 9372080988917983051816) (lf 68723570810909) (lf 68723570810909)) (node (lf 105785658228184424664186958) (lf 15839158380) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 139104664527037) (lf 8781442890692871716878) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 8412490009117514285188) (lf 123158725681248) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8657575985) (lf 1144046258828066868) (lf 8657575985) (lf 8657575985)) (node (lf 1099008066820260036) (lf 738668406630367240) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3383707) (lf 8781541976481743814682) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 548869) (lf 3227925) (lf 129753378816036) (lf 548869)) (node (lf 31338833158153) (lf 1035951072684589152) (lf 31338833158153) (lf 31338833158153)) (node (lf 1613893) (lf 9150593972437638709312) (lf 1613893) (lf 1613893)) (node (lf 8121016361) (lf 999883785980035080) (lf 8121016361) (lf 8121016361))) (node (node (lf 1269899) (lf 3260753) (lf 13288210502) (lf 1269899)) (node (lf 1369129474381430828) (lf 9371657643955939688476) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 14430150867) (lf 135801497583624) (lf 14430150867) (lf 14430150867)) (node (lf 9372026984762097385646) (lf 1153051255569743880) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 32437673631771) (lf 878300893584719896) (lf 990899676335702084) (lf 32437673631771)) (node (lf 8120705081) (lf 900814494748737576) (lf 8120705081) (lf 8120705081)) (node (lf 6241869851) (lf 882803943590625306) (lf 6241869851) (lf 6241869851)) (node (lf 2056315) (lf 8191345237617185357836) (lf 2056315) (lf 2056315))) (node (node (lf 999903581552459918) (lf 1116999921515298860) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 106115557073053) (lf 9150449846254446313516) (lf 106115557073053) (lf 106115557073053)) (node (lf 9371954918370892693662) (lf 1112510067393658948) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 140203773386943) (lf 1062927584633421838) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1597575) (lf 3408175) (lf 882795692287361060) (lf 1597575)) (node (lf 59926672416805) (lf 131956831969382) (lf 59926672416805) (lf 59926672416805)) (node (lf 7896134315035445444742) (lf 1117015866312949856) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1126030764565946594) (lf 12616957960) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 11745222791) (lf 3195229) (lf 130856782774366) (lf 11745222791)) (node (lf 12953460905) (lf 9371720694350722990108) (lf 12953460905) (lf 12953460905)) (node (lf 121510330785989) (lf 140749501890568) (lf 121510330785989) (lf 121510330785989)) (node (lf 2007251) (lf 8117261023746805940236) (lf 2007251) (lf 2007251))) (node (node (lf 237595) (lf 878300893853155356) (lf 1062958370958999622) (lf 237595)) (node (lf 11585104751533025091634) (lf 900825489865179176) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 53332555767837) (lf 846775147242684452) (lf 53332555767837) (lf 53332555767837)) (node (lf 9372081034554964132026) (lf 8117261024846317568014) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 1297089473536032792) (lf 1116999922052169780) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 4362592287) (lf 9372062976718496792620) (lf 4362592287) (lf 4362592287)) (node (lf 17248821469) (lf 122052099571763) (lf 17248821469) (lf 17248821469)) (node (lf 70926620958785) (lf 8707601877799440515098) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 303109) (lf 3359035) (lf 1153011673150914596) (lf 303109)) (node (lf 130303739076749) (lf 7084252369413516525592) (lf 130303739076749) (lf 130303739076749)) (node (lf 1794243) (lf 1144046260975550548) (lf 1794243) (lf 1794243)) (node (lf 139104127639725) (lf 882808885621522440) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10403111059) (lf 3260781) (lf 8191246178216592326704) (lf 10403111059)) (node (lf 3825639461) (lf 9371810766343270563868) (lf 3825639461) (lf 3825639461)) (node (lf 122609976631495) (lf 990890333708189708) (lf 122609976631495) (lf 122609976631495)) (node (lf 8121131061) (lf 120955675049996) (lf 8121131061) (lf 8121131061))) (node (node (lf 6241361933) (lf 878297595452440606) (lf 1153042459476590672) (lf 6241361933)) (node (lf 68723570860085) (lf 8412724196293774934056) (lf 68723570860085) (lf 68723570860085)) (node (lf 1135030266232520916) (lf 13154312260) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 141304224768221) (lf 107761669537806) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 88255274414894044227608580) (lf 1035935129564659776) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 17114325167) (lf 9371810779537410097204) (lf 17114325167) (lf 17114325167)) (node (lf 7852564549) (lf 738667307118723080) (lf 7852564549) (lf 7852564549)) (node (lf 141303956250817) (lf 8117414153830718210074) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 11208351879) (lf 3195205) (lf 129754184122416) (lf 11208351879)) (node (lf 105015240155279) (lf 1080966175351324696) (lf 105015240155279) (lf 105015240155279)) (node (lf 14966972615) (lf 1144050660901109880) (lf 14966972615) (lf 14966972615)) (node (lf 13503584176538181550126) (lf 1062958370958917640) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 5838725143) (lf 3449251) (lf 9445615774628938547260) (lf 5838725143)) (node (lf 1564851) (lf 9372062967922403770396) (lf 1564851) (lf 1564851)) (node (lf 16711852233) (lf 990890333842407438) (lf 16711852233) (lf 16711852233)) (node (lf 16443416757) (lf 8117450174931155845132) (lf 16443416757) (lf 16443416757))) (node (node (lf 2080563215) (lf 963877533915988008) (lf 2080563215) (lf 2080563215)) (node (lf 95509714830349899919622172) (lf 8264952087519248678956) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 105785658228184424395685918) (lf 846773490995847216) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 9445872513900345131196) (lf 8707709957593427836942) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1368103) (lf 16107765899) (lf 1368103) (lf 1368103)) (node (lf 106115557171377) (lf 131954818629690) (lf 106115557171377) (lf 106115557171377)) (node (lf 9003074083391570215076) (lf 882783596853706760) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3260681) (lf 1071941381092147226) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 548871) (lf 3195163) (lf 7305703376888051138596) (lf 548871)) (node (lf 3825541129) (lf 131956429316192) (lf 3825541129) (lf 3825541129)) (node (lf 125908377215173) (lf 1080990367291850816) (lf 125908377215173) (lf 125908377215173)) (node (lf 197920146898984) (lf 11006148616) (lf 197920146898984) (lf 197920146898984))) (node (node (lf 1206988891270258698) (lf 3375445) (lf 130855172161606) (lf 1206988891270258698)) (node (lf 11879702701) (lf 7084306414808068325404) (lf 11879702701) (lf 11879702701)) (node (lf 14430134419) (lf 108863664209928) (lf 14430134419) (lf 14430134419)) (node (lf 141303419363505) (lf 7231763265011608305676) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 85232590957988797898440714) (lf 954870333587488792) (lf 1153029265336959044) (lf 85232590957988797898440714)) (node (lf 12953526453) (lf 9150359772062875484200) (lf 12953526453) (lf 12953526453)) (node (lf 14967087323) (lf 84667764465690) (lf 14967087323) (lf 14967087323)) (node (lf 8523833451) (lf 8707863078881247084556) (lf 8523833451) (lf 8523833451))) (node (node (lf 6509813789) (lf 109964250431534) (lf 6509813789) (lf 6509813789)) (node (lf 139100905971885) (lf 1026930677746794540) (lf 139100905971885) (lf 139100905971885)) (node (lf 70925010329693) (lf 1112519962998456388) (lf 70925010329693) (lf 70925010329693)) (node (lf 9445881518900173848766) (lf 8707863079980758712334) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 1335443) (lf 3244337) (lf 8781532974780047196196) (lf 1335443)) (node (lf 33538124849165) (lf 136355549110392) (lf 33538124849165) (lf 33538124849165)) (node (lf 13490512069) (lf 131956697792612) (lf 13490512069) (lf 13490512069)) (node (lf 68726792478765) (lf 14764703752) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 7600842271574514024582) (lf 3342685) (lf 140753461313646) (lf 7600842271574514024582)) (node (lf 8855301943827497320616) (lf 8264952078723155656732) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 134705007206597) (lf 16577036300) (lf 134705007206597) (lf 134705007206597)) (node (lf 2023603) (lf 9445426597056309575692) (lf 2023603) (lf 2023603))) (node (node (lf 1946378253) (lf 878307490923020316) (lf 8707854103567829532742) (lf 1946378253)) (node (lf 855787295844221082) (lf 9371810772940340330536) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 12839366271999406669852) (lf 1112497970618089508) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 68727731888189) (lf 9445426598155821203470) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 15235080355) (lf 109964250529850) (lf 15235080355) (lf 15235080355)) (node (lf 8523341883) (lf 1080987067548958766) (lf 8523341883) (lf 8523341883)) (node (lf 15504023779) (lf 130849266335795) (lf 15504023779) (lf 15504023779)) (node (lf 141304359002305) (lf 108861986488346) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 13221601413) (lf 3522875) (lf 9445723847825856102436) (lf 13221601413)) (node (lf 1062946280693858444) (lf 6198817661073102192664) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1053962173398139018) (lf 9371972933313251541088) (lf 1053962173398139018) (lf 1053962173398139018)) (node (lf 139104127590573) (lf 1062952873400696840) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 3557007385) (lf 3211631) (lf 999895880608383024) (lf 3557007385)) (node (lf 134702859460773) (lf 1135017067730141212) (lf 134702859460773) (lf 134702859460773)) (node (lf 14430150857) (lf 1062926485121556492) (lf 14430150857) (lf 14430150857)) (node (lf 7852564533) (lf 140746884644876) (lf 7852564533) (lf 7852564533))) (node (node (lf 121506572230797) (lf 109964250300446) (lf 1071986461069115472) (lf 121506572230797)) (node (lf 35738221977645) (lf 9371954888128416448552) (lf 35738221977645) (lf 35738221977645)) (node (lf 1135030266232471708) (lf 655411) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 139105067049149) (lf 122055320911886) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 99517413531813) (lf 1116999922857476160) (lf 99517413531813) (lf 99517413531813)) (node (lf 4362592317) (lf 8486511179185817124916) (lf 4362592317) (lf 4362592317)) (node (lf 107598678076771388835266596) (lf 891789696731021320) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 9482770506747171569856) (lf 8191237158922709663770) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 891803995751956615) (lf 3342661) (lf 12617121852) (lf 891803995751956615)) (node (lf 131404458745999) (lf 9371810764144247308312) (lf 131404458745999) (lf 131404458745999)) (node (lf 14966972559) (lf 16576544819) (lf 14966972559) (lf 14966972559)) (node (lf 132507192058031) (lf 122052099571720) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14429659287) (lf 3391869) (lf 8781541995173441486908) (lf 14429659287)) (node (lf 1564823) (lf 7084360459103108497438) (lf 1564823) (lf 1564823)) (node (lf 15101141145) (lf 1062927584633184270) (lf 15101141145) (lf 15101141145)) (node (lf 974951) (lf 9445615748240659480588) (lf 974951) (lf 974951))) (node (node (lf 6375858207) (lf 131954482937896) (lf 6375858207) (lf 6375858207)) (node (lf 106115557187757) (lf 9297969755648862617644) (lf 106115557187757) (lf 106115557187757)) (node (lf 140202833862871) (lf 135801497845808) (lf 140202833862871) (lf 140202833862871)) (node (lf 9445872510601273245884) (lf 8117450176030667472910) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 11745435815) (lf 138551888470140) (lf 11745435815) (lf 11745435815)) (node (lf 869299194305118384) (lf 9150593969139103825978) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7449927751) (lf 999877188910170120) (lf 7449927751) (lf 7449927751)) (node (lf 3195149) (lf 8781641055673546145818) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1106053) (lf 3178785) (lf 8707655926492527198244) (lf 1106053)) (node (lf 828759099802173604) (lf 1135030264486920288) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 8412670170696942895236) (lf 9298276011418640646208) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315742819) (lf 891802890870751240) (lf 7315742819) (lf 7315742819))) (node (node (lf 11611119757) (lf 3539285) (lf 15838576720) (lf 11611119757)) (node (lf 12953460911) (lf 1080956280014962716) (lf 12953460911) (lf 12953460911)) (node (lf 6241820755) (lf 120958292295688) (lf 6241820755) (lf 6241820755)) (node (lf 1153054011731837104) (lf 8190993956846249820172) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 120409073885339) (lf 131954482806808) (lf 9445723865418042146884) (lf 120409073885339)) (node (lf 12953526441) (lf 900818892795314216) (lf 12953526441) (lf 12953526441)) (node (lf 14967070931) (lf 999883785980239898) (lf 14967070931) (lf 14967070931)) (node (lf 16980599019) (lf 9445795892225754628108) (lf 16980599019) (lf 16980599019))) (node (node (lf 4362313753) (lf 878304193998700596) (lf 4362313753) (lf 4362313753)) (node (lf 9298023808194401697964) (lf 1144024268058640428) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 8657838175) (lf 108859637760070) (lf 8657838175) (lf 8657838175)) (node (lf 70927023841377) (lf 9445795893325266255886) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 1089541) (lf 3424565) (lf 8191246171619522560036) (lf 1089541)) (node (lf 103915728511141) (lf 1135043454868357240) (lf 103915728511141) (lf 103915728511141)) (node (lf 876623) (lf 1117019164847833190) (lf 876623) (lf 876623)) (node (lf 1639378441399517228) (lf 17180917768) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 11812323468) (lf 3514795) (lf 7305793455477668479024) (lf 11812323468)) (node (lf 417827) (lf 8264979100320919928860) (lf 417827) (lf 417827)) (node (lf 12618104422856248672278) (lf 1112496869495832588) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1859795) (lf 8117306059743079727116) (lf 1859795) (lf 1859795))) (node (node (lf 51129237069837) (lf 1008892084880957468) (lf 8781650087062056714310) (lf 51129237069837)) (node (lf 1126004372998078618) (lf 131954818482216) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 139103322218715) (lf 990890335318802468) (lf 139103322218715) (lf 139103322218715)) (node (lf 70926889361469) (lf 7231862345302922264590) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 55528357437477) (lf 1116999922454822970) (lf 55528357437477) (lf 55528357437477)) (node (lf 12953575611) (lf 9297996781644673400884) (lf 12953575611) (lf 12953575611)) (node (lf 15772442787) (lf 140754065293392) (lf 15772442787) (lf 15772442787)) (node (lf 141304358904001) (lf 130852219371546) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 1006706695) (lf 3326269) (lf 8781713118765142343716) (lf 1006706695)) (node (lf 61026184060943) (lf 6346436649659320827928) (lf 61026184060943) (lf 61026184060943)) (node (lf 7449747535) (lf 9298276029010826690656) (lf 7449747535) (lf 7449747535)) (node (lf 1135037413930598572) (lf 990899676335603720) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 10182836931263069306884) (lf 3359091) (lf 8707854091473201627184) (lf 10182836931263069306884)) (node (lf 1098979476296319140) (lf 9150593952646429409308) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 16711950551) (lf 1153057303689166860) (lf 16711950551) (lf 16711950551)) (node (lf 16712114405) (lf 8781442889593360089100) (lf 16712114405) (lf 16712114405))) (node (node (lf 120956816408716) (lf 1116999920575774750) (lf 8781650099156684619868) (lf 120956816408716)) (node (lf 68723839311917) (lf 1135039058768003112) (lf 68723839311917) (lf 68723839311917)) (node (lf 69825498701855) (lf 14764703795) (lf 69825498701855) (lf 69825498701855)) (node (lf 141304224653533) (lf 7305703364793423233038) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 125906229502117) (lf 1144021520621748288) (lf 125906229502117) (lf 125906229502117)) (node (lf 70922862567473) (lf 9150611980239078457396) (lf 70922862567473) (lf 70922862567473)) (node (lf 134706081079493) (lf 1062926485121237000) (lf 134706081079493) (lf 134706081079493)) (node (lf 3162371) (lf 891797393983979546) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9740061028098481635332) (lf 3342663) (lf 140750105870396) (lf 9740061028098481635332)) (node (lf 1071961176731410574) (lf 9150593950447406153752) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 22549241934) (lf 98415820259336) (lf 22549241934) (lf 22549241934)) (node (lf 140203773485231) (lf 999920069864292360) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 14429642887) (lf 3359103) (lf 8707863105269526151228) (lf 14429642887)) (node (lf 2023575) (lf 1080969474288910366) (lf 2023575) (lf 2023575)) (node (lf 1008923978503880856) (lf 1112519959374577678) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 2023655) (lf 8707754992490189996044) (lf 2023655) (lf 2023655))) (node (node (lf 87421577519247) (lf 878300894926897196) (lf 87421577519247) (lf 87421577519247)) (node (lf 103916399665309) (lf 8264979109117012951084) (lf 103916399665309) (lf 103916399665309)) (node (lf 140202699612375) (lf 990895278289027123) (lf 140202699612375) (lf 140202699612375)) (node (lf 115457138711704186634747966) (lf 9445615749340171108366) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 11745419399) (lf 1035944475614822484) (lf 11745419399) (lf 11745419399)) (node (lf 1153027620231119024) (lf 131954818678848) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 131407143297191) (lf 738675003700232200) (lf 131407143297191) (lf 131407143297191)) (node (lf 3326221) (lf 8781713113267584204826) (lf 3326221) (lf 3326221)))))) (node (node (node (node (node (lf 90117) (lf 3326223) (lf 11006509092) (lf 90117)) (node (lf 2751782921) (lf 131955758227542) (lf 2751782921) (lf 2751782921)) (node (lf 1630403) (lf 1080981571198697536) (lf 1630403) (lf 1630403)) (node (lf 9076870067985174806694) (lf 891797393312530440) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 221195) (lf 3178833) (lf 129755526299716) (lf 221195)) (node (lf 35737416622121) (lf 1144046256949018648) (lf 35737416622121) (lf 35737416622121)) (node (lf 5839167571) (lf 417800) (lf 5839167571) (lf 5839167571)) (node (lf 9372026984762366017710) (lf 1071978764487606280) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 3825410057) (lf 878287699444989976) (lf 8707755023276515573828) (lf 3825410057)) (node (lf 8120639541) (lf 9372080983420424912926) (lf 8120639541) (lf 8120639541)) (node (lf 1794139) (lf 792718200235491354) (lf 1794139) (lf 1794139)) (node (lf 16712114361) (lf 1062926485121794060) (lf 16712114361) (lf 16712114361))) (node (node (lf 855771350710796430) (lf 1026927928967725100) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 106115557138605) (lf 900825490133614636) (lf 106115557138605) (lf 106115557138605)) (node (lf 8265145767599913156766) (lf 107760126132292) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 141304358887615) (lf 9445624756539425865742) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1138823) (lf 3195173) (lf 8707709969688055742500) (lf 1138823)) (node (lf 1417261) (lf 1117018065000661092) (lf 1417261) (lf 1417261)) (node (lf 127008023060679) (lf 1144031966519083094) (lf 127008023060679) (lf 127008023060679)) (node (lf 16846266603) (lf 1071946878649925640) (lf 16846266603) (lf 16846266603))) (node (node (lf 9961593105863866925062) (lf 3490135) (lf 130856648556636) (lf 9961593105863866925062)) (node (lf 132503030833321) (lf 7084324429206577840156) (lf 132503030833321) (lf 132503030833321)) (node (lf 12544308438262509879364) (lf 130853897093128) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2023669) (lf 7231817308207136849932) (lf 2023669) (lf 2023669))) (node (node (lf 8043618171440365453450) (lf 774704907143184412) (lf 9445804930211334963268) (lf 8043618171440365453450)) (node (lf 16711622809) (lf 900822191330246696) (lf 16711622809) (lf 16711622809)) (node (lf 9224371956933029675162) (lf 11006271524) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17114816699) (lf 7231817309306648477710) (lf 17114816699) (lf 17114816699))) (node (node (lf 1297089471254331416) (lf 1026927929504596020) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 1564735) (lf 1135039059036438572) (lf 1564735) (lf 1564735)) (node (lf 15101321437) (lf 1153057307581481030) (lf 15101321437) (lf 15101321437)) (node (lf 70926889590881) (lf 738675006653104154) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 106501) (lf 3424567) (lf 999889283538616356) (lf 106501)) (node (lf 130304007577741) (lf 5829873772398985314328) (lf 130304007577741) (lf 130304007577741)) (node (lf 1794255) (lf 1144050658216755320) (lf 1794255) (lf 1794255)) (node (lf 132507057873069) (lf 999895880608120840) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 679955) (lf 3178861) (lf 8781532981377116962864) (lf 679955)) (node (lf 1466515) (lf 8265006121918684200988) (lf 1466515) (lf 1466515)) (node (lf 14967038151) (lf 98415686582284) (lf 14967038151) (lf 14967038151)) (node (lf 8389599349) (lf 107761535320076) (lf 8389599349) (lf 8389599349))) (node (node (lf 6241361933) (lf 1144021518205829148) (lf 999920069864292432) (lf 6241361933)) (node (lf 68723839311931) (lf 1080980470076440616) (lf 68723839311931) (lf 68723839311931)) (node (lf 123709890928797) (lf 12617932860) (lf 123709890928797) (lf 123709890928797)) (node (lf 114852565098911132447113276) (lf 8707601871202370748430) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 88255274378863047984037892) (lf 1008911878976176192) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12819325087) (lf 8486367063997741006900) (lf 12819325087) (lf 12819325087)) (node (lf 59930162520101) (lf 1071978764487606323) (lf 59930162520101) (lf 59930162520101)) (node (lf 141304224686273) (lf 8191147086930162090010) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 2617368583) (lf 3522881) (lf 11811815472) (lf 2617368583)) (node (lf 11142328850567594819598) (lf 1080958478769815576) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 7449862223) (lf 1144046262049292388) (lf 7449862223) (lf 7449862223)) (node (lf 13503584176538450182222) (lf 108857020432392) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 10182981059645553180676) (lf 3375481) (lf 8117450201319434911804) (lf 10182981059645553180676)) (node (lf 1515687) (lf 1117024659453181980) (lf 1515687) (lf 1515687)) (node (lf 15101239497) (lf 1112497969141694478) (lf 15101239497) (lf 15101239497)) (node (lf 16980549813) (lf 8781496932788888633356) (lf 16980549813) (lf 16980549813))) (node (node (lf 1302559) (lf 109962438205480) (lf 9445804944504986124382) (lf 1302559)) (node (lf 68723570745373) (lf 6862999537914772619308) (lf 68723570745373) (lf 68723570745373)) (node (lf 105784551419033653416149022) (lf 15972810803) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 139104664395965) (lf 7231970431693979353102) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 8412526037914533249156) (lf 125357748936804) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 96718788228421268288241712) (lf 1080969476167958586) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1099008066820260004) (lf 9529573384) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3178761) (lf 9445624763136495632410) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 90119) (lf 3277077) (lf 130852890460196) (lf 90119)) (node (lf 3825541157) (lf 131956428505099) (lf 3825541157) (lf 3825541157)) (node (lf 1459212463387459588) (lf 9298167925027583557696) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 8120999977) (lf 1062934181702746120) (lf 8120999977) (lf 8120999977))) (node (node (lf 1155085) (lf 3293521) (lf 120959567364166) (lf 1155085)) (node (lf 1369129474381430824) (lf 6346436651858344083484) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 14698586323) (lf 103358119960584) (lf 14698586323) (lf 14698586323)) (node (lf 9372022478413690945710) (lf 1153052355081388040) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 85231410240267290920763402) (lf 878304192119652376) (lf 999906875724660804) (lf 85231410240267290920763402)) (node (lf 3825541145) (lf 7822194198753371848744) (lf 3825541145) (lf 3825541145)) (node (lf 6376087635) (lf 1112496870435356698) (lf 6376087635) (lf 6376087635)) (node (lf 8523849851) (lf 8707854071681992327180) (lf 8523849851) (lf 8523849851))) (node (node (lf 999903581552427150) (lf 1135014320024813612) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 139101174472877) (lf 9298023798844391161900) (lf 139101174472877) (lf 139101174472877)) (node (lf 9371950412022486253726) (lf 999906881429028932) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 9445881521099734106334) (lf 1071934784022380558) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1204363) (lf 3440943) (lf 8117450188125295378468) (lf 1204363)) (node (lf 33538393350157) (lf 1117019164512288870) (lf 33538393350157) (lf 33538393350157)) (node (lf 8486430125394151096454) (lf 1135030264822464608) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1941613) (lf 13153894408) (lf 1941613) (lf 1941613))) (node (node (lf 11745353871) (lf 3244381) (lf 140752387571806) (lf 11745353871)) (node (lf 132504104607913) (lf 6862999529118679597084) (lf 132504104607913) (lf 132504104607913)) (node (lf 14832804037) (lf 140746079264776) (lf 14832804037) (lf 14832804037)) (node (lf 2007219) (lf 8191048000041778364428) (lf 2007219) (lf 2007219))) (node (node (lf 1946378253) (lf 837755301926486044) (lf 1071965570347958342) (lf 1946378253)) (node (lf 94905178124558541550665754) (lf 8265006128515753967656) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725987057693) (lf 882803944261713956) (lf 68725987057693) (lf 68725987057693)) (node (lf 2072701) (lf 8191048001141289992206) (lf 2072701) (lf 2072701))) (node (node (lf 2617548835) (lf 1135014320561684532) (lf 2617548835) (lf 2617548835)) (node (lf 8523358271) (lf 9372080991117006307372) (lf 8523358271) (lf 8523358271)) (node (lf 140752589668572) (lf 135804584968272) (lf 140752589668572) (lf 140752589668572)) (node (lf 141304359002361) (lf 8781388854094412939290) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 565253) (lf 3391803) (lf 8191345250811324891172) (lf 565253)) (node (lf 130304812884109) (lf 8264843990133075312664) (lf 130304812884109) (lf 130304812884109)) (node (lf 1925315) (lf 1080987070233313366) (lf 1925315) (lf 1925315)) (node (lf 139104396091621) (lf 891816085010481160) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 14161207443) (lf 3309933) (lf 8707755012281399296048) (lf 14161207443)) (node (lf 4094074917) (lf 1008916278163537948) (lf 4094074917) (lf 4094074917)) (node (lf 122609976631447) (lf 990868891822161932) (lf 122609976631447) (lf 122609976631447)) (node (lf 8389566565) (lf 122055186694156) (lf 8389566565) (lf 8389566565))) (node (node (lf 6241624093) (lf 878300893987373086) (lf 1062971565098647632) (lf 6241624093)) (node (lf 33539064438813) (lf 1080987067146305576) (lf 33539064438813) (lf 33539064438813)) (node (lf 1008927827197329564) (lf 13288128563) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 141304224768189) (lf 108861181181966) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 125905424130211) (lf 131954281373760) (lf 125905424130211) (lf 125905424130211)) (node (lf 17114325151) (lf 1008916279774150708) (lf 17114325151) (lf 17114325151)) (node (lf 7852564517) (lf 9395339272) (lf 7852564517) (lf 7852564517)) (node (lf 141303419248833) (lf 8781496940485470027802) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 13355835527) (lf 3227973) (lf 140749300564016) (lf 13355835527)) (node (lf 131404458762415) (lf 7822284261949826400280) (lf 131404458762415) (lf 131404458762415)) (node (lf 16040714439) (lf 1144052859924365436) (lf 16040714439) (lf 16040714439)) (node (lf 132507192090855) (lf 1071965570347876360) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 10268893331) (lf 3539321) (lf 8117459208518689669180) (lf 10268893331)) (node (lf 1466535) (lf 1080956280149180446) (lf 1466535) (lf 1466535)) (node (lf 14295834777) (lf 1112510063769780238) (lf 14295834777) (lf 14295834777)) (node (lf 9298276040562678857908) (lf 8191237151226128269324) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 6375596055) (lf 1008913530189774888) (lf 6375596055) (lf 6375596055)) (node (lf 95509714816837451367415836) (lf 8412526040109193527340) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 123710025195735) (lf 1112496871911751728) (lf 123710025195735) (lf 123710025195735)) (node (lf 9445872513900345000124) (lf 8781496933888400261134) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 3154452519) (lf 16107765827) (lf 3154452519) (lf 3154452519)) (node (lf 141300197728441) (lf 1144024268998164538) (lf 141300197728441) (lf 141300197728441)) (node (lf 1099008066820014244) (lf 891790796242665480) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3293449) (lf 1153006175592775706) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 286739) (lf 3277083) (lf 792723699739787300) (lf 286739)) (node (lf 97318121824421) (lf 1117015862219309152) (lf 97318121824421) (lf 97318121824421)) (node (lf 1026937276696404162) (lf 1117024661869101120) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 197920146882600) (lf 792723697592205320) (lf 197920146882600) (lf 197920146882600))) (node (node (lf 9887652997285959254020) (lf 3391829) (lf 140750776959046) (lf 9887652997285959254020)) (node (lf 106114751783081) (lf 900812294920142876) (lf 106114751783081) (lf 106114751783081)) (node (lf 14698569875) (lf 135802974158856) (lf 14698569875) (lf 14698569875)) (node (lf 141303419347121) (lf 7305550241306580729868) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 87421711769747) (lf 1008913529116033048) (lf 8191345268403510935620) (lf 87421711769747)) (node (lf 12416622761) (lf 9297933724652820332584) (lf 12416622761) (lf 12416622761)) (node (lf 14832853203) (lf 135800021450778) (lf 14832853203) (lf 14832853203)) (node (lf 8523833403) (lf 8781650055176219508748) (lf 8523833403) (lf 8523833403))) (node (node (lf 4362330137) (lf 131954482987054) (lf 4362330137) (lf 4362330137)) (node (lf 139100905971869) (lf 1035937877001551916) (lf 139100905971869) (lf 139100905971869)) (node (lf 6510338141) (lf 1153029268759904324) (lf 6510338141) (lf 6510338141)) (node (lf 9408965512754617893054) (lf 8781650056275731136526) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1597587) (lf 3309873) (lf 9445615761434799013924) (lf 1597587)) (node (lf 59927477723173) (lf 136355549569144) (lf 59927477723173) (lf 59927477723173)) (node (lf 13490503876) (lf 1117018065336205412) (lf 13490503876) (lf 13490503876)) (node (lf 68726792429613) (lf 14898937864) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 11879440525) (lf 3162463) (lf 7231970450385677025328) (lf 11879440525)) (node (lf 1466419) (lf 1080962877084827676) (lf 1466419) (lf 1466419)) (node (lf 1098999269653364932) (lf 882782497342382092) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2056419) (lf 90169349013516) (lf 2056419) (lf 2056419))) (node (node (lf 4093878299) (lf 109961632899100) (lf 8781641079862801956934) (lf 4093878299)) (node (lf 1126004373065261234) (lf 1008916278968844328) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 12839492374438441861148) (lf 90165322604580) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 70926889558125) (lf 90169483231246) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1017911383462019235) (lf 954870335869190202) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 4228243487) (lf 9371954891426951331886) (lf 4228243487) (lf 4228243487)) (node (lf 15772459235) (lf 130853897093200) (lf 15772459235) (lf 15772459235)) (node (lf 141304358969585) (lf 10335420442) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 13221798021) (lf 3195197) (lf 8707863092075386617892) (lf 13221798021)) (node (lf 1062952877763625100) (lf 7084261376612771282968) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1695823) (lf 1117024664016584800) (lf 1695823) (lf 1695823)) (node (lf 1135039063399416036) (lf 1071960072789655560) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 5704491033) (lf 3285391) (lf 1062946276331094064) (lf 5704491033)) (node (lf 846777897163571364) (lf 1144024266984898588) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 16711868629) (lf 1062926485860220940) (lf 16711868629) (lf 16711868629)) (node (lf 7852433461) (lf 7231916387398939181068) (lf 7852433461) (lf 7852433461))) (node (node (lf 121508719730843) (lf 954870333990141982) (lf 1153051255569743952) (lf 121508719730843)) (node (lf 35738221977629) (lf 1080989266169593896) (lf 35738221977629) (lf 35738221977629)) (node (lf 1826911) (lf 1466448) (lf 1826911) (lf 1826911)) (node (lf 141304224719085) (lf 129751902421006) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 125905692598437) (lf 1135012668542779456) (lf 125905692598437) (lf 125905692598437)) (node (lf 4362592305) (lf 1080987067951611956) (lf 4362592305) (lf 4362592305)) (node (lf 130307497681093) (lf 76971182751752) (lf 130307497681093) (lf 130307497681093)) (node (lf 9482770506746634698944) (lf 8707745992987516633114) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 9740061028098481635332) (lf 3162439) (lf 122058407919676) (lf 9740061028098481635332)) (node (lf 855780697969049742) (lf 131954818351128) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 16040714383) (lf 135805658841139) (lf 16040714383) (lf 16040714383)) (node (lf 140203907735759) (lf 129749620490248) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10671546515) (lf 3416479) (lf 9445624781828193304636) (lf 10671546515)) (node (lf 2023615) (lf 7084387480700872769566) (lf 2023615) (lf 2023615)) (node (lf 16711950489) (lf 1062927585371848718) (lf 16711950489) (lf 16711950489)) (node (lf 974935) (lf 891789697402585100) (lf 974935) (lf 974935))) (node (node (lf 52228882915343) (lf 1116999921246863400) (lf 52228882915343) (lf 52228882915343)) (node (lf 106115557187741) (lf 9371756731943835041836) (lf 106115557187741) (lf 106115557187741)) (node (lf 140202833862863) (lf 999895880608145456) (lf 140202833862863) (lf 140202833862863)) (node (lf 2089087) (lf 8191237152325639897102) (lf 2089087) (lf 2089087))) (node (node (lf 15503532199) (lf 139651400097918) (lf 15503532199) (lf 15503532199)) (node (lf 9445602264933595545776) (lf 9371954898024021098554) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 6912794663) (lf 1062927584632881160) (lf 6912794663) (lf 6912794663)) (node (lf 3244301) (lf 9445723842328297963546) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1138821) (lf 3211553) (lf 8781442902787499622436) (lf 1138821)) (node (lf 96768366002340) (lf 1144037459983581280) (lf 96768366002340) (lf 96768366002340)) (node (lf 1026937276495052932) (lf 9372062987713613070400) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7449960547) (lf 90165322481672) (lf 7449960547) (lf 7449960547))) (node (node (lf 95118293049477) (lf 3359063) (lf 15972810832) (lf 95118293049477)) (node (lf 132504104607919) (lf 9297915703657241051164) (lf 132504104607919) (lf 132504104607919)) (node (lf 5704933445) (lf 122057803939848) (lf 5704933445) (lf 5704933445)) (node (lf 140753663541424) (lf 8781289767206029213708) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 120407194820755) (lf 1116999920173121560) (lf 8707863109667572662340) (lf 120407194820755)) (node (lf 12953526425) (lf 8264952085320225423400) (lf 12953526425) (lf 12953526425)) (node (lf 16846151899) (lf 1062947928685772826) (lf 16846151899) (lf 16846151899)) (node (lf 16980599003) (lf 9445804899425009385484) (lf 16980599003) (lf 16980599003))) (node (node (lf 6509797401) (lf 878307492533633076) (lf 6509797401) (lf 6509797401)) (node (lf 9298023808194401697948) (lf 1080987067414741036) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 70925010313297) (lf 135802974240838) (lf 70925010313297) (lf 70925010313297)) (node (lf 70927023841345) (lf 90170288537626) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 872488965) (lf 3506485) (lf 8707755005684329529380) (lf 872488965)) (node (lf 97318390243469) (lf 1135043458626453624) (lf 97318390243469) (lf 97318390243469)) (node (lf 647179) (lf 1144040762612105318) (lf 647179) (lf 647179)) (node (lf 13429788191944845590572) (lf 882802288551657480) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 1441934) (lf 3539301) (lf 882802289357127728) (lf 1441934)) (node (lf 417811) (lf 1080966175619760156) (lf 417811) (lf 417811)) (node (lf 12618104419007622332438) (lf 891789696731340812) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1859763) (lf 8191093036038052151308) (lf 1859763) (lf 1859763))) (node (node (lf 237581) (lf 1008913529384468508) (lf 9445732873716808532038) (lf 237581)) (node (lf 1548349) (lf 1117002670025932840) (lf 1548349) (lf 1548349)) (node (lf 123709890977949) (lf 999897534573559844) (lf 123709890977949) (lf 123709890977949)) (node (lf 68727329366109) (lf 7305649321597894688782) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 55528894308389) (lf 1135014320964337722) (lf 55528894308389) (lf 55528894308389)) (node (lf 12953575599) (lf 900825490670485556) (lf 12953575599) (lf 12953575599)) (node (lf 8634112179769926238370) (lf 999920075568562268) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 141304224751857) (lf 140747824168986) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 1543577607) (lf 3350935) (lf 9445795905419894161444) (lf 1543577607)) (node (lf 61027123585039) (lf 6641584554839210524696) (lf 61027123585039) (lf 61027123585039)) (node (lf 5436465167) (lf 9372063005305799114848) (lf 5436465167) (lf 5436465167)) (node (lf 1135039063399366828) (lf 999906875724562440) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 10182981046451145162756) (lf 3391859) (lf 8781641067768174051376) (lf 10182981046451145162756)) (node (lf 1098981675319574692) (lf 9298167905236374257692) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 15101255833) (lf 806234502782550030) (lf 15101255833) (lf 15101255833)) (node (lf 16712114389) (lf 7231970430594467725324) (lf 16712114389) (lf 16712114389))) (node (node (lf 120958896808090) (lf 1144021518340046878) (lf 9445732885811436437596) (lf 120958896808090)) (node (lf 68723839311901) (lf 1144046258022760488) (lf 68723839311901) (lf 68723839311901)) (node (lf 52232909938719) (lf 14765416540) (lf 52232909938719) (lf 52232909938719)) (node (lf 141304224653501) (lf 792711605111881742) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 125906229436549) (lf 116561655914580) (lf 125906229436549) (lf 125906229436549)) (node (lf 8657575997) (lf 9371972909123995729972) (lf 8657575997) (lf 8657575997)) (node (lf 134706081079461) (lf 1071933684510195720) (lf 134706081079461) (lf 134706081079461)) (node (lf 3227907) (lf 8117459189826991996954) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1188972293469052934) (lf 3162443) (lf 108864805060676) (lf 1188972293469052934)) (node (lf 8781505959783715618958) (lf 9371954879332323426328) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 184724396580942) (lf 135799215603720) (lf 184724396580942) (lf 184724396580942)) (node (lf 140203773452495) (lf 1062970465587003400) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1253401) (lf 3383707) (lf 8781713131959281877052) (lf 1253401)) (node (lf 9076653869361316282518) (lf 1144024267119116318) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1117015867253227672) (lf 738675004706947098) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 2023639) (lf 8781541968785162420236) (lf 2023639) (lf 2023639))) (node (node (lf 105014032031887) (lf 878304193461829676) (lf 105014032031887) (lf 105014032031887)) (node (lf 139100906021045) (lf 1080966176693501996) (lf 139100906021045) (lf 139100906021045)) (node (lf 122610245099679) (lf 1112510066856788028) (lf 122610245099679) (lf 122610245099679)) (node (lf 115457138711704186634616894) (lf 8117459183229922230286) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 15503581351) (lf 131955624009812) (lf 15503581351) (lf 15503581351)) (node (lf 1153027620096901296) (lf 1117002671636545600) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1108016365720846534) (lf 10334978056) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3162383) (lf 96768029491236) (lf 3162383) (lf 3162383)))))) (node (node (node (node (node (lf 155653) (lf 3178773) (lf 120957285662756) (lf 155653)) (node (lf 26940786647049) (lf 1117010368419266646) (lf 26940786647049) (lf 26940786647049)) (node (lf 1728707) (lf 8412724209487914467392) (lf 1728707) (lf 1728707)) (node (lf 8121016421) (lf 84667764260872) (lf 8121016421) (lf 8121016421))) (node (node (lf 1155211) (lf 3211601) (lf 130855037943876) (lf 1155211)) (node (lf 35737416605737) (lf 7084261378811794538524) (lf 35737416605737) (lf 35737416605737)) (node (lf 6107603027) (lf 1466376) (lf 6107603027) (lf 6107603027)) (node (lf 8855513644349823500462) (lf 1153043558988234760) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 12349284502) (lf 878294296514854936) (lf 8781541999571487998020) (lf 12349284502)) (node (lf 4362543145) (lf 6641602578033813061672) (lf 4362543145) (lf 4362543145)) (node (lf 6376104027) (lf 846761396367941658) (lf 6376104027) (lf 6376104027)) (node (lf 17249018041) (lf 1071933684510752780) (lf 17249018041) (lf 17249018041))) (node (node (lf 999886538786652302) (lf 1035935128222482476) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 106115557138589) (lf 8265006130714777223212) (lf 106115557138589) (lf 106115557138589)) (node (lf 9371954918371161194654) (lf 135802840023108) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 140204578824415) (lf 990869989521752078) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 1204359) (lf 3227941) (lf 8781496945983028166692) (lf 1204359)) (node (lf 33538393350181) (lf 1135032463510175844) (lf 33538393350181) (lf 33538393350181)) (node (lf 127007083520135) (lf 1026943873765376096) (lf 127007083520135) (lf 127007083520135)) (node (lf 16040943843) (lf 1153011673150554120) (lf 16040943843) (lf 16040943843))) (node (node (lf 9961593105864873598986) (lf 3539287) (lf 140752253354076) (lf 9961593105864873598986)) (node (lf 12953460909) (lf 8264916049926136627228) (lf 12953460909) (lf 12953460909)) (node (lf 14832804051) (lf 135805658841096) (lf 14832804051) (lf 14832804051)) (node (lf 2056437) (lf 7305604284502109274124) (lf 2056437) (lf 2056437))) (node (node (lf 8043618172539877081226) (lf 878296495806578716) (lf 990900775847329862) (lf 8043618172539877081226)) (node (lf 9150449853405299277976) (lf 8264979106917989695528) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 1810525) (lf 12013830180) (lf 1810525) (lf 1810525)) (node (lf 16846250171) (lf 7305604285601620901902) (lf 16846250171) (lf 16846250171))) (node (node (lf 1297089473536049180) (lf 1035935128759353396) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 4362592315) (lf 1144046258291195948) (lf 4362592315) (lf 4362592315)) (node (lf 141302345490653) (lf 120958292295760) (lf 141302345490653) (lf 141302345490653)) (node (lf 70926889590849) (lf 8117306067439661121562) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 2483134469) (lf 3506487) (lf 1062939679261327396) (lf 2483134469)) (node (lf 103915460010125) (lf 6198808653873847435288) (lf 103915460010125) (lf 103915460010125)) (node (lf 1925327) (lf 1144052857240010876) (lf 1925327) (lf 1925327)) (node (lf 139104127639781) (lf 1062946276330831880) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 1812127763) (lf 3195245) (lf 891809488611885104) (lf 1812127763)) (node (lf 1482805) (lf 1080969474154692636) (lf 1482805) (lf 1482805)) (node (lf 14967038103) (lf 135799081926668) (lf 14967038103) (lf 14967038103)) (node (lf 8121131109) (lf 108861046964236) (lf 8121131109) (lf 8121131109))) (node (node (lf 6241624093) (lf 878294296917508126) (lf 1062970465587003472) (lf 6241624093)) (node (lf 33539064504365) (lf 9298113868637915480104) (lf 33539064504365) (lf 33539064504365)) (node (lf 139103322218653) (lf 13153894451) (lf 139103322218653) (lf 139103322218653)) (node (lf 114852675792886373586534460) (lf 9445471634152094990350) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 88255274414891845003001860) (lf 1008913531800387648) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 17114325179) (lf 1080969475765305396) (lf 17114325179) (lf 17114325179)) (node (lf 7315693637) (lf 639588113840177160) (lf 7315693637) (lf 7315693637)) (node (lf 141304224555201) (lf 7231970438291049119770) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 4764852231) (lf 3547567) (lf 120958090969136) (lf 4764852231)) (node (lf 97318524477583) (lf 7084360455804573614104) (lf 97318524477583) (lf 97318524477583)) (node (lf 6375989263) (lf 1117024664419237990) (lf 6375989263) (lf 6375989263)) (node (lf 13503516619794991923246) (lf 990900775847247880) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 2080579607) (lf 3408249) (lf 8707746011679214305340) (lf 2080579607)) (node (lf 1515671) (lf 1135039057962696732) (lf 1515671) (lf 1515671)) (node (lf 16711950549) (lf 98415820800014) (lf 16711950549) (lf 16711950549)) (node (lf 16443547861) (lf 7305793435686459179020) (lf 16443547861) (lf 16443547861))) (node (node (lf 2080595983) (lf 109964250382376) (lf 2080595983) (lf 2080595983)) (node (lf 95507501207548606221221916) (lf 7084360466799689891884) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 105785658228184424664186910) (lf 17180917811) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (node (lf 139104127525053) (lf 7305757407988951777294) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 8412526040113556504708) (lf 126457260564582) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 106115691421873) (lf 9150449853951027707962) (lf 106115691421873) (lf 106115691421873)) (node (lf 1062975421309026468) (lf 792711602964119560) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3211529) (lf 990876586591518746) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 155655) (lf 3326229) (lf 140748495257636) (lf 155655)) (node (lf 2751766537) (lf 131956428857440) (lf 2751766537) (lf 2751766537)) (node (lf 1459221259480481796) (lf 9371954901322555981888) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 197920146899044) (lf 1071941381091704840) (lf 197920146899044) (lf 197920146899044))) (node (node (lf 1206980094170578948) (lf 3342673) (lf 122059079008326) (lf 1206980094170578948)) (node (lf 1369129474381414440) (lf 6641584557038233780252) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 14295916691) (lf 103366105989128) (lf 14295916691) (lf 14295916691)) (node (lf 141303419363565) (lf 6051171644292049518604) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 85232590831888008332066826) (lf 878307490654584856) (lf 1062957271447371844) (lf 85232590831888008332066826)) (node (lf 8120639529) (lf 8264916056523206393896) (lf 8120639529) (lf 8120639529)) (node (lf 8255168603) (lf 891797393312735258) (lf 8255168603) (lf 8255168603)) (node (lf 8389615723) (lf 8781641047976964751372) (lf 8389615723) (lf 8389615723))) (node (node (lf 2080612377) (lf 1144021519279570988) (lf 2080612377) (lf 2080612377)) (node (lf 139101174472861) (lf 9371810775139363586092) (lf 139101174472861) (lf 139101174472861)) (node (lf 1843297) (lf 1112511166905303108) (lf 1843297) (lf 1843297)) (node (lf 9445881521099734106302) (lf 8191345238716696985614) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1335435) (lf 3457327) (lf 8191237164420267802660) (lf 1335435)) (node (lf 59927477755949) (lf 1135033563021803622) (lf 59927477755949) (lf 59927477755949)) (node (lf 8486466154191170060422) (lf 1144037464077221984) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 68726792478821) (lf 13288128520) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 13892837519) (lf 3277149) (lf 130857722298476) (lf 13892837519)) (node (lf 16174686377) (lf 7084360458003596869660) (lf 16174686377) (lf 16174686377)) (node (lf 16443482325) (lf 140754065293320) (lf 16443482325) (lf 16443482325)) (node (lf 2056439) (lf 8707556834106585333772) (lf 2056439) (lf 2056439))) (node (node (lf 4093878299) (lf 878304192388087836) (lf 1153030364848586822) (lf 4093878299)) (node (lf 105016045559963) (lf 1080969474959999016) (lf 105016045559963) (lf 105016045559963)) (node (lf 68725718556701) (lf 1112496871106445348) (lf 68725718556701) (lf 68725718556701)) (node (lf 70926889607277) (lf 8707556835206096961550) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 11208532131) (lf 1144021519816441908) (lf 11208532131) (lf 11208532131)) (node (lf 4228341807) (lf 9150422825756193669166) (lf 4228341807) (lf 4228341807)) (node (lf 1859683) (lf 129750358917200) (lf 1859683) (lf 1859683)) (node (lf 141304359002353) (lf 96767358402586) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 4630814725) (lf 3440955) (lf 8707854084876131860516) (lf 4630814725)) (node (lf 846773498580074636) (lf 8412417942723020161048) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1925339) (lf 9150621006130030886998) (lf 1925339) (lf 1925339)) (node (lf 132507057823917) (lf 990895278289027080) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 14161240211) (lf 3342701) (lf 8781541988576371720240) (lf 14161240211)) (node (lf 93091568025198314593337380) (lf 1026930676673052700) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9076798001593970114710) (lf 999897532962947084) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389566549) (lf 129751768203276) (lf 8389566549) (lf 8389566549))) (node (node (lf 51131384569869) (lf 878304192522305566) (lf 1071978764487606352) (lf 51131384569869)) (node (lf 68723570860077) (lf 9150593959243499175976) (lf 68723570860077) (lf 68723570860077)) (node (lf 1135030266232520860) (lf 13289021510) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 139105067180253) (lf 9530114062) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 125905692565667) (lf 131954483134528) (lf 125905692565667) (lf 125905692565667)) (node (lf 9371810785588751483038) (lf 131954818580532) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 6778560549) (lf 846753699786227720) (lf 6778560549) (lf 6778560549)) (node (lf 9482770506747171700960) (lf 882790194729222170) (lf 9482770506747171700960) (lf 9482770506747171700960)))) (node (node (node (lf 13355901063) (lf 3260741) (lf 107764756545596) (lf 13355901063)) (node (lf 131403519221903) (lf 8265006119719660945432) (lf 131403519221903) (lf 131403519221903)) (node (lf 13893165199) (lf 16576307208) (lf 13893165199) (lf 13893165199)) (node (lf 140203907735787) (lf 1153030364848504840) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10671562903) (lf 3187075) (lf 8191246184813662093372) (lf 10671562903)) (node (lf 1466519) (lf 7084324430306089467934) (lf 1466519) (lf 1466519)) (node (lf 16711852185) (lf 999897533097164814) (lf 16711852185) (lf 16711852185)) (node (lf 991351) (lf 8707745985290935238668) (lf 991351) (lf 991351))) (node (node (lf 4228112399) (lf 1026927928699289640) (lf 4228112399) (lf 4228112399)) (node (lf 95509714830349899516968988) (lf 1080962878158569516) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 140202833862875) (lf 891809487940640816) (lf 140202833862875) (lf 140202833862875)) (node (lf 9445872513899808129212) (lf 7305793436785970806798) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 6912548903) (lf 16107765955) (lf 6912548903) (lf 6912548903)) (node (lf 141300197728433) (lf 8486511182484352008250) (lf 141300197728433) (lf 141300197728433)) (node (lf 1892455) (lf 78070694395912) (lf 1892455) (lf 1892455)) (node (lf 3326217) (lf 8191345245313766752282) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 548883) (lf 3293467) (lf 8117360116132747804708) (lf 548883)) (node (lf 101716705222821) (lf 1117015865977405536) (lf 101716705222821) (lf 101716705222821)) (node (lf 954873085387358340) (lf 1135039060378615872) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1925227) (lf 846766893925957640) (lf 1925227) (lf 1925227))) (node (node (lf 10537246853) (lf 3424597) (lf 14764703824) (lf 10537246853)) (node (lf 11879702697) (lf 7822176177757792567324) (lf 11879702697) (lf 11879702697)) (node (lf 8043744303020015894674) (lf 12013142024) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 140753663541484) (lf 639588118269378572) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 102815008792731) (lf 1026927927625547800) (lf 8707854102468317904964) (lf 102815008792731)) (node (lf 12416622745) (lf 9371720700947792756776) (lf 12416622745) (lf 12416622745)) (node (lf 16846135515) (lf 990876586591281178) (lf 16846135515) (lf 16846135515)) (node (lf 8255266875) (lf 9445732841830971326476) (lf 8255266875) (lf 8255266875))) (node (node (lf 6509813785) (lf 1116999921649516590) (lf 6509813785) (lf 6509813785)) (node (lf 139100905906333) (lf 131954818514988) (lf 139100905906333) (lf 139100905906333)) (node (lf 70925010329681) (lf 1153057307447263300) (lf 70925010329681) (lf 70925010329681)) (node (lf 2105473) (lf 9445732842930482954254) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1597603) (lf 3375413) (lf 891802891542118436) (lf 1597603)) (node (lf 59926403915789) (lf 138554572824700) (lf 59926403915789) (lf 59926403915789)) (node (lf 647235) (lf 1144039663100477540) (lf 647235) (lf 647235)) (node (lf 1639378441399517284) (lf 15838576648) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 1163404) (lf 3211615) (lf 8707709976285125509168) (lf 1163404)) (node (lf 434227) (lf 9297969746852769595420) (lf 434227) (lf 434227)) (node (lf 1761367) (lf 882803942651101196) (lf 1761367) (lf 1761367)) (node (lf 2056403) (lf 7305649320498383061004) (lf 2056403) (lf 2056403))) (node (node (lf 6241361947) (lf 109964250284060) (lf 9445723866517553774662) (lf 6241361947)) (node (lf 9224227824150620029082) (lf 1026930677478359080) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12839492372788973043740) (lf 90167940087844) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 70926889492573) (lf 6493992582353198022670) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 1351717) (lf 1008913531397734458) (lf 1351717) (lf 1351717)) (node (lf 8523341871) (lf 7084387492795500675124) (lf 8523341871) (lf 8523341871)) (node (lf 15772475619) (lf 135805658841168) (lf 15772475619) (lf 15772475619)) (node (lf 141304358969537) (lf 120956614574106) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 107763146522757) (lf 3277117) (lf 8781650068370359042084) (lf 107763146522757)) (node (lf 8707709976289488437388) (lf 8264852997332330070040) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5436465223) (lf 1135039062526099552) (lf 5436465223) (lf 5436465223)) (node (lf 1080994218402152620) (lf 891820483057057800) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 5704687641) (lf 3309935) (lf 1071953475720052784) (lf 5704687641)) (node (lf 9002857885867424759972) (lf 8412724189696705167388) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14430150809) (lf 1071955127001006092) (lf 14430150809) (lf 14430150809)) (node (lf 112434676557187076642734132) (lf 7305703363693911605260) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 121508719730829) (lf 1026927928028200990) (lf 1153052355081388112) (lf 121508719730829)) (node (lf 68723839311925) (lf 1080990365681238056) (lf 68723839311925) (lf 68723839311925)) (node (lf 69825498701911) (lf 974928) (lf 69825498701911) (lf 69825498701911)) (node (lf 141304224719069) (lf 130851414065166) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 125906229469349) (lf 1135014321366990912) (lf 125906229469349) (lf 125906229469349)) (node (lf 8657575999) (lf 9150593965840568942644) (lf 8657575999) (lf 8657575999)) (node (lf 130307497681061) (lf 990868890009567240) (lf 130307497681061) (lf 130307497681061)) (node (lf 9482770504547611443392) (lf 8781532969282489057306) (lf 9482770504547611443392) (lf 9482770504547611443392)))) (node (node (node (lf 1188963496369373188) (lf 3211591) (lf 129754989428796) (lf 1188963496369373188)) (node (lf 1071961176731410598) (lf 1144024266716463128) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 184724396580942) (lf 98415686025224) (lf 184724396580942) (lf 184724396580942)) (node (lf 140203907735727) (lf 130849266335752) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 14429642899) (lf 3441021) (lf 1062952873400860732) (lf 14429642899)) (node (lf 1368215) (lf 9371783745845017919518) (lf 1368215) (lf 1368215)) (node (lf 16711753881) (lf 1112518859862933518) (lf 16711753881) (lf 16711753881)) (node (lf 2040055) (lf 8117459182130410602508) (lf 2040055) (lf 2040055))) (node (node (lf 52228882882575) (lf 1135014319756378152) (lf 52228882882575) (lf 52228882882575)) (node (lf 139101174472891) (lf 7084387488397454164012) (lf 139101174472891) (lf 139101174472891)) (node (lf 123710025097375) (lf 1112519961656279088) (lf 123710025097375) (lf 123710025097375)) (node (lf 70927023726687) (lf 8707745986390446866446) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 11745419427) (lf 1008922877850550356) (lf 11745419427) (lf 11745419427)) (node (lf 1153027620231151800) (lf 1144046259230720058) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 131407143526599) (lf 1071934784021839880) (lf 131407143526599) (lf 131407143526599)) (node (lf 3260685) (lf 8707863086577828479002) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 1204357) (lf 3244321) (lf 7231970443788607258660) (lf 1204357)) (node (lf 101166412513444) (lf 1144037463741677664) (lf 101166412513444) (lf 101166412513444)) (node (lf 1630279) (lf 9372081002112122585152) (lf 1630279) (lf 1630279)) (node (lf 8255299691) (lf 990882084149297160) (lf 8255299691) (lf 8255299691))) (node (node (lf 774704907278172292) (lf 3408215) (lf 17180917840) (lf 774704907278172292)) (node (lf 16174686383) (lf 9371702679952213475356) (lf 16174686383) (lf 16174686383)) (node (lf 64327672045637) (lf 135804584968200) (lf 64327672045637) (lf 64327672045637)) (node (lf 140753663525040) (lf 9445372553860781031436) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 6862900449933387776138) (lf 1135014318682636312) (lf 8781650085962545086532) (lf 6862900449933387776138)) (node (lf 16711688377) (lf 1080962877890134056) (lf 16711688377) (lf 16711688377)) (node (lf 14967070875) (lf 1112518860668239898) (lf 14967070875) (lf 14967070875)) (node (lf 16980598971) (lf 6051225688587089690638) (lf 16980598971) (lf 16980598971))) (node (node (lf 6510092317) (lf 109964250480692) (lf 6510092317) (lf 6510092317)) (node (lf 9298023808194401632412) (lf 9298167914032467279916) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 6510321745) (lf 1112510067527876678) (lf 6510321745) (lf 6510321745)) (node (lf 70927023808609) (lf 6493992588950267789338) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 73733) (lf 3522869) (lf 8781541981979301953572) (lf 73733)) (node (lf 130304007577765) (lf 1144050654123114616) (lf 130304007577765) (lf 130304007577765)) (node (lf 876635) (lf 136355549610104) (lf 876635) (lf 876635)) (node (lf 1639378441399468076) (lf 891809487940616200) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 1441932) (lf 3211625) (lf 8117450194722365145136) (lf 1441932)) (node (lf 1482931) (lf 9297996768450533867548) (lf 1482931) (lf 1482931)) (node (lf 14967038163) (lf 891811141905858572) (lf 14967038163) (lf 14967038163)) (node (lf 1728691) (lf 8707601870102859120652) (lf 1728691) (lf 1728691))) (node (node (lf 499741) (lf 131954482839580) (lf 8781713137456840015942) (lf 499741)) (node (lf 35738222026805) (lf 1135017068535447592) (lf 35738222026805) (lf 35738222026805)) (node (lf 139103053766869) (lf 11811577904) (lf 139103053766869) (lf 139103053766869)) (node (lf 68726792364093) (lf 738668409583337486) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 55528894341157) (lf 1144021520219095098) (lf 55528894341157) (lf 55528894341157)) (node (lf 12953575583) (lf 7822284277342989189172) (lf 12953575583) (lf 12953575583)) (node (lf 1876069) (lf 1071977664975962163) (lf 1876069) (lf 1876069)) (node (lf 141304224751841) (lf 7231916395095520575514) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 2617319431) (lf 3375425) (lf 103365904662576) (lf 2617319431)) (node (lf 11142112670088899641358) (lf 6862945483724127797272) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 6375989319) (lf 9372081019704308629600) (lf 6375989319) (lf 6375989319)) (node (lf 1957999) (lf 1062957271447273480) (lf 1957999) (lf 1957999))) (node (node (lf 10182981059645553180690) (lf 3539315) (lf 8781650074967428808752) (lf 10182981059645553180690)) (node (lf 93696104730989123072213014) (lf 9371954881531346681884) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 16711868617) (lf 9529876494) (lf 16711868617) (lf 16711868617)) (node (lf 16712114357) (lf 7305757406889440149516) (lf 16712114357) (lf 16712114357))) (node (node (lf 990895282651873420) (lf 878296496611885096) (lf 8781713149551467921500) (lf 990895282651873420)) (node (lf 33538661785629) (lf 9298275998224501112872) (lf 33538661785629) (lf 33538661785629)) (node (lf 69825364451359) (lf 14898937907) (lf 69825364451359) (lf 69825364451359)) (node (lf 141304224522429) (lf 8117360104038119899150) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 6641602578041397330052) (lf 117661167542358) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4362543153) (lf 1080990366486544436) (lf 4362543153) (lf 4362543153)) (node (lf 130307497435301) (lf 1152998479010824200) (lf 130307497435301) (lf 130307497435301)) (node (lf 3318163) (lf 8191246166121964421146) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1188972293469052932) (lf 3195211) (lf 13153992772) (lf 1188972293469052932)) (node (lf 1450033) (lf 1080989265095852056) (lf 1450033) (lf 1450033)) (node (lf 184724396580942) (lf 98416625664008) (lf 184724396580942) (lf 184724396580942)) (node (lf 140203773452463) (lf 1071977664975962120) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 204823) (lf 3408255) (lf 891820483728162884) (lf 204823)) (node (lf 1515577) (lf 1080987066475216926) (lf 1515577) (lf 1515577)) (node (lf 1117010369560772760) (lf 806234503587856410) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 2039929) (lf 9445624755439914237964) (lf 2039929) (lf 2039929))) (node (node (lf 122606218076303) (lf 878307491996762156) (lf 122606218076303) (lf 122606218076303)) (node (lf 103916399599773) (lf 9150422824656682041388) (lf 103916399599773) (lf 103916399599773)) (node (lf 140202699612319) (lf 1071960072789655603) (lf 140202699612319) (lf 140202699612319)) (node (lf 115457101795695841518534718) (lf 8191246159524894654478) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 15503515783) (lf 1117009268907638868) (lf 15503515783) (lf 15503515783)) (node (lf 565315) (lf 1135017070146060352) (lf 565315) (lf 565315)) (node (lf 1108016365720846502) (lf 792718200033984520) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3211535) (lf 103365099356196) (lf 3211535) (lf 3211535)))))) (node (node (node (node (node (lf 286725) (lf 3195157) (lf 122056797306916) (lf 286725)) (node (lf 3288670245) (lf 1026943873429831776) (lf 3288670245) (lf 3288670245)) (node (lf 1859779) (lf 1080987068756918336) (lf 1859779) (lf 1859779)) (node (lf 6913040425) (lf 990876586591076360) (lf 6913040425) (lf 6913040425))) (node (node (lf 1171595) (lf 3244369) (lf 140750642741316) (lf 1171595)) (node (lf 1369121227842879528) (lf 8264852999531353325596) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 102157552558725185994768402) (lf 974856) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 9372026984762365821102) (lf 1071986461069115400) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1269787) (lf 878296495538143256) (lf 9445624786226239815748) (lf 1269787)) (node (lf 4362543129) (lf 7084324435803647606824) (lf 4362543129) (lf 4362543129)) (node (lf 6241869907) (lf 846775146571595802) (lf 6241869907) (lf 6241869907)) (node (lf 1153058410315284664) (lf 1152998479011381260) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 999903581552459926) (lf 131954482970668) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 139101174472885) (lf 1080969475228434476) (lf 139101174472885) (lf 139101174472885)) (node (lf 9371954918371161129118) (lf 990899682174271556) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 140204578824383) (lf 999877188910710798) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 1335431) (lf 3309861) (lf 7305793448880598712356) (lf 1335431)) (node (lf 26941055082509) (lf 1144039662764933220) (lf 26941055082509) (lf 26941055082509)) (node (lf 8486466157489772093634) (lf 131956429357152) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16846282987) (lf 11811553288) (lf 16846282987) (lf 16846282987))) (node (node (lf 10671480967) (lf 3178845) (lf 129757271130206) (lf 10671480967)) (node (lf 16174686381) (lf 1080958479038251036) (lf 16174686381) (lf 16174686381)) (node (lf 14295916741) (lf 140746078707720) (lf 14295916741) (lf 14295916741)) (node (lf 2007267) (lf 693631313797922828) (lf 2007267) (lf 2007267))) (node (node (lf 1286173) (lf 810733704162213916) (lf 999907975236288582) (lf 1286173)) (node (lf 1531963) (lf 1080966176425066536) (lf 1531963) (lf 1531963)) (node (lf 68725987057749) (lf 1112485875990003748) (lf 68725987057749) (lf 68725987057749)) (node (lf 16846119099) (lf 693632413309550606) (lf 16846119099) (lf 16846119099))) (node (node (lf 1297089473536049176) (lf 131954483036212) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 4362592303) (lf 9298276000423524368428) (lf 4362592303) (lf 4362592303)) (node (lf 17248821471) (lf 135804450734160) (lf 17248821471) (lf 17248821471)) (node (lf 70926889394241) (lf 8191093043734633545754) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 4630618117) (lf 3522871) (lf 1071946878650286116) (lf 4630618117)) (node (lf 130304812884133) (lf 6641530511643681980440) (lf 130304812884133) (lf 130304812884133)) (node (lf 1695883) (lf 1080987070099095636) (lf 1695883) (lf 1695883)) (node (lf 130307900350637) (lf 1071953475719790600) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 5570256915) (lf 3244397) (lf 8117459201921619902512) (lf 5570256915)) (node (lf 4094107701) (lf 9298023790048298139676) (lf 4094107701) (lf 4094107701)) (node (lf 14430036119) (lf 990868890009886732) (lf 14430036119) (lf 14430036119)) (node (lf 8121131093) (lf 9395896332) (lf 8121131093) (lf 8121131093))) (node (node (lf 4093878285) (lf 878296495940796446) (lf 1071977664975962192) (lf 4093878285)) (node (lf 33539064504349) (lf 1080981569588084776) (lf 33539064504349) (lf 33539064504349)) (node (lf 139103053717661) (lf 13154803780) (lf 139103053717661) (lf 139103053717661)) (node (lf 141304224768237) (lf 103363622961166) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 88255274414894044026257412) (lf 1026927930309902400) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12819226783) (lf 9150449850652492824628) (lf 12819226783) (lf 12819226783)) (node (lf 7315693605) (lf 693631310173929480) (lf 7315693605) (lf 7315693605)) (node (lf 141303956250849) (lf 7305757414586021543962) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 10134610055) (lf 3178821) (lf 122057602613296) (lf 10134610055)) (node (lf 131403519221927) (lf 7084387477402337886232) (lf 131403519221927) (lf 131403519221927)) (node (lf 7449731087) (lf 1135043461646352504) (lf 7449731087) (lf 7449731087)) (node (lf 13503584176538449985582) (lf 999907975236206600) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 5838675991) (lf 3424633) (lf 8781532987974186729532) (lf 5838675991)) (node (lf 2023609) (lf 1144046257217454108) (lf 2023609) (lf 2023609)) (node (lf 15101239449) (lf 135799216144398) (lf 15101239449) (lf 15101239449)) (node (lf 16443547829) (lf 882782498147827724) (lf 16443547829) (lf 16443547829))) (node (node (lf 6375596059) (lf 954870334661230632) (lf 6375596059) (lf 6375596059)) (node (lf 95509714830349899919687708) (lf 900818893063749676) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 105785658228184424664121374) (lf 17181892736) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 9445872513900345131228) (lf 8117414147233648443406) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 8412526040113757855876) (lf 16107765771) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 141300197744817) (lf 9371810782835944980538) (lf 141300197744817) (lf 141300197744817)) (node (lf 1099004218327990436) (lf 846754799297871880) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3227913) (lf 999883785980477466) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 286727) (lf 3162395) (lf 7231916400593078714404) (lf 286727)) (node (lf 3288670217) (lf 131956428505155) (lf 3288670217) (lf 3288670217)) (node (lf 11953940565910645915652) (lf 1080989267780206656) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 197918938923048) (lf 1153006175592333320) (lf 197918938923048) (lf 197918938923048))) (node (node (lf 1206988890263601156) (lf 3342675) (lf 129755660517446) (lf 1206988890263601156)) (node (lf 97318524526761) (lf 6862945485923151052828) (lf 97318524526761) (lf 97318524526761)) (node (lf 14698602707) (lf 107764152565768) (lf 14698602707) (lf 14698602707)) (node (lf 132507192107185) (lf 78074720927756) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 85232590957989897477251082) (lf 109964250251288) (lf 1071964470836330564) (lf 85232590957989897477251082)) (node (lf 8120639513) (lf 1080958479843557416) (lf 8120639513) (lf 8120639513)) (node (lf 6376087579) (lf 1112497969947000858) (lf 6376087579) (lf 6376087579)) (node (lf 8389615675) (lf 9445723834631716569100) (lf 8389615675) (lf 8389615675))) (node (node (lf 4362330141) (lf 878307492130979886) (lf 4362330141) (lf 4362330141)) (node (lf 103915996946589) (lf 1008916279237279788) (lf 103915996946589) (lf 103915996946589)) (node (lf 53332690051153) (lf 1071964475467087940) (lf 53332690051153) (lf 53332690051153)) (node (lf 9445881521099733975230) (lf 8781641049076476379150) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1597579) (lf 3211569) (lf 8707745998485074772004) (lf 1597579)) (node (lf 59926672416781) (lf 1144040762276560998) (lf 59926672416781) (lf 59926672416781)) (node (lf 8486466157489704943750) (lf 1035953272043389028) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 59930565189677) (lf 655368) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 13892968591) (lf 3293533) (lf 140753327095916) (lf 13892968591)) (node (lf 16174817457) (lf 900818891990007836) (lf 16174817457) (lf 16174817457)) (node (lf 16443416773) (lf 12013633548) (lf 16443416773) (lf 16443416773)) (node (lf 2023651) (lf 8781343810401557757964) (lf 2023651) (lf 2023651))) (node (node (lf 6241361947) (lf 864776899690758172) (lf 8191345269503022563398) (lf 6241361947)) (node (lf 138001394393243) (lf 9150449844055423057960) (lf 138001394393243) (lf 138001394393243)) (node (lf 12839492374438441861204) (lf 891811143516471332) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 68727732019293) (lf 8781343811501069385742) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 15235063971) (lf 878307492936286266) (lf 15235063971) (lf 15235063971)) (node (lf 4228341791) (lf 1144024268192858158) (lf 4228341791) (lf 4228341791)) (node (lf 6913040483) (lf 135805524607056) (lf 6913040483) (lf 6913040483)) (node (lf 141304359002337) (lf 107762474844186) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 11074117765) (lf 3473723) (lf 8781641061171104284708) (lf 11074117765)) (node (lf 1062952877965025444) (lf 9150287705672744402968) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1794187) (lf 1144046261109768278) (lf 1794187) (lf 1794187)) (node (lf 139104396091565) (lf 999902477677985800) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 945853788618670227) (lf 3162479) (lf 990888681219424304) (lf 945853788618670227)) (node (lf 103916265447589) (lf 131954818383900) (lf 103916265447589) (lf 103916265447589)) (node (lf 15101255893) (lf 1112511163147206668) (lf 15101255893) (lf 15101255893)) (node (lf 8389566517) (lf 130851279847436) (lf 8389566517) (lf 8389566517))) (node (node (lf 103914386186381) (lf 878307491057238046) (lf 1153043558988234832) (lf 103914386186381)) (node (lf 68723570860061) (lf 9298167911833444024360) (lf 68723570860061) (lf 68723570860061)) (node (lf 1135028616763703452) (lf 16577511494) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 139105067180221) (lf 120955809267726) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 125906229436579) (lf 1116998270033264704) (lf 125906229436579) (lf 125906229436579)) (node (lf 1581121) (lf 1144024268595511348) (lf 1581121) (lf 1581121)) (node (lf 59930162274341) (lf 882782497342062600) (lf 59930162274341) (lf 59930162274341)) (node (lf 9482770506747171700928) (lf 8117450182627737239578) (lf 9482770506747171700928) (lf 9482770506747171700928)))) (node (node (node (lf 13356032135) (lf 3293509) (lf 108864268189756) (lf 13356032135)) (node (lf 131403384938639) (lf 1080969473886257176) (lf 131403384938639) (lf 131403384938639)) (node (lf 16040845519) (lf 135802974158899) (lf 16040845519) (lf 16040845519)) (node (lf 140203907735783) (lf 120952453726216) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10268893319) (lf 3219847) (lf 8707755018878469062716) (lf 10268893319)) (node (lf 1564839) (lf 9371720695450234617886) (lf 1564839) (lf 1564839)) (node (lf 16711950537) (lf 1112511163281424398) (lf 16711950537) (lf 16711950537)) (node (lf 1040503) (lf 8781532961585907662860) (lf 1040503) (lf 1040503))) (node (node (lf 6375596047) (lf 1035935127954047016) (lf 6375596047) (lf 6375596047)) (node (lf 106115557187765) (lf 9150395803058917769260) (lf 106115557187765) (lf 106115557187765)) (node (lf 123710025195679) (lf 1112497971423395888) (lf 123710025195679) (lf 123710025195679)) (node (lf 9335178535360133824700) (lf 882783597659455502) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 6912598055) (lf 136352865214584) (lf 6912598055) (lf 6912598055)) (node (lf 141300197695665) (lf 1080987068354265146) (lf 141300197695665) (lf 141300197695665)) (node (lf 6913024071) (lf 990869989521211400) (lf 6913024071) (lf 6913024071)) (node (lf 3178765) (lf 8707854079378573721626) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440927) (lf 8191147092427720228900) (lf 77978150488493595035746308)) (node (lf 828759099802173604) (lf 1135030260728823904) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1026930679425286276) (lf 1144046259633373248) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7449976939) (lf 882795691481792520) (lf 7449976939) (lf 7449976939))) (node (node (lf 11610988677) (lf 3490133) (lf 14898937936) (lf 11610988677)) (node (lf 132503030849705) (lf 8264898035527627112476) (lf 132503030849705) (lf 132503030849705)) (node (lf 1744981) (lf 16576544776) (lf 1744981) (lf 1744981)) (node (lf 132507124990128) (lf 8117206980551277395980) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 120407194837147) (lf 1035935126880305176) (lf 8781641078763290329156) (lf 120407194837147)) (node (lf 16711622837) (lf 7084360464600666636328) (lf 16711622837) (lf 16711622837)) (node (lf 14832853147) (lf 990890334647713818) (lf 14832853147) (lf 14832853147)) (node (lf 17114833147) (lf 8781713105571002810380) (lf 17114833147) (lf 17114833147))) (node (node (lf 6510092319) (lf 1135014320159031342) (lf 6510092319) (lf 6510092319)) (node (lf 7084401006900703232156) (lf 1117002670294368300) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 6510338129) (lf 108863664291910) (lf 6510338129) (lf 6510338129)) (node (lf 70927023841401) (lf 8781713106670514438158) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 7158066364012550996100) (lf 3391797) (lf 8117459195324550135844) (lf 7158066364012550996100)) (node (lf 59927477723149) (lf 139654084452478) (lf 59927477723149) (lf 59927477723149)) (node (lf 745551) (lf 131956832010342) (lf 745551) (lf 745551)) (node (lf 1639370194860933164) (lf 15972810760) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 11812323468) (lf 3318163) (lf 8781496952580097933360) (lf 11812323468)) (node (lf 483379) (lf 7084387479601361141788) (lf 483379) (lf 483379)) (node (lf 52232641470535) (lf 882782500765073420) (lf 52232641470535) (lf 52232641470535)) (node (lf 2056371) (lf 738667310071709708) (lf 2056371) (lf 2056371))) (node (node (lf 33537051025421) (lf 954870333855924252) (lf 8707863110767084290118) (lf 33537051025421)) (node (lf 1126003273486450842) (lf 1035937876733116456) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 12839492374438441811996) (lf 990882084149420068) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 70926889492541) (lf 6936714440123032567822) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 29140078370853) (lf 131954483085370) (lf 29140078370853) (lf 29140078370853)) (node (lf 8523341855) (lf 1080966177230372916) (lf 8523341855) (lf 8523341855)) (node (lf 15504007331) (lf 140749501890640) (lf 15504007331) (lf 15504007331)) (node (lf 141304358904033) (lf 122056126218266) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 1105927) (lf 3309885) (lf 9445732855025110859812) (lf 1105927)) (node (lf 1433647) (lf 1080950782188306456) (lf 1433647) (lf 1433647)) (node (lf 6376005711) (lf 1144046261780856928) (lf 6376005711) (lf 6376005711)) (node (lf 1135039063399415980) (lf 107757508788232) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 5704687645) (lf 3482023) (lf 8191345257408394657840) (lf 5704687645)) (node (lf 1098981675520925874) (lf 1080987066340999196) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 15101255881) (lf 1153019920293822476) (lf 15101255881) (lf 15101255881)) (node (lf 16980582645) (lf 792710505600253964) (lf 16980582645) (lf 16980582645))) (node (node (lf 103364630364300) (lf 131954482855966) (lf 8707863122861712195676) (lf 103364630364300)) (node (lf 35738221912093) (lf 1117024660258488360) (lf 35738221912093) (lf 35738221912093)) (node (lf 53332690001951) (lf 2023504) (lf 53332690001951) (lf 53332690001951)) (node (lf 141304224719037) (lf 7231916388498450808846) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 125905424130181) (lf 1144019867797536832) (lf 125905424130181) (lf 125905424130181)) (node (lf 4362575921) (lf 9371954894725486215220) (lf 4362575921) (lf 4362575921)) (node (lf 125909316706469) (lf 999876089398525960) (lf 125909316706469) (lf 125909316706469)) (node (lf 9482761497348356702400) (lf 9445615755937240875034) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 1188972292462395396) (lf 3227975) (lf 130854501072956) (lf 1188972292462395396)) (node (lf 1071953480082833550) (lf 1080987066072563736) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 184724396580942) (lf 135799081369608) (lf 184724396580942) (lf 184724396580942)) (node (lf 140203773485287) (lf 140746078945288) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 14429708439) (lf 3539325) (lf 8781641074365243818044) (lf 14429708439)) (node (lf 2023591) (lf 8265006123018195828766) (lf 2023591) (lf 2023591)) (node (lf 1117015867253227720) (lf 1071955127135223822) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 2089207) (lf 8191246158425383026700) (lf 2089207) (lf 2089207))) (node (node (lf 86441664369572064459407374) (lf 1144021519011135528) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 103916399665325) (lf 900822191598682156) (lf 103916399665325) (lf 103916399665325)) (node (lf 140202833862815) (lf 882808893070671932) (lf 140202833862815) (lf 140202833862815)) (node (lf 115457138711704186634747998) (lf 8781532962685419290638) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 15503515811) (lf 1026937276360065108) (lf 15503515811) (lf 15503515811)) (node (lf 1153027620231151792) (lf 1008916280579457088) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 127008828350631) (lf 1152999578522468360) (lf 127008828350631) (lf 127008828350631)) (node (lf 3293453) (lf 9445732849527552720922) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1335429) (lf 3277089) (lf 7305757420083579682852) (lf 1335429)) (node (lf 101166882300070) (lf 1035953271707844708) (lf 101166882300070) (lf 101166882300070)) (node (lf 12027664488512300269574) (lf 131955624050772) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16040960235) (lf 999889283538255880) (lf 16040960235) (lf 16040960235))) (node (node (lf 1171471) (lf 3424599) (lf 122060555403356) (lf 1171471)) (node (lf 106114751766697) (lf 6641602571436743295004) (lf 106114751766697) (lf 106114751766697)) (node (lf 6241820741) (lf 129754385448968) (lf 6241820741) (lf 6241820741)) (node (lf 1007733) (lf 84671790792716) (lf 1007733) (lf 1007733))) (node (node (lf 8043492070650799079562) (lf 1144021517937393688) (lf 9445732872617296904260) (lf 8043492070650799079562)) (node (lf 12416524441) (lf 9297969753449839362088) (lf 12416524441) (lf 12416524441)) (node (lf 14698569883) (lf 1071941381091909658) (lf 14698569883) (lf 14698569883)) (node (lf 17114816747) (lf 84671925010446) (lf 17114816747) (lf 17114816747))) (node (node (lf 6510092313) (lf 954870335466537012) (lf 6510092313) (lf 6510092313)) (node (lf 9298010295745849426076) (lf 9371954890327439704108) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 8657838173) (lf 1112511167039520838) (lf 8657838173) (lf 8657838173)) (node (lf 70927023808577) (lf 7231862351899992031258) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 2483101701) (lf 3359031) (lf 9445624768634053771300) (lf 2483101701)) (node (lf 103915728511117) (lf 1144050657881211000) (lf 103915728511117) (lf 103915728511117)) (node (lf 12175328519692063621130) (lf 138554572865660) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 132507057873125) (lf 96762392346632) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 1204243) (lf 3228009) (lf 8191237171017337569328) (lf 1204243)) (node (lf 1532083) (lf 900825489059872796) (lf 1532083) (lf 1532083)) (node (lf 14430134471) (lf 891789700019830796) (lf 14430134471) (lf 14430134471)) (node (lf 9224480056518695862450) (lf 8781388846397831544844) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 761885) (lf 1116999920441557020) (lf 9445795924111591833670) (lf 761885)) (node (lf 35738222026797) (lf 1144024267790204968) (lf 35738222026797) (lf 35738222026797)) (node (lf 139103053766813) (lf 12013928496) (lf 139103053766813) (lf 139103053766813)) (node (lf 114852675792889672658288700) (lf 8117306060842591354894) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 88253503491431971867082756) (lf 109964250579008) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 17114341567) (lf 7896071253637961613364) (lf 17114341567) (lf 17114341567)) (node (lf 6778806341) (lf 1153057309057876060) (lf 6778806341) (lf 6778806341)) (node (lf 141304224751809) (lf 7305703371390492999706) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 4764803079) (lf 3408193) (lf 107763951239216) (lf 4764803079)) (node (lf 11142328850567662002214) (lf 1080956279746527256) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 7449731143) (lf 1080990369707769956) (lf 7449731143) (lf 7449731143)) (node (lf 69826438324271) (lf 1071964470836232200) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 10182981059645284696068) (lf 3195253) (lf 8781713125362212110384) (lf 10182981059645284696068)) (node (lf 1515699) (lf 1080989265364287516) (lf 1515699) (lf 1515699)) (node (lf 14430052505) (lf 12013649934) (lf 14430052505) (lf 14430052505)) (node (lf 16980549861) (lf 8117414146134136815628) (lf 16980549861) (lf 16980549861))) (node (node (lf 990895282651873420) (lf 878300894658461736) (lf 9445795936206219739228) (lf 990895282651873420)) (node (lf 68723570810925) (lf 9372062974519473537064) (lf 68723570810925) (lf 68723570810925)) (node (lf 69825364418591) (lf 14899634270) (lf 69825364418591) (lf 69825364418591)) (node (lf 139104664527069) (lf 8707655914397899292686) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 8412526040113757855906) (lf 123158724870155) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8657575993) (lf 9298194940028278063156) (lf 8657575993) (lf 8657575993)) (node (lf 134705543946405) (lf 693632409685573640) (lf 134705543946405) (lf 134705543946405)) (node (lf 3547567) (lf 8707755000186771390490) (lf 3547567) (lf 3547567)))) (node (node (node (lf 106507) (lf 3244363) (lf 120959433146436) (lf 106507)) (node (lf 26941189365801) (lf 1080990364607496216) (lf 26941189365801) (lf 26941189365801)) (node (lf 22549364817) (lf 135800021008392) (lf 22549364817) (lf 22549364817)) (node (lf 140203773255855) (lf 1153042459476590600) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 204809) (lf 3441023) (lf 8117459212916736180292) (lf 204809)) (node (lf 4362543157) (lf 9371954882630858309662) (lf 4362543157) (lf 4362543157)) (node (lf 1117015867253129368) (lf 10335182874) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 13872528070710259515448) (lf 990868890010124300) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 122606218043535) (lf 109964250415148) (lf 122606218043535) (lf 122606218043535)) (node (lf 139100906021037) (lf 9297996777246626889772) (lf 139100906021037) (lf 139100906021037)) (node (lf 140202699579551) (lf 1112497972765573188) (lf 140202699579551) (lf 140202699579551)) (node (lf 141304358985967) (lf 8707754993589701623822) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 8486285992611741450374) (lf 1135023667417153620) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 581699) (lf 1144024269400817728) (lf 581699) (lf 581699)) (node (lf 1108012517094375590) (lf 846761396367736840) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3244303) (lf 107763145932836) (lf 3244303) (lf 3244303)))))))
set_option maxRecDepth 524288 in
private def p37752 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4ac431c92bb1cc94a76955845707ae4a7495b9298a53b4ae421c92ab253a4af431c529da262167494e52bd87ae4ada94ed29d22614aee2ce8145119246c429952b988b24aac89b909308a60f5c21c92af0f0244f431c92b7918a23bc41792a2a56b169c2c352b38a22161a958ce671cd639b4956c5110f024ab2957c511255b16942c352aba0de08b484752a9828a14ca89bc439226e18e446288ef254f2214952c5a108fd4a8e107828ca54309f405e513788b63dfc87783d908a64a840438457226e1e5413e83f70b424a744e291310a224a5a950c457226e163494e85a322614a7e0a08090a53b43bc0a584370a6622b4469929b911211fa94cc439226e43b41168638a52f161c60392958cda1a62949c03b011d4a4623f928f851a4a36419888aa5171bec37b858aa5131bec37b8580a50f0bac35d85fca50b01042e6820d118323042065283811a1fbc3f888ed11de203c3f2810d001a01da940c5a122b549fe01d8076a47f04ac93780c1247d204e46988128eaf1a44343474b8e961d5c35f527d84e61a2a8dec207237949ee16182c1006d49e68c08638a4ef1a5c1078b38906722dc41952758f021f32939c88d116211dc21b8530a477011c91d52718056007404e526f80fe010c09d808ca4db167423f526b8086024c934d1810c6d162645b88ca8833014c20c45858b12110c2c24673888a11342c1466d8ce619b422851f98dee0f148fc478f8dee1e3a933c37f0e3a1da251cc321043d284e15e831505ad0cc615f833093a701d43fdc7fb11da1f8a4e7c9cf13a628e4509526590d22212931c08f24c311dc92fc7f910b62232198c3c3066149761df83f2a4b701dc92cc8e10fcd495e47788c4a4ab0efc3dc83f8a4a7136c2c55251836e3fea195c2b702120caa927c2b7065523ee17282e1030523e647d88f8a49b47ec1f149cf93a6273a925c50f02e60432924c2f107f1491e060810ca48b48e404752438b460612434c8ef10d14906463840ca47f043491ed1850fdd48ee046840b24731fe442d8870a46f21dc47087fea46b22cc4768882907323a441c484991f62122919c2ad017148c60f985fea4570eec915522f85e20412916c0e9090612ea915c1f1052609ca8fbc6f523ed48a610c82ef07f1489e2618582a44b0c7c082522385461a72910c4a50d7d485635a876a94631bd419091f6941b0f2434249cb941a28c43d489ca947b0bbc170821e93870c641df82ab07e5235e4e188d68e0f1bd4190870693af1bd4383481785ba28f440b49c39386275a41ec3c524291f7e3ef883ca43f1bdc38b878a912723cc449521d870a486e15783f6a4330af41c383110dc60b5a8fec6f923f9485e1538250a42b022450dc2bf0e460ce24ebc9d70f52286a430c86111cf23a44735213855e0fe2908c6df0ed50b6e15e82da93871e743cf89c284ef19d413b520f8e2e1da250bc2bd06220b5a4e9c9d3142e1e944e149d38f461ea44e9520d84721a720c4c3cb030506160c282f10311482e153869ca4131fc4903c8ef1035481636f864b0bc2480e3598766a4031b8c3b548638fbe218a8ffc6f50db247f4171870691b31bd436e83170e0d1f863f088d90d4147f62d885fea3f7217c41bc8f3106d47e6391878e907f1f8441f82dca3ef1b5c38351f58d6e0bea8f9c087010a02d28f8c6e705b145ce15f9172a3df0afc37b87230d7d0b5615e82d485b30af416c51eda1821cd485e51eb875a47a63878329856e0ca28b9c72322e528e63d38a38a3cf021c8f2c0850171226e47d889a84f31c5c3c6427784ee0bbc13c51e38816478406d41ff835a07fa8f0c86d23bf234c40547718a2e047a169c2bd05a51db63b886a50ed92c865488b17068e2c828eec2bf0e3a0cda8edc6df0ede476635985e296630afc19845eb8dc21dba2f2c6f903ee16dc2fe43fb8bca1a9c2f543f787f60b841fb4b2f96622cac3ce8b2e98cf304c633879b18d1475e37285e0a3ab0c7c10f51d387de0f9c17d51d1898610a28e7d1bb0b8a2306437860f0fbb1f7446051cda37246ec463c8c710d7238443551cb85de0fca8e4c051082d471e13091c585ba470e4158a3d91d2210a215c4030855235e51e8a130f42273a416c8d71059470616180f322e908860f986008437086c1718220a37f07ec2d885fca37b0114113808f050e1fc4477882ea3770ff42e28041081946e62e28636a36f0c441fa51b58a6646ce3fa91b191a622b28d7c3fd0b9e013420651ad807e083403b51ab8c3e11428d4c04d07fa10340e391a790de209e45b8826a34b146435f51a384b2028a8d0c51d08a120960228825011f01fc047519f840a467602f807681470204051519b809a081c2e681c2a3330c6c1fc51978d4222748cac8f311b521ce4768872a327208c47787e4a3230b348c7c2dd106a23ec41f518d81fe068a8c5c065014545de1e5871722ed46263f7918791da1fea8c2c8ed101d460e40888ef0ff9460646588b70fed20960e187f311c220928bfc5c70c6d45f629386cd0e7d45ee1d282b7067e0ca28bcc483097145de37b85770f5e1e3a8bac6f903e60bea8b9c3c5067145c61e28723066945be23980b0a2db072c0eb803698cb07ec3014b5798ca181c5ab516b83e617f28b4c4cd01e214028b3c09902c10956150809904a9313637886f318992eb61d283a71759459617f833d07c5) (ReplayFast.packedGroup 6 0x109e2018426a2df021c8b740b1810e02c23c5c6f70f150ce615f8338866f0afc19b47938dee1e4a3c6c6f70f19047e044811e892b101424a409d810a027220ac40108291e4637b8790819f0b0c06742d7857a0b5a2ffc6f90bfd319637c8c648c071be430145fb8df217ea8b5c6f922d517f637c85fc8c031be4300442d880610b2214c403085116ee20385ba88271004209441b8802106a20bc401082d06ce16081b2899b1bec266528788024c22358c6b1250d4c363dd8a30989b1bb462651c988024722985c8690fc94c2602984b10bbe106a983c46b08a14b5628a92d4a44f11a4913530584ca07fa46ac8b711a94c0e20084ab0835199e3ba8666a60311cc97fc26d0d094be603f92f8a5fb0b7442188e91056097a463c8c70c6d4be601d92f8a5f701d43f6c85b0fd94be623c88850fe2023297bc2351ff94bd636f8768a5e7100425580530829465639e853283cf017c93f41df85ba1a848ca8840803f079c00f81dea5d705e417d52d58a261afa964c033019a4b4a963d2c708ba117c8a6485582822152423c2dd10ca211a408c8ef1021207e979881ea40f0c641f848a9a40e22a2456d2f311593a869648ea1025e3b7a964c12b02863f22957c20f00f94a8e3f287f191de1fc294bc1d304354a562028450a50710040298416a1d3438c39a90e8a2e30afc8b85241938a27643ce89d091a722b4469886ca3c71c843c74b6180764a0a5aecb5d169e1e745b051c38f0609c43435141863649040824335857e0f0c19a4f8b877a0fc4172818699cf050409681451d5133962cf853291b70afc19a48cb85c609d2407c80f01b623b440248c587ae0a22461c4890d7d202e107919c80f7202c22a807b20e110d646d86a080f7202c461843500f6202a3f3c12d028a3f9203dc22d08aa10e446284550e7a39bc02f83d7045a083c146883111c21f9c07f807a918b18e446288ef105e0f5c9518e2e9193009c0f044359016117422a90970b4610d242ac12d1d4d10d6405843510aa11542308f4c90ab117422a909710aa230e22a909890ab1444950827d07ee114c21c822d07ae215431c88c3118a23b4477880f103620bc464816302fa115496448c984fa4bac2c38085016200a494b92951195215622a8737213910d64058455086a426221dc2dd2386098a21ac80b08be118422e845508a610e411691410c72230c46488ed11a6203c42a843b010a10d46738ce51f0e3e2c28892ad07ae058c09e924706d23c9c19381510246153401980cd0eaa4b4a21ad1e3087208b431c88c511de206c46188ed101e117c22a8453086a4abc956816302fa4b2609e83d70342491c07f8e04a55f0f5c2298e75255e058c0be8fe9025a4b52957d2af0f5a1ec460388cb95f22e1c0c88099158910ee405822d0872450431c88cb116e1fdc22a843b1d8d4506405845f08c2117422a84530e564a849648f871f1614448a052c9a5421cac405843523c7115422e9096886b117c22a827d08a61444964854d0a92049c0a88fe90182125c22f84551cea10d4255910e886b012c21a80ff23c54b26964817d25594bce46987e89017202c83752f18a624bbe89b8884a5db23144778884a5d7095c14452e9892e153a964c087255a060496452e781b64b963f2880791de201a971c8e10fce01f603e800100f5490617883f0a37346e42e29240a5b7100496d8548a5c312c425492b0a5bf0f2c3c752dd8fea4aec0d452db896212a496952d98fa61f3418e83f0a5af0384404c8e11011299e532834914cd227e474889e86670afc199480b9016422296ac0ff248e4b360d090eb901e23b440c480ba1d6202c847873d21154ad63c092b49017202c96652d18b521532965c1a925572234410c85b1041202e950845908b643ac39584530a22202c7bf8f810e6e3e0c2d29141a55a1e042a685490b02054407b8183077a4b2a405c459254243ac395880b02c606040be9141010a09f422992ab25923f8c1eb812d25a14b4e9588450a5a3491c40788ed1032068407f8e6ca59314442d287810a92160437d848909a612b43e883f105be4ac422884070d7e2cc439452b18c4e189435f52ab9fc20f5c0969247101e23b440c81a101fe39aa405d0eb0e564a84955880b22831cdc847480b88a64b24229845908ae4ac42888085228216941eb854d0a92049c0a884971fc203fc060803d01b6202440588e111a620c43f4828904ae02c402b8074a59f0f5c0d252cd88ae4232965c4d30fa14b269569092a58f44e48958463224d44e622c845722714b1607f803d2587030406c52c18066114295fc7890b0d4af63c08686a56f1c74199529f88a24a7620386be90a723bc42950f38b2214ca875d0eb21111fe642d87f8a1d743ac22d8f4aa1db12ac2a5443b88764a7a875d0eb02c64aac22b90f321da43bc0be8fc7087218e446188ed101e4a660949247887610dc92350f388ae43cc73390f308ae4a641eb92ab256d43ce879929ca577234c40f529da55643ac0b1817d1c0604b421c929d0c72423a94ec43b086e230c476880f248d44de47788a8a1e743ac0be92ab02c610ec21c8437257a18e47ef83d7025a4a8c41788ef1022491a875c459255644dc22b845308724a7487690f321de43c431c92ad119243ac46988ad086e167409f8532a573083c03b529d88b24aac89b845708a610e421b929d1cd2)) (q (ReplayFast.packedGroup 6 0x187c34354298dce50a28c9c20d232550fe206886f10e2209c3f6943d8386003c03b543b8e3a236a8c9c03f0b8e4edc8c981c2a38f0eb48e354398fda01daa1bc5b10d7d50d61028a58a867146c28c940ca863019423080a090f721dc43d542f90d246eaa16c4c7085150ae2c68500a4eb1a4493a542983b20b52969c46b25a54eee09193bb023d509e24f936711a64d0aa12c5110986508422894238b6a10baa10c4c30bfa10baa0fc87d114d5076436887123be1fb4a0cd41901b5506e2a6854b0dc21c6435f5419801a01d2a0bc5110986168c21786770b01505606093dea8271c8c1e2878ca823016402593af26164d9e0259366a81f207c0d153d182de164c9e848178a42147ca064177902e05daa06c5d30bb21afaa05c05f007a4ebca04c7e310e64ab2a03c8031161491e01e8059275e1f943f18811230e491aa02c165247d500e2558431082950060fb85b703654ffe2d18548a7fb1d7c256854ea7f71fc4937529f8a22168c2a5854d095a12943a6939d253d4fe636f85e2a73f4e7c04953f7901a22c29fac9650c1627ba9f9c26f04e20bea9f8c17f03020bea9a1c59326854fbe22881230e4a0cca9f6c7e50fe2492a265c4cb09294fae3f99259276d4fa611e80bc839f073c01b53e782ce143c89c53e581fe492c3f993e3a4b24f86106807ca7bf059c287810ca7bb16a42a4537782764ddc9d753db80ce01a417d53d982f64baa9ebc23d003d141e9ce84508973211c45284b9117e141c29853d5a1d6068a991c50902ca4c8c08653d3a56246829d5c40327554f469e393cf83464f3695d8800a79701bc17d53c788ca4f1a923c165248e02829e4c0c101b54f1e0b780a0a78b0f0c19953c3897a12529e0c06508c2059409593bf8142462404653bd8c3e468604491a0a7770f0c45953b98bba4d3a9dbc20d23394ed602c8074a767011c2e293b1a73e02329d7c0ff00e94eb6124804f01394eae30f9306a75348e424353a7844e023a9d2c46502e602929d1c047044e17349d0c08f273f48e4206539d8c464e6e31086bea7331b9c16d539783ba07842ed82d6a72b108412b85ed0d094e4e3ee8612a7234b5435f862308a14e3e42288b4a71b1004228538b8caa19643ac869aa71312fc24a537188ca4dc29c3c03103c14a0e2ee9282a46f108491b918aa70b089c1029383a5264a8c93f5381801e20929bfc03b041a4cf4985927ea6fb1914228537b8a3e1afa9bcc653252b1d7c3a692d5252a1afa990c16302624c8297dd2fb10f14dde951808ca69f187c11e934ea6eb052424f9164a6e7496403a537182e60282981c0530bba4c0a9b7c417082a11442e985d90916146c35f536d893e036a9b5c7530d7d4da63ac8652a6cf127c20553658e56194a9b1c7ef01254d8602985dd08354d7e9a38412a6bb1f5c3ea87170f254d6e1e287230f254d662d885fca6af1eac3b552ad88be4ab29aac4450ca94d4e3958534a6a3187c9a7c68f0ca9468e23391a2887f204c21f534d8b7a19529a5c20f00ee4c2c20553498c4618849a3c4a7095e1afa9a2c50902214d0e2828530a6831fe4046533f8fde023299ec5cd08194cee0dc840ca673176432c86e108354cde43a87f101194cd6349865926671b843b553318cb2151c20d532f891a033a996c43123914cae3c08580a6530304993c13502194c968c380a0a647204c40080a0a6430304086531f80a24c0a98ec6e509654c6e39a863ca633171c30751a188de468298bc6e50bc54c5602481c901c216f4989c49708354c462618426a61f4c2c20651a380b2468a42fc84b10bd2406236806b04ae02c2428c85112014c260a48090a5f310f429944b78bae177c35f4487893e103a061c499096e030c24352c78db216c42f152bfa30a1424086801510854ade28480c102214ab62f88420a4d71a844288328a49700ec046523f80b2028291dc46b085148b602c80a2a3a311b403580b0a3871c8c1e28332a2f305cc46e9169801a0282460c3fd1181459603f923aa273020c91f48f380fe49aa478c6fb22d123be22a92f891db115423c48e988e6470a470c46f257d237e379922c91bb020c92548cf88d24742205c3fd0815103e1fe840e881b0ff420644b98de612e245fc6f322f11bfe37686fe89771bcc25d477b8dde1dea3bbc6ef0eed1df6377877c8ef31bbc3bc410b8106042a088c0830221043e041810e88430ffc21048b98c0a30f2086c0830219029604080a4859b0ad416640a18102028220fc3ff083d22de1d29164811b01fc046409180fe0242049c07f012522ce15f92b6912b4b1c22a913890cb11bc956485190ca2142420c8e91081216e474889490b3216c42c480d90b62032401c85b10051b5647786d4908b23bc422482391de208a451c8b91145225e45c8896886b23cc21a488f91e623c2425c8f31095215e45b8856802f238400b488191c222fa43bc8e110ed210e47688428fb323b43ec487f91da233a43ec8ed11651b5646f86d48d4323743504487911e121a21fc881087d21ee43f843e908b21f421f484390f610fa16ec84505b9210642182dc8fb7210416e40178fb6005a3ecc7d9002d462e2308081231548c637c923084f31bdc13c4419880210624e1c7b913851dc60448770a37f1be48df42218df20882090c08902410476044811c82470224091412581120492217c403085d) (q (ReplayFast.packedGroup 6 0x16422d947ba8f601d2aafc8f109ed556e02e883eaa8b17349d85307877a555a811c88908ed2ef61de818705ca0fd2532d54514ca034c5de47fb8dc21b8c811953d0ebe1b7c3aa87630dae1fea87cd26101192ef60688bbc94cb299452450b588064c1a3fdc5450e561fec551841b0072014485a8ee1827604f477050b5a16a16345608852a16b43d4739904501fe291e1658a469583221444687f1104202347708dd907b6293e07f81a890a7163423f47fb8ff6214a526c2ad0d39214e2c68853149a293c5608e510b4641c487c845708ee221c92c860b00f92b0652683db14920fdc154860b1489214e2c680ff1ca239741ed85a31ce63a0422b8477110a42d442982232a9e2b041b650b5910a22343f8881110425324a0a81a51bb2382c0b18a6b813a00743b847fbaaaa163409d813d1dc2394407f90710ff629941fb80b31ed2016422d947b2a491fee1f0818f216a02cc7b4805908b648fc3fd952494cb299406b8a6aaaab04f487250238a8a54f43af86e10dbe1d543b186d72aaa408c87283db09e2556c09e8abeaab70fdc15482af29e5408e278902283bf16bc0ef50ef82565322811c6d70ec61b7c3af86e32a7a03ec2c685a309b643bc1ed90711ca243e48118457040211dc9b9d46300f943be07d90ef21ea39cc020955b2ab24dcc40e555d80d65572aadc05700b2017c7c4955d225143be07d955b1ca243e422b8477110e4964a92805700b2017c7b490ef2abb11b4214555b81f611fc44688212ab304f40d4502387c20f6c72890b529e60104153847f003e2214443902310d24964206807d037606e45b3555786360fd2aaac4f10825554e0f1824ea5834b0409155518862104a917c31b245e0fd2aa7c2a507ed4f1609193c5023d55363f9886b2a97013499e55498062078aaa3c46129b555165248aad15830354560554388b611daaa0d27f0462003c0df553f82e648faa9ec75f0eaa42baa9dc147011954e61188092aa6f1d943b185e0aa6b1b1c37f55338a821b843b355318aee54be1e587909e8754bc79c85c51e8554be2e685c71ee954b60aa809caa5712dc551c05308352a861ab835d06962ed254fcaa12a522a7c19e8aa2aa532a841a0834716c92dfe11b8b7e96eb08f4a574b6380b251d403b4aa195422d8c1a98b7496ff08c48044b71aa522e2c5b8833d16fd54a6a948b7506922d92a94c34306aa2d8aa93c041261e5492077c0ef01d600daa92c04100e9548e023808eaa43116c05149d388b601644e980a2aa3f010401f8d2aaa3b081c5a95179a30a461c2329178aa37204c44455198b8a1032a8bc68d295d4ec602393b0aa2b03d401b55138bea10ba942c3fd2509544622684432a1f1be437b868aaa1b1ba416c40a588b6029259ac5c71669542e22d8478aa13499423c550788f2012ca66550595622ae41a48adaaa07083c1038e20aa031134346865295c3182457054ff808e491420554fd889a110ca7dc6f90dee1a02a7cc05900ed53de036842aa9eb0164a58534b80824d2aa28c83328a14e969d288dda3062372a79cb391862182c61e54f18c2e1164421532580b24c943f747578f021d5aa77c163096a15a2a76c1630b0553ae09c8509021946ce0a494d1236614c2a74d467110a21a49b354e78a0a115c42244d389a610a2a72c7f30fe221ac442840b08ee125c2c68550a9c7019421052478252491a19ac71d06695386023947ca9bf46c429b54dd8eea159a93cd2790125536e032841ea9b34adc07083490a694ca62849328a9af234c29a54d58816534e4698530a9a3010ca3e54cf80be107aa66d2650815532e09c94c9808e0232a63c019004a145c0a881230ee202742a683c306fe22caa62c8d903b9530e33894c183f617f2a5fc1f1043152f628e812083eb00dc93d81f505f552ee38c871b08a152e61da8778a96f006401381e481fb05ac07e81a2a30301142e39180a96b0e141fa4c398f5a0f2433a8278986719bc3c84c2f8cda1e3259dc39314250cd608a8334966f30bc59d8b370c0a2cd2617cc330c1618246174c339872181c61954b388ae11d491a8560a39b46ec8e6886b0872221c23c54b188b611e440180a2a95f187c32b54ad8e2e1e3a879c50521e552ae28894a988de1142a53c045046a023aa52c68f08e61a12a51c4390c6d528622c847890f70ffc43d549f80be5276956945711d9526e11d809ca9330f2c3c954978b525172a39c7f10b4251caa4ac72b0a91524e30a872b0cad5246222948f8ce616041e5878ca91b1444a29548b889a1952a44c5170a95521e2d29476a90b00f49d75483894a12b49ce5481a8fe497ca33547f807651f60a1808ca8f7518c23b54798a2e048aa3bc46f265551d699287e2a737196c32a87192735005e00b87f2a8e7221423b54718c46188425884a90d7d51be2ce946d82ca51ae22d946908ed200e401888ca8d3220c8c3923ea8cf167423b487ba55a185c43d5465807e4edc47694638fda2232a30c7810b095116a228420a8bf017c9bbc03b26ed51763ac8548a7af17749eb545b9c5241bca249070a8b322cc092545790ee221aa2ad25f0119514e2388582a8a3222c23c51818c6e4604047544f91da513692f808ea89714244225449807a017c476888724b24ebaa23c043011d5116303919ca5a7100c96951a7a34e10328dcc3fd2371510e28e818aa883) (ReplayFast.packedGroup 6 0x5342b16c59b08f558ae15c82b5008a071a96bd2d70fe545961fe9164ac53202440e56278b3a14c2b12c0510139588e15d82b52c4303fc06c561f85720ad402281be86cb0adc15a814106c9587628a940c86cb0f5c1b2552580be5492b0dc45527d558663b29617030e4ffe28893feac2f145c0a9854ea84f04fca13561591621fe4a685613a8ce497c98453b382764ecaa8dd5ef2a365052b08c46908a1583e29c8450abdf115caf7560d80b24f1ab05c5050a655826228929d880a4a72b03c20f1d4246eab02c059290950560949414ac07100c23685110b46130c22886730b021524a0b818104f149ce1248658901b1674020849f01fe04fc93987ed101a5062b00c0ff279304a49e455ff80be5212afed13724ae14c421e863680e701cc0e1c00f038557ee03588ceabf30ffc282845d108557de2bb878ea04714c422b91b1204557d607f8a44abe7083401f958aa8d3116ca349466abe321c43f692aeabdf165c23b55ed80a212ac20a543988b6519a535c15114d53a86a1c887090a3185c31b468988d211bc2fd468387621c4c19488510ef119fe34484450d0519e633c867f08a11cfe387873e99cf339c75055eb8aae3942af4c6e91425579e1af81bd059957963898328abc71fdc04755e18d920b32aefc3112bbb1b8c16a55db846a400a607c6c9181d57662a2876cab730224adc55d787921e42aeac79b2ba71c2c3bd55d187820ce2992c45b264a492a3a5c74b0fa1573e2de8497081d57363ae854cab974fec44253ed807601649f6807696eb1a3c5ba55c986261b9c0ea82d8ab8f16f49d8406180c2018c42055c5877a0fd2ae1c31705ad570618b86dd05a94e562309394ab7f091c32c55bd8f1e1a02addc6930eb6195aadcc3c1166156de3b28656a4bb0c743da925cab6b1b6438355b387120fdaad8c1552b4156be0a8809cab5b01149d3558788b601641079586ab571d8c35f555b80b6556aad4c06b006d569e2fc82faab4b0894ab7553f88ca54faad0c04f2b41568e225868aab43091404e559f827e4632aced46308fd562602f9588ab370bd410b5589ab1223b2accc31505a519a6035888b0cd2235421e8662a62311a498855978986559aacac06525594bbe9778532ab27153c271854cab2301840b480a0a8eb1b745094075a8ea01d2ac7c32323ed2fee3d08bfa919300644644027804e179421553b7807e4edaac6c5b10bf54b9603c92e501b1562e22d805908f25626a318076ab0f11e4a31927ea813017ca04919cab0b1fc4a685583828a4b3aac0c5db0baa1afa308c6fd11b2184430682010b7a007a930d26129a119a6236888b1106235443e85670ac2058c25a80b1085e095c2f68668aaff163c22b847aaafb116422b911caaf705bc5b1557988e601ac2fa842aa88b01044428883110e21a44399259288a1032960c45908f50cbe0448521065e4b02a6dc46129b555de2ed85d525a955d630f94ab23c61142ab9d5092a314e56032918710e64e54051557183c2007c0d782d10d7d55be1eb828ca64f1424993556d828a164c2829194aad70504049463f8c7e191c5875555a5da18daaa0c041081554ee023840aa9b721cc8c3806529b6028425a94eca8e71134320854ea7d7017c21053cb8e5618d29a0c40b11a614ba94dc143220714cc9a088b0a1eb033424a48cf880610c446750e5a47a02327bac06b1ed3100c4674eed8eb6196a770c511292d394607488be8eef1c2c3bb4c0f86061bfa560c06d27952a8e021808d24be23b240fc15129111fee18f92250b070bd410f441f8ff654f43af86e10dbe1d8c36b85831582303c40f8aa32ac6104c01e843128b639440a3808d0fee1fcc20f882724b240ec10682cb2a81394675e8ef908aa4edc92c888708fb168423e481f807a43947288eed016655547ba80ff0b420f6c02c81a9103e4eba728d1f321ca00f40a3808d0fe2221420f9103080611e4229845708b6116488d8f7522421444035941708a1107e3f992590fde21cc22a805f083e01d425a80fb09f5303e560910d007a2a8cab1841321ea411478184310462051c89493eb01252b067398e511cba106cab18413086200e46ec8e69028e023422a94728b071feca9e875f0dc21d8c36b85831ce63944560843708ae116c22c84551d0237cc7438e69016609b40358dd922de058c0be91391c152b0602594732a7637640598df30b420f6c09e84771106223443988210352069407d816f09f63a0425a84c329b639a22c1cee115821feca9e875f07b604f407f956d035206842cc8163181e160c02c805f22963da4a468f888b07114c9bb956b08c2452c7b485110b05303e36b86e10ebe1fec5608ee1027a03fca9e83db2ada06a437186df0eaa1d8c94d84fb245e303aab6c04b103620743f892592a76521402c956a981f0f6c2cc84f72ada13ec09e8409158a14fc6098c0f229655bc3058b2caadf0c7c219810508d203b42c1556d854e0ab400f904505962f045b281b9162d4a6e07f813d07b6012c94d956b2a764ddc3fa805f257606a42cc8f68aad73c0c0598f88a53712d40258059275e1f8c8c38873278e107c7b4d1290986452a770cac12a7a0f6c09e80ff0b4206a495d929a958354f43af876321ea012c07f85a12ac23da40598ee1158211faab4c5a10b32452aab3c51108d21602ab2c13722f1558e028841aaac3)))) (q (q (ReplayFast.packedGroup 6 0x357469e821d0446011c0478d5907fa01fc15c82bb0fde1f6402b87f1110a35b46818d509adb11c40be8291016135a6290937a9abb33fca658d589a0755fc6ae401785760adc0238d69028202343f787f1230a221400b8d03022210dc23c4017808e02343f888852bde35cc03f83fd002e015c04385171afa125ca4b9603154635b210ec21d1b7b022c05e4db1881636a6932847e9afb04ec96b4d65889a19626b1d4e11a971fc4690c88524d93376442957e843b352c10e8cdc9a33008401a81dc82170aec15b804702564394085421d843a1a3c6b14d15859e007a688c4450cb134162d08cfbab9611fa16ac6e705a931b635286b30bcd0d9e0798494843b33ec10e85bd008e590210ec21d18da33ec1fe807f2916196c6e187590caa11141b380b1004a015c00b8127028204ac682421d99f6011cb1e8d11043a0adc32d801f07260dec09d8aba9a2331b467d821d07fa01fc14a95a71a2216f48e88201010e0acc02380b11b5211042228d1522da195c066874f1aca5602688c3fd00fe04ec00b805726aa02c2636ccfb043a011c6888db118da34642de93b1028235f4b1d90709a33196c00f87592c9d31b667d80ab014e36a4056821d008e08541098d190b7a34540bd817918d9346610080470caa18848b58cff056605ec0bc8d791a320bea688cd111a3f16f46384c73894a153a638c13b276131b615993591af20bec2178c6d18e631c4a4f8c6e9a3310bc6b24d15ac8a347a688c0ab043a196c6de865b0eb61d940558cfb014e36a4056821d042a084c68a83cb1a213456100865b0eca0acc68a8d790caa10bc31085fc9a2305ec0c08d1f1a22348468c85ab0b421dd462b4d798df603dc17d4d1582c60acc0238d151aca4baa67dc21d04da187ca528cfb22de474403491fd269d33ee30f847304da1a1ca7d821d010e0acc67d91c1056259242de85db0baa4ec46bc814125aa4eaca2d56498cb6007c3d8964ea383187c239826d0d0e0f2c05394a5010e0acc15b82b5042a45d48e0817916624d3c0ea899922d933ee30f847304da1a1c1e594fb294a0874adb964905620fa467d965116e9592630f95b708e609b434383cb014e058ca7d94a5043a021c159821522ea470467d81792ca2345432d840322d908766b1964907fa01fc30f94a5043a59548b7802500ae01a4035801723fa049c09581412916341608f8d04acab087430f84732c921a1ca5282b7056a10241e586550b62179c35286e706662eda10ed64907fa01fc10e916f2b4f015c09d8016843b187cadb84732c921a1ca7d94a50796087415883e919f65944a574cfb82c60acc0be817f2b4e345210ec61f08e6592434383cb294a0aa40f9821d05ca0c4c67d81872ca2594e1cc8115074159463ad94ac99f7187c0be8cfaac9309b46b1cd63008e04ec04687f1110a59226b2cc6d18e2562463743678e560adc15a804704d222ccb28808d0fee215c6a08d6507b60d9ab28c127025605040908d04ac9f02ac15891a7862257126e1cd511b86358a6d8c16305760adc0238d511af202343f787f1230a22140858db11b87116464194811ab136f600f8387056136c66d88dbd1a3e05f4abf8dc29a2b0aec15b80472c9e02343f787f1230a22140858d151a22588c6864da985760adc023812b011a1fbc3f89185110a042c9ef8163016211c46e194a11b5133ee10086550b7a33ea6bcc141028635e267dd1a719f604ac9d851a7808e469ab27c143025634528d3c2b9056a469c0e2466788c6199ab26c6df0bcd592e2069647a4ca55fab1ec5bd2c8155ee6a58cdca64704bc99152bf81064afaa94c4652af52a865509528ac471154a335181846a4602a10c4692841505e234941681870ffc06155e7807a588aaf0c6cb2bcd55ae01d956aa5ef08dc97b54b5862252d2a52c26d29494dd61fe9374890f012c243430386065782aeac3ab2ba9538e23094e2aa2711aca8953c38a324f0a95bc135256d231e463840cac6311c40c083c90161577e1c395deaa1b014420a52e9862a543259dc6e31675466e22286569a97352c023964725d2088c123808f0fee209c15c8d3d2336348a974d2e90b7a011cb1e8d50a5d3352cb1887650cb2187c6b1844d1a964ba4b185647ac62591c30f8d63089a352c974c7651aa2528444287f110d25324a9d812725d1591e6a587650482011c32c86570b7a1a3cb20cd632c763542b1ec45b2c654e9e2e68047274d58ceb2184789a97352c1b2cd41008e0d926a5cd4b1a79578e16b801e86cb08ac04787f710ae0d926a5c0471a96088c11e95e31a82209cb198d22a47b145c85a4d4bac62350491e82b32c8258f46a596471ac6187c347846b16ea4d44a7d875f0baa4b549d5808919fd591eb239649a9423542b23c8850fe20504a645645ac763442b21d265081958f66a0963d1a4559066a083fd010201940a38016ac7b173402382312c7a023a91ec2bb056e04ac0b294c9247a042ab18d6311ab14b5e02382bb056a4b5ca64563f8eca585a9d3d3a7044e58f63fb88272c5558ee2069639a4ca5282b1bc5050ac558d643e8566a46b48d42b354dd8b2253721b2c22b06c958ce02382b9056a173411881c6ac6335440a194c90fe258c2a65c139299648f49a25631910a50e29a2c2bb056e4d1200bc2bb0572011c00b94c8941b2834340562f8b6245aa9d4c0472752) (q (ReplayFast.packedGroup 6 0x43ec8665509aa1246ba690d42f1a415a261b296892c06115c8335603ac065a5c834569984ae19fab44d60320d20d94b44806b010e505ca17888524da4192b44d60320d20d94b449697808255cab01c3651c4d537e9b3849f027e537c43655f18e4a0cda8e7c1670a1e159a834c36520d141662fc842e918f115cab94365ad320d9482c95f1118e580c035846d2d2e57bc93691cf2095580eb4c836520b257c4463960311da49b481b5603ad320d9482c96972be357c4af7960324da455ab01d5f12c0601ac236969d098610bc2f69284ad3b49b48265603a4da23b489855f1910a21a4aa59008a0b35a64a469058a39f083c8e785ed2d41523607f95f1237543ee288846d00d6100c04384c30b46580ca129567291a152417a82e30f5604146b9505986ca5a64b5490fb2bde528407f806b010e083c82c915d00f943ee80480ff21f64576b4e87e4a0b34164a0b9052a1f7549403e820520750d96b4c90fb06ca4574b4b94a124da428ab59c22d2add473622c9686a2bb0d9487d9699239a5284ad8915d20ed5ab60d785baa39b43ecb4b969886cb43ecb4c91cd08e60104b4b847f24da0d94b5684c300d61714107842f0bda2302b56d13d21155116020941d2a814736ad880872d2e57bc23c807b00d6505c839915d845a473289ec455288943eeb4c96ad21f65aa4a50926d22b943eead896992d665284af790fb22c20f5c238808711da44f4201806b284a130c34b82e305de10bc10783f103e62cb2b59d6a92d315abe07f807cad5b5a64b5696aead6312f4a3b56afad5249b485056adad325aa4af795b1010e11e403d806b214e505e2019416ad5704b40d456a9910e4964b4fc0ff255d5a66b4c969f118e3842b53c5a917355a7eb4f8e871c425a9693294a0ad3f11ccb4f95ef1d02388402695032d0617344608e690bda5a8e03596a1898610bab4fd2651c415a76434954aad3338d4b4e9699294211e493684391cfa56c4729822d009646e2b4cc8852d3221a4b4f569980962214434840b092e204492b96a1045a5a8c31c872b0e6e5a649ee8e38ad47185c71b56a1ab6238a2b4ec0872d3a57bc23c926d08aa38b47198e31080601aca0b569d9c6a2214434968708aa115c7168e332d3a5a7e9b38e30ad3b01ac2018087282d5a6e3c28728ad33144428b94d2a82f505ca55569580821154ab9532ba6563b346e580411d9e1164ab9544580be5112995c65d1d9a372cb4a96972bde11fc936858d0b423b2c261932aad2f50bc4425695808255cc22a8ec4a88b511447656938fc2238ab48c38f03c55a3e2c4863cad1b0af416081e2ad17167486b568988aa4182169c1d106260e3c1695687809655cab42c479251a0a1ab41c8ed24cb4994aa556818ee61f3ab3fc0ed05f5231611688c4acfb17c461b567982ce59e2995cec91da23b2c76784710a224caa463c5c5009a08a4ab98439118d24060b18900acf700c40ee5679825a4b3ab3bc1812ceb09c48e853a788da4e9a9b6c12f008203fc060936c919b1424b3948a9835222a429b485990b22332039d25900e559ce0978530ace300940a880a70ee15966b2c85a90e921d54910881eacdf09c40c0916eacdb0f842cc81a483ff4f6405581feacd7020c284946729e2220ab34c5a30a2205542a552bfa8ce4afc441566781920492b32c1510a2e153ab31c617087d203e07f941502520304407443f8106143c21f9414acc3212c3ed565f827e127c9a1565d82a2596e28b8120acb30544b2bc5a92c81348e0418d22acab054c090564f82a61542b24c16323a159161f0828caaab5554af74763ac82152c3b192d4ac8315342a884ad25a958f60a081a4ac570f6c0d255a78886564a0e7c1db039d4e1e00e9386aaf70af416081e4a9a738cca0a8dfaa997087409180cd273952961189002a8e705f48b78025024951362268656a74f1be437d806b085d4dee32d94730cb14bae24f94d326cd48e60499239081545ae8b5900aa5af14242828e08a55b116422b9158a503163c2cd8e84a383165484f516b846241da7bac2410eca196a6e1c0471afb513423c4d738aee15fc27d4d6d848256da6aece791eea39926acc14326853546329844d0a913506349847104da187c95e4d3dac8657ba69bce05282a39c2691c50f10853456156801e9a0703fca42800d01b133fe02f92ac98df085468a4bb588b2115489948538a1214147f3410f8a1e059c087436b8a6610dc23b43658b3a165c84f42b3857a0afc1cf421d85860afc091410b8b2e4a0200bd57b02160d9400b41118b2a11da00bc21d0446011c04787f710ae042c15b82b51a82354400b872b02820daa00bcd03043a350415985170a0611341118047011e1fdc4138bb51a4658ac15d87ef29fe125c2de87f1110a461415b847f0ca616342a8801708f2049c347845902223ee2159c21d0446011c04787f7056a53fc24b87f1110a215c6818087056e214c395874d0ebe19241b582b3024e11dc2c6854a90a708741118047011e1fc4442885329fd0ace159845308aa11442018c6f2539214e24b88530a912ed611e8d3c8217340c3b2821d0446011c04787ef230a0aec15b82b51aa234dc67f812b0216044421b87f1110a539423b838f06fa0e240cb8bb49a6f585c699c49729fd340e6818365043a340c1238d37043a091c6b193a71a6534de9d38d369a07) (ReplayFast.packedGroup 6 0x1574315865d027649bc3fa92bb14f132ce2da85fc94f301ac2369403095610c402984132dae10ac8df85b10bc6131c9ac91d10db20b8c0b181052856068a537c1a32c6e21f440c487f8a0a118c30b877519ca198c43f88a694af29bc0cb8a5690bb0f2c8e8455daf2215748e697591b9d1576bca979115461574bac8ee48abb5e54bc8845904fa572c30b8459294222144439259290a004400588450a062234410888b11aa01ac236855d098610bc2f686650cc6095c3b991d10b02058c2c685a32b3e3ba22aec61708b25284442888724b25214008800b108a03fc03e8211111a208444588d5196632dc7758597034e17b4304842b085e137426f84d714f1069e2cb80ff08b2185c3328663076a15743ba955b0346069c42e813d07c55e56bc884592d2d5e4e09f8ee8af233b1c9d9907caf1f12fcb9b578da7b20bec13480b0af17474c9ae45e582c60cf40d04221844256342f281e0af1304ac7e757878886153abc2c8510b12222ca5057838c460ce2bc0c3ef0fad2a8e0598aa2aeff125ca865737819a5cda551caa3281638babbec17d01615dee3f8813b2991523e22285a3097a523aba6d74d0fe52a8e551949f1b95514e28e817d28a55dbe349976eaef31a4c6a857778eca5cb2aa0c885110e1fc44349259249655040699524aeeb03349e15495a50e014c20d85bd0bae18d496a9494aee71cac29b4d518b521d646a894830ca54f2e2de93caaee312ac2d486930eb2525c6a8961d8a265872bb7c7590cb55db614a80b0ae9f059ca0a850f2e9d0db609e82cb04661cdc1b655cbab9611e2bb5c59d24c15da69ff93c30ea15d9e44294a0aecb41a477f56ef8a1204bc6725409807e0834a0443698e6e0da242cc7352ddd0db61b688590c795d8e04787f324b24eda8d7c73d0a6d46a68d7886d23be173c11991a8aec31dd45414aa382762a8aa9cc1372a715d7e095808d2ebb1fc444295eeaa730114a9c575b8b6618a435285e2aeb349bc92fd25f29415d5e7ff82351d852b7e56f8a9903762acabaac9790376260aad5c5c72b555d4e024813d05960362b1cd06d04623ffa0e3c2cb038d4bb697688509103183c4408886996358e48d74caf996232bc17d564d880e112c32b964d0ca95d462ce8ef4ae9f204445a8566ae9b21ac207574b88b2115c78952158d524852ba4c6fb09f514fe29f8658ae8f1d94ba3572d808e1fc4434808d081a102c093972cae8f585c2719740ae0b5c14b11574590fa58daba1c0ed030d5d063b296d0ab5708d430b88f28ea31d44ad5410b8b3a042ab9fc59f228547d635691f4ae7b5c8c8384b7fa5ee2dfa61ecc3d186e182459c4dff828e04c46ff573ba30e220c23c436987b60da2b9cd44302452dfe5bf9074ae6f129424a5735811602d2b99c511244d4c9e10a821305f545a60b29169264d5cc61b98124ae5f1034205972d8b7a125c9bd54a5a94a41c2557c2cb155d07e622a847683eb07d40fc82faae5738a41188e10ae2b196ca2697150a995ca62d58b8eae4f0904b87572586aa2aba940d2811cf2165473f57238b4241e2b90c73921e55c7e7ba83331166188c329571d84823bb2b8dc44d0a9d5c6622c8f92ae2f119403a5715824e571ab89c8b30cb536a66d4840cae231d9432c570f8eca4deab86c16f28615a662f69698ae170efc3435709828241c2b83c26704d60beab82d25f29c15ae615e96b8ad935b2403e57038eba055a982c06b042617e498257018b4e51dab74c08f0fe222143f7918708b65ba491f81952a855bfe023813b01fe49bc9d887f30b7a4964404807d2d92340ab7ec8f90ef50fb61f682b0adf7116c4428883110e1fc48c39259249648fc0c693b486db1cdc1ed836cadf303b408256f78a461142637c23918dd5bd611a900aade723640f156f184720ac2b77c6170c6901d602c8074addb1bdc33f56eb8a0a14ba727c5051c9d5ba694992a327694e862de93a0adcf1bd437b87d4adcb116c6be56e388b655cab70cd6902495336a668478adbf058c91356dd82724fb2b6dc2351e655b6613587830cfd0d9e07b8366a5bf100c85a86872956145496f5221895a4882b6bc06b08515b5609581672cd9339639a8ce4a473011c2a4854d092e049c91c56d38dde1bc433156d18a2e054c2a656cfa74e3672b66d25f2495582e2c9960aac9f1d74b2756cb83e228e2a39c51d28e55b2610082c5003d54660239518ad8f0ee41ba88b2ad8b083ca0456c1a7b24742872c12b21ca5b02a30c3e1035118762d394608a1b18742868842ad87182c56f56c182564f7ab5fc6df0bd15af616783248ccb116433256bb82fa055a1b2cdbd06c95ae618882faad6f115c8b04d2388c6348a332c6170cc95ad69b388d32ce55a7625a81632c6d5a2602088c6ace7142424f9672ac071164741548d845a1cf431e5445a432078aa17d2ed0c794b361dd83f2a1f71bd427f436586ca43ea8d4c04101fe0b2c09e92cd23514b0e09680ff05964b0a87dd0fb20c550768759678a65750bc3f252cd802603628f0c167259a505287dce2f291a4262866c61708be2112834c04101fe4d9c24f813f2839406e9b391e126d934861df879086cb4cac1b290692d12389cb0184591a42406c8d788710fda42de07f93e09a43116471390b71a42436a85bce2708b256c485b90cd092e03fc09e9444a19b116422b90dd08aa))) (q (ReplayFast.packedGroup 6 0x24e69e38163195d22b64568ce1191e116c02c893916d648fa49cc2bf0586058c0b2816f1a1224e46c548ad8486021420080512c4a49ec093805714f210dc22d845908ae31e467b8ced2772187c3478cdb295652bc674872b235a1674456853294f30144042840124f6015c1219625057e0b0c63a8c79194631f40a88c992872220c8c393c7014229e464d4ca398f20bac1768051010a100493d807100ae05940509187110650e4a018c9898eb0bac1768051010a100493d807100ae31d4651940319d1328ea338a7d94fa221a63ac051010a100493d80570486589463a923f280a4f1c0b18ca324b2221ca1c8caf02a23402657c2bf0586345c49c8dba99470144042840124f6015ca424c7580a20214200927b00ae2dae3ff8a7da4b25212432c05128051aee31586bb0d560af40da82cb0466173c2f48b6a8c7334fc31c8caf14fa21940358c75119e326a63ac86500d6233c200808705820b0c432806b006e014c6668d3b02764f92432c401010e0b04161886518ea32f493780ff26ee1fcc02b9259006e01f4029820d1a5d31d6a248865993631d46518c9102761154663858d0b4216746548c9910ca12ac28890ed02fa5c0c9ff4a7d995e18e469f8a7d196a51246424cb59c9e32f253eca7d196a3354664880d18e9335665a8403010e0b04161806b006e01549d98d61047a5bfc9ba8c98996b32d46c3859d19f529f6201808705820b0c035803700aa35742888a7d191e32d46c9926f027603fc66387f508b24aec6c781a304da592253ec06b08da0bb416f81050d761aac6e48d6100164ecc63a8cd501fe130c2d185e12ace10bc2e2866f14f9357664d8d8b199a3574b7f823d1b81364e35d82eb0b1a16846c984c328ee5082727cc8528be35326e4c511010e01ac35d82eb275650823e9c7810b4e1f4a6aed3b3199932be0598d3e8c7334fc31c80b31a02321417582e905be0bb46578d2382565d749254ca399462a8c6484639990a34fc31c8d5b08ae0bac17482df05da52040598cae9a0709b4239861f0d1e1a1231cc2bf0586145c31c8125024e05440b1859708ae331c63a80ff03464aec665c8892bdd331e02190f8997f4b2c23b4cbbaeba49ba65bc1510c7129e60b189398a3a0492480c1530c7123ce367873e90ff092c04e466581824c8a31cc51704390ace0aa876504960aca2f1d39b0ebe196a2b1c12b1fb515767278e4c802b04ac00a447d825e4afa1b6c14102563f120d3d40f00f903f6035846d274e084c10a80fc802b4614691801527bd05de0a291ae81fb4fc4bb640bf85224742008c16314ad002e55180bf034e002cbac8dd08017069c05f855d1546002c2a9975908b2004477a9751027e519c442913701fa3a940ac966b0a1224e467285a71df903f609f80ff08b2519c4468821034606a41d4888724b232ec65f809f020e521403e805d00b608440bb401188e25d6407f8cbd1982116420086170cba021c28884ab27fe4e3439594bb00223bf4a47847d2a5622144438eb524ae496431c8635037201f2008c4ab27fe1cac28885a30a9611c422c86170eba055c0be84790b0e221444588870ee6495c46a92590cc618d4303807c8017069c551855d017e5d6477b95ef110a221c92c861701fa3bd4a42800b0022539a07ecef72bde221440894151d4a495c07f86170c561974255851701fa049c53c854b0a9e16a4278921f1dfa1a54bb040fd8a4a57bc442888d1042221c92c88071106165c01e80ff197632fc20481a9034603f41d4948500fa340ca0c800b0022017410886d329e21f6c285887e834f157403588cf034e02fc2ae8aa3086223cc6eb859706da375428292c100d611b421585ed2dae12d422c888b1106235443e86651202158a1b6c46d08625b5c263806b085618ac32e84ab25e6104c6e485bd0b624d648df85e305c60bbc8e886d90dbe04140c385012c2e16a46e6836d1bb923ce218845924de010cbb587f1110a57bc4798d5c94af0a748e848f388da10c4b6b84c700d610ac315865d09564bcc65b841301f64d648df85b10bc60bbc8e886d90dbe061c28085170b1a153c960812728a9069e035855d119e157405f975901fe01ac236827d086210ac2f68cb711e64b0452b888b1106221c446813f11aa49644108f091996331ca42807d0016004410881a729e132de035846d086210ac2f696d7098e18ac32e84ab25e6104c9ac91bf0b62178c17182ef23a21b6436f8105030e140428b858d0a9e049c52b4a798a9e4f2c2094a57a582222c446882111aa068c480866491e71674449c5971e1121fe44984a2817f02fc71740db80a6500a05fcaa3211203fc2ae806b14f202fc4678eff027e15747808cc300d611b49d3865d08625b5c21584c70bda21fc78380db02c6059c8e8976d1d4e099414e91bf2f1a1c14a7940db88da5b5c25a859308c629ba05fca7900d61574467813b00d611b49d380ff0c2e197421896d70856009c26384bf0d6256ac05f91d12eda0a7414c91bf29e6138426c8a5714ed02fe93787f525761fcc404813b007a03fc200808702c6068c65b8053006e02fc06780db01b205ec24b82c5264e10640ee85bd044623ca65bd0410b26410a53cc0ff0aba18ac32e8a7900d611b4a0184ab0862014c20996d708563adcb1784c70b624d6410685e305c61b64082850114be16a434a4a7981fe) (q (ReplayFast.packedGroup 6 0x4fbe04493eea84b11a4a124b6181062d82334c4630cd14b9601e92e4a83300f4a0c487bad1a55c222fc45f10f5506e226941aab571c7c22855a981fe4602ac4d2092991559e28e817d199948de032878108de1a1c34082570bda48da9ead4150b2e04a407f93d48eaf11bc3ab544f808e513a69fc8851a7e220a932d26508f1556e026951f8b9a36a2a78c03f040a01daa72c40d11a614caa6ac1af19d317d467454bf88f2518c9da549b8fe22214a85547b88b65a5aa30c43125054cee020925910d64ceca7c54438b3a5582a1ac03b2dd150ae1029588a81f1154a3d53e5849219529e8ca0d04e54f2e3408a0d23c54dbe267955ca6470f8483c53098ce246fa8dac149236a4c22987d69103c14be633a92e187921e32901c6df240617a2968d2b518cd4afe63392b5257d09ee1e3827aa56b1e7c95a52bf8f2e305295ac7a518d535e61e38d78a51b1e64604527b8f2e1e7460551cd85260c6496651af808e5d3404951838b8a173475e4297852e52fa8c0c13f27a145a60b99329230650c2727c7f928f937260a882432c4937063ac92d09b7716f4ab14d9387b606a26c7d5632c4a19442a74d8ba81a47226c3c4ab1aa217642e992d5292d3586237868b0d0a1e0434e4d5f8b624d1a6aec4010032008c9b74d5b82c252f26a6c51d0112100cb084d47849654b26a1cc6d0ca534fe408918722d134ee1718cb29a7351c49c64d2f919e0064a014d2982fa161a692c5190a36113423787810d1a545c32a86810ea650da68dd2e10ae5345e1258d078eb6545a680c139249533f601d809299f7053cad045b783ee16dc2ff4ced82ca50c231dd2f90c752ade3e489d695432a84115822720392a868598231201d2a7e54f8aa1156e2aac19f8aac956f0d441a28ab6956333b45584cf784624172676c34506ba2ae2674c6210b75134e27484d28ae71004a55456d8ae615b42284ce18eb2545a66fc1390119336e09b822b0125335622a9480999b11bc95a44918b3e518207ac49101ea033a664c04f293532f62d495cc996b0afc6c04caf8c3e4212651c045046a460421c8d7c993f01ac236842a821b204408642c185d60b7c10f82c099370834a7c4c9988b648b2648c23d0bcd0b0616082bd009e09240ee4c8f810e0b0416184032b51321630f94aa94f30bac16f8a79190a08f410f4c8585820af42ee81e294cf0bac16f82c114cd320602c8b2181461ffc92c91ac94bb01648d6463984ae46f215fc639057e4a82528d2ab034922b6946847e8d7b011c9d8808f024e5392176c59d009653a424f843729a90ba622a94e8857f18e452e82e9057e092c45642bf8c72294452e827d01760ba404c83651641087615f82c3023a0874053844924f50ba631c827d017629741768d2514a2297431c808505820b0c04e82e9006e01ac642951f19010ba616f82eb0c7209f452e821714a2321417486bd1a4a08946a146bd8d561af4a96814f0966323c10289671a8e127c6ad4c8f991e34aa174c95d040a34ac174952d029e323e69c901b19f90ba613e82e905be0fc46948a5b87ae25f2176c039012a321431c8a5d05da081469242ed8c72294452e8b2105da0b7c08282eb04fa085c52d880d01fe34e45228cb7025233f252dc2bd01fe296452d807d037a4c3a590c2ed05be0414175827d042e34ac6478205192203fc6c38a45196e04a46844a5d94a218e413e82eb05be0b0415e804f0176297413e824906ca351a533c2bd14b9294631c827d05d60b7c16082bd00a2299c528824514bb087c0ee4a518c7209f45908d2505be0bac10b8c850c720bb416f810504fa2b1c528806b0175294610282eb05da01c415f82c301fe297404c80a7148a047452881091a01324609f95f49643324431c827d05d60b7c1768b21042e041464280ff2869324631c822316422b1c13e80bb190a01ac01e8c81840a56246a64b2194ce58940a7812700a254b456386391a7233f42ce8509164214c424b950d086232046978c8d807a31f610795889643015c4559259290a3202533cd430c720f5c590827d05d20b7c1f88051158e02ec053806b00f635841168c7d049e02646468639045a0f5c16f82c105da0afc15e810514da163423d88851116495c419956f0402078c2de863d1936299a646c2bf057a2bc4542834715e529b65368195031a2b0a536ca6d0322292263ec6b70d560b7c17682bf057a58945b88aed0ede15145c28105032a2982590c6bb0c7222b613e82e905be0fc41758d251a8608941eb8217040e0afc15e8b0701322c8235dc051049229e231ccd3f0c7222b435d4c79910a23b235dc6bb19bd2b1e042840100a249ea49cc03b1af91aee6579187194631e422d86bb1932016449c923e8d7731e405a8ca3158e32bc042845b05820b0c63e814f196a015c03280591922327c6468403006e0144027809b191e1aec6404cb5a30e0afc16180a1278e058c092851d1abd31f663c8c7d18eb016453e9438958f31d468b8c7d158e20346844ac79a2e346c35b86ab057e0af4b12823f054a1dbc683873d028a2af455a833d158d32be65187e3110650e4b028c98838f01240e34ca3816a31e465b8d00993703fc6424c79a48e3212456c8ad0c7202d263ac2e905da0afc161811d288608725b5c10509f529e616082bd0bba0792456cd3f0c7222b46428cdf248e340465b880d1ab5) (ReplayFast.packedGroup 6 0x5ef2c14c0412c65609e219897eb04b608c12397bcb0471d3c3b0929cb04310f431a543f87ae16745615207808250fa10bc217240d607e37182d6a9b30304284849f26ce219c436918523be46c4a6c581d829e08fcb1254e58cae195439585bd29c94e8602387652b6e194c11193a0a92708f434982b0a8732e3c5e5835117ed4d3622d80a1100650e2421c49f07fa14c445388ab108621ac30a934d090d211689b8845292614cac0dc2430139606628e811eb02f03fc01e8b40a047163c2829022b02b11cc95892feb02708a482e5811a862200c4764277815609dac07c38907e96036107958a821b54fc0b9850f018204343fe571d90ce21aca6d88870b1a07e2574c48f2b012b66b8e8ae90f422b62b8ec79f0f522b722d2c5a52e394cee02c933b0ffe5482c05cb95252e2ce2c04c06f0bf210aa978d1ab0a2a144ca06931e88eb4bc423a58078b7a4da2c02c61f0d1e35b2bb1c0452ec5600e2cd847ea57b11bc34692bca31f0ad41d4918f2ff5600618e89d6afff0efc8f157fd87ea57141dc8120acff0f1cb3f57fb8d9e0d5416657f987264802bfbc5430b55469e1c291a6aa2b1b74ae14331822a0cc218bc6dd062e0b6207cc0f92a295fd614f95b2a8770e04a1d57f3ae6e487c32b5471a75a17749b094710a8e49cabf8c4971b755fbe32e87950eea487c6204e9b88b6116474d57ed8e56440a648cc910ca5103e2de840eafd714142c79102afd31dd4ba74b2f965e2d743cd87a50f4e316ab5dd6bb01615f9e2c99636afcb00ec04797e3a546079abf0c4571af95f7e15f8d528aff15fc1e580f70f1e1ad426645078bb2141aa93c0592a4d5f762bc91e2afb71a143c657d982563fca922d05f045e3b0a7dac12b1f69103e0239245081d5f5e20284010a9a12ca572cad715ca2b8a296cb430a5a2d62beac2af01795f4eb8d95b6afa3027c05d57cf87760a641fc57cd87760a6c1fc43ad855e4952194c3ad06515f2e20a85e68ac7158c77a5789af123ba2be4c3bf0f1d5e4e09d97929d5304ec09f81291d515f1e39091a4af8b3a8c09a8ee8a97f444c0a48eea969f2d3c88a50c18f961a725a7c5c720552c563cb8b14968b11a42194b4188b652fa54ac365218114a62948b410a56149c54a4529968a2d3c2948a9a96832d0454b57c3889e112401b5757aeae420a246c0f5019e123427b5253a4a616aabe0c45724c95efe09a81311e1d5ef6225865886570ebc19545598ab20edcae94933926624d401b55a38882568abd6c60b167d2b6e55c97ad15b55eee28b8548af73165c8844ad595b22b543058a96917322e461857b7af6e04b40a08e9eaf6f04ec76057b5835e1afabd9c36501755ec6836814520fd2d065a0852d169d5ebe1de8186af5b0d34552505980de11ac82c4ae58f462b92bd5c1ad03c15ea642a9070af4f157c72857a58dea1bdc3e657a3af4643a483a57a38e721cdc88a57a188021782bcfc31502092b865718ae115315e761de979cad731bdc1df96b8af3b31840c148b9917230da5abcb5714655e6e9d99074ae731e5c5a84c61ae7204725abc60b12e12d565aa8b5718c15e666188b390c0e30dabcbc5a70f99566e1dc833284f707c4055827a863f0c7cacd922490bf0e9c42f4829909620a2bcad4db0fc55e4647694572a8d5bee01d96faaf1f19d413a4e4f8c4e1142458ce4f11615d862bc8680aebf109c21485b103fa1afc9ac85210c4e42d2af2d5e52c5d018622d83fd2e9e1dd403054ed8102461c42180a10a0653b2b8bc16f2e2d46268c493c6a5bb51fc0a192dcaebb187c0a8851704861a3c93893bb0cad5d4622d886710d6461c43988872862551c2ab8476ae9b41b49d98ec08627074418946c58d8a1bfa42fc28122f6217c1f157378e3e1e2ab8ec5110eb23b842a68497024e45926aec469119e10c46ae806f19664c42b81c49f236547168e2825ca357021c23991aa83131d642a8406d80da06220e4d1f9079606140c591e301e6048a0e0c545071a1db2003c1c9000e0702b7fce41202a083c70e4e41840e083472056f79fea05bc79651d98d4a4762b74c6b90d66148a31dd13724ae18ea2dcc03503661ae435985b92ded5b5e0768c5f8aee061a5aacc5f16a618145aa4c5f8c16182462f421785de0b8410b569182e62d8ab03c0590082581a283c4012866141a69fc45b1a7e50e2b46c59d25de50e2b35c0411b515826a18880303f119063a686410ebe582299bc03b266e538ab26c61f08de4e32af2c0012ae5503e023975ea74b0194b1752b5909257928aec51d244d35e622b8cc6977f017ca074711a56215ca21fc497279101860b2845b018204a42cb941522f210fcba793a51026206438883b50cbe20040d194b9278e040403088fe977312b49ff427184e245ba55ed15d29f10c4e18995dc8e8b07c46bc47418e821a7c3a24ab5857a0c4c17d4aab8f56487a1b1c363068a0d7c1ae8abc86c72ad4555836317712ad61a6834b15692bc65e48bbf0abe2bc2633d2bf18ce4ad460b56498802174c9c8562fa78e200caf7519f807e467ab08c20f040e38529eac16727a94afe3b992bea4f71e7c93d421d8112087253cc05314f123ce1a488f299ef089c67b55f58802593291ec0892479203e01e880e8187141406154d58baa535255bc31d156d57961d895e4ab9b144cb9b55cb8a3e5e3aab8c6932e39))))) (q (q (q (ReplayFast.packedGroup 6 0x1a2422894bb16d71464ac04b45a4424f0a3c1c78315a52ba629c854527751e0e3c180210036191457484512c1e5f7c29e85d50dbe228c96a86f509ed2ba632587830e9a075c2ea847308da5634bef8ae924422cfe37a8c3c95d311cc236958d0bba192c3c1847108861d343ac81d7009e007461e86f52b02125426c854b184e049c5748b3f1dfa59f478d4b3f967e3bdcb3e8f12967f5fbc2ca8f0495d3571c57d8ae91cc2441c477911095f7442c72d88ef22012ba6bf78595221d2aae83c822b20d51e0e010801b003a17542ee86450dbe5f7c3c18ad30f121144b078aaa95a7013c05a4aab91464b5429e82f905ce2daa53ad1dd153d1e2623684328f071d342ea86df0dea13a4ac092d509ba125233dd7df0cf61c5c37b81db03ae013c0108039003600642ea85dd0c8a194436f864b0b7a56043c487830f26140c28f8a7523c65ffc1e583c904e2075c328864b0562013c05b4a758e561d6c3ac87b102be339c8b88a9f20e623948718edb0b26440a472cce727623b023c9d0b508651e0e38b86f7009e0074555921f29321e4c9ad875b0eb25b843c1815f19ce2b823c4c6f72f8e2d14228467bafbe1e2438b86f703ae175432286df0c9619ecac047898e2e175432286df14ea1e243c097df11c929d632281d70baa1b7c3258a75187a2aae3d591f705c209e253ac6f70042006c35886892f8e114233dc7170cf62aac90f87930f0630f233dc04f0042006c4798a750eb61d643d58c3d0cf6114428f8ab782be339c5674a758e2e239417782e10bfe47dc61e48f785de17fc50648f3803600642358429091e4eaa472d4ad0042006c37b878d2f8e52a2451c6fb0e362ba242fd833082d2126b7894930edd20de2f3823d0bc11e0e17787830bf91d068c4926e8e7f23ecae247018e2e1b5c3d587688dbb0c64155925485370e1c3e1831105364b32364c71d0edd1b1636c85e08d3f265c3d289948b0b04ec09f8ede8a5714742388d28874f1b0c3d186fe86ef0e1450b43358f7e6002189c2c7156e310216ec11506710b1e36e8bcf058e29d436d80d518410b1e2798c2d06262bec163819717fd0b1e36d8c210dba2f3c1898afb0dae311438084f3185a1384611837701ae2b4caf5889d109620dc45185570b0a1bcc15a86d9186a0cd45d783b3058e578416e8b9903d65fd459f42c7858e0e9c83943138e021c0c36c8c350dba2f3c36d8c210dae3114189852b17fe0ef41fc869f0602619a34fd5e101ae2e64c078ad28a571b6c610831301da1b5c62286dd179e1b6461a82ff2ff606ec9128b3e862703b42708c2309061b5c62284f3185a149c38186d9186a1b745e786c10d561bd441a883b0fbe212444b88f701ae128c56983130a562ebcc26967f1876181c59f43138e021b745e786d7188a0ef41e18bff17d60c4c479452b8e021b6461a86dd179e1b5c622852b17fe0d5418985c50e8114ae983833b074f0dccc3643a3a71e159a1bbc0e501d229d42708c22866b0eec18e98010d4e1b6419a8b3f05260fe219acc350c0e3104a618c3a86270c8c27991f7185a1e9c62242d398862ffc19a8bcf0d3e0c541d18b9906ee0ceca148c35062631141ad8ad305a65eb2189c315067650a461a83132f590dde1d18b99066a2f3c34f831518860ddc189839130d62cfa1bbc3a31732310c19a8bcf074e23944478bff185a1ea462287d10d8641e41bb838f17d62b4c295873e87471a7c6218335179e0e9c471884917fe30b43d486c5074631143e89079033a2b4c1bc8beb074a47a21d1cb3b07451b161ac8357188a2cec569469f985a1a7c5ff43a797fe30b41d3869f833e29d21d3cbff061230b43d49535184257a41d38b3f25d22e643058c3506760c2437f869f0d8618246208c4518760dec9848beb10be2eba1d3cbff06121ea4ae486c518690cd66218c2d17fe1ea46078bff185a0cd41d1c19d15a50cd647588631886067c53a83350f520c2436483a7032e0f8c45b8baf15f60e8c5f580ed30dd1b2662183090d920cd44728837059a06d40cf8a7504fa1fec59f9869036e310461a8b990c9a0264128586f822a02ac0c1433586760d4c1aa833d15a631145f58335032e2bea974d5350c16308461a81d925d150ee08a83c328750c4e1c8831286630df4198586da3d62faac35d4290c1630d21d3c3a707c561a63058c42b0cf0aa459f5865ab6a196ac31c6d9156d6186288854cb0bf12ac2a8585d958210bac2dd5ab185d4f6e9ed80b0b0a3035c0698908afab0abc3dc98512faa092c34e58578276615ac2cc13f02523f3ac2bc1291d456156157831d24a9614e4738c0eb0a31ee4aa7584f809a5332c26c6f903f60beac25c68103f61a1a61fc5dd0ca92fa65fc8c3f06862fa2c24c0450462023ac23c5b70bfe101c01b44a58eb21a4c11e97790cae51342ed939d094a525ac22d05f04b242125d4c5e71a212e2e5c58ba8a1f71bec87d567f83e259fac21c5bd2ae1610622d9262b07f314c62a87a5180d590633787d0881f125c2074763ac821d8c2528750b07b1bec37c8426ac3b58746b2583b82923ed2c1cc2271af960de44282232e59317662d8c5d0f4a3032c1ac68f295d2e9e17282e103152e2e5d38b8b0f2e2e225d3c79f0f362e9a5d4cbab171a1e945d457d38eca5f4ac19d4332c9960c628f9580b05f112c125982db046195ac15d8230496) (ReplayFast.packedGroup 6 0x19641af85bd133658cc46c95c9000227444b08609084123961eb89bf0892008404e864f2b25228e201909290eb0afc01084031a8e21fc0938875305616f445182ed2269228e22a804b2c6521d64518da290930afc2008021080621d44248d47305e368c6ca88a385d236fa43ac27d2f661e4a424c27d20f20fdc1eb89cc8fab004c0df47bf88960904c16478782661e1a3c9c401210d1e266568e89304a38923c3c04b29b11e0e36f85e08e3711c4043851b1c9d1a261068abc8cf70b949244645895655422bac0890a2e4eaa1bec033023e0df4092456b83b64f1227cc45d00ca05bc05093cd259d12262d08da888a756d4a6243e78082592a161c845110907ee3c3944083b70b0c066958082bf12243a3875b03f61e0c0eb804f0baa1b7c325815f09de1f142c28161017a02d42b58ae082bf07ec027802100361774322815f08a21e2405a415f82be07ec2ee84332fbe12243a3804f0032110c451842f0df2560424580bd07ce02d20afc45303f617742de864b0ca21e0c27c97df09121d1c3ad867b03b6013c00e87d52dce13a426e9581092a1c6c673815f23ba15d454f88e48aeb3b9c7758ee91db6163c5588aa489f313e402780bc89f3006c32280210bba07ec569878908a2140c27c84890e8e1d6c3c181d7009e00e400c85d50dbe192c39584332fbe16149d395811146440c245842f0b1a0f9c2b5c84904da53021f3c7bf07ce0a641f784fb2df24f6a27cc7830bba41fc2de93b10f065f7c24487470eb6013c00e81471af6274cac044898ad61e0c02780390bba1cac229848909f2444488c88751de113e622985dd009e1e0c01c872b0aea442c77391090b2213e22bac4530bba5f7c3c18575110a0444c0191128aeb1cac32586510bba013c0ed878303f615d433d801b0c8a1fc489b89df0b2a315c34487751b12396488b924b0f2660ec38dc71b3061277ea5f924b1cb51a26395814921e515d67758ee908ae14142ca957f17a6282c5078885226e211406b852e8913114c3c1804f00721cac2de840d10d6221c68f84890aea3c0477f85050b22127c9a04575b0063c24088c4570221122678a8f0709123c3a2b5c7830b56114e0fd80190bba5f7c5cc843308d25a820fdc78303ae013c010801b00321754322864b08a607ec4ef857505be0bac8fb8c3d0d1247f4228856b085115d62ba874f0c96075c22981fb167e0074ac08b99187a13949e145758c96013c0eb878308a607ec4ef8b3f0042006c00e85d50dbe1dac35b94bb0e3a15d4b708ab693bf1d6c47949d3824e339c28f93ba91e705845678585827a16120fdc1fb08a616343c1804f0072177439588f31dce3bfc780849f0a0a4d02479c1fb08a616343c180390bba1cac47984f9a21213e488548f391e607ec5ca48f38b7a4ea2477d84b23fa1a020fdc4530f0616ac325865103ae114c02782bf0f8a1ef461e81fb056202f20fdc5d5298207ec47991fc90eb23bc88f44f98a0a4a6a244c49f0a0a163c9a044538912177415f887509f2114c02780390e5616f44ef89d3081a21ac443957f2752375a4efc489057e21d447984f908a61e0c0ed804f00721774328864b176a2bec7758ee50a0a163c22b957f07fe2efc4ef8bcb110a03444224afb95f62f362c7845724c12beea5f8afa967f1be459f48f38036191432590b529fa23ca5dac2bf007216f4206886b110e55fc47693a909f2013c66788f31ded13e633d86450c962e6427c48758912114c027803900321774325872b0b7a21d45da8bcd081a21ac443957f27523c4c7b488ed1df52f367778cd502924414bf58f6922392ed6a4f963b2942309c442858f0fe253447758f691dc9274e6e78e5b11df0524bf548758912114c02780390bba16f443a963b2942373cac2888490eb376c9d48e5e88a712243c1804f007200642ee864b0b7a114c43a8f69184e4ab4b1997b9222521d62de8bb52b1a21d447791332c7643fa477cc370be2445c786954108f121d6732967d1cf9114e24482bf0f0619ec0ed81d7009e00e42ea85dd036a191432886df0c9616f422985ed0df22e6447985ff309611cc83f840d10ce21c443987f9179a586c77a86d58276492a229c72b187a1a0433f86fd066a114c235847304ae309c43a96331dd2396487f8f7113a623bc91680d101a61b543fe4bcd9bde3994ba88e7891e7006c32288f3216a1c6cac0448989122e563c1909489f311bc34044898f06013c010801b0bba191436f84f90966122c2448451172a2f348858ee71cae11a4238846f029243f47b7910f0be24cda5e6c5bd179e11bc5e64bcf8b7a121c4338873016a55742388e71229a33fc8934bcda7523c025cac5dd09f2013c32585bd0a0a125c3958c270b222e543ad907102962ebc77396150a692ebea6b8486972b444478384870292535a43acbcd172a2ce46208bf906020a143d083510756493416644f98c9613e424f8c1e89f31e0c02785dd0c963b9c0a4887509f129d600c801d097e1254221842890eb21d40b08ace90eb0e3456744f98bba395c0278ee71b0a3604010801b0c8a29d4838875b0e9e560443a84f92b1e13da53ac5dd1cae36146c0878303b6013c010801b003a1914328943914ea56043a3859f222129d619d8ee710ea125428f815f14e921d625a848f097e114487e8453299e561443a4b998df2008400d85d50c8a)) (q (ReplayFast.packedGroup 6 0x101c2f386d908061a3c2fd8ae188662b82558c24108961efcbef98230cb21a3c01a80211562531457d4b9992c21e944b94b9594561e944e44afb8806101c2fd8afb145a2cfe51d860912e92bee20184070bf6000457d89ef055e27443d3879b142a28fca9884f112b2064c48d4afb80021e9415789c90c122582570c96515a727bc55ec60913c92ac60008401080656d415589d38866228e4df89ef0f4a27c23dfd7df0f7d1e4e2cf85a122111e2651a8a330f4a273221fca11146a1e8c519437d8e2e28dc3cf8a3286d726843d089ac80031004843800106d63774451913d1e0d0dae4e9906b087e0df434e93a32fbe011c3c988a306d62ac4bde8789304631f46dc4ab1808e16f420688710fda202c71c443f93a641ac02388a306d6112c21f86550cae16f420688710ff21fb4a91880b155632b46549822887f274c835879311463a24107843f2fc9274e4e98a5b90f227b24e9c87908061e4c451840713a61a3c2fd89e50be2455489e8e8a93a7454c89e8e8890f3100420184328f27274c9d98792887f08bc857437d955641ac1b5907907ee296a1b5c79306d600041be8f0f08063bf41748f0686fb100c000836b1dfa336466b879310f2101c019837d02a63ac40258f071bba017ca4293d501fe1f9478a8807087e5da21bec879080e1014000836b19b2335c3a884490a9a153c1be8eb109c604a449a437d90f2101c202800106d6336466b87510892153c225844115610dae43c836b06fa32a465682230f26548c3f9886b29fe125c55e93671cfd2af620384050ea2585a1bed45f11450dae1b588a328be383a1b5c36b0f26088c699436b82560df43c98001157a2b4c05e836b04461e4ca9187ef230a21e420380331b7236dca0a9769229d2b4e451945f1cfd2af6000852502b2127c49b4ab7ace64f240ca932895630cbc910437d9146088c3c995230fe621ac43c837d1562091caa58f4495630df411187932a461fcc43595191f310df611187932a461fbc8c3804710f24f04a1881631f7611241be49dfa462258243cc8792e6a274e0008ed090f3277c43c9079044605041b5906b07ee0f5c49889d320f20f5c0a080910fe222143fb8833000200a42208403289e57bc144913b04ae5aea4e9c40113be21e41119079028202443f88885080623b4883436b844602443f78873089610042208403054e0dac8838e611546586c89185ed25fd0dae04887f310d6011c20693b30b7a02443f888850fea46c4225840313a61674b82836b26ca44fa4e9c2bf1562517c65689d29563112c203802f0882100c6d1913f26f244d24e9c44b080e00bc2208e8926f239fa43cc00113be112c22084031dfa2ac45518ddd1e36017c15392ff0bda586c4e988789563000405e49df80023c1c201912d28be39da4a6d149284e453a000c00121391cfe18c922883f31ba416d400188020084000906b0e7e090c05981f91cc23de492380ff1fae56bc88c803d288507e6000906b0166100c0fc8f831bee010402f894d10e2274e3f6948483f3100c22d81f91cda01044a6886710e221ac8c387ed110e48fc9da819508ed07e60fc804b129907e6032962f08921104433887110d65c748c387ed110e3a14a1881f9032a54924a6c00120d61cfc12184030896101c200840d0b7a4d4432a82ad0bf610cc4b288e58c0e279239fc00120d6100420180b30e7e332447291071cc23de44a68151248e3f5a4a6ce611ef24464b118907910e4964b0248e5800241ac39f8cc9024e2394176890691cb2394000906b0e7e08ec66480b3080605444a68f991f065a546fb494d880625347368e0f12f70594c08494d8806101c2008035004225342de81e503c254541569231086622e24a6c0ff2a4d241e201915f226a5a5473f48e5800241ac39f8cc9024e02cc20095b119f6239239fc00120d602cc20080210e7e08fca96809d024e053c472c8e505da4292472ce611ef24464a378fd68e7f41e455884030e7e1004c13484989ae162a39fc00120d60a9c04c893d000241ac1538291054a1cfc8e189cd0882112c34380b30802100c0cc819d031e21248838e6120663de422a803f00e921264728849227e58247cc48e5a07e58247a24849996242c239fd079000241ac059844900661cfc4248099024623944838931025a3eea483c34106860cf44a089292bba23ec18a89210326240a472c0330892048c20189af125a04b40ce818f1fc65824798484991ca25ec4d7835906a226ec424899891cb008404e89df2b32241c4a689d311ca2adc19f834313152ade4be834d13a925364a6819312fa0d34aec89d493bf277c4be83451335277e19f833d12f1274e4a3833f129d241e486833f120d25360ca819313891cfe83c80212a9e0abc04e873f13be274c0e0922f129a0d144a38981032a241a4a6c94d136a065448549df8042027455e89b720f2277c55b4abd8382577c4d0894b245e06544844ab793162ac685782332019277e1a689868e7f008404e91a70e7e56bc3b689d312f226ac1a6899893a7274c4bd835f1375274e1a28349131523963b695dd02a223ea424c6e305b500062009087109209f4000869c90eb1be417982f70dee49f2000c00111461154a7490a48003228c424827d10ea0fdc83c83d7057e1124017844111ca02640008d670c8100064be845508f2220c439844b13aa) (q (ReplayFast.packedGroup 6 0xa3c1b8920b12790dc614782a507160e0c1b8920b146a269c61180d11231308e00084f3233228cc1df8797146d0dc6019844906e2048c1c5854d183f1004c2c4afba48a420a570d83b2f892ac65588ae1143a1e5c50c4ae18f3a1e8c5204ab1947628fc3cc8a149453101c201867118c9287e0848fc493f35d540db81b91345277e4e18a410f4228624e1c7a70f362872163c2c714761ea450c499789c627ea4c7ca3f0f3628ea4b7c0b10e5122ee00082c70f4a1e6ca988a3e8e5361147a446ab87b60f8485945af8f462712163c7a50f4e285214dc91b0f4a243214bc7292b026092147c28f0b5e1aac16388bb0c9e192c14b829a87e7279491889648537101c20080350042100c5158a23131217ec918867112e607844ca81b904fe403a14bc6ab1176192c32797df0b5e0a3c2258407006a0084017844108060fcc30582970dee1c5c94a98232402079414d89178cde17ea14dc21b12dd0a5e325864f2fbe000448b879f11ee263c4b782972b461a6a14bc319006a008414d81e5052d263e20384030df217fcc11898585c6472a48bc407080628bc918897691ef101c20189df13910fce32597df0002101c2018a1f0df217ec2ff866f30460b8c1778a2707e61e7c4e348bb858e1aac2d7828f0002101c20188bb184617ec2ff866f11ee245c3058a250f2e289a48bc2ef05c6000451d8a3f0f360fe44e848f78806101c14785af0d560b1c45d8c230bf619c432685ff0cde000420088f7053e30ec5c548f785de0b8c1fc48bb858e1aac2d7828f000222ec5158b95145a25bc3cb831924aa28ba45dc407080617ec2038403246219bc4b989750f2e25da163c6ab051e00042038403117617ec91885ff298619bc8ff82e305de47dc4eb82c707f227544ec8799137e13bc4e242c791b2008401a81e30002100447b82c7144a265c141900f037626aa163c0010f4e1e6c50e84ef058d23de4ba879b12ed22ee46c86f50d565f7c2d78401006a00844d288bb0c9e192c51886d7304607844c2896f066a06dc57089c8917716bc0008a2d117628bc3cc8a0909de279245dc5af145a1aac22588bb1392618cbea8658917723644d280010f4e282427984e5106f245c06a89f88f7f112c2038441080623da355c5af051e101c2018a29246217fc17182ef0d562d5c45d83f9139916be2d7898f1562270c2d78837131e2ac457d85ed051e10045108a33139a0c6460f8cb50f7d307e000844b0802110432b8a3503a61e5c6368219146e0bbc0f897da906f112c22094fb183d1efe22584010882100cc1187bf239a23bc51b883713252bee57d8a3295631aac18e89cc931f16bc0008c450dea236416f86ab131e1c0c5588c911442194451a89ed0f4e13bc5084c918c0e25c2622c5af1176270e3028a32917722ec519498f86421aaa45dc3cf0002100420286fd0f3e1e245108a370ca21bdc38b95f5196a5602345c6f70e2e4a722d7c98f188a16bcbde8a310d151b064e88605138d16be6488c45131e17b414780010c9e091c2d78605144a1e9434d89c3138d16be4c785af0d1721e461045af8d16193c4c780010b5e174651287a7140e13bc4f145af988a1c1c360868b1922074432781b50c5616bc2e888bb0fbe21e44f8899d19530bfcbfd468b8bda31146488247051e1a6c4e181d10d1627424e1d1cd1386568a345c28f0896110438386db195249748e6868a9953266c4df89c101aa13d44864c91851e086c6224c7d8896110436e83192f9a1a2a610cc2113c531164c7840108063114303843313c531164b6860512ca25cc27488d912be259c27a80d512092b861a8901c931f19344c78c350bda10042018ae0988718244f74c3b84fe417a4c7c64b000256d44c788790dba228a4c7c00110f20dd64f789f10f2e27ca14fc69f131d0a3e14f828f06e92e665cc897486eb1004201907b0be2421214fc29f06ea192c3268403080e0a3c2fd8c3b000256d41558b949877000461a82af172930d62038401006a0084a6286d90bcd0dd62018407051e17ec1ba8c238802100c21989e486eb0dd414f4c218c0a27ba1bac401080610cc15689e30c0e259214fd7df08960a7c3298375144218143038a33179f28c44b84375851e101c20185fb14510a7e2258001051e0a7c32b8c1f06ea1efc5e74c1f8806101c2fd84011afe36442f88a28979f0004147829f2bea2f3c5ffc0350042114a5f5d5b503b92f3e000828f0806101c2fd8401146628a451b879f139a20dc4c9829315f520de3309084853f100c20385fb080220dc32886d90f120a7c5daca3314522bee3048970851f0a3c220844b0d1e53ec20384010806236416f86ab05c60c8438185ff253a2ac4340871719212ac62038401080a34642f3939a8d57112c8fb89d70db2194a16fc2df0d56275a147c4410d1e2ac42f6837508961a048e192ff0d0a53ec2008a33136e18143048a2112e20a3c9159835130e27343df833f1aed2ac61ba97df0882112c34794fb0002101c2018a29246217fc5ab82e305de612c51087bf07ea1e223dfc44b080e00bc22092950e2e48421bac0010896100422087bf06ea364434794fa86eb10042018d7f0dee1bd417c86f90892110401985f1145628bc3cb879f0eea28b44e48d8d06ea0e349458aa32f391efe3df8ab1055a2bea5cacb9514592bee120844b0f7e5f7cc1186590802) (ReplayFast.packedGroup 6 0x1e9c1be852512060a3c20090830e5a0b444af896b056a150c26c896712d21bcc24184a3112222643f087df0b8632a2168c28f149909460e8837d12060a3c000825105a224242e842d188020fec51287a51445094620384010a8a0944b5f8255940e1ea45114251880e101437a8909140e1e846328a2683a30a3c20081d107f60dc42038403138e11f412889d504aa2584918930d0d82272212ac371138e09444ea828f0802420cbef81d106fa240c203840504aa0e54181875113f234b212ac1d106e209444ea890306fa15144e28255133606ec4b6425586e20a3c00086e32b821da44e887170f3a2762128c28f080211f484183710c6625f416889d1124a07441be8903051e0a8c12a815504a109560e88903051e0952168c371051e100423e90830c6625f4000873703a20df448182d112422582168c2d108024074ae081bb13350b4620090830c6625f40aa921683a311f4481803505a200840e88371138e0a3c2009083060648340f2430387260e3c4ea863312f907461b882d1138e0a3c200848513aa420c319897d0f06274418181d1124b182c4b04303938e101c01a80210806078c91883028f071214168837d089200d401087830a921b6cae1870703c51e0e1b8837d1206150c4e088d909e6266c06a890c8e67225c251448585a20df448183710a8a27144e68371138e00d4010848513a228c4b79448586e200043ce89d907060c0e30289c885a30df4147840708020b443c18371036a0a3c00089d50802420c39987370a4a112420385e123ae1b9c36c89c10a92266c4e8858d0f2e0c0c41d88970b46128c8399071090a120ca5942d1851e0b4411c869d08f90b46481837d02a60dc414784070802249449682d10bc124b64ea8001006a00841cc81dd2b6a27443cb917313b1249620384012a6d0df64818371051e100401a802106fa24944ea876d07260e5449681e5240a2732496c371124a2754147876d072a25f41c9899b0802480c49689c6924b0dc41478001080224941fd89c7169e1cd48414925924a0004395895c924b100414784070d8a0004147840108fa5e8c46c803500424c3c91181e488fb0dc44e6437d86fa0004147840121061cd483f437d92060a3c0008401006a008423e8afb0eda0e4c1ca89251302079436f920506fa1d9a4c0c28f0eda0e540008401005211045ff975713121ea43cf8981131a261c8bb8c39016248ca5ffc28f0eda0e540a78bff149a261a5ffc40112da420c114905f20fe3ebc0598e2b20fa51bc7a4496d88023ffa492cafb12060a3c3b68395006a0e4c23e84010042077490189252eae053c5ff8035004207744af892d12d92ffe200828513f2403c8158f9f0166385c814946f1e712bee23e897893a728943028b9492f300044aec3711283100420189d28373101c20081b7037226ac512893b8dce17a234cc28f0cea0a7434c493780020dc43c4828f1263026490b462f8f120e3c1f083db054e417223ec90308fa18bc4948931071e5702498c929135624dc38386db126213d44f8493793560a3c4848a25080225d40dd902b126e0004279859f143124de49884e913e124c648e80d513fd24262038401121124a6147840708021b1401a802111b2078c51a892185462bea317c035004218bc5ff88d903c918be147840708020c5c31789098db217a2317c47d144a262c49689aa88fb240c1478401080a1db436b8393124224a423e89a3140e13cc48a84b301aa27da23ec393072a00d401086d7125207942008403126226844d3897909e6420c98697570c5e24244af814f13f23e7c813902b2052064c22a847c92630e4c1ca803500421b5c49481e5080224b44c3930d18462572496c401037a3ffa494c4072f41248600084010f25240e1b8828f000224c44968921127e240c3d387a11282250c36b87170ecd240e490893f1206236449449039276248449f892d0802101461d8903188a250436b84b3126d31161628921127e24b41b88931051e00042038401080a1cac3cd97a312860e6c8f786db126f035449b4c3b924213cc49f492186e224c400087a50f521e7c4a0893b128645dc4908193120613c449a492d86e224c40008449080e10042028029088200cc61d8c45127e1ea43cf893b128624f437b8c3922ee1c5cbef80b1023e24843a8929d22e21b8c4968929067a3f140b28f62988b0dc44988c3b051e000420384050dea311449d87a112863196bef87510e0131161b8893118761bd42038401080a15042798937120632d43a8951501aa24a261dc001089215344a0854f0f4a139449f4b57946628dc3cb8a3494b7112436d97d693070e1c8db496f87765c2a492c98912ba182c4c149178aee47e23dfc40130ad0e0e2038403122d0dc61b8921b14b50dc61478401005211041b88389071a24941c1831907f25f3c34e87be87070a3c4b78b570d3a0e0a611c9f91ffd2d5e2009082924b100415782a912de420c1c1c987144218cc51a4371851e1124200802106e202741c18925055e0fa4154896f16ae60048fb86db0a9e5e4a5abcb57144125be2038401006a00841fd85e105a20772492c371080200a4220892515f62ed41fc97cf0f7f0ef43df896f13252ed6203840305c60c642ff8bb495f70a3c34e492591b20c748fb839f07720fe21c1c02106e202741478401124a2bec157893c86e3)))) (q (q (ReplayFast.packedGroup 6 0x4c436b81b9024e0a3c22584410eda1d9c1978c1e84ab04c446c837105be09544cd89d5026206e4093828f0002101c2008405062e5e8c1cd91ef0db60e3a16fc1310dae0b7c3454255826206e4093828f0892100412a84ed0a9e0c0c0dc82510262095427689ab01ae27fa12ac2550372049c0988317051e1004181c30321050c5e224854d09ca153a181c00103720d6c128812706e20a3c20090e907425e4c11f83e123d909560dc8251123a03444d5425191b204c20e8ca350f4e2842098c1b906e2000412a81310f120dfc019812708921742098c47d0372095418189b9062e00cc093844902460004200825122ee25640848d090d1604c437181d0860711f418b897906060af4371868a88fb0c5c01981b9024e112412a812306e20a3c00084070802274423e878913aa420c1c187350f462e544e2869f129e0f2c2bb878f0d4a1784360447d86e2274418b97df0d161b7c4e3860b0c0a23da18bc0330372049c224825502460dc42008317139a0dfc5708371062e16bc4cd89d1000227643cb847d13a916be0008371062e27341bf89d113b21e5c31789d486ff06e4093828f0042482c04e431780020dc42d780330372049c224825502460a3c200863306fe1e7c4de8a3706825f7c84183170b860df44ad85a30d3a5d3405981848b87101c20084050ea254dc37c8a270c0a28ba18bc303000200cc0dc8127089209540918401062e2b821bfc0010c660dc42d780330372049c224825502461004010837f026207441c886c483a3100420281d10dc212ca098c13103710dfe0dc828f0eda04c6098854103a109560dc8371051e00041bf85af0b8618cc38e82552a660c0c0e845c380020dc41bf85af03720a3c4e889d90f2e275438e82552a660e3c4cd45af8b8649021bfc3710002101c20291ef0d6e0dfc16389d10b5e27521bfc1b9024e0a3c224840100421b842a5876d06fe0274bc946c5813a2b8235bc1b9024e1a648b9469f935e049c224840102123f3c2a7818d09ce243234cc4490066048c48b811e8c67263c3d2879f14810c5e0938401004202741c883168c5f00cc0dc812708920a3c12a85d182461efa23ec00106e206e4bef847d13b21e744e28541071d11f638b86f7253a1b841c7c0d713810c0e0008407080210143cf83030dc212cc2a085c30dee1c5cbef9220860706e4093828f08921004010803306061db4bc9809d06fe048c60f43038372049c224854b0606049c224840100660a8c8bb811f22e20c541be899901ae26ca1bec341143d0c564a580d712a50c0e203840505461bdcbef87508547280406b89ac826300040dc837113a209442a089fd024e0a3c224803304aa048c09880d3123504c637182bd024e101c2008405062a284c16c87512b42342c0988cb884ab1b8c38e837b0ed109462e186f70e2e5f7c94e86e10dc607464fe80d7135106e6147840104a206e420385e10dbe25e20dcc30304a206e40e8837d12060dc40008407006a008420181e324620a8c3d289d30f52101c20192310a8a174412a42a3860606e401a802103ca078c12881d106fa240c0008401071e15141ca8a1505461ada1c7c1b900420c0c01a81e304a207941b8828f0002488c3c44303851e0944481837d03a20c0c4bc4317854e1aaa128c1b9051e00d401082512de60b4620384010d89094646c8001062e07441008bcf2b6a06e40da837d0a4a240c12889290f4e0b4218bc31703720744000840111b20a8c1284317862e240c0dc828f080e100401a80210d8a4c3a18bc1b911b2094411c828f0d3a56d40e88001120611f40dc88d904a224a43d381b506fa1494168c9a7142228843688ca90a86136441d89fb1406225c24184a284a300d40108beb03c906e6128831704a207441be890306e20a3c000840105a21e943cf83030f1218bc520898b0d321a7c140905f055a25d40dc8ffe860700042a28393071d0b4612881d106fa240c147800106060b442a2838f8dc6483c2e14303880205541c7975713110b46000828f0802420c51d873720d909464818371051e0004200825105a20c0c3c490830d9628ec319893113111b2e16882510b7a0c0c481837d0002074416385430dd60dc43c48407080a1e943cf89ab148247bc4dd833d0d9624dc1cc46cb880240740dd81bd12ea0a8c4c5430385a207441be8903000215141818a110d6f1ea4519430380020744168890306fa15142e186f704a2101c20084052fbe1d4435b87a913521b2c0dd81bd06062624151c2a30d551b2e20083db20391ade50a86b70c1625aa35bc407080648c42e8c6051411170e2e18a1d0f3e28522e1c7a90f4228fa181c96b0f5225ca168c1d106fa240c147800105a2151436b830308fa1c04383896b0f4225da242ca370f42284223ec6f506fa101c202836b85be1d42181c2d10dae240c1be854504a216f40e8828f0002100418186b71a561da41ca89f886071b5c37a8407080210143a8929d0e021c741b581bb203a0cf44da87a113790b4616889f106fa112427484ef0a910b4612881d106fa240c000844905a20c0c23e89c30a92181c1c184e913c911f6147840121060944319890309de24c44bf43038d961e9c29289a7142213640dd8543140632a44fd84830e6620ea168c1d100021e9c1be890305a2269c508854313f60354279891885a3094436581d10002) (q (ReplayFast.packedGroup 6 0xfe213ac1d1146508664f681d10372000410c86dd06e908660e8821912ca0e0c569425d8aee16aa128d25505c60efcbc7421983a20dd400041d183a227b427a84e903a209740e889fb01aa24620e8c1b901a20744c2a831309ea13a448f81ed81aa28020e8c1b9063a074406888d9135907461d681b9820e08640dc890d03a2266c4df84e903d9086608389d1000207444cd87a3138a228c27884e3121a07b606a89c083a3236408380010f1203444ec81d10dce0e0c3608b9483a31bdc15e929d0f1227441c18b950d82100463681d50c122e620dcc4f5137d04261df8a1a81a3041c000877303722d5c0e8879713a208640008797055e04241dc89a907ee0fe41b9831b01a224fa084c0010f2e26a438586ef0892101c019840313720ec415783f703da0e2449f812304a225cc18c923118fa5f341fc8a2b132a0ef4330895902123ee2128c349056a0c0413a899503d609441fc83bd12b20cac4268841031a035c074891b13fa13545024275af9a094618d80d181a2246a0f6c0010f2e26e4157867b13520d241d886cf056a1c2c3778405080626241408995077628a4be68a2b05c60bf418c831b04a209d44b9891b106a19740f688f90efa20fc2a980e7099a2812140c0010f2e26244dc82af13520d241d886cf0e1611242038033080647ac426884b107223f412883f9077a25640928261246231f451586610efa059c7dc4261931226a401a802112e6077412ac27f24a1094617e8319059a06dc4b942198372041c00081d10f2e27443b98b57243a0c440008797127e0abc1fc867b077a5e7c4ac818d1235077e18883b906de0fd20e8c10713aa00040dc877316ae077c0e8821883bf077c51681b9167d086608389d5000206e43b98b572fbe112c224840506320aac10c869d07f20fdc17983b9052d077e0dc810713aa00043b98b57080e100c2ff81d185de0b8c90941b98372074427a84e9123a23644ff80d5135507464f881b980021e640dc84f509de13a448988d913ea03544d041b980021e640dc89e109ca276a0dcc0010f32278427988d9121e03544ce410780020f3c08387730f360b7c0e88632820f041c00083cf1281041e08381b91432074627789f08373041c4f884f5033e2472083c0010f4e06e4083825103be277c0e892f90d4a1c1c14741df84a206e408384e504aa09842778a2913e6136497c86a50e121c8c279870712ca276c4f1890f13ba26c44f2830503da1b3407386f309060adc1d281de84ab13cc12a89fb1232035412ec8d9134d09460dc810704ba0a04128829b09de27ca14dc44b0882100ca9884ef053647fc12a8684853727b44b289e30cde2392128c4ef13e609443528706850300043d382810002074414789de84bb06e408380010f4e09744ef81d105360a3e14f8a0704ab0954147429f92d60e0c3038a08853700043d3828191b21c1c4d086db13ea278427a80d5122509760dc8107080e100c14084ef04ba088c14784e50536236491884f3053e26444a889e5133a243c37881ef05fe06f4072918e853f27dc4d180d512290a6e0dc828104ba088c083828f09de13cc14d89f312ca0e0c472429b92aa064c48a428fab6a30d2140c10712ae13cc0c9891884c313bc4f6425d8372041c27789350372041c2778029088202c4130897e84ab193416841e9880e100c1f9410780021e941e78029088224fc3c482c70c66041c4ac825503d226e439191f9078a4be42b8878d053e02c4502866f01d22e540f7825d131209861538099017109761e78633078a1c8c3c487a523860ce41bc814f13520bfc8c781b724662e620f4c10700021e94387834307be000414782c7079e18cc12a81e900020f3c3c4829d0d3507a614782b712b20ea41e78789080e100c14f826113120a04194884d109e20b412e81e903de180c5ca425d908205a412e428f92b20ea431983cf0f1219743378675172a0a7c0f7826113120a04194882904bd09861538099017909560008789080e100c37886f3172a281433786030ae20bbc3c84107800218cc16383cf0f121e9420183cb1176245c2bb857f1866197433a89b9140a2e54626829f175a0adc387834303de0a3c00083cf0f120b1c3198577079630cc5ca81ef04aa03b4083818b249e027c4279225105a2e641418260851f246c18380e70fb6212c8f5425587965b5a128c3cb2bed06e60dc88d900021e941e782c704a209544fe80d3053613c445142558802101437484b284a3049c00082c70892153c2738199123506e609380010f4e09540dc825109e6268406b89f484ab1e941e782c71352034406b829b09ce27f2128d851133e034448841b989ca296a098c00106e206e4098825504a20a3c16f830309ca0a8a181c001051e0c0c0dc82510f3626ac18a80d112390c56098800104aa0a3c1b884f305bd0c0e0dc813104a20dc44cd80d101ae243427689c085bf277c4ec89d50f322712147c25104aa04c437a81b9024e0dc414780010892101c20080350042101401986d705be0c0cbef929d0ea21c740918315013a0c5c98682d1054e554a18bc48513990c0e16f81310dea101c202836b05be150409884f30dae09440dc812706e20a3c0008449080200cc3b4871d02460c5453283030d5602cc921431582763b6c0998ea28607049c0198449023e1004532831506fa2664068890a85bf) (ReplayFast.packedGroup 6 0x218c16889b10e460b72078c9bf13c203444f787a900020c2401a8021005200cc3e8819d032e067c4998951121e2ceca1d899d065626c443088b681a326fc07880d113e503c6bef87b3062e041a076c1c1005e27b407889bf13c209dc0cb895101da48944b2828303d109de4f0827b137d07a613b899081e326fc4f089f30f42000406889ef0fa203c40f4427b833e243a0f4c9e113e600d40108029006607a44ed8315033a24ca0f4c3090f4200d40108029006654d40ce88e31266065c4a8943b256a26c2078c9e113e603444f783090f425f7c22484050882100c07881e913b654d4471889b04f62cec4ce833d136250ec2c3895111e25e9c4ee427b8676112401a8021005200cc499854b06a60d5c1a0899d12fe26c4371864f0d9107a619d8035004200a401983152bd224cc1a9899c81e3101c01a8021080a00a401985010dc243ec35f871d13620d0418140d18f42000401a8021005200cc3dd89f101a20cec1ac835b06aa0d0c4bf8933133a26c4a3a890f032a0cc44a840d18f4200043dd89f101a223f4447870b22fa276c0cf84ed121d0346aea829f0aa615544a882fd13b900be0e0802f01a203c41df87b123325f7c34586e10dae1402078c02f038227844f989ed0f8600043ce829713dd034615789ec805f27c4068802f0f7227b2017c9f101a207040788965005e07a44f2402f84f627c4068802f13e627844ee855513e21c2c068879513de1f341868a29074e264447183b52df909ee4f889f30e1603443ca89e104f6279401789ef0f9a0c3451483a71322238c1da88f90ef60a7c2a982fd12a100be3e4802e84f727c406881e998861f244f640f193e227cc38580d10f2a07044f08201063227b4bef87c903d227bc361827b01e2238c47c82df053e26443a2895081e3303c176899d121e03c4bcf427b93de03443ca89dd0aaa09ec47f88e7181e3084ae4899c84f71c2c068879505be0c4c3bb899112a2197413d41c1838227b2189c3b70abe574a181c313126507061b5896506e227bc18681c10f2a1f2c3e087b7137e27c44f983ab0d861bfc475886327ea278c194830283830dac4b2837113de03444f881c10c16278a1b8c9652fbe101c20286f50f8e13cc26c80d1121e27744f8830b01ce1bcc36b868b0d7e27cc384871d13620adc1d88371137e0dd414e82a7132225fc0f5966122f50dd606889f10dea5f7c20384050dae1afc38e89b10d3a193cc11897f050a0cfc82e437180420abc1fb80bd071a0e2c04e436b86d627bc3e3930d01a227c21b5c20103d21bf41b580d113e20704610436b840207a43ca87cb0f821edc4df89f113e60c24361870b07561bfc47188f92baa1de416f865d132209ec4a8855f13ba136c0c9890e865307044f880d10f9626fc141899114522af2181c3e306b20d544bf899d0c9a0c0a0e0d7df0f821b7c325832900021a2c4f9879f137e0abc0e080bd2b420fda19ac6f52e910cbe38b86d726ad0cae18a8c0f0dfe1b1c4cf4329880e100432585e886370b9c17983f0862f1b5c34543158dc20c4e20084050a8e12ca017c407080600bc2fd430fa2d63b3a181c1d906050c1e023939e860b403c7ce96b5202900be2258021005e00a422080330806612cc2386808607101c200893a86030d9488642ff85ca160a17ec405080603dc26642ed861e1bfa16fc6612971041e08380d113a90b461d2834307c509462898250859b1134a4842c7848256ea13bc29d04ed0af635d947085570f3c96842a3808e103214fc7990ab10a6e2d1973284f70a5413d41c18f8a070214bc6d706690a3e235980881a31cac06841ff88d64b7a053c0a703fd0a06230923684eb164c53742618a2631ca12ed4172849095604f973484a31ad4a474219827e0bb20f6c03d2c41077e231850c83a300fc96141c9825247820dcccb72cb104c61ff90cc82131134a6540d1837200040e880d1087e0abc01a8109004206e400081d101a210fc55886dd24aa0c440ee82e3077e5e3c0e4866f026225cc4c489951352285413f81b70b42404a0e4c00103a20344558843f03720efc92a82e32f1e0c4408486dd080e100c30181df02631e8c4b58609141104260dc800103a2034455897d5087d034610c84f101a206e40848131123e072410c82af07ee06344a18385135a247c27181ec826307240dc97d5037207240e882af04a2495418886dd0262077e1308994826306e410c81c9055e495418886dd09c60e0c09881df0c1226920efc609106d04c6482895f01aa259a084c1c90372042409882af077e1a64a5a86dd07ee0944ad9815304ba077a098c109043207240dc80d10262256c15783bd07ee09d486081b907ee008412a887f017109d61b2817d2e8e16aa084c1c90372034409880210212256c1de82af0cf60fdc0c1818706ca095443f89430b463aa212ac0d103720fe418c897705c6074451f844b080656cc32c91fd0c1228ba084c1c90372042415783bf296a1b7433d82512b66317c0efc035004207744a28947129209544a541098372072408482af24aa0fdc18897d5073d072610c81b901a228dc1df84d704ea1bb4501828104fa0a3c4d381df296a26dc49e82b709e2246418780e7031a255ca9885770cba072404f826d0552264c4b881eb238d0a3e10c828f09e22462147c21901aa265a140c1b901a2074451b83bf176a))) (q (ReplayFast.packedGroup 6 0x23b44428811226e32343ec845507fe04d43179329256e4d141d788630b3a233424c84a124ae44dc38a8e35190e1864081926a90c7323471546ed91da221489b8c8d0dda1f6415f88630b3a3ebc9b0840518fe4d22431c6ed11da221464687d908aa0ffc7158509226e18bc30a88628ddb1bb47fd8745a8ca389a330c03d0b3a1982376c7d911021d146468e1111da22144089329256e0ebc1ff84550c5e1c5409a93450182014444587dd1046201c89b8207111e1674466849709321284ab185bd0c26183c37685ef24d51f56024814b044a0b2c3ea888f844a0b2c98a4881991a385c476888724b2467c71548798dce558a3a2cdfb0e8a3e6a431d3ad26c21774093849726a649ca430c61f0f7611bc32c844b07261d8428c97b503c91f6617487d8883f019420f470b8b2a1c2a427c71b1c65212eb418e109083219c9b3483f9ffa4edc6f3483b9e664edc6f14839816610ee6f494651e710a2e44588332add040e2ce87b681cb167409388ed111a20841eb81a911da2234410859d2b0603944418873111620cc7158d491a8a083ca4f961b020617cc2ce83d72b060a2c1d9843a906f519471848358452417a416c4331cba0fec59a48298b5a419a3f3d68320991ade35b8f468fc3097c41688a08fbf0d946f143a588de0e923ecd13d1c610a0614087bb0ed51f5e6f183651c551eee23787ba8a37146c22547c988e25df23e3c3650f691f161e594408f8751246fd47c1a89238c23dfc51d2e011eee28d862708951ee61b290828f6f1adcbf881768f6b512471547b3a89238ea3d6c06505d2397c53e96228f4f1154a33888724b257fc743478d808234f235bc73d30421ada3c4c2e91c611e0e17c82f303064a2a3bec5a10b2e3c523bdc61f26d11de695596788eef04f4b36440180ca58bc829851108de168ca6d84008ecf14442d1966927fe51dc97a4757a012161c8034745807e50aa399c2db027a2aba396c7592f4a3542391c67920d60f6c82e471b810a1444238844a8e2f16a43ac82430d26513432b97a50e27520c2a4470bab3a53c2380c88510d21b42377c5a10b2e458a375c75f17711b762d18511010a4a24225825127391b6e2888085263e12ac9ff85e108e202ea368c7650496351c0aa80392e5d1b3e2d0859720ad1b2e3b2815530c118ee119873d028a18ea345c5cf0d150d56442888d226e201c410853701ba0d540d446c985d240ba363c4552a111b16c0e80ba8d875c34a03956c8d83027c25cc27d01750826b118883230e462c439961b03de1bc422a94cf110e4964442913728d205a40b680652c5e02042ce83ff007e53e49da82b90412063425c46bd84da0ef235bc73d25511a7e07f97168d330f5cb55468bac460134b21467d88de15c4336467987ae4c8a336c46f29f64694225466181fe2efa319c72b2c1518be041944a8c071a3c301438f871e1d5a301c2410e9e52ba2f4c5710a450006000871a8bc300049be45d18002616a2e1c0012c1d07d600081f481f3000407c40ef800203ba2d7c001235516b600093bc8adb00042b64587800232120e7c001039d160e00093908aff0004aba4571800252ea2acc0012955152e0008c2e8a1b00049f7425d80020972273c00127a5121600091a088fb00043364451800245b2225c00108a100de000803688931474b9898188883522c9dd443f849a195220fc8dd26e1101e47685c7285d101612485dd06fd100e24f85308503187c1404401910623b2140c68d05010fce24b902287e3000497843378e4e0cda1f1c8ab101203721e4c5ed26010f162de931e877b1be4b7643b7847e54b21dac557299d0ec601f8688874f000402f8883110e4e541d39259088611bc33c871700ee080415887b12f910eb63ae985e875747242719562874f017c8c388732a425a64b0d43a58f0223ba1cdd3f127b50e4620f8768871f1134666438b8a22521a0cbc5a9032d0e263468d86870b0834903438387b20a321bfd563092e589432c81272ee50df60009351306a021c13684731a0646acc1994bb23fa503417a82e305de147c17e4379a8c655fa1bac14d23290dc6354852286d7600c1ec928e8687140418a84fe857700049d6824926c2177415e808500a6187cb26871b24e634949a397f9035e079215cc2b905761f62198cbc117b21e7c5ed432b879219f413c4329872257720f9c1f323f9065e3ac9715044648e435e844d300d05ce0b9846502724efa0c7ca6d032e064c0c78a4a862f022429092d2862b1b9446140e38a1244e206ec0e3000a03720fed455254907de00081f703fa00da10bc2a9042d0c4e61e91bf29e50c3600091e32b561e3a184c5c7110223b20e0c455038223b2181d4f323fa30f217ec18727b50bb61038e2285bf1184ac89431231605b497e42ddac821f5a168c20f041a405a15bc6f3056e1c4c3bc88fd11fe10d444f85ad097610742ff429fa8124482141c38b07e109ee116901c84ef08ccc0941f182aa32f20acc15b02b202641cc41e984924fa20e0d4570841041e0208b4081e30efc18e87b507e903b60f8868481a33c145518ef2806b15141ca916680670e2caa7400190f20002017c7e720e100a60a7887e80430b9c17983f8800307044f0802f137e27b407680d113de1ea400080f10f5a27c44df89ef06121ea401a8021005200cc0ce8197126625441e583a711d6) (q (ReplayFast.packedGroup 6 0x23b4442913724ae040c07083af19f6198471441c184ee09ea0b4c5050b1e4bbcabf40e181c220dc80280e188aa03840b49467110a221c43492592a964edc715416981c219841748e1682033ce489e8de081c304040b481c50382115420e820b28ce221c92c93b7110a201c89b981d00a238d4c0d8243024e02cc41f80490596071c6fa949d0be2003407084972ac61764ac682db17ba1a4c1578df707b62f0a0e3c5ad306a18cc6f841c1838a05a415f80510202082c22a841d0b3a519c442888b110e201c411883324b24edc1048e350052097c82e8145059601240e08e47059217c4007800d01c2125cab185bd2b1a17640e382db17ba2f4434d864b0f962f7c1ac8bc2838332242d685af1c86147c29081c12045097e0288029040e5694714420980a21b146f2825f1bcd07163308e10838350349894169841623b4442913724ae16743db816928ca07043a2981d1c5107062e3859d11da222c3ee8833110a208c92b8229040e4c6c09f840722fe0c2414680070c2657f439d872f0c321bc41ee82b509325a4c37f4169a8923842080c20b02d204040e28209063607041d3940b2d4a39621d3d117227a39f218dc169020207141048065041616b4b179113227a39e2104c7e722290716032949d0f5a1154a33888510d20194b17820b038a0824aa582dfa10616b472d41c588aa519c442886900ca58bc10586c90b5a4d9c816410182d20194105805102020b7c18d90a1074e6074c0d8127038a527473e41c580920194a05960501fe083487b87e50596201c41192e501ba004c24b8dbb03890e9e080831b00ca527486d8c8d1cf90d56b0280ff041a1f949728823112d0c6e105816902024e9485085ad213d0b7e08081690416413416f904b0b5a413ca058e1c85bf0194b8687ff24b2521470e41c180ca58bca4e904b0b5a413a080c16900ca082c22a934d28ce58bca4e888310e6538caa386f10be6070410482df04fa607418d81011ca50c6ec0e827d03820194a4e810120e616b483a41019106461c8c5816d02021f8472842df91160704104883300ca0b7c1648065293a014410395a5215a00a483b42df8382082436088291c890406441808100ca0ffc02482b9027e461c2ce835502020b7a0e0c065293a402c80485ad200d05a6032845511da6044b17949d110a220ca589791038205b40b49257100e208c12b85ed0be60c6c1d3868b0faa1b1c88b91130a861f5a3ead68720551a2e03281c10be623b44428823100e60440b4816d2f2252c4441949d2c5e1a2c13e80df0fa91a2e03281c10bda52c412b88ed110a495ca4e962f0faa1a2c84090850faf18ac6b08615106a45fa3eac4552d0e385a1d3c31b00ca07042f9979111da22144118807302205a40b694b111065274b1797d1074e38742a1c27d01bd0e9e105981d04fa01940e085f311da2214411880724ae44dcc08816902da5e44a588883293a58bc08180df1ff90c6e48388ec85935274723425f840e1f52105c82d0416224405994491bbd082ea24820b00ca0c6c41687d92c5e382412f949d1c19097e63f82bf0c561154b4387d71c01082ea248065063620b42a1820b2c5e23b4a4e9811110a220ca58979103823eac1d98169100e208c2f980de8417019418d882d0a861974b1788ed3022221444194b12f2207041d98169100e208c2f98df901bf1bcc8c3806501020ffc02485c70572097c16f882b02020b24105889f038a004c45f80de86370c6c448882d01663c7a18dc84f105a1f6418d83a711364c0ca058ff8913744f4a058fd4874f0c6c42782bf105a1f641d38d1d007a03fc89e97171fa61f5c7fa431b9122213c02f882d0fb20c6c01e948501fe44f4a0587e51faa3eac403882300a24c7c10683b70b7a3f2c44cc2cb2ea6225e00981c48637213c15f882d0fb202141d38fa91a3a012410693b7227a54a492c8fd31fea221c18d8d1b254a54f49ff43a79122213c41687d9010a090c34785870c3e60d4670803d01fe0e9cb8b92a51fed22462a1882d1f59213e6fd882da89220b44bd884b8166378a416c5431c4d1f5e943831a8fa30d9482f47c38c4a1d8a3b3c5cd1a791c4671d8e1300965a942e68e471a7a161c72146db952a3d7a2a1c7c30a86512436d845508f2220c8c388851022495c3ec941519da1c44ad8931f0b7a38a411686370c2a213c6f1471188aa11e4442925710225054a24827d01763844719822922fe185438d46dba8921b6a36ec20f2d651b6e22a85432d0e3ebc4bd862b04fa1f5a2a3c27d04365ecc70b82071059150e6468dfb0fb21b7436d827d057a38d218dd31f010a346c3dd8711097a1d9a15ed5b100a24eb49b085dd04920af42a1854726621bd437b831b0cb6187c3e8869a8db71b743ec897b0db6546c6f98e81263e1c6c2d993f9262e4ffa36dc7d92a3609f436d8e328dbb09f43ec845512f6212c44887b91c56546c15f804b299a125c36e453f8c3e14fc2d746dd810a38cc23885871dc21bac36e48919ea61f64ad8804f010a09247a4841d2a3609f422a804b2c6653342de849711224e2c110844d292e1c8c1fb869b182217c47aa48918b0e3d42447c4552106499489e8e2091033784b418de89097212c71547d9875e1f0238ad2b108951bb616d8b04875f1f0c1d780b31a7e19846f143af875e198471343af875e32346fd43af8dda) (ReplayFast.packedGroup 6 0x1de02f803300ee184e30990ce80ef083c84a803d00ee1f94434936720f90c0601983011e9a088c0198ec721320aeeb128473010e014c35d85dd26c2187c99c8c3f271a49cc245868d0ae21dacbfc8cfb003e079429181ad05760b9c10f4543956a0792180c52f00be00cc1808f851ede150c7ad454785de47f4506430180be00cc2a38301044611cc04380330582187c2258619212a17ce01985f30c25186630f93ad0d1a545c3a38d1729f61954ac0851f02b5184e83490ba8be74eb4093805f0066150c888948501fe17c63f492bb0921151e76b8ee71dfe150e24f934a8a5f00cc717451b8066374c72b8e73009e4d9c68b802910da39dc70291b10b3e59ca24cc7f129a238c2019cc7927f600ca22ad5ef1d010eb62d483ac87bb0f74713443f8c3e338421dc473279616ba203c6232441101665795b688034ecc71a43dd845638a21e2c1f527b50ed62538414875f076c9c343a78276331a1accb450d7d00ce01994491b950c6e0258da88613187c346868084f7091c13d42eda506138c9b042e98d1a1dea16fc58f2dd50b2600e9548856b188c28d429f8c425ab20fbc1f7308d06fe11281be85135034209427b8d1a3bb20c4c5a9031109de0229838841731ec6c38df684131734b1941efa30e21cc1da943083b308c47a341d38182107a0e2c773288105b630f843e8207539c66e41018e5644dc29740e58e8e1f3a071c16701c5037e30f92bc8143089c022859b308100ce050803301be013c08040df8066071407280df020602cc6fa96a51bc1040e89e81c481bf03940e2841d02da082c05080df0866040c032949d2c5e44f47438e830dd6168cba08e230e66394a072c1c502da040c01980a1016603940ec823f03a644f46f941d981ca0284019816d041602cc081975d1ea503960e280a102da082c28b810300660194b1781d9047e0edc0e9803901ca1a24aa58e8108de5c720ecc41d02da071410580330142037c21981032eba41d41fd80e50b9a04f456641c5814200cc06f816d0206082c41c8517038a07643ff943102c6047c00e981b1ffe0a7c72e41d9a4b221dcaca96051cbd071603281c5047e0edc00e80390ee2058ca1887ff24b2074c9d78e5c83a71d94c1a41c5aeba420a0b6c0a102a2082a081c4552d0e18ac06f83fb020620e4019410391da220c43980a10416145c01980df083a10ccc0894e302c617b408f801d013a0a9c150979881bf00cc050805101be040611d95af0415037e050803300a20edc105851702a256bc6e480b304464c7c2de91d901be038625590ed0b520e442a740df806609f422a88ed110a220c4439257100e208c8c3887324b2214441d806529626044bc895912e1a538cb0281ef02da037c70840a7845a41b2019c0e1014e02841058151010a00cc08093ad0e2244f4a0590c282030404019c0a10416054428b8103083a028405d820b02a258940708cb7038a56c401941c581c2029c0e28e4521be502480c41c58142038498f85bd04160544b128223014e512447692ed1c8d038605397d10142082c28b80e10b5e51246f240e181c2040605397b30f650386050820b02a2145c08180a104160544b128051014e32dc28b808501760384b388473250e112c98f81cd006e033495894491911029e05380a10416054408093ad0f8e02ea080c0a70202028410581510a2e071410d81d31b821a6a0e9c41d08660284105815108aa2b3c59c82070412083c2f88e17027a30dca838e152b1a125c125970e838b029c080841d0a8e086c2199276814f0404050820b196e054420e962501760714ad893ad00674c7c0ec81d32b1a4a1c28b84ab25e643b42a785a909e213bc019876924ce0c9435680a72cb50716050820b02a2145c08181010142082c98f821b02a2589411185170d2e0714a81980b153210448768b4309e2034c52f41c58142082c080931f0b7a0544b1282230a2e0214476888524ae214431b863d04121854395980b2b4e112a080c20b017602840a88101275a0d940e287b482030714050820b0a2e107408085af2892151a080c20b0142071413b85ad2fa2054428b8dc11102040402f913d1ef21c2c7b94277afa21154447968708750716050820b02a20714050820b02a25894111851708aa02ecb3880e12b6209ec13b858d21d909ee28b808508e6112c30a81512c4a088c23c888524ae0f1431b4277a0ea0f5c23f888b111a20cc410828904ae45bc12fc163027a4b3a070c0a10416145c0428151017611cc22586252c4a093c98f931701c1082610782ec838b145c081c4ab1b1d039620080a081c34fe4b0b40a18f82028407080e5075e08640818661016637a2081c4550b3a11dc4418873230e5c34aca87ad0cc20b7a072c0a108aa1ed4b4b878881c302840708103075e5f4405d8219009e1ee49d680290cc238ec0728e488207028422a968710c6417a050c103057e038422a81c50166167423b83af110a44dc33080a11be631ec0e3d36126921012050c4550b3a11dc44188730cc2461c4429137057e5c3403280a12a8e56540b184b5038e4ee49b08405194a4d220e3ccfb057e02143d38ca11d0214743dd848508de19cc2c583ab238612dc0668124838b040c15f80e108aa0ebc2ce9467110a44dc09f8661017607142ee9361250610141d5849709a24d24a299343193907163308e348207)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x59440092bb03de425a126cdbd0be104ce02181330a2e16bc05d420385b61ba43af854e826700cc8318033200636f42f88033083a04cc0aa8d4700a2086c2f98433152604a47d94133806641c4717805f040a3ecc0608133059603fc97241ef8eee42720e2c24b2b6d05d6329840f0a9105261268ce081871d94b1f840f0ca501de43e807681231eec336407788e6058c05581c50acd012602293c080871cec024807701221b043d993b929a21fbc061846f0085030e347861f2729010ea6887f324b200cc1aa87c729a21fe406187ef010257e4021846100ca05249df81750a0a461c8c583b30fe649641ff82b90066386c69a919d266e07bc10882030bde440c8d987db0d9a1c3421a4355806639c49db904280930244bef80770f5e4ee4032846100660d543bd8665048601249a846658cca3a9a024c06508c200cc02486651d4e3814689808501fe60ccb8b8fe686ab4ee403280330b5a1bc40288243303a606c9a89071024e16f403280330e8a0b2c717804906a91d1670d95a920851bc66e995a91e0118660328033278e33b47f34535813e02d2140c0650066461c9ca93c708de3c02048c7a70f5e01dc29a806500660244042824326a260d436f82810de2395cad4910a8a6b1a3c03284610c3e00cc29a86191cae40a40248665041a3f34a9485ad22151866019861908de1bc6a0894271ce114d6120868f00ca118430f80330122013c9d68029306a1d14093872b0de1024677394111ba501de3d6862b00ee00cc3da90710a6a4ee404880331e7a1ee46f640918f5a14d49dc862b00ee00cc3da9071029a5f7c20e837d044602443f992590f821f1e9db8e2e8f83517c70d42fd8d1e11cc136861f29f6340c04398330506151c8fe82f505c60bf23dcc2312ec50d6e30f93390caa1964346835a8a6b1eb436080331eb616bc281862b00ee1ed4838814d29a21fcc3fa9259236238fc9db90130bba4d8424b85350e561ce4a80906a8f6b1eb4bef8033083a1ebc120837d1e991ece01990628f5f00cc36090628f5b18ac03b87a780664dd4a2f8e568f134f1c84b477b8cca3e8a378c0330c321bc423788528e8b00a43328fcc8e7700cc84a46c18d821cea2a1c2ff147a150a39dc62b00ee1c2e04592a08dff31b431e46c997160a1460c928d18351aa684b9095284e41f2339c5230b72124c01b463dadd2148c35485e68c6f1ebca564619a72a2102297d3d10d09149e2a391e286e3194c2b883710ed501de03b863c8a373dcc8348df089ef3ce48348de089d71a34326972885d74d9c43691b123be219c8c2849f0096509c55b8f870b5a3c9a141c089102e112a03bc0770ce50876b08905c8233122c24784f680ef01dc05985f080ef01dc2f8828309d6146c08c841d05d6086c01990710c3e17cc10e95632392194c37082db09d22d542f6852700be459c54c852f276e1f8c439842108ba18642d6802e8c33052c8a1452f82964102293d0711cde386c165814b22ce2a3210ec41d05d611cc30f94fb006641c402885af0bb2194447782db2386026410e802f0d91087610e881686b715c43b542eb88e6187ca7d85af2c4a19540ad881705d62b1c8fe80a90d0904662d7803320e2187c34681190c9e1934ab191c9075613a425782db07ee086c01990710a4e18dc04c83f7006641c429782cb162e2a341ad8b1e8a5f4104824814b0b3e2b52293ce3f1c3639dc165820707b22c5a08cc0512672589416d83f702b6148408c876b16e1146e12482ba89d70a0c30f8473010e00cc20e824b1a2e13aca7d8655295e23bc2a385710f1e354cc1944ebafbe092c14182bb0436014443f8d170b5e021c019852f0c6e2c2428d864b071a558c1d58b0709d62c340cf8a588a37359458984111616146c58685272129146e30f85ab09de60cc2b68b11162a36e2141c5af0c3e11cc019841d0a3641c438586190866086c37f8e2f0e7618dc4749167152600bc290833316460d041a3834f16522c6459e831105051cee10d80871c5e18dc39d86510ae21dac36b94f28c3316bc30f8473010e092432a94af0582176c2b886190ed51c2e28d8033083a1a3438584330dfe193c2f9873b84362cf410d907107ee459c549835b16511cce2dc872f806e1c4624980ce8e171a34124921b08661c8c5c1451b8c3e00cc20e824b1a2e10cc37f804f275a146c9398b910ec20e4c00f81e50e0e16dc5cb860517251bfe10d8b090be718dc717451bafbe345c0198cfb0a3617cc8678da722923f9418080ff07c207248a1451b8066146c73746f1893e535c9b346c995362a3c1a48a8c8d8f418c345c225200518de107820d202517c60198ec6860316bc0008b6a80ef088c019841d00ee17c418086371f125f7c019861f0d1e4d44c1a85bd0bb2174c74780852c4a19f40938f851bda3cf47c380ff007a4edc10685930fca069c403882302ce3c9cc0e889920e118debef80b31e060df668186f906f90c0603b85f100660c047c4822326a216f40198f6f1bda3cf402f86368be300cc34593b91f124ee42f8468b860200cc7c28f6f20d237b22f8c0b31e050c0601980b31dce5d946e94077860201dc29785f10ce700cc84c45f18066418c11180331d8e5894093803d0ce6089483890951a2e202c07f85f1213919ce01990028c7b00cc7a64077806601dc7174637841a18ce0208ea10819) (ReplayFast.packedGroup 6 0x42fca0697108f4f01dc0ec80870b0e0b4416e87a70b7a191484047ada81a191216ec0870b0e4e8c83341d9857e07fc16e98052be6115c01f81d91af90b7615f81ff0d1e0b7427c85bd300a08343d395f303b11e9e9c093828b07161c015846b0c3e53eca2086850f0a17d4375835889f3161c016802b08d6187ca7d86530ebe1d34674835885bb601483998490fe6496401f820d29f23d420ffc46b0c3e1a3ca7d80871a0609b42d785f523a2144c2c1929526f207fc36c8657054a16a416e407780ee13e470847778a0a163c3bb44f980ee13e4802477b910a1fc487744f980ee13e4759477788d61a3c13691d12882058c3b9877689f313e403b8043200113e627c80bc8c73083c30744f9816a51fc13691d102c61fd495d859d2b3d064622b948080ef13e403b8e3081431a3c235863880ef14d405e807703221d9c27c80a11e9e1a3c235861f010e09b48e8944102c61dcc83f938d0a06165c3bbc457246a11da3b3c0450ecd064603b80450eee116c02c820d235a4fb45b19259110e0644aa1477780ee13e405080bd0eee0834235861f0d1e53ec15f877b0f4e04e47b847a78d1e11ac30f808704da35048e8944102fa15f49c691192f121e96b6692a48ef711ac30f868f29f60afc7c69113010e09b4681938d23a217d4281816302762d847f6843106f91ddeaa585cd10d64ec444392a5213e3d3c1368d4123a205f4bec463984da16bc8e8857d28811586c018f7889f301dc0228d4b28f901de03b8ec886fb0a0c290935e864312d42b0407786fa02846e580bd041a4e9c043846b057e187c347826d1a0601dc8e886870bf213e44068eeb0aee1e049f8817d0b3a3bc475198030a1204bc5a5888505520c8489b8c0718a61e9429944f98796058c9c6857d23c616741639073028a03fc0d3437d816e372c1be84f9007e1a2474744f9abe63a421becdcb014211ac30f868f29f60afc1be95f302723a621becdcb2afe221c92c803f041a0bf6a7c8e8e8273233c21880190046217a050c0a10086422a050c40f014202f409c80df04da010c17e907b26fe13e402b908d02fa45ba17ec2bf0b3a1a3c23980870c3e4e341be82fd0a06088c329872b236904e603b80df808638b203bc5050b1e115c136868f0e8a015cabf916f00ee220a050c04302721ddc0508e652b0e3dea050c043014218e4ac38f7d2b5a1fc444291bd3006095c06f8f828c7356b423ac7f119b902866f580a11cda56b43f888852afe399c31c80de8273010c3d380430eee1dec3d6804500861ecc10681391eb25b747df4139841a010c15f847519c63df47928d01027214243f88b61110a058cc0187af1f0511d6106847527d91ece02182bf1cce380c6498deb1c7a142466f845b0fe2221489c81630f5e58b473647af999a037c1488d248f5b010c3d38043008a55fc44288870fe2496466f8dfb19363c923bdc77b008616b473395f31ef91dee021877b0f4f3994af98f7a8f1301643a2477b808655fc44392591c5a29747a547779d2657cc6e8474586f246b239dc4571b851c3602685cd11811bc691d828f098e1cca360c04d0d5b591c99e46a3974e5712339c2cb027a2ab2332c5a10b2e44ea30cc8ad2add17c6800906f044a418220ed001083a3b122f7c68d0c3e42d423586ff0ca61d1c2bfc6730a46123c82c4487890e234c201456b893e2eba104c45b008e082229eccf7202208ac80f44f98b9a4ec4845847582723ec2230d1fd0cfd1076118906e881f010c76243ff8b221414975430785d233842de8223060d0ece442913705bd0d56282814b08e90a0630f846f1a4a112a099c5712401019632d948b28b1012628b85ae808704cc02480b3010a1a3c019861f008635b42ac975d1e9a00cc03286190ffa1ffc4089259290a34da024c1330d1e00cc20e861f009208f41aa82811d2a021c13684732882010c670857f0a8e4d3a140c033026601241aa8cc5047a5f7c347861f008635b4670934f16ea41c478385d50bb61d348f992d50ab23c041ed828102de166440c81a5024e15acbd4435582661a3c30f8355006604cc02493b9269e16f4b8493b120f90126099868f0c3e01241aacd6d00850b5e16b902929c2410216bc04528fa4252126d6510cb50126021803300923b1a0e9c5992c55012602480890c3e145c2d7855900665294b8481d31e7a011404987f324b24edc6f641d38066074c3f7809319fa011470d41d380ca00cc8c38788809300cc83880491d4e3e8c118804510aa024c3f99259276e3812024c0430c3e01242ac851108de00cc83881330d1e3b1c09b94a502ae080c491892705220a94a20892f107a0cf44954049806641c442a8ec7083a04ccbef8033294a01247a682b90499012601981d30092410a15cc68f04da11cca2085af010e187c17e82e90ca60c3429e83cb083600648b7424da0fa551480141d3883e45e40029362826700cc30f8133049a02149d68249009e049c02195af2a5a156467090710582074c6898fc11fce3fac0f7859909f23c9a0e9c133049a0b04021804f049254b467083f700661c8c30f80850ab256bc0e990710df60be417382f30d461ab437b8dab030e0b5c46d816715e22bb41a28af283a704cc12693ad0086013c124952d19c200cc838861f010a156409381d31e9a07be2d795770a7d074e01981ef03a643420f7c03319da)) (q (ReplayFast.packedGroup 6 0x116c64041739ee205a47b9416d857e0214235861f0d1e53ec12193ab289a15c432a86df0ed60a04204863d0c3e1a3c12186550b7a00fc2068867230e0afc042846b29f64eaca2686df0166140c6b485b10d0a095c0a48c991e9d0526395856a80931a3c235826d01424744a2083cb2959008e01180492005008e02480430046422209bc057085d028e6b493aa804705b401180a3300a02dc024802302e6354c2d785130a2a4e9c3d640a3814602dc02480230aea028c23581731f66187c34794fb2fbe08248388231008a04dc04987ef03463d32051c023014616bc2898515274e5f7c3d640a3809241c41188045004615d40518e571b023f3410681ff2176336c3fb88330706052488841a3a2f2425a011c023017905ce02480a320f9008e02480231d8d05b60248ec6804701240118e2e80ef10c40b640238092028c022846b0c3e1a3ca7d97df00ee088c1189071034605cc83e93510c0660cca19940d0056008c264923b082212520b9c61f0d1e53ecbef907d26a20a0c7d990951e9a425c02c817283471a3c235826d23a2510405083cb2ca260d203bc0a300ee02d20b6c46b0c3e53ec0448283271a194c20b841300321b8421585f51ad1039e1be938c80ef0124347846b04da51048e883cb02c6340c2fa808701420834022808f0fee1fbc3f987f5104e21f492c92bb2362587c8d6800f104a16f42e585c10d1e01dc120824c80ef1dcc30f868f29f65f7c0219071028201dc9c6830d26a2194c3a982a11ad2057454c4077a212360c88585931ab201dc28284830ac9028e0248ec702da012405180e7300a41c41188226814701240518ec682db012471740e7aa9621c43fc95ad20c5028e02484092a9621c43fc82d680ef14142c9960b0aca068c39580e70976196c44e8241086a1cc483840498086028c0b68eb51c3234c403b82bf0092409c10590112b0e3cec04385af0b0e14542899039281a115c17482fd207d082e75a803b057e601420e820b2dca3cea105c0870b0e0ae2024c043014605b470c8eb5007601dc30f840908660124808821b041e561c59c89631e761a342c38473207e40e42ca811108ae43e459988851b86049c2e1886904465cba024ceb5300a1074a1a8f3b010e01242c38fa11a4640e20b6c0a31d66028c70880a300ee082c0b680b700760afc04393a70b5e161c28a8513074e1a34183822306b21d94b0e8ffe860f00ec15f87ad060d0e9e2d785130a2a021c2c393a7057e19741d3940d060e088c2028aa0874f187c3d34307afc240b20b6c0770146082c05b803b057e187c043858702da1a3418383a704465c442de840f8d9e36a21d3c03b1afa115c80343078b0e00ec183835995560d6422b8595071304ec87c4359a02e08ac839430780764a4c6be87f708ae20cc80b82d120e60e0c82b416d810e161c9d3846b0c3e4e840b685bd054621c43fc95230446195c21f85f52529082e23582bf0c3e1a3cc0294fb060e0d641118ce1306a4d443af874d2c7208242e9940d04164b54254802b00365f2c24a8423141a56f21acc46b0c3e1a3ca7d82bf03fe4a4c3f787f1230e22141ac82090712326412b86850bea082c00d940287130afc7a0811107123d121acc307057e07fc34785751e723e7c64c953f04ae160c8164307857e07fcc02868f0aea11ac30f8409060e088cc1a93510ebe16f42f382a3276216c44338685230e095c64c8f1d026e3cda183c2bf03fe60143478575252650d43f987f11e3a3cdc4358885026e0a8c18385bd1e8a13e40888f4083b305bc0a081d28147028c02181d91c590b761ec85952521082e235861f27564de42ec92d484136014347861f0b0e144427c8583005617642e995b906b107660518dcb03b202dc0ec804500ee15d405182bf0d1e601410483a72e560b7422b846b0c3e1a3ca7d98050aea0afc04792630fde1654207853d041637fc8bc453d8712383a207cde91c02559472443a788d6187ca7d85870a2213e42c1802b2b7238ac2ec85d306b30d643a6969a85bb60146f8972b2dc90826c02804504124cf46ef8de710e21fe4a9c41d980ee15d405182bf010e4e9c2d781ff0b0e140c28a851303b20b7422b82bf04ee38eca0682e920d60bf62ca83a685bb01dc15f81ff014615d404385870b5e140c3b381d99c8638248de825723a2058c89c40a383b2103c29e80b70a7a0b74051807703b211ac30f868f29f6115c2ba803f057e08343d783890f660444443925905f91ece74e96911d611ebe74896911d4514f603b82bf03fe02f216ed7c101470b740ec8077016e0afc347820d1d1e116c02c803f29f21f8c8c380a304ae160c76542dd83b201dc04385871d9507660ec807700860b7422b87670f6614f42d782772be63d6229ec2bf0f5e09dc111853d1ade42e43b2961c8f67115c01f9805083a165c93142dd83b201dc16e80b70086021c2d780490b0e140c7ee90c92b5a46f49c287ef04ae015c8c2932122dd0b7616e81d9007e01dc15f8043300a107494987f324b21ecc10694f91e951ece04385870572440216ec1d900ee010c3d982dd016d1ecec02841d044f553494941d980ee076405b807703b2089c22b85af057e4e9c3b382770f5e088c67b87652c3a417a3d7c03f1af91e9e329876502d9089e03b85af0a2614540438587057e4e9c0ec861f05ba1e9c111822719ee) (q (ReplayFast.packedGroup 6 0x399c3608e552afe0144442802910225054701411d804601dc68b81112502047473c955b1cb20144014951b1c0d04760118077057e037c088836b1a2e4a0408e86c11c550476aad8e5a8223008c03b8d17008605b408e912f226a04441c2c88724b242da194c0ff00b2460208ec16d004601dc021811d00a200a4846951b1f6104760b6803f004601dc68b804308660ca410d811d040a16ac2ce8b328653092c05993510b7a0ca43c68f6d06e305bca34416d804601dc15f80df02da0dae05d8149886201ac0288029010a05249d5416d804601dc68b82bf01be05b4720810b06b3082423f41bd8b42556a0b6c02300ee345c2d58d170b3a0afc06f80852756187c10d816d041a0d640de86ff029e04fc54b41bd84962c3432c8b49037a2c6caef8b2b07c2421a1acd06b04174a94104c0ff26e505b62ce803f2a3d037e04293ab08d6345c125861f0d1e180c9a8983529f64f2c3b085f50bce35a435f805109160824212950c80ef01dc06f802302da082c1a9c2bf01760a0630f808508de112c3dd868f048653ec140420b82da01dc021820a869f0eccabf420b8416422a1a0cf7d28da3f72194c80d2201082e7a58789211905b603b80431c5a008c03b8043211641bc0599061040a17c41eb859d2521047686390b90d5a432203bc16d01760474afd816d00ee04741058e31057e093423596a30bda0874112820706d61c34730424d8d1a093210ece3b009a17342ce8da8841739342ce955b2bf639220e1cb0f164e026454c834706820d3c58e8b2d16b20c44194411d82da047405d41b180d6082a0b9c61f0d1a23a496c411d804601ac04293ab023a05cc02881b082e705b403b8353023a008c0b6821b00ee070c0b9420b993e135c2174173a5020fdc2d58172838702149d586ff00d61a3410585ee823b4e9c23582bf0046187c0e1802302da086c03b811d25020fdc2d5872316565bfc10e8359044a05145c28099287d047601182bf00ee05b410d8227023a0d4eb7f820706b1089e346861f11d2008c04293ab274e01ac23595170caa1d4c6b485b12af2544c340868509ba1ec4113411d8d1a187c04293ab0a3e086c15f8099023a194c1a9931d0a5238c208ec08527560264346861f0ca21d4c08e4353810a4eac04c868d0c3e147c10d93a700d60afc329931d06a6135ca898d690dce2c7454c80d716850d6671d86c11c850d4e10d8b38861b4e4c3f5428185020ae2184d3ab036310c40a4c46b0de101de0a481b12bf601da183d677274e11ac2fc8671073501de01181b100ee0c1c996864d02b65892183c023010a4eac03b806b00a2082423587210c3e612c2dc873301f20b5e218955c841311ac2bf41b182da008c04293ab00ee01ac10d93a708d60afc32e82090d1a06c4b3b80010a325a8c0ad83f7166217b42fc85f50ce219bca00839b0d7e4744172856f019e5f0c04b8703041a0b4494297b085a32a445478a9d15160cfc56c868284630fdc3918a9083630824346816d043606c2104c16d004602149d58077057e187c104808527561bfc118820b812e522a104c001049a0ae4111820b04125ec215cc65524225132105c21b041509be04c8a98849b008c042846b0c3e1e0418485f501221d4c32986d92f2d08c60358085275611ac30f86ff0bde0dc20e1c283265901de0b6807704361a340118085275614740d8c5ab07ee083408581738e462caa03bc077029305b405d407782da187c15f8173043616f403b814903861b7c372865704460e14106852d0361070e011806b02da02149d5846b0c3e53ec15f8173043616f403b8149024e14746b485b12af2544c50686850d02134426f84d7098e0c3426e93f305b60c943d8865704460e141068529036304f4871417380460afc0b6814908d6187ca7d80852756194c0b981b11ad21b84371821b041a2d0c06b8b1c82e7187c0118653024e02149d5851d02da0afc08e87530dc616ac1fb821b041a2cb45a58b1d06a65cf20a4c46b0c3e53ec01180852756148428e816d0a060afc0e18655289a16f436f872b2422086c6b485b1141a1a143408257065e1ec4113817302920e1499d8f67044a3d72113c06b2af209bca8984df098e0bec16d83248387008c0b681c3252e082e04c820d1531070e0e1802308d6187ca7d8085275605b415f8653036235a4371821b01322b7a104c5cd070906c623585f50b7606c429741c3804602149d5816d057e187c04c81c30ca20474371821b15bd047623594fb0a421dac6b488e90bea16ec4598685006202ac08e41c3804602149d580990446187c0b68653252e070c7208a98838714742de803f041255fc4428823041a070c3a2420985a22a620b6c02302da0afc07b808508d6187c34794fb04864eaca2685710caa1b7c3b58281041218f404293ab057e11ac30f868f29f6090ca2685710caa1b7c3b582810a46122c0d14209824e195428182bf050638ac32a85bd009a082469e8e7884131674a72416d80460afc07b812702d903de042846b0c3e1a3ca7d8243275651342b886550dbe1dac14080b33036589493880190c7a1b7c23594fb1ad216c4a898a0d1166318407b811c82db008c04293ab057e11ac30f868f29f6090ca2685710caa1b7c3b5828101661cac0b6817303ff148c24586ff034710c4a8641738c3e53ec15f82831ad216c4342825702e6) (ReplayFast.packedGroup 6 0x92cb8885bd2a5a014401c8d17010a161c3328da920f50b760218111004601dc17482dd01750ba6021802300ee044415f82e908ae499483d8d4f07e10ba60118077022202142c3804321190b76042858701665d741218ce10cca38b401f820d068254a408ed3d51e49044601180770c3e48f40428587022204741258d172a5a5c4401c80510b7a0b7422b96332a363e7a16ec40f205905b680b93d51f3904760888e110222008c03b862b023a05b44328ffe82db115c30f923d057e03dc7fd804108f258cc44685bd10420ba47fe8f9b201a1654b3c411d810a1d5a088c02300ee044408e861f049654b40288085247a161c0b68227a102546c70041c39c86546c6fe411d844e008c04293ab0c3e01dc91e82bf01ee044419b821b0b0e38a41128207023a070c3468207044a05b472d82dd1cc1089e0118077057e03dc0888e2682db499422b8e328223008c03b816d0221082e268842e82db187c125952d00a2345c91e80850b0e05b4840951b1f5d05b6aa5926510d6115c44392a521550476011886500ed0446011807710ca008c0428077057e03dc2c38111041a047482f816d044a41b20b6c16d051642020b6d0792e461aac948411d841a00fc2e692072c66115c839822520cd044601180852756187c03b923d066e0afc07b821b0b0e1a346708223041a070c83985a90b2e2d2a07bc085275611ac2c3861f0d1e090cc1a94fb19c24a542fa93ca80ef008c021807701ee044481b8d17207e166c698824b057e021430f9803110a44dc408886926ce409c028837f005260cc7d094152071044601180f71a2e01dc15f820b02223874712859b0176387404293ab0a06092c9a880df02da16f470b813f090d04461058077004603dc05d80852756140c12582bf306a037c0b681110e5616b400c887f024e047479f92471f49082e03b802301ee0afc1058e1d0b3a089c2d6836b1bf25ad470b42279c3a04fc70f9023093e052470b420b804603dc05980771a2e089cb7f820b20a1089e0118077057e02cc07b93a7010a4eac235824b0c3e167423f8227111616b43dd836b0a321f74b5183050bda17d4107860f0d7e16f41a9c7610cb1089e01180f700ee167405993a708d6092c30f847f110a089c168c20f06b10ae692c96ae844f21a489b82bf202e4d9c9ea900f1f3a0a0c1bf40f7808601dc07b9000837b1c9c19940f7837a008c1a980f6837b01dc70882bf01ee0934011808527564e9c14085190f7611ac03b81bd0572089c80242b9810a0144a06835a844f01dc07b8023057e093430f80850f764eac2d6828104360cdc0de82b907ee4e9c28c846b0cba5a8c2fa86710cde0c1c35f91d10ade1c0c0ad8227041e04fc1684227a01e41743c38f9c837b40141118ffb041e1674391929081ef03dc03b8e1081ef01dc80280f7037a089c05d80232c4a049c04293ab0a0601dcc1a872b0b3a14cc8d888890839089e01180f7037a5894042846b00a20d6c15f861f274e0a0c0ad41bd80ee401430f846b0046090c1d988750436088c07b8077010a4eac1138405066e06f420ed57f08f2116c7a04405810a4eac15f83a6837b083c44588831066461c80381bd2a7e3e6a0decf37037a1a340e143b380ee008c07b859d0486089c107822308fe222c446883310420a1c12b91d102c6567a1d3c8172659089e82e90170296087681181a3892e068a07bc077200a008c03b80f701760874011807701ee086c7ff82bf00820e9c2c7859b20e6415c3c382271f4d0e9e24f8db0843b008c03b80f70446087481090152dfe412c145c457051611e21c1c03d301906f679a8f37037a3d1210ec023044601dc07b859d101a403c80e820f0c3106f6107838281ef02149d58503057e02cc12180f726a260d409385bd0e560474815878d20950476b4684f680ef010c03b8e2d00ee010c845838524d9044630f808508de112c125868f306a1d8433e85f52ec2544a03bc11d057e01dc088836b0046345c10e8e7f037a396210ec023057e01dc088836b023a0e9c05d802300ee044415f836b023a0e9c125861f010a11bc22585190f764e9cb51859d0bda17d410e86bf0ec235942de847f11161f74103860e874f0afc125861f010a11bc22585030b5a345c34780b3306a1cac3b0867d0bea1a1434082570ada15e42be842f0032015cc0d8127074e39fc7038def0b42059457e43a78b3a14cc45388ab230e21aca90954b1bd1047615f8077022204741b5c023049605b4afd80ba82db187c042846f08961464347935129f6141a08ec16d0176008c03b824b1a2e044408e816d1c82187c042846f089614643dd82bf274e5a8c2f685f50d7e1d846b285bd0c1e22f43ee88691116552c23f8793223105b608e80230c3e0214088846f08961eec03b824b057e1a3c05998350ec219b42fa86850d02095c2bc951300ae46b43f287e310d2461caa595211ee10476011811100ee047405d802300ee044408e821b0c3e0214237844b0a321eec68b824b057e4e9cb3b96a30bda17d435f87610cae3594338866f0b7a4c7436c91d10af615bc10684fb01f6466403e8b2f0fd641ac3ee8638823b187c042846f089614643dd8d1704960afc34780b326a260d4a7d85bd0ec21afc2fa86850d02095c2bc951300ae08348d686330fc649648c388872a421582088c02300ee010c088811d1cca)))) (q (q (ReplayFast.packedGroup 6 0x52639585bd23ee0c8c0a4824d8b4216641984149830a04466038afd032629da018c02329aa11ac30f868f29f65f7c9a785db014600bc1238d070a0e044427b861f0d1e11ac011934f29f65f7c018411180464d3c2de802f048e341c9dc81490a0e008cbef846b0c3e1a3ca7d934f005e00c6301958113964eac249846b0c3e1a3ca7d97df0046093408880308a0f008c347934f005e091c68395b500610ffe72b8e7107fe39ba27cc8d90e0e007a27bd7bf02763ac2254c3c32ce912465c58309165e1094364828524f61e8c60e44358b364702212c4250b22166c8684425a1ae1654867440f8b2e5a2a1f8cc5718aa1e6c603437faf920a64343435b958250b417d43378d1e02f2085c10b213900c601896f08663450c2b5910a85d3115cb9d953e822f0ba45fc402f8046045c2ed802f275a535419b82c101764e9c19843518cea21748f143378046045c2ed802f275a5354235861f0d1e5f7ca7d83318146056a08bc02f010a4eac011804f04924eb4235861f24e64d3c32a835b0e5615c43468133240228f420794b711660cdc08b430597062d9c19e8b76822f187c32a868d2436008c9a781270176056c08b848523a216ac338837f060a0fc421a842506620d446024305860a11043d4879d171a2f241a28be68883042c21fc94d22210c1621f8723060910fe5c48b7d067a2dba21ac3f1086a18145f6834517a110d65f8834517a910968559087284e42921bfd0712e4641cc1bf8169111a39344108723149d108e0e787112755039606681db0efe039216ec08700d61cbc2d7414982920b7218cc01d2cf503b651e831901d910763cb8c5681470224051440f9472416426e828e8267193c099801e880b2f8c5e2834918290fc65bc8b69067a2e121e3ca79057e32d466193751b490ece00d802d03c10e9ea8a81dc86ff11fc838436b892e13ea1b1c48f091613ea1afc0f5006d0b9623582e52ce90d065689725157d0cfe5ae973916990cde235866f2fba10ba138c17b04e10c2662e927b18b21e6c604430788d64e9c43a4305978e0d145f240e581ca4dac3e7420b80d6082c64f42ebb09609cc34342e986a20cfc5db40ed85fe03b410f42e587960f1c34340eda2ea03b2017c02f01790b76783914927524442017c161005d06263fa92bb2c7900be1268189005d0936347846b04d602d43e291d08313008c11e868f0312196c2ed81d5142e01da0c4d81f2432085403bc2b1006309b405a402f8b0a01dc83897df004608f4347846b016a09b401791d12882470c54f803103120fd2018c2e507de061c8f18031024508c69a7802283f7315c629879f180d077654c96c315c506ce55c8aa5067e2b0a0aec4c30b1505260a493b1223e2f3488c41499e2a3bc478783e71bb9044610a8ac108a103ce5e58b8f06be30aa018c61f0d1e53ec11e801d0062032406681dd03ca560410a93272e0e07ea078c4410cb5026e347826b013501de03b80b4813751041df82b080ef008c11e868f08d6021c035826d23a251041e591c30136339c0ae802f030e044417280f3036608c403b9072805f008c347846b04da51048e191d107964c1411e97df01fa1e146a0817f0aee0ac4aab80f12d7235cc999802f029241e2088c09b004608f40ae8ce70d1e11ac1369441238647441e5806b010e061c17280f3022206cc118ca9f03122ef20d9c1cf303e196a0c4ca9f0f6205261b18aa6822341cc3bb8edf1a463f2204dc0230d1e11ac1369441238647441e59305047a187ca7d97df02fa4f6410a82b107de03c42d594ad013616140b0810b15b5026e13691d10d1e11aca2083cb02fa52b4017907880ef1ddc726402f8b0a0584572402380ee010c8448023005e02149d585150c3e48f404d824b02aa1d94b88810d81be0ce407bc0df05c20ee48f883a081bf0e7c1ce831123e1026e03b8e2f00ee008c017861f247a02142c3809b20e204f47d98f4d021a425a04dc023005e01dc83880df0be6086c04d8ce10d8e1c8c1fb8b06813701dc6a9807720e204f4011802f0c3e48f404c807701be17cc10d809b00ee008c01780df0be6086c11893a700d61d64b2b818909a2544a04dc06b010a0a3cabc955d152606cc07a809b006d037ebef80f6812b4ce4376402f80ee38bc03b80df0be600bc04a901300ee008c68b9049208204fc07f849125c6207204ac0df0176008c017806b012a2b1c1b58148812b01dc6a9802f02221aa49d3806b0046092c04293ab08d6187c3dd96770a325a8c19c85f528021afc3b08659289a1b9c183839f05ca02540678036805f01dc801802f01be02ea0ffc16f1e9900be08880df03fe01ac0118ac700ee17cc10d82dd049a056c017823085bb01ac0118051010a0c220ffc07701be354c08885f30436056c354802f049a08c2088c0df022207fc03b8d530c3e11ac0118875010a0e9c9d541ff80ee044483e83b11e99044601180852756147c290807700d64e9c0888ac70862362a088c51d0d51037e03b900300465f7c05980770222037c2d6836b05ba0ec49238fcc8223008cbef808508d6090cc1a857126a24eac14081ff00465f7c14080770166090c9a898350dbe11ac30f868f29f602149d58d69102e17d434282dd00b2095c088846516410b7603b8f6f05d63e12088c03f1f0e1a248854077808604448008111004601dc02182dd0c3e) (q (ReplayFast.packedGroup 6 0x3cc5188a3d295a16ac21980a118522fdc3cf82d28267006c079843300e21a3c0218111005628c445c92310d721a9c25985ab2abd03ce01180710086006c088802b02e6193c00f81db010a4eb41c980f308e614fc09940f381e602ea0edc0f3017905ce07980710c3e008c9f280bc81e708c4038c0430036044401580230c3e17542ee85db0c9601c4048843313d1026e2a285aa80ef026c18280f280e3006c02181110056192c03b8071017501de30f84730b5e149c47740718086006c088802b0c96008c2ee843300ee07cc0f78d0300e215149d680b480e3010c00d81110056192c01185dd086601dc51881f303de1d3468182130c3e05cc17882f30a8e01c4223845103b6123203bc0230bba006c2198043022200ac32586510c3e01dc15880b304d6099ca5688ef088609cc459830311b247dc18c8117174e04948398e4b20e23d941748fc684e7010c00d81110056192cc0281ef8b5603a46134173803607cc32594ad052a19fa08bc1170609044615f8d968057006c011861f005611bc0f781110d1a1e044b788ef04f609cc17585a702e509ce347823d0cb507be01581110d1a1f4a088c01b0046187c0f784332772177408841ef8046187c0f79273066e008c30f81ef24e64fa432d41ef80464a0c01581ef010e161c00d80430b7a0c046498d7f1b365b3c6d180410b3636a2126c2e30605089e00d8d0303e601da0f7c1ef0d1e02ea0f7c023295e092411e80b681f303e427f41dda2ce16140ee41e985de0efc1dd84608057008c0f495170055075e46c8308838704ec77a81351d49026e04d906e82930f64202409b8136418208cc6f70e421afc247848b09f9026e1158ec48057008c04d802b00364c0c21980bd0036008c02195b1275a09241fb80bb0b5e07bc29d86f50dee05246d140f3a0e23b74839873b21c1028e27493608137008c30f809b24e6028a04dc02b0036008c02185bd0bba10cc04d80f30b56046405d80e90b5e5ffc08541198046028c2d58249295e0214021801b0b7a1774079809b0866052437b847d0e420464ac0414985a6042c93d8bfa821730b46158797185103ce89691351cda441c1f3913a814700ac05e409b8036008c2ee84330bb6175401586f511b26004ada80a30c9a02ec2d78d690b5603a4275809b166603cc5fb828520b9028e011861f0146092432b40a3803647fc30f843b016d00ae5ba80228037008c015801b058202f200dc02b0036008ca6a846b0c3e042c05191e72529028e011801b0056187c0518111a4e602f2051c023021653542ed92d5014500ae00d802308d6187c347934f29f600aa085c2f308d6187c17b93a729f6543c34782728057008c2ed94d508d6187c5ba97df0e9a4a5496a9581244200ac9c440eb848e55ec43093ac81d3042c050c5a10b325cfa024c0491ee605947e8404982de059c791403182fa1122017cc53083a315200dc023005e091ca6a861f003600c402486592fbe1d843a780a101d2132428c9059216a087c1d940a18c3e008c12386590e9e1d84bef94d505ce1afc28c80a2809300c400d802301420f1c02440e9860e1afa024c049016d028601182c1017601269d383008063006c01197df006211ac30f868f29f602149d587bb16d64d3a018c01b014202d200dc023005e091c68385ab003500b6235828f307a0d6a00dc02d0092006c011802f048e341c19d861f0cba00c404293ad009e02ec9d5812706e60e3433d97ff24e652bc16e85bd0bba618c0e580e9088210942d083ff041e2d743cc87a316bd03a6075843f01d22d443418b2481d70cfc07483ff041e184a074c0e90636083c11340e9838659ac7de951b217d00c605e802d8036008c01782471a0e11ac30f868f0c060dfa00dc023005e091c68385ab00620124011802f048e341c30f801b0cb21d843a784f9005a028a00dc031004600bc1238d070092006c235861f0cba177408880eb0e9e192c29193cb0902123c24585f9017a4eb405d83930702110417296510d0e02ac57e8c4717a6312c6038c5717de1b4c07483a9056d03ae01880490222113c011802f048e02ec03580eb0d6a124c0e78149073103ae0178023048e341c01880490bb6044405d809b00d6113c2ee852309661c9c1cc81cf084603d407584fa829312a419c41118062028e30f90b50b5e4792024c023005e091ca6a861f011233ec9d583070a3e14841e38d692b020d4a00dc031004600bc1238d070c3e012432c87610e9e13e400d93ab005b148c247905906c6475400f8393275a02f200dc01b005a235c0f08a3d295901260188023005e091c235861f0b7a1774024872b0e9e057c3258a6729f647ccac093ab0926123c28180bb00d60b94aae81cf2ca20ce43438397024e02ac12681fb09ea0442024c023005e091c68394af00924eac2ed803101760d4404d849103ae072c17f82dc813723644eb839905c21c9c19c4049803600b422989ce8063008c01782471a0e16ac01194d508d6187c34794fb2fbe4d3c2ed80a316ea1cac01782471a0e01249dc8031010a4eb49d581270a06026c220843f02923fcc8ad93d51cfd052629991b11112550cabf851a8137008cbef846b0c3e1a3ca7d934f005e180cac08031010a4eac2818b75275a049ca6a85db01461cac2de82471a0e01249dc8149049a11ac34781fb295a0bc404d922506c5) (ReplayFast.packedGroup 6 0xba403183db05a6305c0b3816f245e2a0c0c68ae702a203fc6ef40638b2a1dd462b80631bce03fc62084f11505018e2ca816f00c651ac64542e9876e3dd401c85bd2c650b768cb84ba8503115c2ca847b110a220c4468869230e208414082dd07b60ba414f8df485d305bc09e81d285bb3dacb068e528503090c1db815500720a02149c3db080907a62ca87950525064e040825b057e1e5400d81930eea0b747698d6b017607a417283f70e46305c9ad953115f259740b38fbc85cb07140aa824b29065f4a16ec01b04b6064c16e8aa30166115c2ca82671dc90b7600d859504b602040c98775057e1e5476182432fe6315c16e82e507b60b4c0b18a6b00910b967b18e4902de03fc5808a83174e5be216ec243038a0edc7ba81552fa611143118621003202dc2718033244210a46bf42d396021a8c60b42bb9c8e03fc09e8cbe853f03fcaac429587b64b2a0c9ceef2186397c01e80ff01665c5c7bb408184b616543ca801b0b5602040f4829f056e0cec14a877518ae07bc3c8935b1a421e2c90f8192852b0a5486d42b787ee1c8c603429f8b2a1e5414f80b31e1a20346ed41e98b2a1e540f48ed321861dd462b81ef2fe6092c39141e98b2a1e540f4829f8eea0a4e62b81ef0f224d6c690878b243e0f6c0c9c3d507962fbc384983f03262bf20f4c0b31ddd02062ca879505260a7c040419382ce064c927803314ee213427084ed113e312c46f8c46810302047b0962f00b2391a040c5951d9e090c22b81e901010a4e2ca879505260a7e3ba827e852b203472341e988ae11dc3c688830b7a461c32d960d0e56537c7c740819cfa37d4040813f03d10a4e22b85951eee445c0b78e5f247e200495d959e84cf11ec052c46d00d61dd422b85950149096e22b82fc814b220c133866910fa095c2f691d129de10ba031c4570b2a11ec441887d230e00cc3ba87952c5e05bcac88063160202942b38569174e571412d850b0de612ec60b88a507be211a142c241008e11ec87c8885024e21a4140cf752b9e5f4a0ecc1d90282562213fcc571a42487c13dc0f9307d09ce00d90a88293487c17081492852194a135c43318824d6c690921f17d1099e236806b0b2a118c3ba888b110619a446a887d0bda199c217843d064109360198e2c846300cc83d4227806642e210fd7f3174907ce00d909a83df315c6908c0683d3141442141dba0e23adc1658f0100363c143ba8ee70f2a076c2e68c6327322f820edd7370f16487c6a140918e7202420ead6a51d75072e5d08ba503831e5c5d141bda6c230fc38c933283632fbc1a28bd282e705cc5538b6d068e2dea0b9c17306ba0d2c5db417395760d14559415f97421e7c5c3414d83f605343d487a118d105360fd8c170f3a304a09ccbb104fe2d2a08bc11f02420dec18c4111837a2cc4044844a81f31e443c582e10d4a275a051c0a3250503ce2d396b081db4e9cb6040eb84fa0702072c5a90e59032e22c8d7c816f1bec18a40a988da06c2050c6912db1008e28c802280ef175414f407181125d7a030c59700c1010e09c8d5c80575f7c32040238196132a00dc04300360444011861f005601c434680a100ee1ec405480530bba045c23986810b6e03b4a2240a9822e006c0388043022200ac03b87b10c3e1a3423988ef052e0284075407780e2187c011868d00ee4f9405080bc80ef0284021801b022200ac038875b0eb21a3439580230c3e0e9403b93ad024e03cc0f980f9016e02ec9d680850d1a187c239868501ca02a422840e58baa1a34072815a81f3006c07980710142010c08880f9005503ce30f801b00e21a3402181110056008c0af86510bba1d6c3ac811708e623bc219832f01e5045e05080ba81df41cc8119070816f366c6cf81691b3901de30f801b00e21a341d28043022200ac32880230bba02843ad80b703aa03bc47488b3086601da07cc1f30d1a1eacb65867e81df028405c40b78c3e006c038868d0046010c088802b02be19442ee80a10eb610cc05b847301e61eac47740a18086006c088802b00e21d6c3468023277208f4050804f086603bc079829701f103be01193b9003602842198043022200ac03887590eb60a0430f868d27ca013c04281cb03e60a54b6c83bd0cfe4c9c197863701dd03e6021801b0142008c9dc8111005601c43ac875b05021a34219804f047a0ac4079826b0f7a22cc61380f92a2a045a07cd0730b2e41c2050c023047a010c00d8111005601c43a9875b0d1a03e43d883ef01424d54a2082932bc5028603880f90086006c088802b0f620a5c011823d27721d6c346815f014205ca07cc023029a4d3a077c0ef01f10536011823d00e21a3411380b48123053488140718086006c088802b004601c414b8091275a0e341fb921b27724d3c154843303d209341fa40eb886603aa0b9c43301e70c0c17181ad272d02460118043003604440158071016a024405e40eb81da53ca048c473010e187c347823d04da25bc4c18687055252b400f861f0baa176c3258090814307cc149867e80e3008c0ed804f00e2092405080850b0e010c00d8111005611bc15a93ad2ff2007c2d6934f01e603ac0ad41338d4e1acc3b540f385ce0bdc10f40a180e2008c30f81db275a0924027934f01424cc415d80ba8143008c0ed8071269e09249d680a10a7e02ea050c0430036044401581332126))) (q (ReplayFast.packedGroup 6 0x3b2c010801b00c61164061804703fa050c84f40c39dd65dac889408183fa00ec72d4063a23a3c4c8ac804728fa1fc4442980280431e5400d806302120204010803520e20fdc39180c30a2e05449d6810f040605ac3ba81490ce6404a0b5c673208d043e0a8851724e202ec3b8817b015a1432061c7950e4641c400d80c321361dd40a4906281871e5400d97f301861dd460b40c38b3243547f4941d282900d63b282b305ca1bd40b5402183260204084859900c61e5400d80350eea043c010907107ee1c8c061814902ea3b5a0a4c7950292305a0bad0710282088c3ca872307ee145c00d817503121e449ad9737243e06320c4c79507ee2b242a297f718ce3004279951503b229c20bac01b02e9030e3ca801b2fe6305a010c7652c7e5d042728021044605ac7638901018505ae3ca82e705e61bdc1fc8c6680435d04b1f879509ca24043b2801b2fe606140108c66821f018c0848081032600d476384630eea418c0878fb2806b16643ca801b21aa36cc6da8f0507c205ac7f4851703120714111952301861fd483883f7257605040d48175006a05263c8935b2e6e052201ac795159200d4bfb8c67180254540ecc0d5179105d66069737243e05d20e2c01b2fe6061483883f704562e320c4c01b21aa05ac7f483e11b6a36cc2cc87950312088ca9187f52576030c83883f7028258f42af81c5158a300c01a84d9257d07163ca82b6818758fca4180c283130f843ca818520e20fdc1158b86830b1d94b1f81532b6e196c13086e5273905aeb6a920921dd043e2cc96d50a1e059cb1a8818810304242cc80630f2a006c0c981c520e20f6c040909b0eea02cc00d82432fe641c4087851702a2332493882030ee22e9cae28ac9171a0d745e4410fa0e2006c09e81ff030a0b4c133408180c604240c981c520e20f6c2cc801b03de07645518081047a076c11180470282024c3fa92bb2c7a06a40b180bf01a303fc73140818212018c0c981d9021e145c043801b038a41c40f797df01023314068846d0896188cae585e32b02076a040c79500365fcc28b8aa3010e1dd40e2907107b6166400b814102d602045809089182e11b405495c51a76112a0b8cb8d155252d42a2811516e62eac1a48b8081035fcc0408c0d15ba2bfc08a91a717e60d145eb416ba0e205043ca801b2fe62a8c3ba83db0b3205c40b5818915ce087c60b85450cae31ac311834d2b362fd20c4c16300365fcc04f827d181a48bc53d82a905322d445d991d103d60c2c6cc91c4821f006c0e2907103de2a8c1ed85992f52043c111825b1d8e011c0c4809284b7058c0b380bf1fb1043e0e297a9003641c40f784630eea0f6c2cc87952fe60ba412d8ea70a1e059c2b382d3116a2ef44088ac9171a043c2a2834d1839096e3ca84630eea071483883db07fa166400d807f1f665fcc0b3825b05a618545de86570a8a2b22174c01b2fe630345de8aff02ce3eca0ecc0630212064c0e290711d8e07647a642d3afe62bbc54485450cae2c0caf8834d15e9099e0ff818504ce348457b426783fe061457f41ef87b6166478281411cea53243fa92bb149d0716bef8765048235b47ba8623038a0b94ad883b702aa0be417980df016600740c58771067107167ba85bd1ada188431197df0b3207143ba846303de2a8c1338c712e9e3a9a133d63f2e8e02dc910955d1b35096e2878167074507be3ca801b038a1dd412097f303de5d1c62041ef83fe061458041c59ada188431197df003636d478292212c7e4f9c7f4410980c604243ca85ab0f2a006c83883db0b32096c0f9410980c61e542d581c50036099c08487750b3207bc1f090628213166400d914721aa14141f081092e063c12084c505003636d4125813f2cbe121c45385bd230a196c32a94150ec23fa40a781092d8e2b0a133c5990f2a42ec88783e104b71dd40f741c58f2a16ac2cc8063003609040f48775038a443a0f4c79503de315c1e7921f2bae60fcc3282b0838b006ca1391468327018c83e4081afe62e7a031c79500360afc031827d01020f8401981930eea07a42d584b9038a0fdc60b935b2bae54c48e88af92cba059c7d841c5838a0b94b9b82e705e60fe460b419380c600cc1f0808104fa165415f87950036064c12d828105ca0fdcaf7888d1042099c87896791fc20b0e0a882bb827a2b12133c0330502021423682670a2e0544ae5844b27fa4e72133c59504ce59e47dc426784ce394a140d3a71b41096e03183e1010209f42ca8795003616ac5058a0f056e301c125867b1736096caf78885226e0a0467d81398e7e09ac09c4281af5e2bf40b3965f1fe109aebe783bb1195096e22b8595222e1414b16813f0585064e25c806281735cdc3c5872108950206950806388ae0afc3ca801b04b602040c9806301720a043ba826b2b62055412582e52fa6349c24b984e8503115c2ca82bf0f2a006c6ba82e520ba1c8c15d426ba0ba0fdc3918c170f224d6cb9b921f2fe60636170865328520a4a05cc01b1db202e422b8595006611ec0528ed480c7018c059818c84cf4f547e5418d84b602040c98063031a0a04551826700361dd422b85950f2a11ec052826a84cf115c2ca82671db90a0600d8ece831b115c2ca82bf003635b47ba86230c4216f43c68ddb18ee1dd4ba792212c7e371a031c1930102115c3ca801b016a090cbf982810eea) (q (ReplayFast.packedGroup 6 0x133c26a8a7681ef19148df8c9e81ab00cc84640a38ae2133c3e6871f0232112a04dc155075902063b785eb0bbe106a031cb0f0ff6298a01ac03503e61dd42cc801b030900e681e82cb21e100d601a80210f2a00e403183ab0ca2026cb12403980361e5401a921f0072165401081850eea018c15b80510b2a1d94125887f17360e340514035803616540408775030a00e40108795006a02f404283f70b5612ac0578c672fe602e404c9786810300e42ca80210f2a006c019803501020fdc2d582ed095602f402880af2ac6500c63385d921e24d6c16d8292815f1394277950c81031e541fb812e806b165401087950036018c028824b1a8e5fcc32d85ab07e200d40174063817a00e6084859500421e5400d80390eea06142d582ed0956018c90f85390a8a31246c78ae70102577c06b8be08103006c3ca921f0042305c040821f0ca219141ed945a8103305c1ab91f3016a516c322846d0bc1018e01087950b5612ac176801b00c61e449ad97371a421e2cbf982ef05c2194c390824326b20b542a780b50152049c55182931dba407c02281fc80c700843ca82ed003605d46338c6b042e0a945ad865702be188cacd8bf5069a38a41068ffc8073042422b859500421e5400d8039243e02042d585390a8a150417691f31b1e02bc06a80632bbe5b1c187817302923b8a031c01b00c5035601982230ca205243228efa80c70c3c03140af94620a5c0b580b50ca2178405782b0810300cc2ca808101aa053415282a917362d2c25593612bbe2f4c0db903d0862309a06ac79511b247dc5e98323095629dc06a8c468103165439582bf0f2a02040a682a505522e6c0de8b4b2bbe2f4c0db9025209e0d740b440818266485439586f511b21b5c8fb82970d7e2f4c1918c070e3a29dc5f7833d010243da01cc01b004200cc08484570b2a1e5407b85ab00721e44b9b97f305de194c111824326b2052405a80a91df500e63ca859508ae03dc01c8c6705da00cc152815f031a0c3a0afc79502bd06360288dc928063f849ea8e6a82732e8c3cb8ba0807312ac15f86f502d6136427785d30bb2543420a92d513ae006401c854f05c600cc093935921f210b477d40f78f2a06140978773005e0c7409c80f6830b1e5413f417581f213bc620416b89ca13bc209412f8f2a04ba0afcba10382087a0a4c47b110a1fc4a2341398f2a0a94097c27b07e104262ca862b057e0084204879500360cec12097f302121dd40f485ab0a4a1d946b68f750956513463585d92fa604bc62486cd18ce0ddc1b98be117ea1c3c3a188f510b603542518a830906136c627410980421e5400d82412fe6165415f803302121d946b68f7502ea51348cd85d909565f4cb1f8155025e319c1f283e9053202d4140939d27b60d9cbd7412f8dea1364277939d092a007420a410980421e5400d82412fe616ac2ca824117361e5405183e905522d2c07b802f070e2f4c9eb81b7201503dec0091f70bb2196a051c59518ae1e5460383f103f61e6c3b080a3146223644eb8b4b17a60c8c0db8a77209e02060cc816880c71e540af821e806b1764c0040218042425c040806300421e5407b803520e60fdc39182c30102018c07b85a1021200d40109073025e4b0444688211f6e1a6407f8e32825f018c01090668213008413940f78b42020403180210f2a006c2d582b704962e6c07b8cfb029e2b5c08483e10272301a084c13f21ad03de08485a10f2a0adc12597f318ae282c22c80f707c2301c9528885141e09ac5d8865f213e18bc7db40f79f8642fc86b812f01ed0426084911c81ef142442140b7828205aa040c0bd00c700843ca97df00c6020412180f71b560b9483983db027a02dc28b8151199249c43b88203208602cc5d382cb2ffa2ab205bd073027a39c407f801b229a3f9c05b81a102ca052205bc819230e02dc0a4c0b31f0d03de040806304865f7c010879501ee145c0a88cc924e21dc40599479174e0f0cb8f818b23e20be417290732ffa0f6c5628b8706ba2f1207bc0df20e60f6c09e85a1254a223441081a9034a03fc7048165016637c206fc2430eca35b47ba95b102aa037c07b9782816f119ca0240818042425c0318021029202dc839813d0042018c0a480b720e6063404040b7afbe1d941208d6d1eea58fc0c2919b0c46188405b86f92e8e109c0198d9e830b5f7c1208184829300840a49073010206340a0812d1d5506360b58eca831316840b28a51254905ae02381fc81033bac0a080808293018cbef80210eca09046b68f750292049cbe982610dca4e7409d8cce8293006c0108063029205ac22c85a1050a3b2a0bac765005e1bd4041416b9eea16f49d88f1282933bac7e8812b0101030e92f94c881071d941208d6d289a1c4a031c0210f2a006c07485ab00c6020c88591431ce2030c09f849f01fe2b5c0a7907307b61ce445440c39ce2214c7f3812f08064fdc9b6408384861e5404180c3029241cc1ed8c07245e29dc0b58c550e7203fc73c416b973648640d883b90e3a4844b894149829e2b5c059813f1cf23e34083c0ff020d030eabe91131cb604fc07f847b15ae22340a788211b2641ca041c243010604245058149027e030a0a4cfed1cf251b40598f8c818711641fe80c3101a4b5a084d159101a3a0a041d57d22263f4409f80830a12283c061c845254d018e01090970042) (ReplayFast.packedGroup 6 0x4d407742678862233c8e4806fa62201bc9ac425f80663e042ce803d01fe10c4a868497119a4fdc9e44177886254348e4808526221eec6af413581fe16740608135007a14249368885110e223489b88071022496441096ef0a66036495b93e1035232a48fd88b681df5f7c077817718ea3cbc00d8f2c82ef00f40bb859d0cc203fcab081a39f02006c7bf417798ea04fc02881771f2e33e402184311f260fcc20a4177803633d421891c92a1a125c37284a72046139c7c840ef81de00cc1338fb081df6074bef866101de097c83740ef81fe167401e80ef04d6558479982cb034604fc1f1817684d703fcc0e84312392543437284a71e8e01648c0907308d23534c1e92b120ed03be09f981d01de097e2ce926d110a44dc92b87b681df097c218950d092e03ba133c13f01fe49b44428887100e4964218977f2831097e218846909864724a86983d0bbe129c038424f849e528212dc3852941093e9f188868457241ca3341fb827e07ea105ce2b0416089e05998171e91087e0b1838e84173b0c71582079a9651fa0ffc459290107ee07f859d29422214443888d100e49644109419290a01f4acf81a90942003402e805b04220ea48c881ec83ef200ca5041f3a4be492a0f8d58d0c0207dc20d82f5265d065622b8194828f0b2c0a380d883df1a7400d869a83d300cc84541d98b8a36a2013c429004e0d7a0e0c58f06a9065622d971882930654031814921a602f40f481d90292018c0ca81c083d3434c01990cb21b20704218950d092e04fc81141c1838239120ecc0510066500c86541c1a1a6165c0e086da837300cc028940320c1065605d80bd0372018c8358195038a10c4069812e839343acacf41b98292018c83580bd03de418c0e481d9217a38ec05d81b927aa3ef20dccd6b037107660a4806320c60d940f441c9a0c607640e4906283df018c3e8814900c6418c0f48f5706e238ea0f4c457013a5a5c6f241d986ca089a0e4c033217202747ac41c5806641820e0c16f28d500260a1859708ae584c87c81690c6200220cac06320c5027622b95e480c7018cbd990832f6607640318149017a027484381e9032a1d740aa85a90aa2125c4078fae832b56c40e2409d80c65ecc0e0814903b202f40f7809d1fae41e4075c5970ef257ba04ec5972bde223441081f101d6027405385a903290276af7804f110e49642cb809d044616a456b820f03924a420f8ce492cf238020f7c1c1017a5ecc0ec8063029205440f783f70cf20aec83c41ef817607bc01981eb0b2e57bc4468821037243841eb829e81d703ac12796a68373145c042846d089616a40dc881f0b6a082a0f7c0331c9239542cb95ef111622344198821118a095c12f91d083d74e9c6bf41e98a2e07c20edc0412b150766031814903b25ecc88a910d1cba163c16841d980c65ecc83f97b30382018c0a4957f110e4964b4f8e2a8393066403e41c584360fec0d88e168383018c83e83651e9a581c71741bd8066423a081c58f2141026e837809b212502be36e906e80c7052403180af037900260018009020506f6af7888724b200ccb4f8e2c832b02645cd40af817a0144a0180bd032a07140318149043610c48e4950d262e16c40de81c10b1e2d2c0578c3c838b02f40ca81328383083c1038e10832b065405d41bd9e9e0e0c7184195817a21940ca80d3036f10c42d58c26832b034c074419380663b120bac5c728790426aae969d23a1035e20c89eb13ce30c424b81030c5a0b7a069c0870862014c20b84150bbe028a068c0ff0391018e031909881474e9c64780a280c702f40688062814711b4035955d193e134c26784d50b62028c1a140d1886254348e48051010a02ec257940308624e9c236806b191e557464f84d309aa16c49a380a31cee03a407f810880c702f40a480632bda4c7c25585bd01a24a1c2eb95b120e208b41eb80d3041e05d414640d39cee325c64a85a903724b5469b8549102a1cacb4740d1843617cc06980d1103e035c52f819b033e065454c8b2d15d605547c540d789be2d1c2aa855716b62bac1e5974280c702f40a480630325034610d85f301a62d2a031c063212a164c0688e2f01fe04fc01e820f034e46740b387e51f6644dc06b40d18b260344731820f027e01f40d387e502ce44dc7ec80d7aada33ec8384063843617cc031841109c62d2c2c981b12081018e2f9821b2ac62d0c2de80d31696164c8928e6f2082017ca4280ff04521f9403188230132001c06b8a9881a713c452f80ff01a608a470d4193817602f40a491c92a1a1b942538193036e11cc6a98d57213a4ac425b877f11dd064ea868497239216f4ac681b7037a164c0c99625024e4d0c45788a70b124614439948d20e233ec69b908919fe426a0c9d297187a13940c941bda24a39bca059146836f086c2f98b388363171ca8e40d39686297c58780d304dd064e122809920e2051456b418d827a291a0afc03b2535052683390a7017a052405d909706ca396c107815f02e6444cad890730dba05d615c883082e7083c0b5c20924d9057e1fd821b16a6171c2e2902c829302ec84b80bd00a205240af859d02d610c4a01950d2aba39e407f84d514e505ae0198e67225e56c4839807b28a21b720afc15f08625434aae84cf184d057e01982d11ccd0526019908d026710c4097d1c92a1a327c2d893168213))))) (q (q (q (ReplayFast.packedGroup 6 0x112c31085a30986488477082cc83f7036c761810382063d22078c5a32b2d036e06d819300665d6484840db816a021c00297df08da4e9c07880db2bf607ec115803b047e500c2188645095603dc0298c9f258e47449ac82e32df214042c68388847f1164b5b41fbafbe57ec9d3846d010e07ec115d403086219142558a750bb25922105c0ff038907ee78b8f110b2e11fc0528f19280610c432284ab0b5209bc0298c9f0b624fe4bdd40db81e2071c06d95fb00165bd494987f1110a57bc6519054838f002c76740f7886203da0e2d59d27c103c6bef81b72bf64e9c0e290a1255a11b403580870862327caae84c7097e01bc9c680f106fa035c2fb84132f1a134c26782e103f603a40e341fb8d265e2a0e3c03b24c630a461282230c1607ec1568b3281e3021c2368431274e557425f806f271a131c64f80f12dd2071c11541c59e160714a308eb8838b57ec106889306b106de00590a2829714442d190ed024e526c9254103adf6542a021c10322ad001600280430389042e05292a48087010c002905e8087001429297df0086021c9d3806b08da052c00d84312bf6327caae9579098e12fc20780bd00a24724a86812f096e177c26984cf09aa15c418b92d3091a04643938037039e0734b1281592f5e4744338810b029106460f7866f0e0a1d2a0b4c4b710f5052e0a5846d00d6021c21880bd00a2009a0a5d5fb0a4a103c0a5869702921e540db414b817a014423693a72fbe10c409a810182124722071c431004d01be31193490511010e05d800580de00141264009806639aa002c06f0416010c059820b00de038c02195fb0202010c1368dcb001201ac8b7816300363a04705847528fa0014a75881319950406021806b04da45bc00d817d0202052c004c0091c65052e5e68e80820316741398dd681c7082c037810101c6010a073c00b1bb1038eafd80e71bb638340718e8281cf167422c800b1c6a10c494180e71b950406bef820b00de010c0a595fb00865f7c0808ddb179a3a0a080c10100161164bb58dd8820311642ce846d274e021c218955d097e04020a5ce37001638d42ce852502c2161423693a70862557425f81090826133c5654043afbe010c0c88e37029631ec0b48e29047e5894093843102ee54341f98df082d3087463d873d028a05a40bb8df0829738dc0a5823f0d8a5894093845b0b3a11ac23d8885226e10c4a86983d092e05dc96b85308297116c71b846b003610c4a86983d092e05dc0a5421d803638d20ffc4b70bbe0c5a0c8cdcb1bc6116c2928499110a519a021c0b5008608fc3629625024e167422c847b110a44dc218950d092e14c42848dfa808702d4bef804303221974133414b8b3a149423d8885226e052a0c8c59d08b2149423d8885226e10c4a8684970297052c2ae813f2c4d052e0a590230a6e1cf4740404380860144c0d8127043a38ca077c2c72ae217649ce40e781ce011470840e788f622143f88cdf1bf5035ec1e810880df082c06b806f0166082c06b806f01de5f7c073800b2bf6197429281911d5203c4137859d0076116487c40f1886255742638c9f2bf611b4043824101e210c464f8a5723a209940fd4191afbe07fc218955d097e0cec23693a7010e11642ce810119a633440c84101848204242098497269211ec9c68659110a140c08040e78016197429284312bf6557425a858502c208ac0b180e7049e5282137cead27aa3c42127c88511061fc443e924b04de3c42073c4312aba131c64f95fb08da021c29280e701e3061c17785fd19665ba49c640e788624a0c236955d097e327c03593a7010e14940bd81110212105c209801d095e134c26a934902460b6c07385210bee4f6407882a1054a0c92078d33501e104262ec8108845710c452b88f283f74d646598654838f061c17785fc82230ccc392811080df03bc22c80b5038e08ac19d823f0d8a5894093806f0b3a519c442888d226e495c4108431239254342de849710b2408cb1388cd1e62140c79585a72dbe567a037c4312392543424b806f036a4a0c6788cf303f508ae07780b5038e08ac22c8431239216f42ce9467110a44dc92b86b6845708ac21892831ea508ae09f84312a1a125c8e4806f8cba01bc811820784b63d02037c43100de233a0e3c459045504d621883b4808710c402140ef81de2a8c0598134832303fc12781fa826b07fc76240ef88b2064430b81ff0b3a519c0198885111644dc92b88d52da6071c74987b71eca04d407741c788b2185ca33888b11aa5b4c4429257226e00cc2ce946f03261edc83780ef80661b140778d0d036a07ea0c8d7df03fe1674019819118ea338c74994a1110a44dc0e3803304b63cea0c8c0331efe241ca504109a73a0a0a077cfa12be63c9206bc20b01de09ec13f8191040e167421895fb050a327c059974b0bda49b4442888b110644dc3ee887d04be042475f829d237e035a0c8c19105020a16afd80b31e250a0621880b31e2e4a0c07f8ebf06f24f820c8d47f0fe6496421895fb0322458494180ff27c2415213dc20b01de09fc103827b016657ec765427f81de081c059819284eb03fc13a427b84da1674139c4572bde220c43e8431021109be22b858f2c6d03be077820a808711a4c1e804284d700cc848425f841a4c62077c0b52fbe03bc135924704be4f54330801b1f223dfc67a817684d7) (q (ReplayFast.packedGroup 6 0x90c02081712bde2214443880710d2496420586d1092e03fc9ea9485001a060c0a8948924e22ba4b9741839e3a5d4c79041718036081c7c9410781aa038405a8005081205c411d810682e3001403a80b501c203540b8804f2b5e3d449ea8f1e82e31024083cf511e861e32070c075016a0014bef80d501c2006c01985a301a605c43658ce31eca03fc09e8107094a3e0c0a5c5a1052a4a92083c0332d4a3cea070c0d52fbe001403a80b50a22021408385a30066052c944817101c201b47a5417181a63e020a5c46f08d23e02083c65d08b2034c01996971efd0356083800480db168c2889227282e01b40784075829602cc0d38171000a3d3c00d804108b601640c1845b0066006c020947b226203fc923956100ea3fbc2c680d4830755cc0c141a7843200120b8c00504323d3c0b880592c5e427a0c1d62f22ad05c6002814b02e2060c85081a71e9d071610997aa834f00cc84581a70486013cc1481db0b7a08040f097ab119206bca1041a7876240120c1d69702e3116c22c8f8e829700140a581711ac6006c9d990a082e300140a581710036060c0d3859d1d9a06e602081d8834f006c0208f0b118e3c220c1c219006611cc00d80411e163bd4b519697237617142f6843910de36a42c487dd0b1a168431a860d1e1e1cac37e927482e3001410c814b003600140208e972dc63c2a0a5c0050296358cbac90a28297001410c8ec8823b16f4bf6865a81ab058c8ae402388da01ac042871b098603c412e842f0e3e17dc3144005800a008c82f40058046001406a410381ae009a073c62b0265035601180bc800b06e4002802320c9034e06d80d28047008c7158023049a008c00280d500a2500c71840d5804600147188dcb1a5e49bc3f888852bde38ca021cdc501ce376a011c02300860352070c0850ab21eec2d186252442207a06ad817006602cc7a54043800a008c02182272fbe0144059940301aa0384081811d027301442358431026a4724c1e81fe823b605c7944103a48e33aca8d81771f190386c0b8f3e81ab57cc7a7404985b612c443c4043804602cc0118005008608c4bef805103d20edca2d931f0b7a00cc02480d51efe338c98197711e763e0c2d0820a81ab4c7c06a8051076e12ac6e4851702a2153c0708cc90d664fe206ac03301aa4c0c9238fde81ab00cc92380ff1fbe343c7d081c52ee216847f14049806612ac02898171f02338c30b94a12f0a2214111823324ae56bc79d811d292a168c7be404380460014bef804320fe3d2484280590092035406dc1510a2e572c23484c30b463534a6392892846506a024c45b01a601240fb923e81ab58bc84040d3810a11a426185110f060a6c078844b11f60f2cc2e818305ea32ca041c0ff007a5c5a021c0512806605c7a740238106036c0198023000a040c83d804301a609b48e8816303d5034e2cb9080808701ac043941720fd008ebef80050106036c08180430036034c0118cbb01a9008e13684730b461444876802302ae05f4a3988e10221008e04387bb0a2211cc2d192890ae6189487684ab27fe09b43a8875d2ed20e341ca84bd004600740128581083659bc2a593f9264e0ac2069c03301a632ec89740d381a600cc136817d2ace14748b79135004a047c09387a481a700cc13685631fb6492c69187ef0fe244bc8c28885254a11e489a821f2531010e1368473010e006c03593a708624744afd842b2af2052c13880d3008612ac32292f30a2e4fe4963938d25b64f742a796170cd619dc09390af20ea2dfc12982ab027205c2021c04322ae04ec6bc40d3803610c4abc8473010e034c255864525e6145c2de93f9271a153cb0b8615024e4bdc934924a81a709b48e881632bf6069c22b81eb194603a4069904a834f11e444287f10da9052e218955d098e09b48e8816308e601ac21595fb0036061c170814b034e12ac32292f3020a4b1c280858d03d704ec92587f5257646320d3cfef1a46455a0a5c26d23a210c4aae84c72bf6061c25482e12f5e55e400d814b0c8a4bcc2de91f127f207cc111839925ed052eafd814b0fe2221465195ef254a412c8ad80d38d22034a0a5cfb52495040e06d810301b600cc0418005034e07ac7a580590066052cb17908c83d7069c255801b08d610c43228d2f28064bcc2de8019085617d49fc81eb03f632ec7c841fbadb607ce94987f70b12528c49c41eb803607aca1a8b7f2c2e04ec99281652ded07ae02c9435046a1d0480341a79e9e01649bb40db8106001476180db1d92064c136801b2fbe4e9c8e881631a5e500c21886450956014cabc8c9f2aba4fe426381eb1e2209bc75e859701fe145c106854f024e069a0f5c01b258e17b48ec93f9095611cc04381eb0a2e5eec9c684db01fe19ac53941eb9d3e061c17096f90686163423f888b0fba097c9ea8eba81b7064c7648d2f2806014c06d8e991d1a0e14af740db80b258bc74c95f31d75020e00297df01b607ec761907f0462421401981eb047e08ac0f9808303fa093cba3974126de58fa0fec03b1a4604ac0fe911e849f3f440858fd681071a4c2d4808283e71164236803303d600ec04381f30a2e572c22586210c464e74910875f2e365eec093858d21f107ce1b681f2845711b4115423f847e002c65d911a847f116423696a301e211e42f68773111623543318617210508ae0438511056a) (ReplayFast.packedGroup 6 0x2402a827d2f65011e71a8009806600240308e2c8013006c0308e37008e0274004870129410026004827d017611b49d3800904fa02740238085057e032c28b810f08961924310862324425992065c00900c238a46fd80eb013a4e9c03082bf003608ac719409d80c20272023c01b00c238dc09680e101b61d9402394a1306e032a070c0e1025b01846e540e180c24dd471840db808601846e5827d008e0f740654061816a018206acee10149018603080e101b602d4096801b01fe060c06a8054825b4e9c15f801b0455041e37285e681c312e402a40db803602d440690a281ab11e44439259255d02d602a806dad525282030c01b04d5010e00480b700aa001402180611b9610046e587650482006cb9688852bde5284741406180aa372c0028055016e002402180b500c20014021805500da538205acdcb016a011c00d814b1cf239f40858e791cfe610c69e4043801202dc02a80052fbe064c06a804309861444b80804b01b637646ee85c50911036e9d98d051d11010e06a80f10ee6168c26183fd01b65cd46ec8ddb00863a6c30b94a108d2222c44188d529da04dc33140db8986027ca29804327663a1c705877b294103562d18511003609043b281070a92012c24b80d51d36533206ac01b2e5a169444294a1254a3a2a04ec2191c6101866ea93b31cf5002602a80331c5a064c03080b70012015400297df01660354714923d0c2a054466480e101b604b46f0809d1c3d04b602682332371038600d81511992388406d97c11d0103560c98061016e002402a80052fbe38a405981511992102406180d31c6a384411985cf1c6e185caaa8e32818705446648517048649c408f93bb28f20f0c19981110d4a1acc5d44061806601540028061003605c4030801b001202dc02a800502ae372cb9a806b04da1f246e5801b02825324036c7f1110a4ecc22a406180aa38a400280551b9638dc0a080c2801302dc02a80050012018403680b31bc6087404e8e3280db018402a80b70326002405980331c5a02140364061afbe001402a80b703260024019806102da38b2030ce291bf602cc71b819507fa035438b80e11906321c0308e3281c337ccb318df081ab04b40ca80e11bea3a0c06a8e8b02ca20640e940e1831203847428ca719560182070c12d01c106266f88df70b2e5fa20b6d7df016e064c00480b301a5002602a818900aa00140b6800882e337449d98e6882af5e6c6e64009810e00cc0c980b700aa0014bef817108e2055c0cb8c93253e00220cbc09f034e010c09d8196834f4e9c1158170832f53243f8888527665284743419380aa069c71841378bda04da0c4d7351b95052ea7087f1110a052a004c009001639a20b8cdfb1b96503c719416d803610046e5414b8b3a55fcb01847681c30f6c0c440d59bea45e474140b79c4e015602a80052f6602dc002805500360384204906b0d36008205bc0d500aa006c07080b7029600140208759299a125cb3280550036038405b800501aa11e444288692a9605c49d6816c82e3001402a801b01c202dc0a580d5305216f402094cd092e1d64a4b80991ac9038602a80bb0296035438d86230c420154288801b00665f7c0708d6f0b460294910945c81c3052c00d97df01c1052e02a81a720c9035602a80bc816f116422b90dc80ab03540598054814b144438d847102e101d634987592ede16a432b944d2f4a15242d9840680ab035403a80052fbe015400d814b0066029444a80b70cca11dc44287f124de064a05bc01b112a00cc34981971dee33043c685bd2ef102960a5801b014a06e405b86ef030611dcbbd8884816f06ec08580b7254a41cc44282412eed06ee02097670fe221a4a64840b081a049c0a084970b7a5c9c83c41b980361a4c0cb84590307115c85440a58296006c0c18ecf00365d2c3be84771d960294768418382964e9c00d84a52ef216f43c681d51e25052e00d80870a2211c4225814b0b4a05c62d186eb04a24a249ce414b820e00cc04384710a22112c310801b0082102477d84330bf65a94a50963b1d6a222c44385bd047a1f7492c976f01fe01f410086070c222cda083c01b01c34e9c1154055800a01540708ecd1976429a070d68927663b2a02ac00500aa03840de405580aa03542388075000a5f7c9d381070296060c2d180f109860a6c1e5945302c604ec8b293b12992125c2de87ef0fe24614442817104da4c143c08785073631bc0ab83910aa105c67fc929908f1052e766810781aa01d400280412766002c083826d23a2058c0be80f10f0255cc8dd81b910ce16848c292991d61041eb4391bb0372219c2c6918509860a6ca29816325323aba02ac033000a01540708ef920764ddc93780ff027600343f993b124b220240834055800a102402a80d508e2021c03a806b029605c40c196a3280200dc856826d23a205f409d80f529920e2c3f8888503764a9482d41bb827655120c1c13b0185041e08381ec82e3010475e80ff2306103498593e08297001403a80d500d6102402a8471010e01049d9800b1d9e09b48e896a3230605f4a00840d006e21ac07a888707164a947684107837601f2070c03327663b1206ac075000a5f7c05a80e101aa041c1218171009e56c466495af024e03fc0a5878d2bde165c9ea85bd111a3c84bb788211b263cc20a5ccef20e612940a58f9482e3))) (q (ReplayFast.packedGroup 6 0x8bc0d84045808a051a10cc237012506360a881e9031a059616d86e30dd25992019c165018200ca109c133248e055a105d4131ab5082617a85fd29ed0016002868a840f00142f941ff800a52920fec0052e1107ee00295da83ef001464a41f5800a36b20f9c00522a107c60028c9683d700146d741e9800a41c20edc0051e0907660028f0283ab00146e941cf800a3a9a0e6c0051e0d070e0028db8838300146da41bd800a39ca0ddc005208906e600291288363001484c41a7800a452a0d1c00522a5065e00290d4832b00146b84193800a45120c8c005229106260029142830700147804175800a453a0b9c0051ce105c6002914c82db001473a416b800a451a0b4c00522a905660028d5682af00147d9414b800a3fa20a4c0051fc904e60028e04826f00147ec4133800a38ba096c00520c504660029094821700148444103800a41f207ac005212d03ce002909c81d700147a640e7800a426a070c0051aa9036e002912a81b3001489340cf800a398a065c005206902e60028ef2816f001489240b5800a4312057c0051b35029e002912c81470014737409d800a39da04dc00520850256002901280f700148244079800a400a036c0052081018e0028eb680af00148234055800a3b5a024c0051989011e0028ec6807308342e3830d00f1008e28b802280670684b1480d8804f14442d192890ec5008e0a8854c801344dc6724005800a00240118e2a800b0024002870b004e00cc0118e2c805f1a5c0a4402780aa009c0118dca804f0144a01802700d62b1c0288087007218ac21881352aba04bc8e484c70272033c01b8451039a5894017815a8047011c00480230462008c0248009000a00cc01c862b00ae56c403d8479111620cc0574057807218ac0118009000a00cc031807b08f2015c8004063801200140248023006600e419d90010136015c9524049801200141078023006605ac84540438a3203ca011c009000a09f405d8009000a018c024820f00d6008c042941700860824af74063809201b400480050072018c44588330dba41b2036c009000a083c104802300920afc0048005274e11ac13e926d08fe0274952858d2d46130c88c85f90bea51dc30e878127e2113428c80ab0d0e0fac0c84063801249b483f4061807a4b9c03e4057910e49644428823041e08a401f817480930144a01804900d62b1c0288023010a015c2188139239255740ad80f52c4a073401b4057809201ac011808519f610c401791c92aba03d4228402f99f609140358ac700a24e9c235808500720024002827d0c5657ec218813523925434abc955d193e05a42ef84d3098e133c26a80f50ae24b4c08c81cf0e4e0e64bd791d1298600bc0a4404981ce00e2011c0b504d600e43158009000a09f434b805700460124030845900c656c439480a7041e5a12031c0390012001413e862b0436083c1fd8b5300c63d0a030c0610093219402b402380ae00e43158009000a09f434b8027009256c4011814900da5284085888b20e620cc36e406d8012001401c90e7223a083c116828a8093009c01c862b0012001413e86970436083c02482092941009e0048005007209f4315802680c70964a7a40618012421202bc055007218ac004800504fa009c0368009222e00240b98004809318ac1fd81b12061009e236806b0d2e021402895fb0862105420b8149025e557464f84d3095e133c05191bf26b2009c05c91d105c633ecae2814c80870024840402f886a00ba01cc0330072010c7164039808606f400480050066010c13e801b00ae011c030910500a20af46a3903d009243c401c8205044a4c7c10d8b1d0c7e193404a406180c2011a02bc0330086006c848805700c3010c03093ad024e0024a508885110e201c92c823126c2125c07f941880c3010c019825b2001015e00d804300ae2254030806326c2125c2ee8033057e02dc77a8cc11dee4d241a781c10e5656fc76e40b7806611e444287f129a2422a02bc06100c64a0c9b0805300360024002803300860afc05b91331b423bec01d958705da13440d194d1010e11c4a2987f3056a49649a392b900ee015c0f840b780c2018c941936100a6006c00480050066010c15f82ed09a202dc660820f294200f4ac588871d264964043847128a64ae415a8057268e07c403b40b788b200cc23c888511061fc48c3924b2346070ca298f4a80c7006c00480050066010c0319133207a3bec6a595ac80c70024002804300663b14800845904ed018602180090461010e02a80431c6a011c15f801b0196010c0048e2a80870154030804700a2500c030804700a2036c035846d274e021c15f8009000a09f405b80e101d610c409c81352392327caae950d2af2177c25b84c701ea134c26a84cf25a615c401b81cf02321c9c0e6962502b60564bd7916f2cea07d433883eb0086018a075c05100d611b49d38087057e09f434b80630f2a02e421881352392327ca868027096e4d642698cfb0ae2261463340e181b60184099804681b7018415f801b008e032e02884312aba12fc035846d010e040c20b40b7abf60186004806121050276af7911280c30024002801b00da421202ac00909720012023c00925420012021c0e9005d0026021800908b65a1a021c055008d0026004804304fa01543ef404380aa02dc425803300aa010c004817080ab) (q (ReplayFast.packedGroup 6 0x90cbef8029031a046409e80eb00ea02940ab801b010a015c03d813701350216060813303a220148c293df01e9001600e833b010604f413e83d7000a021410b9141012a026410381be812b081c5224085803a00141eb827d010604f4042809914920c7c1038a90810b09f4530831f040e2c1a041c0ff0265008e0148023032d01de05980ea8047007419d80c3003a0cec0a893ad0a2e080c014810f0446020c011864f0eb2008439183f7017601ea011c01d067605449d685170406599403b8022810703acb38851702a211c40be87c9012e04841e0809e80ef145c19d8dc109c61c8c1fb834117760d845fe407188da4e9c69c402980a203ac042801b005204d423693a70862323c08080828053006c0738133012a026400d80eb00a202cc01e80af00521aec2ee936100ee129c2579349268e4e6c0388658805303ac059801d067608ac10d820700520b2c58282250169025607580b3003a0cec9d6822b0436081c07f813d148a2a348a082cb15220f5c04a4029a816032a00ec0eb010a007402881e90052041a057c0af032a5b140e041078266041c00d80e6820f006c041940b021500760cb801d0c4607a412595b118da5c4200ec0eb010a065c0f4824b2a5a56c40aa8765003a041c22184451a22047c0864107832e07a4125952d0032007407580b30eca0554ad882b303b60944b32974128f2188419681070c4207a43b2865b03ca0e8437481e105b107963e583f903c30b9c91041db83d21d940ed937b03c20e7c1ce86e906220b620f0d5d106720f0c05841db83d21d940864197832e046208fc44b015a047a001c05f08be000cb6241cf8e0a5e020e4c45d299d06fe52c821714c101564588d58809b04646ac80f4808b4e9c057401381fe46a4009984926ee1fcc00688090089004e07f82cb009a02e40ec952500361f940ed880710462a8cba98055002608140df41b5801606c20cbc197020506360c68156832f41a4099418d8266406c0814173864e08fa0b8c593282a059c0e440098012098a0b6c5df0e29059602a822f03b1052e2c981a68273000425b4129827604a40e741378eea118c2cc974e81d7002407540e382962a8c09b40b58036065c04a94090169037e00580da81a7002c0b8409f80520442041c06b08da038a019c13f02520522013c24503c90026004802701e9002609981732816042c01985350012027cbef80d2804f00cc09982730a6a154c0418103004e18ac04f8051280608ec12f40bb827a0b2c556809916c9009e29a81e1004e06c2019c1390231009e09c8119013e02ec12197df001206d404f81eb02da01d401f80ff02d207bc93880330eca009c15783a101be491c0a54033801205b401f80ff02d207bc0da81e9059604f41ed8033029605940c6922f155907be004812702aa05440f4814b05960f6c01941eb88ce07ac0f8815103dd07c623381f1018607ba0f8c24324e2027c0da84672fbe1d9401382af0742037c0f7c133280a055a0f5c7ff24b25814099418b85f20b9c082833481bf1d94b1f96d10ee212b42d18ba705b1009e1db801d02aa1d94121821f01be466c17c82f30d5e1dc4013818a83c301e40d8853502720464124804f2b5e084a03bc077035e175411085f70a8607820ead4132979071e260821c8387185c33341398a6a04e40e181332822040a0e1c00904ce05cc085940b026504e609c813282bb11a40ae41bda83e06f20a3c147025906f628294dc82ef129cbba41738012039a0b7c1e9019f06c411b8046814707cc55181b8813b071c0ec408983b62a8c05c408782e22a8c06c40718e8e07ba02cc0870789003e007925a8013027c05d82550426028c1378071013e011c36281e9028a147400d846f00b21bec0f581f125164a243df81630b1a00240e1405984de121431281e901121eec28e852500365f7c0bb93472eea558c273952b0db2476c0d8846f00b202742c69274813b01642c6859f013a09dc0534059826601e402c824c81475f7c067816f0292491c051416f803601c4237826f0b46144425593ff251205bc042825d2cd2558c3dd862525ea1b7c02186be82df075492381ce819f0464038851d003611bc137809f0b4634bc11d81d504ee02e2004c0ff2b3e089c40d8437001101c612a828900e2033c09cc32901e9033e041818880e30a2413780cf08d610c40ea81f702e6028c028950d239204fc232816f026a125c2579343114e461443e94d32fce12d403840cf8512006c137809f03aa06f40b980a3019e1b0c0f486c522d204e2144c26f0036027c023823b0425097e067813904be05ca11dc4ab00a24c7cad786c5103e599436f85a901761da411d91d8850b05041b44281803606c213fc86904f746ec0ec426f803609ba118c23d046109debca960484df040c0d8826f026509ce020869e84df4cacb02426b84a2054c3e1425f818204a420f425d810a156212dc7370e7a064212cc73d046e086493c87f5087a46c41ba42518112145c22540fb831e290c07d8a84833f17a422540fb81f6067c0cc422f845e011a0ccca5515ee0664543424f973a0a94605424d8b8e46b431d87e4847f1794092423383f64a4a118c51f0a425604a45422ba7320b6c3749562844f4f3c91f4039807e00e2040c0530101030e6e480c2843f0acc17240358aa600d210ec51f21e901c6c1e8070828f) (ReplayFast.packedGroup 6 0x9a4088401181d6034c0d3400f80ee47cc075801d001e16a428b97df026600443aa8045020612ac0c58049013a03fc2399567007a4e340c192b12b96573405c84b500be117497d94ce809303ac0228103001e00443aa87492fbe012421895cb0c8a50dc64f404981d6007409980db01d647cc099803b001e145c02281030b5243b409380110eaa1d7400e97df08e6559c9c6816f2562573425a80930fde21cc08581c901e90116075800f00221d543a4801d2fbe04cc0228049013a559c348818304f6219c439805b0172572c35f92b10bea4c0202dc0eb2fbe04cc22e94cf27d612d42f695cd3029011600e8064806f4ecc051401181d6007400785170266018c08180370d22011404e80ff027649bc3fa92bb2766016c05180110341016e09d813324de1fcc40495e724b21fbc07f807f07fa007400785a9276607d40f981a727624ddc8b2807d03be17242df805d00b6125c24d82110d42593c42383d103d100de075800f0a2e018c08185a9003a5f7c09981cf006e01ac034809d04f609b413880ff10e24744076802d0fda5be42fc905909ba01f410080d480d303ac00e800f0a2e018c08185a9006e073c09993b301fe04ec93793b126ee4594aa287f30fea16f400684970376496440492bb03da593c2a8807d058a07a4100801f059202fc0b981152df229a201bc00f0a2e018c01b810280c712ac9ee4037803a04cc01b945f276606e201bc133017203fc00e81332a4a09fc3f2401d81d6003c2d4851704fa5f7c0999741003a1a4c03a949701ca37040f48223047a125c25585bd0c8e049c08191af04a2018c2368012801f03ac01b86930d22003c03b8103013a01969d981b0808b03ac349869102fa01a452b80a2806f03ac0078133020600dc0be85a72ace457483480b6806f01dc023800f020600dc020c133023251fc3f9886b2a9601e201bc0eb001e040c022803700ee5f7c0208193003608c411e8065016d01060758133001e040c02080370362006c11e8081010e01ec2828143023a4ec2040c0eb00ee003c01b81b1047a5f7c02282310206019603291d102f205ec99382b107da0fbc0f4814101021a94ae395e281030ccc1d7816102450196075823d2fbe08c400d826904ca02042fe91bf0d6655c4199808f264e4e1c0558064811f03ac0bc9666810303ac132826900d611b4054842f098e0402034c0eb0c56559c0348102806f003c03b803680d34ecc04e403782064ecc023400f81d601dc08680ef2ace01a4040800f01d6020403b8069006e0434077956704da0114bef82d7051e474425a84c701da474c0b18705008e046407a81fb026600ec04787f523621fbc43e85050286164cb0585650e565a02040c0eb006e0434077826d008a01dcbef808100d60b5c1478271098e474c99396f111e5020603b804701de00dc08c80eb00a6559c099841528fe1fd48d884971ab2517c06c4069850203ba01bc0eb021a03bcab3801b00ee04cc2188037001e06ec1068080801f01a40fd800e80d304cc05c806300be0834034400f81d604cc03f800f25261fbc439820d013601b406595f900be117421086150791003e09981fb25261fcc92c81e70196171c007408183b2064c0dc97e328fd01a6023927f254608ca01bc0eb021a03bc218809504da11cc02297df010200dc03483ef042a0ac2034c0eb27b24f6a01bc0eb23e6014c13684732fbe0b8c03481c5035a4f6c01b85df02364b22040c0eb23e6043407780452fbe014c218809504da11cc03b8239054202041718069035a4f6c01b8113023603342c2816d074e078a040c0eb021a03bc02297df054208e40298431012a006c03b80a12602189c3128081268e54ac0e3821d05f6135c0e740a1a3fa16dc0f1951503b9025607582ef11d2025405040ef81d603bc08680770212047c21882d7098e03ac03b809d24de1fd495d81b101d6327c035846d2fbe04cc069810f0b26567c0b191d12eda09a4c26870506250426075810d008a5f7c09a81090097012c073410981d611b421882d7097e133c0848412826b47cc075810d008a03bcbef813508da10c416b8c9f098e12fc03781090caa4e3420980bf0a424d1c0bd85f7020104d60738121809603aa05bc0eb02d62a8c05b40ef81d601dcbef84710a3a05dc2d392892bf6047c07780ae823f03ac08f8132821b03ac03b81330d221a4c08695fb023f027406dc0a30016517c06d410d8d261a4403b810d01d6002c073410d83b204340c9410f836e03aa086c0eb03e6069c23181330146052ca3f82d714ae1fbc25a81632e890116075804515461af40e04107808a2a8c0e040a3814603aa080c2fb23a61c149ae40fb828a00ec12c40d59502297c3048a7e81a31ce423181bd21e5030e07d818f0332066c0ce8a5280ab00ec02a4015802a4cfa007c2350076529c412800f0fe502ee12385dd26c24d2432c40918a0a024205ac125004a58c2057c17d0a56470c6ad40a581d6042c04fc1332bf641a40814099828e059204bd3a70ba646fc10485fd0d6247441778283030d025631285fe810b03fc96e407b8b26021a025caa30215008e23880ea803b01dc0964005803a03ac002813300460cec9d6815b0052040c05982c10036012c0ab812d07ae034407a807b0fca201cb00849701a901ee075813301665a7c0964005803a006c0118005025a)))) (q (q (ReplayFast.packedGroup 6 0x66075801305024ecc08195fb0031006e0068156802703ac0598046802303ac02b8aa30195003e07580e3001b01dc023800d00360074022400d81d604cc01d801d00ee00440f4810303fa003c01b808d2762517c00980ff26ee1fcc2de80cb001a4964404823d2d9207b2007c01d020600440fe8133007601dc0f4800f009203fc1ed9069011a4ecc02d87f5257606840d48163053655a2007c01d0206003c0998021004a41a40c84025804200c4010805500490086075801d005a00ac52b8055004100ae07591f3005a145c236844b00c600440fe801d020607a40b1817d004200ac32180f503a65cb440d4031802207a409e816301ce00c40688118806303ac0be80f4805b003c079402581d600440f48077027a00740078133004a474452b80bf2bae008403a402581d6003c008807700b204cc01d81e9016e0244043401d803a006603b8019008d00768f980eb003a145c03b8011001e5f7c012807101e64d84099804701d607a409e80ff07b6006c0ff956b0fea4aec0d0816301ee4742012c00f01e603ac007806b004a09b43e4801d08da094431382710f1e5f7c03b801123e603ac23682510c4e01ac13893a70a2e07a4a0186452b9610c402992f525a6327c0168253019e1c0c33581ca804b007428b8040803b03ac8f9801d02f6003cbef801100ee009400d806300ba16ac02c81e9027a00c4236843105ae04440b09283097e035c0378413089607e425785210ed6541200ec0eb001e5f7c0088077004a006c031805d0b5601640f4813d006200748e880bf053205840d9401d81d60044018846d003a4742018c0eb2fbe003c0088077004a006c031805d00b207a409980b701e600c404387390a0a057a02ed1f301d611c40be851d02ee356c2259413015e2124037405981d61634074852b02fa082a012c0eb002201dc00780250b1a02bc074402580ee00440f4800f026606c4012819101f60732012c0eb001e00440f480770362096c3b683db00b20274136805d0b5605f43e4802502c2606202ecc0b055e315202cc01103d204cc007807707b6096c09e803b046e08643fb87f510ae4aec14281a5064e058c6ad85ab049d004607580b30022011a02ac0eb017e295c8e8846d001e1474b518035237e196a018c08901d5004600880198266517c085401181d60044136800f026601ac8e887c902c60064018803b024e02343fa92bb01d24632018c01100360114075801104da01ac3e4800f003203a42d5843102762b2a00cc0eb0022054cae58517274e5f7c00c80a90bea1d442a780eb09c64dba00cc0eb00224e9c23997df04d5004600880190062145c020804580ca040a020c0eb23e611b4a018645271a014cbad403180620066075801900c600440a997df0eca58fc13084ad273a02b4128401981d6004400c844508da00c4120963f2e2212ac2de813b2762040a018c08b0266517c022401981d600440a98771004a02c414c829d2eda003c00c85172caa47e404580410062319c0249747062500c68f980eb0062054c3b8802500c602c4148829d2eda033428b97df0b861d943a880812eb616d45aa404181d6022c008803102a61dc401280b1053a095c00780190a2e59548fc84d909ca13bcb1f955d00d100c607585172caa0cb40a98771004a018cbef80c90162099417d8299053a003c00c91f92e8201240a6832301850066075800f08e205f42d181d52565004607597df00820044238817d0a3a018c01882152eda009400c8067024a0cb402c403181d614740be8239001e00c4a09808f024a009418c87c92c620b3c13291f525c100c6075805500c614740be8471001e5f7c295815d0b1601ec929805d09b2021401896bd18ce0a749ed408581d608e40be807b0126009418c87c906de0212049c0eb0a3a05f400794bd024a009418c87c9296a021614e8c6680ab03ac031851d02fa11c411c800f2fbe01542c584c500f64c9c040c11707020e4c18c812480f703ac13483e5065a0f3202ac0eb0a3a05f4a0980b504f100d607584712d46057419591d08023010411c808b001e16ac074807b00aa1cac008819102d6062402d8775006a1d8432584f918a20ab462d860b16a10046045813302be51fc0a185050fea00448d88537092e4d8424f810280ab020403d800f01d216ac02a8189010a05d202ac0eb010201ec007808b01d216ac020823900aa064402d803514ae0abc0eb965280ab020403d800f011603a42d580410266015424b849f010a040c9b08048810b03ac099947f0fea4aec042959f079e058c52b83f0810303ac00780e900c60104bef8133010e017405b850528fe050c0af87f50e561cd48d880a3080602ec081407b81d6003c2d5813301f2575ca9787910f16474417882e10d6a021c05b8105099a0dac02a40418232010407580e715460292020c08b001e04cc2d580e900821a540248011030a14143ba81f30e6a057a020c0eb001e16ac02080e702062a8c07a846301d6003c09980f3021600d416b814314ae12d40b1827480eb07a43b6803b02de024c3fa91b100ea096c5d580e701e61dd407a40758346064cb9081a680d3042c07381b101e603d43ba807f03862c0462788d10ab604c202ec0eb001e01740b4404981d6003c024816880c7041c075405d9546029a02dc10f0325012600581a2808b03ac06f80a2803b) (q (ReplayFast.packedGroup 4 0x4c095803b011a1fbc8c294148017039c32e81210016003c07591f30862327c00682d7097e57ec23680632fbe01bc9c680970c8a067c32982a71ac9003e0758013011606d2005c0eb0026022c00581b10cba018cbef800f0206005400880f4802b004c00690ef02ad0046006815701d61fd48d88013020601fc1fe87ef03be21f423180170cba018cbef800f154604cc01d812b02ce0044872861b018a031c070801d01e600540268119093a164c16e9636803b118c3ba8599239d0056bef97790b7a00aa008c12b0029003e009800f020600449d981b1003e00742e68078803b004c099803b081a21c43fc801d0119007e07580130116003407e801f0b7a04a49d8401f81d608f432d948b003e486415880ab244e169c01a401181d60064025400f8026040c0328103001e007400995450021007607591f308e2004c0068127027e04ac94f8148802303ac8f98693003211c4008809f14ae0074036400f8026040c010953b092e0a8c012800f0116003411e85bd1a2a04a41628133005a1fcc40492c4801f03ac00c800d001e027c52b814902fe0604b0c402180320084433402da1de004a015d3b100250096009808b001a5edc00c8133007602343f7802190e603ac8f9869308e204cc0738cff0216029452b8119003b060428885d101e1) (ReplayFast.packedGroup 3 0x6c00a810a804b04cc007800301e6020c1078133001e591400cd2e31061002e21880188007002c00981b1001e088c116822903d201e40ac97df020656c4b1281190266049c0a780ff007a055c0108509018205c407a80150216000c01280e70fca01840009137092e5bbca95804301e5007e102801e8007000c0074027809e009a00cc02900310096010919c8047008c9444021841e003a00fc229001a0a32005c00b0131007609c80ea8037002c0174019825e03aa00bc00b14cd000600080ea802b57ec075401381d6002c1b24011801602f2007c00b0259003601f882f1062208c039400b8036002c00c80f50266))) (q (ReplayFast.packedGroup 2 0x843ca80790b8e007c00683d3050e002c085805f276e464c01c87e50356208c004800730a620aa00bc3d700320a32000c00100a204cc007807d0fca1fac4038833051a0a1c1eb825703d20914ad880170066006ca95801d092e4d1c06e81af058a009a00dd5110045005607380250f2a004c08181332816) (q (ReplayFast.packedGroup 1 0x40084003800a0042000c1b10026040c099800f0006009400a865d0106008400b81e9000e56c467d811902ae05c407a85a700860002003c00f0266) (ReplayFast.packedGroup 0 0x6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37752 : (runProg 6 (evenMask 217) (s37752,get4 s37752 0) p37752).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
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
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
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
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2556 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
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
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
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
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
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
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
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
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [24, 58] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [24, 58] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [24, 58] 0 1 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 20] [24] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 20] [58] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [24] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [58] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6117 := (m.poolC false [6, 20] [24] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6241 := (m.poolC false [12, 20] [24] 0 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6349 := (m.poolC false [17, 20] [24] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6401 := (m.poolC false [20, 23] [24] 0 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6405 := (m.poolC false [20, 29] [24] 0 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6409 := (m.poolC false [20, 33] [24] 0 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6411 := (m.poolC false [20, 33] [58] 0 0 (by decide))
  have Z6413 := (m.poolC false [20, 34] [24] 0 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 34] [58] 0 1 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6419 := (m.poolC false [20, 39] [58] 0 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6425 := (m.poolC false [20, 45] [24] 0 0 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6429 := (m.poolC false [20, 46] [24] 0 0 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6445 := (m.poolC false [20, 63] [24] 0 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h16 h21 h36 h38 h52 h56 h68 h72 h74 h80 h85 h102 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s37752 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3386,(R (R Z7492 u21 21) u85 85),(R u1 Z3 1)⟩,⟨Z989,Z4620,Z989,Z989⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5724,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R Z2645 u116 116),(R Z6769 u68 68),(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3666,(R (R Z7592 u21 21) u85 85),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1203,(R Z5051 u56 56),Z1203,Z1203⟩,⟨Z2064,(R Z5974 u68 68),Z2064,Z2064⟩,⟨Z2853,(R Z6875 u68 68),Z2853,Z2853⟩⟩,⟨⟨(R u16 (R u10 Z577 10) 16),Z3886,Z7736,(R u16 (R u10 Z577 10) 16)⟩,⟨(R u27 Z1396 27),(R Z5309 u56 56),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2275 108),(R (R Z6242 u21 21) u85 85),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u108 Z3090 108),(R Z7011 u104 104),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨Z770,Z4344,Z770,Z770⟩,⟨Z1536,Z5453,Z1536,Z1536⟩,⟨Z2429,(R Z6538 u104 104),Z2429,Z2429⟩,⟨Z3245,Z7143,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3475,Z7516,(R u65 Z23 65)⟩,⟨(R (R Z1041 u68 68) u116 116),(R Z4680 u56 56),(R (R Z1041 u68 68) u116 116),(R (R Z1041 u68 68) u116 116)⟩,⟨(R Z1788 u36 36),(R Z5760 u36 36),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u101 Z2732 101),(R Z6803 u68 68),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R Z322 u8 8),Z3721,(R (R Z7620 u21 21) u85 85),(R Z322 u8 8)⟩,⟨(R u72 Z1239 72),Z5090,(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨(R u10 Z2136 10),(R Z6020 u68 68),(R u10 Z2136 10),(R u10 Z2136 10)⟩,⟨(R u57 Z2929 57),Z6921,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z668,Z4124,Z7766,Z668⟩,⟨(R u91 Z1429 91),Z5352,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u101 Z2322 101),Z6289,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z3143 121),Z7057,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u16 (R Z798 u8 8) 16),Z4444,(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨Z1552,(R Z5503 u56 56),Z1552,Z1552⟩,⟨(R u16 Z2455 16),Z6596,(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3274,Z7311,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3574,(R Z7540 u104 104),(R u1 Z39 1)⟩,⟨Z1136,Z4732,Z1136,Z1136⟩,⟨(R u101 Z1894 101),(R (R Z5785 u36 36) u56 56),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2781,(R Z6823 u68 68),Z2781,Z2781⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z3799,Z7649,(R u10 (R u1 Z411 1) 10)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5139,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2200 108),Z6068,(R u108 Z2200 108),(R u108 Z2200 108)⟩,⟨Z2946,(R (R Z6960 u21 21) u85 85),Z2946,Z2946⟩⟩,⟨⟨(R u16 Z685 16),Z4184,Z7796,(R u16 Z685 16)⟩,⟨Z1503,Z5383,Z1503,Z1503⟩,⟨Z2367,(R (R Z6405 u21 21) u85 85),Z2367,Z2367⟩,⟨Z3182,Z7090,Z3182,Z3182⟩⟩,⟨⟨Z905,Z4520,Z905,Z905⟩,⟨(R u91 Z1590 91),Z5602,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u52 Z2545 52),Z6678,(R u52 Z2545 52),(R u52 Z2545 52)⟩,⟨Z3304,(R Z7335 u104 104),Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3616,(R (R Z7569 u21 21) u85 85),(R u1 Z99 1)⟩,⟨Z1173,Z4955,Z1173,Z1173⟩,⟨(R u37 Z1971 37),(R Z5857 u56 56),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2824,(R Z6847 u68 68),Z2824,Z2824⟩⟩,⟨⟨(R u10 Z484 10),Z3854,Z7688,(R u10 Z484 10)⟩,⟨(R u91 Z1379 91),(R Z5183 u56 56),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2259 108),Z6130,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u121 Z2978 121),Z6989,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R (R Z723 u74 74) u80 80),Z4272,Z7846,(R (R Z723 u74 74) u80 80)⟩,⟨Z1519,Z5417,Z1519,Z1519⟩,⟨Z2403,(R (R Z6438 u21 21) u85 85),Z2403,Z2403⟩,⟨Z3202,Z7116,Z3202,Z3202⟩⟩,⟨⟨Z932,(R Z4564 u36 36),Z932,Z932⟩,⟨(R u16 Z1626 16),(R Z5649 u56 56),(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R Z2588 u116 116),(R Z6734 u68 68),(R Z2588 u116 116),(R Z2588 u116 116)⟩,⟨Z3341,Z7368,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3415,(R (R Z7498 u21 21) u85 85),(R u1 Z7 1)⟩,⟨Z1003,Z4656,Z1003,Z1003⟩,⟨Z1712,Z5735,Z1712,Z1712⟩,⟨(R u52 Z2656 52),(R Z6774 u68 68),(R u52 Z2656 52),(R u52 Z2656 52)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3692,(R (R (R Z7597 u21 21) u85 85) u104 104),(R u101 (R u65 Z238 65) 101)⟩,⟨(R (R Z1225 u8 8) u56 56),Z5072,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u121 Z2093 121),(R Z5984 u68 68),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2857,(R Z6882 u68 68),Z2857,Z2857⟩⟩,⟨⟨Z621,Z4072,(R Z7742 u104 104),Z621⟩,⟨(R u27 Z1401 27),(R Z5317 u36 36),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u37 Z2285 37),Z6254,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3105,Z7022,Z3105,Z3105⟩⟩,⟨⟨(R Z774 u80 80),Z4360,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1540,Z5461,Z1540,Z1540⟩,⟨Z2433,Z6548,Z2433,Z2433⟩,⟨Z3257,(R Z7149 u104 104),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3538,(R Z7523 u104 104),(R u65 Z27 65)⟩,⟨Z1108,(R Z4696 u56 56),Z1108,Z1108⟩,⟨Z1813,(R Z5771 u36 36),Z1813,Z1813⟩,⟨(R Z2748 u85 85),(R (R (R Z6807 u21 21) u68 68) u85 85),(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R u72 Z332 72),Z3743,(R (R Z7625 u21 21) u85 85),(R u72 Z332 72)⟩,⟨(R u72 Z1244 72),Z5101,(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨Z2148,(R Z6026 u68 68),Z2148,Z2148⟩,⟨(R u121 Z2933 121),Z6926,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u16 (R u10 Z672 10) 16),Z4140,(R Z7773 u104 104),(R u16 (R u10 Z672 10) 16)⟩,⟨(R Z1469 u21 21),(R Z5363 u36 36),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2342,Z6358,Z2342,Z2342⟩,⟨Z3155,Z7062,Z3155,Z3155⟩⟩,⟨⟨(R u16 (R Z803 u8 8) 16),Z4460,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R u27 Z1559 27),Z5507,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u108 Z2473 108),(R Z6609 u104 104),(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3283,Z7317,Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3589,(R Z7545 u104 104),(R u10 (R u1 Z43 1) 10)⟩,⟨Z1140,Z4910,Z1140,Z1140⟩,⟨(R u101 Z1898 101),(R Z5813 u56 56),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2788,(R Z6829 u68 68),Z2788,Z2788⟩⟩,⟨⟨(R u65 Z443 65),Z3814,Z7655,(R u65 Z443 65)⟩,⟨(R u10 Z1321 10),Z5147,(R u10 Z1321 10),(R u10 Z1321 10)⟩,⟨Z2207,Z6078,Z2207,Z2207⟩,⟨(R u57 Z2950 57),(R (R Z6965 u21 21) u85 85),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u10 Z689 10),Z4200,(R Z7807 u104 104),(R u10 Z689 10)⟩,⟨Z1507,Z5397,Z1507,Z1507⟩,⟨(R Z2376 u102 102),(R (R Z6411 u21 21) u85 85),(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨Z3187,(R (R Z7097 u21 21) u85 85),Z3187,Z3187⟩⟩,⟨⟨Z909,Z4536,Z909,Z909⟩,⟨(R u91 Z1597 91),Z5607,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u52 Z2555 52),(R Z6717 u68 68),(R u52 Z2555 52),(R u52 Z2555 52)⟩,⟨Z3308,Z7347,Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3633,(R (R Z7575 u21 21) u85 85),(R u65 Z126 65)⟩,⟨Z1182,(R Z4998 u56 56),Z1182,Z1182⟩,⟨(R u101 Z1995 101),(R Z5870 u56 56),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R Z2831 u56 56),(R Z6853 u68 68),(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R u27 Z531 27),Z3861,Z7696,(R u27 Z531 27)⟩,⟨(R u91 Z1383 91),Z5191,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2263 108),Z6146,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u121 Z2982 121),Z6995,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u16 Z729 16),Z4284,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1524,Z5436,Z1524,Z1524⟩,⟨Z2407,Z6449,Z2407,Z2407⟩,⟨Z3206,Z7125,Z3206,Z3206⟩⟩,⟨⟨Z936,(R (R Z4574 u36 36) u56 56),Z936,Z936⟩,⟨Z1643,(R (R Z5668 u36 36) u56 56),Z1643,Z1643⟩,⟨Z2592,(R Z6738 u68 68),Z2592,Z2592⟩,⟨Z3355,(R Z7375 u104 104),Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3443,Z7503,(R u1 Z11 1)⟩,⟨(R u52 Z1009 52),(R Z4660 u56 56),(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨Z1752,(R Z5743 u56 56),Z1752,Z1752⟩,⟨(R (R u52 (R Z2672 u36 36) 52) u56 56),(R (R (R Z6793 u21 21) u68 68) u85 85),(R (R u52 (R Z2672 u36 36) 52) u56 56),(R (R u52 (R Z2672 u36 36) 52) u56 56)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3707,(R (R Z7603 u21 21) u85 85),(R (R Z271 u8 8) u38 38)⟩,⟨(R u72 Z1230 72),Z5077,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R u121 Z2106 121),(R Z5994 u68 68),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2894,Z6891,Z2894,Z2894⟩⟩,⟨⟨Z643,Z4088,(R Z7747 u104 104),Z643⟩,⟨(R u91 Z1421 91),Z5324,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u101 Z2304 101),(R Z6261 u104 104),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 Z3116 57),Z7028,(R u57 Z3116 57),(R u57 Z3116 57)⟩⟩,⟨⟨(R u16 Z781 16),(R Z4384 u36 36),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1544,(R Z5467 u36 36),Z1544,Z1544⟩,⟨Z2438,Z6564,Z2438,Z2438⟩,⟨Z3262,Z7164,Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3547,Z7529,(R u65 Z31 65)⟩,⟨Z1112,(R Z4710 u56 56),Z1112,Z1112⟩,⟨(R u108 Z1846 108),(R (R Z5775 u36 36) u56 56),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2762,(R (R (R Z6812 u21 21) u68 68) u85 85),Z2762,Z2762⟩⟩,⟨⟨Z352,Z3749,(R (R Z7632 u21 21) u85 85),Z352⟩,⟨Z1249,Z5120,Z1249,Z1249⟩,⟨Z2160,(R (R Z6052 u21 21) u85 85),Z2160,Z2160⟩,⟨(R u121 Z2938 121),Z6931,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u10 Z676 10),Z4148,Z7784,(R u10 Z676 10)⟩,⟨(R Z1494 u85 85),Z5372,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R Z2351 u38 38),Z6368,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3168,Z7067,Z3168,Z3168⟩⟩,⟨⟨(R u65 Z872 65),(R Z4476 u36 36),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u27 Z1566 27),(R Z5568 u56 56),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u121 Z2516 121),(R Z6621 u104 104),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3294,(R (R Z7323 u21 21) u85 85),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3596,Z7556,(R u65 Z68 65)⟩,⟨(R Z1144 u85 85),Z4921,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R (R u101 Z1904 101) u102 102),Z5842,(R (R u101 Z1904 101) u102 102),(R (R u101 Z1904 101) u102 102)⟩,⟨Z2797,(R Z6836 u68 68),Z2797,Z2797⟩⟩,⟨⟨(R u10 Z471 10),Z3820,(R Z7662 u104 104),(R u10 Z471 10)⟩,⟨Z1351,(R Z5155 u36 36),Z1351,Z1351⟩,⟨(R u108 Z2251 108),Z6089,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u57 Z2955 57),(R (R Z6970 u21 21) u85 85),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z706,(R Z4216 u36 36),(R Z7815 u104 104),Z706⟩,⟨Z1511,Z5402,Z1511,Z1511⟩,⟨(R Z2381 u102 102),(R (R (R Z6417 u21 21) u85 85) u104 104),(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨Z3194,(R (R Z7102 u21 21) u85 85),Z3194,Z3194⟩⟩,⟨⟨Z920,Z4544,Z920,Z920⟩,⟨(R u16 Z1609 16),Z5633,(R u16 Z1609 16),(R u16 Z1609 16)⟩,⟨Z2566,(R Z6722 u68 68),Z2566,Z2566⟩,⟨Z3313,Z7357,Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3641,(R (R (R Z7580 u21 21) u85 85) u104 104),(R Z139 u68 68)⟩,⟨Z1194,Z5011,Z1194,Z1194⟩,⟨(R u101 Z1999 101),(R Z5922 u104 104),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2839,(R (R Z6858 u68 68) u104 104),Z2839,Z2839⟩⟩,⟨⟨(R u91 Z548 91),Z3874,Z7703,(R u91 Z548 91)⟩,⟨(R u91 Z1388 91),Z5236,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2267 108),Z6157,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7000,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u16 Z734 16),(R Z4300 u56 56),(R u16 Z734 16),(R u16 Z734 16)⟩,⟨Z1528,Z5441,Z1528,Z1528⟩,⟨Z2414,(R Z6464 u104 104),Z2414,Z2414⟩,⟨Z3210,Z7131,Z3210,Z3210⟩⟩,⟨⟨(R u91 Z967 91),(R Z4584 u36 36),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z1653 u80 80),Z5690,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u52 Z2600 52),(R Z6743 u68 68),(R u52 Z2600 52),(R u52 Z2600 52)⟩,⟨Z3373,Z7386,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3469,Z7509,(R u65 Z19 65)⟩,⟨(R Z1037 u116 116),Z4668,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z1762,Z5750,Z1762,Z1762⟩,⟨(R u37 Z2706 37),(R Z6797 u68 68),(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R u72 Z287 72),Z3715,(R (R (R Z7609 u21 21) u85 85) u104 104),(R u72 Z287 72)⟩,⟨(R u72 Z1235 72),(R Z5084 u56 56),(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R u10 Z2124 10),(R Z6006 u68 68),(R u10 Z2124 10),(R u10 Z2124 10)⟩,⟨(R Z2909 u104 104),Z6896,(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨Z654,(R Z4108 u56 56),Z7758,Z654⟩,⟨(R u91 Z1425 91),(R Z5342 u36 36),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u101 Z2313 101),Z6273,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z3136 121),Z7035,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u16 Z789 16),Z4424,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1548,(R Z5472 u36 36),Z1548,Z1548⟩,⟨(R u16 Z2445 16),(R Z6571 u104 104),(R u16 Z2445 16),(R u16 Z2445 16)⟩,⟨Z3267,Z7171,Z3267,Z3267⟩⟩⟩,⟨⟨⟨Z35,Z3566,Z7534,Z35⟩,⟨Z1132,Z4722,Z1132,Z1132⟩,⟨(R u37 Z1880 37),(R Z5780 u36 36),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R (R Z2777 u38 38) u56 56),(R (R (R Z6817 u21 21) u68 68) u85 85),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u104 104),Z3763,Z7643,(R (R (R u72 Z403 72) u80 80) u104 104)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5131,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R Z2193 u44 44),Z6064,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2942 121),Z6953,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z680,Z4163,Z7789,Z680⟩,⟨(R Z1499 u85 85),(R (R Z5378 u36 36) u56 56),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2358,Z6378,Z2358,Z2358⟩,⟨Z3174,Z7085,Z3174,Z3174⟩⟩,⟨⟨Z896,Z4504,Z896,Z896⟩,⟨(R u91 Z1580 91),Z5596,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u121 Z2532 121),(R Z6628 u104 104),(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3299,(R (R Z7330 u21 21) u85 85),Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3604,Z7564,(R u1 Z89 1)⟩,⟨Z1158,Z4937,Z1158,Z1158⟩,⟨(R u37 Z1961 37),Z5850,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R Z2804 u102 102),(R Z6842 u68 68),(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R u10 Z480 10),Z3833,Z7675,(R u10 Z480 10)⟩,⟨(R Z1357 u74 74),Z5175,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u108 Z2255 108),Z6100,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u121 Z2974 121),Z6980,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R (R Z719 u74 74) u80 80),Z4244,Z7835,(R (R Z719 u74 74) u80 80)⟩,⟨Z1515,(R Z5413 u56 56),Z1515,Z1515⟩,⟨Z2392,(R (R Z6425 u21 21) u85 85),Z2392,Z2392⟩,⟨Z3198,Z7109,Z3198,Z3198⟩⟩,⟨⟨Z927,Z4552,Z927,Z927⟩,⟨Z1621,Z5640,Z1621,Z1621⟩,⟨Z2584,(R Z6728 u68 68),Z2584,Z2584⟩,⟨Z3317,(R Z7362 u104 104),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3651,(R (R Z7587 u21 21) u85 85),(R Z165 u36 36)⟩,⟨(R Z1198 u85 85),Z5039,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R Z5958 u68 68),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨Z2847,(R Z6869 u68 68),Z2847,Z2847⟩⟩,⟨⟨(R u91 Z558 91),Z3880,Z7724,(R u91 Z558 91)⟩,⟨(R u91 Z1392 91),(R Z5264 u56 56),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u108 Z2271 108),Z6164,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7006,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z761,Z4320,Z761,Z761⟩,⟨Z1532,Z5447,Z1532,Z1532⟩,⟨Z2420,Z6509,Z2420,Z2420⟩,⟨Z3233,Z7136,Z3233,Z3233⟩⟩,⟨⟨(R u91 Z979 91),Z4604,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R Z1657 u80 80),(R (R Z5713 u36 36) u56 56),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2639,(R Z6765 u68 68),Z2639,Z2639⟩,⟨Z3380,Z7395,Z3380,Z3380⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3390,(R (R (R Z7493 u21 21) u85 85) u104 104),(R u1 Z4 1)⟩,⟨(R u52 Z999 52),(R Z4636 u56 56),(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5728 u56 56),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2646,(R Z6770 u68 68),Z2646,Z2646⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3689,(R (R Z7594 u21 21) u85 85),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1206,(R Z5053 u56 56),Z1206,Z1206⟩,⟨(R u57 Z2067 57),(R (R (R Z5977 u21 21) u68 68) u85 85),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2854,(R Z6876 u68 68),Z2854,Z2854⟩⟩,⟨⟨(R u16 Z582 16),Z4052,Z7738,(R u16 Z582 16)⟩,⟨(R u27 Z1398 27),Z5312,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2276,Z6245,Z2276,Z2276⟩,⟨(R u108 Z3094 108),(R Z7013 u104 104),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨(R Z771 u80 80),Z4348,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1537,(R Z5454 u36 36),Z1537,Z1537⟩,⟨Z2430,(R Z6539 u104 104),Z2430,Z2430⟩,⟨Z3246,Z7144,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3489,Z7519,(R u65 Z24 65)⟩,⟨Z1095,Z4684,Z1095,Z1095⟩,⟨Z1799,(R Z5767 u36 36),Z1799,Z1799⟩,⟨(R u101 Z2734 101),(R Z6804 u68 68),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R Z323 u8 8),Z3722,(R (R Z7621 u21 21) u85 85),(R Z323 u8 8)⟩,⟨Z1240,Z5091,Z1240,Z1240⟩,⟨(R Z2138 u44 44),(R Z6022 u68 68),(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u121 Z2930 121),Z6922,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z669,Z4130,Z7768,Z669⟩,⟨(R u91 Z1430 91),(R Z5353 u36 36),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2325,(R (R Z6349 u21 21) u85 85),Z2325,Z2325⟩,⟨(R u121 Z3144 121),Z7058,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u16 (R Z799 u8 8) 16),Z4448,(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨Z1553,(R Z5504 u56 56),Z1553,Z1553⟩,⟨(R u108 Z2462 108),Z6600,(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨Z3276,(R Z7312 u104 104),Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3575,(R Z7541 u104 104),(R u10 (R u1 Z40 1) 10)⟩,⟨Z1137,Z4904,Z1137,Z1137⟩,⟨(R u101 Z1895 101),(R Z5787 u36 36),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2783,(R Z6824 u68 68),Z2783,Z2783⟩⟩,⟨⟨(R u10 (R u1 Z415 1) 10),Z3810,Z7650,(R u10 (R u1 Z415 1) 10)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5141,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2201 108),(R Z6070 u104 104),(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u57 Z2947 57),(R (R Z6961 u21 21) u85 85),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u16 Z686 16),Z4188,(R Z7803 u104 104),(R u16 Z686 16)⟩,⟨Z1504,(R Z5386 u56 56),Z1504,Z1504⟩,⟨Z2368,(R (R Z6406 u21 21) u85 85),Z2368,Z2368⟩,⟨Z3183,Z7092,Z3183,Z3183⟩⟩,⟨⟨Z906,Z4526,Z906,Z906⟩,⟨(R u91 Z1591 91),Z5603,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2548,Z6681,Z2548,Z2548⟩,⟨Z3305,Z7338,Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3619,(R (R (R Z7570 u21 21) u85 85) u104 104),(R u1 Z100 1)⟩,⟨(R Z1174 u21 21),(R Z4962 u56 56),(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u37 Z1972 37),(R Z5859 u56 56),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R Z2827 u56 56),(R (R Z6848 u68 68) u104 104),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R u10 Z485 10),Z3858,Z7691,(R u10 Z485 10)⟩,⟨(R u91 Z1380 91),(R Z5187 u56 56),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2260 108),Z6136,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u121 Z2979 121),Z6990,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z724,(R Z4274 u36 36),Z7848,Z724⟩,⟨Z1520,Z5431,Z1520,Z1520⟩,⟨Z2404,(R (R Z6441 u21 21) u85 85),Z2404,Z2404⟩,⟨Z3203,Z7118,Z3203,Z3203⟩⟩,⟨⟨Z933,(R Z4568 u36 36),Z933,Z933⟩,⟨Z1628,(R Z5659 u56 56),Z1628,Z1628⟩,⟨(R Z2589 u116 116),(R (R (R Z6735 u21 21) u68 68) u85 85),(R Z2589 u116 116),(R Z2589 u116 116)⟩,⟨Z3351,Z7369,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3417,(R (R Z7499 u21 21) u85 85),(R u1 Z8 1)⟩,⟨(R u52 Z1004 52),(R Z4657 u56 56),(R u52 Z1004 52),(R u52 Z1004 52)⟩,⟨(R (R Z1734 u36 36) u38 38),Z5736,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u52 Z2662 52),(R Z6776 u68 68),(R u52 Z2662 52),(R u52 Z2662 52)⟩⟩,⟨⟨Z247,Z3694,(R (R Z7599 u21 21) u85 85),Z247⟩,⟨(R (R Z1226 u8 8) u56 56),Z5073,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u121 Z2096 121),(R Z5985 u68 68),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2858,(R Z6883 u68 68),Z2858,Z2858⟩⟩,⟨⟨Z639,Z4076,(R Z7743 u104 104),Z639⟩,⟨(R u27 Z1402 27),Z5318,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u37 Z2287 37),Z6256,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u57 Z3106 57),Z7024,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R Z775 u80 80),Z4364,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1541,Z5462,Z1541,Z1541⟩,⟨Z2434,Z6550,Z2434,Z2434⟩,⟨Z3258,(R Z7150 u104 104),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3539,Z7525,(R u65 Z28 65)⟩,⟨Z1109,Z4700,Z1109,Z1109⟩,⟨Z1814,(R Z5772 u36 36),Z1814,Z1814⟩,⟨Z2753,(R (R (R Z6808 u21 21) u68 68) u85 85),Z2753,Z2753⟩⟩,⟨⟨(R u72 Z334 72),Z3745,(R (R Z7626 u21 21) u85 85),(R u72 Z334 72)⟩,⟨Z1245,Z5115,Z1245,Z1245⟩,⟨(R u108 Z2154 108),(R Z6027 u68 68),(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u121 Z2934 121),Z6927,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u16 Z673 16),Z4142,(R Z7774 u104 104),(R u16 Z673 16)⟩,⟨Z1470,Z5366,Z1470,Z1470⟩,⟨Z2345,Z6362,Z2345,Z2345⟩,⟨Z3158,Z7063,Z3158,Z3158⟩⟩,⟨⟨(R u1 Z833 1),Z4464,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R u27 Z1560 27),Z5508,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z6612 u104 104),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3291,Z7318,Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z3591,Z7552,(R u10 (R u1 Z44 1) 10)⟩,⟨Z1141,Z4914,Z1141,Z1141⟩,⟨(R u101 Z1899 101),(R Z5819 u56 56),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2790,(R Z6830 u68 68),Z2790,Z2790⟩⟩,⟨⟨(R u65 Z447 65),Z3816,Z7657,(R u65 Z447 65)⟩,⟨(R u10 Z1324 10),(R Z5150 u36 36),(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨Z2209,Z6079,Z2209,Z2209⟩,⟨(R u57 Z2951 57),(R (R Z6966 u21 21) u85 85),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u10 Z690 10),Z4204,(R Z7809 u104 104),(R u10 Z690 10)⟩,⟨Z1508,(R Z5399 u56 56),Z1508,Z1508⟩,⟨(R Z2377 u102 102),(R (R Z6413 u21 21) u85 85),(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨Z3188,(R (R Z7098 u21 21) u85 85),Z3188,Z3188⟩⟩,⟨⟨Z913,(R Z4538 u56 56),Z913,Z913⟩,⟨(R u91 Z1598 91),(R Z5610 u36 36),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u52 Z2556 52),(R (R (R Z6718 u21 21) u68 68) u85 85),(R u52 Z2556 52),(R u52 Z2556 52)⟩,⟨Z3310,Z7351,Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3635,(R (R Z7577 u21 21) u85 85),(R u65 Z127 65)⟩,⟨Z1183,Z5003,Z1183,Z1183⟩,⟨(R u101 Z1996 101),(R Z5871 u56 56),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2833,(R Z6854 u68 68),Z2833,Z2833⟩⟩,⟨⟨(R u91 Z541 91),Z3864,Z7699,(R u91 Z541 91)⟩,⟨(R u91 Z1384 91),(R Z5204 u56 56),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2264 108),Z6148,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨Z2998,Z6996,Z2998,Z2998⟩⟩,⟨⟨(R u16 Z731 16),Z4288,(R u16 Z731 16),(R u16 Z731 16)⟩,⟨Z1525,Z5437,Z1525,Z1525⟩,⟨Z2409,Z6456,Z2409,Z2409⟩,⟨Z3207,Z7126,Z3207,Z3207⟩⟩,⟨⟨(R u27 Z941 27),(R (R Z4575 u36 36) u56 56),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1645,(R Z5671 u36 36),Z1645,Z1645⟩,⟨(R Z2593 u116 116),(R Z6739 u68 68),(R Z2593 u116 116),(R Z2593 u116 116)⟩,⟨Z3357,(R Z7376 u104 104),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3446,(R Z7504 u104 104),(R u1 Z15 1)⟩,⟨Z1016,Z4662,Z1016,Z1016⟩,⟨(R Z1759 u102 102),(R Z5747 u56 56),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R (R u52 (R Z2673 u36 36) 52) u56 56),(R Z6794 u68 68),(R (R u52 (R Z2673 u36 36) 52) u56 56),(R (R u52 (R Z2673 u36 36) 52) u56 56)⟩⟩,⟨⟨(R Z272 u38 38),Z3708,(R (R Z7604 u21 21) u85 85),(R Z272 u38 38)⟩,⟨Z1232,(R Z5078 u36 36),Z1232,Z1232⟩,⟨(R u121 Z2109 121),(R Z5996 u68 68),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2900,Z6892,Z2900,Z2900⟩⟩,⟨⟨Z645,Z4096,Z7754,Z645⟩,⟨(R u91 Z1422 91),Z5325,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u101 Z2307 101),(R Z6264 u104 104),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 Z3118 57),Z7029,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u16 Z783 16),(R Z4408 u56 56),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1545,(R Z5468 u36 36),Z1545,Z1545⟩,⟨(R u16 Z2439 16),Z6566,(R u16 Z2439 16),(R u16 Z2439 16)⟩,⟨Z3263,Z7165,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3550,Z7530,(R u65 Z32 65)⟩,⟨Z1113,(R Z4712 u56 56),Z1113,Z1113⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),(R Z5776 u36 36),(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨Z2771,(R (R (R Z6813 u21 21) u68 68) u85 85),Z2771,Z2771⟩⟩,⟨⟨(R u72 Z382 72),Z3750,Z7633,(R u72 Z382 72)⟩,⟨Z1254,(R Z5123 u56 56),Z1254,Z1254⟩,⟨(R Z2168 u74 74),Z6061,(R Z2168 u74 74),(R Z2168 u74 74)⟩,⟨(R u121 Z2939 121),(R (R Z6946 u21 21) u85 85),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u10 Z677 10),(R Z4150 u36 36),Z7785,(R u10 Z677 10)⟩,⟨(R Z1495 u85 85),(R Z5375 u36 36),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R Z2353 u38 38),(R Z6369 u104 104),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3169,(R (R Z7082 u21 21) u85 85),Z3169,Z3169⟩⟩,⟨⟨(R Z878 u85 85),Z4480,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u27 Z1570 27),Z5571,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u121 Z2519 121),(R Z6622 u104 104),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3295,(R (R (R Z7324 u21 21) u85 85) u104 104),Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3599,Z7558,(R u65 Z71 65)⟩,⟨(R Z1146 u85 85),Z4926,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z1958,(R Z5847 u56 56),Z1958,Z1958⟩,⟨(R Z2800 u102 102),(R Z6837 u68 68),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u10 Z472 10),Z3823,(R Z7664 u104 104),(R u10 Z472 10)⟩,⟨(R Z1354 u74 74),(R Z5156 u36 36),(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R u108 Z2252 108),Z6091,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u57 Z2956 57),Z6972,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z707,Z4220,(R Z7816 u104 104),Z707⟩,⟨Z1512,(R Z5404 u56 56),Z1512,Z1512⟩,⟨Z2382,(R (R (R Z6418 u21 21) u85 85) u104 104),Z2382,Z2382⟩,⟨Z3195,(R (R Z7104 u21 21) u85 85),Z3195,Z3195⟩⟩,⟨⟨Z922,Z4546,Z922,Z922⟩,⟨(R u16 Z1614 16),(R Z5634 u56 56),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨Z2573,(R (R Z6723 u68 68) u104 104),Z2573,Z2573⟩,⟨Z3314,Z7359,Z3314,Z3314⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3642,(R (R Z7583 u21 21) u85 85),(R Z162 u8 8)⟩,⟨(R Z1195 u85 85),(R (R Z5017 u36 36) u56 56),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u101 Z2000 101),Z5946,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2840,(R (R Z6860 u68 68) u104 104),Z2840,Z2840⟩⟩,⟨⟨(R u91 Z550 91),Z3875,Z7704,(R u91 Z550 91)⟩,⟨(R u91 Z1389 91),Z5247,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2268 108),Z6159,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7001 u104 104),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z739,Z4304,Z739,Z739⟩,⟨Z1529,Z5442,Z1529,Z1529⟩,⟨Z2416,Z6473,Z2416,Z2416⟩,⟨Z3211,Z7132,Z3211,Z3211⟩⟩,⟨⟨(R u91 Z971 91),(R Z4588 u36 36),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1654,Z5692,Z1654,Z1654⟩,⟨(R u52 Z2604 52),(R Z6745 u68 68),(R u52 Z2604 52),(R u52 Z2604 52)⟩,⟨Z3375,Z7387,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3470,Z7510,(R u65 Z20 65)⟩,⟨(R (R Z1038 u68 68) u116 116),Z4670,(R (R Z1038 u68 68) u116 116),(R (R Z1038 u68 68) u116 116)⟩,⟨(R Z1763 u102 102),Z5751,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u37 Z2712 37),(R (R Z6798 u68 68) u104 104),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z290,Z3716,(R (R (R Z7610 u21 21) u85 85) u104 104),Z290⟩,⟨Z1236,Z5086,Z1236,Z1236⟩,⟨(R u10 Z2126 10),(R Z6010 u68 68),(R u10 Z2126 10),(R u10 Z2126 10)⟩,⟨(R (R Z2910 u104 104) u116 116),Z6899,(R (R Z2910 u104 104) u116 116),(R (R Z2910 u104 104) u116 116)⟩⟩,⟨⟨Z657,Z4112,Z7760,Z657⟩,⟨(R u91 Z1426 91),Z5345,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u101 Z2316 101),Z6282,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z3137 121),Z7036,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u16 Z790 16),Z4428,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1549,(R Z5490 u56 56),Z1549,Z1549⟩,⟨Z2449,(R Z6572 u104 104),Z2449,Z2449⟩,⟨Z3268,(R (R Z7307 u21 21) u85 85),Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3569,Z7536,(R u1 Z36 1)⟩,⟨Z1133,Z4724,Z1133,Z1133⟩,⟨(R u37 Z1881 37),(R Z5782 u36 36),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R Z2778 u38 38),(R Z6819 u68 68),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R (R (R u72 (R Z404 u68 68) 72) u80 80) u104 104),Z3783,(R Z7644 u104 104),(R (R (R u72 (R Z404 u68 68) 72) u80 80) u104 104)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5134 u56 56),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R Z2194 u44 44),Z6065,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 Z2943 121),Z6954,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u16 (R u10 Z682 10) 16),Z4164,Z7790,(R u16 (R u10 Z682 10) 16)⟩,⟨Z1500,(R Z5379 u36 36),Z1500,Z1500⟩,⟨Z2359,Z6382,Z2359,Z2359⟩,⟨Z3175,Z7086,Z3175,Z3175⟩⟩,⟨⟨Z898,Z4508,Z898,Z898⟩,⟨(R u91 Z1584 91),(R Z5598 u36 36),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2537,Z6654,Z2537,Z2537⟩,⟨Z3301,(R (R Z7331 u21 21) u85 85),Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3613,Z7565,(R u1 Z90 1)⟩,⟨Z1168,Z4939,Z1168,Z1168⟩,⟨(R u37 Z1962 37),Z5851,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R Z2805 u102 102),(R Z6843 u68 68),(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨(R u10 Z481 10),Z3835,Z7676,(R u10 Z481 10)⟩,⟨(R Z1358 u74 74),Z5176,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u108 Z2256 108),Z6114,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u121 Z2975 121),Z6982,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R (R Z720 u74 74) u80 80),Z4252,Z7836,(R (R Z720 u74 74) u80 80)⟩,⟨Z1516,(R Z5414 u56 56),Z1516,Z1516⟩,⟨Z2395,(R (R Z6426 u21 21) u85 85),Z2395,Z2395⟩,⟨Z3199,(R Z7110 u104 104),Z3199,Z3199⟩⟩,⟨⟨Z929,(R Z4556 u36 36),Z929,Z929⟩,⟨(R u16 Z1622 16),Z5642,(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨Z2585,(R Z6729 u68 68),Z2585,Z2585⟩,⟨Z3321,Z7364,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3661,(R (R Z7588 u21 21) u85 85),(R (R Z166 u8 8) u36 36)⟩,⟨Z1199,Z5041,Z1199,Z1199⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R Z5960 u68 68),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨Z2849,(R Z6871 u68 68),Z2849,Z2849⟩⟩,⟨⟨Z565,Z3881,Z7730,Z565⟩,⟨(R u91 Z1393 91),(R Z5276 u36 36),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2272 108),Z6237,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7007,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z764,Z4324,Z764,Z764⟩,⟨Z1533,(R Z5450 u56 56),Z1533,Z1533⟩,⟨Z2421,Z6512,Z2421,Z2421⟩,⟨Z3234,Z7139,Z3234,Z3234⟩⟩,⟨⟨(R u91 Z980 91),(R Z4608 u56 56),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z1658 u80 80),(R Z5714 u36 36),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R Z2641 u116 116),(R (R (R Z6766 u21 21) u68 68) u85 85),(R Z2641 u116 116),(R Z2641 u116 116)⟩,⟨Z3382,(R (R Z7489 u21 21) u85 85),Z3382,Z3382⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3412,(R (R Z7495 u21 21) u85 85),(R u1 Z5 1)⟩,⟨Z1001,Z4640,Z1001,Z1001⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5732,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u52 Z2649 52),(R (R Z6771 u68 68) u104 104),(R u52 Z2649 52),(R u52 Z2649 52)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3690,(R (R Z7595 u21 21) u85 85),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1212,Z5062,Z1212,Z1212⟩,⟨(R u57 Z2070 57),(R (R (R Z5978 u21 21) u68 68) u85 85),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨Z2855,(R Z6877 u68 68),Z2855,Z2855⟩⟩,⟨⟨(R (R (R Z612 u68 68) u74 74) u80 80),Z4060,Z7739,(R (R (R Z612 u68 68) u74 74) u80 80)⟩,⟨(R u27 Z1399 27),Z5314,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u37 Z2278 37),Z6249,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u108 Z3097 108),(R Z7014 u104 104),(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨(R Z772 u80 80),Z4352,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1538,Z5457,Z1538,Z1538⟩,⟨Z2431,(R Z6540 u104 104),Z2431,Z2431⟩,⟨Z3251,(R Z7146 u104 104),Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3491,Z7520,(R u65 Z25 65)⟩,⟨Z1106,Z4688,Z1106,Z1106⟩,⟨Z1801,(R Z5768 u36 36),Z1801,Z1801⟩,⟨(R u101 Z2738 101),(R Z6805 u68 68),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R Z324 u8 8),Z3724,(R (R Z7622 u21 21) u85 85),(R Z324 u8 8)⟩,⟨(R u72 Z1241 72),Z5095,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R u108 Z2144 108),(R Z6024 u68 68),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u121 Z2931 121),Z6923,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z670,Z4132,(R Z7770 u104 104),Z670⟩,⟨Z1446,Z5356,Z1446,Z1446⟩,⟨Z2329,(R (R Z6350 u21 21) u85 85),Z2329,Z2329⟩,⟨(R u121 Z3149 121),Z7059,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u16 (R Z801 u8 8) 16),Z4452,(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨(R u27 Z1554 27),(R Z5505 u56 56),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2464,(R Z6606 u104 104),Z2464,Z2464⟩,⟨Z3277,Z7314,Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3578,(R Z7543 u104 104),(R u1 Z41 1)⟩,⟨Z1138,Z4905,Z1138,Z1138⟩,⟨(R u101 Z1896 101),(R Z5788 u36 36),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2784,(R Z6826 u68 68),Z2784,Z2784⟩⟩,⟨⟨(R u1 Z417 1),Z3811,(R Z7652 u104 104),(R u1 Z417 1)⟩,⟨Z1307,(R Z5144 u56 56),Z1307,Z1307⟩,⟨(R u108 Z2203 108),(R Z6072 u104 104),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u57 Z2948 57),(R (R Z6962 u21 21) u85 85),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u16 Z687 16),Z4192,(R Z7805 u104 104),(R u16 Z687 16)⟩,⟨Z1505,Z5388,Z1505,Z1505⟩,⟨Z2371,(R (R Z6409 u21 21) u85 85),Z2371,Z2371⟩,⟨Z3184,Z7094,Z3184,Z3184⟩⟩,⟨⟨Z907,Z4528,Z907,Z907⟩,⟨(R u91 Z1592 91),(R Z5604 u56 56),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u52 Z2553 52),(R Z6713 u68 68),(R u52 Z2553 52),(R u52 Z2553 52)⟩,⟨Z3306,Z7343,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3620,(R (R Z7572 u21 21) u85 85),(R u1 Z101 1)⟩,⟨Z1180,Z4980,Z1180,Z1180⟩,⟨(R u37 Z1973 37),(R Z5863 u56 56),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R Z2829 u56 56),(R Z6850 u68 68),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R u27 Z518 27),Z3859,Z7694,(R u27 Z518 27)⟩,⟨(R u91 Z1381 91),(R Z5188 u56 56),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2261 108),(R Z6138 u104 104),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u121 Z2980 121),Z6992,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u16 Z726 16),(R Z4276 u36 36),(R u16 Z726 16),(R u16 Z726 16)⟩,⟨Z1521,Z5432,Z1521,Z1521⟩,⟨Z2405,(R (R Z6445 u21 21) u85 85),Z2405,Z2405⟩,⟨Z3204,Z7119,Z3204,Z3204⟩⟩,⟨⟨Z934,(R Z4572 u36 36),Z934,Z934⟩,⟨Z1634,Z5660,Z1634,Z1634⟩,⟨(R Z2590 u116 116),(R Z6736 u68 68),(R Z2590 u116 116),(R Z2590 u116 116)⟩,⟨Z3352,(R Z7371 u104 104),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3420,(R (R Z7500 u21 21) u85 85),(R u1 Z9 1)⟩,⟨(R u52 Z1005 52),(R Z4658 u56 56),(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5737,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R (R u52 (R Z2668 u36 36) 52) u56 56),(R Z6777 u68 68),(R (R u52 (R Z2668 u36 36) 52) u56 56),(R (R u52 (R Z2668 u36 36) 52) u56 56)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3696,(R (R Z7600 u21 21) u85 85),(R (R Z269 u8 8) u38 38)⟩,⟨(R (R Z1227 u8 8) u56 56),Z5075,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u121 Z2100 121),(R Z5986 u68 68),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2887,Z6887,Z2887,Z2887⟩⟩,⟨⟨Z640,Z4080,(R Z7745 u104 104),Z640⟩,⟨(R u27 Z1403 27),Z5320,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u37 Z2290 37),Z6257,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u57 Z3110 57),Z7025,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R u16 Z778 16),Z4368,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1542,Z5463,Z1542,Z1542⟩,⟨Z2435,Z6552,Z2435,Z2435⟩,⟨Z3259,Z7158,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3540,Z7526,(R u65 Z29 65)⟩,⟨Z1110,Z4704,Z1110,Z1110⟩,⟨Z1815,(R Z5773 u36 36),Z1815,Z1815⟩,⟨Z2758,(R (R (R Z6809 u21 21) u68 68) u85 85),Z2758,Z2758⟩⟩,⟨⟨(R u72 Z335 72),Z3746,(R (R Z7630 u21 21) u85 85),(R u72 Z335 72)⟩,⟨(R u72 Z1246 72),Z5116,(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨(R u108 Z2155 108),(R Z6028 u68 68),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u121 Z2935 121),Z6929,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u16 Z674 16),Z4144,(R Z7775 u104 104),(R u16 Z674 16)⟩,⟨Z1476,(R Z5369 u56 56),Z1476,Z1476⟩,⟨Z2348,Z6364,Z2348,Z2348⟩,⟨Z3160,Z7065,Z3160,Z3160⟩⟩,⟨⟨(R u65 Z859 65),Z4468,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u27 Z1564 27),Z5529,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2488,(R Z6619 u104 104),Z2488,Z2488⟩,⟨Z3292,(R (R Z7320 u21 21) u85 85),Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3593,Z7554,(R u1 Z45 1)⟩,⟨(R Z1142 u85 85),Z4915,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u101 Z1901 101),Z5829,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2792,(R Z6833 u68 68),Z2792,Z2792⟩⟩,⟨⟨(R u65 Z450 65),Z3817,Z7658,(R u65 Z450 65)⟩,⟨Z1329,(R Z5151 u36 36),Z1329,Z1329⟩,⟨Z2222,Z6082,Z2222,Z2222⟩,⟨(R u57 Z2952 57),(R (R Z6968 u21 21) u85 85),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z691,Z4208,(R Z7810 u104 104),Z691⟩,⟨Z1509,Z5400,Z1509,Z1509⟩,⟨(R Z2379 u102 102),(R (R Z6414 u21 21) u85 85),(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨Z3192,(R (R (R Z7099 u21 21) u85 85) u104 104),Z3192,Z3192⟩⟩,⟨⟨Z916,(R Z4540 u56 56),Z916,Z916⟩,⟨Z1603,(R (R Z5613 u36 36) u56 56),Z1603,Z1603⟩,⟨(R u52 Z2557 52),(R Z6720 u68 68),(R u52 Z2557 52),(R u52 Z2557 52)⟩,⟨Z3311,(R Z7354 u104 104),Z3311,Z3311⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3637,(R (R Z7578 u21 21) u85 85),(R u65 Z129 65)⟩,⟨Z1184,Z5005,Z1184,Z1184⟩,⟨(R u101 Z1997 101),(R Z5874 u68 68),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2834,(R Z6855 u68 68),Z2834,Z2834⟩⟩,⟨⟨(R u91 Z544 91),Z3866,Z7700,(R u91 Z544 91)⟩,⟨(R u91 Z1385 91),Z5211,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2265 108),Z6150,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z6998,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u16 Z732 16),Z4292,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1526,(R Z5439 u56 56),Z1526,Z1526⟩,⟨Z2411,Z6457,Z2411,Z2411⟩,⟨Z3208,Z7128,Z3208,Z3208⟩⟩,⟨⟨(R u27 Z945 27),(R (R Z4576 u36 36) u56 56),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1647,Z5688,Z1647,Z1647⟩,⟨Z2594,(R (R Z6740 u68 68) u104 104),Z2594,Z2594⟩,⟨Z3359,Z7383,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3447,Z7506,(R u1 Z16 1)⟩,⟨Z1026,Z4664,Z1026,Z1026⟩,⟨(R Z1760 u102 102),(R Z5748 u56 56),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2700,(R Z6795 u68 68),Z2700,Z2700⟩⟩,⟨⟨(R u72 Z284 72),Z3710,(R (R (R Z7606 u21 21) u85 85) u104 104),(R u72 Z284 72)⟩,⟨(R u72 Z1233 72),Z5079,(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨Z2112,(R (R Z5998 u68 68) u104 104),Z2112,Z2112⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z6893 u104 104),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨Z647,Z4100,Z7756,Z647⟩,⟨(R u91 Z1423 91),Z5326,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u101 Z2310 101),Z6269,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 Z3123 57),Z7030,(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨(R u16 Z784 16),Z4412,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1546,(R (R Z5469 u36 36) u56 56),Z1546,Z1546⟩,⟨Z2443,Z6568,Z2443,Z2443⟩,⟨Z3264,Z7166,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3563,(R Z7531 u104 104),(R u65 Z33 65)⟩,⟨Z1114,(R Z4716 u56 56),Z1114,Z1114⟩,⟨(R u37 Z1878 37),(R Z5778 u36 36),(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R (R Z2774 u38 38) u56 56),(R (R (R Z6815 u21 21) u68 68) u85 85),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨(R (R (R u72 (R Z401 u68 68) 72) u80 80) u104 104),Z3752,Z7640,(R (R (R u72 (R Z401 u68 68) 72) u80 80) u104 104)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5125,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2170,Z6062,Z2170,Z2170⟩,⟨(R u121 Z2940 121),Z6950,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u10 Z678 10),(R Z4152 u36 36),Z7786,(R u10 Z678 10)⟩,⟨Z1496,(R Z5376 u36 36),Z1496,Z1496⟩,⟨(R Z2354 u38 38),(R Z6371 u104 104),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3172,Z7083,Z3172,Z3172⟩⟩,⟨⟨Z883,Z4488,Z883,Z883⟩,⟨(R u27 Z1571 27),Z5587,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u121 Z2525 121),(R Z6624 u104 104),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3297,(R (R Z7326 u21 21) u85 85),Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u74 74),Z3602,Z7559,(R (R Z87 u68 68) u74 74)⟩,⟨Z1147,Z4930,Z1147,Z1147⟩,⟨(R u37 Z1959 37),(R Z5848 u56 56),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R Z2802 u102 102),(R Z6839 u68 68),(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨(R u10 Z475 10),Z3824,(R Z7665 u104 104),(R u10 Z475 10)⟩,⟨Z1355,Z5172,Z1355,Z1355⟩,⟨(R u108 Z2253 108),Z6094,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨Z2972,Z6973,Z2972,Z2972⟩⟩,⟨⟨Z717,Z4232,(R Z7817 u104 104),Z717⟩,⟨Z1513,(R Z5408 u56 56),Z1513,Z1513⟩,⟨Z2388,(R (R (R Z6419 u21 21) u85 85) u104 104),Z2388,Z2388⟩,⟨Z3196,(R (R Z7105 u21 21) u85 85),Z3196,Z3196⟩⟩,⟨⟨Z924,Z4548,Z924,Z924⟩,⟨(R u16 Z1616 16),Z5635,(R u16 Z1616 16),(R u16 Z1616 16)⟩,⟨Z2574,(R Z6725 u68 68),Z2574,Z2574⟩,⟨Z3315,Z7360,Z3315,Z3315⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3644,(R (R Z7585 u21 21) u85 85),(R (R Z163 u8 8) u36 36)⟩,⟨(R Z1196 u85 85),(R Z5020 u36 36),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),(R Z5954 u68 68),(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,⟨Z2841,(R (R Z6861 u68 68) u104 104),Z2841,Z2841⟩⟩,⟨⟨(R u91 Z554 91),Z3876,(R Z7709 u104 104),(R u91 Z554 91)⟩,⟨(R u91 Z1390 91),Z5257,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2269 108),Z6160,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7003,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z742,Z4308,Z742,Z742⟩,⟨Z1530,Z5443,Z1530,Z1530⟩,⟨Z2417,Z6488,Z2417,Z2417⟩,⟨Z3219,Z7134,Z3219,Z3219⟩⟩,⟨⟨(R u91 Z973 91),Z4596,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R Z1655 u80 80),(R Z5704 u56 56),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2632,(R Z6746 u68 68),Z2632,Z2632⟩,⟨Z3376,Z7389,Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3471,Z7512,(R u65 Z21 65)⟩,⟨(R (R Z1039 u68 68) u116 116),Z4672,(R (R Z1039 u68 68) u116 116),(R (R Z1039 u68 68) u116 116)⟩,⟨Z1765,Z5752,Z1765,Z1765⟩,⟨(R u37 Z2714 37),(R Z6800 u68 68),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R Z298 u102 102),Z3718,(R (R (R Z7611 u21 21) u85 85) u104 104),(R Z298 u102 102)⟩,⟨(R u72 Z1237 72),Z5087,(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨Z2134,(R Z6012 u68 68),Z2134,Z2134⟩,⟨(R (R Z2911 u104 104) u116 116),Z6900,(R (R Z2911 u104 104) u116 116),(R (R Z2911 u104 104) u116 116)⟩⟩,⟨⟨Z665,Z4116,Z7761,Z665⟩,⟨(R u91 Z1427 91),(R Z5348 u56 56),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u101 Z2317 101),Z6284,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z3138 121),Z7054,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u16 Z793 16),(R Z4432 u36 36),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z1550,Z5492,Z1550,Z1550⟩,⟨(R u16 Z2450 16),Z6580,(R u16 Z2450 16),(R u16 Z2450 16)⟩,⟨Z3270,Z7308,Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3570,Z7537,(R u10 (R u1 Z37 1) 10)⟩,⟨Z1134,Z4726,Z1134,Z1134⟩,⟨(R u37 Z1885 37),(R (R Z5783 u36 36) u56 56),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R (R Z2779 u38 38) u56 56),(R Z6820 u68 68),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨(R (R (R u72 (R Z405 u68 68) 72) u80 80) u104 104),Z3794,Z7646,(R (R (R u72 (R Z405 u68 68) 72) u80 80) u104 104)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5136,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2197 108),Z6066,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 Z2944 121),Z6956,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u16 (R u10 Z683 10) 16),(R Z4176 u56 56),Z7794,(R u16 (R u10 Z683 10) 16)⟩,⟨Z1501,(R Z5380 u36 36),Z1501,Z1501⟩,⟨Z2361,(R (R Z6401 u21 21) u85 85),Z2361,Z2361⟩,⟨Z3178,(R Z7087 u104 104),Z3178,Z3178⟩⟩,⟨⟨Z901,Z4512,Z901,Z901⟩,⟨(R u91 Z1585 91),Z5599,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2541,Z6665,Z2541,Z2541⟩,⟨Z3302,Z7333,Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3614,(R (R Z7567 u21 21) u85 85),(R u1 Z91 1)⟩,⟨(R Z1169 u21 21),Z4940,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u37 Z1969 37),Z5852,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2806,(R Z6845 u68 68),Z2806,Z2806⟩⟩,⟨⟨(R u10 Z482 10),Z3841,Z7680,(R u10 Z482 10)⟩,⟨(R u27 Z1377 27),Z5177,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2257 108),(R (R Z6117 u21 21) u85 85),(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u121 Z2976 121),Z6983,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z721 u80 80),Z4256,Z7840,(R Z721 u80 80)⟩,⟨Z1517,Z5415,Z1517,Z1517⟩,⟨Z2398,(R (R Z6429 u21 21) u85 85),Z2398,Z2398⟩,⟨Z3200,Z7112,Z3200,Z3200⟩⟩,⟨⟨Z930,(R Z4560 u36 36),Z930,Z930⟩,⟨(R u16 Z1623 16),(R Z5643 u56 56),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨Z2586,(R Z6730 u68 68),Z2586,Z2586⟩,⟨Z3326,Z7365,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3663,(R (R (R Z7589 u21 21) u85 85) u104 104),(R (R Z167 u8 8) u36 36)⟩,⟨Z1201,(R Z5043 u56 56),Z1201,Z1201⟩,⟨(R (R (R Z2036 u8 8) u36 36) u56 56),(R Z5966 u68 68),(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R (R Z2036 u8 8) u36 36) u56 56)⟩,⟨Z2850,(R Z6872 u68 68),Z2850,Z2850⟩⟩,⟨⟨(R u16 (R u10 Z566 10) 16),Z3882,(R Z7733 u104 104),(R u16 (R u10 Z566 10) 16)⟩,⟨Z1394,(R Z5294 u56 56),Z1394,Z1394⟩,⟨(R u108 Z2273 108),Z6238,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3052,Z7008,Z3052,Z3052⟩⟩,⟨⟨Z765,Z4328,Z765,Z765⟩,⟨Z1534,Z5451,Z1534,Z1534⟩,⟨Z2424,Z6525,Z2424,Z2424⟩,⟨Z3237,Z7140,Z3237,Z3237⟩⟩,⟨⟨(R u91 Z982 91),Z4612,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5715 u36 36),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R Z2642 u116 116),(R Z6767 u68 68),(R Z2642 u116 116),(R Z2642 u116 116)⟩,⟨Z3384,(R (R Z7490 u21 21) u85 85),Z3384,Z3384⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3413,(R (R Z7496 u21 21) u85 85),(R u1 Z6 1)⟩,⟨(R u52 Z1002 52),Z4652,(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5734 u56 56),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u52 Z2651 52),(R Z6773 u68 68),(R u52 Z2651 52),(R u52 Z2651 52)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3691,(R (R Z7596 u21 21) u85 85),(R u101 (R u65 Z233 65) 101)⟩,⟨(R (R Z1224 u8 8) u56 56),Z5066,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨Z2086,(R (R (R Z5979 u21 21) u68 68) u85 85),Z2086,Z2086⟩,⟨Z2856,(R Z6881 u68 68),Z2856,Z2856⟩⟩,⟨⟨Z618,Z4064,Z7740,Z618⟩,⟨(R u27 Z1400 27),Z5316,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u37 Z2281 37),Z6250,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R Z3100 u116 116),(R Z7015 u104 104),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R Z773 u80 80),(R Z4356 u56 56),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1539,(R Z5460 u56 56),Z1539,Z1539⟩,⟨Z2432,Z6546,Z2432,Z2432⟩,⟨Z3252,(R Z7147 u104 104),Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3495,Z7522,(R u65 Z26 65)⟩,⟨Z1107,Z4692,Z1107,Z1107⟩,⟨Z1812,(R (R Z5770 u36 36) u56 56),Z1812,Z1812⟩,⟨(R u101 Z2740 101),(R (R (R Z6806 u21 21) u68 68) u85 85),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u72 Z331 72),Z3742,(R (R Z7624 u21 21) u85 85),(R u72 Z331 72)⟩,⟨(R u72 Z1243 72),(R Z5098 u56 56),(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨(R u108 Z2145 108),(R Z6025 u68 68),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u121 Z2932 121),(R Z6924 u104 104),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z671,Z4138,(R Z7771 u104 104),Z671⟩,⟨Z1447,(R Z5359 u56 56),Z1447,Z1447⟩,⟨Z2341,Z6356,Z2341,Z2341⟩,⟨(R u121 Z3150 121),(R Z7060 u104 104),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u16 (R Z802 u8 8) 16),(R Z4456 u56 56),(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨(R u27 Z1558 27),Z5506,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u108 Z2467 108),(R Z6608 u104 104),(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3280,Z7315,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3579,(R Z7544 u104 104),(R u1 Z42 1)⟩,⟨Z1139,Z4908,Z1139,Z1139⟩,⟨(R u101 Z1897 101),(R Z5798 u56 56),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2786,(R Z6827 u68 68),Z2786,Z2786⟩⟩,⟨⟨(R u1 Z424 1),Z3813,Z7654,(R u1 Z424 1)⟩,⟨(R u10 Z1319 10),Z5146,(R u10 Z1319 10),(R u10 Z1319 10)⟩,⟨(R u108 Z2205 108),Z6077,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u57 Z2949 57),(R (R (R Z6963 u21 21) u85 85) u104 104),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u10 Z688 10),Z4196,(R Z7806 u104 104),(R u10 Z688 10)⟩,⟨Z1506,(R Z5393 u56 56),Z1506,Z1506⟩,⟨Z2374,(R (R Z6410 u21 21) u85 85),Z2374,Z2374⟩,⟨Z3186,(R (R Z7096 u21 21) u85 85),Z3186,Z3186⟩⟩,⟨⟨Z908,Z4532,Z908,Z908⟩,⟨(R u91 Z1596 91),Z5605,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u52 Z2554 52),(R Z6715 u68 68),(R u52 Z2554 52),(R u52 Z2554 52)⟩,⟨Z3307,Z7344,Z3307,Z3307⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3632,(R (R Z7573 u21 21) u85 85),(R u65 Z125 65)⟩,⟨Z1181,Z4991,Z1181,Z1181⟩,⟨(R u37 Z1974 37),(R Z5869 u56 56),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R Z2830 u56 56),(R Z6851 u68 68),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R u27 Z522 27),Z3860,Z7695,(R u27 Z522 27)⟩,⟨(R u91 Z1382 91),(R Z5189 u56 56),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2262 108),(R Z6140 u104 104),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u121 Z2981 121),(R Z6993 u104 104),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u16 Z728 16),Z4280,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨Z1523,(R Z5433 u36 36),Z1523,Z1523⟩,⟨Z2406,(R (R Z6448 u21 21) u85 85),Z2406,Z2406⟩,⟨Z3205,Z7122,Z3205,Z3205⟩⟩,⟨⟨Z935,(R (R Z4573 u36 36) u56 56),Z935,Z935⟩,⟨Z1641,Z5662,Z1641,Z1641⟩,⟨(R Z2591 u116 116),(R Z6737 u68 68),(R Z2591 u116 116),(R Z2591 u116 116)⟩,⟨Z3353,(R Z7372 u104 104),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3441,Z7502,(R u1 Z10 1)⟩,⟨(R u52 Z1008 52),(R Z4659 u56 56),(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R Z1737 u38 38),(R Z5739 u56 56),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R (R u52 (R Z2670 u36 36) 52) u56 56),(R Z6778 u68 68),(R (R u52 (R Z2670 u36 36) 52) u56 56),(R (R u52 (R Z2670 u36 36) 52) u56 56)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3706,(R (R Z7602 u21 21) u85 85),(R (R Z270 u8 8) u38 38)⟩,⟨Z1228,Z5076,Z1228,Z1228⟩,⟨(R u121 Z2102 121),(R Z5990 u68 68),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2889,(R (R Z6888 u21 21) u85 85),Z2889,Z2889⟩⟩,⟨⟨Z642,(R Z4084 u36 36),(R Z7746 u104 104),Z642⟩,⟨(R u27 Z1404 27),(R Z5323 u56 56),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u37 Z2291 37),Z6260,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 Z3112 57),Z7026,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u16 Z780 16),Z4380,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1543,(R Z5466 u36 36),Z1543,Z1543⟩,⟨Z2437,Z6562,Z2437,Z2437⟩,⟨Z3260,Z7161,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3546,Z7528,(R u65 Z30 65)⟩,⟨Z1111,Z4708,Z1111,Z1111⟩,⟨Z1817,(R Z5774 u36 36),Z1817,Z1817⟩,⟨Z2760,(R (R (R (R Z6810 u21 21) u68 68) u85 85) u104 104),Z2760,Z2760⟩⟩,⟨⟨(R u72 Z336 72),Z3747,(R (R Z7631 u21 21) u85 85),(R u72 Z336 72)⟩,⟨(R u72 Z1247 72),(R Z5117 u36 36),(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨(R u108 Z2157 108),(R (R Z6050 u21 21) u85 85),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 Z2936 121),Z6930,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u16 Z675 16),Z4146,Z7782,(R u16 Z675 16)⟩,⟨Z1483,Z5370,Z1483,Z1483⟩,⟨(R Z2350 u38 38),Z6366,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3166,Z7066,Z3166,Z3166⟩⟩,⟨⟨(R u65 Z866 65),Z4472,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u27 Z1565 27),(R Z5550 u36 36),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u57 Z2490 57),(R Z6620 u104 104),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3293,(R (R Z7322 u21 21) u85 85),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3594,Z7555,(R u65 Z67 65)⟩,⟨(R Z1143 u85 85),Z4918,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u101 Z1902 101),(R Z5834 u56 56),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2794,(R Z6834 u68 68),Z2794,Z2794⟩⟩,⟨⟨(R Z455 u74 74),Z3818,(R Z7661 u104 104),(R Z455 u74 74)⟩,⟨Z1344,(R (R Z5153 u36 36) u56 56),Z1344,Z1344⟩,⟨(R u108 Z2250 108),Z6084,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u57 Z2953 57),(R (R Z6969 u21 21) u85 85),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z705,Z4212,(R Z7811 u104 104),Z705⟩,⟨Z1510,Z5401,Z1510,Z1510⟩,⟨(R Z2380 u102 102),(R (R Z6416 u21 21) u85 85),(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3193,(R (R Z7101 u21 21) u85 85),Z3193,Z3193⟩⟩,⟨⟨Z918,Z4542,Z918,Z918⟩,⟨Z1606,(R Z5616 u36 36),Z1606,Z1606⟩,⟨Z2560,(R Z6721 u68 68),Z2560,Z2560⟩,⟨Z3312,Z7356,Z3312,Z3312⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3639,(R (R Z7579 u21 21) u85 85),(R u65 Z130 65)⟩,⟨Z1193,(R Z5008 u56 56),Z1193,Z1193⟩,⟨(R u101 Z1998 101),Z5918,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2837,(R (R Z6857 u68 68) u104 104),Z2837,Z2837⟩⟩,⟨⟨(R u91 Z546 91),Z3868,Z7702,(R u91 Z546 91)⟩,⟨(R u91 Z1387 91),Z5221,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2266 108),Z6152,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6999,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u16 Z733 16),Z4296,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨Z1527,Z5440,Z1527,Z1527⟩,⟨Z2412,Z6460,Z2412,Z2412⟩,⟨Z3209,(R Z7129 u104 104),Z3209,Z3209⟩⟩,⟨⟨(R u27 Z954 27),(R Z4580 u36 36),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1650,(R Z5689 u56 56),Z1650,Z1650⟩,⟨(R u52 Z2597 52),(R Z6742 u68 68),(R u52 Z2597 52),(R u52 Z2597 52)⟩,⟨Z3372,Z7385,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3463,Z7507,(R u1 Z18 1)⟩,⟨(R Z1036 u68 68),Z4666,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R Z1761 u102 102),(R Z5749 u56 56),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u37 Z2703 37),(R Z6796 u68 68),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u72 Z285 72),Z3713,(R (R (R Z7607 u21 21) u85 85) u104 104),(R u72 Z285 72)⟩,⟨Z1234,Z5081,Z1234,Z1234⟩,⟨Z2117,(R (R Z6000 u68 68) u104 104),Z2117,Z2117⟩,⟨(R (R Z2908 u104 104) u116 116),Z6895,(R (R Z2908 u104 104) u116 116),(R (R Z2908 u104 104) u116 116)⟩⟩,⟨⟨Z648,Z4104,Z7757,Z648⟩,⟨(R u91 Z1424 91),Z5341,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u101 Z2311 101),Z6270,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z3132 121),Z7034,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u16 Z787 16),Z4416,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1547,(R Z5470 u36 36),Z1547,Z1547⟩,⟨(R u16 Z2444 16),(R Z6570 u104 104),(R u16 Z2444 16),(R u16 Z2444 16)⟩,⟨Z3265,Z7170,Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3564,Z7533,(R u65 Z34 65)⟩,⟨Z1115,(R Z4720 u56 56),Z1115,Z1115⟩,⟨(R u37 Z1879 37),(R (R Z5779 u36 36) u56 56),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R (R Z2776 u38 38) u56 56),(R (R (R Z6816 u21 21) u68 68) u85 85),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨(R (R u72 (R Z402 u68 68) 72) u104 104),Z3756,Z7641,(R (R u72 (R Z402 u68 68) 72) u104 104)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5127,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2181,Z6063,Z2181,Z2181⟩,⟨(R u121 Z2941 121),(R Z6951 u104 104),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z679,Z4156,Z7788,Z679⟩,⟨(R Z1498 u85 85),(R Z5377 u36 36),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R Z2355 u38 38),Z6377,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3173,Z7084,Z3173,Z3173⟩⟩,⟨⟨Z894,(R Z4500 u56 56),Z894,Z894⟩,⟨(R u27 Z1572 27),(R Z5594 u56 56),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u121 Z2529 121),(R Z6626 u104 104),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3298,(R (R Z7327 u21 21) u85 85),Z3298,Z3298⟩⟩⟩,⟨⟨⟨Z88,Z3603,Z7560,Z88⟩,⟨Z1148,(R Z4933 u56 56),Z1148,Z1148⟩,⟨(R u37 Z1960 37),(R Z5849 u56 56),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R Z2803 u102 102),(R (R Z6840 u68 68) u104 104),(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨(R u10 Z478 10),Z3830,Z7673,(R u10 Z478 10)⟩,⟨(R Z1356 u74 74),(R Z5174 u56 56),(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u108 Z2254 108),Z6098,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u121 Z2973 121),(R Z6974 u104 104),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R (R Z718 u74 74) u80 80),(R Z4240 u56 56),Z7834,(R (R Z718 u74 74) u80 80)⟩,⟨Z1514,(R Z5412 u56 56),Z1514,Z1514⟩,⟨Z2389,(R (R (R Z6420 u21 21) u85 85) u104 104),Z2389,Z2389⟩,⟨Z3197,Z7108,Z3197,Z3197⟩⟩,⟨⟨Z925,Z4550,Z925,Z925⟩,⟨(R u16 Z1620 16),Z5637,(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨Z2577,(R Z6726 u68 68),Z2577,Z2577⟩,⟨Z3316,Z7361,Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3645,(R (R Z7586 u21 21) u85 85),(R (R Z164 u8 8) u36 36)⟩,⟨(R Z1197 u85 85),(R Z5038 u56 56),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R Z5956 u68 68),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨Z2843,(R (R Z6862 u68 68) u104 104),Z2843,Z2843⟩⟩,⟨⟨(R u91 Z557 91),Z3879,Z7721,(R u91 Z557 91)⟩,⟨(R u91 Z1391 91),Z5261,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2270 108),Z6162,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7004,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z750,Z4312,Z750,Z750⟩,⟨Z1531,(R Z5444 u36 36),Z1531,Z1531⟩,⟨Z2418,Z6494,Z2418,Z2418⟩,⟨Z3232,Z7135,Z3232,Z3232⟩⟩,⟨⟨(R u91 Z977 91),Z4600,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R Z1656 u80 80),(R Z5710 u36 36),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2636,(R Z6747 u68 68),Z2636,Z2636⟩,⟨Z3378,Z7391,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3472,Z7513,(R u65 Z22 65)⟩,⟨(R (R Z1040 u68 68) u116 116),Z4676,(R (R Z1040 u68 68) u116 116),(R (R Z1040 u68 68) u116 116)⟩,⟨(R Z1787 u36 36),(R (R Z5757 u36 36) u56 56),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u101 Z2729 101),(R Z6801 u68 68),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z300,Z3719,(R (R Z7618 u21 21) u85 85),Z300⟩,⟨Z1238,Z5089,Z1238,Z1238⟩,⟨(R u10 Z2135 10),(R Z6018 u68 68),(R u10 Z2135 10),(R u10 Z2135 10)⟩,⟨(R u57 Z2915 57),(R (R Z6919 u21 21) u85 85),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z666,Z4120,Z7762,Z666⟩,⟨(R u91 Z1428 91),Z5350,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u101 Z2320 101),Z6285,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z3142 121),(R (R Z7055 u21 21) u85 85),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u16 Z796 16),Z4436,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1551,Z5493,Z1551,Z1551⟩,⟨(R u16 Z2451 16),Z6584,(R u16 Z2451 16),(R u16 Z2451 16)⟩,⟨Z3271,Z7310,Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3572,Z7538,(R u1 Z38 1)⟩,⟨Z1135,Z4728,Z1135,Z1135⟩,⟨(R (R u37 Z1888 37) u38 38),(R (R Z5784 u36 36) u56 56),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2780,(R (R Z6821 u68 68) u104 104),Z2780,Z2780⟩⟩,⟨⟨Z406,Z3795,Z7647,Z406⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5138 u36 36),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2198 108),Z6067,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u121 Z2945 121),Z6957,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u16 (R u10 Z684 10) 16),Z4180,Z7795,(R u16 (R u10 Z684 10) 16)⟩,⟨Z1502,(R Z5381 u36 36),Z1502,Z1502⟩,⟨Z2365,(R (R Z6402 u21 21) u85 85),Z2365,Z2365⟩,⟨Z3181,Z7089,Z3181,Z3181⟩⟩,⟨⟨Z904,(R Z4516 u36 36),Z904,Z904⟩,⟨(R u91 Z1586 91),Z5600,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u52 Z2544 52),Z6672,(R u52 Z2544 52),(R u52 Z2544 52)⟩,⟨Z3303,Z7334,Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3615,(R (R Z7568 u21 21) u85 85),(R u1 Z92 1)⟩,⟨(R Z1170 u21 21),(R Z4948 u56 56),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u37 Z1970 37),(R Z5853 u56 56),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2821,(R Z6846 u68 68),Z2821,Z2821⟩⟩,⟨⟨(R u10 Z483 10),Z3843,Z7685,(R u10 Z483 10)⟩,⟨(R u91 Z1378 91),(R Z5179 u56 56),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2258 108),(R (R Z6118 u21 21) u85 85),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u121 Z2977 121),Z6986,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z722 u74 74),Z4264,Z7841,(R Z722 u74 74)⟩,⟨Z1518,Z5416,Z1518,Z1518⟩,⟨Z2401,(R (R Z6430 u21 21) u85 85),Z2401,Z2401⟩,⟨Z3201,Z7115,Z3201,Z3201⟩⟩,⟨⟨Z931,(R Z4561 u36 36),Z931,Z931⟩,⟨(R u16 Z1625 16),Z5645,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨Z2587,(R Z6732 u68 68),Z2587,Z2587⟩,⟨Z3339,Z7367,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3665,(R (R Z7591 u21 21) u85 85),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1202,(R Z5047 u56 56),Z1202,Z1202⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R Z5968 u68 68),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨Z2852,(R Z6873 u68 68),Z2852,Z2852⟩⟩,⟨⟨(R u16 (R u10 Z576 10) 16),Z3883,Z7735,(R u16 (R u10 Z576 10) 16)⟩,⟨(R u27 Z1395 27),Z5297,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2274 108),(R (R Z6241 u21 21) u85 85),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R Z3075 u44 44),(R Z7010 u104 104),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨Z768,(R Z4332 u36 36),Z768,Z768⟩,⟨Z1535,Z5452,Z1535,Z1535⟩,⟨Z2427,Z6536,Z2427,Z2427⟩,⟨Z3239,Z7142,Z3239,Z3239⟩⟩,⟨⟨Z985,Z4616,Z985,Z985⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5716 u36 36),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R Z2644 u116 116),(R Z6768 u68 68),(R Z2644 u116 116),(R Z2644 u116 116)⟩,⟨Z3385,(R (R Z7491 u21 21) u85 85),Z3385,Z3385⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37752 ok37752)

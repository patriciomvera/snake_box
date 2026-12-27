import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s27572 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3416479) (lf 57349) (lf 57349)) (node (lf 33538393350157) (lf 12013600776) (lf 33538393350157) (lf 33538393350157)) (node (lf 6510272537) (lf 9445723834631716569100) (lf 6510272537) (lf 6510272537)) (lf 2056437)) (node (node (lf 918828892453707908) (lf 864793392700719162) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1515699) (lf 16577691740) (lf 1515699) (lf 1515699)) (node (lf 123710025097375) (lf 140752253354076) (lf 123710025097375) (lf 123710025097375)) (lf 17114816699)) (node (node (lf 51129505521691) (lf 9297996768450533867548) (lf 51129505521691) (lf 51129505521691)) (node (lf 8523341883) (lf 5903588682303826657288) (lf 8523341883) (lf 8523341883)) (node (lf 16443613413) (lf 882802289357127728) (lf 16443613413) (lf 16443613413)) (lf 141304358772929)) (node (node (lf 8264866511433774596240) (lf 1080966177230372916) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 745551) (lf 8707908112678497615880) (lf 745551) (lf 745551)) (lf 68726792478765) (lf 3309885))) (node (node (node (lf 9463472261) (lf 123158724870211) (lf 9463472261) (lf 9463472261)) (node (lf 4228259887) (lf 990890333439754248) (lf 4228259887) (lf 4228259887)) (node (lf 16846135515) (lf 120956614574106) (lf 16846135515) (lf 16846135515)) (lf 8121131109)) (node (node (lf 10403111059) (lf 136352864796792) (lf 10403111059) (lf 10403111059)) (node (lf 8120705081) (lf 87966299349024) (lf 8120705081) (lf 8120705081)) (node (lf 8657838175) (lf 8781442897289941483546) (lf 8657838175) (lf 8657838175)) (lf 141304224768221)) (node (node (lf 120957017759884) (lf 8264898036627138740254) (lf 120957017759884) (lf 120957017759884)) (node (lf 35738221944865) (lf 9127460872) (lf 35738221944865) (lf 35738221944865)) (node (lf 9076870068535266394278) (lf 8781713125362212110384) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3227907)) (node (node (lf 125356406571176) (lf 9298185936127558189114) (lf 125356406571176) (lf 125356406571176)) (node (lf 15906480269) (lf 140746884644876) (lf 15906480269) (lf 15906480269)) (lf 130307497500845) (lf 3211601))) (node (node (node (lf 1188963496369373188) (lf 864776900026302492) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 35737416622121) (lf 882803942651101196) (lf 35737416622121) (lf 35737416622121)) (node (lf 12839366271999406669852) (lf 11811815472) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 9298276040562678857908)) (node (node (lf 3825410057) (lf 1135033559599251558) (lf 3825410057) (lf 3825410057)) (node (lf 94905178124558541550665754) (lf 107756703416371) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123710025212065) (lf 8191147090228696973344) (lf 123710025212065) (lf 123710025212065)) (lf 115457138711704186634616894)) (node (node (lf 999887088878043286) (lf 1135039058096914462) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 1153027620231053472) (lf 8117288043145546956808) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 136904835915945) (lf 8707863109667572662340) (lf 136904835915945) (lf 136904835915945)) (lf 3211535)) (node (node (lf 57727112241161) (lf 131956429357152) (lf 57727112241161) (lf 57727112241161)) (node (lf 184724396580942) (lf 8560009903114404757516) (lf 184724396580942) (lf 184724396580942)) (lf 140203907735787) (lf 3391845))) (node (node (node (lf 7379454317793297612932) (lf 109962438246440) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 132504104607889) (lf 12013928496) (lf 132504104607889) (lf 132504104607889)) (node (lf 8265136760400524181660) (lf 120959433146436) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 1153058410315284712)) (node (node (lf 102815008792731) (lf 9150548914451132366872) (lf 102815008792731) (lf 102815008792731)) (node (lf 35738221977645) (lf 130853897093200) (lf 35738221977645) (lf 35738221977645)) (node (lf 59930162520133) (lf 1071944679627030560) (lf 59930162520133) (lf 59930162520133)) (lf 70927023841345)) (node (node (lf 88521357598865) (lf 9297996777246626889772) (lf 88521357598865) (lf 88521357598865)) (node (lf 1026937276964839556) (lf 8191237149027105013768) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 7315742819) (lf 1153052355081388112) (lf 7315742819) (lf 7315742819)) (lf 3522857)) (node (node (lf 12416524425) (lf 1117024664016584800) (lf 12416524425) (lf 12416524425)) (node (lf 120960574963908) (lf 8117450174931155845132) (lf 120960574963908) (lf 120960574963908)) (lf 141303419363565) (lf 3342703)))) (node (node (node (node (lf 548871) (lf 3408255) (lf 548871) (lf 548871)) (node (lf 1450157) (lf 720650710592782344) (lf 1450157) (lf 1450157)) (node (lf 8120868889) (lf 9445732841830971326476) (lf 8120868889) (lf 8120868889)) (lf 2056439)) (node (node (lf 148439304618014) (lf 1135009370343440442) (lf 148439304618014) (lf 148439304618014)) (node (lf 2023609) (lf 15838576691) (lf 2023609) (lf 2023609)) (node (lf 9371954918371161194702) (lf 129757942218856) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 2072701)) (node (node (lf 33537319477261) (lf 9150593952646429409308) (lf 33537319477261) (lf 33537319477261)) (node (lf 12953575611) (lf 630578719991365640) (lf 12953575611) (lf 12953575611)) (node (lf 1892455) (lf 990888681219424304) (lf 1892455) (lf 1892455)) (lf 141304224686273)) (node (node (lf 8265006124671490523280) (lf 9298023803242437673012) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 1695949) (lf 9445804897225986129928) (lf 1695949) (lf 1695949)) (lf 1639378441399517228) (lf 3547567))) (node (node (node (lf 13221601413) (lf 783709907710230552) (lf 13221601413) (lf 13221601413)) (node (lf 11142328850567662002214) (lf 1071955126732570632) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 14967070875) (lf 130852219371546) (lf 14967070875) (lf 14967070875)) (lf 7852564565)) (node (node (lf 10268893331) (lf 1008922874427998292) (lf 10268893331) (lf 10268893331)) (node (lf 12953526453) (lf 990879886938439712) (lf 12953526453) (lf 12953526453)) (node (lf 70925010329633) (lf 8191237158922709663770) (lf 70925010329633) (lf 70925010329633)) (lf 141304224653533)) (node (node (lf 2214846487) (lf 8412526032412612132894) (lf 2214846487) (lf 2214846487)) (node (lf 70922862469153) (lf 129751499767816) (lf 70922862469153) (lf 70922862469153)) (node (lf 66527500754985) (lf 1071964470836232252) (lf 66527500754985) (lf 66527500754985)) (lf 3383707)) (node (node (lf 3154452519) (lf 131954818678848) (lf 3154452519) (lf 3154452519)) (node (lf 7449747535) (lf 693631313797922828) (lf 7449747535) (lf 7449747535)) (lf 8855504637150434525356) (lf 3342673))) (node (node (node (lf 84122371432583) (lf 131951865495580) (lf 84122371432583) (lf 84122371432583)) (node (lf 1369129474381430828) (lf 990868891822161932) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 123709890978005) (lf 129754184122416) (lf 123709890978005) (lf 123709890978005)) (lf 974935)) (node (node (lf 828750302635278472) (lf 1135043455203901560) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 16845856923) (lf 130849870561340) (lf 16845856923) (lf 16845856923)) (node (lf 123709958095008) (lf 882793492458733600) (lf 123709958095008) (lf 123709958095008)) (lf 141304358756543)) (node (node (lf 1318945) (lf 7822257249148155150376) (lf 1318945) (lf 1318945)) (node (lf 811075) (lf 9445453616455050592264) (lf 811075) (lf 811075)) (node (lf 136904835899593) (lf 9445777908613570691140) (lf 136904835899593) (lf 136904835899593)) (lf 3326223)) (node (node (lf 57728185999369) (lf 136355549610104) (lf 57728185999369) (lf 57728185999369)) (node (lf 14430150867) (lf 792710504258076684) (lf 14430150867) (lf 14430150867)) (lf 140203907735727) (lf 3457383))) (node (node (node (lf 147336437276676) (lf 131952670801960) (lf 147336437276676) (lf 147336437276676)) (node (lf 8855301943827497287824) (lf 1466428) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 9298167940976408625308) (lf 130855037943876) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 1153058410315186360)) (node (node (lf 102815008776339) (lf 9150296715071022415900) (lf 102815008776339) (lf 102815008776339)) (node (lf 68723839311917) (lf 140746079264848) (lf 68723839311917) (lf 68723839311917)) (node (lf 13134604255219359170628) (lf 8707854082677108604960) (lf 13134604255219359170628) (lf 13134604255219359170628)) (lf 70926889590881)) (node (node (lf 123705863954577) (lf 1008916279237279788) (lf 123705863954577) (lf 123705863954577)) (node (lf 15503794311) (lf 1044909887320621064) (lf 15503794311) (lf 15503794311)) (node (lf 16040960235) (lf 9445732885811436437596) (lf 16040960235) (lf 16040960235)) (lf 3178801)) (node (node (lf 128105521225897) (lf 9372063005305799114848) (lf 128105521225897) (lf 128105521225897)) (node (lf 134155184283844) (lf 8781532961585907662860) (lf 134155184283844) (lf 134155184283844)) (lf 141303419363505) (lf 3506547)))) (node (node (node (node (lf 1106053) (lf 3309953) (lf 1106053) (lf 1106053)) (node (lf 1941677) (lf 74774777135112) (lf 1941677) (lf 1941677)) (node (lf 1549304248956256280) (lf 8781713105571002810380) (lf 1549304248956256280) (lf 1549304248956256280)) (lf 2056403)) (node (node (lf 97317584773261) (lf 1135012668878323776) (lf 97317584773261) (lf 97317584773261)) (node (lf 1564839) (lf 15972810803) (lf 1564839) (lf 1564839)) (node (lf 9371954918370892693662) (lf 140753327095916) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 70926889361469)) (node (node (lf 10478164998020239958042) (lf 9298185919634883772444) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 12819325103) (lf 8707493781512778776584) (lf 12819325103) (lf 12819325103)) (node (lf 13208400242012188368934) (lf 8191345257408394657840) (lf 13208400242012188368934) (lf 13208400242012188368934)) (lf 141303419248833)) (node (node (lf 12148088965) (lf 9298167918430513791028) (lf 12148088965) (lf 12148088965)) (node (lf 1925327) (lf 9395732492) (lf 1925327) (lf 1925327)) (lf 139104396091621) (lf 3260741))) (node (node (node (lf 188423) (lf 131951597060120) (lf 188423) (lf 188423)) (node (lf 131403519221927) (lf 9395658764) (lf 131403519221927) (lf 131403519221927)) (node (lf 68725987057755) (lf 10738073632) (lf 68725987057755) (lf 68725987057755)) (lf 16712114389)) (node (node (lf 10671546515) (lf 1008923973939626070) (lf 10671546515) (lf 10671546515)) (node (lf 12953526441) (lf 1071955128343183392) (lf 12953526441) (lf 12953526441)) (node (lf 70925010313297) (lf 1153006175592775706) (lf 70925010313297) (lf 70925010313297)) (lf 1153060609606910172)) (node (node (lf 6375858207) (lf 1008916278297755678) (lf 6375858207) (lf 6375858207)) (node (lf 106115691323553) (lf 693629113432489992) (lf 106115691323553) (lf 106115691323553)) (node (lf 1621361843598311464) (lf 990899676335702084) (lf 1621361843598311464) (lf 1621361843598311464)) (lf 3326217)) (node (node (lf 11342766215) (lf 9371954901322555981888) (lf 11342766215) (lf 11342766215)) (node (lf 909391) (lf 8707556834106585333772) (lf 909391) (lf 909391)) (lf 1957999) (lf 3178845))) (node (node (node (lf 110511187370117) (lf 774706006990356510) (lf 110511187370117) (lf 110511187370117)) (node (lf 132503030849705) (lf 1071955127001006092) (lf 132503030849705) (lf 132503030849705)) (node (lf 139103053766813) (lf 655420) (lf 139103053766813) (lf 139103053766813)) (lf 2023639)) (node (node (lf 101165808427144) (lf 7084252369413516525592) (lf 101165808427144) (lf 101165808427144)) (node (lf 35738222026781) (lf 107760126132292) (lf 35738222026781) (lf 35738222026781)) (node (lf 1859683) (lf 8117450185926272122912) (lf 1859683) (lf 1859683)) (lf 9445881521099734106334)) (node (node (lf 35736342732825) (lf 1080990365681238056) (lf 35736342732825) (lf 35736342732825)) (node (lf 1459221259480481796) (lf 8191147077034557440008) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 9150666052579048063176) (lf 1062970465587003472) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3277083)) (node (node (lf 11342766217) (lf 8412679184486756958292) (lf 11342766217) (lf 11342766217)) (node (lf 14698569875) (lf 8191147079233580695564) (lf 14698569875) (lf 14698569875)) (lf 140203773255855) (lf 3244397))) (node (node (node (lf 95117487743109) (lf 954857688666898476) (lf 95117487743109) (lf 95117487743109)) (node (lf 417827) (lf 16577495108) (lf 417827) (lf 417827)) (node (lf 69825364451359) (lf 15570108496) (lf 69825364451359) (lf 69825364451359)) (lf 8523833435)) (node (node (lf 837756402579759250) (lf 7084324429206577840156) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 68723570810909) (lf 1112516666208354398) (lf 68723570810909) (lf 68723570810909)) (node (lf 15906676963) (lf 8707863089876363362336) (lf 15906676963) (lf 15906676963)) (lf 14167680482238421270592)) (node (node (lf 106113677893777) (lf 1080987067414741036) (lf 106113677893777) (lf 106113677893777)) (node (lf 126457663258758) (lf 8191345235418162102280) (lf 126457663258758) (lf 126457663258758)) (node (lf 16040943843) (lf 9445804943405474496604) (lf 16040943843) (lf 16040943843)) (lf 3359031)) (node (node (lf 12550791341) (lf 1144050660901109880) (lf 12550791341) (lf 12550791341)) (node (lf 14967038163) (lf 1044912086343876620) (lf 14967038163) (lf 14967038163)) (lf 1153054011731837160) (lf 3424633)))) (node (node (node (node (lf 1089541) (lf 131952938606636) (lf 1089541) (lf 1089541)) (node (lf 130304007577741) (lf 98415418146824) (lf 130304007577741) (lf 130304007577741)) (node (lf 6376087579) (lf 96767358402586) (lf 6376087579) (lf 6376087579)) (lf 1728691)) (node (node (lf 96767761850508) (lf 123158725263456) (lf 96767761850508) (lf 96767761850508)) (node (lf 2023591) (lf 1071955127940530202) (lf 2023591) (lf 2023591)) (node (lf 53332690051153) (lf 7231916395095520575514) (lf 53332690051153) (lf 53332690051153)) (lf 114852675792889672658419772)) (node (node (lf 121506840682637) (lf 9298275991627431346204) (lf 121506840682637) (lf 121506840682637)) (node (lf 17114325167) (lf 87970057289736) (lf 17114325167) (lf 17114325167)) (node (lf 15638257831) (lf 8560289146082511536176) (lf 15638257831) (lf 15638257831)) (lf 9482770506746634698944)) (node (node (lf 15369412781) (lf 8412670162993851039802) (lf 15369412781) (lf 15369412781)) (node (lf 15906480325) (lf 122055186694156) (lf 15906480325) (lf 15906480325)) (lf 139104396091565) (lf 3195211))) (node (node (node (lf 1122439) (lf 774704907478728732) (lf 1122439) (lf 1122439)) (node (lf 1071961176731410598) (lf 806232303625043980) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 53332555767837) (lf 129753110380576) (lf 53332555767837) (lf 53332555767837)) (lf 16980549813)) (node (node (lf 14429642887) (lf 1117015862554853472) (lf 14429642887) (lf 14429642887)) (node (lf 16711622825) (lf 96762392371248) (lf 16711622825) (lf 16711622825)) (node (lf 6510223393) (lf 8781695098869074690074) (lf 6510223393) (lf 6510223393)) (lf 70927023726687)) (node (node (lf 122606352326811) (lf 9371954882630858309662) (lf 122606352326811) (lf 122606352326811)) (node (lf 141300197630113) (lf 8707556831907562078216) (lf 141300197630113) (lf 141300197630113)) (node (lf 128108608659657) (lf 8191345268403510935620) (lf 128108608659657) (lf 128108608659657)) (lf 3260685)) (node (node (lf 15503515783) (lf 1008922878186094676) (lf 15503515783) (lf 15503515783)) (node (lf 184724396580942) (lf 7231844329804901122060) (lf 184724396580942) (lf 184724396580942)) (lf 13503516619794991923246) (lf 3162463))) (node (node (node (lf 110512261243017) (lf 1008893187614048286) (lf 110512261243017) (lf 110512261243017)) (node (lf 132503030833321) (lf 16577151002) (lf 132503030833321) (lf 132503030833321)) (node (lf 139103322218701) (lf 15838576700) (lf 139103322218701) (lf 139103322218701)) (lf 113643749955258445950943288)) (node (node (lf 10404368998033204142098) (lf 8265096191712208519192) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 68723570860085) (lf 122057803939920) (lf 68723570860085) (lf 68723570860085)) (node (lf 15772459235) (lf 8781532972581023940640) (lf 15772459235) (lf 15772459235)) (lf 9408965512754617893054)) (node (node (lf 88521357631641) (lf 7084360466799689891884) (lf 88521357631641) (lf 88521357631641)) (node (lf 1026937276964864197) (lf 1044909887320457224) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 9150666052579047833768) (lf 1062971565098647632) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3211553)) (node (node (lf 128104447402121) (lf 1080987070233313366) (lf 128104447402121) (lf 128104447402121)) (node (lf 6241820741) (lf 990868890009960460) (lf 6241820741) (lf 6241820741)) (lf 9372026984762365821102) (lf 3162479))) (node (node (node (lf 774704907479523460) (lf 864790094165835828) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1466515) (lf 2023504) (lf 1466515) (lf 1466515)) (node (lf 105785658228184424664121374) (lf 122060555403356) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 16980599003)) (node (node (lf 981886983952621714) (lf 8412526031313100505116) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 4362592315) (lf 1071986465699643500) (lf 4362592315) (lf 4362592315)) (node (lf 134705812644037) (lf 8781695102167609573408) (lf 134705812644037) (lf 134705812644037)) (lf 141304359002305)) (node (node (lf 123705863905425) (lf 1080987067548958766) (lf 123705863905425) (lf 123705863905425)) (node (lf 13490495625) (lf 9445723832432693313544) (lf 13490495625) (lf 13490495625)) (node (lf 2056427) (lf 9445795937305731367006) (lf 2056427) (lf 2056427)) (lf 3522871)) (node (node (lf 128655344124076) (lf 806221308240166920) (lf 128655344124076) (lf 128655344124076)) (node (lf 6510272597) (lf 8191345237617185357836) (lf 6510272597) (lf 6510272597)) (lf 1153054011597586608) (lf 3187075))))) (node (node (node (node (node (lf 155653) (lf 3441021) (lf 155653) (lf 155653)) (node (lf 59927477755949) (lf 16577003528) (lf 59927477755949) (lf 59927477755949)) (node (lf 8120885273) (lf 8560289126291302236172) (lf 8120885273) (lf 8120885273)) (lf 2007267)) (node (node (lf 148437157003270) (lf 954865385248292922) (lf 148437157003270) (lf 148437157003270)) (node (lf 1564857) (lf 14899634270) (lf 1564857) (lf 1564857)) (node (lf 140202833862815) (lf 127558247841886) (lf 140202833862815) (lf 140202833862815)) (lf 16846250171)) (node (node (lf 33537051025421) (lf 7896071240443822080028) (lf 33537051025421) (lf 33537051025421)) (node (lf 4228243487) (lf 6493884492663606050824) (lf 4228243487) (lf 4228243487)) (node (lf 15906676933) (lf 8117450194722365145136) (lf 15906676933) (lf 15906676933)) (lf 141304224751841)) (node (node (lf 8265006124671624773784) (lf 9297996781644673400884) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 876623) (lf 8781695088973470040072) (lf 876623) (lf 876623)) (lf 68726792429613) (lf 3350935))) (node (node (node (lf 1122437) (lf 131956428505155) (lf 1122437) (lf 1122437)) (node (lf 7449485359) (lf 1112510063367127048) (lf 7449485359) (lf 7449485359)) (node (lf 14832853147) (lf 122056126218266) (lf 14832853147) (lf 14832853147)) (lf 8389566565)) (node (node (lf 14161240211) (lf 138551888052348) (lf 14161240211) (lf 14161240211)) (node (lf 3825541145) (lf 87968916832288) (lf 3825541145) (lf 3825541145)) (node (lf 6510338081) (lf 882790193923850266) (lf 6510338081) (lf 6510338081)) (lf 139105067180253)) (node (node (lf 1302559) (lf 1080956280149180446) (lf 1302559) (lf 1302559)) (node (lf 70922862567473) (lf 120955406614536) (lf 70922862567473) (lf 70922862567473)) (node (lf 1908841) (lf 990899676335603772) (lf 1908841) (lf 1908841)) (lf 3252619)) (node (node (lf 125355869667460) (lf 1135039059975962682) (lf 125355869667460) (lf 125355869667460)) (node (lf 1062970472097415308) (lf 5903651734897633214476) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 139104127393965) (lf 3244369))) (node (node (node (lf 1188972292462395396) (lf 954848892573876252) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 35737416605737) (lf 1112496869495832588) (lf 35737416605737) (lf 35737416605737)) (node (lf 12839492374438441861148) (lf 120958090969136) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 991351)) (node (node (lf 10330428900450345598984) (lf 136355549151352) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 11585104750433446281242) (lf 107760126033980) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 141302345490593) (lf 8560081971703559094304) (lf 141302345490593) (lf 141302345490593)) (lf 141304358985967)) (node (node (lf 999903581619609754) (lf 1144046257351671838) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 1153027619828400288) (lf 8191075019440519381000) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 136905372803301) (lf 8781650085962545086532) (lf 136905372803301) (lf 136905372803301)) (lf 3244303)) (node (node (lf 31339370061833) (lf 1144037464077221984) (lf 31339370061833) (lf 31339370061833)) (node (lf 22549364817) (lf 8707583855704349605900) (lf 22549364817) (lf 22549364817)) (lf 140203907735783) (lf 3457381))) (node (node (node (lf 7379454317793767399558) (lf 954855489643642920) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 7084346957107568115856) (lf 11812134960) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 9298167940976811344028) (lf 122058944790596) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 9445854497302812360888)) (node (node (lf 102814874558611) (lf 1080987066072563736) (lf 102814874558611) (lf 102814874558611)) (node (lf 35738221977629) (lf 135805658841168) (lf 35738221977629) (lf 35738221977629)) (node (lf 59930430971973) (lf 1153009474127659040) (lf 59930430971973) (lf 59930430971973)) (lf 70927023808609)) (node (node (lf 106113677910169) (lf 8265006130714777223212) (lf 106113677910169) (lf 106113677910169)) (node (lf 13893181575) (lf 8781532959386884407304) (lf 13893181575) (lf 13893181575)) (node (lf 8255283307) (lf 8560289170271767347292) (lf 8255283307) (lf 8255283307)) (lf 3359023)) (node (node (lf 15637881001) (lf 1135039062526099552) (lf 15637881001) (lf 15637881001)) (node (lf 134155184283858) (lf 8191237151226128269324) (lf 134155184283858) (lf 134155184283858)) (lf 132507192107185) (lf 3482023)))) (node (node (node (node (lf 548883) (lf 3441023) (lf 548883) (lf 548883)) (node (lf 11879686285) (lf 1112477078017802248) (lf 11879686285) (lf 11879686285)) (node (lf 8120967193) (lf 8707908114877520871436) (lf 8120967193) (lf 8120967193)) (lf 2023651)) (node (node (lf 1216014783430770694) (lf 1008911879311720512) (lf 1216014783430770694) (lf 1216014783430770694)) (node (lf 1564851) (lf 15839158380) (lf 1564851) (lf 1564851)) (node (lf 8265145767599913156766) (lf 130857453863016) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 68727732019261)) (node (node (lf 51129505521677) (lf 9298167905236374257692) (lf 51129505521677) (lf 51129505521677)) (node (lf 12953575599) (lf 8117197971152999383048) (lf 12953575599) (lf 12953575599)) (node (lf 13208400242012188368994) (lf 999895880608383024) (lf 13208400242012188368994) (lf 13208400242012188368994)) (lf 141304224555201)) (node (node (lf 12148121769) (lf 954873084245606452) (lf 12148121769) (lf 12148121769)) (node (lf 1794253) (lf 84671790792716) (lf 1794253) (lf 1794253)) (lf 1639378441399468076) (lf 3178821))) (node (node (node (lf 1613957) (lf 109961364504600) (lf 1613957) (lf 1613957)) (node (lf 11879702695) (lf 1112519958971924488) (lf 11879702695) (lf 11879702695)) (node (lf 14698569883) (lf 96767761055776) (lf 14698569883) (lf 14698569883)) (lf 7852564533)) (node (node (lf 10671562903) (lf 131955623592020) (lf 10671562903) (lf 10671562903)) (node (lf 12416622761) (lf 1044923081459916832) (lf 12416622761) (lf 12416622761)) (node (lf 6510321745) (lf 990876586591518746) (lf 6510321745) (lf 6510321745)) (lf 139104664527069)) (node (node (lf 4228128799) (lf 1080962877219045406) (lf 4228128799) (lf 4228128799)) (node (lf 96718788228421268288241712) (lf 130851011411976) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 66527500738601) (lf 1044956066809086012) (lf 66527500738601) (lf 66527500738601)) (lf 3178761)) (node (node (lf 6912548903) (lf 1080987068756918336) (lf 6912548903) (lf 6912548903)) (node (lf 663631) (lf 8117261023746805940236) (lf 663631) (lf 663631)) (lf 9298240007368015970476) (lf 3227993))) (node (node (node (lf 92919001325703) (lf 1116978479159509020) (lf 92919001325703) (lf 92919001325703)) (node (lf 1369129474381414440) (lf 999897532962947084) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 139103322218715) (lf 130853695766576) (lf 139103322218715) (lf 139103322218715)) (lf 2040055)) (node (node (lf 87971199107208) (lf 1144050654458658936) (lf 87971199107208) (lf 87971199107208)) (node (lf 1126004372998078618) (lf 135805658841148) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1153045214564941984) (lf 990879885126238240) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 140204578824415)) (node (node (lf 18144022470681) (lf 1080966176425066536) (lf 18144022470681) (lf 18144022470681)) (node (lf 1613893) (lf 7231916385199915925512) (lf 1613893) (lf 1613893)) (node (lf 136904835899561) (lf 9445804930211334963268) (lf 136904835899561) (lf 136904835899561)) (lf 3375385)) (node (node (lf 10920940896786848227366) (lf 138554572865660) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 14295916691) (lf 7231916387398939181068) (lf 14295916691) (lf 14295916691)) (lf 132507191861423) (lf 3309929))) (node (node (node (lf 147337511018500) (lf 810742500590780460) (lf 147337511018500) (lf 147337511018500)) (node (lf 8855301943827363070096) (lf 974908) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 1826911) (lf 140750642741316) (lf 1826911) (lf 1826911)) (lf 8523849851)) (node (node (lf 120407194820755) (lf 1080956280014962716) (lf 120407194820755) (lf 120407194820755)) (node (lf 68723839311901) (lf 140754065293392) (lf 68723839311901) (lf 68723839311901)) (node (lf 128108474425541) (lf 8781641058972081029152) (lf 128108474425541) (lf 128108474425541)) (lf 70926889590849)) (node (node (lf 88521223381137) (lf 131954818514988) (lf 88521223381137) (lf 88521223381137)) (node (lf 15503908999) (lf 1062924286098538504) (lf 15503908999) (lf 15503908999)) (node (lf 15906726115) (lf 8707908158857985982556) (lf 15906726115) (lf 15906726115)) (lf 3211569)) (node (node (lf 128104984289417) (lf 9372081019704308629600) (lf 128104984289417) (lf 128104984289417)) (node (lf 1761367) (lf 9445615748240659480588) (lf 1761367) (lf 1761367)) (lf 132507057856689) (lf 3539315)))) (node (node (node (node (lf 1204357) (lf 116557896908867) (lf 1204357) (lf 1204357)) (node (lf 15906218125) (lf 135798813327368) (lf 15906218125) (lf 15906218125)) (node (lf 1794139) (lf 9445795892225754628108) (lf 1794139) (lf 1794139)) (lf 2056371)) (node (node (lf 97317584773257) (lf 1144019868133081152) (lf 97317584773257) (lf 97317584773257)) (node (lf 1564823) (lf 15973376110) (lf 1564823) (lf 1564823)) (node (lf 9371950412022486253726) (lf 140753461313646) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 68727329366109)) (node (node (lf 88521223397517) (lf 1080990364875931676) (lf 88521223397517) (lf 88521223397517)) (node (lf 12819325087) (lf 8781280757807751200776) (lf 12819325087) (lf 12819325087)) (node (lf 131407277777123) (lf 8560280138883256778800) (lf 131407277777123) (lf 131407277777123)) (lf 9482770506747171700960)) (node (node (lf 15369412777) (lf 1135039059573309492) (lf 15369412777) (lf 15369412777)) (node (lf 1925339) (lf 107761535320076) (lf 1925339) (lf 1925339)) (lf 132507057823949) (lf 3293509))) (node (node (node (lf 319495) (lf 1134990678645768216) (lf 319495) (lf 319495)) (node (lf 131404458762415) (lf 12013633548) (lf 131404458762415) (lf 131404458762415)) (node (lf 68725718605909) (lf 120957017227296) (lf 68725718605909) (lf 68725718605909)) (lf 16712114357)) (node (node (lf 14429642899) (lf 131955757809750) (lf 14429642899) (lf 14429642899)) (node (lf 12953526425) (lf 1153009474127421472) (lf 12953526425) (lf 12953526425)) (node (lf 53332555735073) (lf 8191345245313766752282) (lf 53332555735073) (lf 53332555735073)) (lf 1139548161054703836)) (node (node (lf 86441664369572614550798358) (lf 9150539910550412492830) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 141300197744801) (lf 693629114774667272) (lf 141300197744801) (lf 141300197744801)) (node (lf 1621361843598295080) (lf 999906875724660804) (lf 1621361843598295080) (lf 1621361843598295080)) (lf 3178765)) (node (node (lf 15503532199) (lf 1117024661869101120) (lf 15503532199) (lf 15503532199)) (node (lf 1827023) (lf 9445426597056309575692) (lf 1827023) (lf 1827023)) (lf 69826438324271) (lf 3195229))) (node (node (node (lf 92919001391241) (lf 810734804009386014) (lf 92919001391241) (lf 92919001391241)) (node (lf 106114751783057) (lf 1153019920293822476) (lf 106114751783057) (lf 106114751783057)) (node (lf 123709890928845) (lf 14764703804) (lf 123709890928845) (lf 123709890928845)) (lf 8121131113)) (node (node (lf 1269787) (lf 1080958478769815576) (lf 1269787) (lf 1269787)) (node (lf 68723839311931) (lf 135802840023108) (lf 68723839311931) (lf 68723839311931)) (node (lf 6913040483) (lf 8191237162221244547104) (lf 6913040483) (lf 6913040483)) (lf 9445881521099734106302)) (node (node (lf 10625756950164884652056) (lf 1117024660258488360) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 11953940565910645915652) (lf 8781442887394336833544) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 9150666052579048063144) (lf 1071977664975962192) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3375389)) (node (node (lf 15637749927) (lf 9150548947436481200212) (lf 15637749927) (lf 15637749927)) (node (lf 981902380739747986) (lf 8560081960708442816524) (lf 981902380739747986) (lf 981902380739747986)) (lf 9372026984762366017742) (lf 3260781))) (node (node (node (lf 95118293082253) (lf 131952939237420) (lf 95118293082253) (lf 95118293082253)) (node (lf 417811) (lf 655411) (lf 417811) (lf 417811)) (node (lf 69825364418591) (lf 15838576720) (lf 69825364418591) (lf 69825364418591)) (lf 8523833403)) (node (node (lf 981871590655615122) (lf 9297933718055750565916) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 68723570745373) (lf 1153057309192093790) (lf 68723570745373) (lf 68723570745373)) (node (lf 15369789637) (lf 8781650066171335786528) (lf 15369789637) (lf 15369789637)) (lf 14167680481138641207360)) (node (node (lf 123705863938193) (lf 9298167914032467279916) (lf 123705863938193) (lf 123705863938193)) (node (lf 126458200129670) (lf 8560280116893024223240) (lf 126458200129670) (lf 126458200129670)) (node (lf 16846282987) (lf 8707908159957497610334) (lf 16846282987) (lf 16846282987)) (lf 3408183)) (node (node (lf 15772115117) (lf 1144052859924365436) (lf 15772115117) (lf 15772115117)) (node (lf 14430134423) (lf 1062926485121794060) (lf 14430134423) (lf 14430134423)) (lf 1085498367919587504) (lf 3449251)))) (node (node (node (node (lf 872488965) (lf 1135001672419401772) (lf 872488965) (lf 872488965)) (node (lf 15906218125) (lf 74774777298952) (lf 15906218125) (lf 15906218125)) (node (lf 104576584825608357357961242) (lf 10335256602) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 9224480056518695862450)) (node (node (lf 96767761850504) (lf 125357748519012) (lf 96767761850504) (lf 96767761850504)) (node (lf 2023575) (lf 1112485875721568288) (lf 2023575) (lf 2023575)) (node (lf 70925010329693) (lf 792718202181648410) (lf 70925010329693) (lf 70925010329693)) (lf 114852675792889672658288700)) (node (node (lf 120957017759898) (lf 9372062967922403770396) (lf 120957017759898) (lf 120957017759898)) (node (lf 17114325151) (lf 96766150443016) (lf 17114325151) (lf 17114325151)) (node (lf 16040911075) (lf 8707863098672456384560) (lf 16040911075) (lf 16040911075)) (lf 9482770504547611443392)) (node (node (lf 15369347205) (lf 9150539925943575281722) (lf 15369347205) (lf 15369347205)) (node (lf 13758931085) (lf 127552744914956) (lf 13758931085) (lf 13758931085)) (lf 132507057627309) (lf 3244363))) (node (node (node (lf 1237127) (lf 783712106733486108) (lf 1237127) (lf 1237127)) (node (lf 1450033) (lf 806241099718197260) (lf 1450033) (lf 1450033)) (node (lf 68725987057693) (lf 130852622024736) (lf 68725987057693) (lf 68725987057693)) (lf 16443547861)) (node (node (lf 1253401) (lf 1135030261064368224) (lf 1253401) (lf 1253401)) (node (lf 16711622809) (lf 98418102501424) (lf 16711622809) (lf 16711622809)) (node (lf 8657838113) (lf 7231916398394055458848) (lf 8657838113) (lf 8657838113)) (lf 70927023595583)) (node (node (lf 122606352326807) (lf 1080989265498505246) (lf 122606352326807) (lf 122606352326807)) (node (lf 869299194036617376) (lf 8781343808202534502408) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 128108608659625) (lf 8560280149878373056580) (lf 128108608659625) (lf 128108608659625)) (lf 3293453)) (node (node (lf 1035923583082487942) (lf 131955624050772) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 184724396580942) (lf 720652911562194956) (lf 184724396580942) (lf 184724396580942)) (lf 13503584176538449985582) (lf 3318163))) (node (node (node (lf 6198790635083801870468) (lf 131951999713310) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 106114751766673) (lf 10737836064) (lf 106114751766673) (lf 106114751766673)) (node (lf 139103322218653) (lf 15972810812) (lf 139103322218653) (lf 139103322218653)) (lf 141303956283625)) (node (node (lf 10404369013426501156891) (lf 8412670144302153367576) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 33539064438813) (lf 135804584968272) (lf 33539064438813) (lf 33539064438813)) (node (lf 15772475619) (lf 990879885126402080) (lf 15772475619) (lf 15772475619)) (lf 2105473)) (node (node (lf 88521357631633) (lf 8264952087519248678956) (lf 88521357631633) (lf 88521357631633)) (node (lf 954875284611965060) (lf 1071931485487333384) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 9150666052578913616040) (lf 1153043558988234832) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3277089)) (node (node (lf 12416589993) (lf 9150593984532266614870) (lf 12416589993) (lf 12416589993)) (node (lf 7852433477) (lf 1044912086343712780) (lf 7852433477) (lf 7852433477)) (lf 9372026984762097385646) (lf 3211631))) (node (node (node (lf 918820095555379332) (lf 109963243552820) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1482805) (lf 14764703795) (lf 1482805) (lf 1482805)) (node (lf 123710025195679) (lf 127558113624156) (lf 123710025195679) (lf 123710025195679)) (lf 16980598971)) (node (node (lf 1286173) (lf 9297969746852769595420) (lf 1286173) (lf 1286173)) (node (lf 4362592303) (lf 1153057310265835630) (lf 4362592303) (lf 4362592303)) (node (lf 16443580645) (lf 9445777888822361391136) (lf 16443580645) (lf 16443580645)) (lf 141304358969537)) (node (node (lf 123708011454617) (lf 9150593962542034059310) (lf 123708011454617) (lf 123708011454617)) (node (lf 15638012041) (lf 8560289124092278980616) (lf 15638012041) (lf 15638012041)) (node (lf 1941613) (lf 9445804944504986124382) (lf 1941613) (lf 1941613)) (lf 3359035)) (node (node (lf 15704998060) (lf 630578722608611336) (lf 15704998060) (lf 15704998060)) (node (lf 8120885333) (lf 8560280119092047478796) (lf 8120885333) (lf 8120885333)) (lf 1007715) (lf 3219847))))) (node (node (node (node (node (lf 548869) (lf 3539325) (lf 548869) (lf 548869)) (node (lf 59926672416781) (lf 693629112828510216) (lf 59926672416781) (lf 59926672416781)) (node (lf 8120967253) (lf 8707863078881247084556) (lf 8120967253) (lf 8120967253)) (lf 2007251)) (node (node (lf 148439304486918) (lf 1008908580776837178) (lf 148439304486918) (lf 148439304486918)) (node (lf 1515687) (lf 15570722920) (lf 1515687) (lf 1515687)) (node (lf 140202699612375) (lf 129757271130206) (lf 140202699612375) (lf 140202699612375)) (lf 16846119099)) (node (node (lf 51129237069837) (lf 9150449837458353291292) (lf 51129237069837) (lf 51129237069837)) (node (lf 8523341871) (lf 630578718649188360) (lf 8523341871) (lf 8523341871)) (node (lf 16443547845) (lf 8191237171017337569328) (lf 16443547845) (lf 16443547845)) (lf 141304224751809)) (node (node (lf 8265006124671624773776) (lf 8265006135112823734324) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 876635) (lf 8781713103371979554824) (lf 876635) (lf 876635)) (lf 1639378441399517284) (lf 3375425))) (node (node (node (lf 13221568645) (lf 702645114417414168) (lf 13221568645) (lf 13221568645)) (node (lf 7449468967) (lf 999873890375589896) (lf 7449468967) (lf 7449468967)) (node (lf 14967070931) (lf 127553684439066) (lf 14967070931) (lf 14967070931)) (lf 8389566549)) (node (node (lf 945853788618670227) (lf 139651399680126) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 8120639529) (lf 135800424103968) (lf 8120639529) (lf 8120639529)) (node (lf 70925010329681) (lf 990876586591354906) (lf 70925010329681) (lf 70925010329681)) (lf 141304224719085)) (node (node (lf 2214846491) (lf 1080958479172468766) (lf 2214846491) (lf 2214846491)) (node (lf 70922862567457) (lf 122054918258696) (lf 70922862567457) (lf 70922862567457)) (node (lf 66527500755045) (lf 1044942872669356092) (lf 66527500755045) (lf 66527500755045)) (lf 3318163)) (node (node (lf 125356406538372) (lf 954873085050912832) (lf 125356406538372) (lf 125356406538372)) (node (lf 1695823) (lf 693631312455745548) (lf 1695823) (lf 1695823)) (lf 9298240007368016167116) (lf 3260753))) (node (node (node (lf 1188972293469052934) (lf 963856091828633628) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 11215908654132681343016) (lf 98415686582284) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 12839492372788973043740) (lf 122057602613296) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 1040503)) (node (node (lf 88520954929289) (lf 138554572406908) (lf 88520954929289) (lf 88520954929289)) (node (lf 12819325083) (lf 120952453562419) (lf 12819325083) (lf 12819325083)) (node (lf 141302345474209) (lf 8707655924293503942688) (lf 141302345474209) (lf 141302345474209)) (lf 141304358887647)) (node (node (lf 999903581619609750) (lf 1080958479843557416) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 565315) (lf 8707583853505326350344) (lf 565315) (lf 565315)) (node (lf 132506789388489) (lf 9445732872617296904260) (lf 132506789388489) (lf 132506789388489)) (lf 3260687)) (node (node (lf 57728186064937) (lf 131956697792612) (lf 57728186064937) (lf 57728186064937)) (node (lf 1728595) (lf 8781370831999322030092) (lf 1728595) (lf 1728595)) (lf 132507192058031) (lf 3408231))) (node (node (node (lf 7379454317793767399556) (lf 963862688898400296) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 8855301943827497320616) (lf 16577331248) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 9298167940976811278492) (lf 127556503011396) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 1153058410315284664)) (node (node (lf 120407060603027) (lf 9150593950447406153752) (lf 120407060603027) (lf 120407060603027)) (node (lf 68723839311925) (lf 140746078945331) (lf 68723839311925) (lf 68723839311925)) (node (lf 64328745918533) (lf 8191345248612301635616) (lf 64328745918533) (lf 64328745918533)) (lf 70927023808577)) (node (node (lf 123705863954585) (lf 9298023798844391161900) (lf 123705863954585) (lf 123705863954585)) (node (lf 15503909065) (lf 990866690986868744) (lf 15503909065) (lf 15503909065)) (node (lf 7449960547) (lf 8707863122861712195676) (lf 7449960547) (lf 7449960547)) (lf 3440943)) (node (node (lf 15637749897) (lf 1144046261780856928) (lf 15637749897) (lf 15637749897)) (node (lf 134154714497220) (lf 8560172032700990390284) (lf 134154714497220) (lf 134154714497220)) (lf 141303419363561) (lf 3391859)))) (node (node (node (node (lf 548899) (lf 3539327) (lf 548899) (lf 548899)) (node (lf 15906250925) (lf 806241099449761800) (lf 15906250925) (lf 15906250925)) (node (lf 1549291054145634328) (lf 8781695091172493295628) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 2023635)) (node (node (lf 88520417976457) (lf 131954281414720) (lf 88520417976457) (lf 88520417976457)) (node (lf 1466535) (lf 15838666860) (lf 1466535) (lf 1466535)) (node (lf 9371954918371161194654) (lf 140753058660456) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 70926889492573)) (node (node (lf 51131384602653) (lf 9371954881531346681884) (lf 51131384602653) (lf 51131384602653)) (node (lf 12953575583) (lf 8190984947447971807240) (lf 12953575583) (lf 12953575583)) (node (lf 108203214782563847118798886) (lf 1044931877553176624) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 141303956250817)) (node (node (lf 11611218053) (lf 1008916279774150708) (lf 11611218053) (lf 11611218053)) (node (lf 1925325) (lf 87970325725196) (lf 1925325) (lf 1925325)) (lf 139104396091627) (lf 3195205))) (node (node (node (lf 1105927) (lf 954846693550620696) (lf 1105927) (lf 1105927)) (node (lf 12819243183) (lf 1153019920025387016) (lf 12819243183) (lf 12819243183)) (node (lf 16846119067) (lf 10737909792) (lf 16846119067) (lf 16846119067)) (lf 16980582645)) (node (node (lf 10268893319) (lf 1117009265485086804) (lf 10268893319) (lf 10268893319)) (node (lf 12416622745) (lf 1044923082466983968) (lf 12416622745) (lf 12416622745)) (node (lf 8657838173) (lf 999883785980477466) (lf 8657838173) (lf 8657838173)) (lf 1153060609606975724)) (node (node (lf 6375612447) (lf 8412553054010376405022) (lf 6375612447) (lf 6375612447)) (node (lf 96718788228421268288241696) (lf 140746616209416) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1621361843598311524) (lf 1071977664975962172) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3211529)) (node (node (lf 6912598055) (lf 9150593972437638709312) (lf 6912598055) (lf 6912598055)) (node (lf 7449862223) (lf 8191048000041778364428) (lf 7449862223) (lf 7449862223)) (lf 9298226494919463764140) (lf 3490139))) (node (node (node (lf 110511187370119) (lf 1134992877669023772) (lf 110511187370119) (lf 110511187370119)) (node (lf 106114751783081) (lf 1112511163147206668) (lf 106114751783081) (lf 106114751783081)) (node (lf 139103053766869) (lf 140749300564016) (lf 139103053766869) (lf 139103053766869)) (lf 2089207)) (node (node (lf 101165808427158) (lf 1144052853481914492) (lf 101165808427158) (lf 101165808427158)) (node (lf 35738222026805) (lf 107757508788275) (lf 35738222026805) (lf 35738222026805)) (node (lf 140752589668512) (lf 1044923081459990560) (lf 140752589668512) (lf 140752589668512)) (lf 140204578824383)) (node (node (lf 35736342749209) (lf 131954818482216) (lf 35736342749209) (lf 35736342749209)) (node (lf 1459221260487139394) (lf 792708306576998408) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 132506789159081) (lf 999920069864292432) (lf 132506789159081) (lf 132506789159081)) (lf 3162395)) (node (node (lf 10920940896786378440712) (lf 139654084493438) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 14698602707) (lf 792710505600253964) (lf 14698602707) (lf 14698602707)) (lf 140203773485231) (lf 3178861))) (node (node (node (lf 147337511141389) (lf 837764098355052588) (lf 147337511141389) (lf 147337511141389)) (node (lf 1466419) (lf 2023484) (lf 1466419) (lf 1466419)) (node (lf 53332690034719) (lf 14764703824) (lf 53332690034719) (lf 53332690034719)) (lf 8389615707)) (node (node (lf 120409073901723) (lf 6641602571436743295004) (lf 120409073901723) (lf 120409073901723)) (node (lf 33538661785629) (lf 999920075568562268) (lf 33538661785629) (lf 33538661785629)) (node (lf 15638241507) (lf 9445723845626832846880) (lf 15638241507) (lf 15638241507)) (lf 70926620958785)) (node (node (lf 106113677893785) (lf 1080980470344876076) (lf 106113677893785) (lf 106113677893785)) (node (lf 126458200178888) (lf 1071931485487497224) (lf 126458200178888) (lf 126458200178888)) (node (lf 16846266603) (lf 8781695135152958406748) (lf 16846266603) (lf 16846266603)) (lf 3309873)) (node (node (lf 128105521160329) (lf 1117024664419237990) (lf 128105521160329) (lf 128105521160329)) (node (lf 6376054867) (lf 990868890010124300) (lf 6376054867) (lf 6376054867)) (lf 141303419347121) (lf 3252619)))) (node (node (node (node (lf 1204359) (lf 16107307075) (lf 1204359) (lf 1204359)) (node (lf 11879686285) (lf 882803942382665736) (lf 11879686285) (lf 11879686285)) (node (lf 6376104027) (lf 9445804899425009385484) (lf 6376104027) (lf 6376104027)) (lf 1859795)) (node (node (lf 87970662154376) (lf 116561655496788) (lf 87970662154376) (lf 87970662154376)) (node (lf 2023615) (lf 98416626106394) (lf 2023615) (lf 2023615)) (node (lf 1843297) (lf 720660606801412122) (lf 1843297) (lf 1843297)) (lf 68727329366077)) (node (node (lf 121506840682651) (lf 1117024659453181980) (lf 121506840682651) (lf 121506840682651)) (node (lf 17114325179) (lf 9445363544462503018504) (lf 17114325179) (lf 17114325179)) (node (lf 15638257891) (lf 8707854091473201627184) (lf 15638257891) (lf 15638257891)) (lf 9482770506747171700928)) (node (node (lf 15369314437) (lf 1080969476167958586) (lf 15369314437) (lf 15369314437)) (node (lf 128657491869900) (lf 9395896332) (lf 128657491869900) (lf 128657491869900)) (lf 132507057823917) (lf 3342661))) (node (node (node (lf 10134560903) (lf 711654512695427100) (lf 10134560903) (lf 10134560903)) (node (lf 16040452263) (lf 9396215820) (lf 16040452263) (lf 16040452263)) (node (lf 68725718605853) (lf 122056528871456) (lf 68725718605853) (lf 68725718605853)) (lf 16980549861)) (node (node (lf 10671546503) (lf 1035951069262037088) (lf 10671546503) (lf 10671546503)) (node (lf 16711688377) (lf 1153009474127978528) (lf 16711688377) (lf 16711688377)) (node (lf 70925010313249) (lf 9445723842328297963546) (lf 70925010313249) (lf 70925010313249)) (lf 1153060609204256988)) (node (node (lf 88521357615255) (lf 8412724190796216795166) (lf 88521357615255) (lf 88521357615255)) (node (lf 106115288670369) (lf 8117261021547782684680) (lf 106115288670369) (lf 106115288670369)) (node (lf 132506789404901) (lf 1062957271447371844) (lf 132506789404901) (lf 132506789404901)) (lf 3195149)) (node (node (lf 11745419399) (lf 1135039060378615872) (lf 11745419399) (lf 11745419399)) (node (lf 1958095) (lf 6493974566855176880140) (lf 1958095) (lf 1958095)) (lf 69826438291503) (lf 3277149))) (node (node (node (lf 110511187435657) (lf 837756401773658142) (lf 110511187435657) (lf 110511187435657)) (node (lf 132504104607919) (lf 1153057303689166860) (lf 132504104607919) (lf 132504104607919)) (node (lf 139103322218709) (lf 14898937916) (lf 139103322218709) (lf 139103322218709)) (lf 8658034793)) (node (node (lf 32437673631771) (lf 131954818351128) (lf 32437673631771) (lf 32437673631771)) (node (lf 33539064504365) (lf 1071964475467087940) (lf 33539064504365) (lf 33539064504365)) (node (lf 106993846205060452603936802) (lf 8560172043696106668064) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (lf 9445881521099733975230)) (node (node (lf 10625756967207516225564) (lf 1135039058768003112) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 125908377215173) (lf 882780298319200264) (lf 125908377215173) (lf 125908377215173)) (node (lf 8855486620552901755048) (lf 1153042459476590672) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3490079)) (node (node (lf 97318121824393) (lf 1080987070099095636) (lf 97318121824393) (lf 97318121824393)) (node (lf 1744981) (lf 8707655913298387664908) (lf 1744981) (lf 1744981)) (lf 9372026984762366017710) (lf 3309933))) (node (node (node (lf 95118293049477) (lf 1135001673762045996) (lf 95118293049477) (lf 95118293049477)) (node (lf 1482931) (lf 1466448) (lf 1482931) (lf 1482931)) (node (lf 105785658228184424664186958) (lf 15972810832) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 17114833147)) (node (node (lf 981886983952629915) (lf 6862999529118679597084) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 95507501207548606221221916) (lf 1071984262045827123) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 130307766132933) (lf 9445732852826087604256) (lf 130307766132933) (lf 130307766132933)) (lf 141304359002361)) (node (node (lf 123708011454621) (lf 1135039059036438572) (lf 123708011454621) (lf 123708011454621)) (node (lf 126458200178822) (lf 8707854069482969071624) (lf 126458200178822) (lf 126458200178822)) (node (lf 1958123) (lf 8781695136252470034526) (lf 1958123) (lf 1958123)) (lf 3424567)) (node (node (lf 12483674284) (lf 2023475) (lf 12483674284) (lf 12483674284)) (node (lf 14967038103) (lf 1071933684510752780) (lf 14967038103) (lf 14967038103)) (lf 1153054011731837104) (lf 3473785)))) (node (node (node (node (lf 4630585349) (lf 131954280783936) (lf 4630585349) (lf 4630585349)) (node (lf 1433647) (lf 135798813491208) (lf 1433647) (lf 1433647)) (node (lf 14967087323) (lf 107762474844186) (lf 14967087323) (lf 14967087323)) (lf 2007157)) (node (node (lf 792721505079361672) (lf 126457260146790) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 9076653869361316282518) (lf 135800423940128) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 53332690051105) (lf 8191147086930162090010) (lf 53332690051105) (lf 53332690051105)) (lf 114852565098911132447113276)) (node (node (lf 990879889489084556) (lf 9372080982320913285148) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1581121) (lf 9127297032) (lf 1581121) (lf 1581121)) (node (lf 15504007335) (lf 8781650074967428808752) (lf 15504007335) (lf 15504007335)) (lf 9482761497348356702400)) (node (node (lf 15369412741) (lf 1080987068354265146) (lf 15369412741) (lf 15369412741)) (node (lf 15906611405) (lf 129751768203276) (lf 15906611405) (lf 15906611405)) (lf 139104127590605) (lf 3260747))) (node (node (node (lf 1368199) (lf 810733704497758236) (lf 1368199) (lf 1368199)) (node (lf 26941189365801) (lf 98415686418444) (lf 26941189365801) (lf 26941189365801)) (node (lf 68725718556701) (lf 11811651632) (lf 68725718556701) (lf 68725718556701)) (lf 16443547829)) (node (node (lf 1677910025) (lf 131956697333860) (lf 1677910025) (lf 1677910025)) (node (lf 1531963) (lf 96765009854512) (lf 1531963) (lf 1531963)) (node (lf 70925010214945) (lf 792721500716531744) (lf 70925010214945) (lf 70925010214945)) (lf 69827243663455)) (node (node (lf 122608365609119) (lf 9298185920734395400222) (lf 122608365609119) (lf 122608365609119)) (node (lf 1153027620231119024) (lf 9445426594857286320136) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 132506789404873) (lf 8781641078763290329156) (lf 132506789404873) (lf 132506789404873)) (lf 3326221)) (node (node (lf 1384489) (lf 1008923977697722454) (lf 1384489) (lf 1384489)) (node (lf 22549241934) (lf 8117288045344570212364) (lf 22549241934) (lf 22549241934)) (lf 13503584176538181550126) (lf 3514795))) (node (node (node (lf 7379382255801213173892) (lf 1116979578671136798) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 106114751733905) (lf 12013797408) (lf 106114751733905) (lf 106114751733905)) (node (lf 139103053717661) (lf 17180917820) (lf 139103053717661) (lf 139103053717661)) (lf 141303956283577)) (node (node (lf 10404369013426501148690) (lf 9150539907251877609496) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 68723570860077) (lf 127555362160720) (lf 68723570860077) (lf 68723570860077)) (node (lf 128658297356515) (lf 999887084515360800) (lf 128658297356515) (lf 128658297356515)) (lf 70927023841401)) (node (node (lf 106113677910173) (lf 9297969755648862617644) (lf 106113677910173) (lf 106113677910173)) (node (lf 1026932878649892996) (lf 882780299124572168) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1925227) (lf 1071984262045827152) (lf 1925227) (lf 1925227)) (lf 3326241)) (node (node (lf 11879653513) (lf 1080989269927690336) (lf 11879653513) (lf 11879653513)) (node (lf 121510330785989) (lf 1071933684510588940) (lf 121510330785989) (lf 121510330785989)) (lf 9372022478413690945710) (lf 3285391))) (node (node (node (lf 918828891648401540) (lf 131953476108340) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 134152768102578) (lf 14765416540) (lf 134152768102578) (lf 134152768102578)) (node (lf 140202833862871) (lf 129757136912476) (lf 140202833862871) (lf 140202833862871)) (lf 17114816747)) (node (node (lf 18143888236557) (lf 7084387479601361141788) (lf 18143888236557) (lf 18143888236557)) (node (lf 8523358271) (lf 76974940848136) (lf 8523358271) (lf 8523358271)) (node (lf 15638241477) (lf 8781713116566119088160) (lf 15638241477) (lf 15638241477)) (lf 141304358904033)) (node (node (lf 123708011454609) (lf 7084387492795500675124) (lf 123708011454609) (lf 123708011454609)) (node (lf 128106595131529) (lf 8707863076682223829000) (lf 128106595131529) (lf 128106595131529)) (node (lf 68726792478821) (lf 9445804952201567518828) (lf 68726792478821) (lf 68726792478821)) (lf 3522875)) (node (node (lf 15704998062) (lf 1112466082901360648) (lf 15704998062) (lf 15704998062)) (node (lf 5839167513) (lf 8707854071681992327180) (lf 5839167513) (lf 5839167513)) (lf 111830139851395718072385586) (lf 3375485))))) (node (node (node (node (node (lf 155655) (lf 3383707) (lf 155655) (lf 155655)) (node (lf 59927477723149) (lf 806229004821676040) (lf 59927477723149) (lf 59927477723149)) (node (lf 6510256153) (lf 8781650055176219508748) (lf 6510256153) (lf 6510256153)) (lf 2007219)) (node (node (lf 148439304617990) (lf 1116994971833925690) (lf 148439304617990) (lf 148439304617990)) (node (lf 1515671) (lf 15570231400) (lf 1515671) (lf 1515671)) (node (lf 140202699579599) (lf 130856782774366) (lf 140202699579599) (lf 140202699579599)) (lf 9372081034554964132026)) (node (node (lf 51131384569883) (lf 1080987066340999196) (lf 51131384569883) (lf 51131384569883)) (node (lf 8523341855) (lf 7231754255613330292744) (lf 8523341855) (lf 8523341855)) (node (lf 9003074085041039229124) (lf 8781532981377116962864) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 141304224686305)) (node (node (lf 8265006124671624741008) (lf 1080969475765305396) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 1486246157188972610) (lf 9445795890026731372552) (lf 1486246157188972610) (lf 1486246157188972610)) (lf 1639370194860933164) (lf 3522881))) (node (node (node (lf 1155205) (lf 711652313672171544) (lf 1155205) (lf 1155205)) (node (lf 7449600047) (lf 1112518859460280328) (lf 7449600047) (lf 7449600047)) (node (lf 16846151899) (lf 129752707727386) (lf 16846151899) (lf 16846151899)) (lf 8389566517)) (node (node (lf 2080579607) (lf 963886878154211412) (lf 2080579607) (lf 2080579607)) (node (lf 8120639513) (lf 990879885126164512) (lf 8120639513) (lf 8120639513)) (node (lf 53332689952801) (lf 882790194729222170) (lf 53332689952801) (lf 53332689952801)) (lf 141304224719069)) (node (node (lf 52229017165851) (lf 1080959578684112926) (lf 52229017165851) (lf 52229017165851)) (node (lf 35737953509409) (lf 127552476479496) (lf 35737953509409) (lf 35737953509409)) (node (lf 57731273498665) (lf 1062957271447273532) (lf 57731273498665) (lf 57731273498665)) (lf 3326211)) (node (node (lf 125356406571140) (lf 1008916280579457088) (lf 125356406571140) (lf 125356406571140)) (node (lf 6376005711) (lf 7231817308207136849932) (lf 6376005711) (lf 6376005711)) (lf 9298240007368016167084) (lf 3293521))) (node (node (node (lf 1188972293469052932) (lf 1008892088102420508) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 1369121227842879528) (lf 990868890009886732) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 12839492374438441811996) (lf 127555160834096) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 974951)) (node (node (lf 101715631349897) (lf 139654084034686) (lf 101715631349897) (lf 101715631349897)) (node (lf 138001528610971) (lf 120954265763900) (lf 138001528610971) (lf 138001528610971)) (node (lf 140752589668572) (lf 8781442900588476366880) (lf 140752589668572) (lf 140752589668572)) (lf 141304358887615)) (node (node (lf 999903581552459926) (lf 1080962877890134056) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 680003) (lf 8781370829800298774536) (lf 680003) (lf 680003)) (node (lf 132506789388457) (lf 8781695121958818873412) (lf 132506789388457) (lf 132506789388457)) (lf 3293455)) (node (node (lf 57727649128457) (lf 131956832010342) (lf 57727649128457) (lf 57727649128457)) (node (lf 6107603027) (lf 9445453618654073847820) (lf 6107603027) (lf 6107603027)) (lf 140203907735759) (lf 3424615))) (node (node (node (lf 1155085) (lf 1008898685172187176) (lf 1155085) (lf 1155085)) (node (lf 8855234388183685070992) (lf 491571) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 9298154428528259072156) (lf 129755526299716) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 1121531563521933496)) (node (node (lf 120409073885339) (lf 8264852999531353325596) (lf 120409073885339) (lf 120409073885339)) (node (lf 35738221912093) (lf 140749501890640) (lf 35738221912093) (lf 35738221912093)) (node (lf 13134604257418583777378) (lf 8560280130087163756576) (lf 13134604257418583777378) (lf 13134604257418583777378)) (lf 70927023611969)) (node (node (lf 106113677910161) (lf 954873083708735532) (lf 106113677910161) (lf 106113677910161)) (node (lf 14430052487) (lf 999873890375827464) (lf 14430052487) (lf 14430052487)) (node (lf 8255299691) (lf 8781650099156684619868) (lf 8255299691) (lf 8255299691)) (lf 3506479)) (node (node (lf 101716705222793) (lf 9298276029010826690656) (lf 101716705222793) (lf 101716705222793)) (node (lf 1098999269653364932) (lf 8707745985290935238668) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 132507192074417) (lf 3473779)))) (node (node (node (node (lf 9518817198302440767492) (lf 3277185) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1417357) (lf 74770817638408) (lf 1417357) (lf 1417357)) (node (lf 1549304248956272664) (lf 9445777877827245113356) (lf 1549304248956272664) (lf 1549304248956272664)) (lf 2056419)) (node (node (lf 97316510998665) (lf 1116998270368809024) (lf 97316510998665) (lf 97316510998665)) (node (lf 1466519) (lf 16577822828) (lf 1466519) (lf 1466519)) (node (lf 9371954918371161129118) (lf 130857722298476) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 70926889492541)) (node (node (lf 51131384569869) (lf 1080989265364287516) (lf 51131384569869) (lf 51131384569869)) (node (lf 17114341567) (lf 8559919828922833928200) (lf 17114341567) (lf 17114341567)) (node (lf 13208400238713586335782) (lf 1062946276331094064) (lf 13208400238713586335782) (lf 13208400238713586335782)) (lf 141303956119745)) (node (node (lf 15369347241) (lf 1080987067951611956) (lf 15369347241) (lf 15369347241)) (node (lf 1794255) (lf 96766418878476) (lf 1794255) (lf 1794255)) (lf 139104127639781) (lf 3227973))) (node (node (node (lf 73735) (lf 1008889889079164952) (lf 73735) (lf 73735)) (node (lf 16040468655) (lf 1153057303420731400) (lf 16040468655) (lf 16040468655)) (node (lf 1810525) (lf 107762877497376) (lf 1810525) (lf 1810525)) (lf 16712114405)) (node (node (lf 14429659287) (lf 1135023663994601556) (lf 14429659287) (lf 14429659287)) (node (lf 16711622837) (lf 1112518861070893088) (lf 16711622837) (lf 16711622837)) (node (lf 6510321697) (lf 1044919782925271066) (lf 6510321697) (lf 6510321697)) (lf 1153060609606975708)) (node (node (lf 6375596059) (lf 1080969474288910366) (lf 6375596059) (lf 6375596059)) (node (lf 96718788228421268019740704) (lf 6493947543058389352456) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1621353597059760168) (lf 1071984262045827132) (lf 1621353597059760168) (lf 1621353597059760168)) (lf 3227913)) (node (node (lf 11745435815) (lf 9298167925027583557696) (lf 11745435815) (lf 11745435815)) (node (lf 778319) (lf 8559982881516640485388) (lf 778319) (lf 778319)) (lf 9298240007367613317292) (lf 3539291))) (node (node (node (lf 92919001325701) (lf 1144000076923781148) (lf 92919001325701) (lf 92919001325701)) (node (lf 97318524493969) (lf 1044912086343639052) (lf 97318524493969) (lf 97318524493969)) (node (lf 121510733455517) (lf 13153894460) (lf 121510733455517) (lf 121510733455517)) (lf 2023655)) (node (node (lf 101165338640520) (lf 5829873772398985314328) (lf 101165338640520) (lf 101165338640520)) (node (lf 35738222026797) (lf 107764152664132) (lf 35738222026797) (lf 35738222026797)) (node (lf 140752589652128) (lf 1071944679626866720) (lf 140752589652128) (lf 140752589652128)) (lf 140203773386943)) (node (node (lf 53328528793625) (lf 1080987067146305576) (lf 53328528793625) (lf 53328528793625)) (node (lf 1459212463387459588) (lf 8117360100739585015816) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 136904835670185) (lf 1044956066809086032) (lf 136904835670185) (lf 136904835670185)) (lf 3195163)) (node (node (lf 11879653543) (lf 8265105231896812109908) (lf 11879653543) (lf 11879653543)) (node (lf 14430134419) (lf 8117360102938608271372) (lf 14430134419) (lf 14430134419)) (lf 140203773452463) (lf 3195245))) (node (node (node (lf 1206988891270258692) (lf 864785696119324716) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 483379) (lf 13154803780) (lf 483379) (lf 483379)) (node (lf 52232909938719) (lf 14898937936) (lf 52232909938719) (lf 52232909938719)) (lf 8389615675)) (node (node (lf 120409073868947) (lf 6862963500321660567580) (lf 120409073868947) (lf 120409073868947)) (node (lf 68723570810925) (lf 1153057309057876060) (lf 68723570810925) (lf 68723570810925)) (node (lf 130307497681093) (lf 8560289137286418513952) (lf 130307497681093) (lf 130307497681093)) (lf 14167680482238421467232)) (node (node (lf 123705863938201) (lf 9298113870836938735660) (lf 123705863938201) (lf 123705863938201)) (node (lf 117661570236550) (lf 1152996279988125704) (lf 117661570236550) (lf 117661570236550)) (node (lf 1941739) (lf 8781713149551467921500) (lf 1941739) (lf 1941739)) (lf 3326257)) (node (node (lf 8560118009301034123400) (lf 1135043461646352504) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 6376054807) (lf 999876089399083020) (lf 6376054807) (lf 6376054807)) (lf 141303419314353) (lf 3408249)))) (node (node (node (node (lf 9798992004) (lf 1134992876326379548) (lf 9798992004) (lf 9798992004)) (node (lf 15906250925) (lf 74772159815688) (lf 15906250925) (lf 15906250925)) (node (lf 6241869851) (lf 87971265249306) (lf 6241869851) (lf 6241869851)) (lf 1859763)) (node (node (lf 96766755176584) (lf 117661167124566) (lf 96766755176584) (lf 96766755176584)) (node (lf 1368215) (lf 990890334647713818) (lf 1368215) (lf 1368215)) (node (lf 6510338141) (lf 8117288053041151606810) (lf 6510338141) (lf 6510338141)) (lf 68726792364093)) (node (node (lf 121506572230797) (lf 1135039057962696732) (lf 121506572230797) (lf 121506572230797)) (node (lf 12819226783) (lf 84671522357256) (lf 12819226783) (lf 12819226783)) (node (lf 16040927463) (lf 8781641067768174051376) (lf 16040927463) (lf 16040927463)) (lf 9482770506747171569856)) (node (node (lf 12148121733) (lf 9298023806540972556346) (lf 12148121733) (lf 12148121733)) (node (lf 14832738501) (lf 120955675049996) (lf 14832738501) (lf 14832738501)) (lf 139104396091597) (lf 3162443))) (node (node (node (lf 11208302727) (lf 756690508969213980) (lf 11208302727) (lf 11208302727)) (node (lf 16040583343) (lf 806229005090111500) (lf 16040583343) (lf 16040583343)) (node (lf 68725987057749) (lf 127554087092256) (lf 68725987057749) (lf 68725987057749)) (lf 16980549845)) (node (node (lf 14429708439) (lf 131956428898400) (lf 14429708439) (lf 14429708439)) (node (lf 12416524441) (lf 882803945067020336) (lf 12416524441) (lf 12416524441)) (node (lf 8657838161) (lf 8560289133987883630618) (lf 8657838161) (lf 8657838161)) (lf 2089087)) (node (node (lf 105014166282395) (lf 1080987066475216926) (lf 105014166282395) (lf 105014166282395)) (node (lf 141300197695649) (lf 8191047997842755108872) (lf 141300197695649) (lf 141300197695649)) (node (lf 136904835916005) (lf 1071964470836330564) (lf 136904835916005) (lf 136904835916005)) (lf 3244301)) (node (node (lf 15503581351) (lf 1144046259633373248) (lf 15503581351) (lf 15503581351)) (node (lf 16040845519) (lf 720652910220017676) (lf 16040845519) (lf 16040845519)) (lf 13503584176538450182222) (lf 3342685))) (node (node (node (lf 110512261177481) (lf 864777999537930270) (lf 110512261177481) (lf 110512261177481)) (node (lf 132503030849681) (lf 12013748250) (lf 132503030849681) (lf 132503030849681)) (node (lf 123709890928797) (lf 15570108476) (lf 123709890928797) (lf 123709890928797)) (lf 8121032761)) (node (node (lf 10404224882845128286226) (lf 7896161310237346398232) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 33539064504349) (lf 1153057307447263300) (lf 33539064504349) (lf 33539064504349)) (node (lf 15504023779) (lf 8707745996286051516448) (lf 15504023779) (lf 15504023779)) (lf 9445881518900173848766)) (node (node (lf 10625756967207516209176) (lf 6862999537914772619308) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 125908377182341) (lf 990866690986704904) (lf 125908377182341) (lf 125908377182341)) (node (lf 9150634525732254580904) (lf 1044957166320730192) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3178785)) (node (node (lf 128104984289447) (lf 9150593983432754987092) (lf 128104984289447) (lf 128104984289447)) (node (lf 5704933445) (lf 882782497342455820) (lf 5704933445) (lf 5704933445)) (lf 8855513644349823500462) (lf 3342701))) (node (node (node (lf 112711552966797) (lf 131953073455150) (lf 112711552966797) (lf 112711552966797)) (node (lf 1532083) (lf 974928) (lf 1532083) (lf 1532083)) (node (lf 105784551419033653416149022) (lf 17180917840) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 16980599019)) (node (node (lf 981886983818403986) (lf 7084360458003596869660) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 95509714830349899919622172) (lf 1071984262649856104) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 15906709733) (lf 8707908125872637149216) (lf 15906709733) (lf 15906709733)) (lf 141304359002337)) (node (node (lf 106113677861009) (lf 131954818531374) (lf 106113677861009) (lf 106113677861009)) (node (lf 15638012101) (lf 8781641045777941495816) (lf 15638012101) (lf 15638012101)) (node (lf 1925347) (lf 8781713150650979549278) (lf 1925347) (lf 1925347)) (lf 3473719)) (node (node (lf 15704899756) (lf 630578718045208584) (lf 15704899756) (lf 15704899756)) (node (lf 1108007568553951382) (lf 1152998479011381260) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 1153054011731804336) (lf 3539321)))) (node (node (node (node (lf 4630618117) (lf 1144019866924638272) (lf 4630618117) (lf 4630618117)) (node (lf 3288719399) (lf 990866690986631176) (lf 3288719399) (lf 3288719399)) (node (lf 14832853203) (lf 10335420442) (lf 14832853203) (lf 14832853203)) (lf 8389599349)) (node (node (lf 1204243) (lf 16107765904) (lf 1204243) (lf 1204243)) (node (lf 4362543145) (lf 1112496870838009888) (lf 4362543145) (lf 4362543145)) (node (lf 6510338129) (lf 8707655920994969059354) (lf 6510338129) (lf 6510338129)) (lf 141304224768237)) (node (node (lf 120956816408716) (lf 7822176178857304195102) (lf 120956816408716) (lf 120956816408716)) (node (lf 35738222010401) (lf 107761266884616) (lf 35738222010401) (lf 35738222010401)) (node (lf 16040911015) (lf 8707908134668730171440) (lf 16040911015) (lf 16040911015)) (lf 3162371)) (node (node (lf 98967590600836) (lf 1080989267377553466) (lf 98967590600836) (lf 98967590600836)) (node (lf 14832738445) (lf 130851279847436) (lf 14832738445) (lf 14832738445)) (lf 139104127590573) (lf 3178833))) (node (node (node (lf 1122313) (lf 837755302262030364) (lf 1122313) (lf 1122313)) (node (lf 35737416622125) (lf 882782497342382092) (lf 35737416622125) (lf 35737416622125)) (node (lf 12839492374438441861204) (lf 107763951239216) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 16443416757)) (node (node (lf 2214797321) (lf 131956831551590) (lf 2214797321) (lf 2214797321)) (node (lf 11585104751533025091634) (lf 1044933531652653104) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 141302345490653) (lf 8117360113933724549152) (lf 141302345490653) (lf 141302345490653)) (lf 115457138711704186634747966)) (node (node (lf 855771900802187414) (lf 1117024659587399710) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 1153027620231119008) (lf 720650711196762120) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 132506789404841) (lf 8560289157077627813956) (lf 132506789404841) (lf 132506789404841)) (lf 3162383)) (node (node (lf 26940786663433) (lf 131955758268502) (lf 26940786663433) (lf 26940786663433)) (node (lf 184724396580942) (lf 8191075021639542636556) (lf 184724396580942) (lf 184724396580942)) (lf 110621361574202983892762670) (lf 3195235))) (node (node (node (lf 7379454313395251101828) (lf 1134993977180651550) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 132503030800529) (lf 11811577904) (lf 132503030800529) (lf 132503030800529)) (node (lf 9298167940976811344076) (lf 13153992772) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 141303956185273)) (node (node (lf 87421711769747) (lf 8265105198911463276568) (lf 87421711769747) (lf 87421711769747)) (node (lf 68723570860061) (lf 135805524607056) (lf 68723570860061) (lf 68723570860061)) (node (lf 1876069) (lf 1044923081460154400) (lf 1876069) (lf 1876069)) (lf 70927023841377)) (node (node (lf 123705863954589) (lf 7084387488397454164012) (lf 123705863954589) (lf 123705863954589)) (node (lf 1026937276696404100) (lf 8117450172732132589576) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 7449976939) (lf 1153049056546455632) (lf 7449976939) (lf 7449976939)) (lf 3375401)) (node (node (lf 15637815465) (lf 1080990369439334496) (lf 15637815465) (lf 15637815465)) (node (lf 134705007206597) (lf 882782498147827724) (lf 134705007206597) (lf 134705007206597)) (lf 132507192107241) (lf 3309935))) (node (node (node (lf 918828892453732493) (lf 1135006071808557108) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 93696104730989123072213014) (lf 14764925020) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 123710025162911) (lf 130856648556636) (lf 123710025162911) (lf 123710025162911)) (lf 17114816731)) (node (node (lf 33537319477275) (lf 8412553052910864777244) (lf 33537319477275) (lf 33537319477275)) (node (lf 4228341791) (lf 5682227753418909384712) (lf 4228341791) (lf 4228341791)) (node (lf 134706081079493) (lf 9445804910420125663264) (lf 134706081079493) (lf 134706081079493)) (lf 141304358904001)) (node (node (lf 7084274890716363292816) (lf 8412553066105004310580) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 127556839309448) (lf 8781650052977196253192) (lf 127556839309448) (lf 127556839309448)) (lf 59930565189677) (lf 3277117)) (node (node (lf 1417261) (lf 9127223304) (lf 1417261) (lf 1417261)) (node (lf 8120967255) (lf 8781641047976964751372) (lf 8120967255) (lf 8120967255)) (lf 2023669) (lf 3391869))))))
set_option maxRecDepth 524288 in
private def p27572 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c7264acc95176e2e940808bd8992b325407e810b19493256665810519293bd63968ef38ff61cd2778c0bf019620c2777c32918b9361e015835c996709dc6c347b58f6a1f743c84bad99662fe40838bac9967040c0878cb29ddb19fc36a4eeb8d2e16226d9c01b038e01ac6d9824a9dd336cc1244ee78e5a0102771c1091731325e1868ee302890b2e13b831305952e8e5d1810901fe04345d54ba3992e043c0838ba2992f2ef40818c969d170e0c1c086971d153b9613b82ca9dc70a1c19d4ee18642092276fc7350ff61cb476ec0bf00813b6e2bc861a9db3083c6e142f786460bda76bc20f03f53b565ca810f18d91dbe3c1876e9da706140c082b306793b46008819e9d9f0f2430d4e8b9d161622039c07310b51f963f285fc8eab1ef43aa49038806240a766cebd0c353b2e00f84e30e453b261c083d91d8f0f0c762c4411d873a443d047cf8f9e1fec3d04ec1872e3a22735c01f008f39ac0354045808e00040224ebf87b23812703cdad09c6381a758c02f1d613ade1ef83dd1d6d3af62bb83949c3b107470e4ebb8f521d763c1875c9d730e5475bc5730ae2186a75ac32102a93ace724829d0cbe1c72758c1c700853abe21480f49cab130c72a46cf8d9e123a756c6030c1e1aca755c6c50bb13aa631686b29d27009c7494ea78aea3a8a752c41d1d113a8e10781f69d430acc19d4e9f8936110a74ec31d04913a6e1c981fc9d330f542224e87804e3a1a74bc42901f11dfe3ee877e9d2b1e0c39e4e93841e02023adc7dd0eb53a463fd87b29d1f15d42ec47c78f8e1fcc4054e8d89720f0a745c7d31b52110a744c57507293a1e107819e9d0710743628e829d0b1074741c4bf091d3a062ba81f69cff12c41e14e7d897a0f0a73dc6370d5939e608684429cef0e6c01484fd06b939d600d8e609ce70af4738c57503f939be25b83c29cdb10a40794e6b8e7a1e0c3d483c29cd3046403d4e67803601aa732c3c30496398e3b687a69cc30e0c7264e5f8ca219342494e5d87160e2472dc6510c9a122272cc01b00851d463ee87509caf12e46684e558d8a123a729c02500c1394601c837906e1393e1c683890bca145c2e94e4d9c8a01aa725c697040e043c2c48d8900d9392619983370539391e13c80169c8b36242c44e43895612e46724e4189562fe271fc4ab16e136de00d81c71b6d38f628b837706e138ee34485889c731c742e487168edb1eec3b64e378f521edc1dd83810881356e71b8d5b093e12ac6b44d5b9c6e355424b8d5a9c6f128425b84ad1a9938d60098e3387420202718c1b306e20dcc1d98017079e0fda6d3c39d1b4d38be02f805d056e0332716c4b307851f563dd87d49c570e6c040449180560d7a246c491071e1232714c3910726122a713c0b307ed1dc632683150ee11b5632686d49c4b0ae40f74e2384ea0ab413e4e2180821cfe39f87f90e55387e1438283028d387626084649c371e343d04e19803e01ac70bc3bb1c2b1cf43c187a88e5f1fb439746698c9619a2709c3d508bd38463fd87ce9b3b192c6ce42c184de03541604e0f84de0b02706c64b0572198a705c419025e0362704ce0300d51e363fd878c9c0f372c1a84e05868a007c034834f1c071cf43c187949c031ee43fc879e8f0f1e1c3c488048ef7201c3bd4de58c960ae46f24dff8c96152c3314dfd8c9637926fdc6110d5d37e618c85d69b2f072c13f8d970ebd37de0878c569beb193433a86d09be709d4154863904f937c60978c168fe31fcc3f84def8c6a1aba0a1c275055209f20a0c1410526050a6f6c7351bd71fec3ac4c1b983604146294de98c721aba3e4c7e30f91379e3258633055e198a3b8c6810da91ca6394877104fd379631686629bc709dc32686810c350afe13782be9bc319d43694ddf8ade07da35ac42301e51ac635a86010d61377632880af07920fda6edc64b0c5e23726ebc64b1bad237e31b86b2865f0bec197827f1b2e1e121a1c64b11bd0346300861107c5032e068828701950d061a1828306813766354871d08be375e15c86310ccd27be4d989ef0dc227c26eac1191ba700a403d4dd18e020c3c36a47cb856e07ba297cdaf09c61e4c29787258e4a1f2a6e7c21b0742009c03e4dcd9b5a36bc6e5c7d10f1f1fb43c74dc9856207bc6e3c2910679371615a86689b0700a46c14dc18c9637026e1c029073601f26e0c2b90cd1238647082930dad170615882b7030d0fa632885c1072a0f34242867f07ee0a4c36a43e187c218141f44dbf842a01f2472c279016206ca470c64d07ee184436848dd8572199a46cc8d911ba23841fc88e49b7b0aec33448df8576199a46cc8d711be0fec46c48d787fe101446b4dbb836e135c2904db98c5e19826dbc06b1b6b091c6d9c7350ff61daa6d8c22f0bad36be1a284e3003a0d42391c06b0e6e1c8c3c783509b5b138c2c34dab8e7236a63ee87b49b4f15bc1ca4da5842616a26d1c4250c35368611180869b3f10a41ca4d9d8c5a19926cdc1eb00bd366640087e49b2f201c3b84d9583ba017a6c9c1e500bd36463998d8f8ff21cfa6c6c0c505391d363fc874c9b171d3c3fd87409b131f543dd873a8367193c0d9829c9b0f0c5434082ca9b0b065400b4d8387360d724f6c9ed12a7149c4a949d18366148246dc40508160ffc46d89d103d302bc1fb41d783d2075c14e4d8180760dd26bfc18d002d) (q (ReplayFast.packedGroup 6 0x402e0478dbea0130e742d441ed83b207b27b1c74d1ec5401e20e8da682a70ff40a94f87893a3e1a802c3f107a5400e10b81a09dbf00bc76f5001824602127ffc12d09463fd47fec1530e8b1d6c3a24ffb8e56363c7fa4ff98046017403081dd01313fde01e829c9feb0ebc09680849fe715bc10685eb0b513fc62af85869fdf02fc4084fed803e138c7e5cfcb00d13fae2ba8d9e9fd307dc0fd81af1fcf0c4411c41e7876a079a7f2c49b087d3f7e1d08fde9fc70084046807a9fc30e8410d802701013f7e10980809fbb1cfc0214fdb8742024410c807e9fb314641b94fd784463f427dcc6331f713f561cc84f51c4d019604980649fa718cc13e4fd1875e04bc0444fcf87960f8a7e6c4c508c93f2e70183509f9315b47e3c56b0c353ef61ce8fbc9f8b067c0d1850104f93f0e2f686a90b553f0639285329f7f0e641ca4fbd8b5216b435485f68ddf19543774fbb841a16a27d8c3991f6139562b483b50bbe39527d1c3af1f453ee615786649f6f15a47934fb587623ece7c080869f63140c6c34faf855e09f27d6c21103453eae2b7820d03ed3ea6215861a9f4f1f143df84e69f4b1aac77b83949f4704bc0424f7b8ade08347bd4fa1874200840468f9f842601f27cecef300dd3dde0128f769f37075402d46a58d4a186a7ccc39d0d5216927cbc39906f2140c7134dd9842e37627cac0910432370a7c9c02f00853e46015850306c13e3e38e871b0cea1b627c6c3150d021b627c5c4d70a411e6e27387c30f351f261c483910b5109fe3e4827e9f130f241fb4f5587623d52787c2ab04f9376601185e3012607741338f0f04d608c46c68dd89f0f10542204d8d818e36327c2ce9500d13e0e2f584f70b513e0610e8dda9eff0c447724f7d8c6e1aba7bdc3990bd613d42d44f79804e3d623e8c5870fa21e3c1a84f7786f200e402e4f758d8a12227b9c685059502c605880b5002d3dc66c780849edf0f942334f6d8c760f9a7b5c68d0b153bf61058efc9ed3145c1b64d9f876e367a7b3c039002d3d966ee836e9e633cc41a84f5b804e3d6a7b1c7b108813d860488f569ebf0f541ad4f5d9e12016a7adc20f00f13d6610580789ba70e6c6e94f578416370a7aac02f1b413d4e049833902fd3d463ec87c49e9f024c0f582689e9b0f641a74f4b843a3cca7a4c3390bd209a2406c77d10193d1e28d84dc9e8b16241c284429e8713cc282861a9e83147c0dd47dd88521f7279fc6c50e313cf624b84429e7703140ea4f39804a00e41bc805e9e6f1c9c4054f1580723c1601181dd00b53b2e00d80689d93007c1a74e838aea39d61da8e558a2e175a71ec02f0109376678a805a92a7081473348e1876a0dba276c4ed11af144c26e4811805e0102407c02f010d201e03588018002021a3ffc12f1c161fee00380848ff3157c11185ba83cf145c1b841d583aa079c14e47f3805e1ccc6c780868fdb0e5c71347eb80723c823f4c01b1e09171e1ce8dd887d3171c1f447e789563b223f2c3451d951f8e1028e748fbb0edc72a46cf876e1b3a360c64d11c1196620588d68a1f191c28745118c8e1442285c6470a151436323850c869f0d141a74353868a0d4a1a6c34506990d461a283508c87190c32c46bf8c8a1b02161c6450d7d09be13782c28f7b14944a94789876a38f23c1c3b71d051df63c4877c8ec31e243b047278fe61c9a007c783001d1d263c1874889ab1fec26a47778ff61dda3ccc7bd0f311f0e3f187c28fb320043f247c190021ffa3dfc8010f811d8e40387628f771eec40847818f761e023dcc7dd101d1c863f687208f571fb43d547758ff21dd238fc7f90e3d1ebe3fc87d88f5b1fe43dc45fd8fd617f23cec7e90bf91e6e3f385fc89ab1efc26a441b8f5e106a3ccc7ad08350e1e3ce83868f2f1e6c1c347778f320e1a3bac797070d09fe3bb827e8e4f1dd413f400f8e4e003a390c721001d1c7e38f800e9c4f00941ae4dff879e389a6f0c64d1bc10ae615c8dfe9ba319346e84dbd8c9636f26dcc64b1b7137163258dc491bb192c46e4dbb8c9e36ea368c64d0da11b6632686d88da7193436946678c96199a331c64b0cc5198632586608daf193436b40a584f20292332c64b0cc909f613a827c93a3193c4e845218c9e14820f4c65103d10fde32883f69bb708446ef454b8a96376a79ac3d508c13cce10481f69e631e343964f2f8412068a796c19f0c7a050a773c1df03451cd603587350ff63b9a795c02b072e0f7c794c50506c13c9e1da83949def108477b4f2589be068a791c65511853c8601180169e3f0b2430d4f1d87120e3c23047df8f761f7a78dc20903413c6627584f90c353c5e35c85ba9e2b0cd47844f138cf607ea788c72d0e82010404280bb02460602784c0351e113c3e198823304d13c36048839f0232082c03f4f0b804607740d14f03811a3c0a784c037053939a6048839f1cd13c1e2af85ba9e0b396402082a31b2d37561cb80911ba91d9613f87750fe61d941144f03873e0464010807a9e03006c78047318f061cc2780c0690e7b1cf43c187a907793bfe08a86b480cb07ac031c0630022019277ec575045e07da77dc6970885366605f84af02ad1dce13f85fd1b321dca77cc1e305393bde20f861a8e47007c39141ed83da0a723bcc27f0f121de2754c7191d521c6a3a7c7fb0e9d37ae2bb81fc8f6737ac3d94ca58cb6) (ReplayFast.packedGroup 6 0x6a4197462787560222200c51b1b0109be2108423083a0e2c0c183392126100423183d5139e0f7c31d86310c7e244c13785e50c4e23a447f88f918a2316462a84e3025e127c49a48ff98be251c63148f991fe23e427189111892080453648ff8206244447f80d513420bc44bf491189c63a4c5ce48ff927a24b416c892891f3244447c82d911fd251e86d879f1b1e39c410e8fd09277127c498c3a7078123a6211841d11d2308a487ce1b077923a62118c27183e307427183a711cf0ef4467ce1b0699189e211841d19063094313812f18ae040c5cd8c711e06127c1bf89308c4f04bc47488e70816233a137c40108c6273c318818308461084849871304de173c738426f87163a4c1c9838f0bae08d42008463139e18ec31f863107be181c2ff83d50306108c210909306720ccc19b818103f607fc13790d112aa07bc4a38951121e267c313893a84df060c19c8401139e118c31d8631030243444f68183084610848498393066e0ccc19c8401139e17fc231863b0c7e244c303838f0bae08d414e8181085e32245d290d503de09bc0e38b28a1ab008c02b81a4974b0e3c86b49ed8306108c210909307260ce420089cf08c60f7c0fd81ff07aa2e3c5368c3e92a31ef44f6852b12a125561c9838f0bae08d414e8f090046252e00b80b31b01251e6238b9b18ca0814536491387260e2c2f085a48d3b14a4489462781aa189c16f82d71325189e6518a6d174909be4aa892311d6251c4a5866f0c4e0b7c06a869d04de362e3bd87fc94db007c704834e94cb0e4c1c789db8c9e19342e949cf8802060c19c8393071e273c6c586ff0bba0874231818308461084849831d03020e2c4ed90d914ca3a4c04b4a6587163f8c20f8421083a0e4c86f90d5149b2994124876b0ed23bcc6c78a4d21c229b2526cfd114994386081806ca1bf0e4c0ff81faa1bb43741248c46a1bb1db43d390db87560ef286cc41f0842108c1c98a5921ab3bdc86a84dca1af00ec1b850d59e860f92869c02f2119276e0c184230842424c0c0839303f6434c03889daa1a7025c01189da9b17060c4e789d30802118c211842121260ce419b8181083e0e4c1c5838f0e26175c326823503f63b5c6c584dd1dee434c868d0d10aa5434e13a83e5005606941ae805703dd362e0c189d30e261934210841f0336362c7a18463083e0f92867c723187d362e1c9838f0bae08744edce47005a423453a49d387260e3c37d870d0ba5273e0c183370802108c21090931ce2196428b86668a27144c33348d99fa2362c70546598b9e1714389440183060e4c1c7844d0d4e1c1437c87090ba6433c1fec8d90cb2273c20083fd13ad273e4e9840713b5196620486590806273a868c1e5012d27164a689c50a562722867c64f083e10741fb828f219b146c77b50cb8abe0ea43ba5055a0aa0efa864c2050b11431e3fd80d8a18b10541d38776a187385485447638e6e3bcc3c787a1069e0eec1ea849508c51d7e1d58e3c8397072c11487630ebd11a624f83ba88c7118c1c58468a18312ac1dd50bf81fa081403650b19de6363c8588068816b02d4055805ca0db007c83650198042406285ec6b908f13916722806e9f3736347cd50bb8ade07ea85cc7b5088942de1ec90b5869e1ed422050b3803600bc40780851cb2010418180a7047a06a43f44f9b81263e6a858c001010942be1ec843ea15b12ac1ec83bb2157386c1a750a9803e01a280cc3a12031199636b86d10506180433245af8a9e23722d3c5a7071a16ba853c1b70a41429633b86790729428e18282c2a14300440d3509f86f600e40f3509d872e0e5284dc39f0232118284cc54b1bae0d7a84bc71b0e3218b446e4723868a1c8a84ac5751e65424e1848ee4a12319ec77283111bb50b2e2ff860d07c9038607082caa11f0e9c1dc8e0108e942361d583bd20ae021a845c6750da93a7e20a8e9ea113024403f5087883a0edc1ca4ee7805613f4773508587520ef2841c2090726108c21081f703f608b477250818d72279283fc10b208e413a83ec31b0db141ee25883b8a0f31a2422f50778eea1f342c44dbf804e36fa83ac3930b5141ce08a842308c13dc625f8f70a0e3415c1dd506f803641b60858068a0d7412c1dd4fdb82323f6a7bac42301ed3dc61db8f748e573dc43955069870e419e6d4843ea0cb192c2a94fc78b5e16a433b8fc6a0c71c8439b50618ada15ac1ef83dd0c35417e19c826aa0bb3dc43cf505b8966416609290538756414c1dd50578e921ea282ac7750f3d414e3cf8d8f1c7941460928084a09f12cc1dd504d8f3e0ee2825c7310f514126354845ea007140c80150479c2a01a2822cec3088d410e3ea87a70779362600d85871b1201aa820cd8f0ed140fe26b801706e60dc41d98dfea07b12fc232503b87660dc2703c3451c0d40e600a8060a06f10a40a25035811e3de27a6c01d1e9940ce1ee83f6a06303ec749502f86ee39da816c67b1dc93e7e1d08f9ea0571cc40215017884e405a814c427084a13ba7ffc0bf1ffd3f561be8fd4a04f0fd47175025876a3ae2811c2230111402e010900a9b430ec46d05021873e045c03d501f88ca118431b86770c35407624984bf20371a0418a86d2a033023c10c807c89df13bc27f861aa02f15e41ca5015824a38f2809c11720193ffe0178ffea0230e6c749500f89fa0692806c20b0101))) (q (q (ReplayFast.packedGroup 6 0xe3c02486f90e12299486685d2809303840c680ab06260acc228841f084606140248096866f006c39a40ab884610747b988e9015501260628049014a3c82189c42307260e3c11785e9059739c465985d885670e2c0c684511d2502ae0558146831b03840c68423084225fc189838f083a196c6ee844f1ce208d432c82cb056629946c08e48859718fc49642b38bca0634211842112fe2544738865901c20c4c0bb8333063a196c1598337089e39c411a8357059636321abce71046a1f2c1bf854f083e0e4c1f2863b1ce2087463889cf21b90ace0c680e10842108c1598e3912250cde227818d01c20e4c32e844d07be0cdc1ab864105120acc77b871d0e2e170c26e46418cba0cdc1ab818d089a0f7c320844f01c210842118393019e0a6c77b84dd0cb2244a19bc65d089a19040c680e1133e38e419b80ad019d267e32e818d089a1084211891392fe39c232ec65b07161144749865c815b02b405480168cbb113c2288641083e1084211841d071600ac1b090831e860a6c14a8a650e12025c0a381848c83038420f84230716031401280a50c820d6c0268f208cb7063407084210846118c4bf816d06251906226818d12a20384781844f0842108c20e839312fe39c410e86411c720c740fd81ff149a2962227c18d01c20e2c13c82771ce2113c32d8025002e0124026804b06b6389c226865909fa153c542444f84ee39c410e80e10176108c20e844f21a62b3c56c8a95003a00bc32e45499c360eea227c607072609dc0fd8617089e152484f8a009223007c035444f85020a3c13a8279089e038246cc3ab010d235e0178e21010d196e32d80e08cbb010439f8fd08cb70a0414780ce8a930844283418d831a038415d8667083e10740f4864b071e196c2a4853706d9196e13e839311ae3bdc13c828f089f113c067418d81c20aec211841d0d4e18c432d86330c5e118c48980fb02323cac84183930319190611a82371b19113e790804b127906364d081ff133e274c0c6426f9de61e8486d418d98ce42a43998c850ffe309a070c18d071e108c210826f0232114420f841d11b208ec5a8844f040a19047388ee501c225fc14980970cb60fdc01c836f06f227b2320c26f01f62d4446c844f040a01b439d876d031a0e3c1c984230842114410e8235046e3b9448881fb0c820814036873b0eda08ec30385ff0cb61974319862f053a0924123831d037a069449e801100e20dfc0c380b706dd2446795818c8c833a7471c444f831a3cac137842308422e9411b8ee5031a0e4c228844f1222179432d865909f607ec2a9818b0c8124465a88423072610841378911174a087420e8c6701f642a477987a10e761db411b8ee511b206342288c8903f607fc12482471b6e0c740de8e390c6618bc49e8b6b12762df25d2c8d90476108c210826f0232107c7388ee501c20a4c04b80a50fd52d46211826f023203ec20e899e965f1e7c1de499f972a2e645c583ab12ab1ffc24f904c91b306341c9826f023203ec4aa88d90cb619743199083133d27b607d8423083a274e0368ef30f42436c036873318e2274c3ff8fed1a651ffe3a68d8f075e1ffa4e9cfed194d267e620899f171d1d461de87510f49267e4cf89cf83fe26860fb81a7034208d401181ee933f0eac494473d8e7a01aa46cc955031a181c2ff839308461084137811908a2113c07d841d0c8225444bf8e71043a08dc71c8b8f02e20cdc79581fb187e07fc0c5819721523d743998d8f133e0eac4078b5111b22cba4cfcd0b11b2326a4aac26f023211440c6862f12a224444aa497f9966424c38b4955971e30f462484df040e3cac8674951867217a438e4911831a09bc228844f0bc2244c317871d02e220c4455840911851006271835081c303848498186831b0e4c137844f122210040c6894b842207ea4a3c4df033524a639e806c91b33f4446c874100063e72200c6510c960ff20c6c9111ce208bc1378119031a100404b419b803e3f2a0c6c39304de24440fd818d033624a40c7844f030e251c2f284ed1dee391c28b89d312a215624a3c393084209bc48881fb1ce206340cd8929030e0cdc11a844f083e251c7a18e4707160d6c1b3866707f9251e1c785070c2e135c724803b1295154605980168a9f22744308529114106364888e7104de0e4c0fd8451125a113c200818d034a00447a384511dee153c32c841d051e107c1c783f706e9153e140841f083a199c14783f70a2e0e3c1ba418d845e08d420f841d07260e3c0c689471dee0a3c1408e4703de145c2f285510a9e0fdc1b645518aa225461b383fc928f08bc11a84ed09ba389432c493d80460692496c14304fa0abc71c44018046107c211838f00721fac72380a50166100477b491188461084137845119663b9484987190e2e0a0c2f286668a27193c32685dc862738e4738426f84de108c20e8513125a0c4c488492d8a2609bc494c423083a23a4488c0b1028d144e211826f0726144c7b981fa8a27144c137841d084623fc0a380b7071e3dcc73885cf1b0123e6353863b08c5144e137841d084623fc0a380b705360a3c1c9838f11f217641178513089a01c40c4870507f9144e1c9838f0ba610742118e1f08c61c4c31885131ded23fe18b83131ce123e61378423083a0e3c7b98e71046e17146c0814680e301c4011809691d30c5c738432f8482) (ReplayFast.packedGroup 6 0x1a28a8c389072216b28a7c651016e0a72832c64f20c945363d7879e9e2f0eb478b514b89be3c2a81fc3511e77386c49845b3870616ca722c0931e7523fe1038e44865f0a7c197460b8c1640fa34cc6230d31201e1d5880685431bac15042d191fe0502159c2d10565452600e8edc94b7085c52d510b8986442a870c20721c1012626280489f07085c7c144d586921352899c211226541ae011906a9f97149c7e54ee784123b9a3eec1390fb9252e2b7894a92ff00a44bf495f8736257a8a3c57709b913b62b884ec9bff19446ff42b98c5e0ae28a0c3910b5544c670d90da919b232c44986eb1199418e6ec83bc9f6b108c7934dd99c360d4252fc2891f89296e0f58023226127fe1d9900693eb108c08a846484db09b45394271861608e2136c26d14b609c4390c7a11d1909c677990a90212299a136c27113fe1c8401189f5003e09b45398fb514be077410b8dd9152242143d0878d1e4a0d427daca73003e436c3d08ef300d6080453347219512450400f806b1de61e8486d8a728e3f0d4470d908484e715bc2d54271a0c6297c1a2801f04e609c4017871f0e66399c39087431f6a2a248a0c20714cd3ed67da8c9515213ed60178fb4a0c70d1400f827304e200bc38f87331cce07fc39087432282418c5488a890ad207dc10e880f075629ca8a2c1e500c5450e20a84769c03157c2dc45b3882a12642d989311c0211e28a0c27304e200bc7aa87210e8544fe31e8506a27b0eac8564df99bf2174a89dc1370662061270fc41d1c3d14ee26b853b13a1118620e84c108c144e62608180a26f13f42484e1f9d92387c854400f87560d141398271005e00741de800f0f5138ae0148e2aa26b0de4713506384e609c48318e209e7744d402e8f3b00bd44d601b80351b1a07540314d9580463652899c02303ca44c627b81a2a25f413c70a91049b3700941be8d9aa25b0eac860512b803e42b2894c3a90e11449e1d98394a24b0ebc10e880e9e2300bc788512380820c0c0d480a70fd144862258394a01315bc80445db874e176a815c02f1fe93fee10287e49f2300bc7fd8edc8587071c1618dae9ee700748564eb9843616b2458c82f080622c2318c6310cc111261ee84491d7136c626f8ff092bb15d42f38db0888311041d38da912b920361cc8f908ce700941bc835a81db03b47b945db894e0eea180c3af01090b0e8158794857f0c0433982bf101a0b0a2eac5db0722175288fc03d002d42560488dce8ba302bc06645cd8b9a17441ca4c95845e425234dc66f0d352e8e5d18c948f0f18fc711469985d2160c34c46438c4214ac196c2a50c850a86150861f05a619bc19687870d31367638282b51b39447631686608d7f0c6436b466b8cd61afa88dcd8f0012021288cd0571fa1445e1df87a10f3e3bcc6c78806855f18cc1574727806200cc3935115861a0cfa157c2af0ccd1dfe3bf8738a22718fc0a15111822e0502887c631068544360db8238a2171b2409e848ea2130a4c1fb5107914236f46e08062a083022482082489cc7398c1245105821601b206bc12501fa02243a08ef30e9e01a400180d6a20712542475101858a3aba693c247053e09225f3cd2704022f9a87fc117010143f6100810f00d9437e86f840ca1f70eac01781c701b143e67aa90f79b1e1e7c84250f5803643ce03590f19de61e848424fdd9fba3d52877c21d1d4d43b67aa822321d543368668e708cb70ebc32d50eba082091a874c1ff03ed439e01c805ea1cb0b140fa50e38d2241ec761cec30885437e3d587a2825300c40948084a1bb18cc711472b8e56010286cc02f00360ef43d0879f0f463bcc6c7872f1d96021402080fb024602ec0c148a38d22228a86ac011034543460118f2ea19f00e41b850cd8ee2177272cc3ab005e0ef4825804281b30ef48258e58810704940aa87590eae1d3c6c7808901060e0400380d8a0eb028409a80f2a0d707440cf4dab9b5601b2824c1dd012609aa81dc50109e2186a498c49912613fde1c590749fb300941af4e458d2e157c7224fcb83563ec6269850e9f3b04ac71e4f8587520efa7b4c4b9017e23c22b3c55f0ace1e6a405c80b0d7d243e48784009e6b105c08080d89e43043424e84151df538e600e834e9c5f0df4713458d873a0e4c2c684669c4308140354e1f81f63cd26c3c2051cc136061d58c748f6b0d3c3da843e994b13dc2d34c87815e38ba612c4431f0a1eda5d2c42907e22d4605183d292a312e405f895107852b663c7834c950b107425f904894b30ddc6c34a4d86ee3ec24f6c4b91cd5274e1d48c8691ff028447f8144939f006c47849a1807a3f624cfc03b1fed25fe1cd835a878312dc1e04965883a0ecc244496182061ffa4afc02906c125763d283ba92b315d4793495781fa42a24a8d04b008924b61da8f6892270dbc1d984cc908b212c42183fb108923c601783ab20d60102474c01103490cde01783368e6b212c20288468e2f0e5c1b0470989720eea32ec3ab0775196e0978e3c8cb3009c320c20f00f9153e1cb835889070e7c08c807e889f120c226c31b0dad0f9681d83f686af3d0c189c02b06c10b4617382ed05b625f20c6c18d056623b416688f08567063416882d712b10636477895705c6257a070c6a7194902ae055896512ba0b344b040ab8156257c16c895881570b4c172895680930634353844f0726)) (q (ReplayFast.packedGroup 6 0x4212070c0e11cc215fa90fc79f0f4648766c7872f21653d4e396874121653986049921114d70eac103852321b61e7c3d18d8f0e5e2c740078a6b216503862bf801f00d63bcc3d080930a46038411d8e61192a436c7a94e618afe024c00f920b1cc1486e1d590db20ae022290cc10f1901485e1c2843ea42b1a3c462457f83be15fc855c02321cd2b2610481fa8aff42ac1038c5103be081c58e83ab040e07fc291801f21a6087413385e721b6003c3d087a70f3e1e8c3c687df1b1e1cbc1a890b30afe3b6c564514b880e2042855c0e1241a42aa77ace671dea2042855ce6118ed3d2e3478c509cc32c84628868f003e399c730873b0e661f546c78f4b0b113d4e5b78ae515d23584020c0411ccd39ae25b8e6a9b2b00e46ca47e98c96193438d47d19c8e3632070c7e90bd242ac07087d1040e3144571c1ff003e436c3d0878d22960d423e8c093003e482c90484e306a21f443c58795070615742af8d8f1d2a01bc10481f7045a03ec10e8ae31e0a3d4c01681230115482600f920b18e11fa68558339241101061d8802f0e661cdc6c7872f010a021c3f48040a40b08c47a050ab81c242ac9025213a4221f92902d2052423081c62852058fca31c26e6c55f1b9942ae0708c952156081c00f83ab121e2d6457bc01f0756243c86d800f0f421e9c3cf87a30f1a1f7c6c7872f06a242cc2bf8edb15ed42ae0708c95003e0eac487823b2155448e172886aa15701ac39b872f0e66363c1d590f315222e0c57b802f101e0214891804295c72b84571906584563632783c6b70e31079e2f783b50a2e079c86b920503ad284600f913c83cf17bc0f34559885a03e2070c1df0ab217bc291833901c207fc103904904ca087464a8c51141f0eac00f83451422283c5ad855f077a42343d087a700661e343bb87df069e0d441e391f71e0e1394270850f1ea319c47a84eb387aa16fe85583bc81c3038419c85ef241103862ac9211192a13142f7833901c2077c00f872300d6137c39d90650fbe0824841826503420874116822b04ea09f4143865f1d661c6c2ad85530d421adc28486d924262db42af83b10b7d484e03587331b1e0eac044812307660d9424552118ab217bc19c801f242207fc8248b23227a2c82908c5590bde0ce49049210a1cf0dec8735211a41a483e9018b64a41b007c905c3ab0e793d766c68f5c91ff043c47f520984124122903c4fb0c720682901c3d914d9156690182070bde0ce462881ff003e434c10e8265037a39620f3c3b50a2e079c2ac90d7007a197c14e920584661b1c2ea4f4b8aba3d2c4075203803e01ac5368c950bde0ce490147e9814e0c0c11287e8a407007c39b872f005e010c0de80411de61e843999203080e1972901cd8f18ea0ec4407821d24030824132495d876a145c4ae4e03803e117c23283d501f6380a76dc6450c8e16da6f5c1fd1bd63b6a1fcc0fd208d054e1fc8152a3ff138c63851fd874e127c70c51fb8abe36b28c2c115230947e621180f89b6b36d471051f7875238028fac3a922d1159e00f890e8acb15942b345798af207da8f9c2a9053947c626f8722a3df09dc7384d938046364a8f6c78b1e9947ae260841d0d9d47a60e991a68b9f17242e78552a3cf39240c251e5875242b28f1c4ab234247861d4904ca3bf1f3c1dc51dd87522dfa8edc6510c9a12328ecc2030d2e162a031c1ed1b1a018a8ebc4b71381475634b81070885474e08a84628afb0f64255834512761e842be90c4a3a318f413e51cf8f0e09f431c8462a39b127c45b51cb9bfe0dd28e4c023018e3ea28e3c7cf0b154716185833ca3871a2423151aba3560d428e0c88d118e38ee18786d681030e7c08b8423010238ec2334d1587b234528dfc51f06e946f61bf8370a3771e347a651a989be46a271dc1ff1c7546e61c68ea2a36f3d3463e46a78d4e117a8dac1bf0a1946ce24c8b42a07b107481e51b18a2e0dd28d7c2030d2e46b62af8588a357137c8d351a9837a469e013820f03453e9e2ae8ea29e8b080c34b810d1e8915f61c2878d1d220d342be843e8a1b134c7d3850ca34b0dfc44f51a38eba0552739c6b70bb9027e04f8e72a343105c865519f8abe30ea8cec7d50b1502860508016a33709d40d2519989663442792c1ff1e49465e0f081d105393b861018ee0a32b15dc89f5193894e390a8c8c4c91381463e07f8eb49dd7080c7754e739ce6037283bc55f20ed46361cf918b822e3a4a87fc39f21fd3be6865879e83a7074c77c51038abe1e843ed8f85220616ea8c4c0a101f1440e35b9102a30f045c8c2c42301e9460e80f83948f67043424e8f210f663ad27dac39f1f6946061928154a2ff0424618517d833a005a8bdc013034545e613a81a6a2ef105c0828442a2eb0e2c1c985aaa2e70e742d3858d0b5945c6619810f185945be0818b169c0701bc701834ea2db105c20a8b36a2d70ea41d38d66a2d3007c39e5167969212c45a04fbb8ade3eea67fccff094a33ca67ac499096233d28b2c64f06e93e1e0858f86a2830e248a04dd99bb2176a8b1c5eb1949458620b84151959457e13c827701ed45761d48d809ad3129c25e8d689f53078402d442d885a3ea27bfc1fb1efe07da848d0910b59456e1d390ac9c37386c1e1506d87160e4c2d647e7a0da042c77987a10fce413a8acc7a11261455e1d4912aa2ab195420851539c2e) (ReplayFast.packedGroup 6 0x295a42ac8551466214c9348a569d2f0e7c80547fb8ff61e7c716492b80423d9a42ac79f1c5a29f2429c28b051e034c09f8e97024a214c13b8275041607d4129825714d2249449782e11255214e13b827510aa214c53482d50416214274bc3ab04f209a45288e97202a1fac4fc4e979b1e12e48f0426984ee09a2525d27114c11fee6c7874d0ff528de091827704f228dc09680f90852292a078c28b051e09dc13c80f1206e457a576c2750a06069a54bc27704f22a5c74b8aeca4eb077c8a45273803a44f2938c277041a42ea937c209243d49b610e8e70a01f09d4807521f83ba487a935c39d1f6d3d9e13c8f66a4d3045c93052678072391a932c02d002d498e13b8275107e20f41668840a4c3108c8af525f873a3f1c35585a6a4bb0024865525b840e1cf279bc10d1e6d197e38e87190cbe1b2414e525986ee4952840c4cd2101119e7c4846689b7136c290525589fa495292bc90f1735106e3bc841aa473042491c806c8f731bcc3dc87a4a2b343148ac522b9fe21f5491551cf855a473a92ac02b072e0d7283cc3971e5600ac38b84df09e6161477b9078a4a715bc7df444f918e113c42d52518d1a488279bc697088d0c7e18f8f369c8f009472343f987f2176a7e1c7a51261270e1c883891f8526f64e186c11379493e26689e4a49b1f3c7f8443388660d32921ca8f15160a7290fc0232291484e1ec8b969bf70ea41d38c06983702ec20647d18c0a37ea028c0510fa12b8e60d8103021e30821a7c01f1de61e340348351069e03ec5714d69821631e26a6c4b31ad112d625a8d4c9543042c63649c795422c624a6c9c9138e14a44a65155a2de2c72597cd8f165d3cd679a801f0082482c6395001896e4552796c1dd00463cb48684f359e6a400490f9212a4670f6463e521f80822a265448c38a0033cd48009213a2fe066a800cf35008231cc0ee8023012607fc0208a8d200200b478290d121cb48940cf4f35808231cc0208f35165248cc61c4f35803e43940348ef30f42436c79a50e580822ca479a802f00822a34800c3ab01f607fc00f8a8f151631640818c27192a420c7478c8f20ea073c38f908509be1e7c8bd8d8f20021ad279ac04118e5073e0ed81cf05393a3e11690e48ff704943fd8f34950f15d48434065950e019400f8e8f18e12a1e0328a86a0cb0f5478e4a8798e20eac136801f2416436c5938a87243d3fce1a8834f15c7137c1ea917294b70a14066406580ca296c57141b5802e06d414e4f4f8216314a571cf4f003e2b8c03587370f1e0d4426f8a6d00ca3fcc1ce8f5387b231b27a7cae300ca484c77a801f227a2c8a571c06515c63d3c6288c6d021e3afa7a7c3ab04da007c89e8b2314fe487c32e8f531bb61e3410e834f080e235a571c56f15c538661ce85a722ea490c2324ae3873a3e0a032c065008230e46398e8d0082007c3d08ef300d22a260848c5880cb2a24020801f18e62a3c54583ab227a31f45718e1923fa12dc6428c9106f60ecc20e8f4f22164194032524b817e30e2544ca89008231cc0208ef516512a3662c810f18f92a260208c730756436c3cf87a31b1e1cbc5948a89151a42ca789cf131efd4926192815708121bca923c26502fa099a91bc20d0b553a7e3488e9e90572284204882aa427007c03587370f1e484c1a84ef594da007c77a83ab246d224e35c8892a48b0ebc395524381f6251a920c10b1d7d48fe26f8fbaa47b1e3c3d18e8ca4770dec1b752399de61e843844e1b9c360d4276ec7311db948ce00f9232a427137c2f5839d1f7548466c7880ea17b0ec420c812f217945fe26f90d0808345fc1038c5122fe081c0208c9521a2137c00f83510f1e1e8c8428c5aa3e30c3c2ec517fa3e2010257bd17f18a108c61188af6a3e347c486851f389723862390cef30e41452613a819e9d1f43446c0c4df19c344c41a84af784660a72551c5e7045e099a550c109163929ae0858b22941f09d48f945d58e5e4522134c22f1ce10106020826924250106134804118e109a602085d5164e325413445d5808217543f291f5192a322a37dc6c50df5053e0358ef30f421ccc6c783ab1dea38f40a7865c8df708bc74745d58082325457b4269803e138c487871f1b0101065358b2114d6019c0708095141e484400f802f1cce1cdc3978043037a1c8c26f8523047609a402080bf1de901065508aa300823382134c5e70a2e09a42ea85530df60c3c15a833e94d7007c535920aa46f101c70c5233a1b6052e1d587a10f3e1e8c7798d8f0e5e3b2c71e814b10211bee28b85d50df6154a507ca0f1642283c10e802f246e399c39987371b1e1cbc40783b101c2007c1179232a46f4844507c0e1003e48c41d58a0f21e63864117923589722d1a507c21d0a46081c1178a0ea4673b746705231843a434a7a7c3390bde3d3a7c7c27703f932ae0878103195523767c7909711ba180436c522f8d1e46b2916d1f70fbe48ae3d390849b97372c91052298a2e24b486b85d31bf20fdc30886d4a44f0ebc3ba519da33a1cea912c63d1c450e1e1c38da9088942ae0ef80932155482601c8372a28f14548a340e1a44a1f9407050d183ba4342070d22501c24822912c0e1244a081c00f84e306a21e3c3d190db18a148961038c56a447267c1fa8374a443157c2c24df79bee31ea395c02f0e553be632685d49cc3105421f457f9df2)))) (q (q (q (ReplayFast.packedGroup 6 0x9f430085ff212618f413a9263019d2f9e5f38203040a2f5a95cd2b90402081c68d52b997a2080c60240c9855a09f4064863d1e1506c60d880169ec704bc8294e0b882e382c24c8f62a4f749ec95c414b8036052a76fc01b1dbd4b5689e917780024a9286fc3d921be4302256c4ad0d1a45da969c39f150d4b4634491aca49b04bc9265245825a4912215c56f0422252c2d485ab0a0213c4789867b0c3610ac1ca52cf8cc236e431685a4a59b04b481151f9841e47e2965c67d0da10e061ec8381215938161ce841d0d52150c23283d51c094b260d78238a58f083c6c185791e854b160158f33041215e41c6857725873d0c1ab861b258318fc0d350458966411482752bf8d0a3dfa65bc12d024a32da1b5cdff06d6005a161c01d05851fee1d587fa9c0b03ec70252798aea49e295ec0fb1c554aee1cc8672a49b127c82951e18002243a1fcc01f07f1453e86591e09b170c3419e4983a49a3e12480cd8b1c1d23ee0d7914e8a6f14dc7c545398a723e2a47ac8f505aa0bbc176890091eb23ec47a82f3130523ee16e82db11f525f617782dd12f947160be833a9bd70b246f549f38e021b5a167c2cf05d20b844c149efa38a27bc4f989b6a57300e41bc80251eee017c6ee853b24114ade3cf85daa56b370c08c809aa54b3fd482b85daa50f00941bc803900c1471635b9286a3271b948e24fcd873a3f3267ac14923250be62598cf485430be415047f987621fe28f5c4c1254915ae278856a85670ad4159500f8056403a525cdcf1495458e09e91ea88ff085c8b14453816e11fa224c453089138c64cf8e308b8f1fa42e3501f8726407a959c67d07294ac64bc86bf13c94abe10e8e80a20f1da4123506f8caa441a6f6cded21513b7e76f906e94bb297432d52ad9de61e8486052aba26a4aa631d83e29b37024c6cd52a78aea3ed2952c41d21354a8e10e8e82a5430ebc6c7877500123fd270ace15225908ce119833104c54a7e1df83d51d893d961bc803903ca13f472991351fb20e247b2529d8072364a73bc37d1ced13d601484f48ad7146c2b5529b8d5245d47e65299873e46ae08c8e92a09706f43c691aa90230ef4825881083cf0ddc0f35297843a3a8a4a8c1c712a14a5607d8446a3773d548dd8740a193157c86452938722169230ac6150c060f8a811c3b120453e2686b8f8888ff11fc7c4443389c6157c1a28e110f1a1ddc2199220a5230eac487800121194a3e346869718b94a3632a89c8a517484c5c95289a466319a943c9ef250e27ce37289f2a50f1b744da49f38dd627ca8a7c317229d471636e86e3135d1866147861907ed43ae12682b123891d0e87580868bab17543a14fcd8d523f32220c499082a11027e1cda91f853f8e0898fe2a50b137c4af5283803a3da22b6c3b70bba175c36285f889df15b41c880390ce613bc1e4836ea50310a4893527f885204e408980f300263f7a93ecd8f1b4149ee1d98f3f80720dc429d805e8df70edc37d4edd89863cfa75bcf4d003a00bc76e8794950b3adc93c48fd8966413c3d08e911c223d1247bc1051d951c361d490c08a870e7454242b38e1a150c331418d831a0acc47e88f5059e23da47ec2e105aa23f25e4cbc904462f72448c6dd112115ae2b584dc89df13bc89a5279872e421a93bcda124cb415c1e152638046068c15591971e12028290fc3cf0166029281bc02720190c0601783009b2b0de46ca4a15a1b61e7c6c783ab009e2a2c0709037041247bc90f821d101e285281bd037248708748f7c277217f08240fa50378056436c3cf8d8f075609e493280869d5700ac0ef900e9cc70eac40742d7885209dc13c82d695f30edc7554ab184ea009c10d819e953304549304a8b94722a2a52ecd8f0f3e430227ac39909e928e613b894a8e430a341458281051e490a27ac4f506ee0d7216bc13901f103f610e91ee81e308ec146828104ea07fc01581a7033e13f40f7404fa4ee03f413b804f043a03c41118e7114a103c6027821d05ae03f413b8223147208147388ab10e4201ac85f800101e22a6251cc2771ce22be2027c0fd047642c40ff8709009d28de3d0879f1de6363c4034709a11a0004905404fa4ee28e41d5804f0112363c3cf8708809f049451b404b809e012c00b48819d7605523b1c01f033601ac07d876290f30e6427a85a485af0b5c53445a39cc60ef2228c76d04910b5e07e8a5d064208ec93b90bb0ade09dc0fe828b05020cec1468275013208e481b887911020ed42d182d71d12498c228812087030e0485a50bb84ee42ea93bc0fd047649d610790b0a3f301f41c68ed6a1630a34145827703ea07ec2ba8238a06f09dc13a887911020b644484aed844642324c0c09b1db10b4e17282d313012a5e014821b15d9292e30b860704ea08540138f5710aa141c0d340fd94c2297452580fc90ab0854013927490a7006c39e40fd8756214c42a812501fa3a34503c7a121621e7a078c3ab01e203ec03687331de6363c3d080851fea048c81b904f152d2156429885523f2281c934c01b1ed147e642a885301e247e43998d8f24d228040a7c01b029d49a60ff8a01075609dc407821d03e947e607d8ecb1401215642a8852a06f09dc13c91f890ab00e47238f3514dd214e5198853042a487a429c8550756214c81b802f140140de6c7827704f202140438123043a3a6c07c485390a6) (ReplayFast.packedGroup 6 0x15340f2828d051608e416b86250e4e00ac2c3835c8e4f2adc56a83a9044600bc3a142d7851a0a2c11c8a29141a088c16b91068c4b007472c4587871a3e3a17ec3a90abe1f343d78edb0fae1dbc6c782230ff2368404482491a4e0bf492e84710e4e19c440542d784462a2c13b8d8f0f5e36848fb802d0a1207f41c8837080ef3f2c26987c50f7e13a203aca7514c209a40278a8b0af617cc03a8a9900ee04645498a6914ae28cc87890e080ef013c1348a8b0af617d453085f300ea13140278a99151609d45498a6914ae157c03b85890b0e1a2426f846307aa1dec51990e1201e24f439b8a6f14021e3c71c4077809e2a6452b8a8b0f9a1f5c6c78e9521c228cc7818f55140101d6549915d00ea29a4545855f14fa15ec02786130c0e1a5c77586b30f9a1f543d38077020e295c16b8931150501de54588172342432c52b841322bd01d6545855f14fa15ec02786130c0e03ec39a8a330226295c3598a69082e1a5c77590770fa60d1440d8da914de01dc03a862508891cd607d806d1de61e8438647118956260a1e0c6eb18b909a613482770aea3b5a134c26904f21faa134c27704d2291439a89f884d309a41e0871115ba03f46db8a188e2303f438442698f0e09a455d871114751e1e51c8721078209a455d8abf14760eac2b39267156d1df6015919a8ef7009c8cd43c18bce177c2f2909f24ea0f0239ac02f24da4232312c3771ebd0f0639083c1157629145738a190036399c01787331b1e18947a58d868c4b09dc936808687830f0452989f9005e18946c7879f1cdd189613b86248e23283434dc3ab10a5189693688d8878309dc738821d0c4a28b41d58a370781189673387331b1e398a306c73b06a61f541ea91c30b1515ce3c4801106ee24b41c6857306b60d741e48f188a7b0c0c0538728890b1214776449186aa0f82243ccc110da32fa1a9c01f1c120d4a152c83b054a20e221ec67f1b4510ee30683e28583008c16044058e2217e217fcc61021630ba16fc3ab10210b060e881a282c7008471940d5954230c2064c0c9090e03540d78bac81ab37cc1568fd301aa058c156853d090e0a4419d81770192221c156853d090e0a4419d817702f60324202888482c70354156853d090e0a4419d817b09220cf436d8163087610f431282df0cde1a6c40187fd0fe21dec13e863d05820bfc20289210c8624d217fc53d055a121c148833b02c605dc42e42c185fe0b0221dc2ad0a7a121c148833b02ee05ec45d80d50a7a0ab42438291067605dc48540d5855a14f42438291067605dc3c388af055a14f42438291067605b40bd878708c605dc4548491055a14f42438291067a1b6c19d816301921e1c21d87351266266c17f80d505be19bc707877d100a09f430e869a8e6b124421d82ad0a7a121c148833d0db60cec0b1829901921e1c13a861f0e6a211c295888305be30f40e38b571e12008c13e86050c7a2b8c46d48838f0e0ab48e88998908f05dc36d843b0c3e0cb43f787c111061a6e16f869a8e6b247c4a482ff01aa0b7c33789010d35124686e853d090e0ab4148833b02ee05b40bd8787108e2f2442142a5847a20da0e6c2a503520732243c4910a7a1e1c243834102f605dc0b688431f721cd25e4c40510951ba637486df12352eb60c581f4890f09d424382951c9209ea436c49d093232f2248c2ad092221b25a5c49f1c8521b6436827a95c703ec75781b9002d21b607d8487061a21b4064817715c63a6c07a4ae381f6473c0dd8a0f804e47e248ecc51020e307a48acb351616040c5ab490b880a2322475c3890716123a456cbad18a9222662e8c55094a3142243c2ad090d21b6156830b090f121c50741b9855a06e23bfc6e312391a76484890b0dba24322ebc03d076a46fa2abcd4900ca303a29ec2ad019e0ab413e863d21a112460bd80cc890f17fc13e41bb95c606ec5c842dd907220fc16e884c85b7121c44482db10e9121e17982df10d910e61c4837087ff192c326871285eb245434e88ea84f70ab406641f3808231620ddcae31716041c5cb41b984fa181405240c9855a0c240dc833b041203220dcc16d02c605dc0bd82ad06120af43c3831d04f609f48e78df30bfe180431e8a0f21263d6c96b81ff0316084410481f103720e2c079801503760ffc24881f305ea314486d87a11de6399c1bc8b1c85eb0bd40878c6d07561cf400d837916450bd617a877f00d907ce0f98c3d18a20eac1de87a70eda092428f8bc887ff05b40bd91cf074507ce5cb8b9d0d2e21344578439117506e60bb816306120ab413e85ff141e180496b81f102f605b41048ed3032e08440f9818b03fe3d6c849863d0c6618146f991cf0f0e09d41ab83ff0a7a1c4c0dc8f411f1a10a41ca848725b106e600a81b901e60e3c21485d71f1914f60bb8163061205ec0b68ed30dfe155c00a81b901e60e3c2ee853c8aaf3d0429ec5f30aae14f40dd8015005a01340798429115a2f8c5ef8bcb17c243d45f448ad915a31a45a58b5d16be2d8487ac49924ed2d2e87a8c5e915b341c68090f51695155e2ab81b900be033a1ffc787055a09f42ff8275061205ec0bb816d25ae08240f881970422062c0ff8f5b141e18cc8e780cf1e12017c0dd836500be06ec7a092dd25b6484c45488a707fe22b296ec53d0be54b6696c88aaa5b729b496cc8b307f6230a96bc309055a)) (q (ReplayFast.packedGroup 6 0xe3e38287f2833b02dc0ce85030b3e0f841c78d9d0ab2314436c87c39ea6317a36cc96713160b844d245598b22163c27b859d071e4b3c6ce8503016e0f840ce8023004e00642cf84df0ab20d443ca878f1d2a1e8c36c8c5316462e5c4b4849f09723b2c8428c79186606ec3ee8c7e8db30f644dd455998c2313c2558968884f12ac4dc438f8a0602dc1f081950b222534327838f1376109c2ac46b58c9e163c2ce83b3072a4294212903a8ab33184240c4ab1381109e2bd8a8b016e00642ce84df06a21e3c3d183d9210a24ec63f8c790d323edc1e9c42720750e3e1f08c5f1ea626ea05bc591032a15641c780b7129a193c27884f70b1e16742cf863521763bdc79383d2889742ec77b43d3a14e376a05bc38f016e1564354818d0046009c28184f718ca2e6c0328097191a226445286e3114102de22d858f08b2004c2cf80b709021ad478940b78b1e167c789845508b6112c2ac86a9002613dc07980b702d205946dc882b112902de2cf858f0896116c0fb80f7062203cc22a86d9028a02dc1e946d988b6112c351858f0b3e498407b80f3207607dc188829b0289199e62e82011899156627b8503087b008c1bf438f8d5213dc2c7859d0b224b3a0c6c59f217606740ca84f10a0613dc2c7859d0b3e18d42c884df087a0634793838f0c9a10aa0c6c6750c9a009c00987c31bea41f436c8f8d0d521be42ac8667023e06ec0c682f51a4a1fbc5ed443d8c9a10f489347ef8d5219d43268027002641f47c685590376066a3e1c6f51bfa0a0c6f047c1812e227a34cc011076a0dbc1e68fb68ccf0a443638520851b08141468223000236d2317c62f1e32199a321c377125917ee671811317ed0576186815d0675139e2c186230a56190c3fa87ef0f861f0427385fb0d312b568b88b8c959319ec3594ab1811a47223cbccbf095632f2140c283050a0a0414482871f3502860508f4f15622f62050d171176d00d601a80a08e972b643cb432b850a3e2a067c45d11bd012e15b80ad0096033a17dc2fb06550ace31782b2835b107423240c3835a1d2c0614abf933e0dd20d6c647035a14f255dc2a9067906de2e981b70bb12ade1cc85030b512ac60868b909547405c76640b58072017c05a8e30954315a42ef85d291db0b644764a838962477c7b54a7da23224c2537c01f1c4129a64f089e30dd626aa52bc49f148929461cb867307ba0f7c89a803906f200941c7842114763d9c305861a9497081439e47179b7218c438b4a459c2e3882520cd8f0abe1dd40048da0947b3bdc8c14a3b8ca2193c1b644dd81c231621acc397083e108478c835907be0e4c77b851509b928ce3d081ff069d27ae4f489eb0dd626c2342c6110c021a147b74a2d8f1a3bcc1ce84c11c3d28561438283028922161078885234d283600e906294030e142c249f9882a1a347f249c3a14a39ea4d3c291050607ba4c6c53f13a111b63d0879f0eee363c236808492d325a44c682e1134d266e35c8f170b7a0e14284847507d648224ccc415075a41a24a4c2191c6524d6000905c83d707ac1058aa2926708147f887cd0fae363c74a8da100023882490c479043a1adc2ec491f80720dec030491b841a270c6d3490d804a49ea485c79f1261242678985aa920315bc1d08394908f06bc42381ee91b7136c1b648bb838e3962457c3f106e922a61008c2c910f221c48d86e71211221e37286ed121918e631c827c910b3c3c0d34883897e3812436c56f1296376c1d084f7062240b42d6485d8ade0e644a585032121214e00e885290ab00bc16148539e623e4a423c283047120ee01e851f06e1206e2558ec50771205e26f8f98902300bc7ee47d3a0ce1f4a17ec2230f9a1f5c3ea82fd0f5e1dbc3d387f904921b9c7c2480b815a0332402c37d24a9200e0ef91a688930f7c22447fd808a100c298407b804e01ea22cc45922411fde37a908a8fe70ad43314633861e3bb22a8c6331f5d02e605c8550819302b406447f187920f923c3c3cb01c602923bed2cb1bea16aa3bdcfe1073e140c406906108ba3ae20ecc3d52509018e1c28497215d017602e8037006a018a02ec05d00be07646c645878c0e29bc53092710e4229d4530804f01c21d842c389f9005e490c8464587809e161c5304761a4de298239acd8f20291c9e6c883008c3f1b14754461782e226d2303ca61065b09dc50a8a7484ef29d40278f61146501d603a827703fe42c213bc07503fe09d413b85e70bde17ac42a8eab03be1c840cf81a10032137c1968a1514a229045298a3d06a21a3c6e5432d948a01045674277a4e201d40ff86170c0e09dc13a832d0a0e187c0d0432d80ea07fc13b802b0e4d09a679a8c6680eb1cd403a42598fe6399a03ac25904d2291450c807504ee09d410491ef24e22b2412887210aba0cb40d04727a292187e12881f484d309a403a820b00ea09dc6e1825703e909a612c807510aa2b3c30f807504d217c46e7825f1561187e30f80750bda286456e8dcd0e41096603a804f0b0e1c9c30f8a8b00ea09643a1c4df24550966015877d04b245e239ad26f00e91c9e03a8727142a2902393ca8b009e01d40708a328c3f09a457080750c3e2854528461f84d201d4570804f0b0f0244525432d89be362216bc49d2285073630f81cd0dba1d843fb832c851b088c1d8874280eb29d403a81bd04d22a2c2bd85f30a8e) (ReplayFast.packedGroup 6 0x1d6c39987ad021604b41d781531f0d1d5e3ac87570e9e363c8634c998f521d743cf812d094e1ffc0aa8ca3064232626ecca1522290b5e8bb8dd882a7054c16b5039883204bc04f502d843a048c313481b8756041c20b83d91035407e1d584a50ffe4132404c20124151f663ec8809214539863d08e911cc1404e8528de89c330e841098e19022601fa70cc3a11c313cf65b284151e79403e25491809753041c5d447138d861c4a6f8c12d1be13f960818c1e9f67363c7d9413d827a1b3a7eec20118a13f4e1cc85690a0620344a582110b5216b433d85e11ef93f3e2e58bc907293f0e9018c5e9f5f483c5ae4f9b9bce067a37bc6f72115245658e810f1645041658b810512293e66103820518793dc627b900885ef1a3c17b4f6f821e30f27b5c4df20113d7e0848c5a9ea7043c6274f4f840248e27a5d1690ca7080462c452d843a07fc74044d58a5a13543294f41859210f2193cf3b187907160e28327049519263228649211d233e27183d9119d398624c8e609e77105c8ea4f3787ba2032798c4b718010b066ed894b05823f9a796c67b12951c1600981a48dab32cc24946578cd23c8a329c6570ca61dca114cdf90daa174a099c2290e0a04ca787c46f0afd205e1ce88169e1312dc5c44efb898a4732246c12309193be600d8a4a95f315d457c4eef840a24a2776c20f004207940d18e8709f609f40ce8283047215e477281f49da7026c03f4ecf822e3f82766c55d01011a863508464806f376c4a580e3058a005c01b82389d8f02440898f789d8b044c7ad4eab843a3822754c1130122374a6e6cdcd191d3a9610791a71d0e46540fb4e9b87aa012484d461f9b4e187a73dcaed043a3a9c63f4e79876e3a242ba8bc89c87023476c4e3199c624c270fcc7d20322c8a70cc2131211385e24f8d649c07138c7014e0f8d2e485c7754e09a3723a4a320c09b0c81381650081d91e6d380e1ec834c9b9710a49294a018d2e28046e5429b91fa34a209fc29b052a04fc72f4de3872e3a926f0c39f20262c5a6e6d019165536de6db8c4d064a30f26bdc4bd094e35ea2f7c5ef099d372e34b8e7894cb0edc5328e5a9b8f004c81c4db786423bba6dac10d02022cc26d3c3b7202d368e05d90008d9b0edc74446878d9a1a1a676c2f919d9367665f8a111769361e85c834c8df717a437d4d498d1e12948ef858a9a7712ac7634ce38ffe1e7a32ecec30cb92f6627191c707792f2695f81fa975b07642c54ae7882a12647e1844287a30f4481d49098ade2422336c64f1df1106e336841a95c710747b84ae18a06169a56cc09b1b9d2b560878efa925f1a5c2c48e8b23bd205e91f90628d3f1a7c35247638d520e7470c81ff1c061d8c1c98816924f24bc4918241124d2aee31d8ece952f310c1ec8c3e94b31b8437288c8947b415c96642f1a08e39f2176c2f105da21d24f9c3190369271637a8de0929b25346dd89c48dab3bb495986d4861f11ac2d886b9061e2732063c41d018d168e10e85a293770424103806c9373007416f49a596ee2dd43fc8b4e926b0ef449a85be9317015c12e81ee92fb2ce45ba87fb168925a607f8c2292cf1eec37848d7a222132238ac7150e260ac48e2443188621dda44ac287052e07ba3f7c311129506be0d78270851f0a3c3f7486d841e21b23bdca970ef521761d08eb890770ba44be40f181e2181a415c4fd14b12046108885c837302a40dc430f861e27ca1c7c62d071d197e1da883a84eb09d493140518fd2197a026c04d00a11fd61da922889df0e3427747ef850e488a3dac38d203d1d9e1ce929a8eab0824796433f86122aea154c2a906120cfa382c7550ecd1c0e6278c1d02062e4a185c30b23e11b664a586d38cf637a2340d0eb1bb518de1428dc68c6b17246ed462f8036235a28ed0ef211913660e38810862b18d4283427982463a120cbc197002d059601c923a818f00941c584251c4e4aa41ad40b5816a13040b781650e0a1c0c1c6838b0712440490f80c7092502d61d98279018a009405a8e2706b61c0c1ef83cb083a42740528e5b09b2045451e40b5871a02d409e88eb018f0c5436c40b5873239741c58279002a031c0128d8d1c8a02d43da816b02c205dc245921f079e0dc441d85191d5e14742f986811bc61b4c317835f221e18dc38e462f8c5e18d438e47b59cba09e400a80c5004a465c02f40b59cba09e406388eb02c202d2382c279002a03140638025098205e402f81b30e060e248674703804a389c1ad863b1f9d1b6618c81fc8d6b108c9354699883a0f7c1ee8aa28cf30b244a5458f821a3a7a2acc01d207d15261b783b51f1510f613c80a320750676142827d20d504d609a9188816f13dc281843d016d063620a849b0f6902de2c88195016e06742cf85490e06253485d818c81432b540508109021a2e5a2a4c0b7032a13dc2c7859d0b3e164485d818d259e25320c6cddb09e213dc2ac90a6816f067424a80b70032140c27b84df0d32063433c8d3b1ac60d441d38548831b15ec34c8a8b016e009c00c850309ee137c0c6469989ee31c20cec4f7033a31c40ce80b7004e006428184f709be15ec5458699031b063463d86b517ca479460646b598ca37dc0cd469998f619e663283511e76320a2acc58f0b3a16447938a650cf106360c6858f0b221ad42ac46798b1e167434c8f270cf240ea2acc3b70ba5))) (q (q (ReplayFast.packedGroup 6 0x47c2c885950bc20ed41a0804d244a07a402c90cf0b860b62026c3410072008c02d8193099e03ac0c4404b876a02a428080e70046051c0588039131232542b4804b02860c2c0cb91c9067a0744062817b009a063c85d9196809b008c28080b10072017c1da8039131201340cc906a83a300e401183b51312140c02d818f2176465c01a811f03760f8405c8844809702a40738147009609d2058c3430072152c02d404b81620314011803903a20164470804b079e0a8405241d18a0200e48e4827d00460782058c0392392008c1da89890a0215ac2b4805b03a2063c85d80b1023e04d401a842d1b0a167414e843d01c61a1a058c02302fe23cc058919684eb051c4c341998b42167c38983b5007226240118f67002e0f447db414781ce02a40a380390a0209f414381990ad245f413a82a1876a00e44c48679087909d605286111efd051e07380230152051c13a83b5135909d62ca819e828f039c011814700a60786108819e828f039c0a38039004602a4280856b03c2047c0ad8173026a3d9c1c585a1033e015c6c288e103721b3c6ff41e1876a00e44c48569042242ec0f481e100ae361486788e103720f3c4728dff243e40ec21482c701e907a6011819e83730ed401c89890046018447080b9232d065e011833b1d423ea20c4c2cf132d051e64a8098826b0ed401c89891ece415a073c0a90a0232542b5856901ce01d42f085950b2616440a39057023e06ec09a82b31b92050c04b8fb7257e23b461e8c5d054a213442585c905c1051e1da82890532262413e81ef1da104d605480e70b22164c2ca85e10a0232540cb855104fa48941438283012e04d40c4817f1f6e11ec0a34197837602a407385910b2616542f08c950ad215ec4478fb7257e02ac61e8c5d108220e4194824305420ae441b413785b60b7209acba30dd6213442083c1109503b62ac8c7681d703ac176887f05e621aa075c83d10720bbc42640e7911e02a428191a4819b1b744f240c981f204d409b91968153039c01c8023056e264464a82ad01da02a4064811f002e038c4a540c9807207a413e86010ad2256c7bf803903d218e48368551076a262413a863505b20cfc18680f4815300e40f480230ad2166c0c581971f6e016c06481b9015203ac4828d9f13260332170c6dd109d0b663bf89b4859f00e41da85c307d20dd2156c0e70072264407681e90c7222420f4c02303c20ab402d40ed9232039e07389950b2e3edc0768ba9023d03b64ca8c9505b2269c4c880e70b2e3edc15b8599076a42946f490a1090a37046e482cf01da06ec420884b0dca213a076c991056e325416c8dc901ce26542cc83b50b2e42946f482cf134e3edc85084850d5e18146e085691b3e03b4170817f0f9607a42eb42e18142132c443884081db03b44a542cf98ba0b3c420883d05c220e2155c2e110f906460c8888c83633b54628419191861b9446340e79122325415b82d91b8237244c8856913ce048408f81491296039c31a80e31e4e1dfc2cd85fb055606440d881ee8bf73174626886f0cce17ec47a486f90de448c43a49e79122325415b82d91b8237244c889b50c6a1dfa4dacc5d059e20fc420884d03160b9441e483f98ba0b3c375c841109a0ba441c46d9918a230c375888c8bf717ec58a8c0f003222ea16cc3b5056e0b642b489e7042216b486a839906fe20fc1b844e78dd6139a16cc891056e084436c81a0856f0ed42b485e113b60b644da80230072296415b81d100b2238405785d113d63d9c72449eb936a0b640118a59056e016401c88e10ba227ac2f085a71dba37fc6bf4a5992b626d216cc99105b226d4011803914b2016a4dac5e1132b26447e991a4930f0284090884885b3178444842d385a626544c382d91369239647988e49753039c4a549af803e30924c8c991135e223c0118a5983c227ae31c88f493cf16642cb9013034124162b4859b032e03947934903a43e005a468c8d1120624124d7c891076a223c4c889ad80ae268e41f90ce9323223c4adc0231f59246601188f4919b483469c48918422169a447cc95012d20fe2e28dda8eff233452c8891111d06060c08d8b03110a8641f884b109a0a8442046e99322256a34ec69d0dd21dfc48c499798a2317425b8990890b0ed42e1848506e9264e2638184932327ac8c989e70dc226b24c4c65122c9256e4ad8c5c8d870c8c4d542d385a6264c16689a28d4b1c7436186a491eb08440d348ef91de3142479c31b062e176241dcc5d11e620ec60048f3821e040c65a48ef99562ea45f640f3885a03ca476c8f511e623b4477498593ca278437289aa9077041c5d942cfa4322e82055c2cf015620ec4c482d5132d15662ac819b18d5258e2ab82f5243215666048beb1802156458a495b92b6258c4c882e1135d258e17782e91309256e4ad897305ca258a167c31d059e02aa676cd4d19d91cfe01783af1f261cfc04350af803a22ea84dc4b322cd424662686551a2539867308930a0fb00bc95250778426419a834c4b7189901fe08d807ea0cf370c71581130135418625991b2a0bb1b6c2635057885a3eda7e1cfc318d9413639b872f1f25411e0968109201d001e06e8007011540fe77b926a9f0f480c5b04f07882e041c87149218756363c3d689210c4d328e08387fe848b0c74122475b863a3c1a3accbf10caa2fda0a9c7391b52) (ReplayFast.packedGroup 6 0x32ec04c828f025a113a19ec6b9073a0e9c25282ad0db60cf41df87a90eba411c627433d80ce0e9c0258cc9153e0efc3cf8961182e085c3be88c7012a3eec4a58f410fd50cd60258c69074e129400f804703fe3dac8314331a08e04246f640f5894a0ab436d804b09960cc435c89e50dae3e3436884a50d72279418d89370cfe019c6f8812101e90cc6156804b0662012c61d87e718fd0cc61d38cd91a7a24c4096810b140d0c263ff8cb885eb08048b442e58516279418e8df50cca29a214cc20105310b568388f5482d305a477f42ad8db60aae2bd8a8b00ad0a6677489108517279471d89aa850744f45ff4275a27a345a139c7271ccd094e0258c7484730ef48a980470f4e0bcc173896683031a440c041e1803e456a02bc05707423f8408983e883a7203455b86771ef906d64a582111bb60c4496481af855a08e20c8c9e5126e11cc4ec40eb933a0b544c740b7930a02dc37686e713e102de4c289b70dc626ca02bc0eb0096015c4a582111bb619ec18892c904720a5c14c8285032240241e980b7087a06d20c8c94b0cf608446f781478c720682075c0eb028e085c7b8414781d6077c02b8217240e0a2a09bc01b003e2d72075c217026e402402b8137035e051c1ce82170096137c05b8ddb045608b484183e90322045483a80eb066a0a7456b8a5515d62bec00f871e81d704548419075045a137c824855703a606f407581ce83a70dfc1e041af842e140c40683dd0f92497c0cac289131218e4850414780ae04dc10b804b1bea376c80480b70322051c19a81af1f89051e10b904906fe051a0c8cde51f35051e4d489c90dca273209bc21700ae04dc62e894b1bb619ec6f48def034243ac12788730556223209bc2170096015c6fa894b1bb619ec09b81af1bd237bc0d04137929619ec6ed8de90d5e37bc3168f1b049e064202bc27500ad03ce434888d048221da02bc057073a0322073c39d0726108420f903b0b4903262b782110b5502ae12783c080bf376c02cc7ef2591015e02b83a1043609ca02bc21100be008c01c804b015637148a085a722ea2624278850100ae3cfc8e484c7028e077429d8059067a0dd41848dff0192047a02bc039131238ec049816702fa05c431b8f8b219e0dd402b8dff01e6039c41d82f51919017e10880ab2282017c4c480110d02297a075cad710a628ba073c69d11de22b425280cc80bf169c27891410156012c02f8dc90662065202fc04b015638ec0e98637012e09c40738c4d187a017c09b833f01d5074e2d384f10a06450402580ab066a0cc44cf837f06e2429c13382531bb502ae055864b0c9a27bc52a8aef15d62bcc62e83ab021e12648a98441003e0f544068ad68157084405541938dae1b4414186010cc505d61c4929281db2234172887c8157012c8a085a709e2140405580ed007205d44e88e0d03260dd436081d282eb19846ad84c714d20782076c5a70156025c28080ed0cc21b62076c5a70156025c28184df01da20fa055c5a70a0213c48a0804b02ea38340c98195085a27bc7c680ab1112131c534442d98ba02ac1888faa82eb012c2d384f104ca429c35f90490a02140c26f866113de3174076896318ed03b607d80ec80bf05c40ba805e83c7078c4a5419583b627440e7819501722afa1f9c42f21350bde10182f6820b019c08243e9842224221e9c39d12110f466ed8ea48783148c4a642e18c220b821c0cd7b19fd065e6dc8196826b1b6c09a435987264afa1a1c65115750cee1c98bc8849b109480241af849a06ba186c3ad13350c2e1d7846c85f300ac96142ef8752440a176c3970d310b863048dea85bb012c2b642db80963ef216cc37706b10b3e0138884858f0d5448642b9a3de4b1215bc4ab07010ace1bc84ee8303043c61240598c6e0d04158898b00b20602156c2851f890a96301860f0d5d0a86144829903dd0a561d08da4851f026445b428b9e5a1aba0ccc1990729078e19f819e83a7131c6ad86e88097012c1458a39076a145c55086750bbe15a46fc89db09ee15ac0f1828f0d8a074c2a98fb90c5a23a4457861a83c7177c1da85690a2e37e455089db09ee39542b5908b0dee1fdc37c85cf0d4a078c0e983f3157d0a2e02585df04eb0844652424382e205f42324147a392008c7e2404b8486084402586b50ad2051c1ce856b076a16a42d680751f49051e14a814684870844280804b0ad6090c14a828b207d090e280804b0d6a15ac0a3844b24d6012a0a3c6091dca252a026c04d026a051c25a8cdc83d337c46698125195101861da80391312197c6c68060819b278406689e283c331340e8c9ab12e2090c4a74199884a0f4a0cbcde71b8206820c4c01d003e2bf20a3c4a90936336a09ac4bd05f2129467240e790d221cc11e887681cb121c253919880bf017c45b40b19186231c36e88c4815327944f186e11355017e46386df1189012e0258dcf00be02347f083a11f6e046c07287ea80bf15a4025821b07423edc7f0805f02264afc76b405f8096373c04d805f0a02012c7f083a10ad60ed42b4823b0bc6161c4ed90570235017e02583a1004e086c1da856910ba16a485285e11bd223d2026cced18ed012e64a80a90a02039c01181470162012c2808039009a472413e80230ad6164c09a811f0b2a17841da81e900be01644d1405f830239e4263404d8ad614040118593026a)) (q (ReplayFast.packedGroup 6 0x11ce2398485090f00bc28e448588e62d8423dd13d00021472239c473225a1e843cf878d1b1e3d347aa8d4288e72d845bf846da27a113e0008aec854b0234152444ba05e0f4a216c3770a2e0ed47c4864287a731bc1e9842d180a35945be801b07d244f46a0442d98de0f4c216844b17f22f8c9398b0c88970814466869b1f0d10b61e983e986ee1f021e9cc6f07a630146b2909f1aee0ea47b2912b1a810f4e63783d3029d0a3614681bd07d10f4e1d58f65213e0dec01181e5253a247c0bc83d307d239044e043e98446081449984df0aaa14248fb87db0fc23bcc3a4880687a7301c6a1912b1acd0e3e2558223222d053e6228c85186a053c1c7809b019620c405f8b24871f0c6c1bd820f12d50c6e1018c54860f088c8fb42cd81360aee2648b4b116d0ad605f80cb11c5053e622814f19090a9e717909f050f0b1c339414f98de0a1c04c82a5029e2efc5f192831619053e102920d19a6053c5b042a586f6227a14ac01f14950a1e04c8377113d09c61cb83770f1224b4008803b20660d6a0d5c4c916960a3a018c2050abe088c1d88933051a36843fc90231a4e16e40d58fcb00620c1c13f425d840a480a12dc3b503a7012474441a1803e08148ce8e2082eb1acc46f8f2881eb085c57040cd8476181c10b8f2b0732140c79b8fc6818703ac07a80c302ea1b6c26380c3894a22dc07580c3019a13d47ea809683230e6489a82c72575030e06180f501d641740bac4551019030e02584a503261ae436d80cd01860b841a08295198d030e02584a503261ae445b86db01ea37d406186ab0cc202dc0b38191126e37fc0978eff1851030e02584a5019a03d436d8df5116e064c35c81490d7619141528175007e2a4488e89e1016e059c0bb863704e224dc471852112f2029c15380c313bd05d636d911d13c202dc0b381770c6e372449b88e30a42253c05382a713be14a40d5851115ea09fa07ac0eb01ea129436d804b0152133402580eb094a02a41cc86db20ba05d40a892cb0a0616920a8c9ef02fa02c2054c6db13c6064c05486dd1b8a278207ac56f10f103360758f7b055a129436d804b019a1ae42668192819b0ab407586db009603346fa84cd094a22dc07a8151016e096c12e8503101a444c0d041518d561b6c33040f5894a22dc2bd8a8b0db603d405b825b03a503d615287d10d12192c6f3862d1bfa0e3c30d898f057626ac33d88e3133a0b3466780f51a59033602580eb055a129436d84cd0db6064c05486b7019a0ad418d815082eb03ac1cc86db009636e496786690cc21c5c0ba8287050a181400883f709b60dd20c9c6db13ca38ec6fa819281531b6c054431b8db622dc12d80a98152064e0c98a6882a31fcc6fe84ff0b4d03d60a88ae681d703d4637831b01d61b6c1568329897a0cf2129c0f518de03ac12982ad0db60d046db80991119094e15680eb01ea012c5df8cf31982334c45491f481d703d4637825301d60e7407a831b06520f0608b90368653406462a832512d212f473e87a90eba0554194833f824a2cda194d05918450c6e07a82ad1869094e07a825318dd0bc61d8901484a703d41788c551dc603d41788c6304a62e62178c0eb01ea0ab40258bbf19e6334c00f83a9102d0b9625e8125110239f2129c01f05e103ae07a82ad0db60134265825320320b9410c83a10db6315419289ab01d6278c3488c7881d725c46f980eb0cf637bc7dd42e5855a03d40258cf319ba33946698b4305170ea47b9425381ea31bc07a8b9901ea094c631801f1ad20bc2129c2ad01ea012c5df8cf319ba33948ab8cd282c7045c1ce81631da503d607a82ad05ca0c6c12986db1b6e1ae4254804b099a0a2a18dc04b01ea0b9419482ad18a231d435c83250db608341ce804b0efa04b418d432985ca12a415686db09960b8417280f518a20c9415686db099612a40258329074208643be833f1aa61ae44d8812d1bb224e219fc6db0096314419284a9067e043480c804b07a62db2194c32905ca03d462883c106622fb21e0c3c1075a1ae42548415021a3a7c3d887ad025a11e21e0c4a90096354c5fa8415021a1a444d7432985ca03d462882ad0db6132c0258d31065204341e0901916ba0f4e096902b0e8a403a1e0cd31021a2f7c74f87b70eba411a194c4a90db6340469b8329067f1ae414542e5855a30c407ac0f505ca08ec25282ad0db60cf626682e0866b1b6c26582e085cb0b9435c82ad01ea129436d804b099a0cd2186c7a70f3e1f7c3d6830c866b1b6c11192b085cb0ab40258c3a852b1b0c66740f5855a1b6c02580f5052a012c62542958d72133417240f5852a0e7425282ad0db6012c07a82190efa420480c83a7094a30ec1df879f1b1e40ac59540f5852a03d4156833485cb129436d82e4866b083436d84a500962e7c35c839d067d0c6e4a18dd9136d0a5607a82ad0db6012c265829485c30d046db89aa852b129436d82e1052a1ae41724295989612944118295094a0c6c80c833516550c6e1d384a5077e1e84748833c852b2f146759019168e00748ac8ce10aba137c14a42e1894a013c36d8c690d72279436b86d10d7e0c6c300893705c207a219ecbff0b1e2f7219ac3a707761e7c6c7902a81eb03d41568335067a1ae41ce83a7094a1b6c02583bf0f423bcc48881ff067f1df4927433d855a03d419a86b900ce129436d804b067a) (ReplayFast.packedGroup 6 0x2e1a277c42d06ee127c4e083c3098a1e7c6c7853285ab0fa415a81d1058613bc59485df19110ad61f481d1058603b415a849f06ee25fc594842d074e0b5464745339eaa35f215ac1d101da0b0c29984c9093e17845c082b519ed178659485df92a230e2299c2c303a203b41f48c911912163c24f85331652034446f849f116e0f0c3d1872f038e253c0228c7d134e375c38a841513c21adc201908e8a670f0c3d1872f0f4e1c944af89d509be2ca40e38533081201122cbc499094e33a21f4c3e91eca02941f4c3e9058607445ce8b290a9343ec644443b8bfe10ea0e8c1d10b2e177c402819d873619cc89a863b06f200e43f5820f1bfe06742a492088bbf165c0e88029073619cc1e592aa8b9f00148ac45cda53e257a2e4c09b1ba6115c8e645c39be2050442d45ab8ff211c481141d18b2e26042cb839b10560b0c076849f041e3a4c2c78dc320ce05c44b8833b13560744101823f134e31744bc88dd0b9a425a0ecd1d903b2383a2cbc5a10b2d11ce79f84728b433d9405245978b2e168457e8b8d013a3bc22d0c2c30b2e03b42d08205074e127c1df87a11de6271c03645a98ae61fd22cbc597174203b41618597074e3be4596459787d2165a2d0c3a71df1167e20189be8b2f0b0c07685970b3b131424f859c8b2f0b0c076859f092a165c5cb84950b2e2bf424a8597074e12541df87a70eda025c5cd81c70b4216961018b908b4321cc12588691722062c34b887d05c62b9a2cbc3a7077e1e8477985968b3f0b0c07685a10b3e2e5a2d0c3a7077a1e8477982051cce2c8c2cfc4990b3b025c45b459b893e27022cbc2051cce165648a806c8b071a243ad43cb80720f2c00b456d871219ca161c2c318e50cae1cd820f1d12419c19d42c3865615b416184ef873646aa161c4ef16420cac2b68c51074a13bc16185831aaa1ac434b820f12e9160e2c1858f8736083c74981731b85160e63883a50736071c1078e931b86419c4a2833b02e225642c1456d972a13bc59082c3065613bc2b68c5104060e5c00d89530e661cdc6c7872f012e163c7588d5e8b1f131412d858f1eaa35722c7c1c71b6621a418e8583934e23722b6c4ef01da3144101856d16122d9434b810f00da1ce46d48f3c8adb2e541618c710ad7071c00d904d12a510e6087843889df0b0c05244399b562b52195cc3109de0cac065843918a2080c10788d28a5f4764628432b89de00a41cd82c301da24ac01c8379226a19cc305832b0a5e2a943f5820f0796034417c432b873644d41bc803900520e942ac818f002e4a1c6ff880b24122384195452f8992128c107852e8ad30e6c89a8dc3031e3ce22b3c12d0f65156687f85579be20504492452f874a25c2282c141126d13be277809d019620c421c8c308a0302fc19b44ef89de0de41cb87ed0ce6026425482c689df0de407684c91382128c24b8cda858740bc16142d9898a0b643508f18887f105424b8697087d0b0e5ca80ed0586254c39984f112a61ccc6c7837718ea13bc49644f19b1e3d52161c2c3164113be32886190ae6449473a4439817e2c82026c04d116d0e961018c508637427c63a42c386fa13f40f2855b0aa224f20d5c03906fa152c2a084391c5d053e1d5856681db31140a78c6f063606ac0768d731a8242bc5be40ed83560c6c0a78c6f01da13bc013855709c613c40e382c3141a14bc01683a50a12472c00b44f1a52208741118ea716fd13be5bd90f9005e14746ba41ab990a0c6c63781ab029e03b46418c5504060e6c1078e931b86419c08c817302e20cec4b88e3f038e25144d38d5b12b22372076c4ef063631bc04b8b99040a21cc62a8b25038e006c6d9886914960c740c580ed0fc50e0e725810f070624a2277cc6f0636053c60183d316f50c6e0d5831b190a023462a8203041e21ca18dcc85063631bc0a784f109de2e6218dc14f014b0de401c80250fd63d9c6ff88e124120dbc327838907220d741ad84d70a0a36ec7c583cb0c3607f414b82c9014906ae0d58c84857704948c741ab8356053c63782bb063614022abcb6121a608741118ea71a8514066778cd307a34a4410e82231d4e33ca18dc1ab057631bc0a784b90636315419083c31cca1e9c0de876d1dc208741e844f7828232dc49242bb98de06ac27b8c350a0200a404d82bb2042050442d812512a22cda2a9c3d506aa111c2c189dc8a2300e46ee921f1b0a4a1a280c379041e0c6c4b544f7835631bc0a78981009e0e6c33983791c4e00e457887eb1bfe0f2c1b988e11b764b1a0d5c1ab190913c669f8c03097b007c102920a835706ac637814f1732081425e84ef9ff6318a25eccef13da34fa0d5cc6f0356053c25e84ef19de43ec5a144ef87563d3c62a44bd977e300c4a88b0c835731bc25a8379013206ac1cb82870fd912d604c84a9804a00e41bc8f77190e2382239cddd1fb1112e04682a586f64a720a7cc4508960a940a78c6f08e635e46a084c509523c0c5be913121f238e474d8d7689530eac602801f0e7a4ae462c4473854a053c94c84728937087473a447398de112c152814f08e6025c24d8c0917c62c3426283ab1372007445b84070b7d126e102920d0d362d82239d09f06f62e64102920d051a350a225d25905490f4e102869a854b112c1e9814f18de0a9423943e79eda4b041f34485a5464232239c47316e243e4017851d1acd))))) (q (q (q (ReplayFast.packedGroup 6 0x37e076807301be03cc16a819d01320e9c24f91a5077e1e7c6c78b8d025a0b64815808925462c4a079c07301be026407680f3051e2f1c253812d05b2216c60a82d10fd50a3e1d382051ff6007c0358a450e761ccc253876d0fbe363c5598ab519f600c484f838081e701cc07682d50b4a037c04c802301e6079487340f380e6037c04c887301da0e9c16a849f077e1e843c6828f0fd637fc4598b9b09c64a441a688bd043a0fec0c788c30e1e03ca06fc0df00e60e9407640df80e6037c04b80ef1df603b206fc07301da0e9c1a280ef01be14bc16a8bb3093e0ee420c812f229e41543cf83e9182914be26282d506360dec2cd431b874e0d141de87a10f3e1d3c6c7831b121e2e2c0008fa28637363c5d78419025e3f443f590cb043a027c60640df80e603b4077831b01be0e965d091fd063708142d240df898a037c8e681618072045426291cf1532008c0b0805500a605dc77f91850e0a1fa405188f90c163c7a06fd1fd098a008c1d380df02460c5c08a83a7126a0f54231868903fb2f645cd40df898a045477f81831bfe0c742d18115098a060c18e842320ea2a641de87a70eda09241118b9f0cda175c724407398e607f4039809b01de037c1cf865881bf0e9407681fd00e630c409680de84e70c8442b40df964209cc5ca407381da03bc0fe80df00420e7c1d280731d2505761d7841901fe057218bc1e5123d0a5e18d8c7082bb1d5c8c740df8132170c04c82970046037c0f28c31025a216c01a8a1502ba051418b80f281bf03ec04c852f025a1fac06f885a8a5f2eec7f68cde852f0a5c64b8c511092223457b832117750a5e424885b15ee04b45dd4073822e37c40a080730ab107f60fe8c76846b0a5c1fb85d683fb03bc94c80ed01de14bc0fe8097172a0ebc2628205003e01ac3998ef31b1e08d432d8f11022a307a11ac01f040a01ac3998d8f0e761f7c3b683af098a287450d8a19142e00c45b680491d06087411a8fd101122ccc091811520ea479a297c1fd01de06742978b6f10aa357a297c52f25322c2442a8bf08a5f13140338205003e01ac04b87370e5e0dfc7fd8a6d1132452c5b441fd81de3c0c0fe8bf715ca2ba400f8e210e761ccc3b687df1b1e00c46b08ffb213e357a0fec1fd01de126c10281e500461314873891f02d6008c0f2891f239e1fac0d28dff09be0594832835289e30f548e9449b9e062e520fec0ef1e062e547fd8c7081df067407781fd18cd0f3e9328f5483fb03bc0fe8c7c853744c48db41fd853603b40fe80ef25aa30e216cca3d07850a6e07681fd01de0a6c16c834512621e843cf90c51b1e157489e8001252e236216cc0ed12621e843c6913d1e9a007c588429b81da07f414d808d082a0f6469d80fb1eb50a6e07681fd01de0e9c8958b9c83fb31cc077c19d01da03bc16c81fd05360f3c66885db0f3e363c1d392cd025a34f48778088879f083c1e78b5f005e121c5768d3c879f023443982031a450a6e0fe82d9033a03b41e789310f3e105424c83a7053615d41da8921025a30ba1e7c0ed05b207f40ce80ef079e24c43cf820f1b1e126424d8009102a208c40c817d103a08fc46c449b841e24c43cf8d8f082a489c2ae81f7043a23640178b1e879f023440a83ce8537290414d8cd887d30ed42ae892083fb0b6407680ef03fa0fa4166849b09df079401391a71d0e13ec711891e89370e9c24d890f2522000410e8223254a3a9c675449b874e339c2ed812d0f3e363c966808921de35b21f4c1fd05b203b407783e9074e2c8c242c01d141a46a472c43e9811a083c439820318a50f3e8ac820f1eb621cc07d858115cd0f361da91b0875b478495241fd83fa0b6218ac6b111890b660ce8c5f075a0b640768b6501de0c5410e82231d4e354a1d6c0ed05b203bc590801d082a0c541ec8497043a42d407d8e08862b00bc00e83af010e1cfc825874085b3067462f8c6d01de067407682d9011a112c6288697062a31441ec843f0f62328c7628cae862b138c45e88c51d5a0c5216ccc510ace30c20e8c19d18bd04de1e683cf01ed03be0e88b9701de04dc0fec57d01d90746077813705aa03b2077c19d1726074409b80ed033a0e8c6308205074e126420a8931148a00142e7914f0aba31a41da8a37043a17643f581fd1d1203bc65941d1826e03b40e882d50afa2c2c42a90f9005e2fec2428bfe85ab0e9c00f8a5683a304dc0ce80ed012e20540e88be1160e126420a893122b200bc8a7879f0aba2fa46c788d9043a39d48d241d1840a074434d8b5e83a30e9c24c8931148a1e8400d8ef321fa2d5209bc137033a03b40e8909f18be2e5410289110e761ccc3ef8d8f18ea0eb4161c5ab148107460ce8c5f172a08140e882b58fca353a0e8c20512221cec3ea8c7109c614ba09bc1d1033a03b415a8345026e2c245f691ed17da105401783af1b1e13c43ba808717ea157424d4137856a081409b8e210e661cdc3c782c31e9a3eba161cd8f16ca13c41d7880f2546354a15acbdf1a622d7409b8e21082a0ebc3998d8f1482203c9518d3683a306746388c5f1ff62e520cec1d101da0b0c1d383e907360ad41bc85690ce602340ce909f05aa127c4e084571c5607fc62c8c39064204b48208223191d0b561bc859723210ad61f481d10e420b0c07682b505aa0ddc4bf85c906ee360c1cd897f07ba04642778a2705b2) (q (ReplayFast.packedGroup 6 0x1b439d87391b521db434b909f00721b142618a65076e15d413a81b7043a08dc1558417088a0f54165802506f219cc72388e100c223ac47d82b1212d0b2e1d18e9d0c3d0aae54a8caf1b1a3fb41238ca7037a4a1a153c22304021d043a38e110eda4324175824884eb15d416540c9813e03240468e18833b06440ce80e68193027c7cb80c8833b29441cc8fd5098a1aa47e6824302d6171c94340e787320094339913509fe0f2c1f140c981922e3c0648b930192067404f804b1bf615ec5458275054e0e7426286a907fe0aac6038aed000216fc0738e1285571aa41ce84c513ea127c1dd879f1b1e2e7c7eb8b8a854f03240ce809f009637ec1558c07054e2fe2155c09f019206740258dfb173e2e5c24f90ad000249da153c44f215906765ca80c9813e0a9c0ce80c9189a30fc025831f074e0c12064c2a7013e06741ce82ab05ea03246a242f58af62a2c49d87a11de6015c17a80fb00da080462742f58af62a2c26286a91f9a0ffc07342ab813e012c17a82ab063f13144e98762860b13143b142f5813e0e9c24f91fd077607fc3d0834f0d52199a0cec2a7013e012c17a819d1a3a34148ab8d1085eb0a9c04f804b05ea318c00f8305075242b463c4305a27a359a17ac2a705ea24ec3d08ef318c243f462742f5803e0a9c1d3809f009647f48568c7f058307fc38f84df05810a9e04f8c7718820a9c1ce80c98d520322153c04b00460a9c698856f04223fa47d684df1fba1c8a153cc5f1fba480a13aca5300ad096e861908483d3007c13a40ed9ea6318202fc05f1f59000e24c8415216a000c705409f813e01cc624409f813e0a9c0f4807301da096c620802905ea04b4182809b204205040658827017e2c6a182c12d093e0e6c3399011022e115c28242f5893e0e9c0148587060a026c1dd8dd320420bd43cf4305953600a41cd8673226a29441ee83df09be40946638f8513061e7c0ff8e2b21fe0bd607d87ff182d0b36174815484b7096c0f480ed054e132416683790b350a3e4c1828f0881096e0f4807301da2af455c8cbd1a12096c62842a780e630fc0768073013e07a46208c2b093e04b4153905316350a9e0b084ef188d09be00e8f9084b70ebc24e84151e42096c3d8855f2541096e09684151e4204343d887b71b1e1eb4950875d1fea04a404484790ac6055401990a3060a0c7a0f4c09f00e631340768c4103d209bc153825b188613141d3849f07761e8470882f5074e127c1dd879f1b1e196c60c42f5823238ac0ff839b13ea1a248d68c4a84b70e6c12d8c42854f390c1cd8b4f093e131408c8e2b03fe0a9c5a98f8507021e842098e1125a21192153c39b04b509be0768073013e07a462089310f423a4424c8415187a1a5c1378443051f07fc95e426f9c223a4434b8bad087d07a60768073013e07a461f8c4104de0a3c62083a708d200743d087a30f1a1cbc1a884df234e06f47c9428fa5322d3a137c57d187d07a60768073013e31047818c43187a3c0c34b8a971cc107867bb803906f2009484f82a7071211cc1b7419d987e0784621409f80e603b404f819d18822e3c1d3849f1f320efc3d08ef31cce2c6a0cec5a1187d037e3278372813f01cc076809f0132310406f8bb5094e04b48298b03007205845e9837b1b2505861d383ac813f01cc076809f01be2e3a04fc0ed00e60ebc5e68f99003e313404f84c5187a24440e88ef3193604540b08b4d012e3c420b0cc3d179a074464d8f990fca34341bd8023253a058418b40ef8c1a244204fc073013d037e7cc91fc813f30f404f8207171d027e1a58a9714da2e3a039c19d00e6319c03980ef033a027c06f81e90136463414741e981de4a6406fc0ed033a01cc04f80df03d209bc5dc907d160d09be13782f48703208c8a741e9813e01cc0ce80df01de03b42ce8c6a80631db43ef8d8f0061027e077809f1e060e7c06f80ed00e606741c0814103d20e942ed903119310e966648203041e24921c0c0ef231a027a184d19700c1027e06f80ed00e6067404f83a7093e0efc3d08ef317260bd661782d99376313a04fc19d00e6037c07780ed17ce0b6424f83a7077e1e7c6c787a10e9e3bcc3f582f5174e3f4420c812f043a088c04f8be885eb1c0c03642d9874e127c5c983bf0f3e363c522800118d602142628123116e0b646d08c6885b313143f580390846045483a8a990aea0ed44ed8dff11c2175c724805503050b56811847114810a3e0a081e910b507464b0873321c1037e0e88073851e0b5403980df01da2ca401792a518710b56077929901da03bc03980df051e0b5429180970b3a2e1c87c8d7d0a2e44c400e83511c7218a487c8625236a22fa16ac3a72532316416a8f4b215e2c4216ac2f518150a3e07680ef00e6037c14782d5093e31641cf83a7077e1ea43ae8c39025a40c475a42d5874e30e45ce8f4f18b10a3e781849f173a007c023c653008d073625382d881bf073407780df073e03b48d5828e84530ed428b857504510a3e04d918d0b85073606f80ef1e0601cc07681cd099a0a3c25382e0839b03b4077807301be3c0c01f83a7051e129c09685db05b24a943cf80011b1e243c313821d05aa07948c68141126e248c493870f0e021c2c49f8943039a250216ac5db0f3e0e7c8c68e931d4e03ec184428f9e060e7c1d3849f077e1e7c8c68c1720621ffa079cdf10109) (ReplayFast.packedGroup 6 0x27044e48179034b017494341a186fa032209ec0510db61ac4023813b86f2272a03ccfb91b8236e40d2405380f2014c02840c983ca13f42ad8fb91279014e36d86b118a21a3c19181b100a501e6064805080e324bc74583851d860ee202ec0250275011e023805d1891011e02e8051008e31641918f030db602343588c59118a2234348844b1ad63714791405d808e014478186db011a1ac4462805d0d1e00e42258d2b1562195a023c0471892011c61f8047171e01e40118051023e079418b837b027a439a023c07118ce01c403c8b9d00a2007c25b804682ef088c186413d82f2475a038c07900a201c45f3813d02ee2f5c51f909f17d20bf49174177827a01c403c817706f6427c1468d2882ef01e409e80510646008c1bd8317253a05e40bb84b7135504f60388c4f00f201c45f3813d00a1067625b86550f7239ba09ec68f06460eac25b83bf0f421e9c708876d0f76162c12586f30a563192038c079027a01c41018f99172101c602884b706f625ac4e0889f00e205e418b413d80f2014409e82031f322f6c737929109c619543d3823d1f8104f67358b9107561a3c0fe4079988231cc03c808d00a23c0c064c6db18a21ac490a407998e62e5462f805118a21a3c19182990342088c271829680c331bc5ca81d1183d014e30b891680a30144029808d1c323c0c0468c810d62324402ed28f1189014e06480510766130c0468079041e283c3f58cb306b2487c244405180ba0324030805100a60e642bd8a8b00720ecc89a898920520acc7df40539742012c1d990070756313402990db0446199c51b40539ae244ac6a5405180c2012c0ce805100ba018402580c907662e3c8038053210a1e843c68a971d9230fa029c1e91a0d0146030804b033a032402e8061009601445c983ab173e014c05ac44f0b7d014e1ea854325150146064806100ba15ec54580510766012c029405180720ecc4c484c300a1014e02990db0f423bcc634822315da28dc00081ff00d203ec3b380ec80a7220c00f84c3075602d4111908521e6418c90d87a10f4e07fc26f81231de61f7c7fb85a72152123c37c86f501f61adc6fb8185030616f402987bc816b007c905820118b501860308c4900c201740648b8f189a0ecc01c8989027a0de41b783f5018e442c0128a61016904f60dd83ab189630fc09e801f21e60976831802303ca3c920ddd09f027b30fc08fc14f188d0186064811f00c21c8464883b306f200e472880c7131204f4885910d04f2323a05ac017232e02d46e341ab90123162030c05d023e03240308ba107660de4063910b04ba06ec1d98e51221a00e4723837904f200e41d9898903562ffa030c05d023e0184064425d80720ecc4c48e47027906ee1bc84c3090101860dd83b306f2031c12e827500c2324a13acec1190109761758c5c837706ec12e41ed8a3207b46c6928684bb00e41d9898906f2009412e8061152609d2030c20500c109d61558c7e84bb00e41d9837906de1f7412e41bb85d600e41d989890756081425583bf1c8e28dc09e822318b5047e02e811f173a319c1d58f4a823f017408f8ba1097a31aa08fc0c900ba047c182827503762f8213cc22312ed06ee1d583b3077a1e9c3cf87df1b1e06ec5f487f920461adc13c4275972e10741d9910b076600e418f929117360dec84f827506e10c7e10e822315f22e7a182c05d0192047c25e8c61060a08140308c68860b1f74571825da43e1faa0ddc3b70d8a1e0c2ba902d0bb1047e02e80c9023e3244217928907c2130c0dd411f823e2e8412e8c6a823f032402e831f023d06ee25589d4823f0ecc261811f085204e43ee848f07561adc1de8b9f0f4e1f7c3fc411f885e047c0dd8304863f081412e8f531c2a01b2182c4ab120d0bae101838285970874313406184461c2202ecc4100c2023470c805c836f240c1b7405d98ee018472180c900c23c0c63684c3011a008449580390766262403c81b706f6439c02e90cf0d920ccc2a0871a836f24741658f0307c231440db8d350406083c4b641b798e6307c6388697082e06da03cc08d0042044c7f181391d5e01e41c681f11d4501860308c4080a30dec0b28051219d01860308b9485a71c6438e8cb3055e0b4a030c061019227fc17542f585223e2a175c06101ce0bac628405187ea0fc428a805085d708047e140518a32392434f805085970f6462f406180c23102122c34507b20e1a09ec4c306f2091432f8d8d018e04f2030c06117290aae1cb82ed06b509d68868976848b427c362803909860de494388e10cbe425c1fa8e48836f0f642718d8680c331dc0308c7283570e5c176867280c30324030820518a206ac63a855f04460ec4153808700023884726873b05d611420d5c205098601b439d87d50eda1f7c63a822321921fe42c18248827706ac84c406198e6314406482050fba018439d8fe500d9018612280c918a204ec10287dd0d8a130c53283b70eda018401c8e47036d018606486c5098629941db8d31159e018209dd09f040a03243ee813b02061f94657413ba13e032436284c314ca0edc7f68add1a9e01863c18ae322c604ec011919700c20d942ba85d2848b032421787dd0d8a130c53283b718a223bc10082ab0e4201b439d876d1d7e34d40dbd09f0aea09d40db821d046e363494381bd048a425a155cc51040210bc06487dd11de))) (q (q (ReplayFast.packedGroup 6 0x465c7d640379fc2008c01b811a80e3162c2c484df070a3a641af405f893210542e6404780be01c4023405f80923f5484f80ee808f0124023805f01ce17ca02fc04700ba012403a805e81df01241bc8025008e01d42f985f500c24a1c06280c70c9e14d40f6913506be0e241c5816522163772063c3790072394490487f10ad902961d9901680e301240238071014a3e5c2f940a5872e19cc1ee83790fda00e40308535250e482406283e480e301241cb867307ba0f7c5288039008e01d41da89892049018629f85471ca20e2489a405f814a0de401c88e1076a0fd4063910b01dd015634b84ab00e101260308049011a015409e804680a30eac838808a8093012402a8051171e007c1d5825d24150156024805f00aa2f2c04680211f3e012402f805503322f2a02fc05f1f42012402a8b8e81d30eac27188e680bf0154024805f1e062e3a02fc0510092011c2f9805500be2f4c5ea8bcf01670eac46783bc80ab0154030c049187d015602880610092008c00f804700ba02cc2f9920d00aa15d40ff81f7043a172c2e2921b00721fac1ba81230f0637fa059c04b0ade08447f48d8103450186023804900a2008c0dd804b023e347a02ac01f0756053c68a85be80a33104024c04700a2012489980550bea13140f2802304e9015684f80498046011c0b581790376011c0288f0300c20ed41d580391486017401180750aea1fac02480b3077a1e843cf874f1b1e0a345f1813b1bfe0dd42e28e7100aa40e45d34055898a045483a80e91c9201520bcc047004606ec023805100c205ac0258c67040a15d405990db0f421e7c7798d8f1c4201b400080fb00720ed44c48051008e0174262806100463c0c03a83ab051a021409d812300aa392401a870282d7317c030c05100c207940118047054a0c5c1bd80c502f205ac8e781e30a6a24f202ac18300aa0612030c051008e090c03080230376011c05987eb0aea00e41da804b008e01742628f0307560ef43cf8d8f051a37fc1ba85c503ee07fc13c8b9c851b2b8c3c1836502460b2c16e427987560ef43d0878d1e062e6c2718bd917320d3434484f10635001e20c812f000d09d63f582a5062e0dec062816b239e078c29a870484870144030849a83d30e9c4e941e38072433c90487f11e3901860308023008e07a40dd913303c507f6100820518b107a6025806103c7007c0d5c3ab149606aa059c7eb007201d447080b301de458c6ff40ef80720ed44c48023061101860288061008e008c0dd9133054a0c5c0b5817903ca31448e78201127a137c0778c7280c30144023909f00ba012c6398c511fba1fac78181e3243e2b8c03041e3898a427c08a91ff01dd06ee0da85f2835f1fbc0d741a1859207ea028c051011a00847cf81a0834b1a5c3e98eea8343014404682a500a20666023805f0be504f60f291a71d0e1514912914480a304f40288c6081db0eac498841514821e7a028c13d1726011c028813d01da06846348223034a00e41d9898900ea15bc6ed82110fd601648bd8593033106965388c631bb608444a587eb14fa01648bd8f411839068602883ab01da04f46338205071e31a2076c13d0096319c02883ab01da3bba09ec13d172e069489981a0834b069409e801f18fe31f453f8a7b02cd069684f81a180a204f402381a10be60eac00f8c7f058245a20d0c13d009631f47fd8c7a827b014409e81a1009611b45cf41a180a2011c0d085f300460dec18b82a502f20f841ec8426834304f4028909f07562e745cd83bd09c61e8470891d91721059e102803100d505466c89022827b284402840c9840243ca028c051011a00847cf8c6d18e60324028808d18a2079410186970f860f848d38a0f041e13ec564896e8277175c6ff911e8193011c2f9805100bf02342ba8a0f1d463d6c18881131dca18043078507059d01762fc804b0bed00c639d80310e65014662f8b9500a20174102913318e501769018c6c80a32e547ee87c300a2008c02385f306a6137c02f4051809631cc102804b14da0f6415a8d50808f011c02882ad0766401c02880470096008c36d8ddb1296084489980592036067c0cb81e30da627ba029c4df1f59011e0298c4900a61c84023837900ba0e5c52887ed0ce618ec1ee9259007202941d989891545017602880471c86014c1bc86db019204f402e928d181501760288053008e0de402e86db019204f409d928d1ad504f61bc81a4827712dc1d583bf0f423bcc87e8c5880bb31cc029c0471c86011c029839702760174344804700a6009402886db100a1c5c795839706f2294489a8673048613cc1ee89ef0c9a3d9c812861b0cfa42741d986d70d820a44290920880bb011c029839700ba04ee52891350ce62564163405d80a2011c02980250db6201438b8f2b072e0de452891350ce613cc1ee813b0d5a115430486130cf619d405b863702ce409485291850a420ecc288920880a7011c01280510db6014c0d0805d00f204f43469091118504f602886db062a017602980510db604f4834804703420174346909106f206ea02ec13d00a6014436d9069008e014436d86b113c605e401c8379250e01740a8413d9882014e02380510db6014c0d0813d0d1a1a3c0f483790db641bc69541e98db606840f441a59b7a06920a8c6db098e05441d9847d06dd07a61bc868f0d1a34ac25b86550377) (ReplayFast.packedGroup 6 0x127c5cc41a7830a2ec47b18c04819f07a406781a7030a2a2478041a7830a2f0c83e8c04819f033c0c2819d893e32120bac49f1c81033e067818518b1033e0c28175022a3b9c5ce80cf07861e843cf8ef31b1e3b2c17382f3190a32240ce8301139e324409180bb098a0ce40c14175a2d62ff400d8a8d22a5033e1e187a11de6399c5ce405f80be2c6c067805f187d030606083c282e704340838c1682e310bc0b840d1817e30aa067c05f019e121c0ba40cf80be033c068417189661e5a068c98102e9033e02f83ab02ea10bc2c381a70376033c1bb8d8312fe137c27584f907aa05c41d980d103fe312c3888c4881a3370c715817302b603441f18343084a122a0b8c1711942297468e4171988a12640b8828f193d05c6838865a819f0eac2f981c107660ef43d08e91019e328469084ab064d033e10783bd0f423844748839b1b8638ac0b8817301f630f462486970abe405c8d6858509be360c4af8553019e0b4c83441c1838217cc64e820f013e346c68e84171b8638ac2588173070107062f9846b041e027c71580fb203e30620ddc05f02ea083c83341a7902241dc0ba41998756126420a890b1b1e1eb4043847502f308747394175971e0eac1de87a91d2a3dbc76540bd813e417445b40ab8056376c2818211108e068a050cd8f0179017e05080ab00be05d477e8b2a82eb017c0998175075605e40878b29040e24a20bccc95162505d664a8b5a8267012c595405f826600a41cd842f00be3d8408d900c82d72cfc3fd8b3080bf04cc02f8ea909562c741d483bf0f4238447488b191c0a2ca202fc029085e3e544a4811b037600a44a480fb0752140c02f8b24817b04b405e81e2829f00541ba4133826606140ba413382d62c140a78b11160a0e64099417582ea2ca20b5cafd02d605d60cc8b1c82d72ca40b5842f122a2c9422083d5101905ae1d98dca829f2bfc2558f3b1b521e94386413387522bfc255870d082e041c78387a1162a3a442f684430d1204c62b79236817b16cc31340a1815604c4050902f017903063e78584817b161c05080bd1ec2157c2bd802f00520e6c1d485b10b0e082c80680fb018212cc82787a10f4e1e7c3d187a91d2238443ef8d8f0e5e1d747028edb010e3e74094821d044a02fc6cc8a67008a0c7414f81bd04ca1ca42f887850db60bea060c02907364034217811b041616c48699085043a1e842bc81f703ea38441c8857701c6447c29080c11b0625fc1a1836c818300a41cd900d085e046c10581f501c6005c0fb83930af20d9c0608355087600ea060c39b12be2d4426f835724421a5c54e40bda05e3d84017802907360ea42d8842f041640340c2811b1872413c952879f1b1e021c10e8a8f190a07d401d8ea305720ecc0718ba50792447c1aa88da814302f4060842f014205e2060c0950382053c2af857b005e16c42179085211a1e8410e8e11005608247998579071a05d4060869717210306017908d043a3ccc2bb838d0056161446284df17363cbc1b0898d1bae230429288c8817b05ac0d3802f003623fc2af83a9095644b44e78e59211a454c3d087a70f3e02ec06080bd044a089c70887df1b1e3b6c042812301f608740de855f029200ac79784df0b0a4944349843518ba432c19c92010306130c37e8c5514ce04ca0d3cb910d2e00bc2af9085211a1e8410e8e110b0a46b426f81ff00563ccc79781a7071a076c13e863f062505ae0b581c1973a0616106856f0056140c6ed8ab704a23cba0b5c16b075244b43cf8d8f1f02203a0b5c18518b1053e1bb842f0956227c2f7889882670d1c1a4832f0ef2207c35e85fc826302ac0a7816b192a2a445cf81491dce322c00d802f0756436c86981330f3e036416f8499082a363c0e081c9017a192404281310ec9030e62e80c318a9075e0eb81e68267006c01783ab21b6434c3d0879f05be39647798d8f038223dc0428303014e04ca0f3c3b506ee28ec0f341d78bce0edc1bb86430a2e28ec1fa83f10ae6174c6fc86cb03ae3c642aa41e78bce0ddc0f385a883cb081c21c416b829e325461d9269173d053e7b0814f02d630ec0258c3882d705ac01780291c5a1e7c3d187a91b1e1cbc3ae88d9043a323c10c8e3318b603ec05f8d99008a0c7419281bd04ca17b4649416b80963164086802f1c5a1e7c3d187a91b1e1cbc3ae88d9043a085405f8d99008a0c7419281bd04ca17a4648414f829e434c10e8ea71875053e0a78efd18b5053e2598e2d0f423a447088e0481572c7c0a7816b0156079484a8c6683cb0794017855f01220ea42178027042a36fc1c68f331efe0874308860111b20f9c16787411b1e137c708879f0b0a3e14218843710250796089820b21120e3491881f680ff08641d0807e815730bc2c3816b029e02ac82d8c1c815707942d881ed19ae373c7f083a1004e2a7c6ed856f1296095c1278f8301c610ac7438cd5002e0d8c2a880aa83db07941d4904f0f3e363c01788d9043a376c63341e5a1a60794617821d075212cc82787a11d2238445388c4f1402137c01dc20b004e07d474780e3002e00ec0e791a683cb3aac86941e3882a4a820ddc3a10ade4a020ccc55f1c95061608781799c2a3b2a0b5cb93029e2c7c1d48f53255a3b2a0a7cc9518d1013602e84cb009904f68d782230fae1dbc77040ef8db6179404f40359296008c1648035087a)) (q (ReplayFast.packedGroup 6 0x341cd903701f6022a051c55f1f0a260c3d087a91c221d7416685848117157c0148b1d1bc212e4842922b024a03043d482e9234500365a38a0b167e305c1d4855f077a00343d08b431c220ecc91082ed0d1e41e425f8b4880170ecc1cd9281105600a480b857701460be488f860507e22e9426d82cf09220db2004cc95000a00240054051938e454a005c185165100262c3800500be2c8c004809515fa002c1d58b2516320ef409689c7140d002e501820903b500262c38009165606ec0058b25005624ec3d08e1104123a3c211811520ea280c0e78b1d1e5e081c6d8400b964a003458b40098b0e06ec5868b1313fa0e5c92c8009022a108c83a8b05093e3e143d08e1100563cac1048e8f039e067c79785510286489426f8ff124421a2417482f308ce2342004c1bb161a2bfc0978419162627f41cb849f0016453c26f800900a20c4c10e80d8801b04bc20c849f075624ec8a7911b0f3d002e1d589fb13ee2c3c57f8b13161a127c09784190abe24ec8a787a10f4e1e7c006800900160d1c708874f0e4a363c3d6808b01ba488423c8477044e089433785b507de135201dc49f16e1001664a80cf00be001401d4111824a3ff480a403b98c23c346178027042a43fc1d58e8d0f3e1cd460e40058b0e001408880290736067479582151b7e43fc01d877b019a0a2412f827d200500ee1d5803b184d0676014839b201a00a4734839b1e5608546df8c391e6e0334406850304be117486a819c8223061463e403b8972499480a4005805200140f4803b0222072410a90ff03d90726014821521fe00bc95290850f3e363c80a8c22822300a47348c3b005239a410a90ff182e42143cf8d8f0cb630d201dc00503d23d845a583b90f3e363c619803b2056359a01dccf51f0a1e7c6c7902b18f100160148587022200140e4821521fe00ec0f6c3ab1d1a1e7c39a8c28807700a473483b3083a085487f803a839310740148e69042a43fc61d83b3007704fc842879f1b1e0ea4017908d1c7a087409183b3057242fc1f886d4800b11ac2c38f61186631fc0f680d30752157c84287a70fbe3b6c3d1872f0f3e363c3d08e11073640dc017908d1f3a04a45408c7b14f6087411280bf1ed200ec15c8045000a137c1e281c90eea106c2c241eda10a1e7c6c782f1184104461d98377147604441bb81ed0292360c27c83b312fe032c1f183f113420db429b85351392167c46a41ed82fa07b2121c97f0736045c8c381ad207a3dd42298015122507b67b08c32819f325406740a3802a028c4c482f883832e6432d8b8a82970e5c0e941318d5217b409840cf819e052c5c99269185d052e0678c690296017c0678c6103822e4a0f3cf811cc507060e083a91bb6087487b880e838342143d08ef31d961e7c6c7801b075200bc72c81bd1cc6021410e812307521cf40ff8f330aee069c0098eff0e05069e797913f033d052e2c3805f019e31a4630814b0bd60e744ff81a700ad052e5c9852318ce0ea400d90f3210a081c3cf87a315862b0490e40d987ba0ae2067c05f019e052c06c8587038227fc93482090376025455781da83770824795817d083a0e5c1d98ebd0982396c17681db029e11840ad90a7037507060a580d9038206146b741c1805e0eac0c2908524d21e7c6748d8f1cc6021410e81c083b73cac92c802b083a0e5c1d98ebd03da053a0a5c0d90b0e052c92c81db012a079c34d81ff040e3cac92c802b083a0e5c1d98ebd03da2b2c0a7c41d072e0ecc1768aa307e2053c12641ed93a2429c0cf814304c5079e1d9802f075615ec00d908521e63964846879f03fe06f410e8d8f04c6099c04285f102461bfc74241db9e5610741d984c11cb615ec0c1414b81b231fc0ed801b210a43cc0a582071995076e01783ab210a42343cf821d1b1e02140e0c12303770ecc79990bf0726397c15c83f11c52124c261901a8307130420e839707660bb480b8aa308c2117c1f886ad091625948858159138a0ff206cc0d90756161c5cb8b9f083a00bc1d9855f210a42343d0879f043a38446c780850246397c15c82ed217e0fc480e907882fb0ecc1bb8a3b02230ddc1cb83b305da405c1ad854f0026093478c40d981b203d61d99007173903660c28bfc819f017c067811101ea07a406c8c550036496a06cc1e901b200bc952801b0e7a081c61640d983d203640f4801b0e7a081c62d40d9a4b205f42bd85f1005e006c39e80d9211a07fc10381bd043a222462e92470d7206ea0bec4c506724362088c0f5032a060c5cc8b9f005e07a40be8ba1094a0efc3cf8d8f010a070492c8ba10af617c4187811083831ae425288211e1e26f20ddc5f1032505f62bd81e906ee17c4088831d1742129435c819302fa4702088c3bd0f4e1eec088849517421ae45c88b9b0d1e1bba0cacb99005e4a945c6418383d22e6419c84c524b2044601783bd0f3e363c04281230f461eac39787a70fbe196c088818301760b7c0228005173e157c2bf830b08e211bc2db8b9b0a52103a088c115171503d60f48b97005e006c1de873d1cb20b7c84687a10f3e052c10381a905463bcc6c78c55158a2b1c76583010cb614f43a9811081bf194406f40cd842e140c06680f50f9206520d3c6a9026106762d6915113123f22081c79f1b1e309c32d8c84819f033c0f481a70036061462c819d22a6040c61341a7834e) (ReplayFast.packedGroup 6 0x37340988b2501421e7a083c12305dd03d600980dd01a2001407a8b0b020e012c0208b74820f2c2c5a08b7714d6096a07ac01301a2001407a8b3f0fce2c1207ac0f5021a3afc57e40f59602007c07a407f81a2004c06e810700fe05cc4be818920c245b40b586970cb901fe03f811c83132d0459a8b7103764ada08ec173023a060604a8141106a37c419f8b428263418449891dd0775041e068801301ba001408381a112fa06240b9818107e604c43468e7f02d61e843d387a91d221eec3ae84471e76492460b418982e61bec0c4417382e62d5c5a080ff166905ce0b98db5167d06260c48b5716822cd45bb81250972028c26f84e3234e077c5b9418983120d141d491e302d6305c34b83d92089068606e8107002601fe10583a100fe3eac12b890883132cec3fd8b4683032d5c5a08b3516f20c94172413196921fec59e4107802603740688005020e04c45858251160904c600f804116ea316459c8b45082e12cc83f818107522e1c37d8b84820f2e8c57e804b0351004e0098131022a108c08380dd01a20014786818918aa097458283a700963f341068b5b18ba030c44486b90bd60efc5ac87a10f4e0d3c3dd86890ddd062600280d101ba004c0988587020e062479a8afc83130454211804b1f9a08342b781a10da2376c02b825504ae2c9457e8b2b0312482c12d82e711262cb2098c01301ba3c3409842198bd611fc35480568263041c06e80d1000a04c40708aff161a10641a28c950afe2c4a098c00501a20374009810704322c4457f839d04a604c458a425380962c4c58683a7094a0ee43cf87ad2179086610c82091e6a0e742b78f13128e16b2083c01301ba3c3400280dd020e03440708afc820f03440838b288433455457e410793fe004e0688b1d04a6037406880131d8e2c8c0838b171c622c92009c0dd04a6024410c8113027239b40098f588433034410c800501ba2c8c59482650756099c25883b90f423a4479d8b1684cf2cac37d8b2c820f041c58b4265868a478c58b425384320374068800504a609860c4913c84bb13745824253961603845ba42519e6a206c57f421981ba425400280d10096062410c913d1615086648a81a883971ffc5bf41bb8ffe2dc20d4c25b1655067600f86a904c1037658d80d1800a037406883ab003a312448783bd0f3e363c01781bb0c4a26e471e908d03520a8c18181ca821f01748d240d1821e094406e8005033a094c068801d009608641a58c4d01d616fc1ea8a0d09be0e7408c858d04ba1664241825f9c6a3c4c0b4c16920e5097608c825e84a7094406e8005021e012c0ce821904ba03460ce80dd000a0074068825311e10976354801d0232131412e425f842645ca129c49f1889094606e804b033a08640878005069609441338265189a094c2fb852304bd099e5e8907d17690996354801d04c30ef4519920a84a3012c10c834b04a2313412985f70a462e3c12fc3bd0f461cbc3cf8d8f003a09b49058a6321650976759846284a3012c10c801d1d661aa4262846301f6012c10c801d171e311424f9152833b27fc087c19d021d089636285e50ba508661d483a71a39050e8ae90ac821f037462140f5821e0ada06ec14301ea0374002801d044a3da410c8fdb004e43fc60b924d186908960029283000a037407a820b04ba08941288c3b07560074487822512ba30da12ec1bb0416094661c8225873e0464844414381ba27fc00280dd01ea050c78680dd083a0e7c00286cd003a3da461d414383763c3492589b881b3130420e83b71cb6036207ac00501ea089479a804b03d2050a112c225005e0eac1de879f1b1e236410e8faa849f0e740984225800a0894113c3ab003a495c5ce4225800a08944ae8b9e844b06ec5ce40f581ba001407a81ed93fe3cd20e4cf69178503d60e480f501b9079e0258b9e83b700747b48bc4839300140e48041192a2e7a0e4c0050377157c1d490850f4e1f7c76d879f1b1e0074487802f0c4a26e4007908d1c7a029c1518227044a365a06ec00501ba065e1d5848481bb001406e804b1e6a065c0ced2730009065e06e804b000a00745fe83ab121e25745fd40dd800a037479a83ab02872cbc0f340dd81ba001400e828281bb001406e90850f3e363c0f38f3481bb00141458b9680133cac1da83970aea3a24210841f1dee3d0c7a34005800a002458d40d9873e421c2b883b5023247ac2608e1d0f6a270c1f88ae2801300240028c3e819f3cac8d38e87029e09f4142853880bf084416d4009800a017c00480cd87363a4c10792b480bf001402f802f07562e3c00d873d0a5a4232045c3970f12190c1bb80110ca20d6c542842c80bf017c0048005012e022c066801b24b20eac05585f31a3e1cf404f81ff0db619540cb88c2819b49640558bd481170eac2bd92590be6027c045801b1f321cf2045c6db1e562f4c3308f2280bf00141d58009012e2e3c00d83bd05be1e843cf80bb1de6363c7658e3d01f6048c89c80d0801b16c429183770c86145c41584fd09da0fc444e889b09a6142c3e287bf09d21874310862b0c36228443d86cb1c9e3ee2004c00500be310a002c009000a2c7a004c0091dfa00242c3805f000a2c8c6ea839b1e5608547ab9037001a2ca43bd80cd101a0a24325864d141617b4130845d08ae09f425c86e8801b2cac6ea8029042a43fc79582cf09be)))) (q (q (q (ReplayFast.packedGroup 6 0x6c0d54013949a012c87c8c68801f03d405c80db005a043c06e801304760eac007807b010a2e0c2f98b5b16fe138c03982031a91043e1da839f0aea3a241078fb50675037606e83b5002608ec04280f501de00b406d839f1d1208a420f810f0a9a15148d3410f8a2e0ed449690d707ed03d601680db073e2a1c06e40db802602e41d5800f077a1e847798a6f15f9034625b80a2817302140078b28805b003c07a8a21144601ec5bb80db01a20eac1de87a1004e3a9c3c6821d046e4a448468b73005a00041e683510172137c8f440ff876e089207ac0dd08f6034206ec07b001e2caa06dc085001e2dd4068800f00f6021423d8b8481a3004c06883ab001e098414a8b0a81a3003c0428b1114222dd2044c8cf0785003e03d808501a2003c06d819701120654044801d226238e401783ab0392423431289b9077a09043d3879f0f76363c71e812303b61e0c7b4840708122f1c379868f176d036e0cb80d1011244c49098e38801f065c00740c99d9a3ed2007c0c901a20214007807b011208ec5cf83b507560ef43cf8d8f044e145c07783ab1c7a048c01788d9043a15d42ee8771230a0702064c07b01a2022407a84870191029e00a8dff014d032603d80d1005e0eac042800f077a1e7c6c788d9011203d41da80c91c7a048c10e89b90176007445d823b0696025c1d185751d12036c601857d17f5036e1da851701de17742638633030d029e47083cd06fd003e06891311c720f5400e8351117600bc1d5823b00f60d2c06d8a4b211a1384007862513720ef410f822103861e7c6c78e3d0246029c07f84c123d6025c5cf8783021e0374323827f0a1503fe06880db0756007452591311c72065c90940f5803a065c14140db81a244c471c801d06a218a41ea88bb075608ec03d80850696032426091eb012e036c31289b9077a06fc3cf850d1b1e38f409180dd0f06043a06ec517080e22d206dc08918210326042829a81471a3c191858904921bc42ae817881430e7c744407b8026088c03d80c901460d14842857f245a1e9c3cf86470fbe363c06187f9204611c4512407b802608ec05080db013603741cf80f5022e01ea07ac0130446036c06480a3210a48b43cf86471b1e030c8118a09024a281206dc0130142036c06ec01304460324051922d0c8e030c2368a1e81b747ac1ea80b5875202d2064c08501462ca2061c22325220ea41a2908515da15fc91687a7000200cc3ef90630b7e1fe427284e11f620f1c7a840c192ae04940a840a1802643e457e83a9003e02145258b28810b012c05080851655028605080c1002608ec56c40c18142030408c83a907420d2c2b782131fbe120c71a801901863acc0b440c383f63dfc78986848183004c042846d164502860508085026502860428afd00260304136801f075208ec042857b15160d1484290f3033a028483185bf0f421e9c0ff89ff0186284c26f86290fbe0d3c02e91470d561a8c6ed85230c3608741e2807e807b15bc01e81fb1fce377a060c085210a1e847798afd122a42a2050c01f01910216050808501a208ec00e80c122620d4426f839d0ade084c06d81631e25036e2b78eb88183012c06081e90142021400e83bd0b7e1e841ea878d02320e742b782130906097c7f940c193fe0212050c0a30142079a042c0a10096028c04283ab090a2ffa051d0f901a1028606880899dea0eac86d86250f3e08f49084085803a012c0a1407f80fe15943bb85bb0b7219c4269879a80ff191432385bc807712ac01d401381ba01fc0428013073e0f02009c089002501468218dac802701fc04284230026037406880050142028c0608c55094e2d6c1d48b05003e0142060c00501a20374009807f010a108c05080a30182025407a8b11161a0584253812d0bb62c3c3cf87a91b1e1d74313821d0412077c131831d01b6055207ac00501a2028406e801300fe021421180a31e6a0306211891b01ea2c3458a812d01b6030207ac0f516fe0cc45c440f58212096a051cb011686007c0208b45168e0ea459f891b1692129435c8238814301fc00980dd01a2001405080d100fe037400289ff0239028605080a301b7042457e40a39d1a1e8477990a915f902860f68b00810b01fc00980dd01a2001404280a10096028c06d8b3f18aa31640b0895d16b1036e58b839f163203fc1d58125076a08bc2ba820b1d1207e420982bd0ea2036a051c0a100fe4b4c04240a181a2004c0508b1d01462c5a060ce7d1d76403a051cb1901fe3a346718b248143001406880dd002601fc0428b17163a0ecc0608b191656049407f8b290972028c26f84e30141030620e8900810b0214044cc9501b9021600280d101ba004c03f80c11e6a025457f8b0116262c441d58125210a1e843cf878d1b1e02140008401161e42143cf8d8f0412077c044821d0af242fc8498262818327fc06080f5167d030610681e9028202540608aff16022c3407f8419024e129c0c0875710b221440aa845b05d2217a060d16f21521ccc098816b1676030459b416ba1521ccc12d81ca8263305c3ff8b42823b07cc58240f596622c141fc8c548183129c1d4801f22de454a03fc0d11646037464a80d1165601fc00280d101ba004c07a8b19163a0ea4259904f16521e8434b855f018210cc26f80a190062c9a03fc0d101ba004c03f80f516320e842b792810af6) (ReplayFast.packedGroup 6 0x154033800f000a08ec04b80130af6291400c806b00f60e5c6f1827103a615d4744805d0e2e108404f88b708b202c46e886d880f7004c0078005001a015410283bf0f423bcc2ca406b801e00140098055148a000400b800d009e01ac03b807b1416002203dc00d254a2c9203bd279002d01ae02a800d1646003c0028013040a00348978b18802f0eac02a800f000a08ec03d8013040a15ec00b855f01b60e5c06884b7013e17cc1bb89330446137c1ae801900d6393439d86230eda1f7c03b40d180f61254007800500aa034400940db801e00140098205001a00ec1d9822301b601b440384ab054e2d5a06dc00f000a088c00987331de6363c52090230826041a00bc01700f6125400680130af628ac5148f09093e12ac5bf8b7703060e5c20e83df0d4d005e03d8495001e001402a8013002e011401680d181a203ec03e40d1872e157c10281ad0d12432472680858f9a000493e407d80aa003c0028eef002501ee007800500aa004c102800d07861e843cf8ef31b1e01ac0008da1165501de00780050026081412391f70a4e01da03ac7a70f3e1f7c03d405580aa003457e80f500e901ee6c782c280eb01d41da810280eb003401d800d0756003c002823b002615ec1df87a70f3e1f7c6c7807516e22ddc16a89a480eb0034009800f000a034462a80ed16b5015602a800d15f9015602a839b001e001411d9275041e3a4c2c78dc320ce056c19d80da80ab003c002823b13010116006849f09722d0a016c00d095612e45a04017a46a0036007800500260f4c006807d005900360078005023a43ec03e800f000a0eac1de879f1b1e00348698f55043a2e7c1da85751f1e144c004400d823a003c00281c70026015403e83ab077a1e8c397804501761e7c6c787a70e4a1db411d8097001a15ec0ba8075017a17cc02e83b50aea434c45d875f043a00640918e7121d2092c18e818702fe1bf42ee850906d614c420487fd112e21944538369112a1e1c00b407580fa01540ba811d001e00140e383ab077a1e8c3978045017608ec04b800d00f6132409389a7112a00ac1da8575028a04ec42c8e2503de22e4158888b029a2efc5de802f1162100c1b5819880ab003c002811d21f601541d9807d001e001411d8097023a0034042857501e204c403a805d0d8a130c006800f000a08ec44a89a70756434c1de821d0f3e17746c781b30ebe048c2e04131826248c457c413180fa003c002823b012e00346e088c300fa19545d040f1876601f400780050476025c0e3800d10d2218402e86c509860eac86983bd043a1e7c2ee8d8f06ca12343af4085801e001403e8951171901560078005023a43ec03e800f000a08ec04b80130af600342f9811d113e071c43480551e5616bc46183ab024e0ef426087a3116e1cbc205804480ab003c002807d0476025c009857b001a17cc08e81c710d2211c43b82a1134e0ecc02a81ff01e208fc0fb8579111a0e342bb82b105f227441f88abe80ab003c002801300fa02141d583bd0f4e1db411d80970af600342f9886910e6092c0c5887d21da004c5ff8bdd05c60152093c07d001e00141d583bd0f3e363c4a88f5517890476042807d001a2e6a08cc1d300b901f6017851d00f9040e007800504760caa04ec203020501f608e809d002615ec006800f000a08ec2f9807d21a6026c10e81191c11047607a809c80fb009c11d820f00fa21cc1c682031fd221a40e38d24813b049c0078005013a0eac1de879f1b1e3d5463f409d823a003c0028013095644b43d08e911c22076462d400d801a04c40a1809d02ab0ddc216913682a3080c4b94133804e083c099400d8262027400780050476025c0a183b306ee28ec44f80750019050e098800f000a021486d879f1b1e3d545cf41338116005a098c487205e049e017800f000a2bb4634411d801e001425583ce820723f40868e8a81eb003c00280dd84760332068c013001e00141df87a11d2238440ec40b987360edc1078e891fd60cea04ec00f000a004c042802f013a15ec11d8aed211a2fa410e83b50a2e03bc2ba90cc813b00bc1d983ab15da0ef48468be90f421e9c10e85171c221db43dd85751d0203fc0ff8bd701a22faa042c013001e0f4c00240318062254a01ed0ef010d004e01e8013165100f601e804b0026003c002823b010a4964055403d8096004c0078005047600f404284f5015500f60258013001e001411d803d013a0e6441580aa813b003c002804b160e2d8c5af8b61044624c451b820116a900f6025800f000a08ec04e80ab013a0ecc025800f000a08ec108894b1bb600f4188910d237902765268085801e2c7a03dc00f000a08ec04e84c91696219a009ca8b001e001411d801300f602141cd820f019a3a4c8338dc30136163c0ad833b01b602e408183c281b70ecc05291db09163af41f882f8817312ac70b408ba1fe487a042c00f18ce01ee009800f000a08ec0258213004e01666ed8059035d004e009807b1739004e007800500f6004c2a4407b8026003c002823b009602ac0078b93001e0014025802f21f62bb46a3402d801e2e4a009c00f000a08ec04b801318ce00bc545802d00f630140428c11076a145c2ba808b0c862ff41f58198810b00bc6d08d8f0f3e24c492c8bfc80f700b462c8377151605f45fe84ab079e304428b857501fe1ac44518c12805b)) (q (ReplayFast.packedGroup 6 0x1406180d1018e00841d9816507d60c5c05d84b30189034606880a1001e001401c83b3213e0dec1b883ab0a120ef43d387df060e31fa068c0c30162028400780b30972310c06383b3000a05941f58021062e02ec062c0df1c59030e05880a1001e02cc00280390766427c1bd816506e20fac28480c3018a031c01084ab076603a400240c7800a003c0588047018d0316002804701a233aa061c005008e32fc0b88d9d07560f6401090c10f460c5c3d58c1a8167030c00280470956036c05980390766427c1bd83710a12004c1d588fd077e1e9c3ef83071a5102ce009800500720ecc84f837b07560dc466c83bf0a1202ca061c005008e004c6818e5700720ecc84f837b06e234f42848f8501674534183400f816203d40508089001e02cc06284b31c5a1e847488e111e8a315a059c0c5188d003e05080b101ea02240078c4318f6138c25c8e1b000239ec948400f81ea02840588089000a011c00983a3001e2f3c5238a4917f60f0c06183ab0f3e2ffc4878d8f1fd600048288baa8113040c0828089000a011c0598aad155644f406180010a3a33e2082c005008e02cc5e04103811200140238bbd19ce2a9c55480c3252243bc6754089800a011c65f81710112330a07ac0a1016203c406d80b7816e12ac1e187a11d2238447a280ec81e3004c0028047185d02c602a80b0818b48f47014055800a023c01c8f0500aa001202dcf0500b605bc72e405b87160a0411d876100b603140b7816d02b2098c475848b243e27ca030c005011e36fc1c48215206a0774010823b0ec200e44c48f05050205bc0b6815900c23d74131831911d503b60098c4e816f004c63040b1809e02dc05080b1172e003c0028023076603a60b2831707560fac05d90de81bf1e8c3d583d9081902de00290ab0163013c050921301d22e6a057c00500d700e403540a1883a02bc1db80a1016e013c06f80af01da001484f83ab077a1e7c6c781290f4e1db43d0878d1c222e6c05884e3252215842b1858b069a2e3c51a8a3117221a541eb81c50442087c3b940ed809e02bc002909f03fe2e6c957929081bf02a45c640b7992a02be05780df016d039e0098c6881bf0014052c20f004243fc1d98039073e10740528eed02663af41ba90a70a4207d41488ee481b7004c61f40d1844648b205bc0af015200140638b9f015e0ea42af804f210a1e9c3ef8edb171e088c94880b6818f026415240b797a6293c06140b1973636b42d28b8e815f001474b8b9f015200141d5804f004610bc23580af00aa0c5a057c3450abe00140ee802300260ef43d087a70f3e38443c687df1b1e3b6c5c68b9b09c61c7c8fd922114622e441a6800103fe1a2c34a905107ae069c2bf879909a21e72056c03904761d84049802303ba47249028f5c8153004c002807d809201ee01c8077812601ae02a8f0480c33c2c912906a80ab077401190d104124392027cb930027001402a8047009e004c25a805f876a394428d803906f22384012839b1b0625fc1a183cb1b4e377488481b880ab3254009404589563cc201dc397226a4a1c2798044805b024c6ca4019800a011c0164013807600640028fd50026140c2b7805e808b0de401280450ba202bc1428521018d01160309208807700640028047009e004c1cb802506f200e45288673226a037c1ef83dd058e20147a185f3013200ec04f86db0682198426680b70d821b5c17a920880770e5c1d990a5036e0e543418242805b027c36d83288033001400983970ce644d416380930089005e3a190d0802701ac03d8055005a001400b8067002602640c84013802e019c01680550026026401d401780fa01dc01680550026005c002837919e22f0c6628cfd0b2e00641e1817700e501f603b8013005a12cc02a803b0132006419a809e802700140168055002501ee016801718f901de7cb800480ab00b402a406b81ce0012030cf8b050a202a016c00506f200e406f8025008e366c19680931c8a3ce41498291018e3e2c4e886151fb1005e01681e9002e15ec02a80e5077e1e847488e110076026400c809f00c21b6c68b8d11197e132c35c812d126e11344f240618af6006404f800506f225fc1ea806113f2347201dc03b000901862bd800506f2360c00c84df24a2027a02ac005008b01141bc80391ff20824026c1dd004a067c056827a808b0de40478d83058e25fa016c02d041200141bc803907660dbc1fa8e51009e00340ee8ff9008a135c27e8a5b0a41011601281a2805b004c00240178af6001411d8017008a08ec016801703d215ec00283791b06006426f809f0db604d426583bf0f42384491086891cee02a2016c017047615ec002802d008b026401dc1e10be6013436d809e805b005c0f4823b0af600141bc8d8312fe137c1ea8019013e1b6c09a84cb005a0b84675402d95061a3483d81ff0f4238ac7489294803300141bc897f1b0600e42f980610a6a394c6ee9208802f001411d8013809e003404c8005004a0de41d98039204e0dba007c4ab09722ef2006c37900720ecc1b783f11ca2037c1cd8d8312fe135c31d90170c3500160078005001a2c7a002c3ab002e003c002823b002615ec1da8019005a00ec1cb8045096e09c408c809e808b01dc01dc02d0032005c02a800d007601f425584b716f21f74082402d8032005c1da80451bc600b200cc017076a) (ReplayFast.packedGroup 6 0x157c70380851b5900d63f5894b058a00d20abc2872269053601e800f25320012000c0010f85051e00081b0828b00048b0414380021d6206ac00101a904ee0008af6826b000450b413380022b7a098c00118a104a60008bf2824f000453a412380022c2208fc00118e104760008aea8233000456d410f80022daa086c0011ab1041e0008c72820b000468741038002340207ac0011a1103ce0008d5081e300046a740ed80023552074c00117dd039e0008b6681cb00045ae40df80022b3206dc00115a103460008d348193000469840c7800234ca062c00118bd030e0008ad28177000453b40b7800231ba05ac00118e902ce0008c768163000453c40af800229ca054c0011a1502860008ca6813b000460f408b800232b2044c001196102060008b3280ef00045b440758002355a034c00116c901860008b6e80b300045a640558002286a029c00117bd01460008bcc809f00e4010839f226a0de401d84f3031e36144e8808b241101260008f03164101160008b20807b0004636401380023102007c001186100160008b948007195435c88ca8003013c0228005007a08ec023800f00020eac001804b002622a48b48cd8807b00f402780459d1a1e8400780010006012c7798f5f215100f6001804b00020014027803d008e331a01ec0450006003c00f8001075600f2022c0010006012c61d8003042e00140ee800f003e00e41d580932392436c83187a109be051c1a7400f809208ec001800f0089013e00180010096039a024c0010006012c00280452032312a022c0030002079a007c21b008900060078001008b0014011800300960162007c2110005000600080450006003c0248051075642147c0804e80a3052400982fe809f1e843cf8ef31b1e20040344049808a000c0098ddb043a27fc90d812d18c5003e0078001a10a1e7c6c783ab000600146ed90d1043a137c04380010e3d01160228049003e02a403383ab009e014439e88a91b390146054804f000a01140338099054a012400f83ab00061c7c39e84df03fe15bc16d404f800600140ee80450092007c01180530e3d012600980a9185d0116027804501e2001402383d9016a30aa022c04f000a008c1d580030026077480c804501262ee486083d90f421e34029834c808b000c6e7804f075600148998051008a2f0401c83d921823c1402487a301762f1c3d59000808b000c6e780052266085c0ee842f008201149098f850f421e8c3c687ab069a2e6c5d084df2002435405d8f0480a3000c0029133042e07746e7804f085e004c5dc8be500824a2c3868beb0f4600e43d58da31e09013e002804f008e01446198005008e026402a8005008e000c7f08117182e03ec1d58955186901564ff800280a3001402780470006373c5c6404f8006001480c80af01262e32024c0050006085c0ee85ed0eaa09aa020c5ed20bd00f602590ad18fd003e002800f0005005e0328048801f40640274003875601040078017000607f48f9400f808201540078c5900a20eac0078017000648cc63e84b9227a043471b80b500021d2401e8c8e80a3003c62c839f0006003c25c8e8d0f521d7415d918b184d01060078005000608ec0238c388007003c62480171e6a000c0288e2d0f521d743d187ab0f421e340078c59021a12cc002803900820eac0ee80170026015404782151e0a0f8405d923310c621c40ab8411069a139c8224051801e31f4020c005001e3a5c5ce4003802e014479a8051001e015461c8ec7000a402c1cf903501f6005c007923300c201046138003190901560078b9c80a3003c0028047198901060078005007e387a00bc00f0026319a007c00f0756005c14a801700ea12e400783ab00260efc3d08ef305b1005e0078067000a005c0238099054a047c06d8017801e010402880172252003c00b87a11de626ec0764017802e014664a80e6802f001400b80050072003c10380770026332200cc6c703a9003e00c800f09de001200cc0050032011c04c800f054a001200cc04f00320284002917f05ad00660588b8c801f020400780190166015402881610bb61e7c6c7812d0c4e087404480b7039a02747538d6c816f344c04ecfa703c502260028055008e01440108c47039a02740878d2e8103003c00c80b300a201540408089000a01540238cc300a20084666809d8406083c08790ff0be6155a040c08909c6001402383a70042243c1de80010f421e7c708878d1b1e0d3407983d50192467c040405180aa02dc0288d19013a00140238d1900423154101820f021e43fc2f984f680a301541d59291043a315462282031f4e014205bc005008e33041e88cee813b358c04e8c548167001400c800f016e08ec0238099173202cc5e0812d094e073460687eb05a2216c42c840504e62f6a059c0050476011c05940b7800a006400780b7008e2f445da816117a502de058800f17322e6c00c80b382c22e32058c005012602ba050c00f1731006600780a1009e006405b8075847603c200cc005004208ec1d580b100ea00642f9839f041e3a9c2ba90ff1f9d01d6002823b008e004c49d8075021e3362058c0050476011c00980b119a502860078013000a013c0508055008e03946828cbb0756340c1df87a11d223c8461e40a18142036a058c019021e17ca050ce9700090276259809c801f02c4050800f0166))) (q (q (ReplayFast.packedGroup 6 0xec400180230476181c0c280350c5e0874799839100363fbc85f872d1de649140338095019604c409d806f104a04cc08680e305720bb41264035830a00ac005803b001600d4015403b9dbe03ca01ac0bf01ba04c2018c045004700ec018800b004608ec3b0802b0762490413480c31f02252c15e80d7006a0282011c0230a46002c0328ee70189008e86884df0016000c011803b019203540cd403b84120774001804d250d008e8688209004605640ee819f04761d84005802b00060ec42d8803b008209a41278fab1296406c154821d00a2014c4ff80ea80a7164412b877e80a3252c15e811d006a035c0444041801615ec052403b83ba000c2d8803a8063434426f800b00560144018804080a31cec3ea80cf1fe10106067806c80630424098401793a214ec30a835e801700c4015800b002e3adc0624017806200ac0058005007e021401e400b806200ac002839b04ee16c400b842f042a40dc07d8fff008202c400580b680830ec405f84af0082027200bc39b000640dc00b81170079005e1cd9037002e046a020c101022100c60028045011e01aa015c003001d005e773804e800700ac018801704da000c2bd804700ad00ae03e8016800700c400b80670056000c02d83b11bb60874020880f0e821e347a680c48083010424b841500ce10bc0a38051003e42da028c07b01c901066ed822d045608ec2c380e70232024c6c68f14802f005c0208027006216c40da4041802e011c001802b027e014200bc017005e000c01883b1212a00ac0298f4d1f661e2a00bc003085e00c402d801706960f6403f80e90246085c24b809303ba44cc020814300f2131c1f089d680ff08ec80c816a802f00c400b802b00a5005e11d901902d1000e0a4814d0006005c018809104da15ec02bc04500fe004a00bc03d0062016c00b823b0b0e376c127825700ad005e0188149029a019c00180af0476161c02d821900560dfc2d8894b049e3e3445286b90165000e0578047012605240a680670b6200ac04880170062085c0ee804100f2016c01c8f0500ca3e04066817b04c61afc00180b2819b011c049821703ba01042d880cd09421ae432a89e90d7e25ea066c0470126085c0ee8041016502be02d80b6812305240a6807d80ce01f2018c1490062019c0a680af01a20244066810f23760412066c14900ce053402d80d3092e0f641a2814e812300c4068814900ce053405783d900b602447638f79028a03ec09880cd021a043c24b801d2169034e05491bb01cd034605781490062019c0a6805b008e04c481a8ec701f6051408380cd8762157c34b8244815f05240188067029a016c06680af018e0344081841502c21f348d78130815f033405781490062019c0a6805b01a604c40b385b10446039c0878415092e157c8d780db0f9a17cc3d78f1700e5036e2af81a507aa0ddc4bf40d380620e6c066814900ce0534217805b0b6202a424b882b0be6027c36d86b9098e064a066c0c51ec200c2057c0311c860312018c1490056033411d8047006202bc09f814c8063034402980db01be00c407240cd80fa004c0698345029200ac02d80cd1e6a03a40a68129082a3d342af92270f150336066812281a70d140a4805b01a603a40a68129092e0f640a7c55f1332038634b813081a73cd4023405b81a605240708067029a016c070814f212a004a0b5d09500b1034e0a780e101a649fc04e40d381a62044062416981ca3e5402c414f829e05a40a480e100ce053402dd1bb00b505a608380e102d23b1c009416982920384033814d029e0ec41a2855f00b63d343c58775082e02720a7c14f026203840a48067029a016c0b3cf550e8238448d7810680b7016c022414f802603847b080c480ff007c1a2822307623d5426c87410e8e1e343ef835100fe3b22070c00501c2088c02d83b10262080412c8044815f007c05740e18056016c03e8005029e0f64764878b1b1e03841d88ddb043a203c02240e180fa001402d8f3501c2016203ec02b0189016e03e808d0042011c6df8ec7042a3de40ee83890072016a006c92b001903be02580ee80f3008c03c4007875e001a02fc92b00bd01ce11d807282c70d143a5415f82be235a0b0c3b11481053e06280131e6a0ec46ed821d008a203c01e8a2d0e81005e291801680fb00ac03e413f80a646ec09141159f32399a055c6311b720c4a015c0050056045452680470b6202aa08ac02d01c3006c05dc013015f041c05780bb02cd03761038336805b011c022402b830a08ec2c38005005a00ac0838045003623fc098402b820e037401e855f005a00ac05b8045016208240989083040e07446c4809d09be3a3c08a9075039e3cba06ec5b1007a3cac20e84c10766396c0c140cf840e04c203fc3d707b601fa066c10f01c20392052cf35018901be103806e811702fc0224083825a022a027c083009e009c1cf81490c8202161cf9037022e0ec40628045013a02fc00e81608107047c098839f2016004c19082230b6202147f080fb022e027404184a3014a02da042c04f073e402c0098131018a0214083404f809e0374303804f019a013c1cf903701f605242d8816307660e7c81b81171e560b3c84184f3027e053c17689d1019e25fa0b1c0451ffe02da027c1490b62013a042c20301090586092872a82b700bc2ea8f5482b30abc2a5819e810b) (ReplayFast.packedGroup 5 0x388400f8a6d066e1cec20387d50eda1eec1da8517026200ac07f80288057006c0098e210e761eec3b687d5040a03bc014c0a30165003e0078025805a0022011c0ef0ee1003e05280048013003c006804b0006002405a400b8476017401288c31156081432a8409066e01da004c023001608ec0628107001200a4969803d095e017c065809b011620bc267808b095e032c11d809b105e20c438380e1106500a6083800b016e00a401e8567026100a601180c5001200a4005823b00be032c04d808b204200aa004c023018a002c11d8099000a002493c803d09523b7c02240098016041c0028205016e002401e81532209002609380b100460024062402b806205044134025847601740a188c28047009401180451d6e09bc01e92d3016d0096012800b007a041c01584e31c061e4c3ea91d9026100ae84f811e804b008c005839f0aea421c09880b7094604b4953815d0139008e0058023008a001408382050a01008e84f800b000a007e0838ffb023d005e30381d6801b000c05a400b8026000c64a80b4800700ac005803d001a000c00b886d009d00360018067003e002c01e4003806a003400280c1013a00d40058005001a005c001856f007a04ec1ce90a90e66363c94092cd016d007e0028ecf002d002e0118003001600341ec834b085e0f8400f80170b6200da011c00d0016000c1a5842f07c20f64002810b024202644214017820e00d400680170046013c29181310abe088c1d8832104063b84820876b0ed204b40958e111b1e1ebc2c4922f1fe2368470087f909c200cc33587c70a1d008e01e803f0069007e04d80cb011620b200bc005001a002c00f80ba801b03140118017006a003411180170016000c04d80cb0116370c41481f1141d008e0128f970045009600580030b6200d401285f300e61b6c25d833c804b008c73b80168047005c011800b0006026c065808b01ce374c251812d105e057c41340178046002c00185b10132005c0c88044802f00d400580030132008c2d88045004a00ec0ab8397002d00ee2f980730db612ec26688b6804b000c005809900460114012837d0076078200bc02506f20ecc72880171e7100ee01c83b3204e0592018c1250105008e0058003007630ac01880030762088c8dd8023029900ee018800b02b6004a018c0310076031201fc13d026100ee01f800b0006026c76c8004806b002c00940318006003c00d800b076202fc7f7862f0e5a08741118ef3022a376c082402391520962005c031001600ac05f83b10c5e08746ed8f3500363fbc3968ef30046319c7338207189d008e01580bf0016006c1d8872b024a0274005802b017e)) (q (ReplayFast.packedGroup 4 0x4bc70184e302c61e2c3c885610ac6363c3a687ad1b5211dc23c806313f23cec1f682bf0d261f640034011800a002402383b500722624046821503ba08cc056400f80120014089800b076a00440738069014e003c24b85171d260e2c1c680f71dfa007c077802300c2131c2ee868d03e204c4358815080230ed408980471fc60234495802100720e2c1c68989050241d41188011098e44ec14e851f0bae08d42ee8771026d00462f48f4900321762007c0e501ce01a403b83d91c061e446d4843f0261002e0028049001100160838005001e002c0168017001249e401285170022005401e801312a61ce46d4802b013900562ba80fe80231e24008801506ee04e421487dd01f204c47cc8115028e0af439d87390faa1e046d480310d2e01c2018c0f505ee03b200bc02d001e08ec00b402d80523254002811f0ad6004a015c4ad0165002e005810680533254012401f808e016200dcc950025002e0078155192a001400580090152006c2b58c828037011c592400b992a004c64a801b00ba027c2508009001e011c04b83af076a001410280bd116e0e5c0228259043a03f4055866d0892002a00dc00f192a001400d8009008e0ed4009801f0ad6052c078401f829601a200dc497082a0794098400f818a041c0078005192a15d400d8013040a) (ReplayFast.packedGroup 3 0x6804b020e001400180b9018a00a400d802f00120014001812701b200f4098869704060f84013801d00023d343ca8731008606f42ba820f1dae067c8d3896f0cf618f43594003800a000c1cd8009000e044c2ba820f1dae0d647934007800a4044001c0c50016001c00280031dfa03bc00e8001007a02dc059868d0319001e00180050016325400383af005e3a9c10e80870e821e340628daf1e9a03c2005c00525320022003c0c700ea21540544003800601140028e430011000e0028003008a0024023808d03d5000e007800b0006004407280e700aa04d4034808100ee0f641d78415092e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27572 : (runProg 6 (evenMask 217) (s27572,get4 s27572 0) p27572).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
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
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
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
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4015 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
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
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [9] [24, 58] 0 1 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [58] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6033 := (m.poolC false [5, 9] [24] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [58] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 12] [58] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [24] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [58] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 29] [58] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 29] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6211 := (m.poolC false [9, 45] [58] 0 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6219 := (m.poolC false [9, 51] [58] 0 0 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 53] [58] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6327 := (m.poolC false [15, 45] [58] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [58] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 45] [58] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 54] [58] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6695 := (m.poolC false [51, 54] [58] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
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
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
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
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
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
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h7 h8 h10 h18 h36 h38 h44 h56 h71 h74 h82 h85 h94 h99 h104 h108
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u81 := (R u85 (R u82 (R u65 Z862 65) 82) 85)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u35 := (R u99 Z1765 99)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u7 (R u1 Z207 1) 7) 37)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u97 := (R u101 (R u99 (R u65 Z1698 65) 99) 101)
  have good : Claims4 f s27572 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3875,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1109,(R (R Z5962 u10 10) u74 74),Z1109,Z1109⟩,⟨(R u44 Z2230 44),Z7026,(R u44 Z2230 44),(R u44 Z2230 44)⟩,(R u121 Z2931 121)⟩,⟨⟨(R Z298 u69 69),(R Z4838 u8 8),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u91 Z1378 91),(R (R Z6212 u10 10) u74 74),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2417,(R (R Z7282 u10 10) u74 74),Z2417,Z2417⟩,(R u121 Z3144 121)⟩,⟨⟨Z675,Z5136,Z675,Z675⟩,⟨(R u27 Z1566 27),Z6716,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u82 Z2585 82),(R Z7644 u104 104),(R u82 Z2585 82),(R u82 Z2585 82)⟩,Z3300⟩,⟨⟨Z825,(R Z5594 u56 56),Z825,Z825⟩,⟨(R u37 Z1879 37),Z6878,(R u37 Z1879 37),(R u37 Z1879 37)⟩,Z2762,Z3603⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4563 u36 36),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1156 7),Z6006,(R u7 Z1156 7),(R u7 Z1156 7)⟩,⟨(R u101 Z2310 101),(R (R Z7182 u10 10) u74 74),(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u57 Z2948 57)⟩,⟨⟨(R u65 Z443 65),(R (R Z4865 u8 8) u36 36),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u27 Z1401 27),(R Z6317 u104 104),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u44 Z2441 44),Z7341,(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3187⟩,⟨⟨(R (R Z723 u74 74) u94 94),Z5201,(R (R Z723 u74 74) u94 94),(R (R Z723 u74 74) u94 94)⟩,⟨Z1620,(R (R (R Z6756 u10 10) u74 74) u104 104),Z1620,Z1620⟩,⟨Z2642,Z7685,Z2642,Z2642⟩,Z3321⟩,⟨⟨(R u82 (R Z931 u81 81) 82),Z5696,(R u82 (R Z931 u81 81) 82),(R u82 (R Z931 u81 81) 82)⟩,⟨(R u101 Z1941 101),(R (R Z6916 u10 10) u74 74),(R u101 Z1941 101),(R u101 Z1941 101)⟩,Z2798,Z3690⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R Z4757 u8 8),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1206,Z6062,Z1206,Z1206⟩,⟨(R Z2351 u38 38),(R (R (R Z7230 u10 10) u74 74) u104 104),(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z2998⟩,⟨⟨(R u44 Z585 44),(R Z4896 u8 8),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1470,(R Z6493 u94 94),Z1470,Z1470⟩,⟨Z2465,Z7429,Z2465,Z2465⟩,Z3234⟩,⟨⟨(R Z772 u71 71),(R Z5308 u56 56),(R Z772 u71 71),(R Z772 u71 71)⟩,⟨(R Z1656 u94 94),Z6787,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2682,Z7760,Z2682,Z2682⟩,Z3384⟩,⟨⟨Z999,(R (R Z5770 u36 36) u56 56),Z999,Z999⟩,⟨(R (R (R Z2036 u8 8) u36 36) u56 56),Z6942,(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R (R Z2036 u8 8) u36 36) u56 56)⟩,Z2834,Z3776⟩⟩,⟨⟨⟨Z191,(R (R Z4789 u8 8) u36 36),Z191,Z191⟩,⟨Z1247,(R (R Z6186 u10 10) u74 74),Z1247,Z1247⟩,⟨Z2377,(R (R Z7251 u10 10) u74 74),Z2377,Z2377⟩,(R Z3099 u108 108)⟩,⟨⟨Z647,Z5033,Z647,Z647⟩,⟨Z1511,(R Z6622 u104 104),Z1511,Z1511⟩,⟨Z2547,(R Z7466 u104 104),Z2547,Z2547⟩,Z3268⟩,⟨⟨Z808,Z5452,Z808,Z808⟩,⟨(R Z1763 u97 97),Z6843,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u37 Z2706 37),(R Z7817 u104 104),(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3515⟩,⟨⟨(R u82 Z1029 82),(R Z5847 u56 56),(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R (R Z2165 u74 74) u108 108),Z6995,(R (R Z2165 u74 74) u108 108),(R (R Z2165 u74 74) u108 108)⟩,Z2887,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3882,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u85 (R u82 Z1122 82) 85),Z5969,(R u85 (R u82 Z1122 82) 85),(R u85 (R u82 Z1122 82) 85)⟩,⟨(R u44 Z2239 44),Z7030,(R u44 Z2239 44),(R u44 Z2239 44)⟩,(R u121 Z2935 121)⟩,⟨⟨(R (R u7 (R Z324 u5 5) 7) u8 8),(R Z4847 u8 8),(R (R u7 (R Z324 u5 5) 7) u8 8),(R (R u7 (R Z324 u5 5) 7) u8 8)⟩,⟨(R u91 Z1382 91),(R (R Z6221 u10 10) u74 74),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2429,(R (R Z7287 u10 10) u74 74),Z2429,Z2429⟩,Z3158⟩,⟨⟨Z685,Z5175,Z685,Z685⟩,⟨(R u91 Z1580 91),(R Z6723 u104 104),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2594,(R Z7661 u104 104),Z2594,Z2594⟩,Z3305⟩,⟨⟨Z829,Z5606,Z829,Z829⟩,⟨(R u101 Z1889 101),Z6883,(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R (R Z2777 u38 38) u56 56),Z3620⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4737 u8 8),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1170 u21 21),Z6022,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u101 Z2317 101),(R (R Z7186 u10 10) u74 74),(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u57 Z2954 57)⟩,⟨⟨(R u91 Z541 91),(R Z4869 u8 8),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1421 91),Z6327,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2445,Z7357,Z2445,Z2445⟩,Z3198⟩,⟨⟨(R u7 Z729 7),Z5241,(R u7 Z729 7),(R u7 Z729 7)⟩,⟨Z1626,(R (R Z6761 u10 10) u74 74),Z1626,Z1626⟩,⟨Z2656,(R Z7695 u94 94),Z2656,Z2656⟩,Z3341⟩,⟨⟨(R u27 Z941 27),(R (R Z5713 u36 36) u56 56),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1961 37),(R Z6924 u104 104),(R u37 Z1961 37),(R u37 Z1961 37)⟩,Z2802,Z3696⟩⟩,⟨⟨⟨Z172,(R (R Z4764 u8 8) u56 56),Z172,Z172⟩,⟨(R (R Z1225 u8 8) u56 56),Z6079,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨Z2356,(R (R Z7235 u10 10) u74 74),Z2356,Z2356⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R Z612 u74 74),(R Z4901 u8 8),(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u85 Z1493 85),(R Z6527 u94 94),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R (R Z2483 u104 104) u108 108),(R Z7434 u94 94),(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,Z3247⟩,⟨⟨Z777,Z5354,Z777,Z777⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6792,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2687,Z7765,Z2687,Z2687⟩,Z3390⟩,⟨⟨Z1009,(R (R Z5783 u36 36) u56 56),Z1009,Z1009⟩,⟨(R u121 Z2093 121),(R Z6971 u94 94),(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z2841,Z3789⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R (R Z4795 u8 8) u56 56),(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1252,(R (R (R Z6190 u10 10) u74 74) u94 94),Z1252,Z1252⟩,⟨Z2381,(R (R Z7255 u10 10) u74 74),Z2381,Z2381⟩,(R Z3103 u108 108)⟩,⟨⟨Z656,Z5070,Z656,Z656⟩,⟨Z1515,(R Z6627 u104 104),Z1515,Z1515⟩,⟨(R Z2565 u18 18),Z7476,(R Z2565 u18 18),(R Z2565 u18 18)⟩,Z3276⟩,⟨⟨Z812,(R Z5466 u36 36),Z812,Z812⟩,⟨(R u99 Z1801 99),(R Z6859 u104 104),(R u99 Z1801 99),(R u99 Z1801 99)⟩,⟨(R u101 Z2729 101),Z7836,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3545⟩,⟨⟨Z1033,Z5851,Z1033,Z1033⟩,⟨(R (R Z2169 u74 74) u108 108),Z6999,(R (R Z2169 u74 74) u108 108),(R (R Z2169 u74 74) u108 108)⟩,Z2894,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3891,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u85 (R u82 Z1128 82) 85),(R Z5987 u94 94),(R u85 (R u82 Z1128 82) 85),(R u85 (R u82 Z1128 82) 85)⟩,⟨(R u44 (R Z2249 u36 36) 44),Z7034,(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,(R u121 Z2940 121)⟩,⟨⟨Z393,(R Z4857 u8 8),Z393,Z393⟩,⟨(R u91 Z1387 91),(R (R Z6225 u10 10) u74 74),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2433,(R (R Z7291 u10 10) u74 74),Z2433,Z2433⟩,Z3174⟩,⟨⟨(R Z694 u10 10),Z5181,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u91 Z1590 91),Z6728,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2619 u35 35),Z7673,(R Z2619 u35 35),(R Z2619 u35 35)⟩,Z3310⟩,⟨⟨(R u82 Z923 82),Z5636,(R u82 Z923 82),(R u82 Z923 82)⟩,⟨(R u101 Z1896 101),(R (R (R Z6906 u10 10) u74 74) u94 94),(R u101 Z1896 101),(R u101 Z1896 101)⟩,Z2790,Z3637⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4747 u8 8) u56 56),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1181,(R (R Z6033 u10 10) u74 74),Z1181,Z1181⟩,⟨Z2332,(R (R (R Z7194 u10 10) u74 74) u104 104),Z2332,Z2332⟩,(R u121 Z2975 121)⟩,⟨⟨(R u91 Z550 91),(R Z4876 u8 8),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1425 91),Z6342,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2449,(R Z7376 u104 104),Z2449,Z2449⟩,(R Z3208 u94 94)⟩,⟨⟨(R u7 Z744 7),(R Z5270 u36 36),(R u7 Z744 7),(R u7 Z744 7)⟩,⟨Z1640,(R Z6768 u94 94),Z1640,Z1640⟩,⟨(R (R Z2672 u36 36) u56 56),(R Z7742 u104 104),(R (R Z2672 u36 36) u56 56),(R (R Z2672 u36 36) u56 56)⟩,Z3359⟩,⟨⟨(R u91 Z970 91),Z5737,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u37 (R u7 Z1974 7) 37),Z6929,(R u37 (R u7 Z1974 7) 37),(R u37 (R u7 Z1974 7) 37)⟩,Z2806,Z3742⟩⟩,⟨⟨⟨Z182,(R Z4769 u8 8),Z182,Z182⟩,⟨Z1234,Z6094,Z1234,Z1234⟩,⟨Z2365,(R (R (R (R Z7240 u10 10) u74 74) u94 94) u104 104),Z2365,Z2365⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R (R Z617 u74 74) u108 108),Z4910,(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨Z1503,(R Z6539 u104 104),Z1503,Z1503⟩,⟨Z2488,Z7447,Z2488,Z2488⟩,Z3258⟩,⟨⟨Z789,(R Z5408 u56 56),Z789,Z789⟩,⟨(R (R Z1735 u36 36) u38 38),Z6824,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2694,(R Z7805 u104 104),Z2694,Z2694⟩,Z3446⟩,⟨⟨(R u82 Z1018 82),Z5790,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨(R u121 Z2109 121),Z6977,(R u121 Z2109 121),(R u121 Z2109 121)⟩,Z2852,Z3813⟩⟩,⟨⟨⟨Z285,(R Z4804 u8 8),Z285,Z285⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z6196 u10 10) u74 74),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2398,(R (R (R Z7268 u10 10) u74 74) u104 104),Z2398,Z2398⟩,(R u57 Z3117 57)⟩,⟨⟨(R Z665 u69 69),Z5091,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1519,Z6676,Z1519,Z1519⟩,⟨(R u82 Z2574 82),Z7480,(R u82 Z2574 82),(R u82 Z2574 82)⟩,(R Z3288 u56 56)⟩,⟨⟨Z817,(R Z5490 u56 56),Z817,Z817⟩,⟨(R u99 (R Z1814 u97 97) 99),Z6869,(R u99 (R Z1814 u97 97) 99),(R u99 (R Z1814 u97 97) 99)⟩,⟨(R u101 Z2738 101),Z7842,(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3572⟩,⟨⟨(R u85 Z1070 85),(R Z5870 u56 56),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u99 Z2207 99),(R Z7012 u104 104),(R u99 Z2207 99),(R u99 Z2207 99)⟩,(R Z2906 u104 104),Z3860⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4355 u56 56),Z35,Z35⟩,⟨Z1137,(R Z5998 u104 104),Z1137,Z1137⟩,⟨(R u37 Z2291 37),(R (R Z7176 u10 10) u74 74),(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u121 Z2944 121)⟩,⟨⟨(R (R Z403 u71 71) u104 104),(R (R Z4861 u8 8) u36 36),(R (R Z403 u71 71) u104 104),(R (R Z403 u71 71) u104 104)⟩,⟨(R u91 Z1391 91),Z6286,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2437,Z7333,Z2437,Z2437⟩,Z3180⟩,⟨⟨Z712,Z5190,Z712,Z712⟩,⟨(R u91 Z1597 91),(R (R Z6749 u10 10) u74 74),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u99 Z2630 99),Z7678,(R u99 Z2630 99),(R u99 Z2630 99)⟩,Z3314⟩,⟨⟨(R u82 Z927 82),Z5674,(R u82 Z927 82),(R u82 Z927 82)⟩,⟨(R u101 Z1937 101),(R (R Z6912 u10 10) u74 74),(R u101 Z1937 101),(R u101 Z1937 101)⟩,Z2794,Z3663⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),(R Z4753 u8 8),(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨(R Z1199 u71 71),Z6042,(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨Z2342,(R (R Z7199 u10 10) u74 74),Z2342,Z2342⟩,(R u121 Z2979 121)⟩,⟨⟨(R u91 Z558 91),(R Z4886 u8 8),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1429 91),(R Z6461 u104 104),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u44 Z2453 44),Z7393,(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3219⟩,⟨⟨Z754,Z5297,Z754,Z754⟩,⟨Z1652,Z6776,Z1652,Z1652⟩,⟨Z2676,Z7754,Z2676,Z2676⟩,Z3376⟩,⟨⟨(R u91 Z982 91),(R Z5754 u36 36),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),Z6936,(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,(R Z2829 u56 56),Z3750⟩⟩,⟨⟨⟨Z187,(R Z4777 u8 8),Z187,Z187⟩,⟨Z1240,(R (R Z6172 u10 10) u74 74),Z1240,Z1240⟩,⟨Z2369,(R (R (R Z7245 u10 10) u74 74) u94 94),Z2369,Z2369⟩,Z3074⟩,⟨⟨(R Z640 u5 5),Z5022,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1507,(R Z6610 u104 104),Z1507,Z1507⟩,⟨(R u121 Z2519 121),Z7451,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3263⟩,⟨⟨Z804,Z5432,Z804,Z804⟩,⟨(R Z1759 u97 97),(R Z6835 u94 94),(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨Z2698,(R Z7809 u104 104),Z2698,Z2698⟩,Z3470⟩,⟨⟨Z1025,(R Z5819 u56 56),Z1025,Z1025⟩,⟨(R u44 Z2128 44),(R Z6986 u94 94),(R u44 Z2128 44),(R u44 Z2128 44)⟩,Z2856,Z3818⟩⟩,⟨⟨⟨(R Z294 u69 69),(R Z4827 u8 8),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R (R Z6204 u10 10) u74 74) u104 104),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2406,(R (R Z7278 u10 10) u74 74),Z2406,Z2406⟩,(R u121 Z3137 121)⟩,⟨⟨(R Z670 u69 69),Z5121,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u27 Z1554 27),Z6702,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2581,Z7484,Z2581,Z2581⟩,Z3294⟩,⟨⟨Z821,(R Z5568 u56 56),Z821,Z821⟩,⟨(R u99 Z1848 99),Z6873,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u101 (R u85 Z2746 85) 101),Z7847,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩,Z3579⟩,⟨⟨(R u85 (R Z1092 u69 69) 85),Z5954,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u44 Z2224 44),Z7022,(R u44 Z2224 44),(R u44 Z2224 44)⟩,(R Z2911 u104 104),Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3876,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1110,(R (R Z5964 u10 10) u74 74),Z1110,Z1110⟩,⟨(R u44 Z2233 44),Z7027,(R u44 Z2233 44),(R u44 Z2233 44)⟩,(R u121 Z2932 121)⟩,⟨⟨(R (R u7 (R Z321 u5 5) 7) u8 8),(R Z4840 u8 8),(R (R u7 (R Z321 u5 5) 7) u8 8),(R (R u7 (R Z321 u5 5) 7) u8 8)⟩,⟨(R u91 Z1379 91),(R (R Z6214 u10 10) u74 74),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2418,(R (R Z7283 u10 10) u74 74),Z2418,Z2418⟩,(R u121 Z3149 121)⟩,⟨⟨Z679,Z5140,Z679,Z679⟩,⟨(R u27 Z1570 27),Z6719,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u82 Z2586 82),Z7646,(R u82 Z2586 82),(R u82 Z2586 82)⟩,Z3302⟩,⟨⟨Z826,Z5596,Z826,Z826⟩,⟨(R u37 Z1880 37),Z6879,(R u37 Z1880 37),(R u37 Z1880 37)⟩,Z2771,Z3613⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R Z4659 u56 56),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u7 Z1158 7),Z6008,(R u7 Z1158 7),(R u7 Z1158 7)⟩,⟨(R u101 Z2311 101),(R (R Z7183 u10 10) u74 74),(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u57 Z2951 57)⟩,⟨⟨(R u65 Z450 65),(R (R Z4866 u8 8) u36 36),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u27 Z1402 27),(R Z6319 u104 104),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u44 Z2442 44),(R Z7343 u94 94),(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3192⟩,⟨⟨Z724,(R Z5204 u56 56),Z724,Z724⟩,⟨Z1621,(R (R Z6758 u10 10) u74 74),Z1621,Z1621⟩,⟨Z2647,(R Z7691 u94 94),Z2647,Z2647⟩,Z3322⟩,⟨⟨(R u82 (R Z932 u81 81) 82),(R Z5703 u56 56),(R u82 (R Z932 u81 81) 82),(R u82 (R Z932 u81 81) 82)⟩,⟨(R Z1957 u104 104),Z6917,(R Z1957 u104 104),(R Z1957 u104 104)⟩,Z2799,Z3691⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R Z4759 u8 8),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1212,Z6064,Z1212,Z1212⟩,⟨(R Z2353 u38 38),(R (R Z7232 u10 10) u74 74),(R Z2353 u38 38),(R Z2353 u38 38)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R Z586 u10 10),(R (R Z4898 u8 8) u56 56),(R Z586 u10 10),(R Z586 u10 10)⟩,⟨(R Z1472 u21 21),(R Z6495 u94 94),(R Z1472 u21 21),(R Z1472 u21 21)⟩,⟨Z2471,Z7430,Z2471,Z2471⟩,Z3239⟩,⟨⟨(R Z774 u71 71),(R Z5309 u56 56),(R Z774 u71 71),(R Z774 u71 71)⟩,⟨(R Z1658 u94 94),Z6788,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2684,Z7761,Z2684,Z2684⟩,Z3385⟩,⟨⟨Z1006,(R Z5773 u36 36),Z1006,Z1006⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),Z6943,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,Z2837,Z3780⟩⟩,⟨⟨⟨Z192,(R Z4790 u8 8),Z192,Z192⟩,⟨Z1248,(R (R Z6187 u10 10) u74 74),Z1248,Z1248⟩,⟨Z2378,(R (R Z7252 u10 10) u74 74),Z2378,Z2378⟩,Z3100⟩,⟨⟨Z650,(R Z5038 u56 56),Z650,Z650⟩,⟨Z1512,(R Z6624 u104 104),Z1512,Z1512⟩,⟨Z2553,(R Z7467 u104 104),Z2553,Z2553⟩,Z3270⟩,⟨⟨Z809,Z5457,Z809,Z809⟩,⟨(R u99 Z1798 99),Z6846,(R u99 Z1798 99),(R u99 Z1798 99)⟩,⟨(R u37 Z2708 37),Z7833,(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3536⟩,⟨⟨(R u82 Z1030 82),(R Z5848 u56 56),(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨(R (R Z2166 u74 74) u108 108),Z6996,(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,Z2889,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3883,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u85 Z1124 85),Z5972,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u44 Z2242 44),Z7031,(R u44 Z2242 44),(R u44 Z2242 44)⟩,(R u121 Z2936 121)⟩,⟨⟨(R u7 (R Z326 u5 5) 7),(R Z4852 u8 8),(R u7 (R Z326 u5 5) 7),(R u7 (R Z326 u5 5) 7)⟩,⟨(R u91 Z1383 91),(R (R Z6222 u10 10) u74 74),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2430,(R (R Z7288 u10 10) u74 74),Z2430,Z2430⟩,Z3167⟩,⟨⟨Z686,Z5176,Z686,Z686⟩,⟨(R u91 Z1584 91),Z6725,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2615 u35 35),(R Z7662 u104 104),(R Z2615 u35 35),(R Z2615 u35 35)⟩,Z3306⟩,⟨⟨(R u82 Z920 82),(R Z5608 u36 36),(R u82 Z920 82),(R u82 Z920 82)⟩,⟨(R u101 Z1891 101),(R (R Z6901 u10 10) u74 74),(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R (R Z2779 u38 38) u56 56),Z3632⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R (R Z4741 u8 8) u36 36),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u85 Z1175 85),Z6024,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u101 Z2320 101),(R (R Z7190 u10 10) u74 74),(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u57 Z2955 57)⟩,⟨⟨(R u91 Z544 91),(R (R Z4872 u8 8) u56 56),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1422 91),Z6333,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u44 Z2446 44),(R Z7371 u104 104),(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3201⟩,⟨⟨(R u7 Z732 7),(R Z5243 u56 56),(R u7 Z732 7),(R u7 Z732 7)⟩,⟨Z1628,(R (R Z6762 u10 10) u74 74),Z1628,Z1628⟩,⟨Z2662,(R Z7719 u94 94),Z2662,Z2662⟩,Z3351⟩,⟨⟨(R u27 Z945 27),(R Z5734 u56 56),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 (R u7 Z1962 7) 37),Z6926,(R u37 (R u7 Z1962 7) 37),(R u37 (R u7 Z1962 7) 37)⟩,Z2803,Z3727⟩⟩,⟨⟨⟨Z175,(R Z4765 u8 8),Z175,Z175⟩,⟨(R (R Z1227 u8 8) u56 56),Z6082,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨Z2358,(R (R Z7236 u10 10) u74 74),Z2358,Z2358⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R (R Z613 u74 74) u108 108),(R Z4902 u8 8),(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨(R Z1496 u94 94),(R Z6528 u94 94),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2485 u104 104),(R Z7438 u94 94),(R Z2485 u104 104),(R Z2485 u104 104)⟩,Z3251⟩,⟨⟨Z778,(R Z5359 u56 56),Z778,Z778⟩,⟨Z1712,Z6819,Z1712,Z1712⟩,⟨Z2688,Z7768,Z2688,Z2688⟩,Z3432⟩,⟨⟨(R Z1011 u18 18),(R (R Z5784 u36 36) u56 56),(R Z1011 u18 18),(R Z1011 u18 18)⟩,⟨(R u121 Z2100 121),Z6972,(R u121 Z2100 121),(R u121 Z2100 121)⟩,Z2842,Z3799⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),(R Z4800 u8 8),(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨Z1253,(R (R (R Z6191 u10 10) u74 74) u94 94),Z1253,Z1253⟩,⟨Z2382,(R (R Z7256 u10 10) u74 74),Z2382,Z2382⟩,(R u57 Z3106 57)⟩,⟨⟨Z657,(R Z5084 u56 56),Z657,Z657⟩,⟨Z1516,(R Z6628 u104 104),Z1516,Z1516⟩,⟨Z2570,Z7477,Z2570,Z2570⟩,Z3277⟩,⟨⟨Z814,(R (R Z5469 u36 36) u56 56),Z814,Z814⟩,⟨(R u99 Z1811 99),(R Z6860 u104 104),(R u99 Z1811 99),(R u99 Z1811 99)⟩,⟨(R u101 Z2732 101),Z7837,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3546⟩,⟨⟨Z1034,Z5852,Z1034,Z1034⟩,⟨Z2170,Z7000,Z2170,Z2170⟩,Z2898,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4015 u8 8),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u85 Z1131 85),(R Z5988 u94 94),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨Z2276,Z7035,Z2276,Z2276⟩,(R u121 Z2941 121)⟩,⟨⟨Z396,(R Z4858 u8 8),Z396,Z396⟩,⟨(R u91 Z1388 91),(R (R Z6226 u10 10) u74 74),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2434,(R (R Z7292 u10 10) u74 74),Z2434,Z2434⟩,Z3175⟩,⟨⟨Z699,(R Z5183 u56 56),Z699,Z699⟩,⟨(R u91 Z1591 91),Z6729,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2621,Z7674,Z2621,Z2621⟩,Z3311⟩,⟨⟨(R u82 Z924 82),(R Z5648 u56 56),(R u82 Z924 82),(R u82 Z924 82)⟩,⟨(R u101 Z1901 101),(R (R Z6907 u10 10) u74 74),(R u101 Z1901 101),(R u101 Z1901 101)⟩,Z2791,Z3639⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4749 u8 8),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1183,(R (R Z6034 u10 10) u74 74),Z1183,Z1183⟩,⟨Z2335,(R (R Z7196 u10 10) u74 74),Z2335,Z2335⟩,(R u121 Z2976 121)⟩,⟨⟨(R u91 Z554 91),(R (R Z4879 u8 8) u56 56),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1426 91),Z6345,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2450,Z7383,Z2450,Z2450⟩,(R Z3209 u94 94)⟩,⟨⟨Z747,Z5282,Z747,Z747⟩,⟨Z1642,(R Z6771 u104 104),Z1642,Z1642⟩,⟨(R (R Z2673 u36 36) u56 56),(R Z7743 u104 104),(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩,Z3372⟩,⟨⟨(R u91 Z971 91),(R Z5747 u56 56),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 (R u99 Z1995 99) 101),Z6931,(R u101 (R u99 Z1995 99) 101),(R u101 (R u99 Z1995 99) 101)⟩,Z2821,Z3743⟩⟩,⟨⟨⟨Z184,(R Z4771 u8 8),Z184,Z184⟩,⟨Z1235,Z6098,Z1235,Z1235⟩,⟨Z2366,(R (R (R Z7242 u10 10) u74 74) u94 94),Z2366,Z2366⟩,(R u44 Z3066 44)⟩,⟨⟨Z618,(R Z4962 u56 56),Z618,Z618⟩,⟨Z1504,(R Z6540 u104 104),Z1504,Z1504⟩,⟨(R u57 Z2490 57),Z7448,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3259⟩,⟨⟨(R Z799 u8 8),(R Z5412 u56 56),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R Z1737 u38 38),Z6827,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2695,(R Z7806 u104 104),Z2695,Z2695⟩,Z3451⟩,⟨⟨(R u82 Z1019 82),Z5793,(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨(R Z2112 u97 97),Z6978,(R Z2112 u97 97),(R Z2112 u97 97)⟩,Z2853,Z3814⟩⟩,⟨⟨⟨Z287,(R (R Z4809 u8 8) u56 56),Z287,Z287⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R (R Z6201 u10 10) u74 74) u104 104),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2401,(R (R (R Z7269 u10 10) u74 74) u104 104),Z2401,Z2401⟩,(R u57 Z3118 57)⟩,⟨⟨(R Z666 u69 69),Z5100,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1520,Z6688,Z1520,Z1520⟩,⟨(R u82 Z2577 82),Z7481,(R u82 Z2577 82),(R u82 Z2577 82)⟩,(R Z3290 u56 56)⟩,⟨⟨Z818,Z5492,Z818,Z818⟩,⟨(R u99 (R Z1815 u97 97) 99),Z6870,(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨(R u101 Z2740 101),Z7843,(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3574⟩,⟨⟨(R u85 Z1077 85),(R Z5871 u56 56),(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R u99 Z2211 99),(R Z7013 u104 104),(R u99 Z2211 99),(R u99 Z2211 99)⟩,(R Z2908 u104 104),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4363,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u82 Z1140 82),(R Z5999 u104 104),(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨Z2299,(R (R (R Z7177 u10 10) u74 74) u94 94),Z2299,Z2299⟩,(R u121 Z2945 121)⟩,⟨⟨(R (R Z404 u71 71) u104 104),(R (R Z4862 u8 8) u36 36),(R (R Z404 u71 71) u104 104),(R (R Z404 u71 71) u104 104)⟩,⟨(R u91 Z1392 91),Z6304,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2438,(R Z7335 u104 104),Z2438,Z2438⟩,Z3181⟩,⟨⟨(R (R Z720 u74 74) u94 94),Z5191,(R (R Z720 u74 74) u94 94),(R (R Z720 u74 74) u94 94)⟩,⟨(R u91 Z1598 91),(R (R Z6752 u10 10) u74 74),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u99 Z2632 99),Z7679,(R u99 Z2632 99),(R u99 Z2632 99)⟩,Z3315⟩,⟨⟨(R u82 Z928 82),Z5677,(R u82 Z928 82),(R u82 Z928 82)⟩,⟨(R u101 Z1938 101),(R (R Z6913 u10 10) u74 74),(R u101 Z1938 101),(R u101 Z1938 101)⟩,Z2795,Z3665⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),(R Z4754 u8 8),(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨Z1201,Z6054,Z1201,Z1201⟩,⟨Z2345,(R (R Z7200 u10 10) u74 74),Z2345,Z2345⟩,(R u121 Z2980 121)⟩,⟨⟨Z565,(R Z4887 u8 8),Z565,Z565⟩,⟨(R u91 Z1430 91),(R Z6462 u104 104),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u44 Z2454 44),Z7424,(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3221⟩,⟨⟨Z757,(R Z5299 u56 56),Z757,Z757⟩,⟨(R Z1653 u94 94),Z6777,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2677,Z7755,Z2677,Z2677⟩,Z3378⟩,⟨⟨(R Z985 u81 81),(R (R Z5757 u36 36) u56 56),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R Z6938 u104 104),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,(R Z2830 u56 56),Z3756⟩⟩,⟨⟨⟨Z188,(R (R Z4780 u8 8) u56 56),Z188,Z188⟩,⟨Z1241,(R (R Z6173 u10 10) u74 74),Z1241,Z1241⟩,⟨Z2371,(R (R (R Z7246 u10 10) u74 74) u94 94),Z2371,Z2371⟩,Z3089⟩,⟨⟨(R Z642 u5 5),Z5023,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1508,(R Z6612 u104 104),Z1508,Z1508⟩,⟨(R u121 Z2525 121),(R Z7462 u104 104),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3264⟩,⟨⟨Z805,Z5436,Z805,Z805⟩,⟨(R Z1760 u97 97),(R Z6837 u94 94),(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨Z2699,(R Z7811 u104 104),Z2699,Z2699⟩,Z3472⟩,⟨⟨(R u82 Z1026 82),Z5820,(R u82 Z1026 82),(R u82 Z1026 82)⟩,⟨(R u44 Z2131 44),(R Z6988 u94 94),(R u44 Z2131 44),(R u44 Z2131 44)⟩,Z2857,Z3820⟩⟩,⟨⟨⟨(R Z295 u69 69),(R (R Z4828 u8 8) u36 36),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1307,(R (R Z6209 u10 10) u74 74),Z1307,Z1307⟩,⟨Z2412,(R (R Z7279 u10 10) u74 74),Z2412,Z2412⟩,(R u121 Z3138 121)⟩,⟨⟨Z671,Z5125,Z671,Z671⟩,⟨(R u27 Z1558 27),Z6712,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u82 Z2582 82),Z7485,(R u82 Z2582 82),(R u82 Z2582 82)⟩,Z3297⟩,⟨⟨Z822,Z5569,Z822,Z822⟩,⟨(R u99 Z1854 99),Z6874,(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨Z2753,Z7848,Z2753,Z2753⟩,Z3589⟩,⟨⟨(R u85 (R (R Z1093 u69 69) u81 81) 85),Z5955,(R u85 (R (R Z1093 u69 69) u81 81) 85),(R u85 (R (R Z1093 u69 69) u81 81) 85)⟩,⟨(R u44 Z2226 44),Z7023,(R u44 Z2226 44),(R u44 Z2226 44)⟩,(R u57 Z2923 57),Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3879,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1111,Z5965,Z1111,Z1111⟩,⟨(R u44 Z2235 44),Z7028,(R u44 Z2235 44),(R u44 Z2235 44)⟩,(R u121 Z2933 121)⟩,⟨⟨(R (R u7 (R Z322 u5 5) 7) u8 8),(R Z4842 u8 8),(R (R u7 (R Z322 u5 5) 7) u8 8),(R (R u7 (R Z322 u5 5) 7) u8 8)⟩,⟨(R u91 Z1380 91),(R (R Z6218 u10 10) u74 74),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2420,(R (R Z7284 u10 10) u74 74),Z2420,Z2420⟩,(R u121 Z3150 121)⟩,⟨⟨Z680,Z5145,Z680,Z680⟩,⟨(R u27 Z1571 27),(R Z6720 u94 94),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u82 Z2587 82),Z7647,(R u82 Z2587 82),(R u82 Z2587 82)⟩,Z3303⟩,⟨⟨Z827,Z5601,Z827,Z827⟩,⟨(R u37 Z1885 37),Z6881,(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R (R Z2774 u38 38) u56 56),Z3614⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4733 u8 8),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1167 7),Z6009,(R u7 Z1167 7),(R u7 Z1167 7)⟩,⟨(R u101 Z2313 101),(R (R Z7184 u10 10) u74 74),(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u57 Z2952 57)⟩,⟨⟨(R Z455 u74 74),(R (R Z4867 u8 8) u36 36),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u27 Z1403 27),(R Z6320 u104 104),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2443,(R Z7347 u94 94),Z2443,Z2443⟩,Z3195⟩,⟨⟨(R u7 Z726 7),(R Z5218 u56 56),(R u7 Z726 7),(R u7 Z726 7)⟩,⟨Z1622,(R (R Z6759 u10 10) u74 74),Z1622,Z1622⟩,⟨Z2649,(R Z7693 u94 94),Z2649,Z2649⟩,Z3326⟩,⟨⟨(R u82 (R Z933 u81 81) 82),(R Z5708 u36 36),(R u82 (R Z933 u81 81) 82),(R u82 (R Z933 u81 81) 82)⟩,⟨Z1958,(R Z6921 u94 94),Z1958,Z1958⟩,Z2800,Z3692⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),(R Z4760 u8 8),(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R Z1222 u8 8),(R Z6070 u104 104),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R Z2354 u38 38),(R (R Z7233 u10 10) u74 74),(R Z2354 u38 38),(R Z2354 u38 38)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z596,(R (R Z4899 u8 8) u56 56),Z596,Z596⟩,⟨(R u85 Z1487 85),(R Z6509 u94 94),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2477,Z7431,Z2477,Z2477⟩,Z3245⟩,⟨⟨(R Z775 u71 71),(R Z5323 u56 56),(R Z775 u71 71),(R Z775 u71 71)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6790,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2685,Z7762,Z2685,Z2685⟩,Z3386⟩,⟨⟨Z1007,(R (R Z5775 u36 36) u56 56),Z1007,Z1007⟩,⟨Z2064,Z6944,Z2064,Z2064⟩,Z2839,Z3786⟩⟩,⟨⟨⟨Z193,(R Z4791 u8 8),Z193,Z193⟩,⟨Z1249,(R (R Z6188 u10 10) u74 74),Z1249,Z1249⟩,⟨Z2379,(R (R Z7253 u10 10) u74 74),Z2379,Z2379⟩,(R Z3101 u108 108)⟩,⟨⟨Z651,Z5039,Z651,Z651⟩,⟨Z1513,(R Z6625 u104 104),Z1513,Z1513⟩,⟨Z2558,Z7474,Z2558,Z2558⟩,Z3271⟩,⟨⟨Z810,Z5462,Z810,Z810⟩,⟨(R u99 Z1799 99),(R Z6857 u104 104),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R u37 Z2712 37),Z7834,(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3539⟩,⟨⟨(R u82 Z1031 82),(R Z5849 u56 56),(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨(R (R Z2167 u74 74) u108 108),Z6997,(R (R Z2167 u74 74) u108 108),(R (R Z2167 u74 74) u108 108)⟩,Z2890,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3886,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u85 Z1125 85),Z5982,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u44 (R Z2245 u36 36) 44),Z7032,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,(R u121 Z2937 121)⟩,⟨⟨Z390,(R (R Z4855 u8 8) u56 56),Z390,Z390⟩,⟨(R u91 Z1384 91),(R (R Z6223 u10 10) u74 74),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2431,(R (R Z7289 u10 10) u74 74),Z2431,Z2431⟩,Z3172⟩,⟨⟨Z687,Z5177,Z687,Z687⟩,⟨(R u91 Z1585 91),Z6726,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2616,(R Z7663 u104 104),Z2616,Z2616⟩,Z3308⟩,⟨⟨(R u82 Z921 82),(R Z5610 u36 36),(R u82 Z921 82),(R u82 Z921 82)⟩,⟨(R u101 Z1892 101),(R (R Z6902 u10 10) u74 74),(R u101 Z1892 101),(R u101 Z1892 101)⟩,Z2781,Z3633⟩⟩,⟨⟨⟨Z88,(R Z4742 u8 8),Z88,Z88⟩,⟨(R u85 Z1176 85),Z6026,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u101 Z2322 101),(R (R (R Z7191 u10 10) u74 74) u94 94),(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u121 Z2973 121)⟩,⟨⟨(R u91 Z546 91),(R Z4873 u8 8),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1423 91),Z6335,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u44 Z2447 44),(R Z7372 u104 104),(R u44 Z2447 44),(R u44 Z2447 44)⟩,(R Z3206 u94 94)⟩,⟨⟨(R u7 Z733 7),Z5252,(R u7 Z733 7),(R u7 Z733 7)⟩,⟨Z1629,(R (R Z6763 u10 10) u74 74),Z1629,Z1629⟩,⟨(R (R Z2668 u36 36) u56 56),(R Z7721 u94 94),(R (R Z2668 u36 36) u56 56),(R (R Z2668 u36 36) u56 56)⟩,Z3352⟩,⟨⟨(R u27 Z954 27),Z5735,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 Z1972 37),Z6927,(R u37 Z1972 37),(R u37 Z1972 37)⟩,Z2804,Z3739⟩⟩,⟨⟨⟨Z176,(R Z4766 u8 8),Z176,Z176⟩,⟨Z1232,Z6084,Z1232,Z1232⟩,⟨Z2361,(R (R Z7237 u10 10) u74 74),Z2361,Z2361⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R (R Z614 u74 74) u108 108),(R Z4903 u8 8),(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨Z1501,(R Z6537 u104 104),Z1501,Z1501⟩,⟨(R (R Z2486 u104 104) u108 108),(R Z7440 u94 94),(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,Z3252⟩,⟨⟨Z783,(R (R Z5378 u36 36) u56 56),Z783,Z783⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z6821 u104 104),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2692,(R Z7803 u104 104),Z2692,Z2692⟩,Z3441⟩,⟨⟨(R Z1013 u18 18),(R (R Z5785 u36 36) u56 56),(R Z1013 u18 18),(R Z1013 u18 18)⟩,⟨(R u121 Z2102 121),(R Z6974 u104 104),(R u121 Z2102 121),(R u121 Z2102 121)⟩,Z2847,Z3810⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),(R Z4801 u8 8),(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨Z1254,(R (R (R Z6192 u10 10) u74 74) u94 94),Z1254,Z1254⟩,⟨Z2386,(R (R (R Z7266 u10 10) u74 74) u104 104),Z2386,Z2386⟩,(R u57 Z3111 57)⟩,⟨⟨Z660,Z5089,Z660,Z660⟩,⟨Z1517,Z6654,Z1517,Z1517⟩,⟨(R u82 Z2571 82),Z7478,(R u82 Z2571 82),(R u82 Z2571 82)⟩,Z3283⟩,⟨⟨Z815,(R Z5477 u56 56),Z815,Z815⟩,⟨(R u99 (R Z1812 u97 97) 99),(R Z6861 u104 104),(R u99 (R Z1812 u97 97) 99),(R u99 (R Z1812 u97 97) 99)⟩,⟨(R u101 Z2734 101),Z7838,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3550⟩,⟨⟨Z1035,(R Z5863 u56 56),Z1035,Z1035⟩,⟨(R u44 Z2171 44),(R Z7010 u104 104),(R u44 Z2171 44),(R u44 Z2171 44)⟩,Z2900,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4035 u8 8) u56 56),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u82 Z1133 82),Z5990,(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨(R u37 Z2278 37),Z7036,(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u121 Z2942 121)⟩,⟨⟨(R (R Z401 u71 71) u104 104),(R (R Z4859 u8 8) u36 36),(R (R Z401 u71 71) u104 104),(R (R Z401 u71 71) u104 104)⟩,⟨(R u91 Z1389 91),(R Z6262 u104 104),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2435,(R Z7296 u94 94),Z2435,Z2435⟩,Z3176⟩,⟨⟨Z701,(R Z5187 u56 56),Z701,Z701⟩,⟨(R u91 Z1592 91),Z6730,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u99 Z2623 99),Z7675,(R u99 Z2623 99),(R u99 Z2623 99)⟩,Z3312⟩,⟨⟨(R u82 Z925 82),(R Z5659 u56 56),(R u82 Z925 82),(R u82 Z925 82)⟩,⟨(R u101 (R (R Z1904 u69 69) u97 97) 101),(R (R (R Z6909 u10 10) u74 74) u104 104),(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u101 (R (R Z1904 u69 69) u97 97) 101)⟩,Z2792,Z3641⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4751 u8 8),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u85 Z1187 85),(R (R Z6035 u10 10) u74 74),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨Z2339,(R (R Z7197 u10 10) u74 74),Z2339,Z2339⟩,(R u121 Z2977 121)⟩,⟨⟨(R u91 Z555 91),(R Z4884 u8 8),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1427 91),Z6347,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2451,Z7387,Z2451,Z2451⟩,(R Z3210 u94 94)⟩,⟨⟨Z751,Z5292,Z751,Z751⟩,⟨Z1649,Z6773,Z1649,Z1649⟩,⟨Z2674,(R Z7745 u104 104),Z2674,Z2674⟩,Z3373⟩,⟨⟨(R u91 Z979 91),(R Z5748 u56 56),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 (R u99 Z1996 99) 101),Z6934,(R u101 (R u99 Z1996 99) 101),(R u101 (R u99 Z1996 99) 101)⟩,Z2824,Z3746⟩⟩,⟨⟨⟨Z185,(R Z4772 u8 8),Z185,Z185⟩,⟨Z1236,Z6100,Z1236,Z1236⟩,⟨Z2367,(R (R (R Z7243 u10 10) u74 74) u94 94),Z2367,Z2367⟩,(R u44 Z3069 44)⟩,⟨⟨Z621,(R (R Z5017 u36 36) u56 56),Z621,Z621⟩,⟨Z1505,Z6562,Z1505,Z1505⟩,⟨Z2511,Z7449,Z2511,Z2511⟩,Z3260⟩,⟨⟨(R Z801 u8 8),(R Z5413 u56 56),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1752,(R Z6829 u94 94),Z1752,Z1752⟩,⟨Z2696,(R Z7807 u104 104),Z2696,Z2696⟩,Z3465⟩,⟨⟨Z1021,(R Z5798 u56 56),Z1021,Z1021⟩,⟨Z2117,Z6979,Z2117,Z2117⟩,Z2854,Z3816⟩⟩,⟨⟨⟨Z290,(R Z4811 u8 8),Z290,Z290⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R (R Z6202 u10 10) u74 74) u104 104),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2403,(R (R (R Z7270 u10 10) u74 74) u104 104),Z2403,Z2403⟩,(R u121 Z3132 121)⟩,⟨⟨(R Z668 u69 69),Z5115,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1521,Z6693,Z1521,Z1521⟩,⟨Z2579,Z7482,Z2579,Z2579⟩,Z3291⟩,⟨⟨Z819,(R Z5504 u56 56),Z819,Z819⟩,⟨(R u99 (R Z1817 u97 97) 99),Z6871,(R u99 (R Z1817 u97 97) 99),(R u99 (R Z1817 u97 97) 99)⟩,⟨(R u101 (R u85 Z2742 85) 101),Z7844,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩,Z3575⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),(R (R Z5886 u10 10) u74 74),(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R u99 Z2214 99),(R Z7014 u104 104),(R u99 Z2214 99),(R u99 Z2214 99)⟩,(R Z2909 u104 104),Z3862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4539 u56 56),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1148,(R Z6000 u104 104),Z1148,Z1148⟩,⟨(R u101 Z2304 101),(R (R Z7178 u10 10) u74 74),(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z2946⟩,⟨⟨(R Z405 u104 104),(R (R Z4863 u8 8) u36 36),(R Z405 u104 104),(R Z405 u104 104)⟩,⟨(R u91 Z1393 91),(R Z6308 u94 94),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2439,Z7338,Z2439,Z2439⟩,Z3183⟩,⟨⟨(R Z721 u94 94),Z5192,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1606,(R (R (R Z6753 u10 10) u74 74) u94 94),Z1606,Z1606⟩,⟨(R u99 Z2636 99),Z7680,(R u99 Z2636 99),(R u99 Z2636 99)⟩,Z3316⟩,⟨⟨(R u82 Z929 82),(R Z5689 u56 56),(R u82 Z929 82),(R u82 Z929 82)⟩,⟨(R u101 Z1939 101),(R (R Z6914 u10 10) u74 74),(R u101 Z1939 101),(R u101 Z1939 101)⟩,Z2796,Z3666⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),(R Z4755 u8 8),(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨Z1202,(R Z6058 u94 94),Z1202,Z1202⟩,⟨Z2348,(R (R (R Z7227 u10 10) u74 74) u94 94),Z2348,Z2348⟩,(R u121 Z2981 121)⟩,⟨⟨(R u44 Z574 44),(R (R Z4890 u8 8) u56 56),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1447,(R Z6463 u104 104),Z1447,Z1447⟩,⟨Z2455,(R Z7426 u104 104),Z2455,Z2455⟩,Z3225⟩,⟨⟨Z760,Z5301,Z760,Z760⟩,⟨(R Z1654 u94 94),Z6778,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2679,Z7757,Z2679,Z2679⟩,Z3380⟩,⟨⟨Z989,(R Z5761 u36 36),Z989,Z989⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),Z6940,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,(R Z2831 u56 56),Z3763⟩⟩,⟨⟨⟨Z189,(R Z4781 u8 8),Z189,Z189⟩,⟨Z1244,(R (R Z6174 u10 10) u74 74),Z1244,Z1244⟩,⟨Z2374,(R (R (R Z7247 u10 10) u74 74) u94 94),Z2374,Z2374⟩,Z3091⟩,⟨⟨(R Z644 u5 5),Z5026,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨Z1509,(R Z6614 u104 104),Z1509,Z1509⟩,⟨(R (R Z2537 u81 81) u97 97),(R Z7463 u104 104),(R (R Z2537 u81 81) u97 97),(R (R Z2537 u81 81) u97 97)⟩,Z3265⟩,⟨⟨Z806,Z5441,Z806,Z806⟩,⟨(R Z1761 u97 97),(R Z6840 u104 104),(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨Z2700,(R Z7813 u104 104),Z2700,Z2700⟩,Z3475⟩,⟨⟨(R u82 Z1027 82),(R Z5839 u56 56),(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨Z2148,(R Z6990 u94 94),Z2148,Z2148⟩,Z2858,Z3823⟩⟩,⟨⟨⟨(R Z296 u69 69),(R (R Z4834 u8 8) u56 56),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R (R Z1356 u74 74) u94 94),(R (R Z6210 u10 10) u74 74),(R (R Z1356 u74 74) u94 94),(R (R Z1356 u74 74) u94 94)⟩,⟨Z2414,(R (R Z7280 u10 10) u74 74),Z2414,Z2414⟩,(R u121 Z3142 121)⟩,⟨⟨Z673,Z5127,Z673,Z673⟩,⟨(R u27 Z1560 27),(R (R Z6714 u10 10) u74 74),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u82 Z2583 82),Z7486,(R u82 Z2583 82),(R u82 Z2583 82)⟩,Z3298⟩,⟨⟨Z823,Z5587,Z823,Z823⟩,⟨Z1860,Z6875,Z1860,Z1860⟩,⟨Z2758,Z7852,Z2758,Z2758⟩,Z3596⟩,⟨⟨(R u85 (R (R Z1094 u69 69) u81 81) 85),Z5956,(R u85 (R (R Z1094 u69 69) u81 81) 85),(R u85 (R (R Z1094 u69 69) u81 81) 85)⟩,⟨(R u44 Z2227 44),Z7024,(R u44 Z2227 44),(R u44 Z2227 44)⟩,(R u57 Z2929 57),Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3881,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1115,Z5966,Z1115,Z1115⟩,⟨(R u44 Z2236 44),Z7029,(R u44 Z2236 44),(R u44 Z2236 44)⟩,(R u121 Z2934 121)⟩,⟨⟨(R (R u7 (R Z323 u5 5) 7) u8 8),(R Z4846 u8 8),(R (R u7 (R Z323 u5 5) 7) u8 8),(R (R u7 (R Z323 u5 5) 7) u8 8)⟩,⟨(R u91 Z1381 91),(R (R Z6219 u10 10) u74 74),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2425,(R (R Z7285 u10 10) u74 74),Z2425,Z2425⟩,Z3155⟩,⟨⟨Z681,(R Z5174 u56 56),Z681,Z681⟩,⟨(R u27 Z1572 27),Z6721,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2588,Z7650,Z2588,Z2588⟩,Z3304⟩,⟨⟨Z828,(R Z5604 u56 56),Z828,Z828⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z6882,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,(R (R Z2776 u38 38) u56 56),Z3619⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R Z4734 u8 8),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u7 Z1168 7),Z6020,(R u7 Z1168 7),(R u7 Z1168 7)⟩,⟨(R u101 Z2316 101),(R (R Z7185 u10 10) u74 74),(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u57 Z2953 57)⟩,⟨⟨(R u27 Z518 27),(R Z4868 u8 8),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1404 27),Z6325,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2444,(R Z7354 u104 104),Z2444,Z2444⟩,Z3196⟩,⟨⟨Z728,(R Z5231 u56 56),Z728,Z728⟩,⟨Z1623,(R (R Z6760 u10 10) u74 74),Z1623,Z1623⟩,⟨Z2651,(R Z7694 u94 94),Z2651,Z2651⟩,Z3327⟩,⟨⟨(R u82 (R Z934 u81 81) 82),(R Z5710 u36 36),(R u82 (R Z934 u81 81) 82),(R u82 (R Z934 u81 81) 82)⟩,⟨(R u37 Z1960 37),Z6922,(R u37 Z1960 37),(R u37 Z1960 37)⟩,Z2801,Z3694⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R Z4761 u8 8),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R (R Z1224 u8 8) u56 56),Z6077,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R Z2355 u38 38),(R (R Z7234 u10 10) u74 74),(R Z2355 u38 38),(R Z2355 u38 38)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z608,(R (R Z4900 u8 8) u56 56),Z608,Z608⟩,⟨Z1489,(R Z6511 u94 94),Z1489,Z1489⟩,⟨(R (R Z2482 u104 104) u108 108),Z7432,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,Z3246⟩,⟨⟨(R Z776 u71 71),(R Z5348 u56 56),(R Z776 u71 71),(R Z776 u71 71)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6791,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2686,Z7764,Z2686,Z2686⟩,Z3388⟩,⟨⟨Z1008,(R (R Z5779 u36 36) u56 56),Z1008,Z1008⟩,⟨(R u57 Z2070 57),Z6945,(R u57 Z2070 57),(R u57 Z2070 57)⟩,Z2840,Z3787⟩⟩,⟨⟨⟨Z247,(R Z4792 u8 8),Z247,Z247⟩,⟨Z1250,(R (R (R Z6189 u10 10) u74 74) u94 94),Z1250,Z1250⟩,⟨Z2380,(R (R Z7254 u10 10) u74 74),Z2380,Z2380⟩,(R Z3102 u108 108)⟩,⟨⟨Z654,Z5066,Z654,Z654⟩,⟨Z1514,(R Z6626 u104 104),Z1514,Z1514⟩,⟨(R Z2563 u18 18),Z7475,(R Z2563 u18 18),(R Z2563 u18 18)⟩,Z3274⟩,⟨⟨Z811,(R Z5464 u36 36),Z811,Z811⟩,⟨(R u99 Z1800 99),(R Z6858 u104 104),(R u99 Z1800 99),(R u99 Z1800 99)⟩,⟨(R u37 Z2714 37),Z7835,(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3542⟩,⟨⟨Z1032,Z5850,Z1032,Z1032⟩,⟨(R Z2168 u74 74),Z6998,(R Z2168 u74 74),(R Z2168 u74 74)⟩,Z2892,Z3839⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3890,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u85 (R u82 Z1127 82) 85),(R Z5985 u94 94),(R u85 (R u82 Z1127 82) 85),(R u85 (R u82 Z1127 82) 85)⟩,⟨(R u44 (R Z2248 u36 36) 44),Z7033,(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,(R u121 Z2939 121)⟩,⟨⟨Z391,(R Z4856 u8 8),Z391,Z391⟩,⟨(R u91 Z1385 91),(R (R Z6224 u10 10) u74 74),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2432,(R (R Z7290 u10 10) u74 74),Z2432,Z2432⟩,Z3173⟩,⟨⟨Z691,(R Z5179 u56 56),Z691,Z691⟩,⟨(R u91 Z1586 91),Z6727,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2618 u35 35),(R Z7664 u104 104),(R Z2618 u35 35),(R Z2618 u35 35)⟩,Z3309⟩,⟨⟨(R u82 Z922 82),(R Z5634 u56 56),(R u82 Z922 82),(R u82 Z922 82)⟩,⟨(R u101 Z1895 101),(R (R Z6905 u10 10) u74 74),(R u101 Z1895 101),(R u101 Z1895 101)⟩,Z2784,Z3635⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4744 u8 8),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u85 Z1178 85),Z6028,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨Z2329,(R (R Z7192 u10 10) u74 74),Z2329,Z2329⟩,(R u121 Z2974 121)⟩,⟨⟨(R u91 Z548 91),(R Z4874 u8 8),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1424 91),Z6340,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u44 Z2448 44),(R Z7373 u104 104),(R u44 Z2448 44),(R u44 Z2448 44)⟩,(R Z3207 u94 94)⟩,⟨⟨(R u7 Z739 7),(R Z5264 u56 56),(R u7 Z739 7),(R u7 Z739 7)⟩,⟨Z1631,Z6767,Z1631,Z1631⟩,⟨(R (R Z2670 u36 36) u56 56),(R Z7728 u94 94),(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩,Z3353⟩,⟨⟨(R u91 Z967 91),Z5736,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 (R u7 Z1973 7) 37),Z6928,(R u37 (R u7 Z1973 7) 37),(R u37 (R u7 Z1973 7) 37)⟩,Z2805,Z3741⟩⟩,⟨⟨⟨Z181,(R Z4767 u8 8),Z181,Z181⟩,⟨Z1233,Z6085,Z1233,Z1233⟩,⟨Z2362,(R (R (R Z7238 u10 10) u74 74) u94 94),Z2362,Z2362⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z4904,(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨Z1502,(R Z6538 u104 104),Z1502,Z1502⟩,⟨(R (R Z2487 u104 104) u108 108),(R Z7442 u94 94),(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,Z3257⟩,⟨⟨Z784,(R Z5399 u56 56),Z784,Z784⟩,⟨(R (R Z1734 u36 36) u38 38),Z6823,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2693,(R Z7804 u104 104),Z2693,Z2693⟩,Z3443⟩,⟨⟨(R u82 Z1016 82),Z5789,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨(R u121 Z2106 121),Z6976,(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z2850,Z3811⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u38 38),(R Z4802 u8 8),(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z6194 u10 10) u74 74),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2395,(R (R (R Z7267 u10 10) u74 74) u104 104),Z2395,Z2395⟩,(R u57 Z3112 57)⟩,⟨⟨Z663,Z5090,Z663,Z663⟩,⟨Z1518,Z6672,Z1518,Z1518⟩,⟨Z2573,Z7479,Z2573,Z2573⟩,(R Z3285 u56 56)⟩,⟨⟨Z816,Z5479,Z816,Z816⟩,⟨(R u99 (R Z1813 u97 97) 99),(R Z6862 u104 104),(R u99 (R Z1813 u97 97) 99),(R u99 (R Z1813 u97 97) 99)⟩,⟨(R u101 (R u85 Z2736 85) 101),Z7840,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩,Z3551⟩,⟨⟨Z1040,(R Z5869 u56 56),Z1040,Z1040⟩,⟨(R u44 Z2177 44),(R Z7011 u104 104),(R u44 Z2177 44),(R u44 Z2177 44)⟩,Z2903,Z3859⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4183,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R u82 Z1134 82),(R Z5997 u104 104),(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨(R u37 Z2285 37),(R (R Z7173 u10 10) u74 74),(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u121 Z2943 121)⟩,⟨⟨(R (R Z402 u71 71) u104 104),(R (R Z4860 u8 8) u36 36),(R (R Z402 u71 71) u104 104),(R (R Z402 u71 71) u104 104)⟩,⟨(R u91 Z1390 91),Z6270,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u44 Z2436 44),Z7301,(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3178⟩,⟨⟨Z706,(R Z5188 u56 56),Z706,Z706⟩,⟨(R u91 Z1596 91),(R (R Z6748 u10 10) u74 74),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u99 Z2626 99),Z7676,(R u99 Z2626 99),(R u99 Z2626 99)⟩,Z3313⟩,⟨⟨(R u82 Z926 82),Z5661,(R u82 Z926 82),(R u82 Z926 82)⟩,⟨(R u101 Z1936 101),(R (R Z6911 u10 10) u74 74),(R u101 Z1936 101),(R u101 Z1936 101)⟩,Z2793,Z3661⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4752 u8 8),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u85 Z1189 85),Z6038,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨Z2341,(R (R Z7198 u10 10) u74 74),Z2341,Z2341⟩,(R u121 Z2978 121)⟩,⟨⟨(R u91 Z557 91),(R (R Z4885 u8 8) u56 56),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1428 91),Z6454,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u44 Z2452 44),Z7388,(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3211⟩,⟨⟨Z753,(R Z5294 u56 56),Z753,Z753⟩,⟨Z1651,Z6774,Z1651,Z1651⟩,⟨Z2675,(R Z7746 u104 104),Z2675,Z2675⟩,Z3375⟩,⟨⟨(R u91 Z980 91),(R Z5749 u56 56),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1998 101),(R Z6935 u94 94),(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R Z2827 u56 56),Z3749⟩⟩,⟨⟨⟨Z186,(R Z4773 u8 8),Z186,Z186⟩,⟨Z1237,(R (R Z6170 u10 10) u74 74),Z1237,Z1237⟩,⟨Z2368,(R (R (R Z7244 u10 10) u74 74) u94 94),Z2368,Z2368⟩,(R u44 Z3072 44)⟩,⟨⟨(R Z639 u5 5),Z5021,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1506,Z6568,Z1506,Z1506⟩,⟨(R u121 Z2516 121),Z7450,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3262⟩,⟨⟨(R Z803 u8 8),Z5431,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1758,(R Z6833 u94 94),Z1758,Z1758⟩,⟨Z2697,(R Z7808 u104 104),Z2697,Z2697⟩,Z3469⟩,⟨⟨Z1022,Z5799,Z1022,Z1022⟩,⟨(R u44 Z2119 44),(R Z6982 u94 94),(R u44 Z2119 44),(R u44 Z2119 44)⟩,Z2855,Z3817⟩⟩,⟨⟨⟨Z293,(R (R Z4822 u8 8) u56 56),Z293,Z293⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R (R Z6203 u10 10) u74 74) u104 104),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2404,(R (R (R Z7271 u10 10) u74 74) u104 104),Z2404,Z2404⟩,(R u121 Z3136 121)⟩,⟨⟨(R Z669 u69 69),Z5116,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1524,Z6695,Z1524,Z1524⟩,⟨(R u82 Z2580 82),Z7483,(R u82 Z2580 82),(R u82 Z2580 82)⟩,Z3293⟩,⟨⟨Z820,(R (R Z5547 u36 36) u56 56),Z820,Z820⟩,⟨(R u99 Z1847 99),Z6872,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R u101 (R u85 Z2745 85) 101),Z7846,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩,Z3577⟩,⟨⟨(R u85 (R (R Z1091 u69 69) u81 81) 85),Z5953,(R u85 (R (R Z1091 u69 69) u81 81) 85),(R u85 (R (R Z1091 u69 69) u81 81) 85)⟩,⟨(R Z2219 u108 108),(R Z7015 u104 104),(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R Z2910 u104 104),Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4551,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1154 7),Z6005,(R u7 Z1154 7),(R u7 Z1154 7)⟩,⟨(R u101 Z2307 101),(R (R (R Z7180 u10 10) u74 74) u104 104),(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u57 Z2947 57)⟩,⟨⟨Z406,(R (R (R Z4864 u8 8) u36 36) u56 56),Z406,Z406⟩,⟨(R u27 Z1399 27),Z6312,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u44 Z2440 44),Z7340,(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3186⟩,⟨⟨(R (R Z722 u74 74) u94 94),Z5199,(R (R Z722 u74 74) u94 94),(R (R Z722 u74 74) u94 94)⟩,⟨Z1618,(R (R Z6754 u10 10) u74 74),Z1618,Z1618⟩,⟨(R u99 Z2639 99),Z7682,(R u99 Z2639 99),(R u99 Z2639 99)⟩,Z3317⟩,⟨⟨(R u82 (R Z930 u81 81) 82),(R Z5694 u56 56),(R u82 (R Z930 u81 81) 82),(R u82 (R Z930 u81 81) 82)⟩,⟨(R u101 Z1940 101),(R (R Z6915 u10 10) u74 74),(R u101 Z1940 101),(R u101 Z1940 101)⟩,Z2797,Z3689⟩⟩,⟨⟨⟨Z141,(R Z4756 u8 8),Z141,Z141⟩,⟨Z1203,Z6061,Z1203,Z1203⟩,⟨(R Z2350 u38 38),(R (R Z7228 u10 10) u74 74),(R Z2350 u38 38),(R Z2350 u38 38)⟩,(R u121 Z2982 121)⟩,⟨⟨(R u44 Z583 44),(R (R Z4894 u8 8) u56 56),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R Z1469 u21 21),Z6478,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2464,Z7428,Z2464,Z2464⟩,Z3233⟩,⟨⟨(R Z771 u71 71),(R Z5307 u56 56),(R Z771 u71 71),(R Z771 u71 71)⟩,⟨(R Z1655 u94 94),(R Z6782 u94 94),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2680,Z7759,Z2680,Z2680⟩,Z3382⟩,⟨⟨Z995,(R (R Z5764 u36 36) u56 56),Z995,Z995⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z6941,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,Z2832,Z3767⟩⟩,⟨⟨⟨Z190,(R Z4782 u8 8),Z190,Z190⟩,⟨Z1246,(R (R Z6185 u10 10) u74 74),Z1246,Z1246⟩,⟨Z2376,(R (R (R Z7249 u10 10) u74 74) u104 104),Z2376,Z2376⟩,Z3096⟩,⟨⟨Z645,Z5029,Z645,Z645⟩,⟨Z1510,(R Z6620 u104 104),Z1510,Z1510⟩,⟨Z2541,(R Z7464 u104 104),Z2541,Z2541⟩,Z3267⟩,⟨⟨Z807,Z5443,Z807,Z807⟩,⟨(R Z1762 u97 97),Z6842,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u37 Z2703 37),(R Z7814 u104 104),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3508⟩,⟨⟨(R u82 Z1028 82),(R Z5843 u56 56),(R u82 Z1028 82),(R u82 Z1028 82)⟩,⟨Z2160,(R Z6993 u104 104),Z2160,Z2160⟩,Z2886,Z3824⟩⟩,⟨⟨⟨(R Z297 u69 69),(R Z4836 u8 8),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u27 Z1377 27),(R (R Z6211 u10 10) u74 74),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2415,(R (R Z7281 u10 10) u74 74),Z2415,Z2415⟩,(R u121 Z3143 121)⟩,⟨⟨Z674,Z5132,Z674,Z674⟩,⟨(R u27 Z1565 27),Z6715,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2584,Z7488,Z2584,Z2584⟩,Z3299⟩,⟨⟨Z824,Z5592,Z824,Z824⟩,⟨(R (R Z1870 u104 104) u108 108),Z6876,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,Z2760,Z3602⟩,⟨⟨Z1095,(R (R Z5961 u10 10) u74 74),Z1095,Z1095⟩,⟨(R u44 Z2229 44),Z7025,(R u44 Z2229 44),(R u44 Z2229 44)⟩,(R u121 Z2930 121),Z3874⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27572 ok27572)

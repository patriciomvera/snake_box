import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1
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
private def s25050 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 109964250431534) (lf 155655) (lf 155655)) (node (lf 106114751733905) (lf 1080989269256601686) (lf 106114751733905) (lf 106114751733905)) (node (lf 6376104027) (lf 8781650081564498575420) (lf 6376104027) (lf 6376104027)) (lf 141303956283625)) (node (node (lf 1728659) (lf 1135030264486920288) (lf 1728659) (lf 1728659)) (node (lf 12685107355) (lf 891820490371940420) (lf 12685107355) (lf 12685107355)) (node (lf 8657838173) (lf 1071986461069115472) (lf 8657838173) (lf 8657838173)) (lf 141304358756543)) (node (node (lf 14832607389) (lf 9150593950447406153752) (lf 14832607389) (lf 14832607389)) (node (lf 70922862583857) (lf 693629114774667272) (lf 70922862583857) (lf 70922862583857)) (lf 132506789404901) (lf 3424567)) (node (node (lf 3288670217) (lf 9150539916047970631720) (lf 3288670217) (lf 3288670217)) (node (lf 876635) (lf 8781713113267584204826) (lf 876635) (lf 876635)) (lf 1144046262788374702) (lf 878294296514854936))) (node (node (node (lf 1597603) (lf 878307492936286266) (lf 1597603) (lf 1597603)) (node (lf 1482805) (lf 98415418146824) (lf 1482805) (lf 1482805)) (node (lf 68725987057749) (lf 1153029265336959044) (lf 68725987057749) (lf 68725987057749)) (lf 17114816731)) (node (node (lf 954862087519223940) (lf 1144050657881211000) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 68723570810909) (lf 1071964475467087940) (lf 68723570810909) (lf 68723570810909)) (lf 7047258211) (lf 70926889394241)) (node (node (lf 10671595673) (lf 837764099160358940) (lf 10671595673) (lf 10671595673)) (node (lf 17248559289) (lf 882780299124572168) (lf 17248559289) (lf 17248559289)) (lf 136905372803241) (lf 3539301)) (node (node (lf 11745468579) (lf 864793394579767354) (lf 11745468579) (lf 11745468579)) (node (lf 6375989319) (lf 8117459201921619902512) (lf 6375989319) (lf 6375989319)) (lf 1153054011731804336) (lf 954870333855924252))) (node (node (node (lf 1630343) (lf 131954483134528) (lf 1630343) (lf 1630343)) (node (lf 1466519) (lf 999883785980239898) (lf 1466519) (lf 1466519)) (node (lf 9298167940976811278492) (lf 990900775847329862) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 114852675792889672658288700)) (node (node (lf 1261038683667218440) (lf 131955757809750) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 106115557073053) (lf 120954265763920) (lf 106115557073053) (lf 106115557073053)) (lf 1062977070778040516) (lf 141304224686305)) (node (node (lf 12953264273) (lf 837764099965665320) (lf 12953264273) (lf 12953264273)) (node (lf 125908377215173) (lf 1071931485487497224) (lf 125908377215173) (lf 125908377215173)) (lf 2056427) (lf 3375485)) (node (node (lf 11879702695) (lf 131956429127776) (lf 11879702695) (lf 11879702695)) (node (lf 6241820741) (lf 8560289146082511536176) (lf 6241820741) (lf 6241820741)) (lf 1728691) (lf 1135014319085289502))) (node (node (node (lf 7379454317793767399558) (lf 1035944475614822484) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 12953526453) (lf 1071955129416925232) (lf 12953526453) (lf 12953526453)) (node (lf 122610245099679) (lf 8781695123058330501190) (lf 122610245099679) (lf 122610245099679)) (lf 139104664395965)) (node (node (lf 120409073901723) (lf 963864888458526744) (lf 120409073901723) (lf 120409073901723)) (node (lf 4228341791) (lf 135805658841168) (lf 4228341791) (lf 4228341791)) (lf 128108608413863) (lf 3424519)) (node (node (lf 6711214114) (lf 9297996775047603634216) (lf 6711214114) (lf 6711214114)) (node (lf 1035937878814244998) (lf 882790194729222170) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 9298240007368015970476) (lf 107214061830190)) (node (node (lf 3288711208) (lf 1008923977697722454) (lf 3288711208) (lf 3288711208)) (node (lf 1108007568553951382) (lf 891816085681651772) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 16980549813) (lf 1134999473396146216)))) (node (node (node (node (lf 548883) (lf 131954482987054) (lf 548883) (lf 548883)) (node (lf 8855301943827497320616) (lf 1135039062526099552) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 14967087323) (lf 9445804925813288452156) (lf 14967087323) (lf 14967087323)) (lf 1153058410315284664)) (node (node (lf 14295474323) (lf 1117018065000661092) (lf 14295474323) (lf 14295474323)) (node (lf 16845856923) (lf 107760126132292) (lf 16845856923) (lf 16845856923)) (node (lf 15101321437) (lf 8707863122861712195676) (lf 15101321437) (lf 15101321437)) (lf 9445881521099733975230)) (node (node (lf 1288081174635470870) (lf 774711505353768988) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 11806492703664705601592) (lf 8707556831907562078216) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 136905372803303) (lf 3391803)) (node (node (lf 57727649128457) (lf 9150593959243499175976) (lf 57727649128457) (lf 57727649128457)) (node (lf 1925325) (lf 8117414165925346115632) (lf 1925325) (lf 1925325)) (lf 141303419363565) (lf 963877532842246168))) (node (node (node (lf 1613957) (lf 1035935129162006586) (lf 1613957) (lf 1613957)) (node (lf 1098981675520925874) (lf 1062947927477813256) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 432396697558745116) (lf 8781641078763290329156) (lf 432396697558745116) (lf 432396697558745116)) (lf 9372081034554964132026)) (node (node (lf 5838675991) (lf 109962438246440) (lf 5838675991) (lf 5838675991)) (node (lf 558479892791328796) (lf 108859637760070) (lf 558479892791328796) (lf 558479892791328796)) (lf 7047258181) (lf 141304359002353)) (node (node (lf 10671562897) (lf 131952939335708) (lf 10671562897) (lf 10671562897)) (node (lf 565315) (lf 8707745983091911983112) (lf 565315) (lf 565315)) (lf 9150634525732254580904) (lf 3539303)) (node (node (lf 15772115119) (lf 1135012670757371968) (lf 15772115119) (lf 15772115119)) (node (lf 6443114574) (lf 8781541988576371720240) (lf 6443114574) (lf 6443114574)) (lf 111830139851395718072385586) (lf 1035935127148740636))) (node (node (node (lf 21991843241990) (lf 116561655914580) (lf 21991843241990) (lf 21991843241990)) (node (lf 1368215) (lf 846775148047990832) (lf 1368215) (lf 1368215)) (node (lf 69825498701911) (lf 1071965570347958342) (lf 69825498701911) (lf 69825498701911)) (lf 141304224768189)) (node (node (lf 1253513) (lf 136355549151352) (lf 1253513) (lf 1253513)) (node (lf 139100905971869) (lf 122053777408080) (lf 139100905971869) (lf 139100905971869)) (lf 1892455) (lf 141303956250817)) (node (node (lf 864778000343957648) (lf 1026915284315570216) (lf 864778000343957648) (lf 864778000343957648)) (node (lf 8412634141899923931268) (lf 8707854069482969071624) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 8322392170) (lf 3473789)) (node (node (lf 16040468655) (lf 1117018063457157220) (lf 16040468655) (lf 16040468655)) (node (lf 14295916741) (lf 8707908134668730171440) (lf 14295916741) (lf 14295916741)) (lf 8121131109) (lf 878300894658461736))) (node (node (node (lf 11745353873) (lf 1008923977362178134) (lf 11745353873) (lf 11745353873)) (node (lf 12953526441) (lf 103359462211635) (lf 12953526441) (lf 12953526441)) (node (lf 1008928926708973726) (lf 999920069864292432) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 9445872513900345000124)) (node (node (lf 981886983818403986) (lf 1116987275789402136) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12953575611) (lf 140754065293392) (lf 12953575611) (lf 12953575611)) (lf 9076870068535266394278) (lf 3440927)) (node (node (lf 6912548903) (lf 8265006128515753967656) (lf 6912548903) (lf 6912548903)) (node (lf 110514274869385) (lf 8707755000186771390490) (lf 110514274869385) (lf 110514274869385)) (lf 69826438291503) (lf 13423370384)) (node (node (lf 97318524526737) (lf 1117015866312949856) (lf 97318524526737) (lf 97318524526737)) (node (lf 6510272597) (lf 8707755018878469062716) (lf 6510272597) (lf 6510272597)) (lf 9298276040562678857908) (lf 107214464712756)))) (node (node (node (node (lf 1204357) (lf 109964250480692) (lf 1204357) (lf 1204357)) (node (lf 434227) (lf 135802302988339) (lf 434227) (lf 434227)) (node (lf 14967070931) (lf 8707755023276515573828) (lf 14967070931) (lf 14967070931)) (lf 8523849851)) (node (node (lf 12147957893) (lf 1117019164512288870) (lf 12147957893) (lf 12147957893)) (node (lf 35738222026781) (lf 999906875724562483) (lf 35738222026781) (lf 35738222026781)) (node (lf 6913040483) (lf 8781713149551467921500) (lf 6913040483) (lf 6913040483)) (lf 70927023841401)) (node (node (lf 1564831) (lf 900812294920142876) (lf 1564831) (lf 1564831)) (node (lf 141300197744817) (lf 792708306576998408) (lf 141300197744817) (lf 141300197744817)) (lf 128108608430249) (lf 3375425)) (node (node (lf 101716705222793) (lf 1117024660258488360) (lf 101716705222793) (lf 101716705222793)) (node (lf 128657491853506) (lf 882802289357127728) (lf 128657491853506) (lf 128657491853506)) (lf 141303419363505) (lf 1116999920173121560))) (node (node (node (lf 4764803079) (lf 1135014320964337722) (lf 4764803079) (lf 4764803079)) (node (lf 93696104730989123072213014) (lf 792718200235491354) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 139103322218709) (lf 8781650085962545086532) (lf 139103322218709) (lf 139103322218709)) (lf 68727731888189)) (node (node (lf 14429642899) (lf 105564660170816) (lf 14429642899) (lf 14429642899)) (node (lf 139101174472891) (lf 1062958375723958342) (lf 139101174472891) (lf 139101174472891)) (lf 128108474425541) (lf 141304358969569)) (node (node (lf 15100797073) (lf 1026930676673052700) (lf 15100797073) (lf 15100797073)) (node (lf 1614019) (lf 8191246156226359771144) (lf 1614019) (lf 1614019)) (lf 16040960235) (lf 3424627)) (node (node (lf 128655344124066) (lf 963886880033259604) (lf 128655344124066) (lf 128655344124066)) (node (lf 786513) (lf 1062946276331094064) (lf 786513) (lf 786513)) (lf 2007219) (lf 1135014318951071772))) (node (node (node (lf 2684551177) (lf 126457260564582) (lf 2684551177) (lf 2684551177)) (node (lf 4362543157) (lf 891811144321777712) (lf 4362543157) (lf 4362543157)) (node (lf 69825364418591) (lf 8707854103567829532742) (lf 69825364418591) (lf 69825364418591)) (lf 141304224719085)) (node (node (lf 32437673631771) (lf 6641584554839210524696) (lf 32437673631771) (lf 32437673631771)) (node (lf 9298023808194401697948) (lf 135805256138832) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 61029808136231) (lf 9482770506747171700928)) (node (node (lf 1008911880251703440) (lf 7084360464600666636328) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 459414446226858050) (lf 8707863076682223829000) (lf 459414446226858050) (lf 459414446226858050)) (lf 139104396091621) (lf 3408255)) (node (node (lf 16040583343) (lf 139654084264062) (lf 16040583343) (lf 16040583343)) (node (lf 16443416773) (lf 7305793462074738245692) (lf 16443416773) (lf 16443416773)) (lf 8389566517) (lf 954870334661230632))) (node (node (node (lf 11678236816) (lf 1117010368419266646) (lf 11678236816) (lf 11678236816)) (node (lf 16711622825) (lf 990895278289027123) (lf 16711622825) (lf 16711622825)) (node (lf 1843297) (lf 1153042459476590672) (lf 1843297) (lf 1843297)) (lf 2089087)) (node (node (lf 6241624093) (lf 1117002668952191000) (lf 6241624093) (lf 6241624093)) (node (lf 12819325103) (lf 1112511168515915868) (lf 12819325103) (lf 12819325103)) (lf 1908841) (lf 3375413)) (node (node (lf 15503515811) (lf 954873083440300072) (lf 15503515811) (lf 15503515811)) (node (lf 110514207752328) (lf 1044919782925271066) (lf 110514207752328) (lf 110514207752328)) (lf 140203907735787) (lf 125357412974692)) (node (node (lf 132504104607919) (lf 8265105231896812109908) (lf 132504104607919) (lf 132504104607919)) (node (lf 6510272537) (lf 999902477678149692) (lf 6510272537) (lf 6510272537)) (lf 974935) (lf 125357413204068)))) (node (node (node (node (lf 1335431) (lf 131954483036212) (lf 1335431) (lf 1335431)) (node (lf 1482931) (lf 846751500763291656) (lf 1482931) (lf 1482931)) (node (lf 16846119067) (lf 999906875724660804) (lf 16846119067) (lf 16846119067)) (lf 16980599019)) (node (node (lf 810733705035399300) (lf 138554572824700) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 68723570860061) (lf 1044942877702815812) (lf 68723570860061) (lf 68723570860061)) (node (lf 15504007331) (lf 9445777922907221852254) (lf 15504007331) (lf 15504007331)) (lf 70927023808577)) (node (node (lf 12819095707) (lf 9150341751067296202780) (lf 12819095707) (lf 12819095707)) (node (lf 141300197728433) (lf 7305757404690416893960) (lf 141300197728433) (lf 141300197728433)) (lf 136904835899593) (lf 3547567)) (node (node (lf 1044936280432255142) (lf 837768498280611892) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 129757137707204) (lf 8707746005082144538672) (lf 129757137707204) (lf 129757137707204)) (lf 141303419314353) (lf 878300893853155356))) (node (node (node (lf 11208302727) (lf 963877535526600768) (lf 11208302727) (lf 11208302727)) (node (lf 1515671) (lf 84667764465690) (lf 1515671) (lf 1515671)) (node (lf 139103053717661) (lf 9445777908613570691140) (lf 139103053717661) (lf 139103053717661)) (lf 68727329366109)) (node (node (lf 7895918115861830975622) (lf 126457260146790) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 103916399599773) (lf 1153030368271532102) (lf 103916399599773) (lf 103916399599773)) (lf 134705812644037) (lf 141304358772929)) (node (node (lf 15100780697) (lf 9297915704756752678942) (lf 15100780697) (lf 15100780697)) (node (lf 1613893) (lf 990866690986868744) (lf 1613893) (lf 1613893)) (lf 16040943843) (lf 3424633)) (node (node (lf 130304812916909) (lf 1117009267364134996) (lf 130304812916909) (lf 130304812916909)) (node (lf 14430134419) (lf 8560280138883256778800) (lf 14430134419) (lf 14430134419)) (lf 2056403) (lf 109964250300446))) (node (node (node (lf 6198790635083801870468) (lf 139651400097918) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 4362543129) (lf 990888681219186736) (lf 4362543129) (lf 4362543129)) (node (lf 123710025195735) (lf 8707863110767084290118) (lf 123710025195735) (lf 123710025195735)) (lf 141304224653501)) (node (node (lf 405355854314045467) (lf 7895963151853741735960) (lf 405355854314045467) (lf 405355854314045467)) (node (lf 4362592303) (lf 135805524607056) (lf 4362592303) (lf 4362592303)) (lf 131407277777123) (lf 9482761497348356702400)) (node (node (lf 1368227) (lf 9371756729744811786280) (lf 1368227) (lf 1368227)) (node (lf 127008023060679) (lf 792718202181648410) (lf 127008023060679) (lf 127008023060679)) (lf 139104127590573) (lf 107212988088350)) (node (node (lf 1450033) (lf 1080981571198697536) (lf 1450033) (lf 1450033)) (node (lf 122609976631495) (lf 8560172059089269456956) (lf 122609976631495) (lf 122609976631495)) (lf 16712114389) (lf 1026927928699289640))) (node (node (node (lf 1450129) (lf 1035951072684589152) (lf 1450129) (lf 1450129)) (node (lf 11585104751533025091634) (lf 999902479355985980) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 6510338129) (lf 1153043558988234832) (lf 6510338129) (lf 6510338129)) (lf 141304358985967)) (node (node (lf 14832345243) (lf 8265105198911463276568) (lf 14832345243) (lf 14832345243)) (node (lf 17114325167) (lf 1062971565836959838) (lf 17114325167) (lf 17114325167)) (lf 66527500738601) (lf 3506485)) (node (node (lf 8486285992611741450374) (lf 131954818482216) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 127556839309448) (lf 8781641055673546145818) (lf 127556839309448) (lf 127556839309448)) (lf 131407411994799) (lf 136352529252472)) (node (node (lf 132503030833321) (lf 1080990368634028116) (lf 132503030833321) (lf 132503030833321)) (node (lf 8120868889) (lf 1153024867290447932) (lf 8120868889) (lf 8120868889)) (lf 2023639) (lf 136352529481848))))) (node (node (node (node (node (lf 286727) (lf 1008913530592428078) (lf 286727) (lf 286727)) (node (lf 132504104607913) (lf 1080990368768245846) (lf 132504104607913) (lf 132504104607913)) (node (lf 6241869907) (lf 9445732868219250393148) (lf 6241869907) (lf 6241869907)) (lf 141303956185273)) (node (node (lf 14161240211) (lf 1144037463741677664) (lf 14161240211) (lf 14161240211)) (node (lf 16845873339) (lf 1112497972765573188) (lf 16845873339) (lf 16845873339)) (node (lf 70925010313297) (lf 1153051255569743952) (lf 70925010313297) (lf 70925010313297)) (lf 140203773386943)) (node (node (lf 14832607389) (lf 1080989265095852056) (lf 14832607389) (lf 14832607389)) (node (lf 35738222010417) (lf 8117261021547782684680) (lf 35738222010417) (lf 35738222010417)) (lf 136904835916005) (lf 3473719)) (node (node (lf 7046832169) (lf 8265105207707556298792) (lf 7046832169) (lf 7046832169)) (node (lf 58280156708930) (lf 7231970450385677025328) (lf 58280156708930) (lf 58280156708930)) (lf 1144046262788341934) (lf 878307490654584856))) (node (node (node (lf 873787397950718084) (lf 109964250529850) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 11363716799950966136882) (lf 135798813491208) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 68725987057693) (lf 8191345268403510935620) (lf 68725987057693) (lf 68725987057693)) (lf 17114816699)) (node (node (lf 954862087519273092) (lf 1144052856904466556) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 288263915149099036) (lf 1112519962998456388) (lf 288263915149099036) (lf 288263915149099036)) (lf 64328745951333) (lf 70926620958785)) (node (node (lf 10671595665) (lf 864785696924631068) (lf 10671595665) (lf 10671595665)) (node (lf 17248559281) (lf 8117450172732132589576) (lf 17248559281) (lf 17248559281)) (lf 132506789159081) (lf 3359079)) (node (node (lf 12550791341) (lf 131953878990906) (lf 12550791341) (lf 12550791341)) (node (lf 7449731143) (lf 8191246178216592326704) (lf 7449731143) (lf 7449731143)) (lf 1153054011597586608) (lf 963877533110681628))) (node (node (node (lf 13355901063) (lf 1116999922857476160) (lf 13355901063) (lf 13355901063)) (node (lf 1564839) (lf 1071941381091909658) (lf 1564839) (lf 1564839)) (node (lf 9298154428528259072156) (lf 999907975236288582) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 114852565098911132447113276)) (node (node (lf 1253527) (lf 131956428898400) (lf 1253527) (lf 1253527)) (node (lf 139101174472877) (lf 135804450734160) (lf 139101174472877) (lf 139101174472877)) (lf 1099005867797004484) (lf 141304224686273)) (node (node (lf 15100747921) (lf 864785697729937448) (lf 15100747921) (lf 15100747921)) (node (lf 125907571875973) (lf 1152996279988125704) (lf 125907571875973) (lf 125907571875973)) (lf 1941613) (lf 3391869)) (node (node (lf 1450159) (lf 1117015864433901664) (lf 1450159) (lf 1450159)) (node (lf 7852499029) (lf 8707863098672456384560) (lf 7852499029) (lf 7852499029)) (lf 9224480056518695862450) (lf 1144021518340046878))) (node (node (node (lf 7379454317793767399556) (lf 131955624009812) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 12416622761) (lf 882808893070671932) (lf 12416622761) (lf 12416622761)) (node (lf 140202699612319) (lf 9445777909713082318918) (lf 140202699612319) (lf 140202699612319)) (lf 139104127525053)) (node (node (lf 837756402579759250) (lf 1008900884732313624) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 8523341883) (lf 140746078945331) (lf 8523341883) (lf 8523341883)) (lf 131407143526599) (lf 3375385)) (node (node (lf 6711312418) (lf 9371783751342576058408) (lf 6711312418) (lf 6711312418)) (node (lf 8486466154191170060422) (lf 8191237158922709663770) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 9298226494919463764140) (lf 107214464483380)) (node (node (lf 4295368750) (lf 1026938376207237206) (lf 4295368750) (lf 4295368750)) (node (lf 1108003719927611542) (lf 8117459208518689669180) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 16443547861) (lf 1135014319756378152)))) (node (node (node (node (lf 548899) (lf 1116999921649516590) (lf 548899) (lf 548899)) (node (lf 8855234388183685070992) (lf 1144046261780856928) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14832853203) (lf 891820483728162884) (lf 14832853203) (lf 14832853203)) (lf 1121531563521933496)) (node (node (lf 10537345157) (lf 1135032463510175844) (lf 10537345157) (lf 10537345157)) (node (lf 9224227824150620029082) (lf 135802840023108) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 17248821471) (lf 8781650099156684619868) (lf 17248821471) (lf 17248821471)) (lf 9445881518900173848766)) (node (node (lf 1302683) (lf 6641584557038233780252) (lf 1302683) (lf 1302683)) (node (lf 11806492703664705568816) (lf 9445426594857286320136) (lf 11806492703664705568816) (lf 11806492703664705568816)) (lf 132506789404873) (lf 3440955)) (node (node (lf 97318121824393) (lf 9298167911833444024360) (lf 97318121824393) (lf 97318121824393)) (node (lf 1794243) (lf 8191201142220318539824) (lf 1794243) (lf 1794243)) (lf 132507192107185) (lf 1008913529116033048))) (node (node (node (lf 1105927) (lf 131953878130746) (lf 1105927) (lf 1105927)) (node (lf 516153) (lf 1071955126732570632) (lf 516153) (lf 516153)) (node (lf 558499136593936412) (lf 9445723865418042146884) (lf 558499136593936412) (lf 558499136593936412)) (lf 2072701)) (node (node (lf 2080563219) (lf 131952670801960) (lf 2080563219) (lf 2080563219)) (node (lf 106115557187765) (lf 135802974240838) (lf 106115557187765) (lf 106115557187765)) (lf 7315693637) (lf 141304359002337)) (node (node (lf 12953313433) (lf 1135001674567352348) (lf 12953313433) (lf 12953313433)) (node (lf 581699) (lf 8781532959386884407304) (lf 581699) (lf 581699)) (lf 1925227) (lf 3482023)) (node (node (lf 128654538801314) (lf 16107765932) (lf 128654538801314) (lf 128654538801314)) (node (lf 663630) (lf 990888681219424304) (lf 663630) (lf 663630)) (lf 2056437) (lf 131951864864796))) (node (node (node (lf 1610686470) (lf 117661167542358) (lf 1610686470) (lf 1610686470)) (node (lf 2023591) (lf 1112492473865175088) (lf 2023591) (lf 2023591)) (node (lf 53332690001951) (lf 1153030364848586822) (lf 53332690001951) (lf 53332690001951)) (lf 139105067180253)) (node (node (lf 1515673) (lf 138554572406908) (lf 1515673) (lf 1515673)) (node (lf 139100905906333) (lf 135804584968272) (lf 139100905906333) (lf 139100905906333)) (lf 61029942616135) (lf 141303956119745)) (node (node (lf 1008893188419813520) (lf 131952939434024) (lf 1008893188419813520) (lf 1008893188419813520)) (node (lf 8412670170696942895236) (lf 8781641045777941495816) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 8322392164) (lf 3539325)) (node (node (lf 1433767) (lf 1144040760733057126) (lf 1433767) (lf 1433767)) (node (lf 134705007206597) (lf 8781695110963702595632) (lf 134705007206597) (lf 134705007206597)) (lf 8121131061) (lf 878304193193394216))) (node (node (node (lf 95668115996806) (lf 1026938375871692886) (lf 95668115996806) (lf 95668115996806)) (node (lf 12953526425) (lf 103366106153020) (lf 12953526425) (lf 12953526425)) (node (lf 1144037465621479582) (lf 1044956066809086032) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 9445872513899808129212)) (node (node (lf 1286173) (lf 963880281621315608) (lf 1286173) (lf 1286173)) (node (lf 12953575599) (lf 999920069864292403) (lf 12953575599) (lf 12953575599)) (lf 9076843046387410583718) (lf 3490079)) (node (node (lf 6912598055) (lf 9150449844055423057960) (lf 6912598055) (lf 6912598055)) (node (lf 128106595147913) (lf 8781541976481743814682) (lf 128106595147913) (lf 128106595147913)) (lf 567514583058399310) (lf 116561319952468)) (node (node (lf 132503030849709) (lf 136355549610104) (lf 132503030849709) (lf 132503030849709)) (node (lf 8120885333) (lf 8781541995173441486908) (lf 8120885333) (lf 8120885333)) (lf 991351) (lf 107215270019136)))) (node (node (node (node (lf 1335429) (lf 963877534721294388) (lf 1335429) (lf 1335429)) (node (lf 483379) (lf 693629112828510216) (lf 483379) (lf 483379)) (node (lf 16846151899) (lf 8781541999571487998020) (lf 16846151899) (lf 16846151899)) (lf 8389615675)) (node (node (lf 14295441541) (lf 1135033563021803622) (lf 14295441541) (lf 14295441541)) (node (lf 68723839311931) (lf 999906881429028932) (lf 68723839311931) (lf 68723839311931)) (node (lf 15504023779) (lf 9445804943405474496604) (lf 15504023779) (lf 15504023779)) (lf 70927023841377)) (node (node (lf 1826975) (lf 7895963154052764991516) (lf 1826975) (lf 1826975)) (node (lf 17248559295) (lf 8117360100739585015816) (lf 17248559295) (lf 17248559295)) (lf 136905372803301) (lf 3408193)) (node (node (lf 128105521225897) (lf 9298275998224501112872) (lf 128105521225897) (lf 128105521225897)) (node (lf 14832738501) (lf 8117450194722365145136) (lf 14832738501) (lf 14832738501)) (lf 141303419347177) (lf 1135014318682636312))) (node (node (node (lf 9666409167489918369799) (lf 1144021520219095098) (lf 9666409167489918369799) (lf 9666409167489918369799)) (node (lf 1515699) (lf 846761396367941658) (lf 1515699) (lf 1515699)) (node (lf 123709890928797) (lf 9445732872617296904260) (lf 123709890928797) (lf 123709890928797)) (lf 70926889492573)) (node (node (lf 10671546503) (lf 16107536528) (lf 10671546503) (lf 10671546503)) (node (lf 103916399665325) (lf 1071965570347876403) (lf 103916399665325) (lf 103916399665325)) (lf 130307497681093) (lf 141304358969537)) (node (node (lf 15101075615) (lf 1080981568782778396) (lf 15101075615) (lf 15101075615)) (node (lf 1630403) (lf 8707754990291166740488) (lf 1630403) (lf 1630403)) (lf 15906726115) (lf 3539315)) (node (node (lf 12685025453) (lf 1008922876307046484) (lf 12685025453) (lf 12685025453)) (node (lf 5839167571) (lf 1071953475720052784) (lf 5839167571) (lf 5839167571)) (lf 2056439) (lf 1144021518205829148))) (node (node (node (lf 110511187435657) (lf 16107765955) (lf 110511187435657) (lf 110511187435657)) (node (lf 3825639449) (lf 96762392371248) (lf 3825639449) (lf 3825639449)) (node (lf 4649011904371877396558) (lf 8781641079862801956934) (lf 4649011904371877396558) (lf 4649011904371877396558)) (lf 141304224719069)) (node (node (lf 50031738724379) (lf 6862945483724127797272) (lf 50031738724379) (lf 50031738724379)) (node (lf 9298023808194401632412) (lf 129749620490291) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 108203214782563847118798886) (lf 9482770506747171569856)) (node (node (lf 1008911880117485712) (lf 8264952085320225423400) (lf 1008911880117485712) (lf 1008911880117485712)) (node (lf 387352453672615942) (lf 8781650052977196253192) (lf 387352453672615942) (lf 387352453672615942)) (lf 132507057823917) (lf 3539327)) (node (node (lf 1958063) (lf 1080969475765305396) (lf 1958063) (lf 1958063)) (node (lf 1098999269653364932) (lf 882808886426894396) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 7852564533) (lf 963877533915988008))) (node (node (node (lf 11678236806) (lf 1135024766928781398) (lf 11678236806) (lf 11678236806)) (node (lf 16711622809) (lf 990895284127760444) (lf 16711622809) (lf 16711622809)) (node (lf 6510338141) (lf 1044957166320730192) (lf 6510338141) (lf 6510338141)) (lf 70927023726687)) (node (node (lf 1279072875734867994) (lf 7896161310237346398232) (lf 1279072875734867994) (lf 1279072875734867994)) (node (lf 12819325087) (lf 1071977669606621276) (lf 12819325087) (lf 12819325087)) (lf 66527500755045) (lf 3391797)) (node (node (lf 11745419399) (lf 963880282695057448) (lf 11745419399) (lf 11745419399)) (node (lf 1044945627757707400) (lf 1062934181703188506) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 140203907735783) (lf 126456924602470)) (node (node (lf 132503030849681) (lf 1080981572540874836) (lf 132503030849681) (lf 132503030849681)) (node (lf 8120885273) (lf 1044938474622943292) (lf 8120885273) (lf 8120885273)) (lf 2040055) (lf 126456924831846)))) (node (node (node (node (lf 1597575) (lf 1116999922052169780) (lf 1597575) (lf 1597575)) (node (lf 1532083) (lf 846775145363636232) (lf 1532083) (lf 1532083)) (node (lf 9224371956933029675162) (lf 1044942872669454404) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 16980599003)) (node (node (lf 954848893111255172) (lf 139654083887171) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 35738221977629) (lf 1112516664463523908) (lf 35738221977629) (lf 35738221977629)) (node (lf 8634112179769926238370) (lf 8781713150650979549278) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 70927023611969)) (node (node (lf 14966579355) (lf 9297915703657241051164) (lf 14966579355) (lf 14966579355)) (node (lf 17248559293) (lf 846751502105542664) (lf 17248559293) (lf 17248559293)) (lf 136904835899561) (lf 3514795)) (node (node (lf 1044931881915957384) (lf 864790096044884020) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 5436465223) (lf 8781532981377116962864) (lf 5436465223) (lf 5436465223)) (lf 1153054011731837160) (lf 878304192388087836))) (node (node (node (lf 13355786375) (lf 1008913531800387648) (lf 13355786375) (lf 13355786375)) (node (lf 2023609) (lf 98416626106394) (lf 2023609) (lf 2023609)) (node (lf 9298167940976811344076) (lf 8781713136357328388164) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 68726792364093)) (node (node (lf 1253401) (lf 16107765904) (lf 1253401) (lf 1253401)) (node (lf 139100906021021) (lf 1153057307581481030) (lf 139100906021021) (lf 139100906021021)) (lf 134706081079493) (lf 141304224751857)) (node (node (lf 12953297041) (lf 1080981568916996126) (lf 12953297041) (lf 12953297041)) (node (lf 5637709890) (lf 999873890375827464) (lf 5637709890) (lf 5637709890)) (lf 16846282987) (lf 3449251)) (node (node (lf 129754989985965) (lf 1035945573582946390) (lf 129754989985965) (lf 129754989985965)) (node (lf 8043744303020015894674) (lf 8707854091473201627184) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 2056371) (lf 963877533244899358))) (node (node (node (lf 7379382255801213173892) (lf 963886881576763476) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8120705081) (lf 990890336124108848) (lf 8120705081) (lf 8120705081)) (node (lf 140202833862871) (lf 8781650087062056714310) (lf 140202833862871) (lf 140202833862871)) (lf 141304224522429)) (node (node (lf 405355854179819538) (lf 8264898033328603856920) (lf 405355854179819538) (lf 405355854179819538)) (node (lf 4362592287) (lf 130849266335795) (lf 4362592287) (lf 4362592287)) (lf 128108608643271) (lf 3416479)) (node (node (lf 1859747) (lf 7084387486198430908456) (lf 1859747) (lf 1859747)) (node (lf 127008023044231) (lf 7231970438291049119770) (lf 127008023044231) (lf 127008023044231)) (lf 9298240007368016167116) (lf 107213659177000)) (node (node (lf 35737416622121) (lf 1135039060378615872) (lf 35737416622121) (lf 35737416622121)) (node (lf 118211661586583) (lf 8707746011679214305340) (lf 118211661586583) (lf 118211661586583)) (lf 16712114357) (lf 1035935127954047016))) (node (node (node (lf 1204243) (lf 131956428505155) (lf 1204243) (lf 1204243)) (node (lf 94905178124558541550665754) (lf 1062952878165819452) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8657838175) (lf 1062977062656868432) (lf 8657838175) (lf 8657838175)) (lf 141304358985951)) (node (node (lf 12684861595) (lf 1080981568514342936) (lf 12684861595) (lf 12684861595)) (node (lf 17114325151) (lf 1071986465699643500) (lf 17114325151) (lf 17114325151)) (lf 57731206381608) (lf 3522869)) (node (node (lf 1384489) (lf 7896161319033439420456) (lf 1384489) (lf 1384489)) (node (lf 647235) (lf 8560289133987883630618) (lf 647235) (lf 647235)) (lf 140203773452463) (lf 138551552508028)) (node (node (lf 106114751766673) (lf 1117024663211278420) (lf 106114751766673) (lf 106114751766673)) (node (lf 8120967193) (lf 8707854098070271393852) (lf 8120967193) (lf 8120967193)) (lf 2039929) (lf 138551552737404))))) (node (node (node (node (node (lf 548871) (lf 1026927929101942830) (lf 548871) (lf 548871)) (node (lf 132504104607889) (lf 1117024663345496150) (lf 132504104607889) (lf 132504104607889)) (node (lf 6241869851) (lf 8707908141265799938108) (lf 6241869851) (lf 6241869851)) (lf 1153058410315284712)) (node (node (lf 10537345171) (lf 1035953271707844708) (lf 10537345171) (lf 10537345171)) (node (lf 138001394393243) (lf 107757508788275) (lf 138001394393243) (lf 138001394393243)) (node (lf 8657838161) (lf 1153052355081388112) (lf 8657838161) (lf 8657838161)) (lf 9445881521099734106334)) (node (node (lf 1302559) (lf 1080990364607496216) (lf 1302559) (lf 1302559)) (node (lf 70922862567473) (lf 8191047997842755108872) (lf 70922862567473) (lf 70922862567473)) (lf 128108608659657) (lf 3522871)) (node (node (lf 7046766601) (lf 9150548923247225389096) (lf 7046766601) (lf 7046766601)) (node (lf 1679555) (lf 7305757426680649449520) (lf 1679555) (lf 1679555)) (lf 1144045712696983726) (lf 109964250251288))) (node (node (node (lf 1122437) (lf 1008913531397734458) (lf 1122437) (lf 1122437)) (node (lf 12685090997) (lf 990866690986631176) (lf 12685090997) (lf 12685090997)) (node (lf 68725718556701) (lf 8560280149878373056580) (lf 68725718556701) (lf 68725718556701)) (lf 16846250171)) (node (node (lf 2080579607) (lf 1008889889079164952) (lf 2080579607) (lf 2080579607)) (node (lf 558481542260146228) (lf 108857020432435) (lf 558481542260146228) (lf 558481542260146228)) (lf 59930430971973) (lf 581033629217194048)) (node (node (lf 12953313437) (lf 109962706780188) (lf 12953313437) (lf 12953313437)) (node (lf 9445602264933595545776) (lf 8191237149027105013768) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 136904835670185) (lf 3408231)) (node (node (lf 15772016813) (lf 1135009372222488634) (lf 15772016813) (lf 15772016813)) (node (lf 7449862223) (lf 8560181059691454447664) (lf 7449862223) (lf 7449862223)) (lf 958515) (lf 1008913529384468508))) (node (node (node (lf 13356032135) (lf 1135014321366990912) (lf 13356032135) (lf 13356032135)) (node (lf 1564823) (lf 1153006175592538138) (lf 1564823) (lf 1564823)) (node (lf 9298167940976408625308) (lf 1044943972181082182) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 141304224768237)) (node (node (lf 10268893321) (lf 1117015862554853472) (lf 10268893321) (lf 10268893321)) (node (lf 103915996946589) (lf 122052099571763) (lf 103915996946589) (lf 103915996946589)) (lf 1099008066820260036) (lf 141304224555201)) (node (node (lf 15101075609) (lf 109962706878504) (lf 15101075609) (lf 15101075609)) (node (lf 8412670172896167502018) (lf 8191345235418162102280) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 68726792478821) (lf 3416479)) (node (node (lf 16040468655) (lf 1035953270164340836) (lf 16040468655) (lf 16040468655)) (node (lf 121510330785989) (lf 8781650074967428808752) (lf 121510330785989) (lf 121510330785989)) (lf 2007157) (lf 107213927809064))) (node (node (node (lf 10671497351) (lf 1117009268907638868) (lf 10671497351) (lf 10671497351)) (node (lf 12416622745) (lf 1112496872717058108) (lf 12416622745) (lf 12416622745)) (node (lf 140202699579551) (lf 8781713137456840015942) (lf 140202699579551) (lf 140202699579551)) (lf 9445872513900345131228)) (node (node (lf 981871590655615122) (lf 1035922482496585752) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 8523341871) (lf 140749501890640) (lf 8523341871) (lf 8523341871)) (lf 131407143297191) (lf 3490077)) (node (node (lf 6711312424) (lf 900825489865179176) (lf 6711312424) (lf 6711312424)) (node (lf 1035945575395639430) (lf 8560172040397571784730) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 9298240007367613317292) (lf 107214867136570)) (node (node (lf 4295368744) (lf 1117010368754810966) (lf 4295368744) (lf 4295368744)) (node (lf 1108007568553853078) (lf 8191246184813662093372) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 16443547829) (lf 1144021519011135528)))) (node (node (node (node (lf 36286165565446) (lf 1135014320159031342) (lf 36286165565446) (lf 36286165565446)) (node (lf 8855301943827497320592) (lf 1117024664285020260) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 16846135515) (lf 8191246189211708604484) (lf 16846135515) (lf 16846135515)) (lf 1153058410315186360)) (node (node (lf 12147990681) (lf 1144039662764933220) (lf 12147990681) (lf 12147990681)) (node (lf 1548349) (lf 990899682174271556) (lf 1548349) (lf 1548349)) (node (lf 17248821469) (lf 9445732885811436437596) (lf 17248821469) (lf 17248821469)) (lf 9408965512754617893054)) (node (node (lf 14966579355) (lf 6862945485923151052828) (lf 14966579355) (lf 14966579355)) (node (lf 12953575613) (lf 7231916385199915925512) (lf 12953575613) (lf 12953575613)) (lf 132506789404841) (lf 3506491)) (node (node (lf 128104984289447) (lf 9371954888128416448552) (lf 128104984289447) (lf 128104984289447)) (node (lf 1925315) (lf 8781496952580097933360) (lf 1925315) (lf 1925315)) (lf 141303419363561) (lf 1035935126880305176))) (node (node (node (lf 1543577607) (lf 131954483085370) (lf 1543577607) (lf 1543577607)) (node (lf 417831) (lf 1112519958971924488) (lf 417831) (lf 417831)) (node (lf 558497487125119004) (lf 8560289157077627813956) (lf 558497487125119004) (lf 558497487125119004)) (lf 70926889607277)) (node (node (lf 5838725143) (lf 98967590404148) (lf 5838725143) (lf 5838725143)) (node (lf 106115557187757) (lf 999907980940656710) (lf 106115557187757) (lf 106115557187757)) (lf 107598678076773038304280644) (lf 141304359002305)) (node (node (lf 15100797081) (lf 8265006121918684200988) (lf 15100797081) (lf 15100797081)) (node (lf 680003) (lf 891787498379329544) (lf 680003) (lf 680003)) (lf 7449976939) (lf 3359091)) (node (node (lf 128655344124076) (lf 136352865026168) (lf 128655344124076) (lf 128655344124076)) (node (lf 6443114574) (lf 999895880608383024) (lf 6443114574) (lf 6443114574)) (lf 2007267) (lf 131954482839580))) (node (node (node (lf 2684428294) (lf 123158725681248) (lf 2684428294) (lf 2684428294)) (node (lf 9076653869361316282518) (lf 882803945067020336) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 69825498701855) (lf 8191345269503022563398) (lf 69825498701855) (lf 69825498701855)) (lf 139105067180221)) (node (node (lf 12416393353) (lf 139654084034686) (lf 12416393353) (lf 12416393353)) (node (lf 7084401006900703232156) (lf 127550328799283) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 61029942616103) (lf 141303419248833)) (node (node (lf 1008911880251736216) (lf 1116987276863143976) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 8412670172895966150788) (lf 9445723832432693313544) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 139104396091627) (lf 3359103)) (node (node (lf 16040452263) (lf 136355549380728) (lf 16040452263) (lf 16040452263)) (node (lf 14832804037) (lf 8781713125362212110384) (lf 14832804037) (lf 14832804037)) (lf 8389566565) (lf 878307491728326696))) (node (node (node (lf 10604380294) (lf 1035945575126450262) (lf 10604380294) (lf 10604380294)) (node (lf 16711688377) (lf 103362079621180) (lf 16711688377) (lf 16711688377)) (node (lf 1144037465621446814) (lf 1062970465587003472) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 9335178535360133824700)) (node (node (lf 4093878299) (lf 1008916277895102488) (lf 4093878299) (lf 4093878299)) (node (lf 12953575583) (lf 999920075568562268) (lf 12953575583) (lf 12953575583)) (lf 9076870068535266164902) (lf 3440943)) (node (node (lf 11745435815) (lf 9298023796645367906344) (lf 11745435815) (lf 11745435815)) (node (lf 128106595131529) (lf 990876586591518746) (lf 128106595131529) (lf 128106595131529)) (lf 499957839600140334) (lf 117660831580246)) (node (node (lf 106114751783081) (lf 138554572865660) (lf 106114751783081) (lf 106114751783081)) (node (lf 5839167513) (lf 9445624781828193304636) (lf 5839167513) (lf 5839167513)) (lf 1040503) (lf 13423370412)))) (node (node (node (node (lf 1597573) (lf 1008913530995081268) (lf 1597573) (lf 1597573)) (node (lf 417827) (lf 806229004821676040) (lf 417827) (lf 417827)) (node (lf 14967070875) (lf 9445624786226239815748) (lf 14967070875) (lf 14967070875)) (lf 8523833403)) (node (node (lf 14295670937) (lf 1144040762276560998) (lf 14295670937) (lf 14295670937)) (node (lf 33539064504349) (lf 999906877402497092) (lf 33539064504349) (lf 33539064504349)) (node (lf 15772459235) (lf 8707908159957497610334) (lf 15772459235) (lf 15772459235)) (lf 70927023841345)) (node (node (lf 14966841503) (lf 8264898035527627112476) (lf 14966841503) (lf 14966841503)) (node (lf 12953559225) (lf 8781442887394336833544) (lf 12953559225) (lf 12953559225)) (lf 132506789388489) (lf 3440961)) (node (node (lf 128105521160329) (lf 9372062974519473537064) (lf 128105521160329) (lf 128105521160329)) (node (lf 15906480325) (lf 8191237171017337569328) (lf 15906480325) (lf 15906480325)) (lf 132507057856689) (lf 878294296783290396))) (node (node (node (lf 1122439) (lf 109964250579008) (lf 1122439) (lf 1122439)) (node (lf 1564857) (lf 846775146571595802) (lf 1564857) (lf 1564857)) (node (lf 139103322218653) (lf 8707908145663846449220) (lf 139103322218653) (lf 139103322218653)) (lf 70926889492541)) (node (node (lf 14429708439) (lf 131954281414720) (lf 14429708439) (lf 14429708439)) (node (lf 103916399665309) (lf 1071965574978715718) (lf 103916399665309) (lf 103916399665309)) (lf 134706081112293) (lf 141304358904033)) (node (node (lf 10537345169) (lf 1117024659453181980) (lf 10537345169) (lf 10537345169)) (node (lf 1728707) (lf 8781541966586139164680) (lf 1728707) (lf 1728707)) (lf 16846266603) (lf 3375481)) (node (node (lf 15906250925) (lf 1035944474071318612) (lf 15906250925) (lf 15906250925)) (node (lf 14430150867) (lf 1153018270220681264) (lf 14430150867) (lf 14430150867)) (lf 2023603) (lf 878294296917508126))) (node (node (node (lf 110512261177481) (lf 136352865214584) (lf 110512261177481) (lf 110512261177481)) (node (lf 8120639541) (lf 98418102501424) (lf 8120639541) (lf 8120639541)) (node (lf 3542202753600629358622) (lf 9445723866517553774662) (lf 3542202753600629358622) (lf 3542202753600629358622)) (lf 141304224719037)) (node (node (lf 261225272941174802) (lf 900812294651707416) (lf 261225272941174802) (lf 261225272941174802)) (node (lf 9298023808193998979228) (lf 129754385449040) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 108203214755541699262988326) (lf 9482770506746634698944)) (node (node (lf 1335331) (lf 9150395800859894513704) (lf 1335331) (lf 1335331)) (node (lf 459410047710543878) (lf 8707908112678497615880) (lf 459410047710543878) (lf 459410047710543878)) (lf 139104396091565) (lf 107212585435160)) (node (node (lf 16040452263) (lf 1080969476167958586) (lf 16040452263) (lf 16040452263)) (node (lf 1761367) (lf 8117450201319434911804) (lf 1761367) (lf 1761367)) (lf 16980582645) (lf 1008898681950724136))) (node (node (node (lf 1187977) (lf 1144031966183538774) (lf 1187977) (lf 1187977)) (node (lf 9150449853405299277976) (lf 1112510066856788028) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 53332690051153) (lf 1062971565098647632) (lf 53332690051153) (lf 53332690051153)) (lf 115457138711704186634747966)) (node (node (lf 1286299) (lf 8265096191712208519192) (lf 1286299) (lf 1286299)) (node (lf 17114325179) (lf 1062971565098647603) (lf 17114325179) (lf 17114325179)) (lf 57731273498665) (lf 3424565)) (node (node (lf 15503581351) (lf 1008916278968844328) (lf 15503581351) (lf 15503581351)) (node (lf 1044945627757707400) (lf 1071941381092147226) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 132507192058031) (lf 16107307075)) (node (node (lf 106114751766697) (lf 9150548947436481200212) (lf 106114751766697) (lf 106114751766697)) (node (lf 8120967253) (lf 1062952873400860732) (lf 8120967253) (lf 8120967253)) (lf 2089207) (lf 16107536451)))) (node (node (node (node (lf 1335443) (lf 1135014320561684532) (lf 1335443) (lf 1335443)) (node (lf 1466531) (lf 891811141637423112) (lf 1466531) (lf 1466531)) (node (lf 1810525) (lf 1062957271447371844) (lf 1810525) (lf 1810525)) (lf 16980598971)) (node (node (lf 954862087519273106) (lf 139654084452478) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 68723839311925) (lf 1062957276212330564) (lf 68723839311925) (lf 68723839311925)) (node (lf 1876069) (lf 9445804944504986124382) (lf 1876069) (lf 1876069)) (lf 70926889590881)) (node (node (lf 14966579351) (lf 9371702679952213475356) (lf 14966579351) (lf 14966579351)) (node (lf 12953526449) (lf 8191201120230085984264) (lf 12953526449) (lf 12953526449)) (lf 128108474212521) (lf 3375461)) (node (node (lf 8560118009301034123400) (lf 131953476337716) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 6376005711) (lf 9445615768031868780592) (lf 6376005711) (lf 6376005711)) (lf 1085498367919587504) (lf 878307490923020316))) (node (node (node (lf 1237127) (lf 1026927930309902400) (lf 1237127) (lf 1237127)) (node (lf 1564851) (lf 135800021450778) (lf 1564851) (lf 1564851)) (node (lf 8265136760400524181660) (lf 9445795923012080205892) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 114852675792889672658419804)) (node (node (lf 1677910025) (lf 136352864796792) (lf 1677910025) (lf 1677910025)) (node (lf 106115557138605) (lf 120952453726259) (lf 106115557138605) (lf 106115557138605)) (lf 9003074085041039229124) (lf 141304224751841)) (node (node (lf 15100780689) (lf 1144046257351671838) (lf 15100780689) (lf 15100780689)) (node (lf 6711451714) (lf 1044909887320621064) (lf 6711451714) (lf 6711451714)) (lf 1958123) (lf 3473785)) (node (node (lf 1433647) (lf 131955758039126) (lf 1433647) (lf 1433647)) (node (lf 1744981) (lf 8781641067768174051376) (lf 1744981) (lf 1744981)) (lf 1859795) (lf 1008913529518686238))) (node (node (node (lf 7379454313395251101828) (lf 1008922877850550356) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8120639529) (lf 999895880608145456) (lf 8120639529) (lf 8120639529)) (node (lf 123710025162911) (lf 9445732873716808532038) (lf 123710025162911) (lf 123710025162911)) (lf 139104664527069)) (node (node (lf 405355854314037266) (lf 1080956279746527256) (lf 405355854314037266) (lf 405355854314037266)) (node (lf 8523358271) (lf 130853897093200) (lf 8523358271) (lf 8523358271)) (lf 131407277777095) (lf 3547567)) (node (node (lf 6778429481) (lf 8264979106917989695528) (lf 6778429481) (lf 6778429481)) (node (lf 1035945575462789314) (lf 846761397710192666) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 9298240007368016167084) (lf 11543904323)) (node (node (lf 35187660800040) (lf 1144046259633373248) (lf 35187660800040) (lf 35187660800040)) (node (lf 122609976533143) (lf 8781532987974186729532) (lf 122609976533143) (lf 122609976533143)) (lf 16980549861) (lf 131954482937896))) (node (node (node (lf 1237139) (lf 131956429316192) (lf 1237139) (lf 1237139)) (node (lf 12819341499) (lf 1112518862949941308) (lf 12819341499) (lf 12819341499)) (node (lf 70925010329681) (lf 1071984262045827152) (lf 70925010329681) (lf 70925010329681)) (lf 141304358887647)) (node (node (lf 1548445) (lf 9150548914451132366872) (lf 1548445) (lf 1548445)) (node (lf 1581121) (lf 1112519965682810988) (lf 1581121) (lf 1581121)) (lf 65977744932904) (lf 3359031)) (node (node (lf 26940786663433) (lf 8265096200508301541416) (lf 26940786663433) (lf 26940786663433)) (node (lf 745551) (lf 8707863086577828479002) (lf 745551) (lf 745551)) (lf 1144046262788374758) (lf 139651064135806)) (node (node (lf 132504104607917) (lf 1080987070233313366) (lf 132504104607917) (lf 132504104607917)) (node (lf 65977140822100) (lf 8781641074365243818044) (lf 65977140822100) (lf 65977140822100)) (lf 8658034793) (lf 139651064365182))))) (node (node (node (node (node (lf 286739) (lf 1035935128356700206) (lf 286739) (lf 286739)) (node (lf 7084346957107568115856) (lf 1144046261109768278) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 6376087579) (lf 8781713131959281877052) (lf 6376087579) (lf 6376087579)) (lf 9445854497302812360888)) (node (node (lf 12147957907) (lf 131956697751652) (lf 12147957907) (lf 12147957907)) (node (lf 12819325083) (lf 107764152664132) (lf 12819325083) (lf 12819325083)) (node (lf 141302345490653) (lf 8560289170271767347292) (lf 141302345490653) (lf 141302345490653)) (lf 9445881521099734106302)) (node (node (lf 10551960982613777399830) (lf 1117024659184746520) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 96718788228421268288241712) (lf 8559982879317617229832) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 128108608659625) (lf 3359035)) (node (node (lf 31339370061833) (lf 1080987067146305576) (lf 31339370061833) (lf 31339370061833)) (node (lf 1794253) (lf 846773492338098224) (lf 1794253) (lf 1794253)) (lf 132507192107241) (lf 954870333587488792))) (node (node (node (lf 13221568645) (lf 1026927929907249210) (lf 13221568645) (lf 13221568645)) (node (lf 16443220149) (lf 1044909887320383496) (lf 16443220149) (lf 16443220149)) (node (lf 558499136593936468) (lf 8707854102468317904964) (lf 558499136593936468) (lf 558499136593936468)) (lf 16846119099)) (node (node (lf 1677910023) (lf 963856091828633628) (lf 1677910023) (lf 1677910023)) (node (lf 558481542260146204) (lf 108863664291910) (lf 558481542260146204) (lf 558481542260146204)) (lf 7315726437) (lf 141304359002361)) (node (node (lf 15100797085) (lf 1008900885000749084) (lf 15100797085) (lf 15100797085)) (node (lf 1597507) (lf 8560172030501967134728) (lf 1597507) (lf 1597507)) (lf 9150666052579048063144) (lf 3457383)) (node (node (lf 12550791331) (lf 109964049088576) (lf 12550791331) (lf 12550791331)) (node (lf 6443114574) (lf 8707755012281399296048) (lf 6443114574) (lf 6443114574)) (lf 1007667) (lf 1026927927893983260))) (node (node (node (lf 1122313) (lf 1144021520621748288) (lf 1122313) (lf 1122313)) (node (lf 2023615) (lf 846773490995847216) (lf 2023615) (lf 2023615)) (node (lf 1826911) (lf 1062958370958999622) (lf 1826911) (lf 1826911)) (lf 141304224768221)) (node (node (lf 10268893321) (lf 131956697333860) (lf 10268893321) (lf 10268893321)) (node (lf 139100905971885) (lf 122057803939920) (lf 139100905971885) (lf 139100905971885)) (lf 1099008067021611204) (lf 141303956250849)) (node (node (lf 15101075601) (lf 1008900885806055464) (lf 15101075601) (lf 15101075601)) (node (lf 7822338331541218279556) (lf 8560280116893024223240) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 7315734628) (lf 3441021)) (node (node (lf 11879702695) (lf 131956697563236) (lf 11879702695) (lf 11879702695)) (node (lf 14832804051) (lf 9445732861622180626480) (lf 14832804051) (lf 14832804051)) (lf 8389599349) (lf 878297596123529256))) (node (node (node (lf 11745239175) (lf 1135023667417153620) (lf 11745239175) (lf 11745239175)) (node (lf 16711622837) (lf 891816092325429308) (lf 16711622837) (lf 16711622837)) (node (lf 1144037465621479638) (lf 9445795924111591833670) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 9445872513900345131196)) (node (node (lf 981886983952629915) (lf 131952939302936) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 8523341855) (lf 140746079264848) (lf 8523341855) (lf 8523341855)) (lf 9076870068535266394310) (lf 3359007)) (node (node (lf 1368103) (lf 7822284270745919422504) (lf 1368103) (lf 1368103)) (node (lf 128106595147973) (lf 891797393983979546) (lf 128106595147973) (lf 128106595147973)) (lf 1957999) (lf 107215269789760)) (node (node (lf 106114751783085) (lf 1026943873765376096) (lf 106114751783085) (lf 106114751783085)) (node (lf 9076798001593970114710) (lf 8560181066288524214332) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 16443416757) (lf 107214062059566)))) (node (node (node (node (lf 1106053) (lf 878307492533633076) (lf 1106053) (lf 1106053)) (node (lf 8855301943827497287824) (lf 1117024664419237990) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 14832853147) (lf 8560181070686570725444) (lf 14832853147) (lf 14832853147)) (lf 2056315)) (node (node (lf 14295474329) (lf 131956831969382) (lf 14295474329) (lf 14295474329)) (node (lf 35738222026805) (lf 1112510067393658948) (lf 35738222026805) (lf 35738222026805)) (node (lf 140752589668572) (lf 9445777921807710224476) (lf 140752589668572) (lf 140752589668572)) (lf 2105473)) (node (node (lf 1302679) (lf 7084306414808068325404) (lf 1302679) (lf 1302679)) (node (lf 12953575601) (lf 7305703361494888349704) (lf 12953575601) (lf 12953575601)) (lf 136904835915977) (lf 3522875)) (node (node (lf 128104447402121) (lf 1080989266169593896) (lf 128104447402121) (lf 128104447402121)) (node (lf 1925339) (lf 7305793455477668479024) (lf 1925339) (lf 1925339)) (lf 132507192074417) (lf 131954482806808))) (node (node (node (lf 2617319431) (lf 1116999922454822970) (lf 2617319431) (lf 2617319431)) (node (lf 417815) (lf 1152996279987888136) (lf 417815) (lf 417815)) (node (lf 139103053766813) (lf 8707863109667572662340) (lf 139103053766813) (lf 139103053766813)) (lf 68727732019293)) (node (node (lf 14429659287) (lf 102266125287482) (lf 14429659287) (lf 14429659287)) (node (lf 106115557187741) (lf 1112511167039520838) (lf 106115557187741) (lf 106115557187741)) (lf 130307766132963) (lf 141304358969585)) (node (node (lf 12953313425) (lf 1080969474154692636) (lf 12953313425) (lf 12953313425)) (node (lf 811075) (lf 8117459179931387346952) (lf 811075) (lf 811075)) (lf 7449960547) (lf 3391859)) (node (node (lf 128655344107682) (lf 139651399909502) (lf 128655344107682) (lf 128655344107682)) (node (lf 6443114574) (lf 1044931877553176624) (lf 6443114574) (lf 6443114574)) (lf 2007251) (lf 1116999920441557020))) (node (node (node (lf 21991843241990) (lf 125357748936804) (lf 21991843241990) (lf 21991843241990)) (node (lf 1515577) (lf 1112496871911751728) (lf 1515577) (lf 1515577)) (node (lf 52232909938719) (lf 8560280150977884684358) (lf 52232909938719) (lf 52232909938719)) (lf 139105067049149)) (node (node (lf 1269787) (lf 774704908015468568) (lf 1269787) (lf 1269787)) (node (lf 9298023808194401697964) (lf 127555362160720) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 57731273252903) (lf 9482770506747171700960)) (node (node (lf 1008911880251736208) (lf 6862999535715749363752) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 1630279) (lf 8560289124092278980616) (lf 1630279) (lf 1630279)) (lf 139104127639781) (lf 3383707)) (node (node (lf 1564847) (lf 138554572636284) (lf 1564847) (lf 1564847)) (node (lf 16443482325) (lf 9445795912016963928112) (lf 16443482325) (lf 16443482325)) (lf 8389566549) (lf 109964250382376))) (node (node (node (lf 11678122118) (lf 131955758227542) (lf 11678122118) (lf 11678122118)) (node (lf 12416524441) (lf 135802303152188) (lf 12416524441) (lf 12416524441)) (node (lf 1144036915530088606) (lf 1071977664975962192) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 9445872510601273245884)) (node (node (lf 6241361947) (lf 131954818351128) (lf 6241361947) (lf 6241361947)) (node (lf 17114341567) (lf 999920071542030428) (lf 17114341567) (lf 17114341567)) (lf 9076870067985174806694) (lf 3457327)) (node (node (lf 15503532199) (lf 9371810772940340330536) (lf 15503532199) (lf 15503532199)) (node (lf 127556839325892) (lf 999883785980477466) (lf 127556839325892) (lf 127556839325892)) (lf 567514583058202670) (lf 123158389719136)) (node (node (lf 132503030849705) (lf 139654084493438) (lf 132503030849705) (lf 132503030849705)) (node (lf 8120967255) (lf 990895278289190972) (lf 8120967255) (lf 8120967255)) (lf 974951) (lf 123158389948512)))) (node (node (node (node (lf 1204359) (lf 1035935128759353396) (lf 1204359) (lf 1204359)) (node (lf 417811) (lf 1112473779482869768) (lf 417811) (lf 417811)) (node (lf 14698569883) (lf 990899676335702084) (lf 14698569883) (lf 14698569883)) (lf 17114833147)) (node (node (lf 14295670941) (lf 136355549569144) (lf 14295670941) (lf 14295670941)) (node (lf 68723570860085) (lf 1112511166905303108) (lf 68723570860085) (lf 68723570860085)) (node (lf 15369789603) (lf 8781695136252470034526) (lf 15369789603) (lf 15369789603)) (lf 70927023808609)) (node (node (lf 10671579287) (lf 1080956280014962716) (lf 10671579287) (lf 10671579287)) (node (lf 12953559217) (lf 7231970428395444469768) (lf 12953559217) (lf 12953559217)) (lf 132506789388457) (lf 3522881)) (node (node (lf 828759099802173576) (lf 9372080988917983051816) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 15906611405) (lf 8560172052492199690288) (lf 15906611405) (lf 15906611405)) (lf 141303419347121) (lf 94568469520412))) (node (node (node (lf 10134560903) (lf 954870336271843392) (lf 10134560903) (lf 10134560903)) (node (lf 1515687) (lf 891811142845382682) (lf 1515687) (lf 1515687)) (node (lf 139103053717709) (lf 8781695121958818873412) (lf 139103053717709) (lf 139103053717709)) (lf 70926889361469)) (node (node (lf 14429642887) (lf 123158725263456) (lf 14429642887) (lf 14429642887)) (node (lf 139100906021045) (lf 1071965570952183878) (lf 139100906021045) (lf 139100906021045)) (lf 130307766132933) (lf 141304358904001)) (node (node (lf 12953297049) (lf 1144046257217454108) (lf 12953297049) (lf 12953297049)) (node (lf 1859779) (lf 9445624753240890982408) (lf 1859779) (lf 1859779)) (lf 1941739) (lf 3408249)) (node (node (lf 15906349229) (lf 131955623821396) (lf 15906349229) (lf 15906349229)) (node (lf 14698602707) (lf 8191345257408394657840) (lf 14698602707) (lf 14698602707)) (lf 2056419) (lf 878307491057238046))) (node (node (node (lf 110512261243017) (lf 138551888470140) (lf 110512261243017) (lf 110512261243017)) (node (lf 4362543145) (lf 135801497845808) (lf 4362543145) (lf 4362543145)) (node (lf 4649011904371877330974) (lf 8560289158177139441734) (lf 4649011904371877330974) (lf 4649011904371877330974)) (lf 141304224653533)) (node (node (lf 405340461017030674) (lf 7822176175558769311768) (lf 405340461017030674) (lf 405340461017030674)) (node (lf 4362592315) (lf 129750358917200) (lf 4362592315) (lf 4362592315)) (lf 108203214782563297027211302) (lf 9482770504547611443392)) (node (node (lf 319523) (lf 9297969753449839362088) (lf 319523) (lf 319523)) (node (lf 3763523143490421145606) (lf 8781695088973470040072) (lf 3763523143490421145606) (lf 3763523143490421145606)) (lf 132507057627309) (lf 107212853870620)) (node (node (lf 16040583343) (lf 131954818678848) (lf 16040583343) (lf 16040583343)) (node (lf 6376054855) (lf 8191237177614407335996) (lf 6376054855) (lf 6376054855)) (lf 16712114405) (lf 1008913530189774888))) (node (node (node (lf 11879456905) (lf 1026943873429831776) (lf 11879456905) (lf 11879456905)) (node (lf 1531963) (lf 999902477677985843) (lf 1531963) (lf 1531963)) (node (lf 70925010329693) (lf 1071978764487606352) (lf 70925010329693) (lf 70925010329693)) (lf 115457138711704186634616894)) (node (node (lf 12684861595) (lf 9150539907251877609496) (lf 12684861595) (lf 12684861595)) (node (lf 12819226783) (lf 1062971569863491678) (lf 12819226783) (lf 12819226783)) (lf 66527500754985) (lf 3473717)) (node (node (lf 15503515783) (lf 1026930677478359080) (lf 15503515783) (lf 15503515783)) (node (lf 127556839325832) (lf 1153006175592775706) (lf 127556839325832) (lf 127556839325832)) (lf 140203907735727) (lf 16107724944)) (node (node (lf 97318390276241) (lf 9150593983432754987092) (lf 97318390276241) (lf 97318390276241)) (node (lf 6510256153) (lf 1071960072789819452) (lf 6510256153) (lf 6510256153)) (lf 2023655) (lf 16107724972)))) (node (node (node (node (lf 1597587) (lf 1144021519816441908) (lf 1597587) (lf 1597587)) (node (lf 1466515) (lf 74772159815688) (lf 1466515) (lf 1466515)) (node (lf 53332555816989) (lf 1071964470836330564) (lf 53332555816989) (lf 53332555816989)) (lf 17114816747)) (node (node (lf 954862087250788484) (lf 1135043458626453624) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 68723839311901) (lf 1112518863486812228) (lf 68723839311901) (lf 68723839311901)) (node (lf 59930430972003) (lf 9445804952201567518828) (lf 59930430972003) (lf 59930430972003)) (lf 70926889590849)) (node (node (lf 14966841503) (lf 810742501396086812) (lf 14966841503) (lf 14966841503)) (node (lf 141300197695665) (lf 7305793433487435923464) (lf 141300197695665) (lf 141300197695665)) (lf 136905372803273) (lf 3457381)) (node (node (lf 1044936280432255112) (lf 1135006073687605300) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 7449747535) (lf 891809488611885104) (lf 7449747535) (lf 7449747535)) (lf 1153054011731837104) (lf 109964250284060))) (node (node (node (lf 1368199) (lf 1035935129564659776) (lf 1368199) (lf 1368199)) (node (lf 1466535) (lf 990876586591281178) (lf 1466535) (lf 1466535)) (node (lf 9298167940976811344028) (lf 9445804930211334963268) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 114852675792889672658419772)) (node (node (lf 3825410057) (lf 1008923973939626070) (lf 3825410057) (lf 3825410057)) (node (lf 139101174472885) (lf 120958292295760) (lf 139101174472885) (lf 139101174472885)) (lf 1099008067021611234) (lf 141304224751809)) (node (node (lf 15101075613) (lf 810742502201393192) (lf 15101075613) (lf 15101075613)) (node (lf 117111747322053) (lf 1062924286098538504) (lf 117111747322053) (lf 117111747322053)) (lf 1925347) (lf 3539321)) (node (node (lf 1360147564766552102) (lf 1117010366875762774) (lf 1360147564766552102) (lf 1360147564766552102)) (node (lf 6241820755) (lf 9445723854422925869104) (lf 6241820755) (lf 6241820755)) (lf 1859763) (lf 1116999920575774750))) (node (node (node (lf 7379454317793297612932) (lf 1026937276360065108) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 8120639513) (lf 1112516663121346608) (lf 8120639513) (lf 8120639513)) (node (lf 140202833862815) (lf 8707908146763358076998) (lf 140202833862815) (lf 140202833862815)) (lf 139104664527037)) (node (node (lf 120409073885339) (lf 954857689203769368) (lf 120409073885339) (lf 120409073885339)) (node (lf 4228341807) (lf 130849870561360) (lf 4228341807) (lf 4228341807)) (lf 131407277777063) (lf 3383707)) (node (node (lf 3489988642) (lf 9150422822457658785832) (lf 3489988642) (lf 3489988642)) (node (lf 963880284776317062) (lf 8781496940485470027802) (lf 963880284776317062) (lf 963880284776317062)) (lf 8855504637150434525356) (lf 13087637648)) (node (node (lf 35187660800040) (lf 131955624050772) (lf 35187660800040) (lf 35187660800040)) (node (lf 1108007568553951430) (lf 9445615774628938547260) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 16980549845) (lf 1116999921246863400))) (node (node (node (lf 1269907) (lf 1117015865977405536) (lf 1269907) (lf 1269907)) (node (lf 105016045559963) (lf 1071960077420576828) (lf 105016045559963) (lf 105016045559963)) (node (lf 6510321745) (lf 1153049056546455632) (lf 6510321745) (lf 6510321745)) (lf 141304358887615)) (node (node (lf 1810589) (lf 8486511163792654336024) (lf 1810589) (lf 1810589)) (node (lf 35738356260913) (lf 7231817306008113594376) (lf 35738356260913) (lf 35738356260913)) (lf 65977744916520) (lf 3408183)) (node (node (lf 3825606697) (lf 1080980470076440616) (lf 3825606697) (lf 3825606697)) (node (lf 876623) (lf 8781650062872800903194) (lf 876623) (lf 876623)) (lf 1080995317913796782) (lf 878287699444989976)) (node (node (lf 132503030833297) (lf 9150593984532266614870) (lf 132503030833297) (lf 132503030833297)) (node (lf 1794139) (lf 8560289152679581302844) (lf 1794139) (lf 1794139)) (lf 113643749955258445950943288) (lf 878307492130979886))))))
set_option maxRecDepth 524288 in
private def p25050 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe741bf8d611ae62ccc6b58d799a822cba6bac03d07c535ce1ce8d751ae635526bbc1d300e135d65b48d749ae7122c1cf8d730cfa11ac1c78d5318bf074c039858100561634026818918bd35d66a98c669ae7354c6324d718a7a0e426b7c18103c935b6204846a9ad72cc459a8b371acf102433e8d669ad310246b3c48708d5359624183b09ac701fc3374d61806a01d40364b6986fe15241cf8c6517d20c145f481e3037a01cc00b80191ac203ac07880ed18a219bc5b44d61854e09dc6afc53d0361357624283b09ab701fc6acc41501c9355e5f6867d17d535561bf854918b1354e1bf85489a7717e42fa846e99270dec2388441087e029c1de833a991f0e1c61fc5f90bea119a615c11f05f201ca2dfc23f0b7e13a2477c0d700020132053c0a7187e11fc69d88ef073e0104089806d00e601e403a81bd090a0e4c6498bbf169a34fc6a18c8e814f30fc61580a6987f121461f4d5180f2353e0e4806e987f34ec477839d073e30fc6198d4d8082351e0898d389a7711fc477839b1a76121460a4d3b91de0e6c1c9848518a923be4778d471a9a11fc1c9839b073e11c41c38d3b18a535366a388ef07360e7c23883871a76304a37dc5810b2206ea055c0d901b602ac37d81088cab19f423546498c9219542e14d4b80760da41b04d4788e223bc1c38d3b1a8d35260c181e09a8f01041cf88ef08fe351c1c9811300da01cc03c8075037a2ef46a28b4a9a8f23bc1cf811300da01cc03c8075037a2e6c5958d4583020782477cc2b014e23ba6a0c63b0a9133e6189832104992bc610f821d00452bb60c0815e893f34c403940a7873a0e4c6a58d49008234fc6a0849f00de01b40e481d51a8e01041ce847f014e2bc45768b451a62009c1b480cd00b5127e1ce839300f2351c03a8d451a9635240208d3f1a82029e0c4839b073a0e7c1bf847f19122bac5778d430a8e07940268051093e0b64053802f017e0fec11884fd0e0a33e426b4d4b87360e7423f8c4c9a930e741cf847f1915351e23f8bb69a8b11fc5a24d43831207826a0c47f190d34fe26e836706c123be1cd839d073e30c4606804111de34e60e9807291df0e7469c839b181a01041cf8c311a7e01bc477858d073a30ac617839b181a010454b837f08e20e1c1c2810f00ea048c1bc835f07c20ed421f89df8c561522477c39d073630340208d3f00de2a5c1cf8c3107120e142bf84dd021e01d4094837911de0d7c1fb83e1076a277a69fc39d073e074c6184d3d8db215dc3694d3998560e6269bc1d300dd30ae69b8397072a11fc2428c2a9a6f0e5c1ca839d1a6e0e5c1ca8471070e34e469dc67d022611aa69cc39f08fe30a269bc47f184534d60898468991b34d469b847908fe323269bcd3518e211cc63c4d3588f612142408c689a6700a41c983cd068d33161cb8cc49a63043c088824c9a5f05a42694d2d871e11a2695c571072134a605883e099fb17d417a8cfc8d1317d43444d2789121102692c2670131348e17783249a430af404c49018be62402306c5f304da147c3064d1f8be6183265cc5f3197134761398cb89a33148468c427b8426034413d4d1b842609ea3a6c74f0e9934662f982710c0d345e194833a920314944804d15876a0f8a38bc7170e321d2a37ac73b0de91c1e3a787068de714340b7c16f09d51b6e36d86f30445344e25785c299ff33fc1114cfb8be633ea66bc21305c203442f5825f014a335a688c5f304e2175429086069a1f0be42bf420384d20bbc101832499af041c37dc23119ae1ba236ec6dd0df5088e10882229a1b17d430b86849a171c5439cc73b0e71342630b866699ff33fc39b4d0783fe168a682c6dd0e2d1c9e39587269a0717cc2eb8d01046e181a396c5f30bb6099c30346df8dbe1cb42d44d01892613aa67fc7450de533f631186888dfb1b7c37e82308e471d3c3914cfb8baa181a67cc6dd0e5133de30b85c299eb086c2fa86230b8508a610c822885bf0b7c679c61304f3084c13c4cf18c2e1a1a677c8e907ea237a337c40f01c919ae33785ab0cd5243e4878951052a256a676c25b04aa2542675c5f9015e0ed41f04ce98be6175c47b4ce78bba19b42db84be99cb17cc67249818be62602263c5f702e2126427444c1898216b42634ce584e217643054ce381fe0f3421e4ce1821a337e03f80e499bb178c25e426f8d720bbc344419d84de0672188c31f0622093266dc24306493366136860c8ddb1bb466bc73b0e010d86199836099ab17cc480c2710c1923f62d585b907a51bbe39586ee833f05bc276419b833608dc0cf48f784e2182a47ac8f511ee23f41f48900930b09cc306498184e6182a47cc8f9130a26241f4898091f323e44c183eb12f923e61f783f512f523d647988f907d623d2479c3ef07ea23ca669c5d70c093346036806f00ba016c05a82f704de32b2667c1c50afd129619484a506793336252854699970ca4255833c999317742e14cc7830a0132662c5370721330e29883909983032404c4cbf8822170a65ec181197700c40264cb98baa182265bc1c300dd32d6137819899671d14397408b85f6185c04540c7818e0932658c4a70a8d32be21085cf0c81022e2fa845f0d561a22042c0850116008a656c5f702de0932655c2f50c460a2a654c5f50af6329e0ba84ee994b05bc2744ca3815e0f82650c193031a0932269c49109a5) (q (ReplayFast.packedGroup 6 0x1c643824d9f8a7e367a6e3c24d007e072c0394dbf882a046c6df4a7583120142539ca7314ea09326e2c33507212f7e5ea863317bd32ae10d8caa9b8720ec4238697108537061fb842c9b7f039400b806c9ac7042c6b14dbb8c421a226c1c18903c935de0e7824c9ab700d46abc02500b119fe33f81d70b010a2e10d82f305152fae00b8d3897d31f143f581db0fcd2f9e2db853b09d616125f1c21b05152b9e0e9853d03550f8e2fc83e2956f088404f449f8a82170a1bdc0ef1ab62d720bec49f073605f45fa839b07422fc40898d61163600c41d18bf71aa618ac1bd8bef0c662fe4245867d192601341c781891b7636321bdc62b07360e845f883a317ee29bc535837b0912102462a8ab717a505f624f83a107362f9c0be81050226042c5b780ed03b20df46c14ae38a7a06b20bec49f17ce0e841cd817d15c62b9c0788c6895cf03ac07680f11aed2b8e0758ae301da358c5b74ae397c6359c5738ae297c703ac0768d6316e52b9e1bf8be295c703ac0768be882fb358424f839b17ce0e841bf817d16762cfc5718d4116712b8e6b0837f1ace2f8c5a1417d9ade358424f839b17ce0dfc571817d1672350459f417d893e2f9c1cd8d6115c60e841bf8beb093e2f9c1cd8d6115c60bfc181830505fa0e841be8ae71aa62b4c56b8c83192610545b98d57015605f465d4ae7873618ac573863b1906122c33e86d50b1a36e463d4ae7873631c4245867d0daa16346dc8c6a95c70c141d0839b15c62cec6b38b4295c70bfc181830505fa0e841cd8ae318ea31e46a9848d05262b9c5b78dbd81f2358a573c39b07422b24562803106fa36fa571c03105fe0c0c18283a107360df41bd84890812359c69d8c8315ce2b8c5728d530c560a4c62a8c21067601341de817d087e02ac07c8b7697cf0e8c1d0839b06fe320463b81131a8231bc6de80eb01da2f9a6dec37f07360e8c64083a118ee044c6b08b411aa635046378d6f07420e8c1cd8c77091200c456d8adf06fa0bf4181829305fe36f46dfc0ab02fa012405d80ff029936f65ba80f917cd13fe24e84fe9b7716345f94db9831232ea397c72f0b5135de6ad8b6c9aaf09dc693c1d30a7a35da5f5cc691a8231d2375c71b0dd52fa66b18b7697cf358c5ba4be38c6a15225b4c33106da34ca376c2310dda06fa58ccd270b85127e24f8be916d236e45f1863317da2f841ce8be50916127c5f0839f073a2f945f48b691b722f8c3198d5717da2fac3158113192635841c78b191b1a16345f381891a8601340de802b00e5363636a8d8d0b01121e6b3811d090d36e624f8be1073a2f941cf8beb1b6e35745f64c55872631526dbc409192536d6015804c9b6706f46a14db1817605426cec3c11a2d31561988c5508752ace1e583c5156536261e68d79866235e26c2c2fb0d1135e6014834c98ab0f2c1e28c549aeb34ec234806d076a35d2693c3370a7e0e4268ac1d31af5317e2048d2698ab2acc1c844878812121c33e843b08ce2dae2fc8d14956714ec29c85c2893f2da41bf849f15660e7c1ce8d8916d631546c281130cfa324c6b0838f1af236746a08c5e9b3b074c0398581005616346d08c4e9b0b0dfc6ce4c93822619525b5c6350c6e3142559cc470c76310224fcb691566324c6d48d85188e18d4625848d0c562dac1c7849f181603fc6c3c3cd08893616315837b073a316431a8c5d091a03fc22283bd079a0cec6064d77836235ae00c807296d718ac5b54c938c5610242448b6b81fe1102559cb69070e0e241c98ab31b522dac6238c0b0c6a312c246849f8c6a312c5538aab0c560dfc6668c450b1a074c2c0857f0cfe137c6478239007a127a647ccf9049a180c36c4b6b96d218ac1ce8c59181a18d462e848d06f62ade19d83bd01fe10fa559cb691566311c31a8c4b16d62a9c2448c8f088e044c6b0806d00e22cb401f803d037a33e40a780eb156d2dae2448447070e044c03a846b165a2dac0f1829f156d2dae5538389070e06f40398017003206c465580f901c92ade5548aa5083a0df40f181e106060a4c17f817d01562d9c07c8d8495670e7c55b8ab318ca044c6bb4ab3956e1224647838702263584036807108d611a401f803d05f22acc0758d8702952ade1cf8ab718ca044c03a8d671666319c55cc3051add2ade5b48489191e0e1c315811300ea11a455980eb053e10fc1da81e3037a35d40394ab3873e111c5b48635022635ac6b78489070e044c2358b690c6a111c1c4862b06060a4c17f8ab700e600640158ab31ace2ae41d88c9301f232ac0d84ab3956605f40264ab7888e06f40f0817d03a62ace1cf838706fa2acc55b80ab16d60ec407c8c929b5f00640d84dad820a01ca6d5c39d18b136a66d38c49074a310a6d3c39f073a316a6d2c4ab0a8d368e209853b072136860c4804c9b3f056c0d84655891619526cecc591a82313262ac37f18ce350462a4d7986fe35e45994d9b8cfa16026ccc48919c70e4c6714d97866e170a6cac01d0131364e4b0828f12ad364623b842a9b1f09a41924d8b8192016a5b4cb691b1536360de82fd03c5362e6a98c469b130dfc6328d4118a5361e065824d0b820f8a6c2cb671ac631026aac3bd08592da65b4839d022635526c1c0d903a6360613b8d7f8a7a06ec0d64d7d830201326bdc53d0b0135ce29e81b100420e425b4cb691aa62fa25b4c39f16d2) (ReplayFast.packedGroup 6 0x38561cb8e138cae156a06fcb1b01ce037c0da8b87030232f45f080411c23383470540df81be37ea707c6d90dae185c3464e0b80de048c0394df185ea188c3464d13896a344a06fcb1b01ce0cc41ca85371be2382c5c3818100820e4470681ad00e6037c6f74e0d837a0782705cde91be32c6c5f080311be238266be8b869be3039c29b8df102aa070c0d54df181ce37c41ca8b1b005238146f04e0780da00f41264e05893a12dc0b0818517e5380e315842c9c030ed41f04dff80f6036a6fec40501b537ee6fd8bd2818f03340634d878802361a6fdc0ff1b3a2fba6fcc4a9067937de24e833c85e30bc45f14df5872a12ec2b185df069937ce2ef86689be30e542ca84b70abd37be313828a9bdb18cc2a54deb89162fc26dfc4dd06b936562f184be9b0f11cc2144d81877a0d3266fc34700b633ac1af4bf5893a05823a1c26504511c06202840116ba36fc5f8465581ea337a0c3c5b907c5039e0738bef030e0df432a811302162fc45ae83a5074203bc5fb8be10082042c5ae810501b2074c6a88d808cab061c3a18b871ac22c6c0be8639808201cc317c1bd1a89100e18487030e25061e0738bef030e0414089810b17e22d7420080e717de03bc5fa85a901b214b413b8bf703a60cb66af8d7f003235420c3cbf501ce2fbc6f58b87030e2fdc6b08b1b065a100c29581d300e600646c344038a920e0c319865517f10cb6194832b17a62f8402080731a7e06f46a18bf2830f37ac5c3852d0a92151c319862f0c72358458d81871a8a06f4039840301de0cb2201cb5d002e00ac0208be106560e0c1ff840101ca2fc409e8d94830f29a4536807100da06f4020856f0ada07840f18be10922061c16e832b06120e0c38a84030e0137ae03c8dd9838601c2196ca6914da31542d482e1065936be02081bd00e536a61e485c29b130c8c2c8820e9b0f06ec0d54d6381ea358a1abc4c906ad19561ff84010caa2fc22d4c4050b52035a6abc5e7045134be1de842898ab101406d85a980120e0a197c4cb06a90cb62028383065e002419680db0b521c3c13c4beb87fe101466f8b5c940f03246ab493d808234e2073c0e706fe2fd42a3849d105612ac5e9482b872636223d5c3671a651c5e26e857e88af030c065824c889f01e40e4807081cf039c0858b5d02262fc420381051bb2076407f844f08e204c4246845708aa2fe41eb867317c22fdc337c0411a6d113e5fa8a6b14de113c2968bf703a635fc14586270c3a10fc62a83bd1a2e2f4a227c3830a920ca43158bd30726361a073c717091212342388dd903b203fc0738d39005601041a98be081cf2fc45fc8bf514de2fdc2cf852d0ce61eac5ae866f081e039c6808cfd113624f4503844f07051eae203838308ae1eac44d80d119fa20aa38bcdd901fe2fd438b8bf71a5e2fac3374d2f83a62d740ec8073005601045f0832b1b522fc420383830a5635fc6558d2e9b5310246cac46907aa375238bc41d0a5a15242a3862b0b9a1c5c0de8d950cde005c039471783c607842b782dd04ae1a5430883090e2e19026cacb5d037a36545f8840707060cac5f08da7808201ca6cac40908d6317c0398cab071236ba6b1c07f013534be2c284c907ae0d5a694c4df02f133461eb8dd497cf36546af48f389ba0d820c8c0411a7d062e0c5819104991d3e020806c8e8b0e4c68e474380f201c403681c900822fdc1d18be08e7700d466845b38b662f9a399c47f07611cc61cd83aa8e5717bc697467787f623ca269c5ef09a513562f784d489af17bc26b433d86520cf22ffc5eb0bfd17b62f686768ceb17b433a435786560d5a1a8c32b06a10d5619583548e3703d46b147199b520e6c6d3470f8e321c3a380c73b0e011bfe39d86fe80671cec01946e58e361b9238fc72b0e3d1cbe3a2872e8e131d143a147038e8a1c22373c74f0dcd16a639985a88e031cc42d442318e0608c237fc70104611b8637f823080671b840194d1d804e0d22681c5f31a391836364860c82df17dc0b746f38bee1bca680c3b91a5133c62fa8cf08a07140c6814ced8bee3402101c6b7040509be2fa826e99b3097467649858be62612669c5f319a5329e2f98cd891ef17cc47b419f8bee067a1b2c33306c90d76199835c8d0b17d4342468d8bea1a32343c5f50d0d0eee19a83ba8c1717cc30546078be6181a302c5f30c090d1e19883468d1717d434546098be61822275c5f709d532962fb8ca689df17dc27744e78bee139a651c5f7194913a62fb84e889db17dc276436386660d8a1afc33306bd126e19b849a868b0cc41a2434d86620d321a5c33106950d2619883488b7f17e465143df8bf20f7a1f3c5f907cd0f862fc83e087cb17e41f245b58b6a16fa688c6bb1a2133a628d8ce89bb337645f08b871bd301e46f3c041196d372e2068dca9bbb125c0114dd9970e37745378a6b01fe01e40648d5b0322062c6988dd9029137960e3824c9bc712c425c85c29bc30cc41bb83489bbf19cc2b74ddd963600c41a9c32b06a6376e1ea83d717e234d620484891a6937666988079061e07b4126803d00d5375e07f80c902a5375619583529a670cc46994dd381f219ba031c47d07590186030800f00c5374629e81c50355373e31d842a996708c42d48cb30dfd373601f81d500dd045e08b824c9b97102c2e14da99b520e841d18c769b93065412647058462))) (q (ReplayFast.packedGroup 6 0x27fa33bc3f90cee0fcc4f84e71881a103c1c3838b03a639c47588def1afd3ac60a68e911a4d3abe296839f07053ab607e831b02993aae077840501ad111668b83a9077a11c421fc43f070e1112144c28705121a1a754c02706d21cea66fc02719bd3a9e29b81ae9d4b089404c4ea388f20ea2750c01d035d37560188dd49d3f11fc1d44e9d80fe0a040744e9b8b5618222b2c52511ed15762ae83890ac9186e0ba84e884df185c22d826e8c33186430d839085cb0b9433a41d783ae044403848f386d600ec4794e9986620e4c1c84e978dae1b542ea88f69d2b185c35586649d2716f412483db09dd3a461748be29d1f173c21286409d1b01040374e8b8d520be42bb8cf09d131a54743c2dd06113a162d585af08b60f8412286889d0715cc3454e819a561a1a73fc5310ac139f630b86889b2310046c84e7b88120e4273cc58b0afd39de1d5837f0a8d39d61cf83aa9ce7129c0b04e71838614f46a8844f07220064737c10b1cdd0cbe018832e9cdf37bc6af43a789060e9a719ce3308790c762c7831c9cdb10242344e6b871e157a734c38f08790c4601e83109b530f446d44e6781de10142144ce181ea3382732c5f30a4d398e089806c9cc3044c0a74e5f8cae1234220838f0ab514d672f83a88a6714d429983cb078a170a72fc0311baa0fc40254e5d8cfa11b272dc113089d396624983609caf005c02f4e558a621602729c5e50451394629e8b5c9c9f000c026411d823a01b271fc017013d104e2098e3e9c9b104c2088e4091ff0db447f473b80760d8439d835e9c9709542ff4e49820a035a723c4e906c9391631182f50d0d337e01a836919bd390e384863e882f106420b8e41896612ec2e142758bf609d271fc541072138f61f48dd48adb0e942b64e3b8956382271cc3691a6538de1eb84549c6b0e5c2af4e3387fe0e0a718c0b507c901de01a80769b93063c6e44e2f8bba12fa716c409198938ae1d283829bcb01b46f2806e83ab07540eb824c9aef072c6bb4de585ee37921dcc3b907c501de03b8cb69c5306140284e2781020eee1ec83ba9c4b101c06b4119898e0d9208bc119022d388606c83909c3701141264e098a5a151a702c3970cba0f3c2214deb94d2170a5c3c40501de036a537c15b093529ae2ed8dea91ff0e5425b8d1c819b033406480cd11fe29ac5378e05032a063c5c34e05819a01d46ad4bf7877a345a47fc0cd019223fa06fc3d701bd23fe0668075006a23fc012805a97e709a40cc41c1838206aa5f7c0990bce026a47fce05019a032447f4be1822635825e9c0751b9a2e1e6988d6091ff03341b48be1004e01d401a8bf300b205ec58d8bf7033e0e8c26588fe963701d401a8d368317123422040e789920d9206fc3a309960d4206cc5350a66170a066c0e71636037c0c580d9170e386c5e980cd1bb124c66e585c30a6a0e421a9c4b71055036606c8de917c103661a98bef14de29ac0738595063a2fdc1d1832b01b10d4e6f480e714de29ac2ca831d17ee2f8401883a306a5062e06f8b1b1c42062c4988e0597a637e45f9493196362fcc5c3818912612d760e981b09263039c1ca804d00063814704418b9bd201e45f78bf3019a039c5f08031065e2fdc298844f0392162c6e6818b1c46042c2bf8bd316ba33b407784a91261388e198839507210cbe1d1832e9c43037c58d80cd1c422e1c7118dd917a5388e06f8d329c4301e471080410e9e01bc1b0835f1aa2044c08781c709d216f41f04e2197c22c6c5f98e1f830a32ea70ec1b50abd386e1ca84b71c1300a41a44dfb8a62161c38b4deb84ce1822534c0810775037e58d80cd01be29a41b38bd31bd22e1c6ecc181009a014468b800301760ef4051c15f04420276051801101392fc629b81b5035529a6534837894db000c0b04a6997e6037c1998b1b019a29a453680411bd22e1c0c48dd917de01340288003005a00bc05d80bf02be058411085d3044600a405180990de20ef403f86fd17e22d74039840501de06f447782db03b92fc6089810b17e22d740778d869bb3039c0668a6b14de37162a7882a9b13042c039454f872a12cc25d83411b96110c2a783909b0303bc1de8d869aeb105c2e140df81be0dc218ec079089e07246e68111021e34c4650831d041d2fae1cb855b0e0319743258dcb1b8a170a32ac10b0ca9037e58d8be10062039c5358a6f06620e541bb84b701be2fdc29885870ab60e4430d8e0900f2113c0e481110226043c2c08ca11b121a2206fc0e7096e0e8c41580df17dd0dee0858dd881b3033403c870101b20e0a06fc0e7072a037c0148d80831714c403c844f0b1607246e68113021615fc2c084eb0c4216f420d40d9819a1c04073852b036a070c0d681ab04ee0064035810502162d7407780d881bf00c40668dd500960f5c1f88bf102260dec5f58428819b37ec06f80e714d629bc0138d7506d2062c0664d7581ce037c0138a6b14de00d40c58b87019a35d45fb81d31c15033603a8035004e0e5468e805b00ba12dc09080cd00d6376e0e581989aeb2f841d180df00ea009c073839501d60db45f984cb030613f427d83510bfa0fbc1f5849d1bb60f5c5fc834d17de2fc4245842902260ffc6ba48ff89fa0d442fe83f307de0f5c5fc8deb11fd062e03a80350386062c0354e1987ae25ca0c5c075006a0484088810f0316016270bc6510b85) (q (ReplayFast.packedGroup 6 0x22fe2f08742800b001402648a5914a0fcc45f4f398bb21812024ca6d00913cde39880cc9e6b15fc2c182fb0a763cce22f86889bc300a46f04ce1882a3382798c3951af133460188cd09e5f01e475a4f2d8a6e06aa795c02706d20d1a6f7c07301c303846f74f2988021152793c3b507bd38ae2008e2a97c7393c73945b38b662f8a792c07f01c533461d08cd09e471a2c67e82ef05a53c8630986409e3f172427c8f1d84ba17fa77ec2e31df93c6e3838cf29e3317642b24f178ba2088a78ac52119a93c4e1308f118bc208a2787c6bf04da32e2786c6131a353c2e17c868a9e131a542f6c6110bd93c1e00380da9e0b190438487369e0712240a64f018cb6110277fc6150bd93bf630a844d0bd9099e2ed82670c153bee33185609df311c41d64ef786660cd44f34ef58ede008a779c6a71971348e13686b31a451cee2ec8980822b1a0408a846a8dc330741d586e116520e6c39d8c109c6f100471b4ef180b6148c02c46618cc2170a777c28101c53a7607d8e9c9ddb01040114eeb888210f41c886610c9e0f1c6cb4ee9871a16126ffc2771bfd0a9e18282a6987b1b0c0a946e1987a2e6460e818103c21cc40de8c11008201cc1d5839d022630ba36dc6e10ba61b6a39dc0750e753b9e1da809e9dcb14f42c2473b9d1a30f439d836b03a6167239dca9d004a1cea61ecc1d07560e7c61d85911aba30f2771cbef07a6026a770c019098e0d821aac3a306a90a9e31b82a69dbf03f418d82d49dbb01f4062809e9db701bc0de856e9db304f4093874e9daf01cc098806e9dab11d475b40a78756029c1d84ed3873e0e746184e6b870e39aa768c02706953b3e31d8ecd8a5a152226ac16909221352765c2c30cd53b2602084e306c13b1e29883971cf636ec1c84ec586da34722a6c397071e1534221435580620d520a8c06d02a200f401f8cf89d870ed4760c0b507c13ad6089874e9c371d3c22e88b68087010c70d4e918bb6099c1144e3f825211a21d7c485075d363e2048466840308046c7492d81da24b269ec0310095270e00e8013013d26ce4e183f91365018e1ce806299670ccc1c846ed805e1bb252fc491196527de1d880cc93e301041af49e7815e0f8a4f1c18100a127861c9834c934b009471f80589343148c0cd49998726009c1a6492187260d1247ac103013923c621885df0cc923ae22f82fb0d1522a61b083e284bf17ac12f80a50dfd1bee02b852306ed19fe37d867f123e0a3c491467f8df60a4414a899a89bf086426f867f133e0a6448f46fb9242266414d89a08cff137c14b82951255137e10d8219134a26641508920885f086c10c8eb4833b06744d4899f051e26920cec19d13420a5c4cd419d85260a744cc406580ca196c329819d085e195c0dd88f0833b103c1c781c50b2223ac655858080cb3b0437d867f09be0e3c032831b0db21b4c2c4858d0bea15cc1e78dcb098229ba032cec109be278433f8065081a103c4f18d3d062606742c48e9114be178c4f389f0833b019426f89e1081e10344f18d3d062619fc6bf81cd033a297c22b419d8b1a137c207840d13c627846bf88f500ca34f40a0831305fa1bec33f80c91afe07340ce8379115235fc0e681bd13ee115a37dc3cd0df63b024f3c1cd08ad1bee33f865313ce195c75f840d081e0e3c1c386fb1d860d324f3c38f0b1a39c452f8dca8df7194c32b840d081e0e3c00989e70bee3b144f881ab19561bea762c1c503a206ec5f181ae9d8712fc0ad849313cf3b0c2be857f1956279a761c5910d5206ec2c281af03a22f8a760cebf09be0194206840f087e27844f181371a7b1b6469e85891afd2c9e07f83cd0052028233fc21b0b62074c47544df80ca17cc1398b270186182c2c684df071e074c33f89f10436093226fc38f09be07342bf4ebf8202196c21f4eb582020c6c32d82d09d63060c4c74e71896239c2748c6571d6939c626c8a6e964f194c2ec89e981fe10fa4f3c1af038a06ea032c0ff00c9278e6558e910da5278619185910db122f62c48e7e917312bc6e548a9917222a427b88bc91db08740ad8dca91d727844f84065881a103c0e989e100ca39c475886571d6a37bc47689f080cb23c418d865b02a6053421f807500ca043c1e7865b087e06cc0db81d313c227c410d8dcb164e10fc205840907c2386475e83bd13ce102475e8377071e23ac357857f092634cc4f149e78816102421f83e11c320ef44f389e89d7b0e3c2c684d90afd27a61bb8d3313d13866271836493cf102420583e709e2066c21f83bd06ee345c69984f10982279a593c3bd03a6102c204838f1a2a16142c6849309c6066c1f38377079a278c4f48d1713cf279c5c88c0b1832062470c49e78e62304460684a708f2279a4f4cd1713cb303c3988c1a93c70ddc4f18d17164d278e68b8b29164a2c7c1eb84a713c527861c785f70bea1612478c1d30816103c1c781ab035a006410e815b00de01cc0978def0cb60b5421f85e71b9633d42f986d291db194c2f1843e85e70bdc1798d5e91d723ac4f088ed07de23c24f0c3f307e227a2475c9e111d60fec4f24ebb894e25da75cc4791d6f0e741d74eb5871e0e1c2c4855a9c97172c7254eb38e0e1d0252fc38f13ff17dc2fa857c93ef078c52f49f580860d824f8cd5f1b3e08746e548f58af615d4367467791ea19dc4f883f107da27da4f8c9f507ee) (ReplayFast.packedGroup 6 0xccc65985811cf610346c2449f97ee10ea1d7c1b11b3e127a062cb81199603145d88eb91a2e2f0c1e081131776359c5e783af073624f45d34b81999603145d88e75179903160628b8119962cfc0c089e31a2e02ec1de83c118da013407f80a38006028a64dcd011dce0f82633ccab1a4d2e060628ccb170237e463d4b81999603145f08ad915aa197603a80350cba15741b58195031e34c40358d77017201f61ef85af076a01f476e80fd04511cbe397822c926b0fdc68b40c5999624d43998d171d720eac1d883bd073e11c424283f5018924d66658f570e66345c75c8731076212141fb893518b223cc4f18b50926b044c49e8c66818b326c64880c5193e044c67080ff087e3afc6b48da71702301c74586a701da24d2633cc511b6e319a7abcccb1eae167419c8f5d03360de47ac818112f13d767ab8be11e893d5e66583391ebe3d5c0208d3700ea0de41b084c91eb93d5e58d8f569ebf2f84089893d1ead3d761d58d1707620e741fa8c9516a2062427e4215874208527adc5dd09893d666fc8b549eaf2ccc398818103c20eac0de839d009a31647a9c02b1e112cce3988b329e9f09841264f459cea0eac1ce8c9a9e7f0e9410a4f2381020f4a784c11300e53b960858d389c6b04143a74e1d87aa04147944de580da005c04c8261029137560638dc900b136b62fc85f508d935d61b0874f09c2044469ec10f00c33724063806089f7132c27d4d0f995635fa62fc10b1ba5302658d859c97db0bac19246f78c76152a377c6ef0ded2d7e2f183d295db0a0c2e14ac58a5a0e8c1c14abd87ae212a538c3df10952976177868a94b329bc2e14a5389ca0d92523c37906c129160158dac948713741b2473d9e3e1c9e393873c8e5f0fb469e47258e5e1c943954a018bea17dc0e98ee49207240c50683f3140129061cd839d174528e610f8219013d03161cf839b18c901f601280c500fa026a07dc0fb01d102e6062807d01710ff61de83fc946719f468a4a319a02008a517c52d0705289e0098d5e943f04146d3411d807a047250cc40501de10aa509c5f50bf2044c2374a07807e3792498c5f70bf201041b2479b8f3603b40788b788f372d7c0778bfc8e8f0e7c1d745a7873e0e7464545a5873e0e6c59a455d8192356a222c39b073a2cc2059c079039232b40eb85310b161604059820d0b760c8c34442a98a6e3872152c36f00b906e60dc8efa85470e5c498422f872e156c1c7843a845b0e8c6ea4217873a0856203838282c710142008b6e8067087c10d80e8801b28c40b1855d001a2bb450f400d82c60034019871b054900ce0b1800d0cae2fb45768a1917c2018c53b400d8652085410b800d02c6107411785a7045a169410982110a8611143cd82a905460c1431e874715da1cc401940d581b6035420381088f37058c07f879a888b058c1cb80eb18be1e6c076871b088a29023cdc163072e317c53b8445873a11122aec55d1462058c0da879a82c728cc51881631b3a2af20b1ca13140e28e4538862b0c6e28fc5768537145e3cfc0b18655093a289c1c385930ab528fe0858d609473042c5768d61143128ce5198a3f14a528ce0da855c946306dc2ae4a1f842e084c0668a1f17c22b1438d8a3901da101c06d4a25883235d2508c0350cbb01d4604455d9bee3d3c512855d0f360e5c518865d1c6a0a9610982110c56195c15482a501da0c14522465d872e284429b85630cba28cc32582f100423312519c40d11da0bc60d782f1035528c638d855c8f37085c1098a47146628c407680d501b604141ff84070f362972519c0cf081e3c222aeca250aba033455e8a711a1e18ac51c8e070ca91576512855d1e9e28fc5038d0f14b228cc5388637148a16247918a4294b319546708387071e158c3158a711daa29da51fca591ea6338451f4a259e8a289455e8d0f147203dc0858ea18a6e3a827aac01d01c528967a78eef1ea6284e5038d0f15da3b545098be11481281e10b821504220ca40068aed02be00ac512817b00ea281a7a9ca311a1e2962777c0fd02163bba7a2c3971e8938d629b85629c0f0e1c1c78562947f3b5452e455d9cd615743158e071c6a28fc6878a710caa28ca538c213042229c2784c655146129c607882a8947f084c1088a71055203b432a8a3e9c0f15741098211133a0adc4d14cad822601c2105cd311c0d02ce0e485311e12353c2c0820b041a01c405982fb04d232b2732c5f71cc93d4607e845702913d3e29b81c30356006403c806e9bbf0e946ef4f4d8bba130a791ce7514713c4e6868f229cbf0e5c72f411589160452032c48d00c93c260e48e789b1706dc6c54edd804a3b7277fc2dd1e1139c61718efe89ab13d426a453f8a7e39c275fc48d1d7d1cae27a872a857f0afc7894a6f8a7e29ba7a5c0af16d534062fc8d009df70e5c77d4f499cea03323cdc489042638b42358cab01fe1e6a7a3c3331c593d1629b86630ac53a861408ea101c5058e10a82110952058a687c0ef042e084c6fe45079a1e15f2249c4930a0e328a7a1c4571d493bbe03f8eee9e83102421ec48908793cfe10a821102c534761b48d1c95db08541088aec9e7b0854108815e9e771af46814d8b8a6e09f40d64c09804a362a601c2730c112fe60888dc897db2fb45fc4087810e008a5f6c3ab073a0e6c1cf8c0317da35346044e358a6e38d26cbc3351b2d)))) (q (q (ReplayFast.packedGroup 6 0x39044154a498c563b3206cc0cd14922e0c79b80c5171a03645c24a49963a033206cca4b14922b141cb80ff0666102469a8e0507220f6406c4b8d873e0e6c1ce8b8d170a1b6c199872f018918163028cd30baa156a2c1ccfd0b0539a60e28ae2887f123432b843e9c870e247344e2184da3d925fbc5cb1c962f1e7218736977f14dc0d64bb58956129c612445d88ba38c22dec5bd0b6e106a1adc5bd0b5a0f4a05bcd0100460d6c05b83e4973b0cc47268e20933f3934735499b976a2efc5ce899b072e267a4cdc99b178e10f45df8bf717392efe7b18bb5977e1ccc5da4f858a62388a7b1c99b1b322f1a5e7c0291c820d224d4c02914a1267e6658bce93373ae45da429b853626a4150899a85370a7c14d899e9e93098c788435986b213b41248b6a8a1b14340cf4eeb8432098c1264cff8b9633fc7254edb9a16392a754c0411e113a8601383690076017a0c5c3970315389e14b8f88938b0cc44e24d6b83a635aa10ac32b042936f60db8ea09ac709b47d14cdf85c63e32603c4111c4d30167be8ea8817300dc05c455d80ea15721dcc0b51f6902c605883b895ab0ca456a4c0182063baa5ffc3a51db5153e198854e97f7187c1c84be59c9e05825edc181009129ee53d80cc97af0f246f14b8b82163d8a53dca7b0e662fea53dca7b17b62c7675c8d990db52b1675186da94fb103c01483cd1b7a338c0968d6294f7031453e8a7b158a301c18e8df918092b160628079158a3d5c36d4ac5873e3a8a53cc44b0db515b6296856c94ef0cac56246db8db629dc5eb80cd014e1cc45f2807519bd29de6fc8f4918021b6c0668bff11e63ef2257c4af1f091b6e58e8fc1005a00bc0018fbf14ee29e403c8b8b0302278c0f08d6f02c2057c16c82590db53f0658e8fbf009a060403c8b8a9f7f2c747a48c011f7e2e2c65e866f17c93efe0668d4f00823ef63988be48623353c6e683109f7706f46a44fb98b7a12fa7dbccd31e7235e2737cd370a7a074c00c801b072239bc03849f593ea38027dac45d1c013ece10c82631a613ec606480fd02913ebe53580989f5b0abc0d74e5981fa06ea6f2c57705f21a1a6edc2410b820f820f6c1ed04d22fb220cc1ef1bb5082e0368071001e05cc22b8de5041503ee20c80fa9b2b34741b4803b1cb23652325cdcb0c95062e32b818a9f57394c2ad4fa98b0a15fc33e85a29b3310246cc45338a663a627d3c4050705374e0868dd29f270ccc198836f0ed12ace5598f929b2b34746ca8f2a9f4b00d4039449982e21264275407d80fa0f9237cc22301e61b9437c4fa38d92144c30346cb84da175c36586088e4b17bc24887249f4317042d883d29bf7074c6fd4f9386620e4c73d42f780de0bdc0364f8d8c2a09e2776c3970cae22f2660c5d90c112bf6174862895f732c41bf83aa956301041b040e38436087c08580f501c514d60128cc086530ca47c6853515620ca257bc1bd1e112ac67cf81bd07560e7c51c81e11ca23e5251cce5114c128a610e821f06663bb229ac0250a691cbe29883971cf514d629a85b10b82086410f80c9013228e407f83d2865314d454e832914520cee03b80c4865314d454e80c506520e7c1ce8afb1cb62bda194c3a90652044c23c8af6865314d454e80c500f20ca419d823f047a08cc120844f0e9e2bf43978ab0943b086410f8b268a6b14d450e4a51872a3e8250ec0290662087410f8023008200ac7be8a1d009a1cc45284a1d9efa1cc450e4a519f26294229ac07700523e345148331043a087c01180410a6a2ac27d0c4b706ce0d227cfc5371c1d394610e821b1ca13e761ca84b70ab53e6e0db8ea7843a086c7534f9990320a3c4164f978536253a7cac18114553e4e0c08a1c9f230e042164f8f80520f3451c4f8d843a086c0da8ea69f1700a40114f7f872a0d9c7bf4e79839214c473c4f7d806a3df27c4c5d11e4100ce20780329f0f026c13280a09f0b12d41514a3180820ccc4f88ee114610a1624e83bd069503ee03f828501f51a060f48da68c071b6436a86030d0209327c1c5e50b8522e625a88b89b8b0cc40818dc51a653e0629b8e22841b16641064f7f896e0d127bec331004e2bc27bdc52d1961252625389488fd31fa40ae87f09ef316e43334f61815e0f927a6c317040d27260e18bf0938b0cdc1c2838d0ac23d342af4949938a252427b89c8840f070c1034afd95f62bf4126466182163d82327c64f0cc124ae0d981aa878f0a744954081878e020404d4f77877a10f27bac2c5013d08be32b848d045d3dce6ce8c6a9bd73a4404f46698baa19a24e1c01d0026270c09a80a08c970e5c70284430c9637aa7b8c1b50ac110f620480ff08793dbe07886371b2114d61cd85349edb05640d84f6b803a004c04c4f6980fe03d404c4f67893a0aa245fc0a1117e026a18fc663072e158a104c31f0411333e29e8cce9ecb32e430485d908853d3e10c8f4e9af707146bd4d6b9ad637427b1c1c31b4d3a5e74b8dd08633166418c820c9ec303dc0a44e978392357c68a81b30c460a2a707c21b043a06c247bc0f101da2db2346ce0f1d2e23dc2d5868c9ebf18d47664f5d9bd2314a7acc0791eaf070c6564ee78c663b3276ec4e314dd36de0d98dd09b3f0adc0d74d8589b629ba6b3c5f50b05081e0d9820697030c5c5c04ccd8be617d436b4cb38a5a33325e6cd9d16712e060d9820c927b) (q (ReplayFast.packedGroup 6 0x157c2b183c90a16193452c40c780a20fcc27e406184da181a01cc5d9180500de0638039006e0182063c05b00ba063c063459b88660f4a2cbc43107a507be1718ccb03dd085e171859700f2087410d842f0b36070c0d88de9195a14ac3988033155a1dd410b459b9bd21cc451b459780f20dec51d821d0436070c6f481b1195a2a9c2958215158d14d6253898e89bf0f5c502442f80f20dea171c2e30ace28e2171ca551cea298210fc13300d9034e0208a46806700cc06981ef843a272456a40d381a60b8c73a8219043e07bc0668ecf164e2afa0f7c03303de16642a18317036616ec2d8821b04320b3c16681010cc9107e24481131ad90b8e0698e3b05c50d0e4f8850b06c90b8e73a8a8683df00cc0f781ff03d63a341a18acf083e2a9a0f7c54301a639442cd81ef1cea0b8c54341ef806601e40f783439cea034a0f7c0331ca216d42d88233159e107c5538a291d1a2ac40f783430c16252220fc03300ee288419780d285c7034c0198597159e32cc56a40d39ca22b7401987311bd22ad2019c03301a608fc11985230331034e0198a1101a5077e2aa86911089034e11f8233032d00ce069803303be06042ae8a2083bf034c0198e510652150c2cf81df01fe394419485430b3e00cc06981df085e14d472883290a86167c0698033043608640dd841f0cfe1b0c26f41df847e08f4119824103be0b8c07e873314e50b8e0ef853505c63e5229ac219043e14d2171c329083e2924171441f8302286a171c21b04320c6c16841df85c60ca4579828d0a8616ec10e81df1a8203d429581bb05e10b8e2dd85b10652150c146866d043608640ef8e09037605740ce813b1159077e2dd85b1051a19b40dd84de81a739445308a550652150c296859f01a615242a3863b093a296c41584ab1499034e06c831b01fa298452a83290436086417140339ca2086c10c8fbf0066298452a832901a6036418d81df05c7292416841df81fa0362069ce510066295419485430b3a13c47df85bb0b620a3406980ff14b619b431d861480673efc72881df0652150c2ce84f100660b8c14681bb083d18566c9896711a625b220fc21b0432250449f828f052e250c4b388d285c7078407e81bd1c1601043988a66806713c410e821b01a600cc295822b9c1a06c2069c21b0432253448786c911a6034c14b82991215034e10d8219129e0a84486403389e21a3c10d82190066034c4ad894f121a1adc36486c30d9a258c4af896112ba18442e58e4b08463c12069c03309e20ca4347841f13be034c30a822b05c633fc4b586b713291856019841f0c2a1904679896c8c831adc66f8cf3132d034e34786c90d5e1b1c4b789690c82034c3a0461589e21a3c385870f0e721d2c725864112d61b0c30a46418d1e1b24363896712d211fc71346158d1e25ac48c89930d9a389c2118988883f1a3c10c895112161adc36486c30d9a25644aa895712a6185417185c7084609e4759864080671a3c10d821905fa00cc4a782d7083e255c30982790e061d44389830919b2255435786c712b2254c23c8efe883f0b5c34786c10d521aec4a9895912aa096c184871101a71d3423c8e7080670bf427883290d1e094446882d706121c5438887130e721c1c3848e4b13be0ca43478e51047e08f41198241043608641688a7f073e107c5398e2700661f8448d8a3501a628ba20fccf30fc2246c4c98a2f0d8e107c4c548d18436250417e821b09e2234419485430436086416881ba91a3094434786a90d7625920efce5115ba077c56a852d11a215224b2c96312be3b6c743494d843608644a682911f2d253610d821912160a3c48648d191a20bf410d82190c563f0406680fd05a1234672881df0b3a3efc468894d0a3e1b244b2494d89e23bf4066868f04323a9c347821b04321adc366894d127e253c4a9895512b20b0430985c71712242a4a6c21b0ba224e44a6895f13122654160861312322e262118b890c813bf6347821912ce3bf436189571272264a77ec9670d1e0864753c95112d624e612a8cfe91a33efc468893912cf1b2435d896c92733efc0ef8e510b3a234414684f10b7616c410d821911a6243c4b6896b0d8219b44b4843907ea259a469c68f0436086435b86c30d9a265c4b089571326262c14a8e4b12361cd4092874d1dfa24e2468cea70d921b3410d821911a6253c4a989550532242c1fd813711a1234e14b82a112ba257c486813707f6234a753c21b0432254414b895a83bf3e6c7cf8ea7019a06f42aa81df1b27086c10c8d931f83086c10c8293053a253a7dfce510b3e150c1948ae514aa08f4119821b04323e6c7538325019a1554182895112b60a5c4b64b9d89762e727dec6291b2d3ed619883850ac213127d1c2ef0d113e3617682eb1cd53e260628b98940f0e2c011424b8496281a7b1c385071a158a7a7c395069917b61fa877884f70b8413d42e7889a0b9c2f6479f8f3e008a735c03500d538161c3846a82e70bac0b98f4e94a7332c6164045808a294a5b2cb6501da2f626e0c5f30bea1b3a5efcdc117be29ea6e0c6370c6a309a694c38d19ab00840d841c7807e071c03542a587d21db20bcc1791a52139415240918a161672043c091010d2e267598cde934b099c66a8f391349036606680d90e662e225c6c4051b8228625c2c4810c66286258ec6331b212b16206840b1497) (ReplayFast.packedGroup 6 0x33fc6b18dbd1b7e139c2ba8553035536fe1988333112213e4442858110a136f66b18cff039a13c455a8d9311222f3c449869d10f2051c3b94d93866e0ccc2738337066605bc2b987df0fc61a443f24d6389e20cdc1998d6309d608dc68f4d7f8fc61a543f24d73911605743f14d6399fe07346b185550fe5358e27881cd156a224c6b188950d2a329c41f4d63839a224c67f84f1071a0e146b1883f131e158c2b887729ac72ad419a83330d4221e44c28f390f1a21841f6886d1ab3116c1ef4d2b828a026267fc4f1039a0cdc199888f09d608dc6028cfe996732cc44b41cd839a13c41c683850c0a34aa69dc4f50fb934ae0e68cff99fe225a68dc271180933fe2fe8ab499df17d430b8d9699bf07b41018ee88ebf0e341c2865f036e158a0e6c1f309e21d7c0cd81cd19be336402a877109e61de266cccd9109d337e78a875f839a13c4198833319bd073627881cd0b2a1d7c0e684f10b2a0cdc1988015003e0ccc26185e50bc633fc67783731a17014c04f4cff956a17f43ef4cef89ee215265ac331066601541b941cd83e633bc2788331066e130c2f185e50aa60e340108015003e06ac0e68cb5013d33ee42a88570d222162677c4f1150707cc2d0480b86620ccc54184cb15451ffe40587fe956f2f9c3f1475f956e1d6a2cac3370662175c26141f38b2a00843af81f317e1337e66f836f109d337e198833309ea0dbc3e74cd989e621522cac595036a2712659c4f70fb930161c6838519f6181c2eb855a979f2f3c4494bf98ff21fcc27b87c497cf1f3434f87de979f224434f883e961720d442a869f10ad16562ca8ab5071a0e2c1988b0b0be617d44ff8aa3113a225c33986970d322a5c43e8841026634ea5dac7dd173b057440c4b899132225c34f8840964f2c9c43e4b0b8b2a0e341c28b0b1ee12cde09e8880964f226434e88969617076410b8b0a9633227434c889696172c2c1c68021036a06ba585c595070a0cd430e8d1305512c2644e869511312c1e42a8b0587de212a581c78507f6215257fc33506661de41fd83ef0eaa279c3b64ab789ee1de215dc2bb035d1cf639e872a956b2bfc55a8015003e0ccc581899b160a01d459b8d170302278c6be83bd0176000c55b815e960b2ad403a8b03133632f43988b42960701e455a4aff86620ccc60a873118411d7e0da875e956b2ad4576c33106660dc43b44ab5956a3e4c06487690662308400a801b00b21d54292877907f2345a55acf930ed22ad43bc851f0eed2ad67c98ab515da0cd419989e70eda2bce1f58d1695db005400d8ef10eed2ad67c987690662005400d8333182a0e6c06480590eaa14943bc83fb07512ab6199833106dd29fe4258ef70f0926261fb83f9131129ce42e886514cf0cd419983fb07de1e1c4f3885a8bdb17b477a49238662005419a801f01923b8a48fc79d10420a6442240c1814a03021e5c219148e2bb472943c7923e0f1c49143c588120cc41e583c512cd29862d78f788b6707142d94a5b81ee042c6de4a59813a3c8c04c417582ea33b42be4a558d7e0182523c3371bb928e604f89431d2107460e8853d036206ac13e81ba946f0d9c6df4a358c2e17543538666944f1a443088e8e9327342c4c9480d99de0fdc1fd89b89017203434f880a94371aa46784a17814a0b6c37e4a159e361cd24cbc2c71e9126562e485fe93270b64183498f8bae358a4b7cf0d12db03cc372870c8087010c1b2496b97f63a024b4c47708ea2dda083c0d1020d1e9e6d383e284a7094c78b46218f2a1e640ae87a68ae3188417786b7040a1be42b882ad058205042bb8a2717cd188617782050d6e05042b882c10df21a1c4b4861f0c42081435b896e8c1309b43044969803e005404c4571840a0bbc35b83250ae2188430f85b9027604bc4b48239028e25ac52e896d08d20e4419983e292d718842bb896b1ae525be1c8896d8aae167a2b8c2050d6e0bbc09d81411bca1a1c09789690ae20bbc35b86f91ed606c24b5c5571afd25a63118cfd19561a1c6ac8415003e34ac2ab81ba8df3098415e83248ba3174415086f88b0314541b741758afa05d42c0496788262c624b2c395179d255e319848312ad258e29885870af924ae5da8c268b6714f46af892b195616ca4b0c941198510f621e8b0092bf06dc2b0495d881a1864221443d887a1ccc581495b822605324abcd53075110f64ad8957087a0ef41e68d1715fd10f61cb843d1d722c124adca17142a03ac4ad89511aba2c2a4adcb0919962bfc3d58d99088a3a8c582495792ae2c024acc48d1e01255e5848afb160d25460c5859312a125566698f3913c1254e1c9802706da3b141a384b109720f146e5864f0881254645c8e5e929f043c5fc494d8a6e06dc77d435d8bf217dc1ae4361836e14dc6628941063d0d161c9840b081a378c1a283cb071e372c26d849b00320d824a4c58b1cfd250e7ba809a9283102c25748bd8cb206dc45e493f9c9a3e1248cc38d00420ba417581b0921f145c02e42b5856a06ba485c5df07a5234e32286511b2d197e326865f1b2d23460ac81cb1e5911862308ec08fc305ac2b484d2820f0b8468d81070dd71bac386474180f2317c085801700d51c4603a8c048e1f1acc34347038c2609ea336c19b12f1190624e8e148c2b0e540148f4f180e2e722dac3c90135063e01485371bea0e5425b83491e9e))) (q (q (ReplayFast.packedGroup 6 0x1f0466b87928c0f1a84351889e84472ad40b781db04060bf40f982230fce1ffc3038b8892331f2444f86a311011f9e4c2872d1e721f4600a801f013d181e2bb85a084472ad41018015003e1c843a4872d1e72261404f420383e62ad41988203044608642f086070fa2365c30b87210ff2155444b47218d321c843fe47d1949e0c145324607871a00841638d9e84472ad411186070a860cc4127865f1aca2a2a303c66306622a34547865e844707cc55a838d070a0cdc19882230c0e29943808bd5090227da303c20303e62ad41c68385066e0cc41828a4f0e020cc45c983350902242c00a8335003e0ccc04f80a113ce04e443f8a730ba70fac43445119706060458b4223949a0c14531416f8c0e05bc101c5d50be60e341c283370662005419a801f197229ac68182330e020f4c04f416f8406181c288816f02f2150c55a838d070a0cdc198833506661f443f38e8b19520be42af85271cfa068c4cb82230d4621f422d886f07d6165c431422391122244417881b0922094414785d304451f9e55a816f04061f443f389190fbe148c42a49198d321f9429188588fcf0e341c2855f0e42225a3e8c2030c0e2ad42a88b190c0e15640b784b5071a0cdc01083350f6b33d40d74203840605bc3e688410f2b148c41a47818aaa2102334c2711971165e2ef85968c0f080c0b78ab50cd2181c5c4852316151d264508695113d19a6101816f156a2adc3ee851f0f9d1446101816f0a221f341c68021035606c467f86690aaa1f72334cab51afe32ac3ee85870511146e2f9838d070a0cdc30e87010cd114460b7838d066e008470781b119fe14442f985210a36181c5f5861d0cd1144667f838d004206c40d5820302de2ad428881df19560a242c3884083bf210c42381df108114460b7838d004206ac55a85110e42228444b86950aaa227a390c69f0d32228c2aa889c8a2333fc1c68021036232ac14485870afe144442946dd956a1f2434f869511d62282321cab5108a210c348869d108e23ac41d4607871a0e14290851b0ab5080e0f9838d0042080c134875f02de080c30381b7071a0e142b085171ec5181e101826903e60e340108919064a0ac615882c3035d080e10186070fb9093e1948a86840705bc0f98ab50fc61f742c382030fbe1a4434e87e50fae0bbc343868b11d6183c311844708b61ed43e587d3015a093c13583f30f01093e1778325027e0a340838794840705bc0f987dd0fc605e42a1838d070a1424289826d0fb6158c3ec84910b9a12b438f8749150609b414682c1055a1e543e586130c86109466087d082df080c0b786dd0e420bf41274721956a2e2468d87dc8dbb05bc101817903e60cc45cb8a9915362ad432f8bd9060a093e3ee8269108105be0bc81f306622e5c54c8a9b156a1f9c0b7865f0aaa2f6418287ea82df1f9c0b78f630b2a2ad40bc81f306622e5c101824f156e098c3f58331060a1a7c3e48bd905aa172e09e8778849f0cc43f1884504e2098c182889f17b21dec3518b3705a905be3f38203049e05bc0bc81f306622e5c2a18ab50aa61b741388263179e1c8444f8845111620742e583050922088a390c2030fce154c36e8271156a1c843e488430d3a20ea3e4c69f0d4221fa390cab50fce080c2a986dd04e2098c0bc81f306622e5c3e48720980b1e4434f87828f930cdc1988335060a18dc421880f184a1a441508297108e1e7441084330bd233d2390c179066206dc5ec46dd8406093c0b7817903e60cc45cb8543156a1f6c55b87cd0fc61f643968305092217343e48223895a1c8436e82228fcf080c55a826d04d21f7c30387e30d221f943f385710eb51f9e10182690f89181e2aa87c4840705bc0bc81f306622e5c54c8a9b156a181c32f8bd9060a30142aa87c50fd61fcc66f81ed040630dc3f385690ff9301655a817903e60cc45cb8a991536197c5ec8305108207cc541c38d00421d7e5f681cd0649181e55a838d070a181c6028561171224640f981b70649181e0b7860715061d7c66f841919fd364e00d8d6380de04bc039475f950605e40f98331172e2ad46b185771b7a0c145ec875f1506358c2bb8d929b7b21146c9c179156a0e341988021003e06ac0d881b7195633f45ec8dd30c6e30926b1c607150605bc20c8ee88ebf06dc3fd460782f207cc1988b9715322a6c55a87e31ac62adc3e68607060a175c3af8bd89ac707cc55a8919064a2a0c67f85770fca1a4c3eb81470eb533fe1c68021036e06aa0e6c2e9036105be19b833302de1f740e6833319fe05e41988a9915362ad46c985030ebd073619b833309d6090c11b84c902f207cc1988b97156a2f6419281cc99ff13240bc81f306622e5c54c8a9b156a197c70a8bd9039b0c146df417999fe358c0bc85550ff233fc0bc8555039a13c40f98337066636f427c8ddd0fe615cc2734ddd80662ad46ee86991b7e38543ed8e271dd21682713c2690831385619b83330bee13ac32f8cdb846e336a6eec337066622540b787e49b7f0cdc199883f02de1f326dec55100662ad419b8333110a17dc27384eb0ae6197c11b8243111a0c9434c883c82f3358c67f81cd09e22ad419b8331066636f40bd8dbf09ce13ac2ba85731bba33ec1b9817909f2222c348888c82f32ad41988021002a006c44f88a10d2a1a4c421887f028e05e26eec38d00420ccc2788337039a) (ReplayFast.packedGroup 6 0x1fdc29084190355181e02f84b50f8a29ac3f445d1956a1a7c3158061071a00845c485d10e910b0e1c682c301160aee02f866b0596008415d42c38586022c55a889f0d32228c0308b89071a00842ac85d18ba206aa2f5c5e5098917461c680211bca188c0d741eb83d607b2036c01b00da01bc2bb88ea89d70e3401084ea8ab32ad40308b8900be0e34010877b09d707fc0dd859f05722d72248c607110204f43bd42c38586124427582731a3e215c28f889889d70cc419a84eb0a5317641e944eb802a007c51c44b5866e0cc42eb84c489231fec161c08b00be0e34010866b0baa199430e82cb035d022e1618799011629ac3d742c3802a007c110809901161ebc4c28c030bae1eb429086208117022c030879d00be2ad434f86a30d321ec43d287b31d2a177c3d083f90efe1e940a18756811701843ce8ab500360afc16187af0d461a643d287b30f5a3a2c0458072858701843ce82bf00be2ad419b83350be60b0c3d2869b0f5a1ecc175c0330c9e28d2161c0610f3a0afc79d877f08621e841c58385066a0ccc7b2823907c60fb43d142bf956a0e2c1c28015003e1ec4221869f0f5e00e47d742b187da21ba030c2bf0562018402f8ab5066219ac5ef8898857f03fc03087770562005400f814101322fbc130822885630184158838d00423eb415f80150036007c04c8141025601b215fc38d0042077a158c2bd05820b0c118cab5002a007c04c80a1028a00e45934201871a008415841fd804237420f6c5770b3d018603081ed04da07f454182ad071a00840d8805f03a6167a030c06103da147c3f641ed83da2ad46c981f305d61fe43f78697040215dc3fe42018d2e1a743fe8a1b0ff507b60f681fd00be06ea0f8cf3717a107b60fe805f06621b8455a82bd05820ab4161859f03da051c09987790eae1dec3b287630eb218cc12a80d10ba107b615682c3071a008410f81cd8aee06c20b7c45f19f90186030816f02f307f41c6802103e206aa0b7c05f0b4601863bb8337066605bc0bc81fb19b613ac02f83310462223c09d87ad003e0e2c09780e5071a00845b2806103da073410040619a7632cc44385d700c108c60fd85a282f3017c3fb82050b4505be00a801f027605046908015071a008400f81df0131017e1988179066627940b782bf0462017c55a8337066a12441568f63096a33d40f9821e892305bc1c68021036e06ba10fc21f0922220c348888089231a5c34e88a2843f227c450869310fd07ce00d8147043d077e15581ae82df017c0f9838d004205bc130875e82df05bc25a81df0a2a154c15f8231156a0e3419b8021066a1c820b7c1df0b0e0cdc19981f300be336c277823102de05ec294838d0066008400a801b003e12440d882e9064a08e411d826b0a12375428dc13b01311426198833306e112460ef8587066607cc02f8cdb02de00cc284833105d62fb411c823b0302124459085a50755124600a801b00ea375215fc1df00be05bc2aa8551057e1fa2118c1df00660e3401085f30462155432f851b035d08c602f826d004207cc1c6875f03be08c402f898f071a0e142b1851f0b0e0e2c160830d1c421c3c248812f028e11ac646884c8923077c144c51f0ed108c60ef805f131e0e341c2856303e606dc14441df80be0e341c281df0ab612d43048230851309b41c6838b1a462bf41924231871a0e140ef855b096a017c1448ab5164e12441148145046112461c683850ac20b0415e8ab5164e005400f8d2a8513017c135826104632ad45938015003e04fc04c41df8fee017c0f9838d00420b0c0ef826d0ebd077e0f9805f0586336c0b7817b0ab20cdc199852703be13bc72a82eb0df220640ae888683bf05bc0bd85591cca017c16181f3071a0e1419b8015003e0bbc30b86f9064a08cc13587011be6027a02fc1df036e017a0efc1df00bf017c3f541df90061e04748828900be2ad442288430d3a20ec2e3816f04ba17ac3f3883d03be2e240bc85430346209417c8577104220fc3458643042605a4248845b0f6e12b441c82e10e3e02b4118428980be2ad43c0884510063a44421869d1076077c1c68021003606c46558cfd0512117c69c4825866e0ccc2ba8ca48f03017c3c0480380be05bc40788250ab2200a412c05f101e017c0b787e71007057441e47e780be2ad419b83310aa62e242eb820309851ed60688b5a8a130cc40f985088e431ed467d4203906a080c28c8b888603080c180405f83e6017c198850997220ccc111c731171d080e28a85131615017e1118203156a017c58487210e92147c28445118a22228c34d88808a231a8434a88828a13215c34a885880bf088c10182fd156a0e341c2805f0ab60c065c4851910a5017e111816f156a080c2c387e70a26017c350888b02ba29ac40e405f8406088c0b785870fce144c7b1851f156a0c140f9830100be2202180c22302de080c2c387e70a26142455a8301060a076c0bc85430a22200c43c88771bca17342488623095a209478d871c8a23080c111816f0b0e1f9c2898f630a3e2ad418281f300bf05ec19880150036017c02e851080bf05ec19880150036050c02f8511836e14423f3cab5060a076c17e833706661ffc6548de51e162f3c3078623088e05a430387e70f921a7c36e845b0ef220bc3df8871027a02b408387ae8fcf227c3bd8831110204f409881430f62)) (q (ReplayFast.packedGroup 6 0xccc42886f30f9d03a655a869f05fa006c3d78b8903f203a4096882f0c463794039412d956a0bf40968c05156a04e448c412d8526184c10982fd156a1a7c48c81f903d603a43df82db17120964052812d0dfe042608485730aee2f3c0b587fe8213059c55a8337066613bc5e7816b0ffe3c2c22381090dd609e20f5cab517120cdc19985ef0be22f3c438857309de116c121868a825b2ad434f80e90f7e0a4c16d870b19e503a655a8127123102b655a869f05fa005400f80eb053e09c45c4891903f203a4056809917de026c101882f05ae04b43df82fb08be3a0c0f5412d86620cd4068896f083a0f4a056c0eb156a09c448c81f901d20a7c34f8333025a1efc16482db012a3d2c40d821110e2094478b882f015a1bc467e86e7088e0422164c29f01d6005400f80a110ca080c212882f05ae0ade068896e84e303ac00a801f04e200e453580a084e303ac00a801f1f5d07ae5e781eb0bde2ad448c81f905fa2e2414f869f066e0cd420e83cf19ea20bc10982d7042202543c8825912de03443df86dd077215dc43887ff015205ac37f870b05bd084614f80eb002a007c40d809904a23c5c37887070e0604b43df41eb8bde2ad40fc891905fa2e2434f8331066a0f4c47e85e71d0a379440d88710ffe08441288f1705b205ac37886fd015a1efc0e6c2fb1e65022e1f6884a80db0c04420405f8116017c03680eb002a007c05080390131040e44c86a110f9022e535805e80c317446e1405f80c22ad400d808b0206210c42286910d3a211c41d81eb00da01840818ab5011621144218691108e017c1988b890dc218cc3168635071a008413887b7039a190a138c82101a225b413d4103956a022c48c81f90036040c0f5c2f50c4605bc69c8686820707ac045806d01d60184168810283d701b40758ab5011624640fc80e900c22e2402f820302060b4c0f581f9040634a2081c06d01d62ad4045891903f203a40308b890036040c47585771dad040e19882710d3e20bc08187be84e30cc441881030f81080e19b83351956089c67a40e98716007c074816f01c907e63a4869f0d32228a045c08b0592017c15b806d00c22ad410181f90cd5080e10c85e119de007c075838d0042005413888470d2e20ec218809b04061d0a167c1430ecd09c610c85e119de007c07580150ba210c404d826504e10b2603680eb00c22ad400a801f0666028404c85df1e960b2421882cf0d46174443e82eb8bea185c0198d96859f20e41f7883a859301b40758015003e028415dc5df056b0cc419a83d282070a443da408b80da03ac0308ab5002a007c4218103011610c40508ab500da018442181030862017c15b80eb002a007c15a809a856f178430e82b70ccd0ad613285e104e308a40fcc38d0042080a045c331066a242c02f866b00da0e34010808b0c3a07e4101c2c7035d07e60758015003e0282045c05f00da03ac00a801f01161992081c0eb002a007c2e8887f0bea185c30380331b2e177c045c5e1014101b6138808b00da07e40818e9083f301b410182710116017c55a81f90d3e124455a843505920aea0fcc06d040609c4045805f156a0ad40fc84350577178468485d0856b0e3401082b483f32ad410189190b96022a036c2030116018402f8ab505d613ac5c4891903f21d2403687f883f30bac15d849d09d6022c1388ab50406246421985e900c22e2402f8337066a1a7c34c881d114633d40fc8559059d07e60ae87e303f21fea275c2eb040609c40458ab5086a13ac32fc87d0c0f1a8c44b44eb956a080c175808b04e210d42e885f508720aec02f8337066a00cc32786070d46206c0ae84eb0ff207e60fc81ba8c0f217443f83f907d61e2c77b88688ba31744441869910fd1746351869b114113ae3eb86a30fbd0c0644e869b10f90bae15d82eb06022e7225ac15d10290c0602f808b05861fb4275876885d7181c78a82c30f9d0aee10182710116017c55a82bb066e0cc421a82eb1eb621dc351888885d70cdc19a85f3096a21dc34d888705d6223215dc203156a0aec445869f110e2224162c84f05870cc4199851f06dd0aee55a833100be130403083008407018402f8ab5066e0cc415d84c50982177410142bb84e2022c030883d0586197c4228435087220ec41b82c50f9a344415d42c580c220f432f88450116174416582c50fd11746030865f108a022c138843510761744030805f156a178474886671086185c34b88468cbf0b0c0308ab50fd6197c42186910d3a211c41d808b00be01b6275806c8cbf018416182710116197c78a87cc8cbf040c74885d182ba203a162c2c50fd50aee1fa884284e3022c138838d00c2174415d88448ba3018402f8ab506621744260883d125618cc37088408ba30cc455a805f17be018432f84b5107a1c042e887cc8e03149441a465f86622ad402f8bdf0c5601845c4879500c22ad43158be70ba2080c41e45d182ba1fac162880e856b0b1415a42c380c22102138c08b06622ad402f82c317be174416282b904e22ad434f85cb0f9109c602f84b504e21826443881902ba181e3ee890110a5106619a83331ab109c602f84b5156a0cc4370863304e21064495851f102205743e744198fb2106428f884e8833017c19880150036341c6128985030a01645914271871a07e41388521033210647b645d1871a00842e8860704e2) (ReplayFast.packedGroup 6 0x16402e87771dee0234363826b0a3e099c15882a50fae12d443b42b183ce005400d8aed00b201743bb808d0a3e1cec3b5408d811a1de2157c3310666142c1b7427386620ccc2c9836e811b02340f38aed0042007c00a801b1dea016477b83ef0ed902360f3801500362bb402c8ef701d201743bb833106661b342c0836f09e209cc3b380e90ef609740f3801500362bb402c87770eda1dc4157815d0eae02343b142af853e1a3c2e385ff0e6e1c2435a877d144e0fcc3b58755127202543b142ad8346077c3e542a1975e2e7c2658bb285331f7c27987d884f70cc419a85e707a509e61c683851f5509ce0f3875a84e3226440c829d108109ae2eb80150036017402c85191301097e16b840303bd095619b83310bd5094619b833504323e0a123c5f30bea1b42068c0d110dd08c644b888f09e6221a0f3c1e70eed087e42a83f3109504de539813707f20fdc43f41378f1604dc3c841f5843e1e240fa8786843f087c0fa83f110b9087e43483f710b5084e36486b70423080c0fcc21103f221a41fd887084231e2c3c883ef0f11080e1c5833506660f7c1f180b508d507f619a8333016a0f9a0fcc3f307e221fa0fac3ed07d21e2a0f3c1e71f2507b62b482e483d7008400a801b003e07320f3c5230ed1077e30982d7052609e20e6caff1de905e644f8995111502a60548039108905be19b83310b8a17342e384c51111059e2258874826f0fd4533413382022562095c69305cd04262ea8a54820f0edc23040398c5600e2081cccd0c0503ce70d89f081d300e43bd40d187e61e3a052c7e90f8900e605480a501a200e441d884101d209cc41a851f1a3d03a6420878301d20fdc41b40e9815a20d201cc0d10152029401c80e9108e106441c82cf106e0fb43c140d1814a034409f8039003e00540a2809a81a30294074838b066a0ccc0688245047a0bbc17682e902ce0c3444188330f8611ac2ed83e7103e21d414b8a7881a30344052826d064a03cc08180a5055a0344074838d004206c40db860d03da2162081c0e9071a00840d781eb0ff903ce06880a504da0c941c6802101e606bc157838d0042077c11840f381a20294136832505821be411840d181d205e444e830f014a09b40688e9b0e1d03461c681fd03ce33540748179113a0c5c052838b0662008400a801b003e0ccc6558cfd1c8a04346678dd101ca07ec0fa813700b2214c2878372814b2ad4081869d01d202a408388471076029467e845b10720fcc1678782814b2ad4081869d0152041c41d80a502621d9a052c0a9020e2ad4081869d1076029409e8766814b02a43db88210c261e7448f827b01a21c2c38686f50dca03cc2128837014a1e0c04a880f04aa3c5a052c2e1042603a40548847156a2e24052810904bd041e55a81030d3a03a401080150036007c083821f164e3bd42b887ee820f2ad434e816f01d60e2c00f8133028e051407287770eb21df43aa810702561d92083c0a505de1ddc109861305320b8413d81070e16111c12f8a5d1d0615dc3b9816b0ec105be0b7813f028e1d5a0b7c021002a006c00f87a502763bd2095c1eb1955040e07480a9071a008442188a105de040c130812b0df2077c192412b8152210c55a816f039a2c9a081c0a91086040c0fc816f015208c44214103903602a442181030542080a081c0a91086206c0e681030256094c3c842038f5e07e609d877882572ad4593887f0152210c07488a105de09ac0958137064a1efc3d7842303d620bc17082b683d70e3401081ea82072ad4054884301d222840e68b2705de0e3401086f10e0e040c3c8826b025604dc19287bf0f5e1c0c41781eb8c460ab46f281aa820702ec0548843002a007c28d877881d302a455a867101d2087c0818691108607360a3877882df08143bc41038ce22ad407480a9108a040c10f4167871a0e2c12382e91f79040e0a3877a81d329ac55a810302ce03a4365860882d32064443815d0fb9059e44c869310f9040e10182c501d218340814139909a00e4424410381d2329c29087cf14d6057440840e981522104161883481532ad405486710d2a07e458482c310ad02a605488a3156a03a448c82fd113e040c4458b0b083221cc5c4833106660fcc1f5836f0f26219c2918095156e057440e4103956a0bf40748b0b01d22ad417e8b8906620ccc2c040e9815203a442b8519155903a605480e9113100e600a801f0072330409c8d2481d302a4074851f10ad03a6054872d10ae24046b9881c815b147c79c40a9956a1a8405680e902ce02a428881031bca16ac68c82508153059c05680e9042205bc0e682c3104a216420c8de50b56183c3118c031a321f3c424884f0f0a212c411885104ae05a42e780a90be20ecc10982d714bd07360b781eb110d05be55a85d71806080c58488630f1e10641584167815a03a455a816704e2084415f816f16120b0c42c416f871a0ccc20c816f11d6073430782db0592140c101857e85b72ab4161850f1e690b262b388530f9e2124427884b104615cc2e783b304261c9442842bf920221640e685ab1a32214a138cab50d420afa128c27104a10afe0818f15057e0946128820310ed0afe55a810304e3147c42642518fae1cb425a421186620cd42ec8139057e0f4a101c5130b2907ae42989010fba29ac5ce4167803601ca09cc331066a10cc294412d866e))))) (q (q (q (ReplayFast.packedGroup 6 0x156c045833b0a1102a633d83e30482365a01cc3310666022c1b78061007202a42cc8593018901b60f9806d0a2a022a036c1f304de01b403080390152022c36c8897059e1064068426f83e6018401c80a900da1b420f9c33106660dbc0454137871a0cdc15e8fb4807301840f9808b0072005400f813705ea0b0a108c05d03f60b040dd41fd866a0ccc23283de826f0e2c1c28097812e110413d403980c208440fe81370d72051420c803910e6227c1f98792826f07f409b814100b909b667a81b083fb084403086b30072219c02e81fd02821e4c1fb8880842307cc045805d059204dc0308015003e027c2f9838d071608642ed8d970c520aac00a801f1bd5042619a833304da29cc09b887f07d2279c43840ad907e0a44414406d8a32022a030c05d0662005400f8333011609bc170830102122ad4030806d0a3e02b41b9872d1a150426170826f0116017428480530422195c084421185c209bc180821105120b94176838d004206bc02e838d00420aec16542e5843618741724211811609cc10882ea811b023427c84f511210a962ee82a48423022c170805d00a61aec108430185da0bd609d805c85df076406242ed8116005400f82ed059e0bbc2f9809903d6191c53542ef85c2022c167821184de0842176c08b00ba0cc419982c505c209bc08442eb86620ccc1b9859901890ba6174805c85c3007c170808b059e0054158809a85d3148c65a42a5866e0cc415242e780ba0cc4199836f06e2015429342e58be617546cb42e1827a017216fc33706623d6a165c2cb03750b6e00a801f05870b3c04c426f81160cc419982c304de09041198b6b059e3bcc7d0843103f10b3e02e82c986620ccc16242c381160174198833305860b1602983708587007c2fa861703d6005404f42bf871619ec23342bb83d206c215ac6cd04250a2614486d71569099e446881f02ba1f920b3c2571106059c3e1425784ae1ef422487ba84af1134228886884030e2c101846683fb01740a380a883d70cdc19a81ea83db0cc419a8b5e83cf171c12d8bc70bfd07362e3825b132617fa096c03303cd022e4298033025a022c09581cd03cf1abc15f80a8839b022c0e6884c825720d442688590256073642a8b03109a0ccc1fa88491e962c1209ccb03109904ae34d8ab50d76215c095828d053a3a44408412b8d362ad435d885702561d4c68287510e12184465788491d12095c12c87cf0f0a148439d412b9dfe04ac22384490f7207f4425412d8116017409681390282214c019820119dd04e6096808b109a216442986c3156a1a5c7878854825b215c01c812d0d6e214a096c8570072022c4268203160e1b24429408b90a6022c3e7812d056a21540f3868f0d9a1b0435a883510ae216430882670a2e04e40f681cd1001079e04587cf056a21540198ab50072215c0f988350d32216467785df03cd0ad63638f14827300e434785c7066e0cc419a87510e1204e442485e307a6337420e85430c79073602e83350666073477f426784b600e434785fb00ba0cd4199884f19b207bc39a87230e9a1f8477f8801039b111c1ef8069109611443dc408b80ba022c42a8267039a0ad442b86c1156a0aec0a3883485771a640ed88591d16200215ac08b10aa213c19a833300721a3c36686b51e3e20d442c873503b61c8c3a688011dfe2094223885107be2af426a41cd839a215c01c85c70d1e1b3435a883510b2076c30882dd10021fb4412855310a2095427b88111e3a0a745fb87351b4a1d34296867484cf022c42a825d0042005400d801f04ce073442b80390d9a1ad441a8859056a1e7c0f382b786620cd42f1859a856b0b7430880390d1e171c19b8331053e0c1c38a87130e721c242ff8a270c7e13c4424854319b907362ee81cc84cf022c42a884f04ce0ad41588856856b097401080150036007c01c868f0d9a1ad478f883510b21cfc0ae82dd1a0a20441838097053e1e7a133c08b10aa079e424813987d60fe453f408b88e20cd419986c7027200e442b8f3b19721e1411c83e3011501763bb826700ba079c3b4405d856e01720f3c77706620ccc1b7801500360dc47788ef703cd0a962a88515097907ae10c85e10b85042610182bb03e901763bb8109156a017435d81ea83cf1de43b583eb0ed9073619b83310aa21312084c10903ce1d9c0e6876e8513197c42041e780ba17540f3876e84db04dc5398ef707ea174a100c5df0baa04da0f7c5c909e617fa0f3c1090ece017434d877705d61df20e6c6a30ef104260f7805d03ce1dac2ef8109002a008400d801f056a10c477a81cd040208d454141cd8042007c00a801b039a0172100c1ef00ba079c3b585df02122ad4192823304da33bc3bc86970ef907be100805c8213017408486c30eed04260ec805d00be07bc14485df19de1df408482a50edd0afe2ea8cee856f0174158c331066a165a152c05d06620cd42cb828983ce1daa137c5df19dd09ae40d815d1111079e01080150036007c0f3826b1dea1ddc02e86170bea0cdc19a80330b86175457f426b80ba079c137876d0eee099c1f5877883cf1df43bb81e702121dbc133877907f205143aa426785861da2084cab500ba1a5c3bc8777051204220f3c05d0042005400d801f0d8a1afc2f641cd8d8a1afc0e640e9913a15a4447408d911213dc442405d81d2079c00a801b15da) (q (ReplayFast.packedGroup 6 0x2b401c805f0d9a01740a08212815b018444880ad1126171c02e808d0fe607fc09582e90fb600e402f868f107e076c40380d1034615dc414859d05260b5c2788a151e390346030883f1126224409582e90fb6097401c805f0d1e0cc419988950da60b74068829f06121c542c087391e3e2212068c05d027a1ea2056c05d011a01843f981ff112204ac17487db04ba00e402f868f054a1aa43618885112a3c7c39f8d05015a0b2c3d440ad907e0b7401c805f0d1e3a1c18580ad03b6068c403409786361b62046c12b06620ccc1b7805d00c203a402a808d02d21414447408d825600e402f805d06620ccc04b8a8b06e20234246813d1245025e12a812b05ce17dc01c805f06620ccc04b808d1df20e7c1ce8c131466303204bc39b1df2023610c838b070a0424036809680c304ac01c805d06620ccc26480d100c204b43708c11011a30d409b82550a4e01540fb8b29197a2e6209bc12d01a200e419886e10fed04b6096806102560e341c28337066204dc13d85610a2a1794261413782fe00e402f8331026e16242c98c371cea306a09bc17f025a018401c805f071a0e1419b83350ab6179409b82510c1e077c13c82610da233d444c8841105a0a4c0e641df80c20e141c6812d0ab604dc128860f02fe0a3415e81cd825a034401c805f0d1e225c44c81e7108104de1c2838d0ab6179401c805f0476091c09b8278825b018410c803900be04b432c88d304763c42096c06101a2132401c83310dc2023461a87f704aa265c293406180c20734096816f0072017c02e8657043e05e4469813b199905e61988178825b04ac00a801f056204b20e6c03900be0cc4199806102fe07342c989e4839b05bc030812b002a007c0968385071a156c15b805d0072017c09d86d880c305bc06884c9025600e402e8331002a007c3708a9d153e023461a81cd0a4e077c5948053013e178c15b81ed1b2e01840fc41df899203441988039011a30d437081cd0a4e0ccc6088337002a007c018804b0176027c2f184c4839b0cc41998039182204ac02e817b00aa32ec594408d866213c4260808c82ff0234264812b02fe0ba42a98bf882ff13c4095805d03e632cc0fb8055033505be16d812a82d70cc4199836f025503460958331066603442c080d10a8600e402f868f112e1fdc12a881902d632cc16f893900ba0a3413881fb037505ae09583310a3a1302096c2cf013d03a6284812a81a305ac198812b06660dc401c805f01d2163404680d105320a42068c12b00ba014c01c805f01a204b42a1833302fa05bc296817f039a077c2b786710da63b3431d83330a8605f41d5803900be0cc42468c1683bf00e40968333066207c20e6c12b05d2034401c805f0ad20a2435a81bd0072017c00d86d303f207f4039417f80720ad402f416f81d200e402f858d06620b02074c0e9025a02342a1803906620ccc5cb817f183503a60958331066605bc03b837281a3023431580d102d63b34074416f899200e402f805d0b321fdc0fb852681a304b404684c90072017c1c68331149203445318bd917ba16342be867d0d5633bc36d887d0ca6033423a8bd481a32924096808d0a861324199816f02d603440bfc17d075505be01c805f071a0cc460d8a8b183e16342be86790afe1fdc35681a303d63e64420416b899208c2036c03900be0cc419a85df00da0f4a096c08d025a05ac0b741799f4204220b7c03900be0a3434788970fee0b1c49c881882d700e402f865b07160cdc1988327066a00cc360864915362a2c61f8a8f0b1a2a5c55184011d5d04b604684c9025600e402f868f04620ba4102817901d20344096816b039a023409582e90a86096c0b787350e461c1c0bf87e30f8a0ab43e3417f8e56222c40287f103be068c413416b89920234118817901d20344102812b05d20a3401c805f0d1e22243ef88430ff21cac0bf826b0e520acc682882f05ae0c22096c08d02d604b43ef416b8072017c347816b039b20f439e87cc82d705ac01c805f0d1e076c12d87d903de1c9c2694179840a04ac264808d04620ba4146803900be1a3c15581bd0ad205e43fc87eb0ff62fa40e641799cea06f409582e90072017c1c6838b070a0cc401081b105020acc15c8b6104ce188407786b50882305a0b7c03900be1a3c0bc816f0bfd0aae264808d04620aac73a8039066201740f0818100ea2c82155ce75052300e402f8331183616645c8420582561324046823105d2017401c805f0662081435b82910b1a0aac15d80d11cea2e4215dc03906620aec160c299183d0aee17e856903c50aae3fe82bd04cd0a6601c8331066639d41d5839b18250a4601c833106662792144c7e503b6211a118c2e702550236264812b04620234174829884f700e402f838d070a0cc42a185630abe093c2c4859311a6202c54d426f8072017c32c833114c62994469421f825600e4139805e83e713c44e241438b1a04e638c83aa825b076c421412b825600e402f848b10a601741c5833506660804357813913ce38fa095c8530072017c02e81f307aa04ac3638143043e1e12095c1f307aa214c01c805f109a2c1c364812d025507ce199833514e103a601c805f066216642c88c3681a300e402f8331172e16345cd408b81d22022036c6471b2d018601c805f066a0ccc1ef83e3016a19ec6b4403980c20e141c6806d0072) (ReplayFast.packedGroup 6 0xacc3988df9172106ae0d5855f02aa2fd2156ca6f1b523d3a152c2a5055a1cc40ec82af069e0ade1bb866c855b0d3c15681799efa05e2156c731055a31ac6ce8c1a855b0ab439882ba855b0d3c1b78a10854b16242988731055a31ac6ce8c1b1c460ae43988c7f18d612041a78a1117c201d46b0855d091e041c15242ad8b1200cc1a782b7055a05e6013839502f10ade398834f06de36e415b8be100ea323424788b6857736e45e68b20857332f459e42ad872a0d3c15685531bc10ab6156839503e614c410281d3177e00646f742ad836e1cc41a78033057214c4156413d884a1084484813d128d0ae66dc8a22856f37e459042b591f20f7c158c3b703610abe15782b116790ace1a7815c85630abc0c18b10855f06040c28bae855b0814009817e8487090c6768506855703bc21e42a980fe008a123c3970b12091a152c6fb120222944624179940205e40bfc3950a6206dc0bf4203872e14c42c581c5036a0aa479689491dda177424c815b04050a8e25d84b30c95080e0e28e690406160a14cc079089e35440eb8dcd021600642d9429180f23982146c48f11850a26500831c80df01e44e481c3003201ba13ec3cd1d7d08be2c9822e84f7319c68a425f8526097a13cc63b1f223502139c3d7118100de013836d00ea00dc138c1cf02223e92137c53d1b3509b60dd88b284d719ec6f142678ac619642d042618cae37044a8425d89823aea12dcbd3032a157212bc0c5184d09561c98230825b14c42c389ff0259094629b81b7063d091e2988e12846310240f4421f852e057a10cc0111cad080e0ef8202842718ac2c98f9c831f06dc0c74211802608160e981aa840727fc65f81b08403127470441ff836a3bb20fec1df083505fe6fa817e802b00546d141fb802a0d820fcc01512b907de00a896683eb00544b54087802a021a0f9c015198502de00a80b683e3005425741ef802a0a8a0f6c0151c5907ae00a8ec683d300546b841e7802a2bc20efc0150c31076e00a8e7a839b005420941b1802a0e42042c0150109008e00a8022835b09f40e781ac82ff00540db88bd0a62330c0e98d8b15c63cb4141815b0932170c2c2841100b905e600a8531006a330c0e98d3901c2357c24c857f0b0a162417d846300b904b600a85870a620e5c661812d128216b426c88ed093505de00a872e8213129c0c1810882e339046f0416f893a19642b1416b839201c46a7801905e614f40d8803d0b1e32846bd8e97041e188c08d83111f4505a66a780191b6e39ba0b3c5f71acd057673c84991391050618281e4826f03c46e7412d802a14c41cb896117d504ae16c8259005a1bb2084c54b02ca0a740f240f7802a01fc7c540e981ea3c92068c537036102b600a8cc48153195c1cb849f067a0e3c32040a5818a2e52047cc4108e6310a046c5510b39022e00a8e450e5e33f2036c2631ca5018600a817102ee008a02fc6a719e1017600a8dbb17f61a22029c18316ad00e66658b9080430a0407b8f550361007e0c081851781006e0d882b30355005601c805f00c20054095833106660dbc3008335003612341e9401b803600e402f8061002a1b1c09582cf0f1e0fb4431401b8072017c03080150d8e0e34358812b06620ccc1b7860100a617cc1c5833500361fdc00f845d07c609046cb8629034601ca00fc061002a00e402f86c710dd005600f8061025600e402f816b0a32147c300802100ba01b400a886f10fa0fc41f4878f012a218a036c01f00720cc4199821915022a4c1eb808e80bb008403085f30072017c15f806d1b2d008603085f30072017c19a833307be02a4101401f80c204ac02e8331066601542928374802b00e402f80610be618040108015025614641c2838d00a6156c02e838b066e0cc419a801f014a023c04683d301160264600821103761b540f4826c811f204c435815d0fa502365da887707d2217a045c05307160e14198833507a6023c220406d80c204ac10c82330b6200cc30585650a3205a2029c061025600e402f805d071a0cc435386bb0d7a080410180530a1e15f40368aa11526022c034816680db0184095803900be1af435382030be60174198833300da0b140fa40538072017c03086bd0d4e080c2ea85f300a6182c0fa823300d9014e095805d0662014c1bc406182560e341c28331066602340688061015a156c282836e815b0184046803900be0cdc19985890b26139a030c0d1015a0234095803900be018413986d880c30234095803900be09cc030812b059e1e3444880ad01a200e402f86d108320fcc43640d1815a0234030826f01a220fc07482190436205c147882881d3018406880e910f2023401c805f0ca20e2c19888d319de17e461f889510da112454b40e980c20344448808d0072017c2a183310562093c43088d30bf20fac43640d1811a00e402f8543066217dc12788d2815b023401c805f015a1b1432b80d10bee03a2068c03900be02b43568061112a023432b86c501a203a60bc88d281a300e402e838b066217e461f8a97025e095a056c0ad011a00e402f86b701a20bd40b740ad82560b3c046803900be02b4068859302d50346130838d070a158415e8278815b023401c805f071a0e1400a801f0fa205ac2c9855b0d9e0adc04c408d8256023415780390662023402e806106661fcc0ff80ad171e1cc45c840ad811a))) (q (ReplayFast.packedGroup 6 0x5c409780c7150e2a2c02e8397163607cc0bb840b06f23b244f88dcb0b7e089c1e788f480bb031c101839703e6102c206893100ba00cc525405d854605dc1cb81d300b9080e09780cd018e05c458d8b21183606141648b9102820a8c61041ff82c204f60018d7c818f2c6c164819b025e0abc0638b3d1672091c58080ef027906ae07e8f42827b2c4402081ab0b1235245a181bd1d1a369c7548131024604f459d41ab857e352209ec4771229031e02081ff072a2c6c164819b025e0abc101813d1756091c0d582090b12031c6d98ea8818f2eac1ca81f31a9206f464680c684132eac1ca8209117a35240de805d9b4e3954088805c84130b3c5d541ab825e2db45d580cd01da050463885891cde34e40918916827b091c10181ff072a07cc1ff8b1b0592066c09782af05b604f40d585891a92360c0de8e8d1b4e3aa408281110262048c02e82e1041225a45bb8947131a155416042e196de31e407789150d3624720d5c3950a62074c0db81aa85bb06f476b413d872a07cc1ff804116b203bc16e858913360b845d684771b2210a469b81b702790b862c4899b072a07cc1ff80411d5215d4240836500a210a422c8fb713110b7607783950a620b745d688bd13363644315895e85bb03bc1718931072a14c449f855b0c562e3402842db872a07cc020812f019a03c416d82dd1a92360c0de8da71c16038448689090526155448d42dd825e03340788041058905e631b817885b704bc5ac80cd01e20e540f983ff008234e408288ee85af01046c4424780823b92101c1ff072a04bc58d82c9055e31ac5d78247040631cc167ce0d1d51080e0978b7101de2ebc0208b1b03360abc2988203059e257c2c481e105ae31fa167c62b0cb2364463f4203825e2dc40778b1b03360abc0668f6f040631fa123c2c9025e2ebc0208b1b055e38346c441ff859204bc0b88c1702e204bc58d819b055e01040ff8b6101de0b3c12342d7837a11dc7058ed712290b3e5b080ef0082074c0db8e0b12110b166a182bf922e06f470542b9858604147dd8da6848f04bc5c880cd02823084101c58903a6382c48b41ff825e05c45c8804118363eec6c441eb872a06142c58cc700063d9c0b04171963607fc6fc8b1b025e07ac1648baf159e0abc68b804d00a205c41de8003017616240af81e518fe088418288f5019907fe0978df9167907ae09782b882e337dc0ff412f9636012c0978171057e05dc75c8b3082e30afc2a183290a6207ac15f8b1b025e05dc1cb81f3081a102c75c89310a860ca45a78df914962c92097c2bf025e150c194812c825f3ae409782bf1636080c1cb85430652012c0f98177081a102c55781711819080e09782bf058a150c194820283d7161c26e89630a0e14c42c389ff072e06c40f588b9048d0b160bb8df9003e0b12097ceb9025d09d60838d3883ff24c42988edd17d504be15f81ff1262150c194812d02ee0e5c0f9840d0816007c16782d717ca013424e800302be38a405d825104420afc58d8543065204b40cd893100820e5c0458e6f1a721324272812f1a6209d427e42d78a860ca46168e41048e357464c42cf82ee37e4162cbc113c635f419e8d170176000c24e83bd02be091c1108c9911ea079418286da83ff05dc0ff42bf96360afc39982cf05b60b5c16e8b23058a2c4c6a482df837a3aa2162c3950b160b1216ecdf905af0b5c16dceb916890b5e5a384dd12c619f46ae8b4c859f3ae439982bf0096159c16482cf05ae06145758aef176e35241d889e31afa360c001802d005e096416c81610e0a128439483fb09ae13f2167c2bf0e660b3c6a68c870322308a167c2bf0e660b241d882cf05af353415f42cf976e0b2e49a89e2859301046a842c5839207cc6d384631ca90b0e077840511dd0b0634a898a818f01046d38ed7020e0d944c184c9018d0afe399804b16362cbc15f8ba11d7231340c0804d0056351a15fceb91cb63132104c0ef11dd07fe0ff8208857337e47b942a380ca02b212dc225033108262c581b51cd233f46bd41c599d606e6750819904720f820b3c0f11b0d046e6cc815c822f0e5c15c40b3813a3d242ad404b809614c42c58117037202cc0ec82170545045e15f80b304b6012c0ec8217022e046c0da8d6a822f162c0e281b517e2059c734801902b2345469c8cfd022e064c10442bf872e096c15cc40f03e5096e12d804a854727fc18e425b8b1606d47348cab1af5022e29881d30b0a15fc2c4808b03d60bec693404b9636012a0aec027019203fc04083cd10560f7c151404b80960ae40ae404b85720b8c09682b90e62012c5c88d9d04b5012e1a985870a623e74315873105722c44018825b19a2012c5d68ce116b20af60778b8c85730af412d8731057e32f415c8df9025a2cf215fc2bd04b60e5c398834f0a6232f4590835303360abc1bb81db167607cc1eb840b07be25ca15ec731197a0af46ce8b20857b10740598731096e0e546bc85870a623e745108a2303be14fc6d442bb821603a215cccbd14410a9e07882a685673dbc066425b8e622eac12d8cbd16710a961ca8029096e3e747a781df1b51096e39880b3157e2b0c12d415d8e620acc5d740b3854a1cc40ae80b3175d05760ae80b3836a02ca0aec731054a0574159ce1f162105e62408a1882bb05741a7817882bb0a94398834f056605745d742b3854a) (q (ReplayFast.packedGroup 6 0x7e1668170800b0014003801f0f560d9c4f88ab103220f5468084c9025e31bc2008473030204dc01480cd016e03f40aa816102be1274110834b026733ac04c412f80820e942968ecd0ada15ac31581bd0ce2369c16b8d631dae041417586d5191a115200fc00506ce007c0038b43144628840978b39072609ec099412f88e60d9c4f88ab103220f542648b410ada0e940de8a1f1e5101f629687751c55001600f800700fa00146688c4a800b00141c98d3310560f3407f848d0a3a14647218181056900160148cbd154e2aac620808f0302100409b80cd01fa04bc05183bd1b0e109c077854516ce078407d81bd1b523a7475e8719000a0e0a051c18113c6013405d80a2825f06040b28bdb044202ec7b4809d1b022d9a03ecb2d025e2ce403e882a825f0f5c1d0840108e629dc2298b410ce2345203ec3931442288c24e84b1097238246e581e91681016e01a807500b500de1f2823900f9007e1b680751175001e003801f178600dc57d8bc08257015c48283ed07e627e46728a0e803f007c097801f029a00dc529818302f9007e0038037003e05345a88c9515f22bd46a489e31afa360c73a812a81cf01042fd84fd1c02039a00fc14d006e001c57d8b4f003e2f9424e87331056321a0a6c2a5006e0b3c0a68c94859f001c01b82a515f6294a152c007006e0a94398871118b10a963988afb0e22315a0bec4c1033614d20a6cdf9185d02960c18e72806f00dc00380a50e622e8c0208d3f1cea2f1201bc17d006e04be0628c2e806f001c398817d025e03146198c0d006e2c943988c0d008239d461884dd06ca0eac6a9862b091a35bc4f182fd017603fc4f48ec3029905f6003812f0e621eac62e83ab04fa05f2099c133037626aa11ac36709ba27d451b412f825e001c0628733184504be11a8007032239d40974235800e1cc43998c4c806f0dac06280751d1a1d3c4988a93039e072c69e4007800e031460c4007800e31e411a8c7718ea14b45d68037167615243158ac7030207840de8cbb18860d9c0208ab109c2369c76b810f02220a9201bcacb158e00da11acbad000e064458d8c43197a2cea003cc73000e30642528c74800f31d4003823518ed001e003839318f20ace03281e8800f001c63a82359ef631ca003c23518ee31a463a8c73000e339c25382a78376271a11acc7718d231d411a86db0c760a060dd89ce846b31d46348007975a31cc253818302c235240038155037a357c13b8281170e2dba0f9c27b0a663dfa097c73319150496340874e816704940f9812f183201bc5d68397129a1b6c18285371ade2cec19e8d17093a0ef407f80c901661572097c1f30e36049402582350db604bc182873103c606f473a8b7f18b603b40208d631c1624ba097c747025d08d64a681f3824a08d40f98c6914b61b6c0378bad054e09dc15d4235824a07cc5b78c69046a1b6c31b868f191a286211acc69036e03bc07e892883e7049402582351cea07ca11aced3074e308a0f9cd9d191504be0378bc4824b0b3c0f980630d1e012c09280cd025e0334182867313ba23340a3847b141504964a682cf03e6018c339804b056603341828f6f046a04946f882ba824b27440928c41197a28fc59c4125821604946d380eb03463c9211ac2b3019a0c14339868f00960b94097c68b1be229743428d0d046a16ac114812e85cb045c49b89dd02762332092c93713ba049409d874e856719cc347804b0a6e06dc0d6868b13a107ce167806300de07cc339868f0096253406680ad081a103c3428b5901da03fc49b41f380c601bc5d582b300de07cc16786730d1e012c29b81b7035a1a2c17242eb82c6101c5b642e980ea1a2c78581111cd50b3e02582eb00c6307c17680cd060a012c0ec868f059e0ba45a0847b05e90ba65708add00ea03fc2ae80c91bf20ba463e42f5830232f4624804103ba06f416b8e0b1dae358c4968b7485db2534031804b183e367463742eb8096018c0378bb285d306544a78fa517da0522108c63704210b9e6f88f0b177d0b3e1678c6e85cb123c50542e183360abc4554203901a080a14ac929133a0a544d142db93ae27ac34c89ee859f3dbc63b42c59186232434b88cc80a70604029416b940205aa072c5f501c90a666f48298818309640604247847e091a160c41107750afe2f283ca854b370464742a387260f12145c04b1f5107ee7cd81fa84f70d9c1a2424b84b2285a0c7cf9b031d091e124824a842303c421542098d3226ba102cb9f08fa2e8a097c305025d080e4d988e283e707cc23b8483175907ce5db847d175505fe46488cd0d22232a0b8c67f0199050645a88c90d322332097c9d513a60a5c4ed408b80fe022a096c8e7139a0fcc4de411791ee0332072c5df19ed022e51280e480bb12144cd404b809604bc02e8aa7011604b4097804b00ba3104045858715562a9c29881d30afe13646ce82a51815022e0978b1b009601745968171173e05fc6208397009631140c28531022e07cc206808b03a612641028d5f036e0a2c066827b0b120504625417f825e017458d81710336012c6228df918162aac5538531040605fc0db82108407012c6228b2d173e061406680f10282312c2c482c503d700ac6be4171825e2c6c02e804b188a2cb46fc81eb181501766fd805c818f22b4457828f11610176063805d02e239444988dc482e3) (ReplayFast.packedGroup 6 0xc54186824c81730fbc214409786563e9a01ccbe1007100ee204810d1ba602c423440398072001c05c803b0a860ca4398882b01920f3471c80ff02ba027411d85f31576025c729403b800e00e405c8eb90e62012c064803b01b102e60038039017220ac06483cd1c723e3c07f84bb0236027411d85f315d2025c11440b9800e00e447f804b019200ec01b80b918ee310c63984cb00ea28446ad819f0256280a05cc0070072012c064803b006e23fc06080751ab6067c05c8c6b1882132c1eb8a02817323fc03a80c91ab6067c0bd8a3f008e11cc0938c4516ce2a9455480ef0172361c1de83eb09fe3cc205cc9fd11f6280c49984cd0171049e23983d713fa23ec50185ef09a2132c5668b7101de24cc05cc127027e02e201dc39511fe0da47958d1d1d4200ec1e484b319460d8c45482490389030606488ff0096011c56d8c7d15be31bc239871100ea356c51f8c49033e2dd41eb80ef006e27f450188fb1266049c09f84cf017324ec4ec824b0dc60302035cd01148d00e6003804b0a8600e419480b902921c64398806b1d463032035c0390e62001c2a1832901720524099806b02973ae462e41338a860ca40a4804b1d7204ca0a4c03500ea0dac4988d7482671cc406cc7191d3e313205cc0070072012c0218039000e012c05c839f073a37e464b40b9875600e2054cc8d051901ae24680a880873b4c1d54039800e00e4021803500ea00940648a111ab603fc04081e706d614741ef8e5f15d2253c0a480b91f1a3722021c039000e150c021824f15161972021c039006a01d401280c91422356c0f3836b032a00dc021894f1b3a2b0a021c035004a079c03580b91a2e35dc1e08ac28073001c02580d90072010c6104039800e012c01c8043891a195c6e0803500ea00940648a111ab603fc6eb81e706de062c72f814b06260c8408384930085036600380d9009600d403a8025019228446ad81e706de24c4746874f05ee05b40878eeb19f21a3476c809d00ae0d6c651836481b3308401ccdf918fd001e01c8005000e3ae45d84039800e3ae401c408b95f62e9201cc00501b2266c00381330072022c13e8baa81172c440aa80fd0052100452b821719a22e7c020836703222ac41af8bb309b6138402b80b7074a14b411382251a620e0c6d3808b03422d6407787968267001406c899b000e295c10b817d03722eac246810112a601d409941b982fa1c4418d8b9f07ae032407e80751f6219847188b5901de229a0bec0c5172103660028007018a3ae406c412d8bee0d8a06cc0d9172204b45888cd1173e1eac0aacbaf16220abc5f1412d80ea09b206cceb901b22eac200807d88e604da002c007000a031403e8eb91839039e14e815e80fb039c0aa80c500fa00140038c21091a2c8409681810e362d84203817d0202196c18d86d51976302c0b88c1f1be20e9429682d107060884005815e82fb2d8420381bb02fa307c1d2852d0fea0e0a0bec1d31a1e34520aac0e7000a0314003807d1842095c03a817d037605540dc8c0a84af01d4246831b1bad055638d8b61080e05520becc1b0266129c0be41b986d626aa0bec4c1054d01f6002800700fa05f460e8ed5184d05f603e80051b3a095a0b8c53d03a61c5a096c19b098204b203ec0e700f9054e1de894280fb03140a98005000e01f460b415594ee2c6c60f407d806a01d403e8d37183d054e062800502a6001c5908cd11815054e0038eb9000e00140a98ccb182e05544798c1f00ea01f20aac4c11836129c03a88c682a7001400381531996305c5908401008206042398137019a03f40aa8c1f0a5a078471581bd1dae21ea0aac181008213c426e836507aa278c02680bb0006057c110893907fa02720a9c19b09820314096c14d183503ae5368cc6800b0014073ceb9000d02964f88e1d1b4d00160028c83000e0294636812d167e2da40528c6d01ce01840754133891a040418d80971d7e1cec0a940eb81ce311c1eb80ea825b00140038c83014a31b40738cbd188d039e71c87ab167e06040cd8a7d079a03fc5b98ebf019a06ec0768908814b02940738c4707ae00dc075c0751181039e6238cd1167d02963888b3f030210042398029014a31ec1b389f1156202dc0aa816102be1274110834b00ae0ef40758428814b06044f18cc70176000c0af82211ed20ae45b9406d852e036a02bcd0102660282002c06d000a015c157819b000e252c0dd80a5025a05f402082af0336350c17081bd1b4e3b5c094810f02e223741fb83fb12fe039c4c8417d84fa2d0a096c27d18fd029602082af025a02940dc80411a8606f476b817c8373066c157894b08e605c401480fd1dae245c0d080ef05522c02052cb391c9e0292096c2af18d611cc02081e105ba05c2036c00500ae0abc15b40619e4e0f7c097899880af001402b83690076009c1af8d4b1a02018403683b5025e3b42036c5bf0371015e15a8005000e01b401b80570ab9025e246865b012d015e02b8055025a3c641398c45094e240a096c027069a0e2409689b711ce0fb44de412d8376250c07e801d013a098c152406d856a00141a080c9025e0f7c2ae8ce9025a1794131806d097e066424b849504f504b60968e5901390b3662283d711f628141fc89f2856b0324013805a854b066413dc16d003505f6239817183360abc4c3414d894e3ac2097c5af1f71)))) (q (q (ReplayFast.packedGroup 6 0x39d43cd813302920b2c1d4837d030235f40ee80030002057c14780da829336745bc41339b3a2ff2097c47f029902c617985b2811736745a54055811600d4062808b0096015409783aa80ab02c402a8034825f0e7c1ce8bc4816300d46ce808b0162012c0ae40b1811600d419c8ccb1f11022e037808a81430e7c1ce8c9c811700d40458ccb1bd21cc40a4408b8116102403c8d3502263cbc2448a1301fe043408e8e630162053c5b5800f02e60282086c07919590366645804b1911022e01a808b0e661cc40258ccb05923142045c7330e6239d47ae4035826600d4586873316260e4c3988b0f02da04cc0978035806a04cc111808b00962e6457d8b971aba266c2c68170811704cc01a8e75173500d6099810d01b2060c0258731174e022c06c804b026604340c18731030a29041d682050069061606c82550219060e1c9816d8322019208dc82b093a39da032c0410a7a074c0f48d3900ca016449e40d9821a04cc08d8d990f56066c49880d9042e00a4699882b030603fc2a740d98e6203643d58afb1cea2f2a086c1330e661cc45d0816d009606440868bba830716745e480070bfa06143478955132105fe1c98d3f146e0d9c00785f9068e2acc11a417d82023d020b6c1330e66057673a8bbc82ab1cc458f41519d722d420a6c479168904ce099821700b9052675c8c588283040418b8489052104fe75c8c2c826737a43988f590e3239d47518c5a824312242048393054607340fb8f4108760f64080866708d2363c08a812100be19da008c36706ba0d9c1c982a3039a0d1c49080110582378a096c5f9025904be73a8b14820f01047468da71c16043c094810681cb0c6c32482d2811b122c67c808d020636a40728e0503bd04ae01484db06ce167c280848b011a0d246d4867b1c09046602080d0822f0e5429b81b71f02267c7268266820f00a468085b507c103860148a3101fa0e5402089310a6e06dc7c088d1035a16f422b84e906ca34041db809b08360d04326856281a3369c7c080e1020e046406840f781ee00a45188395008214dc7c081cb0b7a13a41b28d01076e281c20d83e1034216ac0ef82390452158c1a089c281ef1d3c74680411f02037e0e585bd020e391a064c2bb0173069c07b4035806a266a054c0291e623e1c72980a08073189401c409f8792301a046c02906ce0d2c1a38c0704d6381203ac45702a101860258c9516fa06146638a450585017614482988073189c0d840378d1e00d62c68006804f152c2a4849d070235541a54025804a017401c4025963600e402c80250b3a19640db88d10aba096c76f4025804a009c01c8075006a00dc1c9806106da243c7624061804a00dc03a803900b2123406480ff00c202a201bc03900ba00dc012871117c22c6c09c4037819a2c6c51f8117004a1c445f08037188231ac63780df18d100de01c859d0a6e0094388855d0a1a2f8401b8a3f142203241ca8059004e058c05c88d103322fcc11d8263011a158c04f8341188631dc63984cb137626d41f688e4811b009c0198645011a0ab204fc3950ac606741a08277013e01ec09580db16ce037c5b8412b81b62dd205ccbe1147e058c01280390b3a15740bd87110e32009c2a98f4f077a361c6218c7718e6132c27e80b906a1049e6a08381026d03ee32b848d01530f344f4405b81e21bdc1428278804b016c0258039006600940a480590066052403a8e8d0aba02a40b6848d17e6375a02dc025007200cc0a48c08804b01d401c8025019200d4778836f00b502a603a874f021e00d451f803302923a344988be1004a03242ae816d1f6602a464d8364815314dc26384e90b5a16dc2de8a59036203f42ab82f080c31b0461e405d806a01d401280c91de101662d1804b0b4101561cb8f771a2d00e602a805d11fe018401380390d1e25540258075006a2f8417482c502fe05043318cdb028a2fcc02c406180721a3c03a8be10151017602a803917c202ca02ac12b0e22018401c805d00aa01d407d848511860eb42448daa81f71cc402e406180720174347807517c21214146405d825601d402e836d1175017601c80550d1e31ec2fe88c9130a269202ac12b00ba38e403080550e623ae45f08ba280bb018402a80390d1e017403a8be10519018602a812b00c20da407d83930e8a365424e88f31c122eca030c055025603ec1c98b9f004e00e4347812706da2ebc4aa85fd027e27341a081bb02023d045d6806109bd049e07d8d33025503ee02a8bab00722e1451f8b5880ab04cc064812b14220db401380390d1e03ec1b4805512aa049c08083cd0d1e25541c989e1025e3d041ef814d0bfa241c4fd83ed140905361668c72827f17f42538a0c824f03340dd863511ce27344e783fb07f2270421889b680ab1a3c63585fd029a240402a40fb819200e420e8127025618cc20e80270d1e03f407d813f06da05520a6c183029a334c4c84155890218cc6f68a19094e2dc209fc0270d1e26ac4f68ecb058e026404e821907a2199430b866905b5049e34780cd0c6a049a02ac055119104ae09581339aba00e2095c12b0676307201dc489007504ae01c8ccb17c228fc60c8b61080e2f8460c803500ea1a3c69b82710d16307c33983a5113628ba07dc0fd19c201fc07d8c8d091e2fbc3328a08824f19ac140411b8e620362086cafb1771036673a8ba88183) (q (ReplayFast.packedGroup 6 0xaa66ce822e854f04ac670814e854b33840f3409f813e122c1528e050cf6378c15042a586ce00a41a38349039a2f5a151c42d1c7a10aa150c367005236146d4834a853f07146fc811a852f092466581c4803f0a5c78340118022007a14cc011055d058e0088162811f0044047429180220a82146c01114410a260088ad6850f00446404285802231f2140c011159d09f60088a2284f7004451e427980222b6213bc0111585033600880cc84e70044564427180222b02136c011154d09ae0088ae484cf004456e425b80222b4a12cc01115d1095e0088ae0849f0044565424b802231ea124c011167d08ee0088c468473004463a42358022320a118c011176108be0088b90845300445d9422780222eaa111c01114ad08660088c6c8423004455f420b802231aa102c01118e107ce0088c6883d7004463c41e780222cea0e2c011164106e60088a84835f0044544419f802230720ccc011181506560088c168317004460c4185802230820c1c011183505fe0088a8682e7004454541718022307a0b6c01118ed05760088b4082ab00446374151802232120a7c011175905360088b70829700445b0414980222dca0a1c01116e904fe0088a3a827300445b7413380222db2097c011160104b60088b66825700445ac412180222eba08dc011167904660088c7281ef004463f40f380222b42073c011189103860088c4281bb004459640d380223112068c011188103260088b9e814f0044555408d8022312a032c011167101860088b4280ab00445884043835e37fc0114011802200d603b8024805b047c0e78da680230154016801102aa01540168011006a2c9423c803500aa00440168eb7164900d60088055005a3aa473a81d316550046008802d0e620eac22280350e660954597401180860eac1ce837f006a00b4008806100a632c45a7406180860e4c1188034808700d401683b11a9a04ba01ac3b1005a00442a183ab073e0e742d28a2d145611fc5a98061169500b602a80350e62010c046802d181e06241d58d43009a0e740de802b1e123032016c01100aa00d404680650312360c1d583b11a863684028825906fa0dfc1ce8d53037a0b64000802d005e151c3508da71d520b5c251810515222a545b188ef01ba1c14755829f0e963c82032c055011a010c09f80650022015401a808d00863aa406980a70aea15e42bd8c2507560ec44ab8d5308e230e43158d8c80cb015401a808d008639d40328c36814f02340218ea901a615ec20f408d80222bec046804300aa1cc400883ab1cea0e746a98c61014e35743998c570c56318c2438c4e811b023457d8010811b004408d8055006a0eac1ce80430302078402681bd0002369c75482d7020a321c7558b7a80a728dc6ed817e8087014c02a80350022010c0ec85430762121400381430e62052a029c05500a600d2031cb6b08d1010e73a8139008606441d583b1073a11fc3d58c8a8087015401a8731002239d40218c1300a6150c0ec8c0d006e018c60a40539a8a06f40c08db51e11010e02a8035002235140de8ea91ade150c0ec83ab07620e747698d53006e1a8461940118022010c5998731008600440258e751669010e0218055006a1cc400881811822014c415849d17c9014e0218055006a1cc40088e7518ca31446be8ed50056351c62c40438096015401a8011075635146be8719037a3d4a008c0430652014c0a883290086014c02a80350e662d2459480111d523eec5aa4053811a24c47c08ac500a602344d480e100a6012c04689a901920462029c08d1352012c75481bd0756015401a839f00a60782046c05500962cac1cf83ad08fe2c8c7a38479164901a60cd894a80cb0eac6a182df1da501861c98ea9054610240e68489083e04840e7843b0ca61a1a021c08d008601a406881d31d520b5c0308055006a07641c9806480c30eac1ce806119110346021812c811b010c02a8035011a074c7548c2f02563ada046c0e7008701a4194808d0085032602080c901ed023629b804b00aa00d449880411c460604046840d0816390412881e1037a0342070c04b14b60382046c04b02720eac39985a6808704e402a804b008501a602a803500d2012c07981eb1a7d01a61948069011a04b609c8f4481cf0154099408d8a6e06dc09c808d06ce294425b8f7f072a003c6c282510ac604b4073408d811a04e602a80350c5e3aa2034c05500d2012c0c880f38dc205c2034c0f300d23d12095c1d90dc230bc23e800480d303cc034832900aa24c40f9804281e701a4194805500223d1c099406980d23d1403489a90119039e2ef839513e2388c0ef83b5144a106a046c055008501a602a8035065207640738a7b02660eac1b3837d073e0d746488ea903962ac44f8847f09b60f641ee80f3042201a464f812b011904ce73a8c3a81cf0eac4d4839f06fa015401a8c2917ba11fc75480f1085606046be81bd03ba000c073408b86be290c1bc405581160bbc02a40d99a2e0ef407f80a28143042c07480f5050e082a045c04b1cea028404581ed1d722d4a045ce750142012c04540a18142012c09c81ed014239d4398804b1b3a314a050c0551a2e0ef419e849d1cea036402581ed07560ec41ce848507ee028453a822f192d036602a80d91a2e0ef407e80a281b304cc73a85431d72367406c413380aa3aa467081bd0096) (ReplayFast.packedGroup 6 0x9dc10881811ef6078410581bd05420d9c6d38ea90b723b044f8400581fa0094032822704ee00140ca800b01a236e40c7829a801703f413b82110a6e296c0db802711a206b422b40059bb20192000c00b000600bc012800104920574777852d051a09f401480fd025e1524202862b0c6629dc03080dd1c120c6c24e84a702360d9c15083490a820a0c1c382d30c5219ec0344001805e000411481811976039c0028085028500161148181050e32ec073826704ae2e140a8800502263aa40de809f1a860a12002c041000a07842ce8343037a041a000c02f000208c47bd8ee70242266c0168eef025500b611182e3080a29dc0648367005a01b403440019dde010c0008cbd025900060c080ef19760144026823b017e0af40008ee704be35ba02bc719070614b415d82388087009407e8057005e0d9c02140578b3a0a640cd891701de05247bd814c808700bc4f8818103c206f47548106805b27c40148a291262010407e840501de015c754802d07ba072c12684570182089404c8011003a06a4021405793e22ac40148a29126203f45188057016e041c68084e109b608940d381cf1a62371c22b8e93013603941de8c8d1ccd01a64f88ab1005202dc0d08106805f03140b880c501c608bc0cf852d0a9218cc012818103c232ec0de81991d52010416b818b000a3b5c0a583a508e63cfc05289a10fa9009e0db88d1031e14dc014839500823e0408b85bd146213a41b28d01076e026c0fe83410ac5002e001800b004e0aa40778405019e00a407e822305c600940db818f11a20a640cd891106ee010408b8f81029e16f4017847309d210ac48a83650c56051c02b83b71a02381c1698225057d009e52d812a8017000c01280fd001602240138a5b0555009e13e81b7031e009a005c00b00d20e54012853714b606dc13d8181031e066c4a5801f02de0162034c00b01de03f401281b7004e26a40c78cbd014d009e14c819b1211002e0058a5b1b3a052a005c0fd004a03bc6ce817f02e6060429b81b7035a24244688457032e09a413188cf05aa18ac15e40038006002a006c0ed01b6035c14981051b5e078a005c0c5019a00940dd800d0052002c0ae822902aa0a1c07881810c76042465d828501ce0d9c013400b818a0034012800b0432089c032852d030232c40f0820b037a32ec06883671d52041c4f8400b804a002c76782488017002c7678230801703140128ecf030232ec11d8085029205e411a800b09e21674034400b84b60a2456a82790496002c11c806d8226027a006c19502e23b3c0cf4003819a0094006815d045205540c08cbb01ce03c46ce8171005226a41428a75198e02ec001800102be08847b48143080a01b415e402f80823ad474680df0e9d007e0c081fe801b003401280ab019a00bc00f8025051a09f40788537072a0abc04684b71e620ef41e4816703ce33840fb812f07fe05e403f8060811b037414c8de10236127427d407f896e02e200fc0cd01e2009400f807f006233446be82a680ff04b432a807f19c203d41ff808f1a5e02a200fc0f10a6e10140bc801f133603241d1803106aa0a8c1098290803f05e420280f10a6e0e540c08cbb003e029c136808d01c23e047268de101733cc42c983bd1c063e72017c025005e02ae1138065014732f4068402f805e02266ce80e2805f36741178023997a0662006c0cd001a3e0401289a90532066c0118085026604bc4d4814d02560104017813915ee350a042c04102160b5c05c80e8805f00a451483951262059c1de8d79093a105c0b0813d0255008e7c083ff072a0104012802300ca015400f81e71c1a3c22011c0ed13523e041ff8023044e082c0f08cc7037a00047248da6804703b40148a29055e26a47c083ff072a14dc49880411e7a007c04283bd079210a4216802f039a39342e1896502b6126c011835900a202241f88912805f03b40a7811904e6360c66382ff06060a4c01780aa810b26a41ca8d790c2a12740758118803f03b4239816714320ef46bc849d02ca007c0b0400d819a0034042822f01c6052c0c08e0d05ad021601280a300ca04bc04282a48147367411381331a2e03d41de80a2810b0f040b3400d8082033401280ed001a0a640cd837915623b8448880851db2382c46a89750c360fdc1ad8970801b033429b89310082150c278800d037206bc0bf822f032a038c0c08179030a164c005818b02263c2424581bd0396077417e81b0801703b41d284731b0e28641df83c30c6202f479f8c550016087a05ec52f03ca1b7c14e871d095a0592006c025001a02f46ce8064817b03b40208d9d04e2089c68b818113c60ef46be80bf017a028c0018001005e382c0af81bd03ba0bfc14786ff0dd203520d8c2cb039a06c42088d130592156a165c3871c0a11a433d83d907ba344c08182c99b0a385a0bac05902e90b1e025819e858b18cc04642058c6a18ec10242c38956129c0c1425f84be37f2160cce1170a04ba15dccd104750ae60128054856f00940f3424381fa3a920fec1fd036105d60ba82431cf90ad61ef8f610101054e1c4853b0a7236a41a6407b80f6054a14dc20b050203cc6e240e3804a0712050c0e30141098614d83c6848f0e8471b41c1891a0982002c1d9000905ae728816a82b305640e04237846e091a130c59304c10abe25d83d11e610ab60328d9d0389))) (q (q (ReplayFast.packedGroup 6 0x6420484891a6a3a641c9861f0d0e0914615800f00820f8c5b58347069a10ec0be8377096e2982004c03b0bea00f4015801517c2044c00580411e5e369c61581bd0d0e16e42d585b7000207bc0628008801700540058001007e00ec00a8d3507aa008c114822d0191008e0158015004500fe01d802b002a2f8401682b91a6a008e03c811d030e008a005cbe103b2002c01681c503da0312005c0a303b200ac24481ed018a06140cc8031001500ee00a803a807b00ac00a823d0b761a1c01dc41f000100ae015821717c20a340c0821d043600ec1c4822a8077005401d81db000100ee01d802b0b82090424581131a5a06943d3403b80562f84119823f042e07640cb8033051a06044a5402b8226122c6d68015005600042048115007600f401f80ff12b500fe05782651b8d00f601d8113002a00047ac803d03da06ec06280cd081204542458d6d1b5a00fc6558c5f01f2005c04182611e12194c0d481f71d3210dc001403f800200fc063403b822600540008f59007a07b40dd80cd081204542458d6d005636b419086b30d6e371c08e83dd015e04ec01d82031956355c14a403f8022067409a805f0872080a01ec113002a000401581010cb60c6c75f8f03012a3d2c16a82d10346369a015c48b022639b400cc001002b018c6a3803d007e006400780171cb6044c00a8387072a284c7288ae703a206ec0d58dc6802b07a41c7801500c6351c01f80410032003c72d8be10056085c11180431bc233b40e9828a808710441c7805c80572f84030802d08220e3c00a80631a8e010400c800f008600ac13b821101a236e402e820a808710441c78ce1027e04b413d8db900ba0532015cbe100c200b46a3802b1b42012c208838f002a018c6a38019001e2f84021827915aa0174125404397c210441c7801500c6351c00c800f02260194021806700d201745c2826a80d32e1412c405d9bc60d341a48da900ba126a033c48b1cb9010e0318d47007e010472d8be105023784079849d19da37b414580f700ce010a032cd47007a01041f1406380c2351c01e803f0082396c5f0806307fe1054025802d018a052c163822f02fe05cc0cc81951b7203bc0018183077a10a421684710c5618cc0c28cf90b1a040a031c0630096396c062800280c7324c02580611a8e00f40208e5b17c2044c03180c5030a2dac1b888fd058e065423788f10c661a0c4f6839903e9018e6a3803d0082044c03140619a8e00f40208e5b02ee34d4062825516d6000a02ec4e309b20dda005c1811ade013c17e83050176002c066405b858a08ea02bc03500c1008e343811f0045009615b807703cd008e17c807080370f3401640139262029a006c1c3046e379c65b816b00e200640584009845e35140e24003800608bc01a81c500123512005c10112b50026001822f006a0714004818b037a3aa40114009888e000c1178035038a002c0cf8cd103320104028801302e214b476680071a02003462f81050296369c00481bd019a009475f8184800f0e94223836506be1324048856b0ce6001a006c035038a002c0cf801302e23b3431583a519a20664028844707aa340462f814b080e115423889e88013101c79f80090019004e01a800300160714668819900a2010422381d30a7a022c3378d39016a048c09483e1013a02040098ae7003606ea028c04100020e640f482750115002e0058026809b01340c2400b800608bc01a81c500a2060c6dc8189033201040058ebf00b22532005c003045e3844005405182e607ec07f800b800608bc0668035038a10fc55c81848007015c0a5805100f201bc0cf852d00060334076805b1e7e0854004875d0332002c712400380a201bc0cf852d00f2015c0a58567006a071402e818b0006065475f81850ce633440cc804117fd000e20383a50a5a03bc53b80030b5101760a0800080b73d5c0c5405782e601e4050405182e205fc02e404d80b202ca017c02f009a0fb41f588e8809b237c1f989b8805f23844df83f9136100b61568065005a000401780411a7e046c0f384730802013402582490052042c09782ab0cde04140988123025204dc7558429124e01ec066404d9b4e06f40e48d4900a900be0f380dd03a614f41d083d708e610041238453020a19c4039858500560d5a016c00100ca00b4017867d04fa0a34089848b19263ab423684110196030c4f381d51d5100be014802f0199010e6e681130916075c03a402f809609240e9826f1d5216341bb805a805b0184025824905820192013c04b000100962968dde800300040028de901a201dc0328cd11eb207ca002c0050001002e0828124800b01e40ec821700ee01bc002831700162e2c0858ce101d209fc0e38f5104fa093c66880a6801701bc00281c3021a37a403b800b02ba05b466880e68017070c0868de900ee002c15580ef0049002e0e1810d02c637a403b800b049229dc06e400b838604340b1800a804b04b46688138801701e418b8207038604340d98de901fa01c4005832b00ad002e08781111bd2076410b8077014e32841bb8924800b01e41bd8f5902c6033403b8de900160014124807d03cd002e143807d02d9001638c800b047204e400280e08017058c2398cd1026e08ea002c52d012d000e71a81988003000c000802500ca089c0aa8005018a08640ca80a3044e00940328e09093a) (ReplayFast.packedGroup 5 0x514008405784ba0126021819e807700d40048cbd006a00240028cd10061003601a8009000a01240b280bb04423da4006802d0076013c01880ef163900360b0815702ca00d400480490a9635bc0f0820504a60b6400640559d8634e2006c6ef037d001e0068006809b00340264037801a00da029c00d0531013e006899a80870034062403f801a08ba01ec00d045100ee0068226806300340a7402d801a04aa015c00d0241009600681ba80470034064401b801a066a00ac015003625f41f6898280370fdc1f8897a80170f241e8800b1b51005646b801511b50036037802d00560014006816d0002093c03c81d9042e009403b8009038637a40708031004606cc0668f5f03d60c8c24685990036083a011c02b000a070c016800d02da01e40128023019a3d7c0f583230419008e0158005038600b4006800100f20c5c0118f4d02020c6478a852303d63c4c4d68209134d00b60158005001a05b403b8009023237a419780e0805700946f4800d0056039c2968013005a00041c981d9042e01dc699882b01fe0f341bb84b10972372c4ef8442805b00946658de900ee00246688198805701dc6688008801b01e400640259bd200940028238804b01dc15d8008803701e403b801b0011008e0e1807917010036217800c803705ec0c9818d009e34c46d84019886218746f1834c802b0fa446c400f894e007a005c039075d0026016800b001200640ae800f018a07141c9828d04fa00546bc80ff1a6607e41c981d303d23b5c20580411bc60dda004c01902ba00b4007800b018a07141c98005051a09f400a801b0a563a64205840d03a60acc4f48d790046002402081071c31008e1c989e91af2378c0ba401b802a00b4007800b018a07141c9800503ce006c06e832b074203fc719401b802a00b4007800b018a07141c9801902ba0014029804113d235e40148e2f00d6386200cc02d001e002c06281c50726092400a82011af10056007800b003603140e2400f8016092401681c300f21d04746807900160a5c09780dd0726003c0b4815c801f00140f3840714ed002e005804b005a09f4146815d000a009400780150202254402b80b30ce609440db85151e2626ba00ac00f038a01bc02a804b051a09f4016800b019a00544a88057060a0574002802500ae19cc1d2802d0e3604bc203847b0d4a2bcc229401581fe00b2007c02d06a6002e14f802d01f6002c00280250096057408d805900ae19cc29b8de9036a056406e82e709da132c4e5400b805a0e5c08d800b00ae17f429b806f0c0a066c14c8990801703ec016400983be3322002c015001210740024009807600ac00a8be10012)) (q (ReplayFast.packedGroup 4 0x64402180550005001e000803500120014020800b0f56003c0218049007e062c0b880030a5a001c7618638801f03fc00587ab000a010401d8013001e00cc1a1801900360f6c0f88d85015a372c1e780150005006e1cb8e0107c2153415840198082002c007834307aa164c38d8005006200f4016804f074a101c23d867308a5003e07f800b0f56001400780b3002a013c10b81c0802b012c00080ff006a3764004400f801626a400280b3009605fc0c2800101fe0702005c0350012007c01d800b01a6008c007823a801700ec00c801f006a009400081d31ca2001400980410cde041c6d38ed713e2386402281291a62014c00d80150052074c728833f1b52002c01c801d04860cb2012c04300a2066200fc0270033006400f803f1bf200aa00fc0190076008c71c8009105612740298be4803300d400f80530031007e01d80d3006a0ddc6998df90331006601a800900360064014837913e2251407f801f1bb2060a00fc0ff12221c6c002802900ae007c001804d0296024c761848d01da3ab4066401f895225dc2a989788033011c00f849d10560de41618049009600145184017804e010a008ca1d1a6600a407f8035000a0ddc15a8d331056146425c84b10a860f341c9802901fe372c2218ce314d200643278025117e005c00e802f010e) (ReplayFast.packedGroup 2 0x600ec0038199005200d40048023000a0384136800b00260604007800101a2009c0478567006e100411d8127001a016c0f080cd093a10ac0de815301de04b40858020801f000c01d80070332002c0098353002208ea003c035001200ec001802301b2005a001c04100160014003804b1486))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25050 : (runProg 6 (evenMask 217) (s25050,get4 s25050 0) p25050).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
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
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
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
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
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
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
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
  have Z4287 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4499 := (m.poolC true [28, 55] [32] 0 0 (by decide))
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
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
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
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5910 := (m.poolC false [29] [24, 58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 51] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [24] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6515 := (m.poolC false [29, 46] [58] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 46] [58] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 54] [58] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6655 := (m.poolC false [45, 46] [58] 0 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6677 := (m.poolC false [46, 53] [24] 0 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6679 := (m.poolC false [46, 53] [58] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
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
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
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
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h6 h8 h18 h22 h36 h38 h44 h56 h71 h74 h80 h82 h85 h103 h104 h108
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u18 (R u6 (R u1 Z41 1) 6) 18)
  have u70 := (R u6 Z247 6)
  have u7 := (R u71 Z300 71)
  have u10 := (R u74 Z459 74)
  have u16 := (R u80 Z777 80)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u6 (R u1 Z201 1) 6) 37)
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have u134 := (R (R (R (R u6 (R (R Z270 u2 2) u5 5) 6) u8 8) u22 22) u38 38)
  have u194 := (R u134 Z3372 134)
  have u195 := (R u134 Z3373 134)
  have u198 := (R u134 Z3375 134)
  have u199 := (R u134 Z3376 134)
  have u201 := (R u134 Z3378 134)
  have u203 := (R u134 Z3380 134)
  have u204 := (R u203 Z3613 203)
  have u162 := (R Z3641 u204 204)
  have u163 := (R Z3651 u204 204)
  have u165 := (R Z3670 u204 204)
  have u168 := (R Z3696 u204 204)
  have u172 := (R Z3732 u204 204)
  have u174 := (R Z3749 u204 204)
  have u202 := (R u201 Z3756 201)
  have u175 := (R Z3757 u204 204)
  have u180 := (R Z3799 u202 202)
  have u182 := (R Z3816 u202 202)
  have u200 := (R u199 Z3823 199)
  have u183 := (R Z3824 u202 202)
  have u197 := (R u198 Z3854 198)
  have u193 := (R u194 Z3866 194)
  have u196 := (R u195 Z3868 195)
  have u192 := (R Z3888 u196 196)
  have u129 := (R Z3317 u193 193)
  have u132 := (R Z3352 u196 196)
  have u141 := (R Z3441 u193 193)
  have u146 := (R Z3491 u197 197)
  have u152 := (R Z3546 u196 196)
  have u158 := (R Z3602 u200 200)
  have good : Claims4 f s25050 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4384 u36 36),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1244,(R Z5824 u56 56),Z1244,Z1244⟩,⟨(R u37 Z2278 37),Z7725,(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3089⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4668,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u85 Z1481 85),Z6534,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R u44 Z2447 44),(R Z7815 u104 104),(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3247⟩,⟨⟨(R u80 Z713 80),Z5039,(R u80 Z713 80),(R u80 Z713 80)⟩,⟨Z1615,(R Z6771 u104 104),Z1615,Z1615⟩,Z2674,Z3575⟩,⟨⟨(R u18 Z1001 18),Z5387,(R u18 Z1001 18),(R u18 Z1001 18)⟩,⟨(R u37 Z1885 37),Z7395,(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R Z2856 u103 103),Z4060⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4472,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1307,(R Z5998 u104 104),Z1307,Z1307⟩,⟨Z2341,(R Z7747 u104 104),Z2341,Z2341⟩,(R u121 Z3143 121)⟩,⟨⟨(R u74 Z510 74),Z4728,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨Z1519,Z6562,Z1519,Z1519⟩,(R u18 Z2545 18),Z3280⟩,⟨⟨(R u80 Z804 80),(R Z5090 u22 22),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u80 Z1651 80),(R Z6840 u104 104),(R u80 Z1651 80),(R u80 Z1651 80)⟩,Z2691,Z3783⟩,⟨⟨(R u85 Z1069 85),(R Z5443 u22 22),(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R u37 Z1969 37),Z7654,(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R Z2910 u104 104),Z4156⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4540 u56 56),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u91 Z1385 91),Z6273,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2379,(R Z7770 u104 104),Z2379,Z2379⟩,Z3181⟩,⟨⟨(R (R Z586 u10 10) u16 16),(R (R Z4879 u8 8) u56 56),(R (R Z586 u10 10) u16 16),(R (R Z586 u10 10) u16 16)⟩,⟨Z1540,(R Z6607 u104 104),Z1540,Z1540⟩,(R Z2590 u82 82),Z3304⟩,⟨⟨(R u80 Z820 80),(R Z5315 u22 22),(R u80 Z820 80),(R u80 Z820 80)⟩,⟨Z1752,(R Z6861 u104 104),Z1752,Z1752⟩,(R u101 (R u85 Z2746 85) 101),Z3873⟩,⟨⟨(R u85 Z1175 85),(R (R Z5490 u22 22) u56 56),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u44 Z2128 44),Z7678,(R u44 Z2128 44),(R u44 Z2128 44)⟩,(R u121 Z2944 121),Z4248⟩⟩,⟨⟨⟨Z192,Z4604,Z192,Z192⟩,⟨(R u91 Z1421 91),Z6486,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2421,Z7792,Z2421,Z2421⟩,Z3203⟩,⟨⟨Z660,(R Z4958 u22 22),Z660,Z660⟩,⟨(R u27 Z1565 27),(R Z6624 u104 104),(R u27 Z1565 27),(R u27 Z1565 27)⟩,Z2630,Z3343⟩,⟨⟨(R (R (R u18 (R Z906 u2 2) 18) u22 22) u146 146),Z5361,(R (R (R u18 (R Z906 u2 2) 18) u22 22) u146 146),(R (R (R u18 (R Z906 u2 2) 18) u22 22) u146 146)⟩,⟨(R Z1814 u103 103),(R Z7354 u104 104),(R Z1814 u103 103),(R Z1814 u103 103)⟩,Z2803,(R Z3996 u8 8)⟩,⟨⟨(R (R (R (R Z1224 u8 8) u22 22) u56 56) u152 152),(R Z5761 u36 36),(R (R (R (R Z1224 u8 8) u22 22) u56 56) u152 152),(R (R (R (R Z1224 u8 8) u22 22) u56 56) u152 152)⟩,⟨(R Z2219 u108 108),(R Z7697 u104 104),(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R u121 Z2979 121),Z4307⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4408 u56 56),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1249,(R Z5848 u56 56),Z1249,Z1249⟩,⟨(R u101 Z2304 101),Z7732,(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R Z3101 u108 108)⟩,⟨⟨(R u74 Z492 74),Z4684,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u85 Z1493 85),(R Z6539 u104 104),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R u80 Z2465 80),Z7834,(R u80 Z2465 80),(R u80 Z2465 80)⟩,Z3260⟩,⟨⟨(R (R Z749 u7 7) u16 16),(R Z5073 u22 22),(R (R Z749 u7 7) u16 16),(R (R Z749 u7 7) u16 16)⟩,⟨(R Z1629 u16 16),Z6776,(R Z1629 u16 16),(R Z1629 u16 16)⟩,Z2678,Z3591⟩,⟨⟨Z1008,Z5400,Z1008,Z1008⟩,⟨(R u101 Z1892 101),Z7637,(R u101 Z1892 101),(R u101 Z1892 101)⟩,Z2887,Z4092⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4496,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R Z1355 u82 82),Z6018,(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨(R (R Z2351 u38 38) u174 174),Z7757,(R (R Z2351 u38 38) u174 174),(R (R Z2351 u38 38) u174 174)⟩,Z3155⟩,⟨⟨(R u27 Z522 27),(R (R Z4789 u8 8) u36 36),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R (R Z1525 u22 22) u158 158),(R Z6571 u104 104),(R (R Z1525 u22 22) u158 158),(R (R Z1525 u22 22) u158 158)⟩,(R u18 Z2557 18),Z3292⟩,⟨⟨(R u80 Z808 80),(R (R Z5098 u22 22) u56 56),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6845,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,Z2697,Z3792⟩,⟨⟨(R u85 Z1083 85),(R Z5462 u22 22),(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R (R (R (R Z2033 u8 8) u36 36) u38 38) u168 168),Z7658,(R (R (R (R Z2033 u8 8) u36 36) u38 38) u168 168),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u168 168)⟩,(R u57 Z2929 57),Z4172⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u8 8) u132 132),(R Z4556 u36 36),(R (R (R Z162 u2 2) u8 8) u132 132),(R (R (R Z162 u2 2) u8 8) u132 132)⟩,⟨(R u91 Z1390 91),Z6450,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2388,(R Z7774 u104 104),Z2388,Z2388⟩,Z3188⟩,⟨⟨(R u80 (R u74 Z602 74) 80),(R (R Z4898 u8 8) u56 56),(R u80 (R u74 Z602 74) 80),(R u80 (R u74 Z602 74) 80)⟩,⟨Z1545,(R Z6611 u104 104),Z1545,Z1545⟩,Z2594,Z3308⟩,⟨⟨(R u80 Z824 80),(R Z5321 u22 22),(R u80 Z824 80),(R u80 Z824 80)⟩,⟨Z1761,Z6871,Z1761,Z1761⟩,(R (R (R (R Z2777 u22 22) u38 38) u56 56) u182 182),Z3877⟩,⟨⟨(R u71 Z1184 71),(R Z5496 u22 22),(R u71 Z1184 71),(R u71 Z1184 71)⟩,⟨(R u74 Z2152 74),Z7682,(R u74 Z2152 74),(R u74 Z2152 74)⟩,(R u57 Z2948 57),Z4264⟩⟩,⟨⟨⟨(R u71 Z334 71),Z4624,(R u71 Z334 71),(R u71 Z334 71)⟩,⟨(R u91 Z1425 91),(R Z6501 u104 104),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R Z2430 u103 103),(R Z7803 u104 104),(R Z2430 u103 103),(R Z2430 u103 103)⟩,Z3207⟩,⟨⟨(R Z669 u69 69),(R Z4963 u22 22),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1580 91),(R Z6628 u104 104),(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2642,Z3463⟩,⟨⟨(R u27 Z945 27),Z5366,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1848,Z7367,Z1848,Z1848⟩,Z2824,(R (R Z4012 u8 8) u36 36)⟩,⟨⟨Z1230,(R Z5771 u36 36),Z1230,Z1230⟩,⟨(R u44 Z2224 44),Z7702,(R u44 Z2224 44),(R u44 Z2224 44)⟩,Z2998,(R Z4320 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4432 u36 36),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5910,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u101 Z2313 101),Z7738,(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u57 Z3106 57)⟩,⟨⟨(R u74 Z499 74),Z4700,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨Z1503,Z6549,Z1503,Z1503⟩,⟨(R u57 Z2490 57),Z7840,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3265⟩,⟨⟨(R u80 (R u71 Z758 71) 80),(R Z5078 u36 36),(R u80 (R u71 Z758 71) 80),(R u80 (R u71 Z758 71) 80)⟩,⟨Z1641,(R Z6821 u104 104),Z1641,Z1641⟩,Z2683,Z3614⟩,⟨⟨Z1032,(R Z5412 u56 56),Z1032,Z1032⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u103 103),(R Z7644 u104 104),(R (R u101 (R Z1904 u69 69) 101) u103 103),(R (R u101 (R Z1904 u69 69) 101) u103 103)⟩,Z2894,Z4112⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4508,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u27 Z1377 27),Z6245,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2367,Z7761,Z2367,Z2367⟩,Z3168⟩,⟨⟨(R u91 Z554 91),(R (R Z4802 u8 8) u22 22),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1530,Z6590,Z1530,Z1530⟩,Z2570,Z3296⟩,⟨⟨(R u80 Z812 80),(R Z5151 u36 36),(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6851,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,(R u101 Z2729 101),Z3837⟩,⟨⟨(R u85 (R Z1094 u69 69) 85),(R Z5473 u22 22),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R (R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56) u168 168),(R Z7664 u104 104),(R (R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56) u168 168),(R (R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56) u168 168)⟩,(R u121 Z2934 121),Z4184⟩⟩,⟨⟨⟨(R (R (R (R Z167 u2 2) u8 8) u36 36) u132 132),(R Z4572 u36 36),(R (R (R (R Z167 u2 2) u8 8) u36 36) u132 132),(R (R (R (R Z167 u2 2) u8 8) u36 36) u132 132)⟩,⟨(R u27 Z1395 27),Z6458,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2401,Z7784,Z2401,Z2401⟩,Z3195⟩,⟨⟨Z621,Z4939,Z621,Z621⟩,⟨Z1549,(R Z6616 u104 104),Z1549,Z1549⟩,Z2613,Z3312⟩,⟨⟨(R u80 Z828 80),Z5341,(R u80 Z828 80),(R u80 Z828 80)⟩,⟨(R (R Z1786 u36 36) u163 163),Z6875,(R (R Z1786 u36 36) u163 163),(R (R Z1786 u36 36) u163 163)⟩,Z2790,Z3882⟩,⟨⟨(R u85 Z1189 85),(R (R Z5505 u22 22) u56 56),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u74 Z2163 74),Z7688,(R u74 Z2163 74),(R u74 Z2163 74)⟩,(R u57 Z2953 57),Z4280⟩⟩,⟨⟨⟨(R (R u71 (R Z350 u69 69) 71) u103 103),Z4640,(R (R u71 (R Z350 u69 69) 71) u103 103),(R (R u71 (R Z350 u69 69) 71) u103 103)⟩,⟨(R u91 Z1429 91),Z6509,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2435,(R Z7807 u104 104),Z2435,Z2435⟩,Z3211⟩,⟨⟨(R u6 Z691 6),(R Z5018 u36 36),(R u6 Z691 6),(R u6 Z691 6)⟩,⟨(R u91 Z1590 91),Z6656,(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2647,Z3563⟩,⟨⟨(R u91 Z977 91),(R Z5373 u36 36),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R Z1866 u104 104) u108 108),(R Z7373 u104 104),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,Z2834,(R Z4028 u8 8)⟩,⟨⟨Z1236,Z5789,Z1236,Z1236⟩,⟨(R u44 Z2230 44),(R Z7707 u104 104),(R u44 Z2230 44),(R u44 Z2230 44)⟩,(R u57 (R u27 Z3015 27) 57),(R Z4348 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4456 u56 56),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5985,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u101 Z2322 101),(R Z7743 u104 104),(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u121 Z3136 121)⟩,⟨⟨(R u74 Z506 74),(R Z4716 u56 56),(R u74 Z506 74),(R u74 Z506 74)⟩,⟨Z1510,Z6554,Z1510,Z1510⟩,⟨(R u121 Z2529 121),Z7845,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3271⟩,⟨⟨(R u71 Z764 71),Z5085,(R u71 Z764 71),(R u71 Z764 71)⟩,⟨Z1647,Z6830,Z1647,Z1647⟩,Z2687,Z3620⟩,⟨⟨(R Z1037 u82 82),(R Z5431 u22 22),(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨(R (R Z1957 u70 70) u104 104),Z7649,(R (R Z1957 u70 70) u104 104),(R (R Z1957 u70 70) u104 104)⟩,Z2903,Z4140⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4524,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u91 Z1381 91),(R Z6261 u104 104),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2374,Z7765,Z2374,Z2374⟩,Z3175⟩,⟨⟨Z560,(R (R Z4863 u8 8) u36 36),Z560,Z560⟩,⟨Z1534,Z6598,Z1534,Z1534⟩,Z2581,Z3300⟩,⟨⟨(R u80 Z816 80),Z5206,(R u80 Z816 80),(R u80 Z816 80)⟩,⟨Z1712,(R Z6857 u104 104),Z1712,Z1712⟩,(R u101 Z2738 101),Z3860⟩,⟨⟨Z1136,(R Z5478 u22 22),Z1136,Z1136⟩,⟨(R u121 Z2106 121),Z7674,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 Z2940 121),(R Z4216 u36 36)⟩⟩,⟨⟨⟨Z188,(R Z4588 u36 36),Z188,Z188⟩,⟨(R u27 Z1400 27),Z6469,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2409,Z7788,Z2409,Z2409⟩,Z3199⟩,⟨⟨(R (R Z642 u5 5) u141 141),Z4944,(R (R Z642 u5 5) u141 141),(R (R Z642 u5 5) u141 141)⟩,⟨(R u27 Z1558 27),(R Z6620 u104 104),(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z2621,Z3316⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z5351,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1799,(R Z7335 u104 104),Z1799,Z1799⟩,Z2797,(R Z3984 u8 8)⟩,⟨⟨Z1201,(R Z5728 u56 56),Z1201,Z1201⟩,⟨Z2207,Z7693,Z2207,Z2207⟩,(R u121 Z2975 121),Z4292⟩⟩,⟨⟨⟨(R u80 (R u71 Z387 71) 80),Z4656,(R u80 (R u71 Z387 71) 80),(R u80 (R u71 Z387 71) 80)⟩,⟨(R Z1469 u21 21),Z6515,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u44 Z2440 44),(R Z7811 u104 104),(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3239⟩,⟨⟨(R u80 Z701 80),Z5029,(R u80 Z701 80),(R u80 Z701 80)⟩,⟨(R u91 Z1597 91),Z6679,(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2662,Z3569⟩,⟨⟨Z985,(R (R Z5378 u36 36) u56 56),Z985,Z985⟩,⟨(R (R Z1870 u104 104) u108 108),Z7386,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,Z2845,(R Z4040 u8 8)⟩,⟨⟨Z1240,(R Z5807 u56 56),Z1240,Z1240⟩,⟨(R u44 Z2239 44),(R Z7711 u104 104),(R u44 Z2239 44),(R u44 Z2239 44)⟩,(R u121 (R u91 Z3041 91) 121),(R Z4360 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4396,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1245,(R Z5828 u56 56),Z1245,Z1245⟩,⟨(R u37 Z2281 37),Z7726,(R u37 Z2281 37),(R u37 Z2281 37)⟩,Z3096⟩,⟨⟨(R u65 Z450 65),Z4672,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u85 Z1482 85),Z6536,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2449,(R Z7816 u104 104),Z2449,Z2449⟩,Z3257⟩,⟨⟨(R u74 Z716 74),(R Z5043 u56 56),(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z1617,Z6773,Z1617,Z1617⟩,Z2675,Z3577⟩,⟨⟨(R u18 Z1002 18),Z5390,(R u18 Z1002 18),(R u18 Z1002 18)⟩,⟨(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u165 165),Z7633,(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u165 165),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u165 165)⟩,(R Z2857 u103 103),Z4080⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4476 u36 36),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z1330 u10 10),(R Z6000 u104 104),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2345,Z7754,Z2345,Z2345⟩,(R u121 Z3144 121)⟩,⟨⟨(R u74 Z511 74),Z4732,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R (R Z1521 u22 22) u158 158),Z6564,(R (R Z1521 u22 22) u158 158),(R (R Z1521 u22 22) u158 158)⟩,Z2552,Z3283⟩,⟨⟨(R u80 Z805 80),(R Z5091 u22 22),(R u80 Z805 80),(R u80 Z805 80)⟩,⟨(R u80 Z1652 80),Z6842,(R u80 Z1652 80),(R u80 Z1652 80)⟩,Z2692,Z3784⟩,⟨⟨(R u85 Z1070 85),(R (R Z5450 u22 22) u56 56),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u37 Z1970 37),Z7655,(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R Z2911 u104 104),Z4160⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4544,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u91 Z1387 91),Z6285,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2380,(R Z7771 u104 104),Z2380,Z2380⟩,Z3183⟩,⟨⟨(R u80 (R u74 Z592 74) 80),(R (R Z4885 u8 8) u56 56),(R u80 (R u74 Z592 74) 80),(R u80 (R u74 Z592 74) 80)⟩,⟨Z1541,(R Z6608 u104 104),Z1541,Z1541⟩,(R Z2591 u82 82),Z3305⟩,⟨⟨(R u80 Z821 80),(R Z5316 u22 22),(R u80 Z821 80),(R u80 Z821 80)⟩,⟨Z1754,(R Z6862 u104 104),Z1754,Z1754⟩,Z2753,Z3874⟩,⟨⟨(R u85 (R u71 Z1177 71) 85),(R Z5491 u22 22),(R u85 (R u71 Z1177 71) 85),(R u85 (R u71 Z1177 71) 85)⟩,⟨(R u44 Z2129 44),Z7679,(R u44 Z2129 44),(R u44 Z2129 44)⟩,(R u121 Z2945 121),Z4252⟩⟩,⟨⟨⟨Z193,(R Z4608 u56 56),Z193,Z193⟩,⟨(R u91 Z1422 91),Z6494,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2424,Z7793,Z2424,Z2424⟩,Z3204⟩,⟨⟨(R Z665 u69 69),(R Z4959 u22 22),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u27 Z1566 27),(R Z6625 u104 104),(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2632,Z3432⟩,⟨⟨(R (R (R u18 (R Z908 u2 2) 18) u22 22) u146 146),Z5362,(R (R (R u18 (R Z908 u2 2) 18) u22 22) u146 146),(R (R (R u18 (R Z908 u2 2) 18) u22 22) u146 146)⟩,⟨Z1815,Z7357,Z1815,Z1815⟩,Z2804,(R Z4000 u8 8)⟩,⟨⟨(R (R (R (R Z1225 u8 8) u22 22) u56 56) u152 152),(R Z5762 u36 36),(R (R (R (R Z1225 u8 8) u22 22) u56 56) u152 152),(R (R (R (R Z1225 u8 8) u22 22) u56 56) u152 152)⟩,⟨(R Z2220 u108 108),Z7699,(R Z2220 u108 108),(R Z2220 u108 108)⟩,(R u121 Z2980 121),Z4308⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4412,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1250,(R Z5849 u56 56),Z1250,Z1250⟩,⟨(R u101 Z2307 101),(R Z7733 u104 104),(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R Z3102 u108 108)⟩,⟨⟨(R u74 Z496 74),Z4688,(R u74 Z496 74),(R u74 Z496 74)⟩,⟨Z1496,(R Z6540 u104 104),Z1496,Z1496⟩,⟨(R u80 Z2471 80),Z7835,(R u80 Z2471 80),(R u80 Z2471 80)⟩,Z3262⟩,⟨⟨(R u80 (R u71 Z752 71) 80),Z5075,(R u80 (R u71 Z752 71) 80),(R u80 (R u71 Z752 71) 80)⟩,⟨(R Z1631 u16 16),Z6778,(R Z1631 u16 16),(R Z1631 u16 16)⟩,Z2679,Z3593⟩,⟨⟨Z1021,Z5401,Z1021,Z1021⟩,⟨(R u101 Z1898 101),Z7638,(R u101 Z1898 101),(R u101 Z1898 101)⟩,Z2889,Z4096⟩⟩,⟨⟨⟨Z88,(R Z4499 u56 56),Z88,Z88⟩,⟨(R u27 Z1363 27),Z6022,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R (R Z2353 u38 38) u174 174),Z7758,(R (R Z2353 u38 38) u174 174),(R (R Z2353 u38 38) u174 174)⟩,Z3158⟩,⟨⟨(R u27 Z524 27),(R (R Z4795 u8 8) u56 56),(R u27 Z524 27),(R u27 Z524 27)⟩,⟨Z1527,(R Z6572 u104 104),Z1527,Z1527⟩,(R u18 Z2560 18),Z3293⟩,⟨⟨(R u80 Z809 80),(R Z5100 u22 22),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6846,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2700,Z3830⟩,⟨⟨(R u85 (R Z1091 u69 69) 85),(R (R (R Z5469 u22 22) u36 36) u56 56),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R (R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56) u168 168),(R Z7661 u104 104),(R (R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56) u168 168),(R (R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56) u168 168)⟩,(R u121 Z2931 121),(R Z4175 u56 56)⟩⟩,⟨⟨⟨(R (R (R (R Z163 u2 2) u8 8) u36 36) u132 132),(R Z4560 u36 36),(R (R (R (R Z163 u2 2) u8 8) u36 36) u132 132),(R (R (R (R Z163 u2 2) u8 8) u36 36) u132 132)⟩,⟨(R u91 Z1391 91),Z6452,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2389,(R Z7775 u104 104),Z2389,Z2389⟩,Z3192⟩,⟨⟨(R u80 (R u74 Z603 74) 80),(R (R Z4899 u8 8) u56 56),(R u80 (R u74 Z603 74) 80),(R u80 (R u74 Z603 74) 80)⟩,⟨Z1546,(R Z6612 u104 104),Z1546,Z1546⟩,Z2600,Z3309⟩,⟨⟨(R u80 Z825 80),(R (R Z5323 u22 22) u56 56),(R u80 Z825 80),(R u80 Z825 80)⟩,⟨Z1762,Z6872,Z1762,Z1762⟩,(R (R (R (R Z2779 u22 22) u38 38) u56 56) u182 182),Z3879⟩,⟨⟨(R u85 (R u71 Z1186 71) 85),(R Z5502 u22 22),(R u85 (R u71 Z1186 71) 85),(R u85 (R u71 Z1186 71) 85)⟩,⟨Z2160,Z7683,Z2160,Z2160⟩,(R u57 Z2950 57),Z4268⟩⟩,⟨⟨⟨(R u71 (R Z347 u69 69) 71),Z4628,(R u71 (R Z347 u69 69) 71),(R u71 (R Z347 u69 69) 71)⟩,⟨(R u91 Z1426 91),(R Z6502 u104 104),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2432 u103 103),(R Z7804 u104 104),(R Z2432 u103 103),(R Z2432 u103 103)⟩,Z3208⟩,⟨⟨Z671,(R Z5013 u36 36),Z671,Z671⟩,⟨(R u91 Z1584 91),Z6653,(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2644,Z3465⟩,⟨⟨(R u27 Z954 27),Z5370,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1854,Z7368,Z1854,Z1854⟩,(R (R Z2827 u56 56) u183 183),(R Z4016 u8 8)⟩,⟨⟨Z1231,(R (R Z5783 u36 36) u56 56),Z1231,Z1231⟩,⟨(R u44 Z2226 44),Z7703,(R u44 Z2226 44),(R u44 Z2226 44)⟩,(R u57 (R u27 Z3003 27) 57),(R Z4328 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4440,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5965,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u101 Z2316 101),Z7739,(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u57 Z3112 57)⟩,⟨⟨(R u74 Z500 74),Z4704,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨Z1504,Z6550,Z1504,Z1504⟩,⟨(R u121 Z2516 121),Z7842,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3267⟩,⟨⟨(R u80 (R u71 Z759 71) 80),Z5080,(R u80 (R u71 Z759 71) 80),(R u80 (R u71 Z759 71) 80)⟩,⟨(R u80 Z1642 80),Z6823,(R u80 Z1642 80),(R u80 Z1642 80)⟩,Z2684,Z3615⟩,⟨⟨Z1033,Z5415,Z1033,Z1033⟩,⟨(R u101 Z1936 101),Z7646,(R u101 Z1936 101),(R u101 Z1936 101)⟩,Z2896,Z4116⟩⟩,⟨⟨⟨(R Z113 u7 7),Z4512,(R Z113 u7 7),(R Z113 u7 7)⟩,⟨(R u91 Z1378 91),Z6249,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2368,Z7762,Z2368,Z2368⟩,Z3172⟩,⟨⟨(R u91 Z555 91),(R (R (R Z4809 u8 8) u22 22) u56 56),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1531,Z6593,Z1531,Z1531⟩,Z2573,Z3297⟩,⟨⟨(R u80 Z813 80),(R Z5168 u56 56),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6853,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R u101 Z2732 101),Z3841⟩,⟨⟨(R u85 Z1123 85),(R Z5474 u22 22),(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R u57 Z2067 57),(R Z7665 u104 104),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u121 Z2935 121),Z4188⟩⟩,⟨⟨⟨Z185,(R (R Z4576 u36 36) u56 56),Z185,Z185⟩,⟨(R u27 Z1397 27),(R Z6461 u104 104),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2403 u175 175),Z7785,(R Z2403 u175 175),(R Z2403 u175 175)⟩,Z3196⟩,⟨⟨Z628,Z4940,Z628,Z628⟩,⟨Z1550,(R Z6617 u104 104),Z1550,Z1550⟩,Z2616,Z3313⟩,⟨⟨(R u80 Z829 80),Z5345,(R u80 Z829 80),(R u80 Z829 80)⟩,⟨(R (R Z1787 u36 36) u163 163),Z6876,(R (R Z1787 u36 36) u163 163),(R (R Z1787 u36 36) u163 163)⟩,Z2792,Z3886⟩,⟨⟨(R u85 (R u71 Z1190 71) 85),(R Z5604 u56 56),(R u85 (R u71 Z1190 71) 85),(R u85 (R u71 Z1190 71) 85)⟩,⟨(R Z2164 u108 108),(R Z7689 u104 104),(R Z2164 u108 108),(R Z2164 u108 108)⟩,(R u57 Z2955 57),Z4284⟩⟩,⟨⟨⟨(R (R u71 (R Z352 u69 69) 71) u103 103),Z4644,(R (R u71 (R Z352 u69 69) 71) u103 103),(R (R u71 (R Z352 u69 69) 71) u103 103)⟩,⟨(R u91 Z1430 91),Z6510,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u44 Z2436 44),(R Z7808 u104 104),(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3219⟩,⟨⟨(R (R Z694 u10 10) u16 16),Z5021,(R (R Z694 u10 10) u16 16),(R (R Z694 u10 10) u16 16)⟩,⟨(R u91 Z1591 91),Z6666,(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2649,Z3564⟩,⟨⟨(R u91 Z979 91),(R Z5374 u36 36),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R Z1867 u104 104),(R Z7374 u104 104),(R Z1867 u104 104),(R Z1867 u104 104)⟩,Z2837,(R Z4032 u8 8)⟩,⟨⟨Z1237,(R Z5792 u56 56),Z1237,Z1237⟩,⟨(R u44 Z2233 44),(R Z7708 u104 104),(R u44 Z2233 44),(R u44 Z2233 44)⟩,(R u121 (R u91 Z3029 91) 121),(R Z4352 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4460,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5986,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2325,(R Z7744 u104 104),Z2325,Z2325⟩,(R u121 Z3137 121)⟩,⟨⟨(R u74 Z507 74),(R Z4719 u56 56),(R u74 Z507 74),(R u74 Z507 74)⟩,⟨Z1512,Z6556,Z1512,Z1512⟩,⟨Z2537,Z7846,Z2537,Z2537⟩,Z3274⟩,⟨⟨(R u71 Z765 71),Z5086,(R u71 Z765 71),(R u71 Z765 71)⟩,⟨(R u80 Z1648 80),(R Z6831 u104 104),(R u80 Z1648 80),(R u80 Z1648 80)⟩,Z2688,Z3763⟩,⟨⟨(R Z1038 u82 82),(R Z5432 u22 22),(R Z1038 u82 82),(R Z1038 u82 82)⟩,⟨(R u37 Z1959 37),Z7650,(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R Z2906 u104 104),Z4144⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4528,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u91 Z1382 91),(R Z6262 u104 104),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2376,Z7766,Z2376,Z2376⟩,Z3178⟩,⟨⟨Z565,(R (R (R Z4864 u8 8) u36 36) u56 56),Z565,Z565⟩,⟨Z1536,Z6600,Z1536,Z1536⟩,Z2584,Z3301⟩,⟨⟨(R u80 Z817 80),(R Z5288 u56 56),(R u80 Z817 80),(R u80 Z817 80)⟩,⟨(R (R (R (R Z1734 u2 2) u36 36) u38 38) u162 162),(R Z6858 u104 104),(R (R (R (R Z1734 u2 2) u36 36) u38 38) u162 162),(R (R (R (R Z1734 u2 2) u36 36) u38 38) u162 162)⟩,(R u101 Z2740 101),Z3861⟩,⟨⟨(R (R Z1147 u70 70) u82 82),(R Z5483 u22 22),(R (R Z1147 u70 70) u82 82),(R (R Z1147 u70 70) u82 82)⟩,⟨Z2112,Z7675,Z2112,Z2112⟩,(R u121 Z2941 121),Z4224⟩⟩,⟨⟨⟨Z189,Z4592,Z189,Z189⟩,⟨(R u27 Z1401 27),Z6470,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2414,Z7789,Z2414,Z2414⟩,Z3200⟩,⟨⟨(R (R Z643 u5 5) u141 141),Z4945,(R (R Z643 u5 5) u141 141),(R (R Z643 u5 5) u141 141)⟩,⟨(R u27 Z1559 27),(R Z6621 u104 104),(R u27 Z1559 27),(R u27 Z1559 27)⟩,Z2623,Z3331⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z5352,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1811,Z7343,Z1811,Z1811⟩,Z2800,(R Z3988 u8 8)⟩,⟨⟨Z1206,(R Z5748 u56 56),Z1206,Z1206⟩,⟨Z2211,Z7694,Z2211,Z2211⟩,(R u121 Z2976 121),Z4296⟩⟩,⟨⟨⟨Z406,(R Z4659 u56 56),Z406,Z406⟩,⟨Z1470,Z6522,Z1470,Z1470⟩,⟨(R u44 Z2441 44),(R Z7812 u104 104),(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3240⟩,⟨⟨(R u74 Z703 74),(R Z5032 u56 56),(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u91 Z1598 91),Z6702,(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R (R (R Z2670 u36 36) u56 56) u180 180),Z3570⟩,⟨⟨Z989,Z5382,Z989,Z989⟩,⟨(R u37 Z1878 37),Z7388,(R u37 Z1878 37),(R u37 Z1878 37)⟩,Z2850,(R Z4044 u8 8)⟩,⟨⟨Z1241,(R Z5811 u56 56),Z1241,Z1241⟩,⟨(R u44 Z2242 44),Z7720,(R u44 Z2242 44),(R u44 Z2242 44)⟩,Z3052,(R Z4364 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4400,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1247,(R Z5832 u56 56),Z1247,Z1247⟩,⟨(R u37 Z2285 37),Z7727,(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R Z3099 u108 108)⟩,⟨⟨(R u74 Z486 74),Z4676,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨Z1483,(R Z6537 u104 104),Z1483,Z1483⟩,⟨(R u44 Z2452 44),(R Z7817 u104 104),(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3258⟩,⟨⟨Z724,(R Z5047 u56 56),Z724,Z724⟩,⟨Z1621,Z6774,Z1621,Z1621⟩,Z2676,Z3579⟩,⟨⟨(R u18 Z1005 18),Z5394,(R u18 Z1005 18),(R u18 Z1005 18)⟩,⟨(R u101 Z1890 101),Z7634,(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R Z2858 u103 103),(R Z4084 u36 36)⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4488,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u74 Z1345 74),Z6005,(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨Z2348,Z7755,Z2348,Z2348⟩,(R u121 Z3149 121)⟩,⟨⟨(R u27 Z518 27),(R Z4744 u8 8),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R (R Z1522 u22 22) u158 158),(R Z6569 u104 104),(R (R Z1522 u22 22) u158 158),(R (R Z1522 u22 22) u158 158)⟩,Z2553,(R (R Z3289 u56 56) u192 192)⟩,⟨⟨(R u80 Z806 80),(R (R Z5092 u22 22) u36 36),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1654,Z6843,Z1654,Z1654⟩,Z2693,Z3786⟩,⟨⟨(R u85 Z1072 85),(R Z5452 u22 22),(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R u37 Z1972 37),Z7656,(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u57 Z2918 57),Z4164⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4548,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u91 Z1388 91),Z6289,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2381,(R Z7772 u104 104),Z2381,Z2381⟩,Z3186⟩,⟨⟨(R u74 Z593 74),(R Z4886 u8 8),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z1543,(R Z6609 u104 104),Z1543,Z1543⟩,(R Z2592 u82 82),Z3306⟩,⟨⟨(R u80 Z822 80),(R (R Z5317 u22 22) u36 36),(R u80 Z822 80),(R u80 Z822 80)⟩,⟨Z1759,Z6869,Z1759,Z1759⟩,Z2758,Z3875⟩,⟨⟨(R u85 Z1178 85),(R Z5494 u22 22),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨Z2148,Z7680,Z2148,Z2148⟩,Z2946,(R Z4256 u22 22)⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4612,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u91 Z1423 91),Z6496,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2427,Z7794,Z2427,Z2427⟩,Z3205⟩,⟨⟨(R Z666 u69 69),(R Z4961 u22 22),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u27 Z1571 27),(R Z6626 u104 104),(R u27 Z1571 27),(R u27 Z1571 27)⟩,Z2639,Z3456⟩,⟨⟨(R (R (R u18 (R Z909 u2 2) 18) u22 22) u146 146),(R Z5363 u36 36),(R (R (R u18 (R Z909 u2 2) 18) u22 22) u146 146),(R (R (R u18 (R Z909 u2 2) 18) u22 22) u146 146)⟩,⟨(R Z1817 u103 103),Z7358,(R Z1817 u103 103),(R Z1817 u103 103)⟩,Z2805,(R Z4004 u8 8)⟩,⟨⟨(R (R (R (R Z1227 u8 8) u22 22) u56 56) u152 152),(R Z5765 u36 36),(R (R (R (R Z1227 u8 8) u22 22) u56 56) u152 152),(R (R (R (R Z1227 u8 8) u22 22) u56 56) u152 152)⟩,⟨(R Z2221 u108 108),Z7700,(R Z2221 u108 108),(R Z2221 u108 108)⟩,(R u121 Z2981 121),Z4312⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u5 5) u129 129),Z4416,(R (R (R (R u1 Z18 1) u2 2) u5 5) u129 129),(R (R (R (R u1 Z18 1) u2 2) u5 5) u129 129)⟩,⟨Z1251,(R Z5857 u56 56),Z1251,Z1251⟩,⟨(R u101 Z2310 101),Z7736,(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R Z3103 u108 108)⟩,⟨⟨(R u74 Z497 74),Z4692,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1500,Z6546,Z1500,Z1500⟩,⟨(R u80 Z2477 80),Z7836,(R u80 Z2477 80),(R u80 Z2477 80)⟩,Z3263⟩,⟨⟨(R u80 Z754 80),Z5076,(R u80 Z754 80),(R u80 Z754 80)⟩,⟨(R u80 Z1635 80),Z6819,(R u80 Z1635 80),(R u80 Z1635 80)⟩,Z2680,Z3595⟩,⟨⟨Z1022,Z5402,Z1022,Z1022⟩,⟨(R u101 Z1899 101),Z7641,(R u101 Z1899 101),(R u101 Z1899 101)⟩,Z2890,Z4104⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4500 u56 56),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u27 Z1368 27),Z6024,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R (R Z2354 u38 38) u174 174),Z7759,(R (R Z2354 u38 38) u174 174),(R (R Z2354 u38 38) u174 174)⟩,Z3160⟩,⟨⟨(R u27 Z531 27),(R (R Z4800 u8 8) u22 22),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1528,Z6582,Z1528,Z1528⟩,Z2562,Z3294⟩,⟨⟨(R u80 Z810 80),Z5141,(R u80 Z810 80),(R u80 Z810 80)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z6848 u104 104),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,(R u37 Z2703 37),Z3833⟩,⟨⟨(R u85 (R Z1092 u69 69) 85),(R (R Z5470 u22 22) u36 36),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R (R (R (R Z2035 u8 8) u38 38) u56 56) u168 168),(R Z7662 u104 104),(R (R (R (R Z2035 u8 8) u38 38) u56 56) u168 168),(R (R (R (R Z2035 u8 8) u38 38) u56 56) u168 168)⟩,(R u121 Z2932 121),(R Z4176 u56 56)⟩⟩,⟨⟨⟨(R (R (R (R Z164 u2 2) u8 8) u36 36) u132 132),(R Z4564 u36 36),(R (R (R (R Z164 u2 2) u8 8) u36 36) u132 132),(R (R (R (R Z164 u2 2) u8 8) u36 36) u132 132)⟩,⟨(R u91 Z1393 91),Z6454,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2392,Z7782,Z2392,Z2392⟩,Z3193⟩,⟨⟨(R u80 Z608 80),(R (R Z4900 u8 8) u56 56),(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1547,(R Z6613 u104 104),Z1547,Z1547⟩,Z2601,Z3310⟩,⟨⟨(R u80 Z826 80),(R Z5324 u22 22),(R u80 Z826 80),(R u80 Z826 80)⟩,⟨Z1763,Z6873,Z1763,Z1763⟩,Z2781,Z3880⟩,⟨⟨(R u85 Z1187 85),(R (R Z5503 u22 22) u56 56),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u74 Z2161 74),Z7685,(R u74 Z2161 74),(R u74 Z2161 74)⟩,(R u57 Z2951 57),Z4272⟩⟩,⟨⟨⟨(R (R u71 (R Z348 u69 69) 71) u103 103),Z4632,(R (R u71 (R Z348 u69 69) 71) u103 103),(R (R u71 (R Z348 u69 69) 71) u103 103)⟩,⟨(R u91 Z1427 91),(R Z6503 u104 104),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2433 u103 103),(R Z7805 u104 104),(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3209⟩,⟨⟨(R u6 Z679 6),(R Z5014 u36 36),(R u6 Z679 6),(R u6 Z679 6)⟩,⟨(R u91 Z1585 91),Z6654,(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2645,Z3539⟩,⟨⟨(R u91 Z967 91),Z5371,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1860,(R Z7371 u104 104),Z1860,Z1860⟩,(R (R Z2829 u56 56) u183 183),(R Z4020 u8 8)⟩,⟨⟨Z1232,(R (R Z5784 u36 36) u56 56),Z1232,Z1232⟩,⟨(R u44 Z2227 44),Z7704,(R u44 Z2227 44),(R u44 Z2227 44)⟩,(R u57 (R u27 Z3012 27) 57),(R (R Z4332 u22 22) u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4444,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5966,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u101 Z2317 101),Z7740,(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u57 Z3118 57)⟩,⟨⟨(R u74 Z501 74),Z4708,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1506,Z6551,Z1506,Z1506⟩,⟨(R u121 Z2519 121),Z7843,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3268⟩,⟨⟨(R u80 Z760 80),Z5081,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u80 Z1644 80),Z6827,(R u80 Z1644 80),(R u80 Z1644 80)⟩,Z2685,Z3616⟩,⟨⟨Z1035,Z5416,Z1035,Z1035⟩,⟨(R u101 Z1937 101),Z7647,(R u101 Z1937 101),(R u101 Z1937 101)⟩,Z2898,Z4128⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4516 u36 36),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u91 Z1379 91),Z6250,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2371,Z7763,Z2371,Z2371⟩,Z3173⟩,⟨⟨(R u91 Z557 91),(R (R Z4855 u8 8) u56 56),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1532,Z6594,Z1532,Z1532⟩,Z2578,Z3298⟩,⟨⟨(R u80 Z814 80),(R Z5187 u56 56),(R u80 Z814 80),(R u80 Z814 80)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6854,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R u101 Z2734 101),Z3858⟩,⟨⟨(R u85 Z1125 85),(R Z5476 u22 22),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u121 Z2093 121),(R Z7666 u104 104),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z2938 121),Z4192⟩⟩,⟨⟨⟨Z186,(R Z4580 u36 36),Z186,Z186⟩,⟨(R u27 Z1398 27),(R Z6462 u104 104),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2404 u175 175),Z7786,(R Z2404 u175 175),(R Z2404 u175 175)⟩,Z3197⟩,⟨⟨(R (R Z639 u5 5) u141 141),(R Z4942 u36 36),(R (R Z639 u5 5) u141 141),(R (R Z639 u5 5) u141 141)⟩,⟨Z1552,(R Z6618 u104 104),Z1552,Z1552⟩,Z2618,Z3314⟩,⟨⟨Z830,Z5349,Z830,Z830⟩,⟨(R (R Z1788 u36 36) u163 163),Z6878,(R (R Z1788 u36 36) u163 163),(R (R Z1788 u36 36) u163 163)⟩,Z2794,(R Z3976 u8 8)⟩,⟨⟨(R u71 Z1193 71),(R Z5659 u56 56),(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨Z2170,Z7691,Z2170,Z2170⟩,(R u121 Z2973 121),Z4287⟩⟩,⟨⟨⟨(R u80 (R u71 Z384 71) 80),Z4648,(R u80 (R u71 Z384 71) 80),(R u80 (R u71 Z384 71) 80)⟩,⟨Z1446,Z6512,Z1446,Z1446⟩,⟨Z2437,(R Z7809 u104 104),Z2437,Z2437⟩,Z3233⟩,⟨⟨(R u80 (R u74 Z698 74) 80),Z5022,(R u80 (R u74 Z698 74) 80),(R u80 (R u74 Z698 74) 80)⟩,⟨(R u91 Z1592 91),Z6677,(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2651,Z3566⟩,⟨⟨(R u91 Z980 91),(R Z5375 u36 36),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z1868 u108 108),(R Z7375 u104 104),(R Z1868 u108 108),(R Z1868 u108 108)⟩,Z2839,(R (R Z4035 u8 8) u56 56)⟩,⟨⟨Z1238,Z5793,Z1238,Z1238⟩,⟨(R u44 Z2235 44),(R Z7709 u104 104),(R u44 Z2235 44),(R u44 Z2235 44)⟩,(R u121 (R u91 Z3038 91) 121),(R (R Z4355 u22 22) u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4464,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5994,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2329,(R Z7745 u104 104),Z2329,Z2329⟩,(R u121 Z3138 121)⟩,⟨⟨(R u74 Z508 74),(R Z4720 u56 56),(R u74 Z508 74),(R u74 Z508 74)⟩,⟨Z1513,Z6558,Z1513,Z1513⟩,⟨Z2541,Z7848,Z2541,Z2541⟩,Z3276⟩,⟨⟨(R u71 Z768 71),Z5087,(R u71 Z768 71),(R u71 Z768 71)⟩,⟨(R u80 Z1649 80),Z6834,(R u80 Z1649 80),(R u80 Z1649 80)⟩,Z2689,Z3775⟩,⟨⟨Z1040,(R (R Z5439 u22 22) u56 56),Z1040,Z1040⟩,⟨(R u37 Z1960 37),Z7651,(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R Z2908 u104 104),Z4148⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4532,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u91 Z1383 91),(R Z6264 u104 104),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2377,Z7767,Z2377,Z2377⟩,Z3179⟩,⟨⟨(R u44 Z574 44),(R (R Z4865 u8 8) u36 36),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1537,(R Z6605 u104 104),Z1537,Z1537⟩,Z2588,Z3302⟩,⟨⟨(R u80 Z818 80),(R Z5309 u56 56),(R u80 Z818 80),(R u80 Z818 80)⟩,⟨(R (R (R (R Z1735 u2 2) u36 36) u38 38) u162 162),(R Z6859 u104 104),(R (R (R (R Z1735 u2 2) u36 36) u38 38) u162 162),(R (R (R (R Z1735 u2 2) u36 36) u38 38) u162 162)⟩,(R u101 (R u85 Z2742 85) 101),Z3862⟩,⟨⟨Z1148,(R (R Z5484 u22 22) u56 56),Z1148,Z1148⟩,⟨Z2117,Z7676,Z2117,Z2117⟩,(R u121 Z2942 121),Z4228⟩⟩,⟨⟨⟨Z190,Z4596,Z190,Z190⟩,⟨(R u27 Z1403 27),Z6473,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2415,Z7790,Z2415,Z2415⟩,Z3201⟩,⟨⟨(R (R Z644 u5 5) u141 141),(R Z4948 u56 56),(R (R Z644 u5 5) u141 141),(R (R Z644 u5 5) u141 141)⟩,⟨(R u27 Z1560 27),(R Z6622 u104 104),(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2626,Z3339⟩,⟨⟨(R u18 Z898 18),Z5356,(R u18 Z898 18),(R u18 Z898 18)⟩,⟨(R Z1812 u103 103),(R Z7345 u104 104),(R Z1812 u103 103),(R Z1812 u103 103)⟩,Z2801,(R (R Z3991 u8 8) u22 22)⟩,⟨⟨(R (R (R Z1222 u8 8) u22 22) u152 152),(R Z5749 u56 56),(R (R (R Z1222 u8 8) u22 22) u152 152),(R (R (R Z1222 u8 8) u22 22) u152 152)⟩,⟨Z2214,Z7695,Z2214,Z2214⟩,(R u121 Z2977 121),(R Z4300 u56 56)⟩⟩,⟨⟨⟨(R u74 (R u65 Z434 65) 74),(R Z4660 u56 56),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u85 Z1475 85),Z6524,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2443,(R Z7813 u104 104),Z2443,Z2443⟩,Z3245⟩,⟨⟨(R u80 (R u74 Z709 74) 80),Z5033,(R u80 (R u74 Z709 74) 80),(R u80 (R u74 Z709 74) 80)⟩,⟨Z1606,Z6704,Z1606,Z1606⟩,(R (R (R Z2672 u36 36) u56 56) u180 180),Z3572⟩,⟨⟨Z995,Z5383,Z995,Z995⟩,⟨(R u37 Z1879 37),Z7389,(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R Z2853 u103 103),(R Z4048 u8 8)⟩,⟨⟨Z1242,(R Z5819 u56 56),Z1242,Z1242⟩,⟨(R (R u44 (R Z2244 u36 36) 44) u172 172),Z7721,(R (R u44 (R Z2244 u36 36) 44) u172 172),(R (R u44 (R Z2244 u36 36) 44) u172 172)⟩,(R u44 Z3069 44),(R Z4368 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4404,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1248,(R Z5834 u56 56),Z1248,Z1248⟩,⟨(R u37 Z2291 37),Z7730,(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3100⟩,⟨⟨(R u74 Z488 74),(R Z4680 u56 56),(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u85 Z1487 85),(R Z6538 u104 104),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2464,Z7833,Z2464,Z2464⟩,Z3259⟩,⟨⟨(R Z747 u16 16),(R Z5051 u56 56),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1628,Z6775,Z1628,Z1628⟩,Z2677,Z3589⟩,⟨⟨Z1006,(R Z5399 u56 56),Z1006,Z1006⟩,⟨(R u101 Z1891 101),(R Z7635 u104 104),(R u101 Z1891 101),(R u101 Z1891 101)⟩,Z2886,Z4088⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4492,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u74 Z1352 74),Z6013,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R (R Z2350 u38 38) u174 174),Z7756,(R (R Z2350 u38 38) u174 174),(R (R Z2350 u38 38) u174 174)⟩,(R u121 Z3150 121)⟩,⟨⟨(R u27 Z520 27),(R Z4760 u8 8),(R u27 Z520 27),(R u27 Z520 27)⟩,⟨(R (R Z1524 u22 22) u158 158),(R Z6570 u104 104),(R (R Z1524 u22 22) u158 158),(R (R Z1524 u22 22) u158 158)⟩,(R u18 Z2554 18),Z3291⟩,⟨⟨(R u80 Z807 80),(R Z5095 u22 22),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z1659,Z6844,Z1659,Z1659⟩,Z2695,Z3789⟩,⟨⟨(R u85 Z1079 85),(R (R Z5454 u22 22) u36 36),(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨(R (R (R (R Z2032 u36 36) u38 38) u56 56) u168 168),Z7657,(R (R (R (R Z2032 u36 36) u38 38) u56 56) u168 168),(R (R (R (R Z2032 u36 36) u38 38) u56 56) u168 168)⟩,(R u57 Z2925 57),Z4168⟩⟩,⟨⟨⟨Z141,Z4552,Z141,Z141⟩,⟨(R u91 Z1389 91),Z6449,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2382,(R Z7773 u104 104),Z2382,Z2382⟩,Z3187⟩,⟨⟨(R u80 Z596 80),(R (R Z4890 u8 8) u56 56),(R u80 Z596 80),(R u80 Z596 80)⟩,⟨Z1544,(R Z6610 u104 104),Z1544,Z1544⟩,(R Z2593 u82 82),Z3307⟩,⟨⟨(R u80 Z823 80),(R Z5320 u22 22),(R u80 Z823 80),(R u80 Z823 80)⟩,⟨Z1760,Z6870,Z1760,Z1760⟩,(R (R (R (R Z2776 u22 22) u38 38) u56 56) u182 182),Z3876⟩,⟨⟨(R u71 Z1180 71),(R (R Z5495 u22 22) u56 56),(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨(R u74 Z2150 74),Z7681,(R u74 Z2150 74),(R u74 Z2150 74)⟩,(R u57 Z2947 57),Z4260⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4616,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u91 Z1424 91),Z6498,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2429 u103 103),Z7795,(R Z2429 u103 103),(R Z2429 u103 103)⟩,Z3206⟩,⟨⟨(R Z668 u69 69),(R (R Z4962 u22 22) u56 56),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u27 Z1572 27),(R Z6627 u104 104),(R u27 Z1572 27),(R u27 Z1572 27)⟩,Z2641,Z3460⟩,⟨⟨Z936,Z5364,Z936,Z936⟩,⟨Z1847,(R Z7362 u104 104),Z1847,Z1847⟩,Z2806,(R Z4008 u8 8)⟩,⟨⟨Z1229,(R Z5768 u36 36),Z1229,Z1229⟩,⟨Z2222,Z7701,Z2222,Z2222⟩,(R u121 Z2982 121),(R Z4316 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4428,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1252,(R Z5863 u56 56),Z1252,Z1252⟩,⟨(R u101 Z2311 101),Z7737,(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3105⟩,⟨⟨(R u74 Z498 74),(R Z4696 u56 56),(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1501,Z6548,Z1501,Z1501⟩,⟨(R (R Z2482 u104 104) u108 108),Z7839,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,Z3264⟩,⟨⟨(R u80 (R u71 Z755 71) 80),Z5077,(R u80 (R u71 Z755 71) 80),(R u80 (R u71 Z755 71) 80)⟩,⟨(R u80 Z1640 80),Z6820,(R u80 Z1640 80),(R u80 Z1640 80)⟩,Z2681,Z3596⟩,⟨⟨Z1025,(R Z5404 u56 56),Z1025,Z1025⟩,⟨(R u101 Z1901 101),Z7643,(R u101 Z1901 101),(R u101 Z1901 101)⟩,Z2892,(R Z4108 u56 56)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4504,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u27 Z1369 27),Z6025,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨Z2365,Z7760,Z2365,Z2365⟩,Z3166⟩,⟨⟨(R u91 Z548 91),(R (R Z4801 u8 8) u22 22),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1529,Z6584,Z1529,Z1529⟩,Z2568,Z3295⟩,⟨⟨(R u80 Z811 80),(R Z5144 u56 56),(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6850,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,(R u37 Z2712 37),Z3835⟩,⟨⟨(R u85 (R Z1093 u69 69) 85),(R (R Z5472 u22 22) u36 36),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R (R (R (R Z2036 u8 8) u36 36) u56 56) u168 168),(R Z7663 u104 104),(R (R (R (R Z2036 u8 8) u36 36) u56 56) u168 168),(R (R (R (R Z2036 u8 8) u36 36) u56 56) u168 168)⟩,(R u121 Z2933 121),Z4180⟩⟩,⟨⟨⟨(R (R (R Z165 u2 2) u36 36) u132 132),(R Z4568 u36 36),(R (R (R Z165 u2 2) u36 36) u132 132),(R (R (R Z165 u2 2) u36 36) u132 132)⟩,⟨Z1394,Z6456,Z1394,Z1394⟩,⟨Z2395,Z7783,Z2395,Z2395⟩,Z3194⟩,⟨⟨Z618,(R Z4906 u22 22),Z618,Z618⟩,⟨Z1548,(R Z6614 u104 104),Z1548,Z1548⟩,Z2604,Z3311⟩,⟨⟨(R u80 Z827 80),Z5340,(R u80 Z827 80),(R u80 Z827 80)⟩,⟨Z1765,Z6874,Z1765,Z1765⟩,Z2784,Z3881⟩,⟨⟨(R u85 (R u71 Z1188 71) 85),(R (R Z5504 u22 22) u56 56),(R u85 (R u71 Z1188 71) 85),(R u85 (R u71 Z1188 71) 85)⟩,⟨(R u74 Z2162 74),Z7686,(R u74 Z2162 74),(R u74 Z2162 74)⟩,(R u57 Z2952 57),(R Z4276 u36 36)⟩⟩,⟨⟨⟨(R (R u71 (R Z349 u69 69) 71) u103 103),(R Z4636 u56 56),(R (R u71 (R Z349 u69 69) 71) u103 103),(R (R u71 (R Z349 u69 69) 71) u103 103)⟩,⟨(R u91 Z1428 91),(R Z6504 u104 104),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R Z2434 u103 103),(R Z7806 u104 104),(R Z2434 u103 103),(R Z2434 u103 103)⟩,Z3210⟩,⟨⟨(R u6 Z680 6),(R (R Z5017 u36 36) u56 56),(R u6 Z680 6),(R u6 Z680 6)⟩,⟨(R u91 Z1586 91),Z6655,(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2646,Z3540⟩,⟨⟨(R u91 Z971 91),Z5372,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R Z1865 u104 104) u108 108),(R Z7372 u104 104),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,(R (R Z2830 u56 56) u183 183),(R Z4024 u8 8)⟩,⟨⟨Z1234,(R (R Z5785 u36 36) u56 56),Z1234,Z1234⟩,⟨(R u44 Z2229 44),(R Z7706 u104 104),(R u44 Z2229 44),(R u44 Z2229 44)⟩,(R u57 (R u27 Z3014 27) 57),(R Z4344 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4452,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5968,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u101 Z2320 101),(R Z7742 u104 104),(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u121 Z3132 121)⟩,⟨⟨(R u74 Z504 74),(R Z4712 u56 56),(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1507,Z6552,Z1507,Z1507⟩,⟨(R u121 Z2523 121),Z7844,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3270⟩,⟨⟨(R u71 Z761 71),(R Z5084 u56 56),(R u71 Z761 71),(R u71 Z761 71)⟩,⟨(R u80 Z1646 80),Z6829,(R u80 Z1646 80),(R u80 Z1646 80)⟩,Z2686,Z3619⟩,⟨⟨(R Z1036 u82 82),Z5417,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R u101 Z1939 101),Z7648,(R u101 Z1939 101),(R u101 Z1939 101)⟩,Z2900,(R Z4131 u22 22)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4520,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u91 Z1380 91),Z6258,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2372,Z7764,Z2372,Z2372⟩,Z3174⟩,⟨⟨(R u91 Z558 91),(R (R Z4861 u8 8) u36 36),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1533,Z6595,Z1533,Z1533⟩,Z2579,Z3299⟩,⟨⟨(R u80 Z815 80),(R Z5189 u56 56),(R u80 Z815 80),(R u80 Z815 80)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6855,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R u101 (R u85 Z2736 85) 101),Z3859⟩,⟨⟨(R u85 Z1130 85),(R (R Z5477 u22 22) u56 56),(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u121 Z2102 121),Z7673,(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u121 Z2939 121),Z4212⟩⟩,⟨⟨⟨Z187,(R Z4584 u36 36),Z187,Z187⟩,⟨(R u27 Z1399 27),(R Z6464 u104 104),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2406 u175 175),Z7787,(R Z2406 u175 175),(R Z2406 u175 175)⟩,Z3198⟩,⟨⟨(R (R Z640 u5 5) u141 141),Z4943,(R (R Z640 u5 5) u141 141),(R (R Z640 u5 5) u141 141)⟩,⟨(R u27 Z1554 27),(R Z6619 u104 104),(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z2620,Z3315⟩,⟨⟨(R u18 (R u1 Z833 1) 18),Z5350,(R u18 (R u1 Z833 1) 18),(R u18 (R u1 Z833 1) 18)⟩,⟨(R Z1791 u163 163),Z6879,(R Z1791 u163 163),(R Z1791 u163 163)⟩,Z2795,(R Z3980 u8 8)⟩,⟨⟨(R u71 Z1194 71),(R (R Z5713 u36 36) u56 56),(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨(R u44 Z2175 44),Z7692,(R u44 Z2175 44),(R u44 Z2175 44)⟩,(R u121 Z2974 121),Z4288⟩⟩,⟨⟨⟨(R u71 Z385 71),Z4652,(R u71 Z385 71),(R u71 Z385 71)⟩,⟨Z1447,Z6513,Z1447,Z1447⟩,⟨Z2438,(R Z7810 u104 104),Z2438,Z2438⟩,Z3234⟩,⟨⟨(R u80 Z700 80),Z5026,(R u80 Z700 80),(R u80 Z700 80)⟩,⟨(R u91 Z1596 91),Z6678,(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2656,Z3568⟩,⟨⟨(R u91 Z982 91),(R Z5376 u36 36),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R (R Z1869 u104 104) u108 108),(R Z7376 u104 104),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,Z2841,(R (R Z4036 u8 8) u56 56)⟩,⟨⟨Z1239,Z5799,Z1239,Z1239⟩,⟨(R u44 Z2236 44),(R Z7710 u104 104),(R u44 Z2236 44),(R u44 Z2236 44)⟩,(R u121 (R u91 Z3040 91) 121),(R (R Z4356 u22 22) u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4468,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5997 u104 104),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2333,(R Z7746 u104 104),Z2333,Z2333⟩,(R u121 Z3142 121)⟩,⟨⟨(R u74 Z509 74),Z4724,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨Z1516,Z6560,Z1516,Z1516⟩,⟨Z2542,Z7852,Z2542,Z2542⟩,Z3277⟩,⟨⟨(R u71 Z770 71),(R Z5089 u22 22),(R u71 Z770 71),(R u71 Z770 71)⟩,⟨Z1650,Z6839,Z1650,Z1650⟩,Z2690,Z3780⟩,⟨⟨(R Z1041 u82 82),(R Z5441 u22 22),(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨(R u37 Z1961 37),(R Z7652 u104 104),(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R Z2909 u104 104),(R Z4152 u36 36)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4536,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u91 Z1384 91),Z6269,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2378,Z7768,Z2378,Z2378⟩,Z3180⟩,⟨⟨(R u44 Z585 44),(R Z4876 u8 8),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1539,(R Z6606 u104 104),Z1539,Z1539⟩,(R Z2589 u82 82),Z3303⟩,⟨⟨(R u80 Z819 80),(R Z5314 u22 22),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨Z1749,(R Z6860 u104 104),Z1749,Z1749⟩,(R u101 (R u85 Z2745 85) 101),Z3864⟩,⟨⟨(R (R Z1174 u7 7) u21 21),(R Z5485 u22 22),(R (R Z1174 u7 7) u21 21),(R (R Z1174 u7 7) u21 21)⟩,⟨(R u44 Z2118 44),Z7677,(R u44 Z2118 44),(R u44 Z2118 44)⟩,(R u121 Z2943 121),Z4244⟩⟩,⟨⟨⟨Z191,Z4600,Z191,Z191⟩,⟨(R u27 Z1404 27),Z6480,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2418,Z7791,Z2418,Z2418⟩,Z3202⟩,⟨⟨Z654,(R Z4957 u22 22),Z654,Z654⟩,⟨(R u27 Z1564 27),(R Z6623 u104 104),(R u27 Z1564 27),(R u27 Z1564 27)⟩,Z2627,Z3341⟩,⟨⟨(R (R (R u18 (R Z904 u2 2) 18) u22 22) u146 146),Z5360,(R (R (R u18 (R Z904 u2 2) 18) u22 22) u146 146),(R (R (R u18 (R Z904 u2 2) 18) u22 22) u146 146)⟩,⟨(R Z1813 u103 103),Z7351,(R Z1813 u103 103),(R Z1813 u103 103)⟩,Z2802,(R (R Z3992 u8 8) u22 22)⟩,⟨⟨(R (R (R Z1223 u22 22) u56 56) u152 152),(R (R Z5757 u36 36) u56 56),(R (R (R Z1223 u22 22) u56 56) u152 152),(R (R (R Z1223 u22 22) u56 56) u152 152)⟩,⟨(R Z2217 u108 108),Z7696,(R Z2217 u108 108),(R Z2217 u108 108)⟩,(R u121 Z2978 121),Z4304⟩⟩,⟨⟨⟨(R u74 (R u65 Z437 65) 74),Z4664,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1476,Z6526,Z1476,Z1476⟩,⟨(R u44 Z2446 44),(R Z7814 u104 104),(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3246⟩,⟨⟨(R u80 (R u74 Z710 74) 80),Z5037,(R u80 (R u74 Z710 74) 80),(R u80 (R u74 Z710 74) 80)⟩,⟨Z1608,Z6769,Z1608,Z1608⟩,(R (R (R Z2673 u36 36) u56 56) u180 180),Z3574⟩,⟨⟨(R u18 Z1000 18),(R Z5386 u56 56),(R u18 Z1000 18),(R u18 Z1000 18)⟩,⟨(R u37 Z1880 37),Z7390,(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R Z2855 u103 103),Z4052⟩,⟨⟨Z1243,Z5820,Z1243,Z1243⟩,⟨Z2276,Z7723,Z2276,Z2276⟩,Z3074,Z4380⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25050 ok25050)

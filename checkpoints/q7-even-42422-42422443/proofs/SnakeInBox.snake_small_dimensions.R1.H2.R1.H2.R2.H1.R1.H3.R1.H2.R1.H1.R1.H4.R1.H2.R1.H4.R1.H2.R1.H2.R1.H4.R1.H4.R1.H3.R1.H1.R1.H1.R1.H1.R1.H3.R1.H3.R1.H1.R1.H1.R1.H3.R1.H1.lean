import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s29098 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162443) (lf 57349) (lf 57349)) (node (lf 3154452519) (lf 1144040762276560998) (lf 3154452519) (lf 3154452519)) (node (lf 106115557171361) (lf 8486529186987256873000) (lf 106115557171361) (lf 106115557171361)) (node (lf 139104127590605) (lf 8191147092427720228900) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1171595) (lf 3359103) (lf 1171595) (lf 1171595)) (node (lf 130304007577741) (lf 125355869110316) (lf 130304007577741) (lf 130304007577741)) (node (lf 15034097868) (lf 138551887888496) (lf 15034097868) (lf 15034097868)) (node (lf 8389566565) (lf 129757271130206) (lf 8389566565) (lf 8389566565))) (node (node (lf 3825410057) (lf 878307490923020316) (lf 3825410057) (lf 3825410057)) (node (lf 12685058213) (lf 136354877866086) (lf 12685058213) (lf 12685058213)) (node (lf 140202833862815) (lf 9445426597056309575692) (lf 140202833862815) (lf 140202833862815)) (lf 1153060609606910140)) (node (node (lf 122606218076303) (lf 109964250480692) (lf 122606218076303) (lf 122606218076303)) (node (lf 95509714830349899516968988) (lf 9371783744745506291740) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 7047274595) (lf 6936696432321592819738) (lf 7047274595) (lf 7047274595)) (lf 3211529))) (node (node (node (lf 1597579) (lf 3162463) (lf 1597579) (lf 1597579)) (node (lf 57727649128485) (lf 136349643374616) (lf 57727649128485) (lf 57727649128485)) (node (lf 179227241136206) (lf 9298023798844391161900) (lf 179227241136206) (lf 179227241136206)) (node (lf 140203773485231) (lf 129754184122416) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 9961593105864873598986) (lf 13087604776) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 91277957943850287122137102) (lf 126455917625396) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 122060220809366) (lf 1135030259722092640) (lf 122060220809366) (lf 122060220809366)) (node (lf 9298276040562678857908) (lf 8781713156148537688168) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 120407194837147) (lf 1144000076588236828) (lf 120407194837147) (lf 120407194837147)) (node (lf 4362543157) (lf 8265006119719660945432) (lf 4362543157) (lf 4362543157)) (node (lf 53332689952801) (lf 114358605185036) (lf 53332689952801) (lf 53332689952801)) (lf 1153061709118554334)) (node (node (lf 35736342732825) (lf 1008913531800387648) (lf 35736342732825) (lf 35736342732825)) (node (lf 103915996946589) (lf 9298122869240100470812) (lf 103915996946589) (lf 103915996946589)) (node (lf 57731273498665) (lf 130852219371546) (lf 57731273498665) (lf 57731273498665)) (lf 3195163))) (node (node (node (lf 1006706695) (lf 3391851) (lf 1006706695) (lf 1006706695)) (node (lf 101716705222821) (lf 138548935098396) (lf 101716705222821) (lf 101716705222821)) (node (lf 1925325) (lf 9297996778346138517550) (lf 1925325) (lf 1925325)) (node (lf 62129856716849) (lf 129756331606096) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10537345157) (lf 15033171979) (lf 10537345157) (lf 10537345157)) (node (lf 26941189365801) (lf 123158187999296) (lf 26941189365801) (lf 26941189365801)) (node (lf 1007707) (lf 76974940848136) (lf 1007707) (lf 1007707)) (lf 8389615675)) (node (node (lf 4093911069) (lf 92368305782824) (lf 4093911069) (lf 4093911069)) (node (lf 12416524441) (lf 6862945485923151052828) (lf 12416524441) (lf 12416524441)) (node (lf 123709957996704) (lf 130851279847436) (lf 123709957996704) (lf 123709957996704)) (lf 70926889590897)) (node (node (lf 123708011454617) (lf 1008922877850550356) (lf 123708011454617) (lf 123708011454617)) (node (lf 4228341791) (lf 9298275991627431346204) (lf 4228341791) (lf 4228341791)) (node (lf 136904835899593) (lf 8781713113267584204826) (lf 136904835899593) (lf 136904835899593)) (lf 3457327))) (node (node (node (lf 1188972293469052932) (lf 3391859) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 1417261) (lf 102265856147496) (lf 1417261) (lf 1417261)) (node (lf 778319) (lf 8265105220901695832128) (lf 778319) (lf 778319)) (node (lf 1007733) (lf 129754184122416) (lf 1007733) (lf 1007733))) (node (node (lf 5838675991) (lf 878288798956634136) (lf 5838675991) (lf 5838675991)) (node (lf 106114751783085) (lf 14227996756) (lf 106114751783085) (lf 106114751783085)) (node (lf 1567320846489042972) (lf 129751499767816) (lf 1567320846489042972) (lf 1567320846489042972)) (lf 8658067565)) (node (node (lf 18144022421519) (lf 107213927350316) (lf 18144022421519) (lf 18144022421519)) (node (lf 35738222026805) (lf 9150359765465805717532) (lf 35738222026805) (lf 35738222026805)) (node (lf 13134568226422340206628) (lf 96766553096206) (lf 13134568226422340206628) (lf 13134568226422340206628)) (lf 141304358969569)) (node (node (lf 125905424130211) (lf 123154631360608) (lf 125905424130211) (lf 125905424130211)) (node (lf 1581121) (lf 9297996775047603634216) (lf 1581121) (lf 1581121)) (node (lf 16846282987) (lf 114359947362336) (lf 16846282987) (lf 16846282987)) (lf 3391803)))) (node (node (node (node (lf 155655) (lf 3342667) (lf 155655) (lf 155655)) (node (lf 11745435815) (lf 139647305891952) (lf 11745435815) (lf 11745435815)) (node (lf 106115288670369) (lf 9150620980841263448104) (lf 106115288670369) (lf 106115288670369)) (node (lf 1067481769849749676) (lf 8781496945983028166692) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1206988890263601156) (lf 3473791) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 130304812884109) (lf 139649520484396) (lf 130304812884109) (lf 130304812884109)) (node (lf 14698586323) (lf 1035944470044786772) (lf 14698586323) (lf 14698586323)) (node (lf 7852564533) (lf 130857453863016) (lf 7852564533) (lf 7852564533))) (node (node (lf 10805780617) (lf 954870333855924252) (lf 10805780617) (lf 10805780617)) (node (lf 1098981675520925860) (lf 17046683760) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 1008928926708973726) (lf 87970325725196) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 70927023726687)) (node (node (lf 8191075032088930599054) (lf 1116999922052169780) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 139101174472891) (lf 954873082634993692) (lf 139101174472891) (lf 139101174472891)) (node (lf 13208364209916567371814) (lf 90170288537626) (lf 13208364209916567371814) (lf 13208364209916567371814)) (lf 3195149))) (node (node (node (lf 7158066364012550996100) (lf 3318163) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57727649128457) (lf 94568469331996) (lf 57727649128457) (lf 57727649128457)) (node (lf 128107132035209) (lf 7896161321232462676012) (lf 128107132035209) (lf 128107132035209)) (node (lf 139654017663150) (lf 114361826410556) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 95667109314694) (lf 12080734260) (lf 95667109314694) (lf 95667109314694)) (node (lf 105015240155279) (lf 139650057355316) (lf 105015240155279) (lf 105015240155279)) (node (lf 8120885333) (lf 9150621013826612281444) (lf 8120885333) (lf 8120885333)) (lf 13872528070710125199416)) (node (node (lf 8043618172539944263818) (lf 1134993976845107230) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 4362543129) (lf 9150539907251877609496) (lf 4362543129) (lf 4362543129)) (node (lf 794657) (lf 130851279847436) (lf 794657) (lf 794657)) (lf 1148555359906676926)) (node (node (lf 10625756950164884652056) (lf 1116998270033264704) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 7084401006900703232156) (lf 9371954881531346681884) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 66528037642341) (lf 8191147086930162090010) (lf 66528037642341) (lf 66528037642341)) (lf 3178785))) (node (node (node (lf 319495) (lf 3260781) (lf 319495) (lf 319495)) (node (lf 128105521160357) (lf 95668115193886) (lf 128105521160357) (lf 128105521160357)) (node (lf 1925339) (lf 9298276001523035996206) (lf 1925339) (lf 1925339)) (node (lf 70926084186193) (lf 130856782774366) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 14295441541) (lf 15302418532) (lf 14295441541) (lf 14295441541)) (node (lf 62125695688745) (lf 136352327729216) (lf 62125695688745) (lf 62125695688745)) (node (lf 16846151899) (lf 84671522357256) (lf 16846151899) (lf 16846151899)) (lf 17114833147)) (node (node (lf 103914654638235) (lf 1135014319756378152) (lf 103914654638235) (lf 103914654638235)) (node (lf 1531963) (lf 756690506821730332) (lf 1531963) (lf 1531963)) (node (lf 6913040483) (lf 8781695091172493295628) (lf 6913040483) (lf 6913040483)) (lf 70926889525313)) (node (node (lf 1008911880453062808) (lf 1135023663659057236) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 8523341855) (lf 7895981169550786134046) (lf 8523341855) (lf 8523341855)) (node (lf 1117020816129425608) (lf 1310752) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3309873))) (node (node (node (lf 110511187370117) (lf 3424633) (lf 110511187370117) (lf 110511187370117)) (node (lf 33538393350157) (lf 126455112319016) (lf 33538393350157) (lf 33538393350157)) (node (lf 6375989263) (lf 1116998268758130752) (lf 6375989263) (lf 6375989263)) (node (lf 2056437) (lf 8707863098672456384560) (lf 2056437) (lf 2056437))) (node (node (lf 10268893319) (lf 1035935126880305176) (lf 10268893319) (lf 10268893319)) (node (lf 864788446912544936) (lf 14362214486) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 69825498701911) (lf 9445777875628221857800) (lf 69825498701911) (lf 69825498701911)) (lf 8389500989)) (node (node (lf 86441664369572614550798358) (lf 1144021519279570988) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 68723570860085) (lf 900815593455075356) (lf 68723570860085) (lf 68723570860085)) (node (lf 130307497681061) (lf 96766553096206) (lf 130307497681061) (lf 130307497681061)) (lf 141304224751809)) (node (node (lf 125905692598437) (lf 1135030260728823904) (lf 125905692598437) (lf 125905692598437)) (node (lf 35737953509409) (lf 109962437984296) (lf 35737953509409) (lf 35737953509409)) (node (lf 68727060930667) (lf 130852622024736) (lf 68727060930667) (lf 68727060930667)) (lf 3350935)))) (node (node (node (node (lf 1335429) (lf 3293521) (lf 1335429) (lf 1335429)) (node (lf 15503515811) (lf 1144050657881211000) (lf 15503515811) (lf 15503515811)) (node (lf 7121298999747529801888) (lf 1134999473396514856) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 69826572574823) (lf 130852890460196) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 918820095354028164) (lf 3309953) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 1062952877965025420) (lf 13423198254) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 8043744303020015894674) (lf 1144030862041284692) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16712114389) (lf 140753461313646) (lf 16712114389) (lf 16712114389))) (node (node (lf 828750302635278472) (lf 1008913529384468508) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1564857) (lf 7822176175558769311768) (lf 1564857) (lf 1564857)) (node (lf 1843297) (lf 90169349013516) (lf 1843297) (lf 1843297)) (lf 141304358985967)) (node (node (lf 8191210140077751713934) (lf 109964250529850) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 139100906021037) (lf 109961632677916) (lf 139100906021037) (lf 139100906021037)) (node (lf 130857454854370) (lf 8781388854094412939290) (lf 130857454854370) (lf 130857454854370)) (lf 3326221))) (node (node (node (lf 2483134469) (lf 3391845) (lf 2483134469) (lf 2483134469)) (node (lf 89464347826477860678582280) (lf 13423050780) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 15570903176) (lf 9371900847131911159852) (lf 15570903176) (lf 15570903176)) (node (lf 70926084202605) (lf 130854501072956) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 1269907) (lf 12886040640) (lf 1269907) (lf 1269907)) (node (lf 131404458745999) (lf 126456320278586) (lf 131404458745999) (lf 131404458745999)) (node (lf 8120885273) (lf 1117019159479058534) (lf 8120885273) (lf 8120885273)) (lf 140754200461544)) (node (node (lf 18143888236557) (lf 878300894658461736) (lf 18143888236557) (lf 18143888236557)) (node (lf 8120639513) (lf 9150593950447406153752) (lf 8120639513) (lf 8120639513)) (node (lf 6510223393) (lf 8707655913298387664908) (lf 6510223393) (lf 6510223393)) (lf 70927023841377)) (node (node (lf 88521357631641) (lf 1144021520621748288) (lf 88521357631641) (lf 88521357631641)) (node (lf 9298010295745849426076) (lf 9298185919634883772444) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 13282196226605860044900) (lf 8560136011600552755226) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3326241))) (node (node (node (lf 10134610055) (lf 3285391) (lf 10134610055) (lf 10134610055)) (node (lf 128104984289417) (lf 123155906297886) (lf 128104984289417) (lf 128104984289417)) (node (lf 15906513101) (lf 954865383100809274) (lf 15906513101) (lf 15906513101)) (node (lf 70926084153393) (lf 130857722298476) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 810733705035399300) (lf 1597552) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 62126769446957) (lf 15302459492) (lf 62126769446957) (lf 62126769446957)) (node (lf 1126021967331868826) (lf 96766150443016) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 17114816747)) (node (node (lf 10805813389) (lf 837764098019508268) (lf 10805813389) (lf 10805813389)) (node (lf 105016045559963) (lf 6420241642551826022428) (lf 105016045559963) (lf 105016045559963)) (node (lf 15369789603) (lf 6493947546356924235790) (lf 15369789603) (lf 15369789603)) (lf 70926620958785)) (node (node (lf 124255955353763) (lf 1035945575126450262) (lf 124255955353763) (lf 124255955353763)) (node (lf 17114341567) (lf 9298113863140357341214) (lf 17114341567) (lf 17114341567)) (node (lf 1117020815994978472) (lf 140748226822176) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3424565))) (node (node (node (lf 900812293645844612) (lf 3187075) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 59927477723173) (lf 139649252048936) (lf 59927477723173) (lf 59927477723173)) (node (lf 184724396580942) (lf 117661166862422) (lf 184724396580942) (lf 184724396580942)) (node (lf 2056403) (lf 127555966140476) (lf 2056403) (lf 2056403))) (node (node (lf 10671546503) (lf 878288799225069596) (lf 10671546503) (lf 10671546503)) (node (lf 105564995944616) (lf 136354475212896) (lf 105564995944616) (lf 105564995944616)) (node (lf 105785658228184424664186958) (lf 78074720927756) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 139105067180221)) (node (node (lf 88521357582479) (lf 1035935128356700206) (lf 88521357582479) (lf 88521357582479)) (node (lf 35738221977645) (lf 9297942725255005323292) (lf 35738221977645) (lf 35738221977645)) (node (lf 134706081079461) (lf 122055320911886) (lf 134706081079461) (lf 134706081079461)) (lf 1157564759124410560)) (node (node (lf 125906229436549) (lf 1035953271707844708) (lf 125906229436549) (lf 125906229436549)) (node (lf 96718788228421268019740704) (lf 8486457129393218813992) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 68727060930605) (lf 1343524) (lf 68727060930605) (lf 68727060930605)) (lf 3522881)))) (node (node (node (node (lf 1335431) (lf 3195229) (lf 1335431) (lf 1335431)) (node (lf 8486285992611741450374) (lf 98966247473176) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 9445602264933327044768) (lf 9297969755648862617644) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 69826438291503) (lf 8781713118765142343716) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1171471) (lf 13087506460) (lf 1171471) (lf 1171471)) (node (lf 61026184060943) (lf 102266661453876) (lf 61026184060943) (lf 61026184060943)) (node (lf 712787) (lf 9150593984532266614870) (lf 712787) (lf 712787)) (node (lf 16980549813) (lf 9445777915210640457808) (lf 16980549813) (lf 16980549813))) (node (node (lf 85232590957989897477251082) (lf 1116978478823964700) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1564823) (lf 8264916047727113371672) (lf 1564823) (lf 1564823)) (node (lf 6510338081) (lf 8707601870102859120652) (lf 6510338081) (lf 6510338081)) (lf 141304358887615)) (node (node (lf 53328528793629) (lf 1144021520219095098) (lf 53328528793629) (lf 53328528793629)) (node (lf 139101174472885) (lf 9150539909450900865052) (lf 139101174472885) (lf 139101174472885)) (node (lf 130857387704486) (lf 1261594) (lf 130857387704486) (lf 130857387704486)) (lf 3260687))) (node (node (node (lf 1155205) (lf 3408231) (lf 1155205) (lf 1155205)) (node (lf 128104447402149) (lf 125354795368476) (lf 128104447402149) (lf 128104447402149)) (node (lf 876635) (lf 9150593961442522431532) (lf 876635) (lf 876635)) (node (lf 62129856913489) (lf 1900648) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12147957907) (lf 14228217940) (lf 12147957907) (lf 12147957907)) (node (lf 1071961176731410574) (lf 139650460008506) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 8120967193) (lf 1135043453861691504) (lf 8120967193) (lf 8120967193)) (lf 140754200363192)) (node (node (lf 1946378253) (lf 963877533915988008) (lf 1946378253) (lf 1946378253)) (node (lf 16711622837) (lf 8412426952121298173980) (lf 16711622837) (lf 16711622837)) (node (lf 123710025113761) (lf 8781496932788888633356) (lf 123710025113761) (lf 123710025113761)) (lf 70927023808577)) (node (node (lf 123708011454623) (lf 138551888470140) (lf 123708011454623) (lf 123708011454623)) (node (lf 4362592303) (lf 9298194926834138529820) (lf 4362592303) (lf 4362592303)) (node (lf 128108608659625) (lf 129752707727386) (lf 128108608659625) (lf 128108608659625)) (lf 3457321))) (node (node (node (lf 9740061028098481635332) (lf 3457393) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 8560081976655523119240) (lf 139648580960286) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 663631) (lf 9298194943326812946490) (lf 663631) (lf 663631)) (node (lf 111225898279995991999184944) (lf 8707709976285125509168) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 954862087519223940) (lf 16913031292) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 11216124835161333678124) (lf 16913072252) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 8389402653) (lf 96766150443016) (lf 8389402653) (lf 8389402653)) (lf 16846119099)) (node (node (lf 846764701413228684) (lf 1008913530458210348) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1126004373065261210) (lf 8264916049926136627228) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 1876069) (lf 6936696425724523053070) (lf 1876069) (lf 1876069)) (lf 116061638501487749844697152)) (node (node (lf 55528894308389) (lf 1117010368419266646) (lf 55528894308389) (lf 55528894308389)) (node (lf 12819226783) (lf 7822194198753371848744) (lf 12819226783) (lf 12819226783)) (node (lf 16040960235) (lf 8707655924293503942688) (lf 16040960235) (lf 16040960235)) (lf 3408183))) (node (node (node (lf 106507) (lf 3416479) (lf 106507) (lf 106507)) (node (lf 97318390243469) (lf 13423181868) (lf 97318390243469) (lf 97318390243469)) (node (lf 123709085556937) (lf 1117018065336205412) (lf 123709085556937) (lf 123709085556937)) (node (lf 8389599349) (lf 8781695117560772362300) (lf 8389599349) (lf 8389599349))) (node (node (lf 1253401) (lf 878296495806578716) (lf 1253401) (lf 1253401)) (node (lf 1387172460663054372) (lf 15301738596) (lf 1387172460663054372) (lf 1387172460663054372)) (node (lf 140202833862875) (lf 84671790792716) (lf 140202833862875) (lf 140202833862875)) (lf 139104664527037)) (node (node (lf 122608365609119) (lf 1135014320159031342) (lf 122608365609119) (lf 122608365609119)) (node (lf 68723570810925) (lf 8412553052910864777244) (lf 68723570810925) (lf 68723570810925)) (node (lf 1099005867797004452) (lf 140747018862606) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3318163)) (node (node (lf 8412526037914533249156) (lf 1144039662764933220) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 106115691323553) (lf 9371900844932887904296) (lf 106115691323553) (lf 106115691323553)) (node (lf 13429788193594314407980) (lf 129753378816036) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3227975))))) (node (node (node (node (node (lf 90117) (lf 3195211) (lf 90117) (lf 90117)) (node (lf 6912548903) (lf 136348770959472) (lf 6912548903) (lf 6912548903)) (node (lf 106115557105825) (lf 1026913081534218280) (lf 106115557105825) (lf 106115557105825)) (node (lf 139104127590573) (lf 8707655926492527198244) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1269899) (lf 3383707) (lf 1269899) (lf 1269899)) (node (lf 103915460010125) (lf 11543642156) (lf 103915460010125) (lf 103915460010125)) (node (lf 15034097864) (lf 8265105231896812109908) (lf 15034097864) (lf 15034097864)) (node (lf 8389566549) (lf 130856782774366) (lf 8389566549) (lf 8389566549))) (node (node (lf 10805780631) (lf 109961632899100) (lf 10805780631) (lf 10805780631)) (node (lf 134702859460773) (lf 138553901154406) (lf 134702859460773) (lf 134702859460773)) (node (lf 140202699612319) (lf 87970325725196) (lf 140202699612319) (lf 140202699612319)) (lf 1139548161054703804)) (node (node (lf 122606218043535) (lf 1026927929504596020) (lf 122606218043535) (lf 122606218043535)) (node (lf 106115557187765) (lf 9150449837458353291292) (lf 106115557187765) (lf 106115557187765)) (node (lf 7449944167) (lf 87971265249306) (lf 7449944167) (lf 7449944167)) (lf 3227913))) (node (node (node (lf 1335443) (lf 3211615) (lf 1335443) (lf 1335443)) (node (lf 31338833158153) (lf 138548666662936) (lf 31338833158153) (lf 31338833158153)) (node (lf 179226167328774) (lf 1026930677746794540) (lf 179226167328774) (lf 179226167328774)) (node (lf 140203773452463) (lf 130853695766576) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 96217938911367) (lf 11543863340) (lf 96217938911367) (lf 96217938911367)) (node (lf 11142328850567594819598) (lf 12080513076) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14430126230) (lf 1144037459111051360) (lf 14430126230) (lf 14430126230)) (node (lf 2039929) (lf 9445804950002544263272) (lf 2039929) (lf 2039929))) (node (node (lf 120409073901723) (lf 963877533244899358) (lf 120409073901723) (lf 120409073901723)) (node (lf 3825639465) (lf 109961364242456) (lf 3825639465) (lf 3825639465)) (node (lf 70925010329633) (lf 122055186694156) (lf 70925010329633) (lf 70925010329633)) (lf 1153061709118554302)) (node (node (lf 53328528777241) (lf 1026927930309902400) (lf 53328528777241) (lf 53328528777241)) (node (lf 139100905971885) (lf 9371909845535072895004) (lf 139100905971885) (lf 139100905971885)) (node (lf 66528037642343) (lf 140747824168986) (lf 66528037642343) (lf 66528037642343)) (lf 3277083))) (node (node (node (lf 73735) (lf 3539307) (lf 73735) (lf 73735)) (node (lf 97318121808009) (lf 139648446742556) (lf 97318121808009) (lf 97318121808009)) (node (lf 1679499) (lf 864786793483468846) (lf 1679499) (lf 1679499)) (node (lf 70926084186217) (lf 130855843250256) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 12147990681) (lf 15033524320) (lf 12147990681) (lf 12147990681)) (node (lf 35737416622125) (lf 125357211287616) (lf 35737416622125) (lf 35737416622125)) (node (lf 745499) (lf 78074452492296) (lf 745499) (lf 745499)) (lf 8523833451)) (node (node (lf 4093878285) (lf 107213658914856) (lf 4093878285) (lf 4093878285)) (node (lf 16711622825) (lf 900812294920142876) (lf 16711622825) (lf 16711622825)) (node (lf 140752589668512) (lf 140746884644876) (lf 140752589668512) (lf 140752589668512)) (lf 70926889590881)) (node (node (lf 864779649745649816) (lf 116561319690324) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 8523341883) (lf 9372062967922403770396) (lf 8523341883) (lf 8523341883)) (node (lf 136904835899561) (lf 90170691190816) (lf 136904835899561) (lf 136904835899561)) (lf 3506479))) (node (node (node (lf 92919001325703) (lf 3252619) (lf 92919001325703) (lf 92919001325703)) (node (lf 33538393350181) (lf 105564391079976) (lf 33538393350181) (lf 33538393350181)) (node (lf 909391) (lf 1008911877164236864) (lf 909391) (lf 909391)) (node (lf 958563) (lf 130853695766576) (lf 958563) (lf 958563))) (node (node (lf 5838725143) (lf 878307490654584856) (lf 5838725143) (lf 5838725143)) (node (lf 106114751783081) (lf 138552693194836) (lf 106114751783081) (lf 106114751783081)) (node (lf 1567320846086340636) (lf 130851011411976) (lf 1567320846086340636) (lf 1567320846086340636)) (lf 70926889492541)) (node (node (lf 52229017165839) (lf 1116999921515298860) (lf 52229017165839) (lf 52229017165839)) (node (lf 35738222026797) (lf 9297933718055750565916) (lf 35738222026797) (lf 35738222026797)) (node (lf 13134604257418583777316) (lf 1163278) (lf 13134604257418583777316) (lf 13134604257418583777316)) (lf 141304358969537)) (node (node (lf 99517413499043) (lf 123158389456992) (lf 99517413499043) (lf 99517413499043)) (node (lf 35738221944865) (lf 8412580081105698816040) (lf 35738221944865) (lf 35738221944865)) (node (lf 1126030764565946594) (lf 122056528871456) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 3440955)))) (node (node (node (node (lf 1106053) (lf 3178833) (lf 1106053) (lf 1106053)) (node (lf 11342766215) (lf 139651063988336) (lf 11342766215) (lf 11342766215)) (node (lf 141300197695665) (lf 9298194933431208296488) (lf 141300197695665) (lf 141300197695665)) (node (lf 1135037413930401964) (lf 114360215797796) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 1206988891270258698) (lf 3539327) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 846773498580074636) (lf 98967723868206) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14295916691) (lf 9150621005030519259220) (lf 14295916691) (lf 14295916691)) (node (lf 7852433461) (lf 140753058660456) (lf 7852433461) (lf 7852433461))) (node (node (lf 12416458905) (lf 963856091493089308) (lf 12416458905) (lf 12416458905)) (node (lf 466983) (lf 138555109113976) (lf 466983) (lf 466983)) (node (lf 1144037465621479582) (lf 8560009903114404757516) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 14093889002893577404478)) (node (node (lf 8191210140627843104918) (lf 1135014320561684532) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 103916399665325) (lf 1008916278163537948) (lf 103916399665325) (lf 103916399665325)) (node (lf 131407277777123) (lf 6936714446720102334490) (lf 131407277777123) (lf 131407277777123)) (lf 3244301))) (node (node (node (lf 1089541) (lf 3342687) (lf 1089541) (lf 1089541)) (node (lf 89464347826477860678582308) (lf 95667980976156) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 15570960585) (lf 8265096202707324796972) (lf 15570960585) (lf 15570960585)) (node (lf 139654017630382) (lf 122058407919676) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 95668115988618) (lf 13087703092) (lf 95668115988618) (lf 95668115988618)) (node (lf 131404458762415) (lf 105565599039546) (lf 131404458762415) (lf 131404458762415)) (node (lf 5839167513) (lf 9298194966416557129828) (lf 5839167513) (lf 5839167513)) (lf 141303956283625)) (node (node (lf 8043618171440365453450) (lf 774711504212951080) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8120705081) (lf 8265105198911463276568) (lf 8120705081) (lf 8120705081)) (node (lf 8657838161) (lf 140746884644876) (lf 8657838161) (lf 8657838161)) (lf 2105473)) (node (node (lf 10625756967207516225564) (lf 1116999922857476160) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 9298023808194401697964) (lf 8486529180390187106332) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 62129454227497) (lf 8707655920994969059354) (lf 62129454227497) (lf 62129454227497)) (lf 3211553))) (node (node (node (lf 9597689991) (lf 3309933) (lf 9597689991) (lf 9597689991)) (node (lf 128104447385737) (lf 105563719991326) (lf 128104447385737) (lf 128104447385737)) (node (lf 1794187) (lf 9372080992216517935150) (lf 1794187) (lf 1794187)) (node (lf 70926084186161) (lf 140752387571806) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 14295670937) (lf 15436177510) (lf 14295670937) (lf 14295670937)) (node (lf 62126769446959) (lf 138551351017536) (lf 62126769446959) (lf 62126769446959)) (node (lf 14967070875) (lf 8707556831907562078216) (lf 14967070875) (lf 14967070875)) (lf 16980599019)) (node (node (lf 10537361549) (lf 1144021519011135528) (lf 10537361549) (lf 10537361549)) (node (lf 1414197357364871227) (lf 9150341751067296202780) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 7181492323) (lf 9445777877827245113356) (lf 7181492323) (lf 7181492323)) (lf 70926889394241)) (node (node (lf 11208532131) (lf 1135023667417153620) (lf 11208532131) (lf 11208532131)) (node (lf 12953575611) (lf 9297942726354516951070) (lf 12953575611) (lf 12953575611)) (node (lf 1117020816129425576) (lf 114359947362336) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3326257))) (node (node (node (lf 110512261243017) (lf 3449251) (lf 110512261243017) (lf 110512261243017)) (node (lf 59927477755949) (lf 11275206696) (lf 59927477755949) (lf 59927477755949)) (node (lf 7449731087) (lf 1135012667536048192) (lf 7449731087) (lf 7449731087)) (node (lf 2007267) (lf 8781650074967428808752) (lf 2007267) (lf 2007267))) (node (node (lf 14429659287) (lf 107212585173016) (lf 14429659287) (lf 14429659287)) (node (lf 97318457409704) (lf 138552827412566) (lf 97318457409704) (lf 97318457409704)) (node (lf 53332690001951) (lf 8781713103371979554824) (lf 53332690001951) (lf 53332690001951)) (lf 114852675792889672658419772)) (node (node (lf 88521357615247) (lf 878307492130979886) (lf 88521357615247) (lf 88521357615247)) (node (lf 33539064438813) (lf 8412499009715336232988) (lf 33539064438813) (lf 33539064438813)) (node (lf 134706081112293) (lf 8191147080333092323342) (lf 134706081112293) (lf 134706081112293)) (lf 141304224555201)) (node (node (lf 125906229469349) (lf 1135030264486920288) (lf 125906229469349) (lf 125906229469349)) (node (lf 70922862469153) (lf 1117002670025932840) (lf 70922862469153) (lf 70922862469153)) (node (lf 68726792478765) (lf 140748226822176) (lf 68726792478765) (lf 68726792478765)) (lf 3375425)))) (node (node (node (node (lf 1597573) (lf 3342673) (lf 1597573) (lf 1597573)) (node (lf 11745419399) (lf 1144052853146370172) (lf 11745419399) (lf 11745419399)) (node (lf 9445602264933595545776) (lf 9372080988917983051816) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 62129856897071) (lf 140748495257636) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 918828891447050372) (lf 10201686040) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1062952877763625100) (lf 123156980039726) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1744981) (lf 9298276022413756923988) (lf 1744981) (lf 1744981)) (node (lf 16712114357) (lf 8560289163674697580624) (lf 16712114357) (lf 16712114357))) (node (node (lf 1269787) (lf 1026927927893983260) (lf 1269787) (lf 1269787)) (node (lf 1515687) (lf 7895963151853741735960) (lf 1515687) (lf 1515687)) (node (lf 794719) (lf 6493992581253686394892) (lf 794719) (lf 794719)) (lf 141304358985951)) (node (node (lf 1318945) (lf 107214866874426) (lf 1318945) (lf 1318945)) (node (lf 139100906021021) (lf 1135017067730141212) (lf 139100906021021) (lf 139100906021021)) (node (lf 1071984270166999206) (lf 9445471640749164757018) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3162383))) (node (node (node (lf 9463472261) (lf 3457381) (lf 9463472261) (lf 9463472261)) (node (lf 89464347826477860678565896) (lf 116558702215196) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 127557309112456) (lf 963864885774172204) (lf 127557309112456) (lf 127557309112456)) (node (lf 62129856946257) (lf 140750105870396) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1728659) (lf 13087801408) (lf 1728659) (lf 1728659)) (node (lf 855780697969049742) (lf 12483166266) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 8120967253) (lf 1135033558256975974) (lf 8120967253) (lf 8120967253)) (lf 1153058410180968632)) (node (node (lf 33537319477275) (lf 878307491728326696) (lf 33537319477275) (lf 33537319477275)) (node (lf 12953526453) (lf 9371954879332323426328) (lf 12953526453) (lf 12953526453)) (node (lf 8657838113) (lf 103363488743436) (lf 8657838113) (lf 8657838113)) (lf 70927023841345)) (node (node (lf 106113677910173) (lf 125357748936804) (lf 106113677910173) (lf 106113677910173)) (node (lf 9298023808193998979228) (lf 9371972895929856196636) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 13282196226605860044840) (lf 8781496940485470027802) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3375401))) (node (node (node (lf 11208351879) (lf 3309935) (lf 11208351879) (lf 11208351879)) (node (lf 128105521160329) (lf 10604118046) (lf 128105521160329) (lf 128105521160329)) (node (lf 14027432077) (lf 9150539925943575281722) (lf 14027432077) (lf 14027432077)) (node (lf 62129454063665) (lf 140753327095916) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 954848893111255172) (lf 16644137080) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 62126769446953) (lf 15436677222) (lf 62126769446953) (lf 62126769446953)) (node (lf 8389402715) (lf 1114120) (lf 8389402715) (lf 8389402715)) (lf 17114816731)) (node (node (lf 12684894365) (lf 878304193461829676) (lf 12684894365) (lf 12684894365)) (node (lf 138001394393243) (lf 6862963500321660567580) (lf 138001394393243) (lf 138001394393243)) (node (lf 15504007331) (lf 6936669404126758780942) (lf 15504007331) (lf 15504007331)) (lf 70926084087873)) (node (node (lf 1351717) (lf 117655261069323) (lf 1351717) (lf 1351717)) (node (lf 12819325103) (lf 9298194927933650157598) (lf 12819325103) (lf 12819325103)) (node (lf 1925227) (lf 96767761055776) (lf 1925227) (lf 1925227)) (lf 3473717))) (node (node (node (lf 7379454317793297612932) (lf 3219847) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 59926403915789) (lf 95669054717996) (lf 59926403915789) (lf 59926403915789)) (node (lf 184725470322766) (lf 1117010368754810966) (lf 184725470322766) (lf 184725470322766)) (node (lf 1859795) (lf 129754989428796) (lf 1859795) (lf 1859795))) (node (node (lf 14429708439) (lf 756690508633669660) (lf 14429708439) (lf 14429708439)) (node (lf 1482805) (lf 138553498501216) (lf 1482805) (lf 1482805)) (node (lf 105784551419033653416149022) (lf 5903651734897633214476) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 141304224719085)) (node (node (lf 122606352326807) (lf 95666840666158) (lf 122606352326807) (lf 122606352326807)) (node (lf 68723839311925) (lf 900822190524940316) (lf 68723839311925) (lf 68723839311925)) (node (lf 1099008067021611234) (lf 127552879132686) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 1157564759124213952)) (node (node (lf 6641602578041397330052) (lf 125357412712548) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 106115691421873) (lf 954855487496159272) (lf 106115691421873) (lf 106115691421873)) (node (lf 68726792429613) (lf 114360215797796) (lf 68726792429613) (lf 68726792429613)) (lf 3547567)))) (node (node (node (node (lf 1597575) (lf 3244381) (lf 1597575) (lf 1597575)) (node (lf 1384489) (lf 105563317338136) (lf 1384489) (lf 1384489)) (node (lf 9445602263833815416992) (lf 7084387488397454164012) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 110621361578709332567834702) (lf 103365904662576) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 9961448981879698046982) (lf 10604339230) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 61026049777679) (lf 105565196386356) (lf 61026049777679) (lf 61026049777679)) (node (lf 778327) (lf 1026943867859796064) (lf 778327) (lf 778327)) (node (lf 16443547861) (lf 8707908159957497610334) (lf 16443547861) (lf 16443547861))) (node (node (lf 85232590957988797898440714) (lf 1116999920441557020) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1368215) (lf 774702706307989528) (lf 1368215) (lf 1368215)) (node (lf 6510338129) (lf 96766418878476) (lf 6510338129) (lf 6510338129)) (lf 141304358756543)) (node (node (lf 35736342749209) (lf 954870336271843392) (lf 35736342749209) (lf 35736342749209)) (node (lf 106115557073053) (lf 9298113862040845713436) (lf 106115557073053) (lf 106115557073053)) (node (lf 1908841) (lf 122056126218266) (lf 1908841) (lf 1908841)) (lf 3293455))) (node (node (node (lf 11074117765) (lf 3424615) (lf 11074117765) (lf 11074117765)) (node (lf 97318121824393) (lf 126454307012636) (lf 97318121824393) (lf 97318121824393)) (node (lf 1486246157188972554) (lf 9298167914032467279916) (lf 1486246157188972554) (lf 1486246157188972554)) (node (lf 62129856913457) (lf 1933420) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 14295441555) (lf 14228676692) (lf 14295441555) (lf 14295441555)) (node (lf 8781505959783715618958) (lf 13423345728) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1549304248956272664) (lf 1144050653250650224) (lf 1549304248956272664) (lf 1549304248956272664)) (lf 2056315)) (node (node (lf 4093878299) (lf 1008898684836642856) (lf 4093878299) (lf 4093878299)) (node (lf 12953526441) (lf 711654510547943452) (lf 12953526441) (lf 12953526441)) (node (lf 141302345490593) (lf 122055186694156) (lf 141302345490593) (lf 141302345490593)) (lf 70927023743073)) (node (node (lf 106113677893785) (lf 139651400097918) (lf 106113677893785) (lf 106113677893785)) (node (lf 4362592287) (lf 1116978477548830748) (lf 4362592287) (lf 4362592287)) (node (lf 136904835915977) (lf 130852219371546) (lf 136904835915977) (lf 136904835915977)) (lf 3359023))) (node (node (node (lf 1188963496369373188) (lf 3482023) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 8560118005452542083208) (lf 94569274638376) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 6376005711) (lf 1135009369001164858) (lf 6376005711) (lf 6376005711)) (node (lf 111225344864161882050265136) (lf 114361021104176) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 954862087519273092) (lf 17046790270) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 11216124835161333678120) (lf 123159530176596) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 8389304349) (lf 103363220307976) (lf 8389304349) (lf 8389304349)) (lf 9372081034554964132026)) (node (node (lf 1302559) (lf 1026927928967725100) (lf 1302559) (lf 1302559)) (node (lf 137451571470490) (lf 8412490002516081475612) (lf 137451571470490) (lf 137451571470490)) (node (lf 59930430971941) (lf 87970459942926) (lf 59930430971941) (lf 59930430971941)) (lf 141304359002361)) (node (node (lf 55528894341157) (lf 1135024766928781398) (lf 55528894341157) (lf 55528894341157)) (node (lf 17114325167) (lf 7822203205952626606120) (lf 17114325167) (lf 17114325167)) (node (lf 15906726115) (lf 103364830920736) (lf 15906726115) (lf 15906726115)) (lf 3424567))) (node (node (node (lf 122891) (lf 3441021) (lf 122891) (lf 122891)) (node (lf 130304007577765) (lf 116559775957036) (lf 130304007577765) (lf 130304007577765)) (node (lf 123159329734856) (lf 126457259884646) (lf 123159329734856) (lf 123159329734856)) (node (lf 8121131109) (lf 127557308317776) (lf 8121131109) (lf 8121131109))) (node (node (lf 18143619768329) (lf 878300893853155356) (lf 18143619768329) (lf 18143619768329)) (node (lf 103916265447589) (lf 136354743648356) (lf 103916265447589) (lf 103916265447589)) (node (lf 123710025195679) (lf 8191048000041778364428) (lf 123710025195679) (lf 123710025195679)) (lf 1153060609606975724)) (node (node (lf 87421577519247) (lf 1144021519413788718) (lf 87421577519247) (lf 87421577519247)) (node (lf 68723570810909) (lf 837755300114546716) (lf 68723570810909) (lf 68723570810909)) (node (lf 1099008066820260004) (lf 8781695092272004923406) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3547567)) (node (node (lf 8412526040113556504708) (lf 126456924340326) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 141300197744817) (lf 8265105207707556298792) (lf 141300197744817) (lf 141300197744817)) (node (lf 13429788191944845590572) (lf 130852890460196) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3260743))))) (node (node (node (node (node (lf 155653) (lf 3244363) (lf 155653) (lf 155653)) (node (lf 6912598055) (lf 136352529055856) (lf 6912598055) (lf 6912598055)) (node (lf 141300197728433) (lf 9150611973642008690728) (lf 141300197728433) (lf 141300197728433)) (node (lf 1135037413930598604) (lf 103365099356196) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 1155085) (lf 3408255) (lf 1155085) (lf 1155085)) (node (lf 130304812884133) (lf 136350985551916) (lf 130304812884133) (lf 130304812884133)) (node (lf 5839167571) (lf 9150548947436481200212) (lf 5839167571) (lf 5839167571)) (node (lf 8389566517) (lf 140752387571806) (lf 8389566517) (lf 8389566517))) (node (node (lf 10268893321) (lf 109964250284060) (lf 10268893321) (lf 10268893321)) (node (lf 16443220149) (lf 16643981424) (lf 16443220149) (lf 16443220149)) (node (lf 140202699579551) (lf 6493974566855176880140) (lf 140202699579551) (lf 140202699579551)) (lf 1153060609204256956)) (node (node (lf 122608365592719) (lf 1035935128759353396) (lf 122608365592719) (lf 122608365592719)) (node (lf 106115557187757) (lf 9298023790048298139676) (lf 106115557187757) (lf 106115557187757)) (node (lf 7047274535) (lf 8560009910810986151962) (lf 7047274535) (lf 7047274535)) (lf 3326217))) (node (node (node (lf 1597587) (lf 3244383) (lf 1597587) (lf 1597587)) (node (lf 57727112224777) (lf 86871887822876) (lf 57727112224777) (lf 57727112224777)) (node (lf 179227241070598) (lf 109962706419756) (lf 179227241070598) (lf 179227241070598)) (node (lf 139654017663206) (lf 140749300564016) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 783713206178758790) (lf 13087637548) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 97318524477583) (lf 136351522422836) (lf 97318524477583) (lf 97318524477583)) (node (lf 14899929238) (lf 9372081019704308629600) (lf 14899929238) (lf 14899929238)) (node (lf 8658034793) (lf 9445804952201567518828) (lf 8658034793) (lf 8658034793))) (node (node (lf 6862900449933387776138) (lf 107212987826206) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 8120639541) (lf 7896161310237346398232) (lf 8120639541) (lf 8120639541)) (node (lf 794705) (lf 127552744914956) (lf 794705) (lf 794705)) (lf 1153061709118423230)) (node (node (lf 53330676293661) (lf 1035935129564659776) (lf 53330676293661) (lf 53330676293661)) (node (lf 139100905971869) (lf 1008892085954936860) (lf 139100905971869) (lf 139100905971869)) (node (lf 62129454243881) (lf 6936768489915630878746) (lf 62129454243881) (lf 62129454243881)) (lf 3440927))) (node (node (node (lf 122887) (lf 3178861) (lf 122887) (lf 122887)) (node (lf 128104984289445) (lf 92369580261406) (lf 128104984289445) (lf 128104984289445)) (node (lf 1794243) (lf 9150539919346505515054) (lf 1794243) (lf 1794243)) (node (lf 62129722695761) (lf 127558247841886) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14295474329) (lf 15033983072) (lf 14295474329) (lf 14295474329)) (node (lf 62125695688749) (lf 126456722931776) (lf 62125695688749) (lf 62125695688749)) (node (lf 6376087579) (lf 84671522357256) (lf 6376087579) (lf 6376087579)) (lf 8523833403)) (node (node (lf 10805813403) (lf 1116985075893731368) (lf 10805813403) (lf 10805813403)) (node (lf 16711622809) (lf 8412471988117571960860) (lf 16711622809) (lf 16711622809)) (node (lf 140752589553824) (lf 8781650055176219508748) (lf 140752589553824) (lf 140752589553824)) (lf 70926889590849)) (node (node (lf 1008911880453079196) (lf 1117009265149542484) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 4228243487) (lf 9372080982320913285148) (lf 4228243487) (lf 4228243487)) (node (lf 128108474212521) (lf 96767761055776) (lf 128108474212521) (lf 128108474212521)) (lf 3178801))) (node (node (node (lf 110511187370119) (lf 3375481) (lf 110511187370119) (lf 110511187370119)) (node (lf 26941055082509) (lf 13423149096) (lf 26941055082509) (lf 26941055082509)) (node (lf 647183) (lf 9298167925027583557696) (lf 647183) (lf 647183)) (node (lf 1007715) (lf 140749300564016) (lf 1007715) (lf 1007715))) (node (node (lf 10268893331) (lf 954870333587488792) (lf 10268893331) (lf 10268893331)) (node (lf 106114751766697) (lf 139652204838996) (lf 106114751766697) (lf 106114751766697)) (node (lf 1567320846488993820) (lf 140746616209416) (lf 1567320846488993820) (lf 1567320846488993820)) (lf 8658067517)) (node (node (lf 52228882915351) (lf 1135001673426501676) (lf 52228882915351) (lf 52228882915351)) (node (lf 68723839311931) (lf 9371720694350722990108) (lf 68723839311931) (lf 68723839311931)) (node (lf 130307766132963) (lf 127552879132686) (lf 130307766132963) (lf 130307766132963)) (lf 141304358772929)) (node (node (lf 125906229436579) (lf 1117015862219309152) (lf 125906229436579) (lf 125906229436579)) (node (lf 70922862567473) (lf 1026930677478359080) (lf 70922862567473) (lf 70922862567473)) (node (lf 1941613) (lf 127554087092256) (lf 1941613) (lf 1941613)) (lf 3522875)))) (node (node (node (node (lf 1138821) (lf 3211601) (lf 1138821) (lf 1138821)) (node (lf 15503532199) (lf 1135043458626453624) (lf 15503532199) (lf 15503532199)) (node (lf 141300197695649) (lf 9371981909726180720680) (lf 141300197695649) (lf 141300197695649)) (node (lf 1135037413527748780) (lf 122056797306916) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 9887652997285959254020) (lf 3211649) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1062952877965025444) (lf 102266258800686) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 14430134419) (lf 1117009263874408532) (lf 14430134419) (lf 14430134419)) (node (lf 16980582645) (lf 130857722298476) (lf 16980582645) (lf 16980582645))) (node (node (lf 12416393353) (lf 963877533110681628) (lf 12416393353) (lf 12416393353)) (node (lf 516135) (lf 139654620758136) (lf 516135) (lf 516135)) (node (lf 1144037465621446814) (lf 8781370831999322030092) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 14093889002893577273406)) (node (node (lf 8191210140627843104910) (lf 1144021519816441908) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 139100906021045) (lf 1026930676673052700) (lf 139100906021045) (lf 139100906021045)) (node (lf 128108608643239) (lf 90170288537626) (lf 128108608643239) (lf 128108608643239)) (lf 3260685))) (node (node (node (lf 872488965) (lf 3514795) (lf 872488965) (lf 872488965)) (node (lf 89464347790445215167578120) (lf 102265050841116) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 13960290440) (lf 9150539918246993887276) (lf 13960290440) (lf 13960290440)) (node (lf 1144045712696983726) (lf 127555966140476) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 783713206178758790) (lf 12483387450) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 131403519221903) (lf 123157785346106) (lf 131403519221903) (lf 131403519221903)) (node (lf 8120967255) (lf 9371981942711529554020) (lf 8120967255) (lf 8120967255)) (lf 136905641238713)) (node (node (lf 8043618172539877081226) (lf 878296496611885096) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 3825541145) (lf 9150548914451132366872) (lf 3825541145) (lf 3825541145)) (node (lf 6510223393) (lf 6936768482219049484300) (lf 6510223393) (lf 6510223393)) (lf 70927023841401)) (node (node (lf 10625756967207516225560) (lf 1135014321366990912) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 9298023808194401697948) (lf 1026906484464451612) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 66527500738601) (lf 8781442897289941483546) (lf 66527500738601) (lf 66527500738601)) (lf 3244321))) (node (node (node (lf 10134560903) (lf 3342701) (lf 10134560903) (lf 10134560903)) (node (lf 101716705222793) (lf 116558836432926) (lf 101716705222793) (lf 101716705222793)) (node (lf 1925259) (lf 109963645943866) (lf 1925259) (lf 1925259)) (node (lf 62129722499121) (lf 129757942218856) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 14295474309) (lf 15436636262) (lf 14295474309) (lf 14295474309)) (node (lf 35737416605737) (lf 139650862661696) (lf 35737416605737) (lf 35737416605737)) (node (lf 14698569883) (lf 90169080578056) (lf 14698569883) (lf 14698569883)) (lf 16980599003)) (node (node (lf 12684861595) (lf 783720902490964012) (lf 12684861595) (lf 12684861595)) (node (lf 11585104751533025091610) (lf 9297915703657241051164) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 15504023779) (lf 8781713105571002810380) (lf 15504023779) (lf 15504023779)) (lf 70926621089889)) (node (node (lf 15235063971) (lf 1144030866671910996) (lf 15235063971) (lf 15235063971)) (node (lf 12953575599) (lf 109961766895646) (lf 12953575599) (lf 12953575599)) (node (lf 1049465172316979368) (lf 127554087092256) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3375413))) (node (node (node (lf 756688309476966532) (lf 3473785) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 59926672416781) (lf 136350717116456) (lf 59926672416781) (lf 59926672416781)) (node (lf 1712209) (lf 9298276011418640646208) (lf 1712209) (lf 1712209)) (node (lf 2007251) (lf 8707908134668730171440) (lf 2007251) (lf 2007251))) (node (node (lf 10671546515) (lf 1116999920173121560) (lf 10671546515) (lf 10671546515)) (node (lf 105564995961004) (lf 139652339056726) (lf 105564995961004) (lf 105564995961004)) (node (lf 69825498701855) (lf 9445795890026731372552) (lf 69825498701855) (lf 69825498701855)) (lf 141304224768237)) (node (node (lf 105014166282395) (lf 954870335063883822) (lf 105014166282395) (lf 105014166282395)) (node (lf 68723570860077) (lf 783712104586002460) (lf 68723570860077) (lf 68723570860077)) (node (lf 130307766132901) (lf 8707655914397899292686) (lf 130307766132901) (lf 130307766132901)) (lf 141303956119745)) (node (node (lf 125905424130181) (lf 1144037459983581280) (lf 125905424130181) (lf 125905424130181)) (node (lf 96716463925156082222497824) (lf 7896161319033439420456) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 68727060930661) (lf 9445777888822361391136) (lf 68727060930661) (lf 68727060930661)) (lf 3408193)))) (node (node (node (node (lf 1138823) (lf 3227993) (lf 1138823) (lf 1138823)) (node (lf 15503581351) (lf 1144052856904466556) (lf 15503581351) (lf 15503581351)) (node (lf 9445602264933595545760) (lf 6862999537914772619308) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 69826572574767) (lf 8707863092075386617892) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 918828892453707914) (lf 13087473688) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 8707709976289488437388) (lf 11677859886) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16376307922) (lf 9372062998708729348180) (lf 16376307922) (lf 16376307922)) (node (lf 16980549861) (lf 9445732879214366670928) (lf 16980549861) (lf 16980549861))) (node (node (lf 32437673631771) (lf 85771236016156) (lf 32437673631771) (lf 32437673631771)) (node (lf 1515671) (lf 8264898033328603856920) (lf 1515671) (lf 1515671)) (node (lf 6510338129) (lf 6936714439023520940044) (lf 6510338129) (lf 6510338129)) (lf 141304358985919)) (node (node (lf 18144022470681) (lf 1116999922454822970) (lf 18144022470681) (lf 18144022470681)) (node (lf 106115557138605) (lf 8412670146501176623132) (lf 106115557138605) (lf 106115557138605)) (node (lf 127558852821158) (lf 96767358402586) (lf 127558852821158) (lf 127558852821158)) (lf 3211535))) (node (node (node (lf 1122437) (lf 3539301) (lf 1122437) (lf 1122437)) (node (lf 97318121824421) (lf 117658213859356) (lf 97318121824421) (lf 97318121824421)) (node (lf 127557309112456) (lf 9298122878036193493036) (lf 127557309112456) (lf 127557309112456)) (node (lf 62129856946225) (lf 1704016) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 14161240211) (lf 1638539) (lf 14161240211) (lf 14161240211)) (node (lf 1071961176731410598) (lf 136351925076026) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 6510256153) (lf 9298276032309361573990) (lf 6510256153) (lf 6510256153)) (lf 140754200461496)) (node (node (lf 2214830107) (lf 954855489308098600) (lf 2214830107) (lf 2214830107)) (node (lf 12416622761) (lf 7895918118056491204636) (lf 12416622761) (lf 12416622761)) (node (lf 70925010214945) (lf 8560136003903971360780) (lf 70925010214945) (lf 70925010214945)) (lf 70927023808625)) (node (node (lf 123705863954589) (lf 126457260564582) (lf 123705863954589) (lf 123705863954589)) (node (lf 1564735) (lf 1035913683719208988) (lf 1564735) (lf 1564735)) (node (lf 136904835916005) (lf 122056126218266) (lf 136904835916005) (lf 136904835916005)) (lf 3408169))) (node (node (node (lf 747680011046158471) (lf 3375473) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 6789194545579406164104) (lf 136350046027806) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 15906480269) (lf 9298113878533520130106) (lf 15906480269) (lf 15906480269)) (node (lf 70926083956785) (lf 103365904662576) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 954862087519273106) (lf 16644595832) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 11215908654132681343016) (lf 1638512) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 8389402709) (lf 127552476479496) (lf 8389402709) (lf 8389402709)) (lf 17114816699)) (node (node (lf 103914654638221) (lf 878307491996762156) (lf 103914654638221) (lf 103914654638221)) (node (lf 104466222637210) (lf 900814493943431196) (lf 104466222637210) (lf 104466222637210)) (node (lf 15772442787) (lf 84671925010446) (lf 15772442787) (lf 15772442787)) (lf 116061638510497148659695712)) (node (node (lf 29140078370853) (lf 117660831318102) (lf 29140078370853) (lf 29140078370853)) (node (lf 12819325087) (lf 1134993975838375966) (lf 12819325087) (lf 12819325087)) (node (lf 7449976939) (lf 7674638256163890004000) (lf 7449976939) (lf 7449976939)) (lf 3522869))) (node (node (node (lf 900812294652502150) (lf 3375485) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 59927477723149) (lf 102266124582956) (lf 59927477723149) (lf 59927477723149)) (node (lf 1513271053890756686) (lf 1035953272043389028) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 137455329886418) (lf 130854501072956) (lf 137455329886418) (lf 137455329886418))) (node (node (lf 14429642887) (lf 878294296783290396) (lf 14429642887) (lf 14429642887)) (node (lf 11363716799950966136868) (lf 139653010145376) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 105785658228184424664121374) (lf 6493947545257412608012) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 141304224719037)) (node (node (lf 105014166282383) (lf 107214061568046) (lf 105014166282383) (lf 105014166282383)) (node (lf 35738221912093) (lf 7822257242551085383708) (lf 35738221912093) (lf 35738221912093)) (node (lf 9003074085041039229092) (lf 129751902421006) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 1157564758855778496)) (node (node (lf 8412526040113757855906) (lf 1117018065000661092) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 106115691421857) (lf 9150539916047970631720) (lf 106115691421857) (lf 106115691421857)) (node (lf 13429788193594314408036) (lf 122056797306916) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3162439)))) (node (node (node (node (lf 1204363) (lf 3277149) (lf 1204363) (lf 1204363)) (node (lf 57727112241161) (lf 13423018008) (lf 57727112241161) (lf 57727112241161)) (node (lf 1728707) (lf 7822257251347178405932) (lf 1728707) (lf 1728707)) (node (lf 110620845065368920025317422) (lf 1441840) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 9961593097067773902854) (lf 13087522846) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 61027123585039) (lf 13423247412) (lf 61027123585039) (lf 61027123585039)) (node (lf 712727) (lf 1035951067114553440) (lf 712727) (lf 712727)) (node (lf 16443547829) (lf 8781695136252470034526) (lf 16443547829) (lf 16443547829))) (node (node (lf 87421711769747) (lf 1134992877333479452) (lf 87421711769747) (lf 87421711769747)) (node (lf 104465954029718) (lf 9150359763266782461976) (lf 104465954029718) (lf 104465954029718)) (node (lf 8657838175) (lf 103363488743436) (lf 8657838175) (lf 8657838175)) (lf 140204578824415)) (node (node (lf 53328528793625) (lf 963877535526600768) (lf 53328528793625) (lf 53328528793625)) (node (lf 139101174472877) (lf 8265105201110486532124) (lf 139101174472877) (lf 139101174472877)) (node (lf 62129454243941) (lf 127553684439066) (lf 62129454243941) (lf 62129454243941)) (lf 3326223))) (node (node (node (lf 1351813) (lf 3539303) (lf 1351813) (lf 1351813)) (node (lf 128104984289447) (lf 10469900316) (lf 128104984289447) (lf 128104984289447)) (node (lf 1679555) (lf 1116987273641852972) (lf 1679555) (lf 1679555)) (node (lf 70926084202577) (lf 1949806) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 12147990675) (lf 14362435670) (lf 12147990675) (lf 12147990675)) (node (lf 1071961176664227982) (lf 116561118134336) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1794139) (lf 1144052852273938544) (lf 1794139) (lf 1794139)) (lf 8523849851)) (node (node (lf 33537319477261) (lf 1026927928699289640) (lf 33537319477261) (lf 33537319477261)) (node (lf 12953526425) (lf 9371657643955939688476) (lf 12953526425) (lf 12953526425)) (node (lf 141302345375905) (lf 127552744914956) (lf 141302345375905) (lf 141302345375905)) (lf 70927023743041)) (node (node (lf 123705863938201) (lf 963886881576763476) (lf 123705863938201) (lf 123705863938201)) (node (lf 8523358271) (lf 1134992876326748188) (lf 8523358271) (lf 8523358271)) (node (lf 136904835915945) (lf 140747824168986) (lf 136904835915945) (lf 136904835915945)) (lf 3408175))) (node (node (node (lf 1188972292462395396) (lf 3539313) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 8560118009301034123400) (lf 95668786282536) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 7449747535) (lf 9298276008120105762874) (lf 7449747535) (lf 7449747535)) (node (lf 111225898279995991730552880) (lf 122057602613296) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 1237015) (lf 17047249022) (lf 1237015) (lf 1237015)) (node (lf 11216124835161333661736) (lf 125358553464916) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 1567320846489043028) (lf 122054918258696) (lf 1567320846489043028) (lf 1567320846489043028)) (lf 2072701)) (node (node (lf 18144022454287) (lf 1035935128222482476) (lf 18144022454287) (lf 18144022454287)) (node (lf 137451705688218) (lf 8486276978811053899804) (lf 137451705688218) (lf 137451705688218)) (node (lf 13134604257418583777378) (lf 90169483231246) (lf 13134604257418583777378) (lf 13134604257418583777378)) (lf 141304359002337)) (node (node (lf 95119098552483) (lf 1144031966183538774) (lf 95119098552483) (lf 95119098552483)) (node (lf 17114325151) (lf 9297942731852075089960) (lf 17114325151) (lf 17114325151)) (node (lf 16846266603) (lf 8560136014899087638560) (lf 16846266603) (lf 16846266603)) (lf 3522871))) (node (node (node (lf 221195) (lf 3473789) (lf 221195) (lf 221195)) (node (lf 103915728511117) (lf 117659287601196) (lf 103915728511117) (lf 103915728511117)) (node (lf 123159329734856) (lf 1117019164847833190) (lf 123159329734856) (lf 123159329734856)) (node (lf 8121131093) (lf 129756331606096) (lf 8121131093) (lf 8121131093))) (node (node (lf 1677910025) (lf 837755301926486044) (lf 1677910025) (lf 1677910025)) (node (lf 12685090997) (lf 138553766936676) (lf 12685090997) (lf 12685090997)) (node (lf 140202833862871) (lf 8559982881516640485388) (lf 140202833862871) (lf 140202833862871)) (lf 9445872513900345131196)) (node (node (lf 122606218076311) (lf 878304193998700596) (lf 122606218076311) (lf 122606218076311)) (node (lf 68723570745373) (lf 9150422815860589019164) (lf 68723570745373) (lf 68723570745373)) (node (lf 1099008067021611172) (lf 6051252716781923729434) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 3383707)) (node (node (lf 8412526040113757855876) (lf 1117019164512288870) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 141300197744801) (lf 9150548923247225389096) (lf 141300197744801) (lf 141300197744801)) (node (lf 139104127639781) (lf 6936768495413189017636) (lf 139104127639781) (lf 139104127639781)) (lf 3293511))))) (node (node (node (node (node (lf 90119) (lf 3260747) (lf 90119) (lf 90119)) (node (lf 11342766243) (lf 138551552344176) (lf 11342766243) (lf 11342766243)) (node (lf 141300197728417) (lf 1035920280788975656) (lf 141300197728417) (lf 141300197728417)) (node (lf 1135037413930598572) (lf 8707709969688055742500) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1206980094170578948) (lf 3441023) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 130303739076749) (lf 138550008840236) (lf 130303739076749) (lf 130303739076749)) (node (lf 14430150867) (lf 9150593983432754987092) (lf 14430150867) (lf 14430150867)) (node (lf 7852564565) (lf 129757942218856) (lf 7852564565) (lf 7852564565))) (node (node (lf 88520954929289) (lf 954848892238331932) (lf 88520954929289) (lf 88520954929289)) (node (lf 16443154597) (lf 16912449648) (lf 16443154597) (lf 16443154597)) (node (lf 1144037465621479638) (lf 6936696424625011425292) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 2089087)) (node (node (lf 7010483411371519295630) (lf 107214464221236) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 106115557187741) (lf 9371810766343270563868) (lf 106115557187741) (lf 106115557187741)) (node (lf 7449927779) (lf 8707583863400931000346) (lf 7449927779) (lf 7449927779)) (lf 3178765))) (node (node (node (lf 1597603) (lf 3277151) (lf 1597603) (lf 1597603)) (node (lf 57728186064937) (lf 92369446043676) (lf 57728186064937) (lf 57728186064937)) (node (lf 1468229559387799558) (lf 1117002670294368300) (lf 1468229559387799558) (lf 1468229559387799558)) (node (lf 131407344877742) (lf 1540156) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 86871016292486) (lf 13087653934) (lf 86871016292486) (lf 86871016292486)) (node (lf 131403519221927) (lf 138550545711156) (lf 131403519221927) (lf 131403519221927)) (node (lf 6510272597) (lf 1035953266137808996) (lf 6510272597) (lf 6510272597)) (lf 8121032761)) (node (node (lf 8043492070650799079562) (lf 1116999920575774750) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4362543145) (lf 8265096191712208519192) (lf 4362543145) (lf 4362543145)) (node (lf 1056865) (lf 129751768203276) (lf 1056865) (lf 1056865)) (lf 1153061708313116862)) (node (node (lf 53330676293657) (lf 107215269527616) (lf 53330676293657) (lf 53330676293657)) (node (lf 139100905906333) (lf 9298167905236374257692) (lf 139100905906333) (lf 139100905906333)) (node (lf 66527500754985) (lf 96767358402586) (lf 66527500754985) (lf 66527500754985)) (lf 3490079))) (node (node (node (lf 188423) (lf 3195245) (lf 188423) (lf 188423)) (node (lf 101716168319113) (lf 94568603549726) (lf 101716168319113) (lf 101716168319113)) (node (lf 1925315) (lf 1008901981559586862) (lf 1925315) (lf 1925315)) (node (lf 62129722695729) (lf 129757271130206) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 12147957893) (lf 15301959780) (lf 12147957893) (lf 12147957893)) (node (lf 35737416622121) (lf 12885819456) (lf 35737416622121) (lf 35737416622121)) (node (lf 14967070931) (lf 6936669400828223897608) (lf 14967070931) (lf 14967070931)) (lf 8255266875)) (node (node (lf 88521223397517) (lf 1116999921246863400) (lf 88521223397517) (lf 88521223397517)) (node (lf 9150449853405299277976) (lf 8486258964412544385052) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 1859683) (lf 8707908114877520871436) (lf 1859683) (lf 1859683)) (lf 70926889525345)) (node (node (lf 1008911880453079192) (lf 1117009268907638868) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 8523341871) (lf 7822194193255813709854) (lf 8523341871) (lf 8523341871)) (node (lf 136904835670185) (lf 103364830920736) (lf 136904835670185) (lf 136904835670185)) (lf 3211569))) (node (node (node (lf 92919001325701) (lf 3408249) (lf 92919001325701) (lf 92919001325701)) (node (lf 59926672416805) (lf 125355600674856) (lf 59926672416805) (lf 59926672416805)) (node (lf 7449862223) (lf 9371954901322555981888) (lf 7449862223) (lf 7449862223)) (node (lf 1666398940121808978) (lf 8781587024572645507120) (lf 1666398940121808978) (lf 1666398940121808978))) (node (node (lf 10671562903) (lf 963877532842246168) (lf 10671562903) (lf 10671562903)) (node (lf 864788446912544936) (lf 123159664394326) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1826911) (lf 8781650052977196253192) (lf 1826911) (lf 1826911)) (lf 8389566525)) (node (node (lf 52228882915343) (lf 1135014320024813612) (lf 52228882915343) (lf 52228882915343)) (node (lf 33539064504365) (lf 6862972507520915324956) (lf 33539064504365) (lf 33539064504365)) (node (lf 128108474425509) (lf 6936768483318561112078) (lf 128108474425509) (lf 128108474425509)) (lf 141304224751841)) (node (node (lf 99517413531813) (lf 1117015865977405536) (lf 99517413531813) (lf 99517413531813)) (node (lf 70922862567457) (lf 1035937876733116456) (lf 70922862567457) (lf 70922862567457)) (node (lf 62129722712165) (lf 129753110380576) (lf 62129722712165) (lf 62129722712165)) (lf 3309885)))) (node (node (node (node (lf 1204357) (lf 3244369) (lf 1204357) (lf 1204357)) (node (lf 11745419427) (lf 1144050654123114616) (lf 11745419427) (lf 11745419427)) (node (lf 141300197630113) (lf 1116985074618597416) (lf 141300197630113) (lf 141300197630113)) (node (lf 1957999) (lf 129753378816036) (lf 1957999) (lf 1957999))) (node (node (lf 774704907278172292) (lf 3277185) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1062946280693858444) (lf 105564793733166) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14698569875) (lf 1135023662652325972) (lf 14698569875) (lf 14698569875)) (node (lf 16712114405) (lf 140753327095916) (lf 16712114405) (lf 16712114405))) (node (node (lf 101715631349897) (lf 1008892087766876188) (lf 101715631349897) (lf 101715631349897)) (node (lf 1396149973103722518) (lf 139654889193596) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 1144036915530088606) (lf 9445453618654073847820) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 14093889002892771967038)) (node (node (lf 8191210140627843072142) (lf 878307492936286266) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 103916399599773) (lf 1035937875927810076) (lf 103916399599773) (lf 103916399599773)) (node (lf 131407277777063) (lf 8707601877799440515098) (lf 131407277777063) (lf 131407277777063)) (lf 3293453))) (node (node (node (lf 2483101701) (lf 3375461) (lf 2483101701) (lf 2483101701)) (node (lf 89464347826474012186542088) (lf 105563585773596) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 127557309112456) (lf 9298113870836938735660) (lf 127557309112456) (lf 127557309112456)) (node (lf 62129856946281) (lf 129754989428796) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1237139) (lf 13087752250) (lf 1237139) (lf 1237139)) (node (lf 131403384938639) (lf 125356808634426) (lf 131403384938639) (lf 131403384938639)) (node (lf 6510272537) (lf 1117018059967430756) (lf 6510272537) (lf 6510272537)) (lf 141303956185273)) (node (node (lf 1286173) (lf 783718703467708456) (lf 1286173) (lf 1286173)) (node (lf 8120639529) (lf 1008889886931681304) (lf 8120639529) (lf 8120639529)) (node (lf 8657838113) (lf 96766418878476) (lf 8657838113) (lf 8657838113)) (lf 70927023841393)) (node (node (lf 10625756967207516209176) (lf 1144019867797536832) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 9298023808194401632412) (lf 9150611967044938924060) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 66528037642281) (lf 103364428267546) (lf 66528037642281) (lf 66528037642281)) (lf 3277089))) (node (node (node (lf 11208302727) (lf 3211631) (lf 11208302727) (lf 11208302727)) (node (lf 128105521225897) (lf 117658348077086) (lf 128105521225897) (lf 128105521225897)) (node (lf 1053962173263921290) (lf 1135017069743407162) (lf 1053962173263921290) (lf 1053962173263921290)) (node (lf 70926084153425) (lf 140753058660456) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 14295670941) (lf 1138800) (lf 14295670941) (lf 14295670941)) (node (lf 62125695672361) (lf 15034024032) (lf 62125695672361) (lf 62125695672361)) (node (lf 16846119067) (lf 90169080578056) (lf 16846119067) (lf 16846119067)) (lf 16980598971)) (node (node (lf 103914386186381) (lf 878300894926897196) (lf 103914386186381) (lf 103914386186381)) (node (lf 1414197357364863002) (lf 9371702679952213475356) (lf 1414197357364863002) (lf 1414197357364863002)) (node (lf 15772459235) (lf 9445804899425009385484) (lf 15772459235) (lf 15772459235)) (lf 70926621089857)) (node (node (lf 15235080355) (lf 1008923977362178134) (lf 15235080355) (lf 15235080355)) (node (lf 12953575583) (lf 954849989938020382) (lf 12953575583) (lf 12953575583)) (node (lf 1117020816129196200) (lf 129753110380576) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3391797))) (node (node (node (lf 900803497552822404) (lf 3539321) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 33538124849165) (lf 138549740404776) (lf 33538124849165) (lf 33538124849165)) (node (lf 1513271053890756686) (lf 116561655234644) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 2056419) (lf 122058407919676) (lf 2056419) (lf 2056419))) (node (node (lf 14429642899) (lf 711654512359882780) (lf 14429642899) (lf 14429642899)) (node (lf 105564995961000) (lf 15033303136) (lf 105564995961000) (lf 105564995961000)) (node (lf 69825364418591) (lf 78074720927756) (lf 69825364418591) (lf 69825364418591)) (lf 141304224768189)) (node (node (lf 122606352326811) (lf 963877534318641198) (lf 122606352326811) (lf 122606352326811)) (node (lf 68723570860061) (lf 9150368772665060474908) (lf 68723570860061) (lf 68723570860061)) (node (lf 134705812644005) (lf 103363622961166) (lf 134705812644005) (lf 134705812644005)) (lf 1157564759124410592)) (node (node (lf 125906229502117) (lf 1144037463741677664) (lf 125906229502117) (lf 125906229502117)) (node (lf 96718788228421268288241712) (lf 8265096200508301541416) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 62129722662957) (lf 96768029491236) (lf 62129722662957) (lf 62129722662957)) (lf 3440961)))) (node (node (node (node (lf 1204359) (lf 3178845) (lf 1204359) (lf 1204359)) (node (lf 15503515783) (lf 92369177608216) (lf 15503515783) (lf 15503515783)) (node (lf 9445602264933595480224) (lf 7084360466799689891884) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 61030076833839) (lf 8781650068370359042084) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 7527046286980775231620) (lf 10470121500) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1433647) (lf 138550143057966) (lf 1433647) (lf 1433647)) (node (lf 1761367) (lf 9372081013107238862932) (lf 1761367) (lf 1761367)) (node (lf 16980549845) (lf 8781695128555888640080) (lf 16980549845) (lf 16980549845))) (node (node (lf 85232590831888008332066826) (lf 107212853608476) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1564839) (lf 7822194189957278826520) (lf 1564839) (lf 1564839)) (node (lf 8657838175) (lf 90169349013516) (lf 8657838175) (lf 8657838175)) (lf 141304358887647)) (node (node (lf 35736342749213) (lf 1135009370007896122) (lf 35736342749213) (lf 35736342749213)) (node (lf 106115557138589) (lf 954848890426392604) (lf 106115557138589) (lf 106115557138589)) (node (lf 130857454854310) (lf 103364428267546) (lf 130857454854310) (lf 130857454854310)) (lf 3244303))) (node (node (node (lf 11074084997) (lf 3359079) (lf 11074084997) (lf 11074084997)) (node (lf 92919941079177) (lf 123155772080156) (lf 92919941079177) (lf 92919941079177)) (node (lf 745551) (lf 1008900882047959084) (lf 745551) (lf 745551)) (node (lf 70926084202601) (lf 1818718) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 10537345171) (lf 1638595) (lf 10537345171) (lf 10537345171)) (node (lf 1071953480082833550) (lf 138550948364346) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 8120868889) (lf 9372081023002843512934) (lf 8120868889) (lf 8120868889)) (lf 136905574121656)) (node (node (lf 33537051025421) (lf 954870334661230632) (lf 33537051025421) (lf 33537051025421)) (node (lf 12416622745) (lf 8264852999531353325596) (lf 12416622745) (lf 12416622745)) (node (lf 141302345490641) (lf 8707709956493916209164) (lf 141302345490641) (lf 141302345490641)) (lf 70927023808609)) (node (node (lf 106113677910169) (lf 13423370352) (lf 106113677910169) (lf 106113677910169)) (node (lf 4362592315) (lf 9150620974244193681436) (lf 4362592315) (lf 4362592315)) (node (lf 128108608659657) (lf 127553684439066) (lf 128108608659657) (lf 128108608659657)) (lf 3424553))) (node (node (node (lf 1122313) (lf 3441009) (lf 1122313) (lf 1122313)) (node (lf 8560118009301034123428) (lf 138549069316126) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 129756332400780) (lf 8486529196882861523002) (lf 129756332400780) (lf 129756332400780)) (node (lf 111225898279995991999184976) (lf 8191201142220318539824) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 954862087250788484) (lf 16912572540) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 11216124826914795126824) (lf 16644636792) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 6510256157) (lf 130851011411976) (lf 6510256157) (lf 6510256157)) (lf 16846250171)) (node (node (lf 12684861581) (lf 954870334929666092) (lf 12684861581) (lf 12684861581)) (node (lf 137451705696443) (lf 7822194192156302082076) (lf 137451705696443) (lf 137451705696443)) (node (lf 8634112179769926238370) (lf 87970459942926) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 116061638510497148122693696)) (node (node (lf 55528357437477) (lf 1117010364661170262) (lf 55528357437477) (lf 55528357437477)) (node (lf 17114325179) (lf 9372080983420424912926) (lf 17114325179) (lf 17114325179)) (node (lf 13355992209000642732130) (lf 8191147090228696973344) (lf 13355992209000642732130) (lf 13355992209000642732130)) (lf 3359031))) (node (node (node (lf 900812294652502148) (lf 3391869) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 103915728511141) (lf 105564659515436) (lf 103915728511141) (lf 103915728511141)) (node (lf 1513271053890756686) (lf 125357748256868) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 2007157) (lf 140750105870396) (lf 2007157) (lf 2007157))) (node (node (lf 7895918115861830975622) (lf 774704907143184412) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1387172460931514421) (lf 126459138850916) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 123710025195735) (lf 6936669403027247153164) (lf 123710025195735) (lf 123710025195735)) (lf 141304224653501)) (node (node (lf 122606352326799) (lf 1116999921649516590) (lf 122606352326799) (lf 122606352326799)) (node (lf 68723839311917) (lf 8264979100320919928860) (lf 68723839311917) (lf 68723839311917)) (node (lf 1062977070778040484) (lf 130851414065166) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 1157563659344150720)) (node (node (lf 8412490009117514285188) (lf 1135032463510175844) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 141300197744829) (lf 9298113868637915480104) (lf 141300197744829) (lf 141300197744829)) (node (lf 13429734148749317144620) (lf 127554355527716) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3211591)))) (node (node (node (node (lf 1335435) (lf 3342685) (lf 1335435) (lf 1335435)) (node (lf 26940786647049) (lf 10201464856) (lf 26940786647049) (lf 26940786647049)) (node (lf 1859779) (lf 9297996777246626889772) (lf 1859779) (lf 1859779)) (node (lf 110621361578709332567638062) (lf 114361021104176) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 9961593105863866925062) (lf 11275427880) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 11142328850567662002214) (lf 125356405981236) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 14899929298) (lf 9298194964217533874272) (lf 14899929298) (lf 14899929298)) (node (lf 16443416757) (lf 8781713150650979549278) (lf 16443416757) (lf 16443416757))) (node (node (lf 102815008792731) (lf 1135014318951071772) (lf 102815008792731) (lf 102815008792731)) (node (lf 1515577) (lf 9150395792063801491480) (lf 1515577) (lf 1515577)) (node (lf 6510338081) (lf 1146892) (lf 6510338081) (lf 6510338081)) (lf 140203773386943)) (node (node (lf 53330676293663) (lf 1008911878976176192) (lf 53330676293663) (lf 53330676293663)) (node (lf 139101174472861) (lf 963856089681149980) (lf 139101174472861) (lf 139101174472861)) (node (lf 66527500755045) (lf 129752707727386) (lf 66527500755045) (lf 66527500755045)) (lf 3162395))) (node (node (node (lf 1105927) (lf 3309929) (lf 1105927) (lf 1105927)) (node (lf 128104447402121) (lf 136349911810076) (lf 128104447402121) (lf 128104447402121)) (node (lf 1794253) (lf 9372080991117006307372) (lf 1794253) (lf 1794253)) (node (lf 70926084202545) (lf 2097280) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 14295474323) (lf 14362894422) (lf 14295474323) (lf 14295474323)) (node (lf 1450033) (lf 117660629778496) (lf 1450033) (lf 1450033)) (node (lf 778331) (lf 76974940848136) (lf 778331) (lf 778331)) (lf 8389615723)) (node (node (lf 2214830093) (lf 1035935127954047016) (lf 2214830093) (lf 2214830093)) (node (lf 16711688377) (lf 6346436651858344083484) (lf 16711688377) (lf 16711688377)) (node (lf 140752589668560) (lf 129751768203276) (lf 140752589668560) (lf 140752589668560)) (lf 70927023611969)) (node (node (lf 123708011454621) (lf 1008922874092453972) (lf 123708011454621) (lf 123708011454621)) (node (lf 4228341807) (lf 1144000075715706908) (lf 4228341807) (lf 4228341807)) (node (lf 128108608430249) (lf 8781695098869074690074) (lf 128108608430249) (lf 128108608430249)) (lf 3440943))) (node (node (node (lf 1188972293469052934) (lf 3359091) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 8560118009301034107016) (lf 98967321215016) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 5436465167) (lf 9372080998813587701818) (lf 5436465167) (lf 5436465167)) (node (lf 111225898279994892218925104) (lf 127555160834096) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 2080579607) (lf 702645114081869848) (lf 2080579607) (lf 2080579607)) (node (lf 97318524526761) (lf 126458065109076) (lf 97318524526761) (lf 97318524526761)) (node (lf 1567305452923551772) (lf 127552476479496) (lf 1567305452923551772) (lf 1567305452923551772)) (lf 70926889607277)) (node (node (lf 52229017165851) (lf 94567329038380) (lf 52229017165851) (lf 52229017165851)) (node (lf 1548349) (lf 774704905331245084) (lf 1548349) (lf 1548349)) (node (lf 107598678076773038304280612) (lf 90169483231246) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 141304359002305)) (node (node (lf 99517145063587) (lf 1026943873429831776) (lf 99517145063587) (lf 99517145063587)) (node (lf 9371810785588751483038) (lf 7822257249148155150376) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 16040943843) (lf 8781496943784004911136) (lf 16040943843) (lf 16040943843)) (lf 3359035))) (node (node (node (lf 1155211) (lf 3539325) (lf 1155211) (lf 1155211)) (node (lf 130304812916909) (lf 123156845821996) (lf 130304812916909) (lf 130304812916909)) (node (lf 14027423944) (lf 136352864600176) (lf 14027423944) (lf 14027423944)) (node (lf 8121131061) (lf 127558247841886) (lf 8121131061) (lf 8121131061))) (node (node (lf 2214797321) (lf 878304192388087836) (lf 2214797321) (lf 2214797321)) (node (lf 12416622757) (lf 15435956326) (lf 12416622757) (lf 12416622757)) (node (lf 123710025162911) (lf 8781343810401557757964) (lf 123710025162911) (lf 123710025162911)) (lf 1153060609606975676)) (node (node (lf 105014032031887) (lf 878307492533633076) (lf 105014032031887) (lf 105014032031887)) (node (lf 95509714830349899919622172) (lf 9297996768450533867548) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 1892455) (lf 87971265249306) (lf 1892455) (lf 1892455)) (lf 3178761)) (node (node (lf 1368103) (lf 1135033563021803622) (lf 1368103) (lf 1368103)) (node (lf 106115557171377) (lf 9150593959243499175976) (lf 106115557171377) (lf 106115557171377)) (node (lf 139104127639725) (lf 96768029491236) (lf 139104127639725) (lf 139104127639725)) (lf 3342663))))))
set_option maxRecDepth 524288 in
private def p29098 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3d644584f79832615126b6c3451db524862858f72917b020c04083cf01e6061a00fc01f1161067e49088c3033e35b445e88929adb3dd40628d6c9ee7064c041808103123dca45ec0810326020c0ce889b079e061c07984af11793dd67bd88969adb248446184d51171067e4908193118622c43a5801f033e069c0d288931ef2225a490c9211eea22c26a8c6910d6924867bd8f871f0235440c9841907a2105c490815d0106369a490ce250dba02043708d6d1f12248439789149f131134221839b0c153e1e6a88e25067e0cf47c08d6b11a6224c39688db09fa3e1625888bc9f033e0444d4d519eea35444584f7b810601fc09a813f19e935463b687650e563e040c9808300fe226c46d88cf11a635441e486bd0cf21c344408885110621e443a87e11ef605647968897115a0dbc7c1c11506993dee1af86eb0be2228c1cd8385112e3dec4564f819eea064c0418081031213fc7c088bd11620f3c3b6818711a6039c25888929f03064c7ba8f6711613dfe04180811efb0c5418881869ecf020c0408f669eeb064c7be8e250e663dd47a188da9eeb3dd444d4f7d8e563dd40c9808300fe020444d8f430312139c46d86bd1efa0ef43868893110206841948883112e1fac0ac835f07dd3df646d86bd0106064c040818909ce039c0c383b507aa22b47bc870d06ca225c44288790fc23dee09a834c9ef3020c04080e7030e0ed40c484e711b63dac35e870d0fd63dde44188809eeb0f840c9808300fe056c1dd8f750e563d647a6815906be030c06288a911720c8434582f71e520fba7bace250e92233a7b9c89b1ad7020c0408d511b5205746b54d51810602040af81631aa13dc61a186b29edf0c6420c4f6d837e105a7b5c0830102039c061818711520f541e788ad1d5222c27b4c7f510893d9e1e78419062a061a7b2c79f0f0d3d8e2e38efc9ec312e44494f5f890e128a7aec3d905660c6c0c34f5b8ff2218c3cb47f1904221c440545059e86226a072c7f10fe621fa00fc1930106008400f800d002a02040cf81890a0a0f740c380e51186069c449419f9136067c4614f599136066c44947d190d61f423efc8830fbd3d3644b8f4d11353d5e45888d30e72236a7aac20d0b293b361e68ecc8acb159433a4f53831a0bda77fc3431e493b3610482e30565283e2e186b29407280c507873b13c9282633886fe93530f6c313499f933e26a24f0c9e10e9a1cdc50449ed84560c3c76687b2935f05a41878eff0f49267e4cf89ae8fab0f5c4f6477b8ef61f527a8c8b10e9e233a7a7c6c90e413d360cb88b09e4706fc041807f1e453d2e041807f003a003406980d7074a05627a4c88310c93d1e46b874511613d1679d82308f73216c3dc4f43810602047a0c501031127b604186d506b926be4d7875113d93cfe3f7886990d621a279ec6950dfd27864f0873513d9267e39b8739133d3cb60418f2c9e771ee442d886c831b1f3c433418983120c640c64f3983523cde3c48f3590e61eaa799c66f0df53cc634c86fe9e5f1dec3f84f2d87960d5242fc69306721aca3bec77d10be199a795c54d0b293ca63f687cf90f21f3a793c6d50e491f5e3be87d7061d1ede43587b6906f220c41b4f258d1a1aca42cc85b10b13c8e1cf815887db1fac1f64f218d921bec13f86fe9e3f1b5433a4def9bde38841398d1a9e3b09d470d4f1b877e2c76360834a85731b2439142b7856e0c5c15c4b17963a12cc58b470583960862380c7050cd21c024a2c6cf06b524ee3478b28926b1a54381866f0ae915f634b87028aef24ec4a284b31269106e2bb866b0af9105e20d8311082d3c661a186910d6d3c5e188831704b53c566348cb90e6632ea789c69b0ae53c463b28f0f87a21c92786c34104b93c2e01d8eba9e130544783c07f00720242782c11102f20c7241fc33d036e0442205c40b07f60c723bcc779107d3c0e03f828708aa00ec0494f01862e104a3dfc33f0d710a86150830f0f7e3bfe43587da9dfb0d0c35c49a9941e279439f89a897ff19a43388494965b09e404947c190b61f0212fc20d0b2d096612c831304bd2ca61a186b681cb039c0728509089600a2593cb2716522cb42538b3097fb0d1435c4bf5868a1ada595cb2b17fa2ffc2538bf496572cac5fd84a917dd2cae25684b317d92c9e5928b2b09522c9a592c4ad09662c9277dc0810151164e10a854d0b253be634786b09def00c413280891deb0b5c3e3c78910e61f1a75dc07f1d753bce19984149de32a1454085a915053bbe3c6881d90a22072776c02f044a0172775c5d9089d3ba626386749dcf17643044ee5808a3b8e14c809e9dc3132c227408980f2022276fc21f1dbb010c02e4edb8d1a1ad204fc07b013d3b6600c80111daf09440384ed58682095a769c33d08311fd643887f49da318d42fb4ecf861e1f34766c8830fad3b2e1e682bc9d93011404f4ec7849601c2762c45108fd03061ee86c901813b0e3c38ec190e21e4a75fc10706391e7e438879e9d7b212c414878e9d77114c04940c18a021d7439240b7816e030401441ed841a0c720f0c1e103da00a275cc3bb033e0fc2658c623181f08542cc4c09981e32c42d58c08981f16742d08c0e9d6f167463f4eb5841a164a759c20d1d6316fc2ca4eaf8b3a15242af4ead81d61282755c24f047a0c72754c32106c20fba753c5490b112c7e1908329163d) (ReplayFast.packedGroup 6 0x1e72400c873100120ce42d88328ccf21e4333480590f22012420c87910ed20c643c88308fc321e43f047bb91061eea414c82911211f9e41487e690432144447481590c620523fcc8630ff11f6e43887da900f21c441045d79086175a402c8410bad10ee403843a9007201421d4801900610ea3edc80108750c3e3ed830e8fb31f641875017828e024421f81269d93119403d8ec89e930f1c7a44f57891a3d5a507c343141d04a60418128824b020c092412b810604aa096c083025902b604080ac963f0cac58f41278106049a248c41d0921025603f8094812f01fc04b408f80fe023a2abc41f0aad029e04080a6812701fc049409180fe024249dc5c31275209e4288826a02b0c7408582ff01a132ee3848cbaa0271a9458240a582123f94126823b1ece02940e15011893610ec211880310e61fda807c2a50639214e4148852a01b0ab431340a59ece02041fc82e3063a014405250038212400a805c4092009402601e81f6a00b0134802500787f20aac1774fff80f23ffa802c04f0639400e80180d293db3e1402d832d13d9400e00b806ca00312ac02d4fff805a3ffa3c2c7e90f093ffe04387918f221fa4409847280ef094403ac075001601da7fec6e909c13fee0218f849fb703fc29481ae83fb010c7ed41f583fa00440fa40a98102014c15780a89ff30cf40684ff782f60c727fac25306391f7618787f30fb91e8643987a09e6b06bc40ccf3510313f9e2e885cf0a9a16626c0c037049607f2683c081099606047f34cf79b02341c09a8cf69b0304fc09c8d809a3b09b468e4ff38f021e2643987889fe314e42404fef83d209627f6c3eb1c653fae1f586e115953fa61368e2e9cef1b8473b4f8981063e227f3c127002e029a67dc143027633ea3e3c6d30e490b663e382d89fcb012c7f1c03500d93f8638c82b10c513f7e1ea83589fbb1e2443987811fb703fc02d4cf38282050c09d8cf29fb31ba45654fd7959a2b0439b8ac89fab14bc2704fd38cda19c4381876e9fa3114c2404fcf87c60b627e6c6e90bf120ee435883a8f971fa43e5482d801620b27e5c7730e061a343ba4fc98a761c5c3b948618d5e0c72333c8610ccd3f1e01c814b016203627e2c01903ed20b600c81f28f4f20b43d34fc387d62b1a7e0c0ff00bd1e0e07f81a880c3218c3c1805f80c2000402f4fbf8632104241fc0e7107d3ef63c687af035d3eee07984a29f73082415a4f958102142405384871f291ec63f487b0815702040554fb787c606aa7c0c53b1f013ed601b810f048e01da7d9c7170c513ec636783569f5f107c33a4fad867a10427d5c51709c13ea62298f089f4f14f42404fa5821201ba7d1c10b06393e862298f069f3f14dc2404f9d8fd21e427cdc3eb03553e660258efa8f5f21443d74f9790e620627cac05109453e4e2858f918a1a131c2514f8b80fe3e2a7c7c14109c13e360408f8b8096029a7c4c0b10996049a7c3c02d01113e16016805c8f4721443d14f818e2e142a7bfc6ef0dea19d27bdc2211ded3de67b580889eeb1ba413a81430bf23af40454f7387fa103418e4f6b9d7a17e23e4c8290f913a5629285270a263a527b3c17102ea0c727b0c2031d4d212e414884a9ebb0d040884f59889214227abc0ef09413c9e1eb8f269ea30e2c1848355007a078c05880289e931af439786150e151e4e3c988710efd3d1e7a388d29e47010472bc0891c3f1e24439878100b52026404843a9b4b02242388d678f221fa4409499f87aa0d52490c3d10825224e44988d7133e06fc0e081b91242226c44b80831ace22b408a8d949acf003400e8da4933f359c4cf8e25118614ac70f4da5870603426b5c8630f05359e22184811126267c46b85391c4a248446784010e5e1d0446d88d31e22254633486b491fb254447e836d11ed25461b7837d12a1267e44984071e5a1134221807f11ae22b44908d6b0366267c1b4836d1152228c145829103de18124cfc89b080e24842258083010236946b3899f02ce234c72b87630a1535ae46188d709b2225a4cfc4071242230c79688ad022a225c0dd8f6092433cb44568083037e06e444b889b06de04546d248bd856608543124893803e37120cfc00d002a0cf419d806c803f067c46b8f75003e064c1cf84171126007c0c9875f11023dca449c19f11ae224c00f81930ed63d9c44d48939eea35ac00f819f1126064c44088d7073e1d7c20b4893803e067c79188d69103112c28588bd0a0d007e0cf801f11ad211e7a48880834b21cc423401f803e064c4908f7f1ea2267c0c980830102112c0c4850701e6061c1ea83b509ce230c45888db115a06940d386c5112e224c386888b1e5e3daa4cfc72b1db6267a7a8c19f11ae3d444908083032602040c484ff1efe007c7ab8e250ece234c7c288929eaf1cac76d8f569ea3007c46d89210326020c04080e7030e0f5445686c5033e235c1da818909ce3d4438688811ef6220c44b87eb1ed53d463958d6d1ead3d0e04180811eb9248600f8921116238940cf88db0e723d644698d6d11ad248600f844b124222c47ac872b033e064c041807f11363d3446b83bb02b20e4c3b380c501860d7c45688d3117222a4195867d1d5224a679482f6803f3e040cf801f1252235c3ae8f789253064c00f8f43033e3d443ae85371ad624a27a8c19f11ae38946b68f5111a53e0600f81931e86)) (q (ReplayFast.packedGroup 6 0x102484f9005015e41fa8ccc16b014d465e0b58f8ca32b11547835193821a464617e80d0a1eb010c211495188aa43d2306c7270e420c444a846078c0e11043064f118d9213f4788518f899604a28c6c4fd1e2219c4756518b8052083c18e51898d961b342275187868a04428c2c3c70e15460e005801903f54606158917f82ea02aa8bec7750ee61a34594517b8d8a0d328bcc3cb06b145de0df8397082945d635e870aa2e71b846f34fdf823e3f7a3f8c45b08de1fc4278517188be11cc899809ea2df1764305516d8d921c927d5c4bf1f5545ae22e863908e545a638b862aa2cf010c8b2d0330c724494431516384f2025a8b0c13f224644b28afc52b0c7a11ba8aec4912141214601d8850a2b7176430251598f721f4a87dd0fb204d1ed611587b50abd455e2248608a2ab3abc3dac8310f69454e028840aa2a31aa479f83eea29f132c8a6c14b204d452e8a391499ace44b28a3c02d228b04fc04341fd9ad607f289cc02d2271450e22c853103fa416689084708eff41643bf5141828a05bc813513f848a09ec178513d82ee029a89dc177038944e604491378f1244dc4068470a26f010c3c3878b0fea35ac02d84af084544d620782f0a2671e74409513190163b0480e512f82ba0272896c52d08e1449e3229126a25740cc2ea8802a253202c2375127805e3b7443191218f0a204a435c459224221aa892c7f9101d424e2ec82ad0152424c30451239ace021a890c043010e1e1c3c587f51ad610942d28ffa9d7b00b42fb8ebd0111447e6b38088a23b130c40047c59d821f1288dcec122154466265818ea22f176431451078d3a441a88ac0af0639444e10d82eaa223403c0c1c183014d443e00b80d6a21b1f74437510b808a119404e48038ff2200a884c79d2175441e0f78308a1db03fc87651058e2e1892881cf8b07b23e62880c299014142de09590b7024d3b8e2358ee2a1ff0c9435450fd86360ad236ac6d507ae1c8a87dc3d5025543e60c08f8aa1ef210437550f58502024a879d071217643c63ce881ea1df129c21150ed808242fa875c2110aa60742872c04b201e223c87250e982f605fc44790e7863a43960868fe4a1c303cc2524ed18baa3b427fac23f1fe9119e23387daa1b7012c86d90e0a01f029c8078efaa1c70abc158831ca1c3012c81650df895606a286ec183030a0c7286dc0a71df60434082900f87b2403a246c48d094541c628c9070a1b302c409550d7a1a607f2828c1fd0086118424d9050a1ab113c09586d706ad434e3c08789204943460f28028a19f0c440c550cd82be131408b50cb80a2014c18e503388c640ca7fbc17f1fed4326596812ca18f2cb428750c58986057482b8116a187043480250c1803207e285fc1630a3e42ec0d490bd8f5e1e6285dc46902c6027285cc04508ca0574098809d1d86021a770c5d901063b8285bc3d51f613b761128edca16b0cdc08850b380660242858c4551e1142be22a82870076025a856c265011142463499090a1570cec12b50a988d2059c050469f81a21a7c06950a782ee3e32852c0a91ece3e32851c335061110862318583084142862ee85db0ce932ee3528cbaa13f0344069869f06114276084902ca137109484cc2970afe189a40dc7f91035425e24d8422a12b007406950939e56189a02cd04d0f260162848c3390d69423e059849081b710947ad8ec881ab036c00780d4a11b133433a4ff39fe602227ffcfff055a02a40ba81711ece3aac20482eea11720e4418855ea11305ac823508787a63ec2842c5d904f61822841cec31d91420602581b102ea05c483fc88f00d9406e13d901aa0fb1b74302507b8eee1dd483cc6c90e5141de1eb86d50e5115962b58564a0eb0a5c16b5073814e014418e504d88d6413280dc03704860bac80382f1054e3afc80d5071897e137a75fc10f1d7d415625f9054a0df3e74043506d8fea1092835c56d0c1141a62799067904e1fea2d8c5b303ae16c2832c7f70f12021a831c6970dfd412e01d8279011d3e067c087172095418638b8506a0bf1b647ef505d863a416e07680f100514166760809ca0af1e8c3cc809ca0ab144c26f505381b2034c34e81ef066e0c22828c77f0fea108a827d00500d941360208ee2a09711243124557839a155a824c40f038d411e0a29026a08b19c4251504384a20bba820c2a906ad40fe0a29014a07b130c08c47e58fca222a81dc5f9207310e42704eb7828a3ada2bac5b50a9a15d281bc107111d405601e9014a06b130c3ed50338b061092818c8530ff940b601b902ca05f010402d502d848601b2815c109038d40a63f2834aa04f02c4093500b87f2402a812c02d010d3f8e0848fe2a0470ab477d50219d560bba80fc49b11054076020809ca037402c036501984da3e1a7d1c1031f45159e2c785ca8aaf159c2c585569fff0ab40554f058082027a75bc0b101a53aa62858b2d8daa0f5c1ab4b2585323b224f6c0090139224601180d0911f08ec126831c91070114211487980821e1c760809e90ef00b44f6487381ce3c12438c0eb1f4521ae22c8ffe90c71164239485b84d63472428c07f1659210e25c8b24823701f408d411980fa04623f9c59f1d6d045e03e8116814301ec050409b80f6026a04ec07b01391fa61db8ea8810f01e4043408b80f2022a046c07901191f963f987e4861f21ac187479d8fd2) (ReplayFast.packedGroup 6 0xd1435a4d67a486359c9295003806a400a961c45f235d470622f91c089eb4a6427a52c188a2120295fc0b90051478e75582f088b7116c8f152bd808242ea95dc4bf09c13ebe20e8faea573052c68352b78d221ac295ac45d0c6611ca89cc4592271444e14b9112a56712fc23087daa083133c0559041252d4ac6313862b07ba1784957c5010e4945062659140a55b35ac40791aea46b010c84b5131844a00bc91a505f88be44c489641238246417a955c0b102594aa622f912c884f126c02285d508d601ec25f8513101210ec400879d104e1fdc27884270c32027a953c07b008a44aa233c4bf08cd17de2ea862f0bed4a963228862a547012c81152a184ca023294fc04b1f1a46ac7cc529d836e47da94dc391210d4a661e186c506961f94385418da502063487f52978162049284bc461212d4a56310844ea5271a0436085ed0dd54a4634482f699ef020c03f8cf399e633da753c2050c263a9a1bbc3770be61baa440c44b110206dc285528f8cf616b4946c32f0d51443606f910ca517113404088bd056d4a263ef8b1ca50f0c040fd5151864e16bc33f874f22a14a1633c85af0d514a0e34282f6a50319fc17a527f866649f634c8308a4f71da419f8edaa4f31a34358527787b61c9a93ac6bd0e1949ce1d6927187a60d72937c68d1e4141fe0b9817920fd49b67bb870aa4d71a3c5fa409b826a026a30fc46b0c3d489e1ed916c9ecb130c9138f650115280e362870c93c3278450150d3805a0104869805ca4cf1a4c9335269879e1052933c3390d6d499619c86930611426e232909a93d31c9431249bfa4ca27a426d89bea4cb499426b84d91391499648384d51239498e20e91f4918723144618028a4c30cfc3b18920a02f05ac80b8017014d46ae1ec806f00e246ac08682090639497e38d81790a1549767ad9032a4b72ff477e807490571e74415525986820c7292bcf6317fa01b292ac39b082d494e09f808aa4a3453c740524f84c63f3a856c03121590bee17d824903e549360a58f0685bb098c16e47c58f8a0b5a925c03b0506024a924c3e302823f6a890c0432242218a923c59f14d9187e30f809ea48b011481952438a6211ba920c0f9035d48fe097808aa47b111c014523b89362b9a91cc7091d1d1dfe3bf805a9f8b042403a48538162411c266869f092a034a3cdc00b1f89187e3cd88530c3d3b760178edca46f15342c8520782b61e2490381c2a46b117c02084732243448402e443790c644847fd40a180663aea04dc15d03561eac3d487a11d82028404d84370012045a919c155011d48c60a08fb6a45f0c040f9522d829a341a915c237039607ca914c0af020a035a913c139022d4896777808aa447090c17852218ae215a433a5157887e455a90fc32505f1487637485d51ed5486e1e087dca02b00f418081f90046072c80a5219873a1c0223ac45d0c6611d2441c4651105485e2b68455050e3b9a84dc0451d821fd484d809ea42b0c0c33a521388aa0a2404a42dd87c60b72884d01f008a44243ff521188a62142211c043093641a4211520f898604d408b520d8282146425f8ffc91071fd47608045110602748dfc497237d482e0218424a41309b40445207825e021a86bc02d027e435a902c0a7038e01440298f72a40703cc250506f89c241bc40f447b88a214dc23d52018dee181a8dcd1b9011547fe22990b2987330e425b8c2aa3fb0f448fb51fb8456456417c51f986ae04aa8fbc33d082947d607584a2a3e70c641888110a3e320c443351ef947e28cc2548a34a0b3416402d51ed901e11c2860c00b2181395e020802d1cad47ae51f84b3146d47a6212912508e5479e22c912ca3cb008c0fc51e38a4211c28f0d0c100d9443e01a910f00d9477e1b18a9aa3bb125c8edc4651105476622f847080c301843c551d784de02328eac6970df5474e2808c7d87ba1c9a064c0c9017600a2613c4a110852fae0e58445089600dc027802897cf31f45f585a317cd309613d916e9847309461185a9184d3f7e72682751c5934de22d851b08e130861348f1d1c41306660c8c1b9fbe34da60ccc171e3a346a60bce071a61305660a8c2118320d8460f4c15982a306c1b48c16982b0d941b98c14a2f3101c0e2517194ce16bc57c4fdf84da381a72ccfdf22f2071a696c04522e109c61388d2c9bfb09d41398dfc9c0f381c72c826f1c05381e13482651c0d34de68a8d371a33098c68c51d181da00a28e7c045013511de22d8476a39b117c2394d1584da099c1358d14a1ff19fc87f4d1390d2215a64cc5a71769321e3ef887498fb16bc2d28c7c990b010402e427184e2344a641c03d01a1313605780d0979b3b047644b27989a2e4408a8bcc90872c9c4218c83095e12ac6434c83990a12d464c4843896e210c2588c82a39716dc7955115807a445406951c9a00a01ca5f2cbe5239231dc2d68c7ea39316ac2d78c7897cb2fa45f585a917c9471e3298862a38b175422e87daa387193423a51c1901a44b28dfc15b0a1146f64f68116a37704e42618116a3733bbc26f51b7897e116c40051b5808a10928d9c3d9056946c62298090a35f149423851ad88a611fa8d5c0f101ce01ba8d4c04f05653b56037807104123b528d3c03312a1469638484f4a3470d0412d4f6b9ed602328d0c40305d9467e265816f0a11467675f907ea337042401a83f90806))) (q (q (ReplayFast.packedGroup 6 0x1e2c7608d6b190a444c78253f3827233129f8c15b2235469623584c502ce46929f7c1632215430e01a8071218601d29f6c2eb05e20f3420591f6a7d7424435a868f03f14fa618e91d905de4f9e1e88628a7cb0a4c17551d9854e4762888d111062a0c4487251c18f1247029f1c14d204d4f8629b8482a7bf056c88551d985560c72817cec90c2646d280eceab05d50ffe1ff82ee8f0b1e148174fdd808204fc7ee8086833b02243c4880d0f0e3b0422f8f23203a06748ec53dd807a0c049d6922f0046073478980d8a7b7341c6ce53d9a60a1fd43c3533b80a64cea9ebc40505d1065622f880d1016203c3c48ec11ad6409480e8195205d4f5607c93328e7f1c1c7eb87390e7e2bc29d8d3b120854f4e0a481c2a7a341ec8be8b290cd21ca29e7c4d1089d4f2631993c8a79b10c423f4e978e564f243218e96a797204495a53c98c5e18c474c53c7896e2c2a9e2d00b20594f0e8ea80d88eff01043bf536f86024dba9e0c023002203629dfc43909b94ef621f847ea77718c43708b06a6df4dbc91753b98c6248729d5c53927554ede29c8482a76b10a403bc10900ed4ece8059222a7630bac2018292a747100c9d153af885601d29d6c27725bd21de23580410f0e1e2c7608d6b013a027c43b805aa75705cc24081c7087e03ac28453a988624e9298dc27726354e9e21493a58a7a120a9d1c27705e148760a1921c90ef037c1e2829b10ed4e86109918aa73f10f42405355827e3f563708fd4a6670c04999501582a64052243d349093e19b424393552452054c1845001a60a010c80050df894e437a83ac21b20e94aee28c92baa73b101c3b9539b80964bfc8525367815e4d9a7b5c6e11ed54e661f581aea72f107c0e68028a72b08542cb5393908e1c2a77acef524114e1e199831c9bf309946fc5233807648ca80bd387202d4e465ff857ca71f034406a856f271b02cc24a538b8c46172a9c4c42d15a94e1e0059198a70b029c00b80d10666070a9c1c2ff01a94e0633884a30a1d117629291c50c661174894537fa24a425a919c28324654df60549181066641ca9bdcff51d7e01d29bcc6e90276138297fc037021e4bfa9bbc20904ad4dd61e68412a6e70f3415a4f358a3248340a08f34a19b1e8486653718c6a390a99ec15706024cf49b7c02319054db62ea84630fb54dae2ea846310014da618081570076035406c80f90046017c10d933ca6cf02c40c5535d80764d728e2c07d238940ee13586e9028240ea9b2c1f90046036286cc14b21b1422e2a4908b0b1107f60fe880ea6c712fc92e534b821a4d2a8e2c4c3238943f618c90fca6c30f3c1cd8410a6bf0dcc0c6535d85064d5a9adc005241d4d6632088d0a6af055c0475355806a041405780d2a6a7091c11b831ca6a30534095534f89364ce29a6c0e706394d2e17f8c829f9f09ac7e75349820a02bc07b4ea18c82194c750534787a60ad29a2c02303e54d0e0998fb6a68309ac7e644df898604d426f452387d6148c0d5533f80fa130c92191c510154cf6141922ea677163c382533982be131427953378fc21f6299ac0b10296034a999c0b1029a320a955c4cb25554cc61e78410a65f052c94b532d8282146490688191f6d4cae09e81aaa65314bc1f381aaa64f012c2185325855202ac1e782eca1a307c48684af795ee2be42d18afaa6474aac0ac53219dde02320c1c05103054c7e261813909c14c6e180815326354c7621788b6a637100c1d95319887e1124305500f80a6403a98bc2a901554c2e13d930a9bbf050c6ef5315890e1252989c2a902ea02b2988c403081e38ca985d30b054a0aa4987d073261b102412782f0a6173bec05582eb00a205d4755530982123f9288fd11f08e54c1e2158070a0e304fc838530588c643d2888c04b22210466262815f023135f609c8d7ca607029c0bd900ea603060405352ff848e01b297ec0b1029a00f418080d8a11b133c84644778a4211da97dc17701554be6009802703e54bde34e8308a5eb19a43378578a0e73d9c83952f3855a176480690230c520bac17680ab01e20f7419d81eca5e303cc18e52ef8756047c1d952ed8dee45b2975c6950af14ba61ff82f0a5cf10a476252e5820a3f92971c6370e122c22970d2b310154a9e23192a690a70514429521d84ea4872862c135218940d603e903486ef1a041bb515185a645427b2c1391ec9108e2308422a2131194884486b805a21aa8afc45d22bd3dd603c8f749daf10a476b418d864a06324dfc12f137d497e29d925ea50b1d04942501f88ca407a610c35f184137f61368dfc9e3b09b478e5193806a464a8bbc33322ed41ae13d906a9db310a476c52c988aa4b2294ec3cf25393a9e2ce8ea6a45300d49145281864a4a02915c037245546d623291b494070f0c501521f8cfe487a04ac4530129461e0759186a2f70f0c8bd4f618b423d8293fc39924fd155e2ef8556941f1a3c50752df860207d296ecb0d159a1d1458752db88060bc2763c0371d8d4b66073818ea5af14e496052d5849601d2969c4bf09e54b462288ee69d6f00d40848eb6935326a431252cf8a9a16e475a522f807a48ba966c45924154b2e0a4835102da049281bd2cb00de40dc03852cb809e013475f888f00e94b261448092a4bb147c24d846109e53e9601a8fa49dcb0114232925d1dc946ce7c691b31f314b1e2b681f6a58b) (ReplayFast.packedGroup 6 0x40ae052804b25fe51f27adc14321c906466b18297179a1e1c0b99031090610a422881911ce7042401a8153289e4ffc0e4840128fa4ddc8274191852e04240c892eb1eb600d408494791ce53d6e0e381c902b604bc0a291cf011a1e5400280310f4246ec6c64e73821239cc1048257067648fc0e44e738212513c01a91a883230424a27819128fa091ca3b41918212513c01a909d0486005c027804d200a402c15e903f05fe071c06b834703222ffc2be8fc9256d05ce8188451087e40ac91d8e73021200d4a278173028a02c475b81c90d3e03448fc8333061105ce084944f1aea0a5c6dc947b1d0205cc28484971d923d6c8ed4173806a04246ba8143052e056c0b991cf0f2a1e243d090e52376383c0029353011a51dc13093f4a477429c7c681711d021294289923aa05711448188483085240ac6ba90a7232e3e340b88e81094a36e4289849b0272054c5ce502b9d0e0a5ca4084032906473c0ad902aa9071e5c3fc92451d1a0a9c1558ebf27fd520614b8e611d921e543c490ad1c1e04240a981c9080251f2a3fc4a30ce61652818c4531a3d187692290310c3946fe21f91cf237e476aa3ed44f006e413c10490730565187631785830baa118c30e547b8986144c0b39068a8f3402c171806ca8ef00dc8d4d1a900d951d66d38e5d02ce35a2117c323045d3cce34a8f330af5381e007801700e137f66fe8e06802300640088070a8e7512c15a544f879a0f640e34f15a8ea3c54a39944ea8eb1cd439e872f18d951ce3a787390e8a32f2a38c04519e151be139826d1bfd1f163e2809ea6ff00d442950f3a0e204fc879881f00023e748a25351899e4d4292ed37f08e1419e84b906724b947b63fc91eca8db146c2389125203d51ae991918ea2531904760912890ef1e1c760904d10ed51a60a78d06a8cf055c7835465a60206048958053268e02aaa31c5d50c6a4d02a30c1810a1540ee296864d248620347cb81a52075517e37b916ea59300cc964545d82724092a2dc7df069540e6016808c8aa708442a985948bf7022c3c7878d1096207481c85faa0d311a424d906923b551662d790fea8af0cfc34794558eda1ad29afc1c123ee105c1e682eaa2b31d149af422f85ea45641175453a8a609a41328e04a8a739541378dfea3f302c49a5808317fe00dc80291f90196041418e9353039607e4014869b1f5d47e60588bff0d3e4ccc24a848923f151465df8bbb0e6e2e92943c03d250d03a607380e9014d513e3968acaa89b1cfc57a51d183a2474418e544b9df60f6405354498d8a0d2aa23c4f9089d067609c8086832b00b40ca826103394e662979398a2c700ec8b1544594d6298c1658a5c8543176471e40e181c20a82909c1552425510e24d88bea87f50fc57f85a714d551065808a6d0b4a2c12a1fc5a30b5e29a2a1ec285075550ee09081589b030a142b68d80a87300f4145543782ae025aa1ac0392591444e326912083332a6c55583691595065622f802d032a444c2388199204927b622f89ed285d50ce3ca8ec110163e5c22f807b0a5a04d42619243100217a427054319d8250be40592a8a383470404549ed9d821e7c4f6511ba2361e1a889c02d08be444aa16c459229524a61b089290fd150ae07f8a18a853034c19b80d8a84f0c4c18b8414a6a302c41a993509ff71a7433a41fd83fa37223abc6e507ce1d5a0fec5b31ff600e44a88e35284e37c40178e3b03fa4ad2a13c03912a2412c0a58e3b08c618cc99f8d98a84702c40ac4ffb9ff6508c68f4ffba1ae3482448c02d060200f40218ffb00b6086c07c8891245d04ce01c8132a80b09142b69404a25314b48944f6b8c623daaa12c4cb03021422a11c463229550861a4812ca82f118c24d92350e124c4e3fd882709e14a8e2658181024d475e22a82810072024a895c1812555444605893509fab130c09a8fd4a1d3010c86dc4632255420625f8803900648d22d9c0a519a51316197822a890f12fc21140a5a1b60292126c7790b65029605292a31c7902962629111006a012c9899309014a223c1269081090d439601891d6898b00d402594171f323e3476b82a50552056c87290e9030638e471b8dc9098a3662a0bc04b1df600d402582a50552439c128888f0856505a262c4c52813126c92e906708414d5e6f882731a3d4ce64a781d912b503ae07584a4a5d709d41398e04a5d3389c1378df0904b09fc974413384fa4d5a08bc49b02be4ce42628133104620943d087f92812045a29ac41f087a111c30592eb0c1111be29a846ea7f334d40998d0a9afb04fc6be53d3827e4fe2972c16b27a528263368a08a1cf4b94873541f815e427aa0ed2630a0d506e073818aa83304b4093814906ad505e082806ea82b04b40938387071e0bc2a09c66b0bc531ee29b92c097d3054c18083a897cf2f9c63f8c7b0b4e2fa2a08c69b092a19cc2bc5119a23204aaa07c3a101ad50361208235063927b60ae89ed241d502e22c8470a813002484b5407a316084c18e54038626500aa02c6070c123b9c17882eb0bb649ec60785caa8070c4415e52db84a209fc96d54018862120a6acc13f028635629ffc153080607229fec39f05e14f163728faaa26f116489b519b82124f148cd53fb87960bba9fcc1391afd4fde09c8d86a75f04249d753f580da402c17841a3827e470404341998332068c3bf51138f0e)) (q (ReplayFast.packedGroup 6 0x80c3f483b70fae08c455383f101f64f1a511c2bf08da2b642cd8b070072114c048857516163a8c43688590cba183c4378f2f249a3aec099921115fa2a5c16f8c0f165219ac55b87e9076e2a9c1f783f101860c2451183110336443257ec3e10c1e2c1c15f82970c2a0bbc587823d049e2cb42cc8ab70cd61fa4a374ad98aea2c2c01c845301223aec15f8b0715b229bc16f82e5152e2b2c195874f23f616a42d18afd160615347aa51fb960e11b46e68b03041a3a8c43688590cba183c2cb4ea38d5243fc33e8aa7019e2b8a6e6c2050c263a8a56ccb070aea2c2c01c84530122493475d813324220afc7d4846d00fe086c19785af15b22c0c1018b29156e37341708a970c260efc751872b0e6a1d345878af307a2105418a91d181c2295c6e885429d47197442b883b10d2162433186a89b9b04cc01c8453249a086c03f8fa924223aec048857516162b645818b070b5e2b2c177874f1d46393c3bb85371b9a39146ce8e2d02be44368e88a569d472c1c5858acb0e9e0f6c1558b0f0ee218447514b2986aa0f4c9fd4ad9965243ac197821b11b20afc2368b0715b20c6c1898317042e08541aa80b700522a5c1778efb156e288c05e83bf082a061c553872b14ae4434a2c4ad98b2a16bc6fb866b0a9a2bf40ec8aa706120ccc56c4b29857e11b40ff8201152e0b845838ad995961d3c2d78f2b0b2e2bf43078c87251d15d62ba8ad8927707646fb4575a42204cc9328aa7057e15d42e091fb0d122bf22bad2110266499455380391d76254415f8fa908da15d453782df05ca2c1c54b8acb06422ca4581861312762bf42ce8ea7107220dc3e78855252219741f38de496533d543358b288aeb51e42ba8afd0b562c1a2bac68f0aea2c0c2d28b06a8f349945538df703b2106c57e51fb8b36171c2e085bb14de2bf4581832303b2080c8fd53c78186288a6e8c453249a00e40998355156e23640488ebb24223ea403f8b071fa211fc29b93c715963744719873d0e9e2c3c58594470da23d8c391862105dd4f1e17082e522ee47dc20a8a9714de2a9c511831f067e080406f8b0b243621bca2c873509622c3c27e8aea9ba30d8455380c324ca288c585819b0e9e37428e8c453249a00e41af8355156e02449088fa923a24f1c56551d19d76484415f835f00fe0b841728a9714de08041df80e101e2474477d818928ef14dc7e840e1960e062c0c38fd1013214dc28084ff24d24a745878aeb063e288c30a80e0a78f0d7c1b08aa7019e030c9328ae3278e288a8e8c8d906be0c5418d80f1082a4744565866b06c251be1848aa6a8db0d541ab80b1099e4352a27c31706220952a24c28d1d75502e88591332815434e11290d2a0cb00b483291b4a7eb18a431282150b2941460169050a6ef1f7c9a451cda24a473277bc0431ded122e245848902554d8622a924ca527052c8575079855e3fda7a9c83b10ad321e689865c81cb1d241b283ef01ca4a4a1a6c6c10dd6321c1a644a18cde19c4250831b0b313cfe19a927c8c47188c2c94ca5866a0c724b9c3db20f1257e0f39264929b1cf465249418cfe3d4c87f492f87de3cfc87f492b9256253449782c51281253616782c112e524ae4af892b0592253285dc3130636044222dc45b226642ea23bd0bb226611da126c24d0ff93b7e0178edea07f087c1148df69843308481f4f158e0e3c5299dc23926753a5e3248e969d431934750535383664d8287dc0b121f54d261e19448a64b01349a452858d224c52246c32f250903be077848ca1ab020c86a52ff8da2113a92ecc4724ee328a92dc529237148fe05890fb23f144a622c9129164948ee0169137204946a6022871701b718a431282970afe036a8a9c45f28d9444e23080432203146c92e50a788d201ec3ed50a38152460483950839dca39c282cc5371c5540d623590350f0e45140008005218940fe78e8e2ea06f45046d750318296023a815c7a502d140760a8904a9fcb408c02882ad264a40727c6d0230152454a7bdc21f22253bde22c90589ce70a1c3044e6f885211fa732c9a90565396631289a90f8d37e65ff906298ff18ec14c8f7a98e70a648414c7188d644024d7c3c5135d30d60ef90a2982b09b46fc4bc99aa2035a591c2d314b506465418a870bda2a020b9c3a907661b3c1ae41718212054c0e1407782e211e429e807724b614e4228843f032202940b98b2317923a2c74386311d120aac01a9036979338fc24d86430d4a35d4639947b21c2411c6dc4b239d0239fc3218e8482e714f492d8539021205cc63f84b11645064629e8539032115f62be8e871d1e19447304191a4b606442be8173093639fc5e48e848afb15f472f86431cc92f263528c7e8afb192c3238e8a8323496c7438e8f1cc21a943288c7e80ef114471d817108f214e429e845300ee06446a18d3b1a5e192c24d8172832305c423c853908a2114c21f81911cba04247d2849b00ea012c027804d0496094c18e84a528de0f341ec81c3208e054ca3a8295179106460b884790a7214f414b81911d0a192c08480750436092c77b8e0c8323126c0b884790a7214f40b9864b1c7d05ce7d2804d094a31c20b8c1732062120c214845108a6064485391971f1a05c4252804b2896029485381091fca39cc8158209052a4bac839833b06860cd40e4884317fe15f472c8c150eee39bc73b849b1869) (ReplayFast.packedGroup 6 0x2cb47d88bcb161e08643148c01066e10448fb80cb0c521644152876f281a0cdc981818f09ce13fc5ce89db126e136c4e349378cf224e4254893713862734387896c927327744b7893913aa1c3e197870e854b1044a0685bb21860442091c33707960d5c18e8b3708221b5c5968fb101862abc09191f717963cb406582e104260a94587818f087a182ca0e876d09fe2e744ab89db9396276c2548a0c92af23545d1895713860df42f88e2e974712a445f4b9d921a2424254891a967b09d437485fa966f06dc0dd8aaf87962abc8138354955f11145574b35966a2cdc5ce84ef17512cde27684eb17452cd659b8b3509d22cf26e6c053014d371e0168da49b3f014c15280ac994f02e406380cb161e230c45d9263094e22fa643c66906ad301e6028a3709aa28ca602ca4115c6135c5794c039806398c3198e5a980719349b84c018b3616425f1cae115d212a45824bd796b22d8c26a8b569797072c18e4b29a1a24bda58ec337063a082c1038b0f818e4afa531c20b14c52bf63f08b1c95d7092c7e24ad990c644948ed4ac582124dfa55cc02d1fb91886224850f1eb218841ed85370e4517a62f492ba9567149c370931e95631b847d54aaf887e51b231cc045206618e48e64aa988ca476c8d484970892418206dc04508ca036a552c6b11df21a343024aa1a28e04fc7de4a9f88be0574a19809c9537058c6384a8d809602a40378071289603a492c4a8b83ce3cfa531c2070051211e33d85a90d511c3e30a8735078e1aa4423870e94c31b443904a5788a2182a511c0811dd5251638d83d90a1512960538051094919fe33f90ff21ee219a06ec0dd128a1ba401c895108a6493406e89451f52288c2298d9f0dca394ca3b84811c8e144408bc461022d288e3748dce928b04cc7d48dc70266114c9268d97007204cc06e89511c5e114c048812f09861b842948e3328ee38ac0af8461269e419c4118009219924ee2d5893a8aa315440e849358ce619bc268481b903648d2494c46121011b365ea8bcb0c2a2f5a2aac02703a219cc3378555279d1b2e339866b0929178e2d2859d17c516f62d28c0484bf097c2de8c030b3e301a2dec5ad0b4e329a250cc870d51097e2d785a30b52300207acd130d510376229924d007204cc4a8807f01ba251407a825f094115d62de8f5489431c0415f84a10aea1c0c51188d5231115d6346869915491286380872b0642128438186950d1a2ad457d87e906c23ca494844a18e021cac35d84a1076e1fa41b0945b0fd51286457918887bf1844250425f81ea0f84099803912a21c043958453249a25140489211057e01fc12f82ef0aea178c1ef8a6128b2219c3e7921f03b22abc34a87030cde15ea2f1c9450aea0cac2f183b7077a2a6455c86990d921c0a2f1c7010e5611b43658a5f115616bc36687030cda19dc33586a910da216432e860f0bc61204227853709a11b3645591888d971a8c380872b08da030c34c87030cde1aec36686cb0d92113c23f801b11ba2284036857b0b5e10c42e584a110ab183c60745758e021cac55988d107be2a8c34c91890e050f7e19583de84bf03d4195813300722544380872b08a649344a29211057e3cfc12f8ab307be2a8a12fd21102663cfc07a832b00722544380872b08a649344a282bf04be166c2d48935155e2a7c1efc67f1251097e90881331e7e00e475d82df01ea0cac4a887010e56114c9268945057e11b412f83df0eba1b2424187030b7e19dc354886f1e5e15d43f48a8b1b9a2a822baca8d1b9a2ac21efc32b07be15d44a083611572185454645759516185455443df8cba215c42a88691eee1aa487f866115164614554425f826603d41f0803912a21c04351825f0eea04cc01c89510e0214dc9088f3f1d760b7c07a83e108a649344a28fa908fe10c4052818907be223c9c8922884bf2bac38040f5826600e44a887010e56114c75d9211057e11b407a82df05ca3cfc5478ac7153615d4564832514ae43fc6e6886d158a216432e860f0c2a2b343ae84830b7e097a52bc59b0b5224d4561457594461c0207ac133007225443808453249a251475d921108da15d407a831f065e0c8c93e8aa50ed22a6a2bac7010e560afc5318a6b14c21d7c170876914e2297453683c30d8a1854250859b0b5224d453340f5826600e44a887010e56114c92689450122484415f8fa900fe15d45638aab05de295c56485af15b221947bb80f515d71d747e840f5958e22cc395846d159a1dd41e186c50a6e12843088ac521d6280c07a8abf09de292c0c483d901464d9c01440f59eae00a407a84a495b316bca2c86a9153619f40678abc94af1c042298a238ece12022bac1330072254438084530ed61202250c70b0cba03ee42c888881c3015c08840dd8072114c9268ebb02660afc7d4857516162c1c07080dd0e561cd43a7874d161e2b2c5798b2d07a20b841728ab7082a2a5c53783bf062a08048e840e186560cbc56582e514dd037656c8b0708a6166c2ba8b0b007202449268ebb02660afc7d4846d1d46219443688590cba183c07d8acb05c20b9454b8a6f1652373430a8201156e2c0c58783bf07a21f5c06e80e114ae3744071872909422baa07dc2bf08da2b642cd8b070072114c048857516163a8c43688590cba21bc79787b910ca3aec0998a231606184c3088a97161e0b7c5968a6f156e)))) (q (q (q (ReplayFast.packedGroup 6 0x22d257fc1351aa522d605c8b01116a04bc1fd8123066e0bac1e6938715fe084c0e08109171e2c3a4e6cb01025e048c063808f139a3aaa5a5cb011696172c932900921222e260e5840a9697302c580c12f16022d2c1fd8f0708a604242164b4b866e441c091825b07f62c040e083f9036e103c5a582e5116a04248488b89180204ec19b8cfd17520c72600c3fb04b634d49c38ba98b9624dc5c7d39f08592e26580812307f206dc5a5810904c203e40a18139198e4e1c0168d9f1e46354a5a5c12f252d2c060978123160210fc5a580b902552d2e5808441087a0b9445a812f04b60cdc6798ba320964bdc18492650cd6172c49b93e90b312c9e587806502212c0609788fd137f3c1c67948fd825e048c19b80b91e0e27345809386916b22d40e08cf6916b22d4041807f066e33cc20788fd24fa09ec90c48fd819626fa45ac08300fe032c45a8cf3038226fa45ac33707f61134221808300fe49f445a85df0ed601ac9af48b599e6103c38092c120d623f21fdc8b507f52c0694b81b7201e061a49ccb5716ea0db45cd43fb92721a74061869304b6048c1fd83f9036e4a5c5938b0114612c9e75585d087f72e2406180b9018e24e434e86930d32096c0918337164e0fec5a3cb4702212c9e241929d23ee4a5c18b83d118020b942e88b271e0e0a042208ba327d22e3a593d1f707a20f8407c89cd17522c9c5a54b8992721a7406380c30d26048c5c485d105ca3aac600c08f18012e260e083371712037408881c1168e0fec2a24b8984b6070406180b902460cdc0888b27814a061c94b8b26968f223c8614b27981228c249cc337168e103c84881c1090604241fc80b9018e24e4184827b181a4e1c0e5931d046a07dc594821305d524e619b8309168e103c8488c0d07f202e4063893905c20b8c9c381cb042607dc9cb857292732d1c2078701066e0c248488c0d0246030c0db92970382120c08483f904b6032c07c893918464e1c49b8b27088e18a249cd04b0b2650346cf82eb04c224e467e8d3502762e22611cc0d0c562c9e8258b271fbe4e1c6cf89399272337a593ccfd1a8e35249e48b26981b09142e885cf03de302a277caf515ce13bc5284c0b93c20baa604cc0927f233f2604cc091b6204f46c24c09826e04c46ee4b47968e048c06191f7066e0c248258c01939a28c25e5c6e51cee38ba5d5cbbd17821cd45e24ba9a8a22eac3a3872f17512eae5e0874d174d2e2e13a8e3a97132e245c984d517152e8e5d18ddd026a36c25d1c141027636125c7ce4f28a23a5c7264b4b9bda33a46a58aa10a2214b42418e98968f0cdc1848b47048604425a3c3fb218642d2580cdb7027639c257fd04b15fd096e2cd926704b52bfe679900f13692bde5c88b43120a169449b8b8e93cb2e4c5b9836d16a925b64b68997168e168c5a449978b5e32624b6cb4b177616945db49658c164c648ae4187879e061a47ec10908690dae47e8965132e0dac48e47f380ca177a248c4910db619d22c9c3d1270d096e4f2825b12da0bac3f981ef22e2164a557c0b9272e16524f2c59312da2784a1f45978b4e2bfa2c9c96d0b2e27842c9825e93c30f3410a93868b27165c4b6859b066e164ca2049d78b4a2c022c9d1d90b25061e4da8186939b0f3c1fc929719e5177e0e081108b2f165c4b682ea8b2f25b43f9825b0b360cdc0f788c713ea097c49b85950b2e177c9f4496d84b6090c85a825b03d61fcc19b83f903da2bda3f9c25b0b360cdc3f9824312da0fe40f68431155d25b63f9825b048642d23f9c9d70fe6156412d89cd03c60b8412f8957161e24dc032938700aa0f3c05549578ab225b44ab49cd84b600f412d855903ee072c4e693ec93bb09d471349cd8fe615641fc89cd087a097c4edc937270d275e56b85ad14c927362ac8be50b3615da3f9c559018625bc5f284430b3633dc2bbc1c10212120421a425b866e4bdc932857704be15dc93f825b0886030c19b92f7118e1134184866924ca166c09182e305ca189c4e6888f13ae07042078481086a1fcc39189e1110238cc74a88fd193d275e67b8896939b166c78b806b155d15de12d833725ee231c22683090cd619b4932859b0aee0b8c0f693e71d6915de06180cb12de33dc0e085770b5a27944e284a70946275a4b7c9190b5a23ca12dc337061219ac061927f24ca4bdc2cd812312de4e1c20583d113ba096c2ca89db139a315c5d58ca9195632b41b58b378e5a38ca4e6c9cd15f5276e4ed8e33166e16849234b37960216b4605872d1819096e19b83090cd6499497b859b04b616540358ad3955e31e463a85a318ed2abe3f98ad293bb0cdc93292f70b362774172825b00d6308a4eec337061219ac93292f70b36165412f496f866e030c05c80c724fe499497b896f14c624dc12f49db93b60db41be8b410b5a2df24edc9db06d62d342d68bc093b731642d08be0939b169c53349b5a23204924d9cbb116f20db45ad4937842224da4b7c31712de07b4447859b086226cc3f989b492df097c10a8447087a18142de496d8b5a16a44a14957928e28142d589f48b7b3c1c9f24123866e0f2c0918c870611097e12f8c09195e16f465449399cae35ca49bc217161d048e1e5833701862abc0919005107d13fe26d84d915b50a9634085ed0c32422a091c1231e5a0cdc1e58357063a2cdc20880c3155e0d54a0686d70cde) (ReplayFast.packedGroup 6 0x30c27780cb146e12cc51943fd83821dac20b436b89de030c51f41e5960228ca07dc0fb0b26079410c836b02121dbc20b436b8186032c2779387066e04441fe8b1c81f70cdc07d80c309de164c09180cb0d2649940f186b51ee604441b58547912e2b8a1b5c0651461079607d80c309de4e1c1e789090b26086409181c1082e1cac3b68a2b066e032c1da910703ca0dac5bc8b3917662e545d78b27069e2d140f3944f00d62e321b5c36b14790d3e3608201065e4a3443287df1eee1f5c93a8165069d0dae19b80cb076a441c0f28a430bda1a0430a8f49110a221c4448831107621647538659059215742a38a2714763acc51841e596fe2f145b88b9b17622ef45e086c50d0e1854385888710d24a345a6811100d62e4a07dca59018613bc48485930432048c0f2855906d62cd45ab85670382105c303872b01f62d8c5de89398bde388207dc0fb0be6308469840fb96ca2d7c30a8f490bda03ec32c4567819624e42ac856709aa2d8c68d860718412d5e091890909de2964061821903ca0dac59a8b57058a2ef41b68b7a96af13bc0618a28966f386c68e8e2e93670b04513436b9c3615645148d1d0c0e38ba0f2ca59018613bc48485930432048c0f28e1b06d6499459b81eb13662d4459f82c916bd2cde5b58b5b058a2eb21b5ce1b01960cdc51c92f703d60dac4d9cd1d1c5e15b4716436b96c62d5c5b28b5316c22cfc341872d26ee219494641e5818613bc9c38123019626cc49c81e503820ff42b3909109662cda0f2c33725ee07941b54b4b8b82499a1b5c0cb024613bc061836b0b260cdc0888ae300ca279259bcb7d17820db45b04b3596ce2dc41b68b50964f19f43418bc0937f16bc946470f9456290c4df8a3d144e28e42d4870e94b313bc10c80cb14b2105c0e081bb163b28cc84891ea960312cc51f4a5989de030c5809195043202e40638f07011e10f4061828d14b228c2580c3371ee60442572cbc1174212a45cd456796ee159c5d34a59807601fc032802903c6023a4dfca37144a13b452144efa70e0f3c091812f252e13bc0e0812f14b211044df4a59866e086427781c1082e1dac6798a591602441c5728aed88aa181252cc4ef038233cc52c8b00955b00ec0474a5984322ab419b91070196048c10c859309de070420b876b19e601fc3b681e303ce29643f98ae2955b179414644ef825e4e1c1e7812309de4a5c5568cf295cb38bc0a0813b1b0d2b8e18380b9018e2c3c9cb8445088e498c2484adb819613fa556c0cb09fe04bc10c84ef082e1da40919387079e4a5c097833724fa01fc0638f07011e10f48838a8b03c62c9c52ccbe50ba22e8a27fc12f09fe3012527ce1b028604ec67a44ef8246164c9c383cf07fa424406584ef0a1a293c26c8a59208a3cc252ccae309662c2a527d091155a2bc457a850b09923cc4579836f166d293621f850a89df04bc94b84ef1c56243c8ca8fa90e023a54556836f15e513be2758ead0cda19c437f84ef15b6136c57944ef89de13b458684b315c913be52684b314a913ae27784eb14b213a4527490f99f638aa275c4eb09da2bb2484c3cd270d22d605382b287f706dc1e7818a84b70f3410993868433086421e844307f60cdc12d806502220fe458e83fb0432096c19b80650222103c84883f9018e02e421e8443116a441c5d448b598164e1a12dc3fb043210f42218337161e096c1848c0d03c624341754435814a10c212dc219088610f4587833701722ca4061825b0d260c1c21a8b4b05ca22d221ac3070d260864221843d161e0cdc05c8b29018e0fec484811107f22c749c382111752172c14984510869242618380b9066e08641fd8693088610f45878b2904b601ac45ad0eb0b9638e20c3c1b7030d16f623c85448aef243c48c456786da2d6210cc33704320c2433680cb25ee49fc93280c3116a0fec12d8567081e102c088806b00ca38e42e591f513c208445ce85bd161e11343024567a53a0cdc10c83090cda49fc93280c3116a0fec12d89090ace244459a83f923e63a2c21491f50a8a15da59ac8b501860864932927f1212159c488929d066e0c2433691f70382128c2bb491da80210d22bbcb350a1a3a122b3c33704320c2433492f724ca0fec1e885930e4647dc2bb8eab0acd24465d587410e5a2efa484c21924ca030c45a8a3e843322d40618219212224444848a3e9223030c45a80cb1465243605c80c705c20f345d449098966242445a80c3146d242619b80cb116a030c183890907f607042ef87f300d6225c4888b0e84330cdc06588b501860c1c48481d30172031c1fd825b057e103c088805700d6019410c890d0ed6244401488f3122a2474197848d1e7608ca488c1e303964fb2486c219066e032c45a80c3060e24241fd840f02220194486890f920e12cc487421987f6031c19b840f022201ac0328219019622d406189108433499c2e0840b0b76072c10c89cc92230cdc1838909123224365c48b0e92132424931890d0952129c48d945512213036122806b0861302e49b8c0a84330b8410c4c0b8b9610c2604c907123212a448548fd814a35ca45ac8b5025e048c05c812b087e23f2580c12f169522d6580812f169622d41fd825b18123006084843097530cdc9c38b1d27420baa5c7c1431c5904de09e81371b052d2e063808e939b072c0fb48b5866e27345a592f703ca)) (q (ReplayFast.packedGroup 6 0x1b3636283c30fbe3ddc10b870b16e218444f08bb88b9b1b042f886eb164e19e45cc434b866e019c1af839907060e5c1ca81e501961cac3b283bf10f621d443e88690fbe21641a5821b0b9a1c14360848d042e2dbc4f0896d0d991c1610d876500ce0fdc202872b0382032c0f2839707322f042a38b9a8d9b0b3c24685f1176e2f0c30886588b9b2d842468b62869721d43ef833700ce0d7c1cc8383072e0e540f280cb0e561d941df834b066e019c1cb84ff14610efe5a98b7b16fe2e045ba8b7d0be21af459386eb10f621a42468b4109fe2dca1a5d349169d085e1df834a84234e1c10b8210878f0b3c2d7832f0a8e219443687bb0f720f1c62089e118b2080c11880570bbd0f1e167861504020f1c14f458d80ce0e641af83c30d8a077c8bd8a030e16044c27383fb0d9a2f544f0861117a5151e0338399066e19f44df928d0b4e3204659811100cb019410844d98d8a1f7c7bb81df22f6280c26c8bd089ff01ac2ef44d98226139c1fd4239a4c608e20f2c0691696079212fd4350af5096e1e6825b231508e620f843d12ca15ea10cc3d10ec61062034c0cb00d1061e01b823880d3031c0338395072e023c12f839900d21364684406984be019c03480c7072a0e5c0478399066e064c103818707ee1db427f9387022234f4861820d15a5061e19b806707320e0c1cb8395043201a412f8301018e023c0c980b90246061c26bc3f3168d061e68b8cf91a7e350c697813504ce1b845b14123a52e44440c38ff7088a048a248cdef04ce34421a7c033011d097e19b854703820444034806707320e5c1ca825f0a8e070410c8383018e02e4180929f030e4a5c518813f1afa09cc9fb425f950e28a426d8a7a83cb1a4c033833724ce1ad420383f702224e1c11f90c280d3019c1cb8399066e01a434986b50eda081a08ac453012d01a60338395066e045403485df092101a608a81e500ce0e541cb8383073201ac034808f09ae07042a2842901720d3c1f980a505d626d44f0825f041623dc47c890c869f0cdc20c83b5079e0f441e6834e822b04540f285470432019c1ca83370382177c2a2806b014210a41808def05d6278412f8df71a7a15de1398e868a8f019c1cb8399040d045603383970732045426cc1c1040d135e5eb84d909ae30ea26cc4db09b230aa08ac2bf03ca08640338395072e0e0c1cc83370222106406380b9060201ac1da83cf07a20f340478125069e045410385450a8e10a42bb89b3145515de26d820b15c216a456e454794de0b0454b434f95062a1452d85af069d0796033839707320cdc203811100d601940f2820689af135c617449194fe2a142598a7a83cb019c1ca8397066e101c063808f060202e41fb840507060e643b284910422097c2268547088a462c6fb8efb136a07922a3c067072a1244180821104be37dc1cb80c7011e0e0c88881e4889b224c945892a8423019c18280b9018e0e541c1839913c24e1c1088547089a1b6c7d785768923019c18280b9018e0e541c183990b9627849c3858d0422151c226849124c615de49b892b11251136226923c8a8f112c222802889ff17440f685c8869f29cc5438a75150a291c5448a5b0cf21cb41a744efa6ae38ea08acb0b14da2bec08a85f303ae363a275cc151bdd073e20f9387200a073c014436b838242d211cc237139907960f2820b841633f409f8d848433019c1ca83990c0d082e09a81391a15048e0298122840f13fc6034115947e2ad408a8a5483cb289c51c81d71451048e18b808123163bea07dc443087a298a033c219066e019c18b8411038203ec06582070416031c05c812303ca00a446188d3096622e20f2c021194d048e932823924cd03ee19b821900ce0c5c20881bb036e07042098123019603ec0f2927d0ebe031c05c929706d6386c27784eb027636a2277d297149a3c1c527436b862e10440db81bb252e072c20987690ebe07041b583fd09de085c31584eb1f26042494b80eb121e3ea48ca842d0b9e2f9c7498ea117c513ae27380eb09d513be461802900fe220446d889b09da243a1fec8d1114e0b24450436b862e084c94588c3231622ec152c4b311a9079607d83370432019c18b841103822b6a0efc3c11f0503ee07d821900ce0cdc18b84110376070406581e5146d03ee07d83370432019c18b8413082206ec0ff812301964994930876903a6072c933836b07fa2b8c12d81df1696290451e8a2b148628e41528a3a83bf173488381de87fb0c5c00a928b0e090dae0e582170a8d03ee2cd83370432019c18b841103760704065810924ce15dc2cd843115ed019e07d859b24ce03ec06180b909de0864033836a83bf2d0c4f28b6916aa0b0470d40678b360cdc12b8f0d00ce018c03581df12062414014436b81f6030c277833706d6225c97b436b89de030c07d896d0b360cdc1b583090cd616521b5c4ef018603ec4638be512da0dac07d859b0b26086409180cb066e0ff43f9870e918f25bc463470f8aa62b8a1fec76f082e042448e436b8196086427780c301f60cdc93e83fd112e0dac063859b1e1a018c0358ad30aee2aba1b5c909270e13bc06180fb066e49f410c83fd112e0dac1e785930e1e28fa44bc59b03d63cac4b6436b818613bc0658a5881f70cdc07d8699112e0daa52cca330cfa28fa44bc7690d69159e30a918486d7086407d83fd06d6) (ReplayFast.packedGroup 6 0x1d6c8b645cd867e1db46a845bd860200f49b2459787b241722c6c3d9269915de342837305e9154634892c48a8f0e9479844ff80c60e5418d8fa31f59047e08f899e89b320cc3e944d794c23d3c30544d381a6035c1808158847f08fc027804d26f508fe0378071047e3afa226c51d282d110e2078fc8880b1754235880887f709140fa43f78e2e3f2a1e3c4bf20cd0f0e3228ad4877f03fc510436b8b4623421a6c429276d0d2e14b825f90f23e1a12dc4d326d908ee28c92d284730a3c5394217853211ac3e24211874e0722103c325128107965538361156d073e1e280df0fad0596295852f1bc103ee313872281972bc4579872d15e9031e2cb8b04817338741368d1e80d3107c22381ec80cf10a42bc40658db63eba031c067072e0e6403180cb040d018e034869d00ce0e541cc83370382032c03280fb03d613fc06380b906d6018c0e78165088608e42a88028839f0c5c11d841882cb11fc2a241138996444207dc065038201a434e8067072a0e6419b830101f6177c0898545024710a420d41138b7a182c2a284290a9e15e207dc067060201a434e80fb0a9a15ec034833700ca07040898419079a03ec2a683d1062e073a089c067066e070426b40fb80ce0c0408980fb038207941ca838307320594091420b8e5a29c20f6c43d0c1615ea0e7d1170b31059604285cf17ce37dc0b285768247079403480670b9e2f9c18081231a49059698c91110415048ea1a841a8227044c033839703ca28fa089c067072e0cdc0e0806502260f3420c812311ea23cc486412380ce0e641cb81e50196048c08989e112da03ec1c1835f02ca2dfc5de81cf12222f1494686cd10c9073e8c68ae482cb019c1cc839703ca07040658123066e01941e68419072a0e0c1af81650b2646348ec81ff0e461aec0e78741172e12a45cf41cf865e0afc1af928d10da219c3dc884104561bac13981331a5505960918911251a0efc43388410b9a2efc1e18afc8227019c1cb8a2b03ca019c1cb83830732044a091cb270cf22e6a089c35f144e290451f8a2d1e361f8c434848d147903ee0338395072e28a4033839507322a1c26d80650382032c0f28067072a0e0c1af833717b230b460e832f0d8203ec618872d0226077c8bd8bc7026a04e41e78d0f02661062089c7e1110a280c273854281f7032c0338383072a3074032835f0b26463407d81ff18522f1c1e081df01c64cda07dc3d10a021c949a883fa80cb048c0b280fb09b601943b2806707ee101439581c1019607941ca838306be4e1c0ff836b00ae073c2f881ed0422044c5ef8c53091a0cbc2d78f448227085c33c8c95022645ec64587e113c222147a48c44842f1b04375834d10f60f0c4348c95091a2fe2108c13502723414a1a8dd883db0b3c1628bf917be2f6c4f092990c222fc20e7cbd9186230b460e848d065e16bc35e86790786219443688671eee1ee4420870b046218d4375412383820cdc088833700ce0fdc0f6816501f6136c0658adf00ce0e5c1ca834f00d202e4063833703d60fdc0b280fb09b601940e080cb03ca1a741c18399270e3fd411c812314c6082c2d189c482270f0c308917b0fca45d207dc06707ee032c1cc80fb1392272c0898bf7018e02e453193868227019c1af83990382032c395816501f60e0c62a8765192e13643d981e519260e54617806507ee0cdc167832f0b5e044402b823103fe4e1a07dc0650eca019c1fb84050e5607040f2839507060e6419b80fb183e317462f8113078e2f82089c06707320e0c07d833709fe313a07dc0650eca019c1fb840501f64e1c0338399142628541ca8c3f066e031c05c893714c6096c65b8c130c56312c30982cf1c4503ee03281650eca019c1fb84050e5607041ca839706be0f0c362811310ca085c38588850fc245ec09a813904224e1c0e78209018e02e431580fb012e34320e7c06707320e543b283f7080a11340e083370222019c18080b9018e1d941fb81c1019601a434e839507320cdc0e7823904be096c3158d0c84231d9403383f7080a0cdc0f68210842f079403383990c2a184410b821b0a8e31244f08cb4842f019c1cc8337160627840f68bdc82271f7c7bb858c80cb05943b2872b01960794033838307320d7c10b806510ca1f7c7bb811309b632f42c68c5a8227324462886c522f6280c0ef811309ce0fec5e742179972136c646406582ca019c0658399066e019410b84db17e613fc6374217982213fc640406580ce0e640e080cb042e05943b283f7080a1cac19b821b02224a342d3834b09b631bc0328c888697086c3b2806707ee101439581c101960e642a38c8e842f19f433c8c8e82cb1d9403383f70e56032c0f28395072e0e0c1cc835f066e0efc1a58915177e245c0b28b6d253218644ed8bb482cb019c1af83970e5610141fb833707320e0c1ca81e501961d941df834b17762efc5de86c102ca219433c89e1042e2d2427f8b90842f265c946416587861f7c7bb821722f6280c3858b6d0226139c30783fb056a2cec0ff820902ca2d2419787d686970cdc033835f07320e0c1cb839503ca032c3958765077e0d2c5b08b6316ca19e436083c30e0a21947bb870b1e9218445a889e116b91c165b089bf167e13fc5aa434b86960cdc033835f07320e0c1cb839503ca032c3958765077e17345e286cd10ca1c145a684ff1725))) (q (q (ReplayFast.packedGroup 6 0x3bea4c8ce3f002610740128545092a26049628914930329d44f389eb0e82278a48fc447087a41ac71f8b950c0a26ec4c0491b923e245c3a0891a9303050c5b985c124ca26444dc836913012dce53a86e5140e2dcc4f54b9788b2369253aca75140e1d345064a758e8e1d0c50249bb903638fc5968b97025e29d421689bb13721cbc4db4b97972e1f9c3c790e4972f38fc5968b7b069209bc372837e972b206c36e826f006238fc5b7808d0f1a207471a8fab0a564c7c71b91411b312e4e71f836112a6264c39e874f133249bc4ca4b918dba38fc4a78381130e2e3639e874f131a49bc4c44b898d922e064808a0b0e72281240dc01312a2206a5b5c96912c21cd44b1481b9036347a480cb890e7a1d3c508481b888e10f48358e3f088a10745b58901165a2e047d8831907aa128c960850f0a86064c40d4b81888e10f43028b8d1416281c3968b8114092e36223843d0c0a2e343a0872f170228425c6c447087a181450a8735141a2e062e08ec496f72dec39e874914292dee5058733140d2dd62e089b692032344223843d20d62dac71f844516ea064c5bd8b6f170224043a9873d0e9e246c4f38a110183030499149018c06111c21e906b171a3c8434c88f501824b0247ac445264624046f882e511e92e3671f841f17120b8417291170b96509c2cc4b8993621cd44d54b818026111c21e906b083a0094932868d16ff12546b680d696f72dec7624b7d96fa26b43a089aa96fb1d3c3a48a0c96f7111c21e86050b822de671f8b7791aa1d0446c4b75888e10f48358b6b1c7e206c5ba8dc8826f1114012812f025604da5bac447087a18142b58013083a00949608ec5092a17045b9812f20a52dce5b987410e92246c0df89aa96e7247c50681bf0e9e26b240dc2610036004c76b8447087a41ac71f86dd1b924b0496b851116de206c66e8ccf097e00c45b8d32109c12dbe2228025025e050c85b8b6d827236ba40dce3710363eaa5b5ce3f088e10f420e86090c16159436492e912c225a439e873b0e6a25544ac945712c52da671f844512d223e44aa8735264649a419f896296cf14d43649220921f111c21e890e89733d5446644ad883a235425c84ad112a47d445f4b65804e004c00d802511852d8e326879096c3130c9b64b5f8aca18125aecec10fea40ba5aac59b083e2d7449f85ab0b5e27c45aa89fc96bb107c2d185a50b3a251c5aa893c96b7168c2d2894696b3111c31389fd05be2d5e2d7893e96ab1a3c55a4b53841a16625a8c8cd0c2223725a7c43d0026024a5a6c69b01b1263e4bf8369131d2d264f9893d0b5e27d2471c9ab11c612c44ce4b47887a004c049839b01212d0e4558361115d2d0684d880a967f426ca1741cf8402073c3d9822a9677111c21e827f121d2ce62cd842b116d2cde10d80f900d9271e21688b6938308a43f948e5938223944e349bd8026006c92b48e5883a12e425688e523ea26f259ac6950ae50a9615288c291cf12a425b88e694eb006c0098a75004a042484e909e964f00d48184b23862a3dba58ecae525e92c5e0a4816f231d2c0e85e8fb6822f147c08b4b0188a209ec3054afd81aa4e340684af788a23e9a572c56d1a492b8e56f859095c3130c8374adf842a3cac3124add89924882539cb231505296e5418a5b059229ca56dc3170b2a26a248ac0d7122a499255bd2671e32035a55ac57904f615ca3c2d2350f0a1ffa10bc63504da085c14c80011de9265e1a089968dfb1b24346875b0df92abe1928846954f0f841699444952f1b3c3814a8b962e12d425c8c2c94eb0c441898315233929664bc874512ed29562659460949f16dc91b4a438d361f5e244849487770f3c1e680aa81bf037c1dd87d6947f0f34171841894770b8c4404a2d8eda4b1226cc2f509b23aba3e7c7cf05f1289e3a482d307dd284e2ce865c94070e8c545411f871e047a4f2c33b05ca104a0ddc1bb1f59249e2d481db0319248e1998395082119763098ea71ea619723c8c7910115244e86580ac91f7007400680d091c3248c49384b111c123d647a88fb03b2244a4edc33f0d692726012801301a127161998395082526fe0818062936b3df499842158c4a085431445538aa6165420f80289367176431246ed8f263212331c6ed0c09158e1328d1e8ac31584331856289d70a6471e4491892213ac693426b966e30841358d1a892313ac248499f82ee3e524cbc2090b190ece1808285076525be5798af10e8a2b024b6c64d04da447a4b2c63f042d25067618ee2926f099488f492b88a2182248ec3150622063a300c5fd0c02113a48ad40f01a52446199833b03f1243e484860a921b1a5c24a46f38dda1bcc7d749098de21be47d745f5887217d2482c21f005e1fca262c20105921312481c5d908a22a9204ec45f2862027247bc02f228523ce265812691b7010c02e85a52599231ea0682ee913709b47688845109a3b047ce8ee30002482244bc6530c8a386c8d38e2e912742240b581452081221688591332549077e36081de91030cec104825490f7114ca334879898e113a43ad44b031513ce22c849b0a3613ca3f9c041190a1e4c77147e5885246b23f1c5251b491f861398f868f8b46ac05347bb898604e4292807908e220343c48f971002022c2f5931e8e1f1ba4837470584f65012366ca270c5728f41698a2e8c2b0eec76785768b9f) (ReplayFast.packedGroup 6 0x1074012909116fd0bde48086190aba296409b85e51c7e111c21e841f083a0e041fa8cb107b618242e5916d2536280c17b87510e9e278c27e89d5095224ce48689c285ef27d44fe89951312152419083610d120bda1face3f12020fd45c0438192020fd471f8b810c32296420e838092030fd449986191c7e269c4a38b1d1201251e1fa86191266269c2ae8e3f07b645b44a38b1d1355251e20e874d134213f44ce84a9121a266a30cc3f514b238fc5ab83f51c7e251c499455d87ea38fc2ae89330c32251e4a487491285186671f83f50aba24cc30c868d12861cf44c8894a8c3324cc4a3874f128515761fa8a591c7e2ad42ae890916aa18622aecab512120fd452c80c11c7e006c51f8b5509d602b44d8855d141a1d4439c89eb23a628522aece3f0aba1d1439991d3142126c671f89ad13561cb43a189b123a626825abca7516ab111c21e85c30c0913ae6b184eb1c392ad671f80c107ea2ad258ec3431db52ad671388b307ca38724b2c8f11caa0fac6ed48f187ca0f9c6e948818e8a23521faca590182111c222843d083a228419d8b1d07ea104c1e883cb0db62d7a1fac0c11c3a009452c88a1163a2d541c28445073604ac14482850676030471f8d1f1b3223c41fa896504120acc44090a51f7125965aa8261156a358c0228a3f12ca38f251fc447087a189c2dc860491e30cec00d8dc9083228fc09883cf11e202b40ae8d6296ab111c21e860a963b228419d80c1163a24242094b1d87a249ec58e8e3e96773db40684b1d91a2235439a88dc8abb1d143a589e685ef157441a877b05ed2ad600d8efa94b304dc71c465186263c022d2c4fd093d04de2cd8447087a2a9471f88d10b36169420f865114ea2404484813710363d544ab8a591345206e4fe85a913e119462cd80c11c7e234432886371cc6243c2d2841f10360c4c19d859516ae27f2487c447083e2b6a40dc0c11c7e004c0128419082624244878981138a0e6c2d3c1c101a1169659d85a5156a38fc2cd8b3b0b4a16d42bf80c1088e206c32885a30b4e26ac4fa89a90c4e0cec2098209121e07a412b481b9c7e2cec2d286a5140916d65ad881b140916962cd85b5163a0cfc4d385a512652cee2cd8447087a2a9459d45a18b3a16844a14b3b94b22ad62cf859d140929661f08e3f14b22ad258ec3430b692ad62cd841d140a29d44fa89010c062d9a52cc6a51c7d26463648fae8aef0c842bb496b8e5a235247ac09328a634cc69782631a2d186652c896a8b4f160c73145358d1e15e2179d2e91a3d030606082f3083e1644223843d0a6a182430285a71c7218644f9859f0b42281477f89428c3316745aa85a31dfe27d22d3c447087a030417985350c12181420f859113f627c471c8b550b523bfc4fe4535888e10f471f80c105e623d43058535167610749108137018238fc17988f50a6a169c013801310be283c0f945a79c7e0304179841f0b22169c4808ab50c3228444bbc5a31c71186639a899105c618644bb4ab593fa1cd450049918e6a18444a385a51d11169e71f80c105e623d4223843d0c1614d420f85911676004c50289fb14161ce439b89a713c618644ba83cd05c64be44a1809322ee169c58e8b6f122d186630c8e3c91eb107c2c88ab50c061a3c53a82e51c722d5450289fb1037169c4a142f38182206c1798e389037111c21e8aa48b6b111c21e8f250d661a3c30242f3888e2cec21e82f30afe189c312881b0b4a168c2ce89f50b6a251a40dc2f30afe2cec22386250c4e10f4502859f0b4e27cc4a185b585be04dc8b742f3888e2cec0608e3f087a107c17985b513f63d542ca895706260c5c10a88f513e516d61798b3b0182111c71f843d083e206c7aa859512ae0c4c18b82150b6a27d447ac137160229d497a8f0f1fe2105240dc447087a18945ac916f026e3b9a2dace3f0e8216bc49e813712910bce71f80c105e6193c71a42f3885626da09bc6c91e79030659d881b1c6a04dc223843d1c7e0bcc14080c10c0a23442da8a750eb3170445b45b58c7a350422382e10c4e16d45bb40c1826e38fc179828108b234cc223843d20d6345c301852b0eb218f46a080c105c226ec3138cf10afe47b48da40c19a66345c1308447132223d4060862925360b7c5c9893303b2268a060c445002600943648b2d20c62e4c06b80d9134206f406049919c7e3cc4932891f8d92240247ace3f171a25fa3acc2611c7e27cc3ac89a711ea281439c8a0b0d922cb47988b93130d23d6932868d130e3ebc3678b928eb30b9493f894303b2261a179c43d0026024c68f41379c4e206c223843d20d638fc09b8e0b05e623643728e3e85e7111c21e906b08b21b740a1852b25d20bcc6af80a51b8e333a179c52b088e10f48358445004a022c3c3878d0f123b0440e880d1d92442c98f915f052e056c6c68e11219218a209bce3f1036247c21e844713220594137803120d604dc35182f307ce2dca351c447087a10743048b6b07031b242b242f381121e343d7878f0fce1b74042860316de0e041bf8b7d05e60d240ad88f4826f38fc40d891f087a111c4c881650dba09bc018808520d61a8c932868d1f5e1b3c3648137011a1e3c3c687e710521ebc5c88b930eb22da430188f502b62df69958b73972e37824c8c91f1036111c21e906b0c1618142b5899094eb2df45038a050e8a269a4ddc01b05c2)) (q (ReplayFast.packedGroup 6 0x55c38041f78d3a15ea0e7c899039e07dc19282e507424992172c32513160c84172898b01820cb44fb86891c7e25240ec8e0f07020d1435c89b905f216ec3e68a0713fe158641b86311ec10e0620e8381082b1a4424a43818026009448a432d883e0cb2192c0c1083e0c9434789010ae50c960138013212207e4172cf63137107de0e780c1004e004c4b382e5064a27dc0fd81f710be091450382d112710c960138013141e42440f942e5839e259c44c80c1083e0c94172832d8d1e15ea192c32524c90b960e789f712ce0b844c541cf9132030471f802700261c0434683a5074e08cc0fd81cf05ca256c192c15709dd0b961d283a7004e004c346823303f610f4172894f012613ba172c73d074a0e9c01380130d1a08cc0fd896105c3076c6f841cf9132030438083a5074e009c009868d046607ec37d86c912d226340e789f90bde1052119c41f0ae615ec2e192f8839f1a3406086fb0d92282a0b2c68d0d921bea07dc23302ca0c940df802507320f4400981c101f6158420940fb82ca0c940df81b9046610f40098091038203ec2cd80c1057e0b8448488a5114e227444a82e5052622840e9832d039d0b860b28325037e08cc21e8013012203041708380873308cc0608701073115ae25589d48733059419281bf004a004c0e08233018238fc5e58a07142a1cd406985cd14190c961cc83250466030471f87011796281c4f5873b14290e6611980c11c7e1c044c043258466030437e8e3f17962362119c1650466059420180c1169e169c4524233872a0e6c1ce8e3f0026009406880d9038215444c0416591a203040b287010ad6059411980fb018238fc0098025168e0e741cf8399064a13bc5b586c9278515ae93d816487f70e64779416582ca42445bc41659c7e05945bb4325848a4be217dc447054f0f349f341df83be38ea0b2c165067e004c0128bc882cb0a9c19f82fb0736055c21e81650902006c119801301f63b5c07c83e1018238fc2888a2d0d1e0fec192898b12ce27dc9ab841583b6383a192d173064a4d5c1c4c5ed12b50c9669f8aa119c105960608e3f0a8a05944f589590be238ea185c7b110110bee22282fb046638fc20a815907a203740b2854513d61cbc4f742fb8296053420a926907964c8a153ce3f1392004c01280d90aa22dda119ce3f0026009420b82a724aa0e541ce8233088e006c1e683d1079e18a405684eb12ea25ec3978978854f030471f8447083e006c1538419062e0f341e883cf0c5202b4275859912ea25ec4b886111cc6192c74642a7882e03ec0608e3f087a009c009833f067a0ccc17d82a7286e12444b389630e822582153c013004a0e7c06841dfa6ae229207dc8d1004a0a9c07d839f088a0e240958b47018238fc2be84031c72190c69f8de71b7204c444c40fb8f7e38fc5bb844703be0a9c3df80c11c7e107c00d8a07140a0c94185872d0ae60c0c0538a0b0cd23d5476683d101f50c2e71f87bf1302077c060841f140e2814192872d0ae6282c334830a864b251c4b041df8f7e0a9c5a3835f018238fc222841f002600941ca839b070a0e7409589811236034406c833d03823c4c0ef857d05ca1a8c2b58d3c83bf38fc4c08987140e28144c989f30e5a0c949488a0b0f9a0f443ef841903be26ec7a08924928f281c4f985f31c750e0648488a4854f030471f843d083e004c4ab88d1128e11fc1538f5505ca3d8c049890912c625dc4ae42a79c7238fc06088d1128e4e7c4ab841f0c8618dc746890f132a0e0420a82a7067e16545ad88cc932b10f4009801b038201b49e64957818215f44684381888e107c4878627070210524a3c9470c86192473d49479d0e193c73e49099a3e23d65c58e2691e327cc2f98a068d47255c5a44303883e009c009841b0ae60c0c0f945a7817238ea2b5c13f1bc9158619980d087030c4c2ca430b8a023c3a17bc013003604de983931c818304dc0608e3884673fe420c40c18466111c21e82f70c0a15ac4ed8447087a0bdc302856b0ada08cc060841d0702159471f89810ac2105c18481c106151586223843d0c160e141cd83951c7e26042228013004a1b6c1e885a708310e06223843d0c1608cc0608013004a0cf4199830b07360342185ce3f1302004c0128b3a85ef0bdc10d80c11c7e10f400983810616158448488f50d4515861c082f711e2158416788a48ac308cc19f88f105ee03044b082c112ea24249ba4381846649ec0608233073a194417b821b0c0604dc2f28e3f083e172c1c08599222e0f349ba89c5063e251c2b089f913e61cd44fa456183b21a242b088350ef60be24a3c98713121cd44c6438184660e740608013004a0f4436489c508260cf483180d68617009c00992c684670e04459422d84660c2c11641d5a67207540eb8982920317044dc4381870223c60608e1c870323c417b82d307020f8471f8447087a18145ba8a7491e338fc1c083e114ea2ff442f92b70abb004c01280d687eb4adc5fe80d6870304dc0608e3f0702397c48483e51ce10e0671f838107ea1a647d786c907c22e021fac90905ee086c1fa80c11c7e23c42ae8e5507d6376c0848013003601b2478c381018238fc478841d0a4e2434009841d004a035c06c91f5037a279c47286198952273a304d1411b4d157672a8cdb043e38121fac027002615b40fc42f78c320bdc1c0c68d0026) (ReplayFast.packedGroup 6 0x4c00d80251166229c46882cb05ca031407283a50ec2189c466939f1186184c73385211cd5039645388d105960ee404b872b088e107c46a867906560394313820d0b2a166c2df85b90d52344c2e440e5865619e404b872b20ee22bc1b280e507de23243f792cf10d223342d186a8818b22cc04b841f0026107400d87130e6219d437187610a0213f446a889d117e03dc4e3819700de226406284a911750b9646c809705ca03dc45b46e3812e009c009801b004a1ddc461869109ab135445d42e5914e22cc46882cb0772025c00d8efb045a111c0138013004a0b9417186e30eee230c1d28627119a184c73385151cd51b8e04b872b0ec2235433c832b07e21fbc4348b390d510b961168d571bae1b8c9cf82e528851b8e1168dd722a6375207bc73100360094215842d0dc63fd4035850109fa03da398c537273d1b8e9cf87770b8e10aa36fc41d24051a2e02b84308d131a1433c89888d0f167c8ac41bb887a004c0488b470375197e34e8578834f009c009801b004a069a32ec0270026006c01285ee834f22cc46181a7112919660498615892222922f9c8d5115e0cac35483b706ca4a2443245ef895a230a2efc41d1f75157e4fb89a313ea45644c1454981821cac46c88cd11aa232445988a50cf20cac2f985490d5247c42af43df888e10f420f85350d1e07a4305857287130f7c4b3838912c10f7e47885f10bde27da171c53d273d08b611688d907be094417189c68b93166c46880970e56107c46485c90bda1664307865885c7166c04b88d10e560afc21e846d08fe17142e385bf1192235446685ed0cba197c453885705c621a4459832b108d0f7e21e83df09434f3498e43df883e08b47aa88cd11a2090c1ef85a30b3a235429a88c887bf08b420f8f5511b22344223843d07be0b7c452860b0be23a1a1efc8cd11a2111c45386270c263a22186c5ed119108b615f88a111b208b4100c8d511a210f424685af10ca3ddc100861500ae271c23f83df0861080604b872b083e0c3410082030d0e229c46688dd181e183c8ba43df891a21bc797886d10b216bc33c832f012e1cac21e846d273e11fc250865f0a6e183c2f688c90b6e2d443b290771166177c457422d812e1cac15f843d0d12166c46881d7138e11b49cf847f0eda1d842dd88b311ba0f7c46641d78b362284009801b00ae01c42e085bb1192233434085ed045a075c0ec88a511561a2c0e992648d170e541c588b3115e0c9c1db80e4845b455411646898026006c09b92671156228421e80270026006c468847f086201b45fa868f119207e449d4687883e080410188a719622332341c41f0cee1a0433c857b13e9185619786148cc70dcc1b2897c8c2b08c479d848c8bbf0c9c1db8365144d0f7e35e83bd07bd17363748d328a6b107c29a406587a20192119c68f046516962ee86628afb107443c44c58b5e13122bac33d0bbd086619f82188ad700e499a4561855e4cea2aec02d10ed154623291a8890b042c9c244158c664cfa1f6c14126510e9620f857481bf037c46e4381896223aa0edd21b10dd07560ea893d1262076c496437d9416252c50089f9131a17b4191836d83b21362192c1671afd0c8619088f906de254a190c37d06da23fa060c0c11165077e10288a681f72d940df889881bf037c46c896b1c7d019622384450796019206fce3f01be03ec190832521220e044c5868b0f7e515c2cd81df13710e0671f80fb06420c94341872f01be1efca2b859b136e077e7b185bb03bd0c964e5872f1385077e71f81df13ee281c4c5894913fe0c8c0ec86111ec21f3c41c41df8e5e1af44c389f3128627ec19181d90a92077c93189d5090a1df43e6882f05ea1b8c2af41df8926157207dc0fb0e5e1cc44f140fb940e1cec4f540df818238fc4d6872f134d03061f08e3f14ea037c07d89b90b82030207dc0df1c7e27dc503832113961a1c4dc80c11ec6166c2dd8949212227fc19382d30406262c2a481d904561ed42b087b281bf38fc07d80df03be0c841928e3f0e92107c5bd89c313e60b946588683136e27544fd8f63090a16842a489432122261c0ec85770f9a1f4c3be88330dbe157a192ce3f0e921a3c9628b7b138623ac172856a81bf077c71f80df064a2dec71f874923a626dc06085bb25610c9607d8e3e81bf38fc07d81df1c7e1d2420f841d16f625d449282e507722754071832513e6283c3478943258a3c7c1938201058e23ac4c9819b06ca037c1f643259c7e1d244db8f63128642441938201130e076430a4321883a105217cc38f16590b863d387c283bf220471f41cf87ba4aba060c9bd0861025e0608097039e04bc009802501b2154406840fb81f6281c3a989ea81f71d243a589e28183424404bc8d5012e03040ef8e3e818303ec71f8a7501f626ac04bc2e10182073c09780fb1c7e10f4009870107460c0417c809709de1ce44aa42f98d32264421e801307460c0404b84ef12d10b860e7812f0026009406c8697083a12520efc74511b1073e44c80fb018238fc0138013039e077c4d68701074a0e9c17081f303f61a5450786fb123e269a170c0fb03be26b40608701074e25541d2897f1e660b844d141cf83be073a172c41d0b49077e71f80c10dc238ea0e7c89901f6030471f80270026073c46c8701074a0e9c0ef81fb0d2a2e2437d41df81821c041d381df0182))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25c3958943130e282c4d383230d0a1af41de83ef0fde1fb43e8884105ea1bac0ec85e5065a27ca07bc8a111a20b4c45940f580d2004c00d89c700ae01c4215859b0b8223642dd80f5114222ac464859d119a0c8c342836c81eb250c4f9898713f607643408203045d039607286850646025c4f889df04061d843b6823106fa268c3db83bd0fde289a072c1d90bda380a035c069004e004c0fc868f087a006c03582f708fe10c45fa806c80d701a4013801303f210f400d85c100e211fc4e3406991b203d4034806b01ea06ec46c406b83d21672034c06901ea179446c822d00d60a540dd406b80d203d42f2822d087a004c146809280d301ac0348a3b041208b419d8257079a004c00d80e50b8a07ec03740e591b2167407a406b81ea236403580e50b3901ae07b831503ce01ac1d58069012e1dc41ed877701ea1794104822d00360acc053850102a9079e46c80f50bca08b41c781bb8376234207bc069012e1dc41ed8209045a095c12a80f7063906ee2f888a481ef025c034877107b6082411682b311b203d403480130036029c3e280e90bbe1714186838080d703d407b806b074217940f3822d087a004c1bc4123883e07da07bc447083e0e240f5869d03d901ae19a80f50bca01a4104822d087a004c00d81e712be095414a8f090122030c037806b079a248a035c06b012e01a43b8877707b603dc2a040f5888e10f419886050c160e9407a8335220d03d621e84470662236404b81bb0c0a03943b883a5165a0ddc03583a51c5208b446c8447087a0cc430280e50d1206ec03480970ee20f6c30581230412107400d828b116a3ee40fd85df0e2215947f7838111c6225c07a43a580d2025c0dd8447087a0cc430280e50ee20f6c20f8cb10e560824116801b06be22d47dc85df0e220e940fd838111aa22ac2698206874b107c20e8ffa82ab08b41c7828f075a053c0aa818a8663048c116843d002619641168123066210f4009828f02ae02421c7c43d00260e161c7837981220a3a198c123045a0a3419843778cc6263a198c43d0026024c18fc31f114906ee0348209045a048c19d82570b3628ec1e688d9012e1cac223843d0026006c19886050c162d542e288d500de13fc45581bb06be0e1433f86c1115d06ee1e68013003601bc0dd828a8663082419d825714760f3421e801300360cc40488b47037604bc208806f01f6171c2564331851e185218fce2f1bfa346460b412391b2025c395841f03a6048c07281e903d6234446a88a511560de40c6859b0b4612e2091c8d9012e01a420f8123063e0cc41d28cb10ee10cc60e980970e56107c20e88d1112a22cc46488cd06521a047578835106220cc3bd886710fa15dc42388ab11aa1a4c0f38675114a1aec1bb431f888e10f4302806b045a0c7c7308e8d26b239f218fc06900d6082420f8331063e1652198c097088e009c009801b004a18943b187650bdd07ee104801b03f5048e0358123063f092c4e34123803601a44cb80a7041208b4159890f056d01ae04b8069041208b421e801b08fe0ee403584310b8e1dc41ed812303f7265c45a412391a223640348209087a11fc19883b900d610c42cd85c50b8e048c0fd81d30a92079c2af8681012e1cac18f89a5135625fc75791f1155d0c7e3408b1f063e27f44c4837309b10c7e34080970e561aa48ac886d130a20cc75741fb83a60e240f385210bda157a091c8d1087a11fc03584310b8e23540348209045a01ac12a831f11b210f423f80970862171c22385c50c0a1a0c1dc877107b6166c9cf853708da1cac354886d10b2048c5ff87290c1e0c3432b412380d20824116806b04aa0cd421e847f012e10c42e385c507721dc41ed841f083a1a8433a8711056903d604b872b0be501ae1dc841d273e236404b8537093e01a4104843d08fe0cc4236872b045a10a403581fb04ae0c4418f8343066a1dc434483df02464bd42f287290c1e0e0446a84d301ea195a269c5a313a212c44744381940a0e044ea43df80d20824116843d08fe10a40fd825706860cc49cf88d9012e14dc223860509a60c861ef83211409134e269859d919217b446844d3883a127ca218e9a86430f7c4fd859f13e507ee21e847f00d610a41dc806904120cc446c8097273e14f41168447083e004c00d80250b8626a43128711116a1d84190924b0b3a182c0fd81eb1e264bbc26941fb883e009c009841d242a07ea2cec1d303ce07a4142859c8b8746cc15b432183a610f423f8429077201a4104833111b2025c22387710642079c0f486050b3b14841ef855f0bda3a1a190c0690412006c11683db116a0acc7dc8b2d087a236404b939f0a7a111c2228013004a024c305859d02560c8467989168b3b091c83c8158864311140128321025638bc67985f111f114864fd89a7140a27cc343898687bf206c2ce85a313e90ee69cf809700d2082421e847f066208b422383cd0eca189415a4331883e3ac2172c6c5018b4e4c87f4069888e0314314820d045a236446e88a711a2233404b872f1e92221c41d88691d4e232407287710ede235433c85a30d5243fc19888ab112a07ac34e81c100d2019449140e58b860f7a062c0c507a2030438d82e50ec2236407288b285cb031420f841d07a2030438a86750dc62362062c097018a1d943b1865c841b107c5a940c591b2025c1168447004e) (ReplayFast.packedGroup 6 0x249a048c0f500ca4a6c16f8b431c3501a607a801300ca1d74395806b01ee048c106811f11ba22ac30783b705c9009e07b8a030245009600980650eba03d434c841f083a19d436781070d761cac01288651eee23742b3870b10aa229a012c0650d32107c20e867501ea0cac39586a90cfa2ffc45d401b802601943ae801a8043004c032875d0b36006e01088cc802701a406f8027004a004c00d88c3087a024c0488065273e03ec45580c3140601b44e340fb80d622cc46887531c7e0194009843d012602441d3812b095a1a3407d412b80ca004c21e809301220e9c08f8361025638a207dc06b1166019420f841d1c3619d41b086cf115d037e03588b300ca004c21e8069012602441d382bf10a2254432e92650e021bf434688ab0e56237454b8703273e23441de88af0d7604da034c06b00ca107c20e80fb057e22cc32e868d01be38fc3ad939f11a223741de86750de63dfc35d86cf115e04dc45583390612051c178806900cf019c4644147848a090c98e4069883a019432e868d01be38fc20f82bf273e3dfc379875b11ba01ac45988d10cea1aec1de86cf115e04dc45583390612074c01380250026006c46180690e1a222c79788870f6e228417783270b563ae41f8822b113a069c0ff858c826f0d843f48e291c5e1fac319926c825719343798e2e823f019445788d125360b2c4534107877a0edc4cc40fb81f6037e06f88c481f7019420f841d1c7e3dfc07d8065083e107408386cf0ce9041e08380f5023e048e45282d111a1047e70d88a506c622ba083ce3f00ca1bcc14840fb80ca1a6434686970026009406b88e524c603ec4f384a713b103ee259861881eb01ac45940e58cf6167c35440df80d622cc3a988d0819f107449940c18ebe47f2035c06500d6107448688ba8043107c010859080d7019420f80270026107400d802500d638fc06086c9019e230c468874d0cea1a3446a40cf80ca030478888bf0d92107c20e86750d1a12a446a40c1873201ae03280270026006c012876b0ed20a92034c0f509ce13a436f88be80cb0304035926700ca033c03488d911a2075c4e340c1819e079a032c06b01be01942f281d500cf07bc091406581be10f423f939f00ca030429b82e3019e01ac1168447083e004c6e980e5074202447308605050a1a740338cd91cba414469740e581f608b403580cf00ca03041718dd3088e10f4072869d0c0a3982072c065018203943b8841d273e14dc24f80cf00d601a41168445083e004c00d80251e3e125409580c300da22ec4738cd901fe23b207dc0cf045a019406082e31ba608b4067806501820b8c9cf85371c36039420e849f00d6041c07d831506220cdc0c5801b014e51d447040e581be10f423f806501824e7c29b82e3019e01ac1168447088a107c20e869316961d8433a86050db60e2c70d80e5249a07546ec81079cd2045c6d540e5888e10f4302829081bf0194060843d08fe033c035822d088e182c06f877116960e2473040df80ca03049cf80cf00d21d8409b4065887a111c0358065072a182c1c18025088a0e5c0958b47019e08b406f88d9037622646ec8d31026236aa06fc407012d01960358333045a019406f82e301c9037e49080de80cb01ac1998069045a107c2088319062e019417d80630d3a1a4c2cc85cb02a90396034806b01ca271a07dc447087a1814883860a81cb004c00d806d020e018a067c06911422364035806901ee0ccc1168447087a23441fe82cf079a22944918395220e18142ce80e51c5e22bc1b7889901f6033c26a40e5887a004c1aa8291028e0242035c0970e5601ac072859b11aa22ac10381f700d2228446882cf114a03dc1fe83cd11562364116844700360d7c0f68369115e2cb408f80a7116a085415b41fb83823b4a0fbc06b03cf01a409bc8a104022362072c06b00d204dc3518027002607e40728df6826f01ac034822d088e107c009841d003600940fd80f7012e04dc117823100da079c2ca8591062e08543888fad0cea2d341cd81f6846301a4009801b045e01c4215806903f603dc223841f273e1d9456f8ae311a22d44744422f887a128209bc01300360b8c09b41fb845a397c46881fb00d623520fdc0690b5e22820fbc447087a182c18141ed91b222ac1bd889883cf16d449f89fb0b5e27f20aac069087a004c00d806d094101ae034806b02aa1a3c009801b00e201b42e08bf482ab10f4035815508fe170421841558eb24c72035c06b00d2009c00981f9088e10f4302822d01ca075470140e580d20762035c069004e004c0fc8447087a1814035835f045a03dc19f926101be1db4072829101224d4c0aa81d9914222ac0ec88c882ab111c21e860502aa07562ce88d882ab1114285801b004e004c0128e1511ba230c07ac4ed113903960348027002607e4223843d0c0a08b40498389063d01ae034822d088e10f4035860b25f208cc07a8389273e075470180f70eda025a035c8d9088e10f403580f508fe079c302939f0a2201a4116841f083a025c3b0876d01ee386c0aa81ed0cea19dc355843100ae00842c8837d01ca24f449f85a10bda39b2072c1f7134a25fc2f180e483ef1af404b872b064e0ef451387eb0fda3ddc42091750dd618442f689f08043111c00980210036009410a85530c4907b61168447088a10f400983850db5079e2e0853482ab)) (q (ReplayFast.packedGroup 6 0x53c55640038a5a479c4068f971c7a18cc2ea8e37241a46dc0018ef7224203e410d933d1c4d0b5e0c084cb225648b486341fd804e347c6e4832d069e0b5c23681fd066f029466b42d78a5a139c22c846d1806490c4068f97066e40ec0f68cd905ae130c6d34337a5724d7419b434f865a11646e4846d0a5a479c4068f97069e40ec0f684c306c207f495c8dba86c34ae46d3434fa3ce203c6b5880d1f2e14b495c833726d2124c26f8d98866f11646d784151ce90cc6731903b1ce90cb67818e3a861b0c346704327805e3dea184c3211c4a0f9c70d427d8e662c220d4d1091a4504f676087f511063b248da8545052e15fc8b44027804e347c71d8dc9027a06a4196833104fa389c18481410dd20c9c71b427d84fa3872198cdc904ce06a2193c4cb064d0cb60228dc90a5a116432691c308ee202c760910b02b60cb48a78e36865b3724133c045153e36620d4c1a904cd0c9e0a580b1216e290216bc0a521f23972133cd63014a38720d4c1a904ce358c29684592386202c81d82d7097e139c296846d26da0c8e2a088c085af38f47138f8b1f32052c058919320f1099e71b90f91ac506a66f882670a5a11648e188130f6220443e4864d1b3204d46b1803300963e647c5829702b60b5c59b81a88233116429691c3101a12fc40987b11016201c3d0903b026a47140af81190a4613d213ec27d029e0d3a181c045221227b404e815b06050c366ba80a51cc10c269f790f124190c0e9288db8827b372409e8cd283db1ba47c7413d91ee37c2095c14b0162045e87d81ec804f009c08b91a71a3d045e01381171b9232fc47b8d10822f04ac08b8dc88257372409e8cd311ee04aa09ec46d03fa338c47b8e10822f1154140916f0dba045c2ec807f0a5a479c4068f97168250d49b083088257357c4f693611b19045e22a82811fca424a013c0271a3e372409e811708aa11b421583031ae644244f68e7f045636da08bc5d908b244b44058117213604ac6b4411788b244b440987b1101620347cb852d259204ac186814107c606bc07c8327022e0c8c195d1091c6d0c8e6b89055092615aa08bc11722120c8a08bcd55022e35c2193c45500fe176411581eb2136132426383090aca41f2191c9ed1b690c362ec812b213635ba013cd1f1b9204f46f88e1d286a116489688130f62202c76088110f9214b401391290c82389c92782971f32358a013ce75004e48c4025815b014d04f66e4830d027a23dc668430d9bfe04f66e48459061a44b2095c455027a04aa190c3e31fd90c7e77481ea804f009c6bb430d9be2203c6b58edf19a50c2618484e1097a07aa184c14115fd0c0e0198a8c85f701f488e42f78a36369217ac03105490b96220818a85c70aac17582ef07e60a4a165c1ff09a10a9622c87e28027004c300425b8026416a127c013280d08ce0098a628463004c587422f80262ca2116c013144508ae0098ee0841b004ca23420580264342100c0132529032600980c883ff004c8c441f78026462a0f6c01321a9078600981e083d7004c22740b7802602da014c0130051079e7bc825b0f0d077e1368dc4802348bc215801083b30c046c041d7811603ee3c4880d01f5037e06f904e830f090c052827b0ada44fc17581871d9507562ec909a837715fc83641a7a052175a0c7c84b2795062e22f8b41235d05562ec8550828f415c81e413d80263e2c22a8a23024242ca09bc42b1da904ae0098f99220600cc7c580a900fe439c12990dd0aaa165a093c24f07fd047e03d802f08b220344058ec10fea2d74764910b259a43d4890829b0c2e0a7407182231002119c08f412380f600bc0218459101a202c4078ec10fea35ac764910b259a43d402e8205078a038c111830f0fba1e9441e85890a9620048db84c302d1047e18784c32055041e405880f0fea35ac46d40fb88b246ba07bc6e10ea903d60168d0881e3050c7fe40e58cda134206fc10500c5033e0a29296818b004c058803921b2049c87d818f123a039c078869f1ea2034204bc04508ca431400290b88127004c3e392ff0e49024622c91e880d72be42d68b0480d312fc80840678442333a032c13d04ea022a013c4eb1d91009618a8fbe8043191c31a8e7880370c4c19a8fe68027025c0098065083e107439587670eba03d400d857f00420cac0128699004e01ac46888dd16a20ef403483ef0de619d435d86cf0e1622bc443836310d22294072806680d715fc20f859b0b6a0c840f5857880d31fac7bb87ef10d203d41de80210656006c032872b0d52198433e870b0c22033a013c02501ea01940358026804b004c032875d11ba008400d857f01ea004c032875d0e560ef40128123023e1b1446888ab16a2168c06240258042006c3958025115601a4443886906d643fa034c0f5077a0084195801b0afe004c032875d0e5623445a888af0b461c2c87f892f0cca21941b88837114a162494d81de804b03d41de8021003615fc00980650ece1cac455832b083e0d843f4892f0fde166c19087d10d2a15e40e992808043004c032876711a9006e00980650ece2354468802100362334012806901ea004c032875d0e56107c20e88dd115622841de90ff22a221b41b88b430f722294367929b0cea229c34a81d9098901a6012806901ea004c032875d0e56111c20f841d041a16e43148f7f012222ac46488a506e2) (ReplayFast.packedGroup 6 0x47c8d74123847a00c40d180fb05ea372409192e925b6334a091c23d05ea09cc1a78ce0823f047c091423d806203ec22c9161006237241868327066e08f489c826125e638f211ec46d00ae10b46e48ad50c7a44e4130826f261a4c4417882ed047a0aa48394337a22644dc6b8819d22823552193c4590b6600c4661852525b636941378d6e861b0cdc01882bf08b20c9c186434f869e09cc71d434f81f60944018800301121e1c7608ec9052e4ec219bc00309de44e2198d1bb02b61432193c2730fc50b9622c916081f7387416e80fb1be10b760018d1e81f703ec85642838c9211ba039c21b05a64904039427988b200b44b6425382864f120c7c045031e4b0c406880f0f1235ac7c382cf1f09063e0168459086e218c88f880b05822f320aac459029f09b45b1413786060fda047cccf0ab63382033c4592201000e0c7800300ce053c0478133814a358a047c45923ae023c80e8dc9225a20347cb904b0266052c71d8e270a5a07b42618d98811f475c236842f08362b4471d855b1be1019e001818f029e019c70e84590ca6471c40887c91e0604dc6b1808f26ba372471d903b1c4d04de78191c7101e35ac4068f9708b211b421781370a5a38ec81d8e2719a608a49b4805f092603e426f8151a666366209bcdc902a2358c80b935d1462389c09d8d9880cf053c001818f04a6019c2368d63009600e409b8f98811f00e40a893091f320d3c047406780ce05546ff406788da10bc12c8a650452019a129c14f286a11648ca81511b9244b470e8df10ca620443e4822105ba389a001c045031e00e4001814f22ca094c1938331203a09e482582e510a23724593812f254a110429689ed050636ea198c04522ca38ec32292a5110a2b6469680911016056c24b857f264a0a5c02283311b92116c4f68d99265e052c05888f3204e4d2c5f58e8308920c741eb862c866302647848441213613aa193c14f0006063c172841b0c8a37c42ad8af885cb000c71d4253829e000c0c7846d085e0f0c71d415599b2449c730414f831e38e2001c003029e3c0c0aa414f808a000c8b2845508b2469c7848dc9225a053c22d809d13da2044405815b0f92094c0ea833084a701148b294350ca6088416e8e2b1c6211541158d9682ab00e44a88e1d1be2194c8988cd2800711540428f090005053e22c912d10161fd47608811105214b4a1a8045013a27b422d8ec9248a46d40ad82970afe094c19390af0296053c6cd8d970bb2055431682e51b450c9e22c912d10161fd48da857f1d823b2414b804508b627b440888290a5a50d422a8dfb0bb237d40aa822b0c5a364c6c582e58e0e1d5a129c6530c9e0cc471281551c024a4c6d441bba70644520c7c0850b36000c78484551c7602142cd800302a200e422c85e505ca04240c7901d026609447f190032336005c01f86cb03921a7c068857b0a22499423885cb0376202a0c7c0850b36000c1728f09088204240a8818f00721164129909b101611cc238864d0c92144406d8e2503920f44206904f080e092ca0f8ff484a702142cd800305ca063c6b190a504a64c22172c18f010a166c0018327066e0b9478443639c6e154471f43379ffe358a193c337010a166c001818f1c3a334c326832708b211cc40587f5236a15fc760910b02b6203c6b5880d1f2e37c41b191531c6d0d8e8a08f811b3238fc261852b0dc21374270849302764da471343379c3a334c1938df1010a166c001818f0c9a1164239880d034a3e5c32681511ac60d8c2b090a3230238dc7d1923305fe145471380d509260cda1b1c1510072358c851817709090d869708d36866f1ba49df9340865b13240f5418f810a166c0018f09031e115471d418f9c7a02142cd800302a200e41968133011e09840c785d50c6617e43748e26865b0cb431980850b36000c0a88039256a117440887c9066e358c80b8cc9011e369c9848f99069f098483a43378baa116495a880b1d82203422e807b164a442c19b8800865b0cb471e805708da18cc9c4433782b6369c25e9046865b38ec042859b2162000a173c41706122aea133c28525bd009e17392aa8007009c00182671a3d0b9e9f18b2c8507090c40588131d821ec4764829705ce0f840d780f9205a0064026804f0f3607cc79585930c59099e19b8dc9065a0a0c1a791630296099a1a7c441167d0a0e19b8e390506358a19bcdc9065a0cdc22c903b1c390cde9ae8e2686472cb43164303899217840f5428384f23f920fec7b12491000e013800303fa347c6e483031aca01ec022852d153e0a0c23a880d10164dac76084bd2216056c8a68d9c850714b402282831b7e502c22d815b1f123a72181cdc91ac601ec022852d153e0c0c23a880d10164dac76084bd2216056c8a68d988607358c8f3880b1d823b2414b852d2816056c022845b153e0c8c1258303066209e417543319b5a453c7354303808a2a7c1918459207638c41818da0864701146718dbb20be116c0ad914f1d050c0e0a5924b25fa10fc91f41fd804e000c0fe8d271a4a009c00181fd1b9233bc5728d41225234bc13d8245227e0bac01e83cd139a0af2141cd7b13da052c6df41fd9b923c0c1818d74829f052c6d04003804e07f40018d1e82330a1490040039b920cb4296846d000604642ea8475101a38dc19191b682333a0c19b84591cc60cc408c82831b76))) (q (q (ReplayFast.packedGroup 6 0x416e92f300ce04bc0a1806522ce054473a406585ba001400080e308b2452c6e4930b00ce04bc0a88b8e800300046694027838a07244cb82ec800b0b740028027000204fc0a18dc919b6444c09e402780ce001400082dd19b2336c13481d6800b000416e80e3000a009c09f81391b9201940168279024603e42928ef6804f0b74002923b00020b7422c814f19b10016002812f00020b74071800308b204fc09c8dc900ca00b40a880271d02169c17b415185ba038c22c828502674ab44484065807a330c664808102d602c499992cb0206042c1278912800b0004236842d00ca0012033d23b05b901960a98a30800b000416e8dc9285a334a000c2dd000a038c0a88dc9213a042400b801100ca0004024813280cb09849d940018002019400281511b92038c84e82dd01161e1c7608ec9052e402c821400181c605446e48109000a427400b8011007e005416e8001014a1794001845908da35bc805827500ce1e446b886490c6635e46bb84570a7604da0a8c2dd027e055416e80010bca054447a91c082a3055416e8001000a029422c81511add05560718005048609dc9d6855905ba0004052845902d2358c954880b1d8205547644169850619244068f97034a4d5437085f482ab0a5c9eb8e3e825309dc9ee4065800a038c121846d025204cc16e800100ca000400280e30486179413b93ad245e38e40e688851e26057497e8d98826704cc00240659c4e01943c4880d254a38e2091c1430272048a002c0051c3905468a480648093454c09e40118602054c641400582a200040aa82dc800338ec0718049000a183c0c380e3009209ec052800505ba00440008b8f22ca18e401f909d1ab10046071824308da0042024c00502d2038c16e804901c615b4125826705ba116470e8641013a1e420b4c00102a3038c16e8049827e04e40a18dc91b3201247134001800a000471c40fba14207aa000c2dd22ca45ac0009122800b001407d8e3a82534ebc6e440fb9c7a04cc071901b1b924aa40ea880a812351cc77d4005800a38ea013c13f027237248a08db8800b387471e80050252372401385d905ba454c048813d01f61cac1b1413d828604e481b8e2a81f70b7422c8e271c7e09a432a8790804f038c12580fb1aee009c9848dc881f7038c09480fb1b9104a6071824b004f0b7422c8027225a20343c49253013b09a47134027804e038a048c1d901c5009e2b68266800f454c72e40059c76009c6e480071c72387402282dd01c6194c8e382a11a5a024440582970afe3b048858e3d02b600146cc80cf02124ccc191404982124cca013ce3d000e38e4022845b13da4aa404e880d1016204c0ad87891d821fd43d88ec923b646d414b84970afe01246d380271cb9012616e9253027e14b416192410091001e0038dc91c7a038c07dd39b1ac5001e71c82dd000611640038e610ca6169c6b3400788da10ac71e80071ad2194c56a40078bb20b7422c80070ca6193c2988e2508e2458440580010fea109484b857f220a3972003ce1d01f603e422c82dd10c6204c3d8813f1ace00149cc82691c4e3664003814d1a0e38da091cda72666386a07dc863101a1e24024c2dd01c6494c1348e27000a0542013c0fb0996009a023c6e51c5d001e292845908e6203c40a880b100e20443e484bf09e6019c24d80070092011c3f8836107921b0c385888711120c3c3e082270d4e0a8c16d83290975047e2619378820f05241a981288203003c8f240fd8bba0cb2071c0e305b903ee28784490c59038e08f80e301f621ac09c942d005a11648898525235e3bdc4058107020203f476084371a5a442c10e89ae81f7038c01682a5226e444c09140e381c60c9c2ec818b0479038e08f823d2586202c3fa91b50b0a16047608ec922160f144068f970a4a18e407d82bf08b20a7c3de87c30f4e038c3dd82fb263e1afc40240e3847a4b0c4058ec11d92442c1e287f523b6038c4068f970f12149417a830d069e0a9403c845908da05a40c9813f24a604f425e84cb100213842f58d8e85eb0c3417a434f823e08f431c82a508b2386496191530f7622144068e171b22056c3c484cb22824f8c6e480651c110c9e152811f047a18e46fd430da2a608f607d82a504790016329845902720014134879085eb0a946fa42e1896230f2152c11f08b20a949568edc854b116408f82f500624584170830d08b2047c01891611b92166c2368525054a11c4130880d0f12021c0ce8d63025e02942198cc5159e341c0b5853f1b3e103c89a91a303850c3622c811f0062458417a830d05c318e49619153101a202c3c48ec10fea0674764910b236a476c07183c50b0a0a7c1708168861b116408f803122c2372417a852508e220343c4819d19a235848cb8d94834f45f489a411b9b1a4504706400590c620343d0878908b204e426182fb033a000400280912376046c2c086c70782069a17ac0310ca624da172c1531c5d047e08f82dc847b33340528d5c8347464c8024123a04a04bc6ae8df51a0e51746c4411f9be200c409182e5006203ec6e482f504de068c8a9823d061a047c66a430d88064b0c0b893f1101508f671592c3101a45043c4819d1b61068e01880fb034623f466a8e45047a021c0ce812f27b6359211ec031226d068e47e911319a9065613f91a0823f047c9614123847a03ec22c8123032a) (ReplayFast.packedGroup 6 0x18dc21744f390be4adc06a44eda07e1fca044c0891d0d13a6139855b0bee211402cc7f52489010622881cc805f00bc020821f00b1138e12280371db210a476b92d50906013c29b8fe727d61ab49624407808a138c764416799ba332480f8167080d138e30f87970e0e1fe48ee85068003000450944df8002196a26ec0011c8513660008df289a7350c2698d2e89ab18dc80944d387ca34ca1cbc51d072d131e31b8cba886f34fc21b8cf0898b3c5c9e841198ada0462221c03f1f490c7e0e88028804f103c0139134825305340944271911e0bba108cab11c65068e0a6831e82e300d40b841799a2a09c20b8c40302e2054c0848179034641fa0d3c40308860cb40d386f517e9069e0d38403088614ec10841a3802e068a0d3c40f0e2e14ec0d343c384ee0f0a25dd0f31c9112e637386668967132c0f544b1857e40fc12c8a6a890b029c0058484858b0b1416786ed1e090d467559134819f0d4406744ad8816478a254d0fd05a91296154917e894305e41ae443b8e261dca210c3d306190cc626180790baa10ec3d1936b109e1fdc2c190db0842186c00484970e0e0cc224fc7890f424d6c8a244778bd2117a23ad403049d117636b845c861b0d5c36b830c88e7034ca1490bb10e5045e265811688e33e8c902446f84ea10e21f7c27507dd11b69e092868257132c095445f897e429a1a8c3511f45117636c81ea863f0c0418f44598c6a518c14c884d0f963f3a1e7c1410a3211621e5c3cb079e4aaa22dc4cb28d511660b18b03153510ae0a9842a88733dd421c83ee88af1e749ef445584d23fa2215c109085502261368c730111113e14c8d28888f216c6108d26888b1a7c3eb80d2872f0e5c85442d984d20b64045443d8de2182a21bc2990c3910ce5fe90911dfa3be48f0442f8d4a156c657442b86020e0a1e8c6e909860bec3ed87f7102e0f420a4c16f02920712212c15b0809107e01892a0883b056c562441582862db2203c7ff0f3a473a202d11b01150ffe317921c85870b0c9a143fd88c2200a1fbc8010f290fce87084a487e3188c3b843ef8286489407843ed82c64cb21f3c3e31e690f7e25f81d487b339fc2ad8e0c87af05749a143d1823e43bc27143b798e21e741db436386c6253463243c994c21c8436981ea872b1b941ca43c59eb63bbc12943979056469213cca8b04f10dc6346839706e10b262ed8598858f51141638aa705910b1e56382c715290d560008e28861b0c341aa808303d50f0e0a9810926dd0dce1e18373160a1cdc58443c395ea2bc439a8aee828f04d40a3401b8672006a1e0c13f1bbd0dee77c837a86c71d241b140038ada000a1dec903039909ae2f2826a87731cac5e543b780f610121d2c31b201d079678781e4873305a471242c985922a3a1cbd0911db609240fa40bd817a04021cac14320dd0e3e335866f0dfd0e261ed80aa870b115473943838202320a0f2c2a703c909e661c8b1882bf057c6b88de302ba36d20afc2791ab6057c6aa43818ce22ffc613436b86d60e043a4874f16150e06564874115950df62638adc86f7217c77e81f486cf1d1c1b343799fae1cfca26875116190dc642f8f7103e90b0652d837114d60b0454a4377994632843998c6286e71d3439d8b0c86e30b3c1628a5c86df246448384b711bd003e05e800e86db22c445182d1119d09f6563827d160d003e0079344869f0d3c1b6874f0e7a2c321b6cb050e722c221b5cb07160a1d145634369970e2e143968b8286cf1d343a98c6c86c71cbc3a38c66841729bc1058a6c86c30f74049435386a60d9c8ef435395320dc4555434f958e2b2439a8acc80cf019c035c06b0b5e16ac57d41e5842a0acc3144199833207941b2837315310cde1ee83d90c510c9e7198143064d0cb638b853b0ee90ca634b9314864f04ec68043259232242c25888de86473c5496e42e985560ba218fc0b1007a48fc06c42e9a22e0f44174430f808211a46428793013d098e1318e26861b1b641ab42f787ba45b217ac6e507da0f9c0ad942106fd0b7607f8d0285b7010477642d590ea029a11dc78d103a1ebc3c38807027e058c234823b20e10b0e3d587a90f423b048de407380e60b52152c30914ed08ee86f823a820700f4180815302063132151c23304ad0a7e01b81091d6e0514429816d23f1051e2328045028d0a0e0008dca84f3058c192423d82d6033a113c303063d08761f5852f0355051e0ae814683b3118424d851325a5075e0008e5a83ab04fc92d41cd800238d20d2d2f5126a13443368578831f1c743888542831702cc05884d0830f1b243ae86fe82d3227c46782d31161055604180b10051054638380da829f399431340e581ca1bfa099c0011c81031e06385af13ad048e01e80d7284606ea071cadf25ea0014392406794d6299c2d48a6c80cb1c5c29b850a809300e475d400780023482002c3171e5626a2001c2851dcd00060718005000609dc16e800100ce04bc22c81328007000c000806708b20b748a58dc9031e04e46d39141000d001616e80030002019c22c914b00923722001c2dd000200b422c914b1b920cdc16e80050002019c097806508b2452c6e4802d0086038c0018123101e35ac89c8f8500b6098410d80f926de2422091c139025e11c469b8511027a100c89d81c502d636d2032c00108b20b748a58dc9005a0cdc071800504f6)) (q (ReplayFast.packedGroup 6 0xfe484e804f057902260e68fa91c7603c4044810708d6334c70e829904da097a044c0890132016c083807708d609149d180f102de00b40b6870102e212fc28983ef277638ca0b8ce2b27723a120b7c077084e33720b6c40f226a0bbc130834a81e31754083807700f634ec4948cc081131754083807701e205b466980891c3905b6235807b1a76330469784bf07ee4132078c09900b607340788027880609dc013815326360c045f486cf0df61a5c34a846c804f09dc01340f181e2175404c805b039a01dc235807b1a7634f425f85130c5e05b413b80271a861b840b7402782a6009a0b6c62f00ee34ec28984bf0baa0734235807b0b9a34cc0b68d4302df1c243528755100222320b6c4bf0baa14f42078c6308ce211440b85f906ea1382083c1cd1f52073404c805b020e05b47308109044a10a496a416d8132016c0e6816f020e026402d807702e238dc25f821702d905c669e84371a5d041e04c805b039a183c0b881071c7505c61218037274e10a40b841078132016c12183c3038a03c62ea807700f6041c25f8513044603c4959881684474a9c73841079c5639fc9228f69020d07162ea809900ee01ec69d947100d105c676b8ed91f6a013c9f58fe682db4a9c72f4077874a064c04c8d1f02da0a640e6853900ee088c2358171038a15b4669802d04be0984162892b22ae174c20341c59a3e05b414c82bf044611ac66985a704bd022601689c1011105b60e692d70446064c04c80771a3e07142cd81d302da33642ae802d033a18220b6c1930132347c0e6853900ee088c273824527463fc409e843f121205b41e88f8711061e1a1e8c46b00f6338466d8cc90baa01141e842238132064c11183a59f5207321cbc057096103160a580c48207040c80a4351806e10ca198cbfd09e50c3e15f8c1a85eb0afc22342db88923962020c04128bd000e0208002853b0c4c1d2429b8082309213ac04122dd09c6020908484cb4b440e6422d808208b2115c0410455093696081cc847f3b140e6414182820bd2034c46100d1031604180c4838b073470e81d32282071466f8db7005a15740ce41c5a5ae14e4669802d038a389c1ff8e3a838b450413b84032636054c5f486cf0942071210bc5d51136085c31a8f750ab2086c2159082844b3b94743422380ee05c40b781cc82e3347c0e691410a724b5c71d8e3908d618bc1988d9882df10a4575416d887e05bc8cf8223149905260ff86fa820f175431782751f9903de0a281c4804f14f4013408f899e041a03bc05b1b910176684805b839a016c03b805d0536347c14c846b011e37c4132825f19a5023e14c8429274e05247068e13072e363401a8ac502da08fa02ec08f01ee0a74187805c81ef023c0b882db01ee38320b8cd171a76144c69e863b0532183c12685830a7a32749ca8c46811f34bc72f8dff1cba0894289846b0936023c9224077839a139c138829b00ee0a7416d817080ef0a6429c842908fa01dc548429b80b63872138c1cd053609c2187c265053211ac63f825f19bd0a7668b890519810a6e14d829d05b731cc856429d9dca37da14dd2d70535093669e8d43044249142c1824c853710dc69e427180b6073469792d7044b13fc6ff405d80ba33320a4d0ad0f0e3b042218ee2811f12fc3fb87fb0f12209c7ad84f11c361c1c3848e250a7a1bdc9ce405d805a13b202dc1cd1a3e023c02e93b5029238dc6698513097e00c402d92350f0a113421187f701f24c4490341499c1a333c25f8513005a113421187851c26056c07c853d2091017604784e7069a45040b880311fe210fc1a6853925ae0524112805d110612646dc42258062338467293f30baa09cc7b54171823612e466741498a723fc421f834d25ae11ac03d840f24be4eac755835105de098414b814904be09bc6648ce109864daa047c171011e38e4138803108a2183c71b829b2752334c16d822521a61e0418781430f120a5c7c3819504c238cc26b92e285370a6c28984bf28f60a74834870902b62b146de42719bee183c70680f7275209c470940f78a2612fca3d9069083a3632047cdf11c7210bc28984e5011e38ec28985d504e6156c31785f71d7a212467288210d4a1c2407b408f883611ac307853d081e1274262826105de0a5c12f8ce1011e18bc64d44e58a2612fc14d92a724720a7214dc109053510be2748e8084e318dc3528709160a1834584417189ce4b5c20d84e500624b5c8a0807b02e23a1c6db8273098604e4046936d0f0d05c629c92d709ce11ac13885070806054c0b893ff038a03e45fe815b09ea33842178ce48a0f04f401892450b061fdc3fe87890ef23d6c04685071c6509c629c92d709ce103c9d58ff1087e497c138850d02a64ffc01380f904c2395c669450d806204f48698ce107fe336a272cdf71c1e046c26192a684e301dc13844c18eea25cc3bb44b9805a017224ec53d081e131489a44998f0e1f8214ec46b248a126c989429b8a2612fc29e904902b641a2126c6a5049909be3ca87f7237d05260b78149233e142c111c0ef21910176235807b098604e40ce90650f0e3b043ed86171e09016e0188f5b0f0e01143c6881d0f1635ac3fa8ec104de050c2358f05260a482c02e900100b60a6c14e8499093a12bc2c38223237213943ec84c10971141e31b86a50b6113fe72f84e91cc113d6016877e885f) (ReplayFast.packedGroup 6 0x13400082bf08a63e7c20b83210e0204ac05084531f3e1f9403f830309ce2b1c1ad828d06a22b241b5816d1c9e06642d481ef1585075e195804d039a000415f81d7087e110410b821d082e009438b853720c2120c31284a3086216ec7e9421d81e60c840d782bf08f20b9a10bc1d7088210fc195804d039a000415f803503aa105c01287170a6e41847d982a70c4a03bc7af89e11f5a035a0eac001009a073419581d703aa03ce21f87170a6e41845268fcb01e641120ebc32b009a073400082bf03ae3e7c20b41d7865601340e680011f3e07561908129857e04a20d7c529158101ce0ac8cf3145d016e929823b1c550136026804f90f60732026c001009a347c0d7805b009e025c039404f827e14a415f85a7009d016e09f8529057e09b4027809700b5013e058814d11e628a40ad828f27aa013a0d7cd1f027e01340d78ce121da3a020d7cd1f000204fc136808b0476013455c8cdc809b347c02681ae838b04fc0e241af812e3662026cd1f027e00d429481cd00020afc058814d2326013421481af099623cc0d190fb02b605f42488ff5239203e402741af839a000468f804d085204fc15f81d50922022c11d8e36809b053409f82bf009a132c0d181ae809b02c40a69193010600d415f804d08360a8c0eb91091d01075e09f826d011608ec73f8e0d07b208845a241d58496155c0d192fd211a1a442b785d082bf04d47ea8819043904c604c818902be28940d48131199241446da41c58132057c20241af851e1244514411f823e20641eb419194362afc2558abc82af294c52282d3149504ce06c942924f904a614882f514ed045e3258ac68003000470e409f8e2e14dc04f40f18e2e14dc7cf8a4d087e110410a90610c4a03cca3f4001839a03740008d1e813f154455484490ffe115c28540778dd21b840b64075800e34a2000c0011c7501ce55c8cca8003025c0008d9880b72ae4662404f9e72022a000c1cd00b601640398001016214a40268e1b1e3a0fbc92984bd097e1e3c3c3878d1cba1f9c76087af0282389429b871727be142a026c08525fa068c2d38493097a0752000c243009a04a44ee80b10a52494c3c787870f1a1f9c76087f50f5e08ec0278559000201d49ef816e800339fc715846f1d9246d43218000809f2774929823b027e14a459e804f1c5610940b74075899614dc1a880671ce20504745404fa4a61e1c403813f0a522cf42fd83b9013e05b2026c24308523b1c96a8e6f009e0134086844127d101ce0e6805900b638740428073083614a409f8075029a4d5c5148a3d1472494c2f385ed0f0e117c52083d90722044a03ac13f010a01cc97592530f0e1e3440e82930836064453f8a8315021c0423b853707b101ce214825105c6430a02dcab919a501660038e3c802b05341494007838a01d40e68073000e0164a1a8299002a016c30780990a520adc5498537064201da06fc0b1022d001e02c8075039a01cc003801500b650d414c860f0132037c8ff814b056e057c0c48a4881bf336c1e78cdc80ef105c5474073839a01d402c8007002a016c294807700e603c402c40738c1e026415b82990ada01cc660824b0852099c69983e3079e34ec23d8d43082e18fc62140738ada00f4669824b0852099c0398e2680ef01dc68f409f82c64d8a03bc059027e01dc6f84073853209a40399253007e250203bcc73083d01ce09f83e304d20b64929878f0f1a1f243d7807280eb0164003846b039a01d403b8ce123fe04bc0a581571b7238bc0ae84c30a520b0a03bc1cd00ea0164003845919a647fc0a581571b5e057426183b680eb347c02c8e3b04da31cc929402f856e124411c400780b637240178059209a1e643d7800700ea114c924924b1c4d00be02c80ff005e37c203ac0751a3d001e02d8283002a01d407f800703ae00bc26c8f0326ba04cc22c835480eb016c55c8dc880b3387400ac01519a6071455c8088806303fc2948aa0802b015c00a80310132183c71d827b01bd00c60e6803701120714307813f0062138c2148ed725aa00fc07c90bf1c6d00c604481c50baa40d42f282431c7218bc6cc8f750252389a00ac059039a334c04481c508d604fc2948e3904a210a403a80f9002a00c48a287870f1a3b043d781af07c20bbc14b809f007e00d476b40159c7200549738e0e802b10a412880751c0e02240e280850132183c2f285d5206a00d486181051dae005410b829300ee362202cc0891be200c404481c5228a01643c3422384fe10f210bc2eb05e20f3423a40df807a090c06f41c580b637220cac4cd099e48848ab416f89963aa495540df85e20bac1e69403057a037c915416da0b238ca044c1cd01ba347a03bc14d277a43ea02ec2fb0f2a44ba02dc05b013201dc235860f09d6017478287970ff248d471b405d99a6073404492e700ba03c67728e3880bb387402dc08901320174042805b04f600f4078840326360c040a9819527462fa437c8afd046a0f4c7d140f18112026402e808500b607340788057020e4ea4016807704f60dec0b6860f08a2135c0b780870f1a207471f82531c4d05be0a18b8f098e38ca0b6ce7f09aa3a12078c08901320174042805b04f601dc30781cd08a203c408393a906f6135c66f8ce5098e337202ec08900ba3c0c68f405d839a064c04c8fa900b9041e228870481e309ec121922305d6)))) (q (q (q (ReplayFast.packedGroup 6 0x1c6dd80971a81007e000824d005e00040e68537003e11442ec80470132015403f943501ba07ac181857d041a009418484f7222e085403b8aed0566418c8f9819080ef17642b28ade80ab00040e685d9005e011c00f811304ca1144302807700aa13e431284f70992112c11f84310b76162c0604055839a11442ec805503d5044e000802f0bb2045c08984f90c4a04c62db823e822700040898603039a11442ec81eb022e166c2f28007047e17142db85c1113e189446588cf11a6141445182cf065e1f5410184df02c222b490d885c822700040e684510bb207ac00081170226176411f85c50b6e227c31288cb119e234c28288d7065e1f541018161091a076c45640c1818200bc0e68537008e04c2060c6f9018104c6831815919e647ba02ac1cd0a6e01545ff906304fe0e7408f8f4c80ef04dc0ac4055801a00747a580d908e647cc1fd8f4c805f0004126800100ee50d400f8047013200bc90b8543039a11442ec807f03d6037401c823f026216dc2c790eb15da16943ae818b222e00a4159831900a904c63128627029e063c109820f031600a2017c1cd08a2176403f81eb126a00bc9fa8287070a15c40c3827480ef00041268543008e007c03b81590261045e00f8001086208fa00fc001039a11442ec8047003e01fca1a87e503d63c0c126802f28ee13e456f93f5071e2bb2017c1cd08a2176403f81eb126a06942a193f50eba2bb200fc001005e007a060c1cd08a21764113402fa5ce073200fc001049a02640008047005e037c00f815919e607340608025061201ca060c3bd039a11442ec80c10c0a0a6c56f941109fa3024106401f8002093400085d9039a011c01780df022e04dc0028adf08a2140427e820d264a050400f815d0a09007e00f8dbd07d622c40cf8418828309fc13a888f27f9045e000824d000200bc08b81cd08a2176408f814104ca18141ce8f4d041a036a0a0c001005e037c08b811f039a11442ec8adf000a083400e919308323d3208fc1cd08a2176427d850103d63d0c88b41178bb20734228827f049a099456f80050a0213f41069325003a223c8c991d905d5030e1458274805f000404c80470312047c6798159005e07342288e6f0bb207342288035022e057447781eb126a4fd4388871909a2062c244942901b2030c802822f0c0904de0e684510bb209941d386048257176403a80e3050a09d208fc001005e01de00081cd0bb21bdc52b826100ed045e8848db4822b1a542a685788227073422885d90c0a170411f40c1871e4fd428084fd041a3d34060832481bf31ec0e640c5859607aa061c5d9126a4fd43ae824c81430bb417882ab281901de02381c5035101d656f800522d901762ec85c50b6e0ba44f4405b839a11442ec8b0101c61812023c0830002001c02d8451008e0a842594047808e030a02dc047009b001c26e4047800208ac195402f8a860932000c0070002011c026802f00b601d402e8e510a52047c018405d800e36cc717815d02be14a4229807f000e119402281472212017494c8e2b02da174c57a8a510a0607aa03ac04d00b6114c017814b01be013402d803902960454050800100ea0f8c0238007013214a406284bd022633ac03b8e9e8227001c1f681ed19ce07f440f4075805e011c03a40a180b601340a591fe80ef03fc28f8163257a42f40d6405b8002001c023802f00b601dc22a8e7519e6022c3c687af0a52001c1eb8dba80ef001c6a68cff1a7214a408f405b805e01340238001000e016c26580b11a8211541e080771c5e14a4929878f0f1a1f9c3d781411f6e3a940ad853702dd01de0038d4108aa022c3c7878d0fce1ebc03a83e300ee056c29481aa80ef4aac1a486e906fd01d60038e7480b700bc0238001000e01d422a83c100b6001c294808b0f1a1ebc0508fb680eb353469c83ed1a8900be026887b005d00c60038da0805f14a40038001008e00bc026803100ea025c6dd4075800e353467f815d221229440af8d450a6e353a018c047005e001c018800102b601d404b8dc104da1012018c135027e33fa017c04d029a3e840189333029a011c00082bf01320a3c248802f145204fc2274031829a02c40238001057e026403b91f321760aec01888f302fa20fc7ae82c6806302640238001057e01dc8f990bb0576053400392d902264bf424980310976113a018c007149228ac0b181971a8a00c46734113857e0a3c24880a1148d01de08280b1029a464c01a80990106011c00082bf022601dc26582b721f6068c18e828f04660b0203bc493000e12ec03b4113806a05340588001057e4bf406c811702260e2c1c6849114520afc2488a7b09b62a1a08bc0470187001c8848e828143058c7244077800e44246a2404d800e1374023c001057e02640e6804d0656011c01282bf082e14dc38b84cb079641847d6841106260ccc19f876f06520afc7e38123061e0a5413c4047800207340268047065601dc0ea8453025601fc181870108a60c8407f80571e0e286c06191f306b2066471781171c6501de0798f9e808f0cac02681cd00020afc04c81d708a604ac0238025882e00944da87170a6e3e4a023c1d701420cac02681cd09ce000409b83210e022b2c2948ac1158e01dc325804680ef01dc676413788a601fc29b813681430cac02681cd08a6000415f8f9f0642105c0d781cd0656) (ReplayFast.packedGroup 6 0x11e09f80468283435c669413da89607dc77d411d823a05ac0a284852145005600a807e826f050c289870e826711741ae413183022954596845a82574c9c23f411d82d602ac6e693470479046e04081ea822f17641644113861a05fc1e980aa81e700040e681830a72044c07981771fe210fc5268509208a0302089c1770a76060c97d8113128a0f6c7c841138a7605dc6e6847081f74f6480c40f3839a03cc21f8ff081e744f4029800b002e05dc07981cd0a7246042848871038e4df406b40f3933e14e40e640b38ce602cc18f40eb8d1a1bea072c449233205ac00b80ab025a0f4ca0c40e38102112431080770a1d036e8c090a30152036620081531f46034c29e81c881a710040a98fa305fa4b9406a807f17fe3bec8ea9272819f0c6c0288090818f061498b40c588a215f45af40c388a606048959469084202aa032c4cb0302019201cc45328ce00e406e944881831c8c0c28388817301e487440b584da18d42ea8079005a079c80c40ada1fa028c16a8091023a083c014409387b6024a050d27106ba0f54056409f89523bea04dd4351c4d0266156902301563e34028817f118d00060008d62812f0c1c080408394da0b345424047a28e1e343d7804680ff005c00580d080f705240ff9412805f179415f81930e02105c1848feb005d01de26486d103d501ae27387090a2e18fc92e401d803a02d484680fa80bb0844715405980d6293c06340558ca24dca026c16b1b3e224c0a28403019e070a023c5290f0501161f583e30dd500be7ec8e32804b0df4132400d84ca3cf413a40058dde10ea000c05900020e940028025000209340e684510bb214e429e8aa500b608fa002c025039a11440008ff1004a09340268025039a000429e8005005e020c006801d08a239bc11f804702a606f40df8df901ae151c364911713660a5c2db826504c201140b38e5711a612dc45c4047804a08fc02681cd000214f4017800500ba09942b685b7008e015202ec025000a00bc0e680010a7a013411f805d08a239bc2ec809900ee2ffc83181e506be011c1d1858f0b7e23ec7d183b51152233c469889f22a222c203bc2610106003400e800101b2034c34c89bf074603e407581871812011472b93f280bb073422885d920d6015413f822300ba099202ac00d003a37e4099404d800a00940e684510bb21814000853d005e003400e823f0b6e26cc4d4872517fe01340df8f471c7d01360e684510bb2181411f85b7136615b413a80d92852034c4df92f704fe0152017c025049a00940e68451005e07fc2ec81eb000214f4026814502a60392026c001004a00bc0e6853d08a217640f58087000a0b6c2c7823f0b7e16dc132804d03fe062c03b8f312872036203bc001004a00bc0e6853d08a217640f58087000a0b6c2c7823f0b7e16dc132804d0b16144425e8e6f0df20e748468077058e4e2c06d40778132336472e9475084501360e6845103fe176413f900714123cc47d180c5028a0352017c025039a4b040028025039a11442ec860503d6000429e813105b5001601281cd08a200047f88025049a00940e684510bb2000429e8005028a054c0de81bf009a09943028a091bf2031400e800d01ae00bc501806702d2397a022c34f1a8500be02680250bb207342288001000a181429e8265037e0114138802f22da445c16f8067069e393a026c001000a054c01281cd0a7a01ec02692f51e7a030a026c001004a00140a981bf00f6073429e84510ae201343018f3d030e07fc1b6834f1c49013601281cd0002001422881bd037e01ec11f853d0bb209d40f781e900ee290c02681ea80ef443c2184005804a0734000853d08a2176400282a7038201ec03b82650c0a27141ce8df901a901de2ec82a700fe4bd4a088f0f042a18942a68076810f1a5c3eb4005804a073422885d901320004002860500f614f404381c3066e0bdc45e9116810f009411f8c01000101fe0e68451007a15c457e830103de09d479e8bff212a07fa002c23f0862073429e84510bb20424071812b15be001403a81c3053e073c0498f47064e2ffc1b7407b839a114423f8045086101de0dd865f01a901160e6853d2036011202dc1cd08a217642dd85c1136626a42e7860480ab16dc2e282db135207ac8b6804d9e8e0e62022c5d900b6038c132827f0089011e2ec862513524bb2022c38f27ea2b6c8b64025839a00947d480008063149c570402f9e2e401a012ce3b1a3e009401781cd0002011429c809f008e00c43c6881d000245046cc8ab31c7d011e66c8ce504da192c29386e1186e10e46508cdb074e0e445d28b1727e500c605c8f86805f00940e68001008a14e468f8031005e3384747802d0a4e45046dc8139098628dc1ca82e4805f00040e680450a723fc40128d1f009a011c1398cd3005a00ba026c7870fea1e24220826f213246d2023cf8719a500be2738087033a04f4017811a80633fc422085390906103c01881a701e5009671d8001039a01141a680250a7238fc29386e11c721a9402340459c6e126c022846900f6407c3fd8827097e144c03484f10ba60542023caf324f22bc2018c40f220a16ec196402f880609dc9d580a0804b4e9c078401f82a64642000c0011b91001e04181950025000600f80470002001c04c804d00620094a1a80dd1cea398c29483e309d6026a012c047003e)) (q (ReplayFast.packedGroup 6 0x20c4c0151c35061ea12800081d303a40004185a89600020c1c1830001060686e800082ff438c000417da0e600020bdc081040905de993800082eb02041004171802a4952064c081019105be04081fe82db460400040a9815200020b5cfe1000105a67b3800082cf02040f0405380a60002028c051000102de04080b682c7005415a415f856200020aec2af0001028e0518000829f005420b414b802a10620a4c0150825051e00a8290828b005414a4141802a387209ec01504ad04c600a825c825b005412a404b80960002093c01504b100a60408028815702ac00040a7814e0002092cefb0001044e0b58000820f05d400040dd96561a3c5fa80dd020e044c5f7412382a645e2089c4ab17f50446000807f01a24d9c05340a58002005405240dd81ba2c52083c4b5095e2fb206ec1231621033e00a8c18817b0004040813c8173000400a81f92182072c04840a5939a1e6c04840938002005406740898002014c1048efa80bb005418983170831011e040800106c2024c0554043851e00560898015004f03cc6e4401582263724000829d002a0374021802704fe4c3a013c027039a00542288fa7011238fc6f88e37078a389a021c001039a04b400a4027800200540e681070259005600a81cc803f042c00f4015824a0054000829d01ba042c83940158002049414e80dd1c7603cc021808920e60294669802d010a005401380d901724bac20a8431011a4e943c68127103a044402e8253008d02e6000812501ba0a74044808501724c32013c0011c760224092804301ba0a740528085004e2424839824105fe04c49d480bc8263000414e80dd01e602240528cd3005a005420a808d0f0e1fd48398409068e1abc91a8127800202946698089005a05c474140bd807a102412083471df20cc405e83f4824b3724089c001014a334c86b8088822339fc7438ab11d150376252800081730364149404d8a4e0132021c001204646047ff80f3053a04ac22081310172165433780430e4902e600082ad0c51026618a90ce80d325bc1b380690e961d0c634406986ce31ac3a88cb8809b0d8c1bb4015802a0732023c001014a334c72584bf1a8602e474840438a7a053a00dc513097e052200ac0dd1a3e000400a80a5028100560008015009a006c0a8804702260a74021919902d614f420780ab0132053a021cde91bc600040528cd30086057468485d500f201a204cc86109810056000804d02a2011c089829d014a408c156840b013240840a382ed0862468c65291ad00290136000801b009a0ab4055816b022205440238113053a0c747f28eab024e057c2a18293090211040a241118002408c2a1814e809b006c0a581130e4e013471f8001003605440528125087e05842a18111068a0cf41bc4161a1120002092c0010036054408980a5090215d42a1919902d606f400b80ab024a3aac000829d05e24a6c191834520e50136000804700360294669815f009a058c0aecde71d02414469f404d8002006c71f815d02261c9c0b3804d0002029466985431bd203fc299816116661cd439e8b31067e2c820b3c001003618c40b1854315de287c1f984af15d1058e026800082c3064c07f85330a862cba0afc001202e150c7e8415d8002044c0a8829d06390546000805102f6029a0a5c0010296029c09580010036029c0a78543087e42220a7c001264e120a0a5c00102d6006c05285432801011e0008113008e04b621a8ec482270004154817f0155011e000812d0226029c0ad919900364b0428880a519a6052c24380471bc5052e2438d3a825b000408980a702f60a748cc801b25820a0425685428227000402880172582114414e831d1d562094089814b15ee05ac204812d024a112426684cf037a15943028f310dfe1a341a3414b80021144028829d063a3aac41281130016254400b801b258214440528cd30a86102c17791e3014609840968125089212f426684cf025e159430286dd1a3e05260168b70828f000415682ee828b000414e82ad204604c4177800b0032120c8e589108263403400040c3807646c2032c01b00ca030a091c4a71625038e50f8a1b05a6285a061d46500010196000801b0996060411581cd01c6114c03293e3184209ac693406580020734071845301860194115801b01e648b420b82910549038e00081cd02460ac426581810236038c077812d27c60c32061c00102460ac426581810262030c077812d245a0d5c33881830945030e0408001010a048c0e6822b0036132c0c080f3284a143c10084792256341c17c80c314f104c600082d70002132c0c080ef27c600040918181099604b415881cd01e60c342298d08824700040c080aa818f48b400040c39b9e077c681401b839a0204000814500a2014c0058017014a132c0c080f3018e030c055824f055a05247558147026250547628fe700360b5c1499187250a048a0a4c001030202ac15684cb028a005c0968051264e4f8436a938100020514028818101560ab40a484a30ce64c9c762866d0ae6005c95184cb025a031c1ab838707264e5439186b115a60c8c74541498002132c0c094250a1e14dc0604147800205140298051018e0c740988fe51d560bc419f8fe6828b4c04000413180020294265818101e6005c028812d085a031c7559415026211e40894081810200020a1c68d0d6d) (ReplayFast.packedGroup 6 0x150c29381bb158101ce960870080d301940dd80728063013c04180cf018e01a403d8087018200c47e181408063340c07a8d7f22e64f4c01840c18282192c05f83eb1bcd02fe0e6872b15961cbc3a38acd158201dc051c4791575021e041804f00f6073406780690282060c395845102da0a1402683230a22424404380e11aa21ad406a80a30d1e3b1409780a722b608840ad82dd20721e343d7827d0c7e3e6c6f44087a1220a1422880c706260c441a28133075a021c05180a709f60472051c01700162452043c45101fa050436580cd017e4a1495b81d10052031410c80a30c4101ee39583a7074601ec6b68edb01aa01fc1898bff010e0474075407b8e560734067834f07460e9c0c1816d0d92030437d80a90e3e1a5c34a831d008603541a085bc80d3060c0e6872b009608340538185026201ec0b6850100d2057c15c407b8096029c106818300f6057c08f824c82bf00d4109804280f71cac0e6813100f60c8a098c0350332046e0ff813080f7073402580a7006a1cac1d383a302be0de427d81e9026211e403d811a82bf1a346b68afc819f033c395854306f201343468d6d21223b6c1d38391062a035403f81c309161252069c04b006a00a41078090819f073400a872b0a86011c0f28f27029e05c422880d300860e8401e815f0e4a2ffc06b80e901c2033c034415f87ba057c0554171809608340c28174829f489c17b80aa8197150c026404f810607343958171034a053c0a581ed034e0e7419f833d0352013c0e0872b0a8608540a0820b0196087c2998dc2838300546414097851200e2027c72b010605c40e681ed029e052c19f833d035206940d3805d009e01fc06a822915fa034434d8097038108a6395808302e207340a7814b067e0cf40d4804f034a069c03f805d007a07061b980a709f6047402141a982960cf40d281a703da05c40d4807708a605b403f80a70a02120c02181c1070600f49c7868a8353052c19e833f0352150c1c08f0e83331ae41a2834300d905d60e6872b0a86489c3928669090605d4034413b882a33e409d8d3282eb07fc3584083810608a45444083839a1cac041816580ee011a041ca83039a11440418a770e9e1d245428165150d020e04181cd03322a1453c874d08f229fa03bc07702ea12020b6c45100ee05d41264083839a1cac079814104522a2479381e5008e05b40e2845122da2a1c1dc8401075629dc19a83390e8a020a114ca830e5e1cd439e8a87150a49ec53b4227873e053a112c1d70761088e107815482cf012c20d8167006e01b20e0c0370381039e07380e084433d8c0a080e30126067a10ec33f029505de0bb809e843311fc2e382c680af014c02591830f360cd402b4033824a029c01991b11d760204076818f0242070a0a5c1a50295085e0c292f1014d07b60d281ec818700d40614215806a01b2102c1090391036606c817c804b00940c741e988a217fc08d410f834a10340be40ff8112015a061c10900d900ee01b810f038100e60e6802f9c760504061803908a6519c017403988a600e47cf803b018638ec02780ff028238dc1f38e2681873ea46e4403b88a607fc23f4039807207a4061803b009608340c282051e1600ec02580a701da0834109c1e102fd081604881af041e02dc03641e1821a0706102806c809309840e0804903990776025810d0179075e0f080a0833f0d1407040ed862a03b4073819f00da07740eb4211811202420f1c15101520c72067c3450672035a05cc0cf007a02e2067c0d501a22bf434d80970173051c0678a28814b00f40f580a503c602e2100c3130622058a038c037040207fc038420d80960492104c1af014904c60258035014e0494037c071132e01ba02bc057026104b602b812c824f015c093406f80de334a038c07119a501b60368cd2821f043c6694105820a334a086c10d19a508161238cd2840708dc66942018496334a0ffc42919a504260848cd2806700cc6694035806a334a01bc03719a5012e0258cd281b7036c0e6406b8c1e01aa003c603000d073e1cb8140802b02c400a407780ee073a0fec513090d027604e814083f7098c0a04021804206220fcc563028102be2fe80ae82cb1d6c0b2411f81e6047a0bcc9dd02f101be025806e80e3012c038406d809601b20fbd2e719a5023e089808e83df08a40a0413599f204d468441ed8676052a01cc039039907ae01e80a503f20c040a3407780ee03020bac4f90a0205d405541e988a6015c9e641e78892423c85041e598fa49dc055411d831e0242069c3af075a0c0402140af8a9e2cd200ac017015e070a000c001002a0472056c0d30001020600a8001010202b204fc015013e00020f0c08108b904ce0408132818303040004091802a0244000411b8236000206cc0d90001036e06d80008167020405940a181420002072c0e5000104ae0958000818b020406240fd810203f203bc08100ed01ee040807a83bf0fcc0004055802a015208fc015023d05e600a817883b7005426941d78102005415141d5802a42aa0e7c08107910716851800083870b5400041c1802a169a0dec01503f506ee00a8964835f00547dc41ad802a19420d4c0151645004e0408012834f00544e241a5877600020d1c0810af9067e040825a833b02041274199802a08620cad199000106460408230831f08b4000418b9b9a))) (q (q (ReplayFast.packedGroup 6 0x6601a801c802f00d41828017016205340a881dd01a1005e182800b0dea19a402580a7006a001443d800703260f8405083ab008603b463d81c2800b000c18081d310f60d7c00381930032001416e8017153a2874074819f01c22b5c1a080470319005e0018007032621ec00c800505ba050418081d306be0f8400b859b003e03a40cf80e1049200940c6802d94be0b4c5514025828229b41698b04803f000c2cd8a1901c606342e38a20803703c404c40178d16001643d801907c2002c00b8049060200f400381930096083403881e10036061400e8d3d003e058c04f81af01a6083c29b806d020203bc05b80bb01ba14dc0028059028649ca00fc04b014e0614106800b000e064c078817f002a506c0768167042a2adc778401d8096061400f401987c2002c00b8301007a001c00c804b041a07840c2801d003f078c009401d827e012c0538185007a0784038820d003a14dc0c180f1030202f40d7820f01de01b405b80bb146e28cc2538a34803b012c05381850092064c00a81c3283603b406b849302820f7c5418e7f0c8e3a0200dc04b014e083401e806e802f114408c812b002d006686b8006802f0c0437b83b3029a11440eb943c8027012c11180908023000c07992351c95001e003800b800638fa003cdc9039a0f84003800b0096029c0d8800d81e6077c0618089006a012c053853d02d200ec1a180b3108624343bb400b9b920734003853d07c20812003cdc9039a14f457b8007010a05041f0800d0022041c009800b002e086c0f782d3059a01a429e81c902162bdc0a080f3274a0b1c5418fa3038a083c021907b0b8207aa00bc53d039203e40168af700be01247f9400b9b92073429e83e10026072407c8007204a002c030401387c237240e6800715ee14f4008815b001a0504079812f02a6409422a87870f3e38dc0098db91c5e40f41b2801a8027372407981cd07c214f4006800702a638dc01684bf002604dc6d740139b92073457b83e10a7a001c008815b02a6050422a8f65001207346e4800715ee04bc812878b1ad605040a98455010a051c54182d31f090046006802d0282021409181c7014e115409d80f9007e387c046400d822603da005c14107c218aa003cdc9074a347a001c72b00620124001826104ea001c0058141002205040188003000e002c0068dc907d602fc563400d82821cac01880490006098413a800700160034008c1a500ba07b40b182c0801b1cac0e68031009211440b28003000e032c005c049001a484c0fd8df0800f000c0188261000e181c0244007806209840e680030e56012422882750ae215b40b28011000e002c0f88125014e0244100801300ba06b40d981950449004e39586b3069d004639581cd0062012422881650006098413a80891ee2024402580ff06760c8a003c1cd000600c4130804904ea024c2b684510e56001c0488017105a217c00981a50666018c0a480110295004e39580130399003e0d29386800f0734018826100921cac22885690ada15c402983130396049401486b303e6007439581cd0062012422881650006098413a8f0b0602003c09d8055013a076c1b4400380321cac00383131e4a000c02e81cd00620124228801382ca0d3a003c1cd00620124228816f0e5609840098019004a11fc05780032442001c00f81a302ed009613280570121006639581cd00620124228816504c2004c001856d06e224ac00c834e803f09340128542802700c4009800c803301740f6821d022e172a009c1cd00620124228816f000609843958ebb012a026c00582270a8e0d7c092908706a5000e01883a5000600360fc8df080071cac0e68031074a0034079826100260654089808f002e014c055804901ca4b2c0b1800300ea0992009c72b039a00c41d2800d01e6098402484510de2006405380a1003e01ac009848109a206e4247817b075101ae018826100920064092818504ca00f4104401f88a206d424040198e56073401883a5001a0124130804b0032002c00b922f250e007c2b680fe801b098438082f308a205bc7988f3d001a07d48c1821080d304e46db404783de2992018c04701061cac0d281a7006201a42f2806b00e610041d281a502fa02240c581b700860354081803d0d362bf2039c3a5034e05244f2833d000204ec05c406b874a0e6c0a340698e5606940d3804d00d606cc03480aa80d71cac0d281a7009a01ac0db833d01d2062c18e406b80fe0494034c297074a07340a080f30e5612042288e8100d601dc746404d834a06fc0dc81bd00fe029a023c1cd00620504079872b009a011c21f845108a601cc1f2816100f638bc69f8db901b6054c09c81e500d2290203dc1410c9603cc3958b0704fa0ee406d81e480ef036c0a34073809a011c0398ac115961d1c563407381460732023c04d006203cc3958047064600c4079872b039a011c026814108fe3d8c039827d14de0b4c56540738e5603cc023806984fa1d243978acc809f00e40a3404d839a00c40a080f30e56013476d92790686013c762805b04020b1a027c311062602b4380404d80621cac079814f069d00c604181cd0e56013c018809708a6013403b806902de1bfc346834e80d30734026872b08a601dc0a08323235a09f47b180bf05a61d24537404d839a114c04b872b0a86011c039804c8063013c395803100d2) (ReplayFast.packedGroup 5 0x1c2f280391a3d006e010801b004605040038d3b1a8212fc24d86350baa0ff40ef89d28047435c0a0800720321e1c3fa92351d06378c31a80b5003e2bba010c0f3006200840118187005e050400390190f0e01e407990d71bd22d846bf402f800e340c67c81351a8201f42618463005e17541854023892e008c86b8d1e804703cc0a080071bd203ec681401b800e179401c40079c76001c00d8d1f0046037c00540239e06026c0a092490f521eb43fa8d6b1f82087c91a8e0c8037006c681803d0045011608d81cc801b00340e6403380660732021c0d9039900fe0fb81cc800b0014094403d95ee0732018d477039900be0028fda805b3e9c0e64029800a06aa012c00518c1000e0018dea8047000c6a140218a6e073200fc53d0399006e001800f074a37aa007c1cd15ee3722003c003000a073471d800701e62bdc72581df0a2607f424d815b15ce2afc02680a7031601440074007a1ae3722002c1cd000e00141f181408033008c088869f1869005e01a801a800b005c02580a7006a0834002800b000e064c00c809b18f60054014820f023a50ec00ec445003704140ee40198072005c002800b1c5e062408d801901e2216c71581df009e126c53e4019800a38bc0c480170236008400d81450031006e00b804b030a00d41068005000e064c1f081e1003a06bc0ac8cf30d99006671781791505005e003800502820f8c00b90d71a65005e04d802e800b001400b8031024e0504003819307c2007c00d8019008600b200cc003000a005c018812707c2050416381cf207e0d7c0058019004a081c2d1806714d204541f84019802e00140188127028221ec00c801702820014018903f024e001c1f4835f0016179437b92c114de1d84342928314e21dec35e887f008900c6001801706be002c2cd803d00621bdc023802d040e0094355803e808f005c01e801f00360504003819307c2010e17e83a10d9a065c0d0815701ce038a01fc00b18f6077c1f08ec508a2001c0a082c703261abc02d85c10126181407081e701c606840cd86cd02ae0334040402d805a050201ec0030b36001c00b800506be002c044812d0d5e0bf41a0803d040e50aa01ec017000a02240968341077e001a018c005028221ec00c401f82820b341688a6a803729cc0a040198092010c53940178236012c0538185006a0834002800b000e064c00c8017029a006c036801f016d006e02580a7030a083404481af003604f200cc20d05fa00640188215011204f2018c04b014e06141068191003f506c10780f10121005e00b804b014e061401a820d000a21ec005800703260f8457e810d0032506c63d804302e5)) (q (ReplayFast.packedGroup 4 0x401b80b103c20672000c009025e002c00880050006000400d800d006a05540588017017a08548c880188013003c0048001002900460a8800a801b019400540018002002e00180450006002c00880130186042404481d50019004e007800900264f4c008801589de3724009801f0a52008404540118036001c00780050012000c009801d028238e43238023006e00949e981e100220c6c101815d041e067403680a501de02dc064926b23dd0046002801b000e0044001821703020c742c6801501da085458d8c33156e0b82012c003002200ec0b482030185008e0048048803b002471d40139a3e003e01c8009800a002c00f8011000600f401f80df0066004c0078d3b1a7a12fc0ec83c72812208c0048d410f42063c9078cf9006a0054090801c8027004c0a040219e6e00a2009c01f0016001c001800f049a144409f80290f561e2424f808b228a0984134802b1c4e01040098d98801f003c005401f82b6004200dc0050309004600280a6800f000c10640058096000e0a08007004240643c387f5000a008c0088002800b006c0548023000e179401c802703be00146818d3b003e043c289849b0049001600d8023004e02a400385e50072050480c87870fea00bc01684410062043c0024031815205ac021402fa46a378a011d0d70043) (ReplayFast.packedGroup 0 0x36004400580070006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29098 : (runProg 6 (evenMask 217) (s29098,get4 s29098 0) p29098).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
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
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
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
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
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
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 47] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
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
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 41, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6409 := (m.poolC false [20, 33] [24] 0 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6411 := (m.poolC false [20, 33] [58] 0 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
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
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h34 h36 h38 h44 h46 h72 h74 h85 h98 h99 h103 h108 h110 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6409 u21 21) u34 34) u85 85) u98 98)
  have u89 := (R (R (R (R Z6410 u21 21) u34 34) u85 85) u98 98)
  have u59 := (R (R (R (R Z6411 u21 21) u34 34) u85 85) u98 98)
  have u123 := (R (R (R (R Z6412 u21 21) u34 34) u85 85) u98 98)
  have u35 := (R (R (R (R (R Z7588 u21 21) u34 34) u85 85) u98 98) u99 99)
  have u33 := (R u37 (R u35 (R u1 Z1672 1) 35) 37)
  have good : Claims4 f s29098 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3661,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u27 Z941 27),Z4708,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1644,Z5403,Z1644,Z1644⟩,⟨Z2796,Z7507,Z2796,Z2796⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3880,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1137,(R (R Z4807 u8 8) u72 72),Z1137,Z1137⟩,⟨(R (R (R Z2061 u72 72) u103 103) u120 120),(R (R Z5784 u36 36) u120 120),(R (R (R Z2061 u72 72) u103 103) u120 120),(R (R (R Z2061 u72 72) u103 103) u120 120)⟩,⟨(R u57 Z2951 57),(R (R Z7760 u34 34) u98 98),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u44 Z585 44),Z4148,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u74 Z1350 74),(R (R Z4895 u8 8) u72 72),(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2418,Z6931,Z2418,Z2418⟩,(R Z3208 u110 110)⟩,⟨⟨Z765,(R Z4432 u36 36),Z765,Z765⟩,⟨Z1526,Z5137,Z1526,Z1526⟩,⟨(R u35 Z2597 35),Z7296,(R u35 Z2597 35),(R u35 Z2597 35)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3750,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1002,(R (R Z4748 u8 8) u72 72),Z1002,Z1002⟩,⟨(R (R u35 (R Z1786 u33 33) 35) u36 36),Z5462,(R (R u35 (R Z1786 u33 33) 35) u36 36),(R (R u35 (R Z1786 u33 33) 35) u36 36)⟩,⟨Z2847,(R (R Z7575 u21 21) u85 85),Z2847,Z2847⟩⟩,⟨⟨(R Z324 u8 8),(R (R Z3988 u8 8) u72 72),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1173,(R (R Z4833 u8 8) u72 72),Z1173,Z1173⟩,⟨(R (R Z2219 u108 108) u123 123),(R Z5848 u120 120),(R (R Z2219 u108 108) u123 123),(R (R Z2219 u108 108) u123 123)⟩,⟨Z2998,Z7849,Z2998,Z2998⟩⟩,⟨⟨Z648,Z4186,Z648,Z648⟩,⟨(R u27 Z1395 27),Z5005,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2444,(R (R Z6963 u21 21) u85 85),Z2444,Z2444⟩,(R Z3258 u123 123)⟩,⟨⟨Z789,Z4528,Z789,Z789⟩,⟨Z1543,Z5170,Z1543,Z1543⟩,⟨Z2651,(R (R Z7330 u21 21) u85 85),Z2651,Z2651⟩,Z3443⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3803,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1026,(R (R Z4766 u8 8) u72 72),Z1026,Z1026⟩,⟨(R u101 Z1892 101),Z5530,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2869,(R (R Z7609 u21 21) u85 85),Z2869,Z2869⟩⟩,⟨⟨(R u74 Z496 74),(R (R Z4021 u8 8) u72 72),(R u74 Z496 74),(R u74 Z496 74)⟩,⟨Z1202,(R (R Z4852 u8 8) u72 72),Z1202,Z1202⟩,⟨(R u46 (R u37 Z2284 37) 46),(R (R Z6721 u34 34) u98 98),(R u46 (R u37 Z2284 37) 46),(R u46 (R u37 Z2284 37) 46)⟩,(R u57 Z3112 57)⟩,⟨⟨(R u46 Z687 46),(R Z4298 u120 120),(R u46 Z687 46),(R u46 Z687 46)⟩,⟨(R u91 Z1428 91),Z5076,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R (R Z2483 u108 108) u110 110),(R (R Z6999 u34 34) u98 98),(R (R Z2483 u108 108) u110 110),(R (R Z2483 u108 108) u110 110)⟩,Z3275⟩,⟨⟨Z822,Z4596,Z822,Z822⟩,⟨(R u27 Z1565 27),Z5190,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2687,Z7395,Z2687,Z2687⟩,Z3540⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3835,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1095,(R (R Z4787 u8 8) u72 72),Z1095,Z1095⟩,⟨(R u37 (R u35 Z1969 35) 37),Z5725,(R u37 (R u35 Z1969 35) 37),(R u37 (R u35 Z1969 35) 37)⟩,⟨(R u57 Z2915 57),(R (R Z7649 u34 34) u98 98),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u27 Z522 27),Z4056,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1229,(R (R (R Z4872 u8 8) u72 72) u120 120),Z1229,Z1229⟩,⟨(R u46 (R Z2353 u38 38) 46),(R (R Z6845 u34 34) u98 98),(R u46 (R Z2353 u38 38) 46),(R u46 (R Z2353 u38 38) 46)⟩,(R u46 Z3172 46)⟩,⟨⟨Z729,(R Z4356 u120 120),Z729,Z729⟩,⟨Z1501,Z5099,Z1501,Z1501⟩,⟨(R Z2564 u34 34),(R (R Z7095 u21 21) u85 85),(R Z2564 u34 34),(R Z2564 u34 34)⟩,Z3296⟩,⟨⟨Z913,(R Z4658 u120 120),Z913,Z913⟩,⟨Z1606,Z5361,Z1606,Z1606⟩,⟨(R u101 Z2740 101),(R (R Z7445 u34 34) u98 98),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3670,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z967 91),(R Z4718 u120 120),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1649,Z5409,Z1649,Z1649⟩,⟨(R Z2802 u120 120),Z7520,(R Z2802 u120 120),(R Z2802 u120 120)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3884,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1141,(R (R Z4812 u8 8) u72 72),Z1141,Z1141⟩,⟨(R u121 Z2096 121),(R Z5807 u120 120),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 Z2955 57),(R (R Z7764 u34 34) u98 98),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u74 Z602 74),Z4156,(R u74 Z602 74),(R u74 Z602 74)⟩,⟨(R Z1355 u89 89),(R (R (R Z4900 u8 8) u72 72) u120 120),(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R Z2430 u103 103),(R (R Z6936 u34 34) u98 98),(R Z2430 u103 103),(R Z2430 u103 103)⟩,Z3219⟩,⟨⟨Z772,Z4460,Z772,Z772⟩,⟨Z1530,(R Z5148 u36 36),Z1530,Z1530⟩,⟨(R Z2616 u59 59),(R (R Z7307 u21 21) u85 85),(R Z2616 u59 59),(R Z2616 u59 59)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3756,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1008,(R (R Z4753 u8 8) u72 72),Z1008,Z1008⟩,⟨Z1863,Z5473,Z1863,Z1863⟩,⟨(R (R Z2856 u103 103) u120 120),(R (R Z7580 u21 21) u85 85),(R (R Z2856 u103 103) u120 120),(R (R Z2856 u103 103) u120 120)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z3998 u8 8) u72 72),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1182,(R (R Z4837 u8 8) u72 72),Z1182,Z1182⟩,⟨(R u44 Z2226 44),Z5854,(R u44 Z2226 44),(R u44 Z2226 44)⟩,(R Z3074 u59 59)⟩,⟨⟨Z668,Z4246,Z668,Z668⟩,⟨(R u27 Z1400 27),Z5026,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u46 (R u44 Z2448 44) 46),(R (R Z6969 u21 21) u85 85),(R u46 (R u44 Z2448 44) 46),(R u46 (R u44 Z2448 44) 46)⟩,(R Z3263 u123 123)⟩,⟨⟨(R Z799 u8 8),Z4542,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1547,Z5177,Z1547,Z1547⟩,⟨Z2658,Z7338,Z2658,Z2658⟩,Z3469⟩⟩,⟨⟨⟨(R u35 (R u1 Z104 1) 35),Z3814,(R u35 (R u1 Z104 1) 35),(R u35 (R u1 Z104 1) 35)⟩,⟨Z1030,(R (R Z4770 u8 8) u72 72),Z1030,Z1030⟩,⟨(R u101 Z1901 101),Z5584,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2873,(R (R Z7625 u21 21) u85 85),Z2873,Z2873⟩⟩,⟨⟨(R u74 Z500 74),(R (R Z4028 u8 8) u72 72),(R u74 Z500 74),(R u74 Z500 74)⟩,⟨Z1208,(R (R Z4856 u8 8) u72 72),Z1208,Z1208⟩,⟨(R u101 Z2316 101),(R (R Z6769 u34 34) u98 98),(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u121 Z3132 121)⟩,⟨⟨Z700,Z4308,Z700,Z700⟩,⟨Z1447,(R Z5084 u120 120),Z1447,Z1447⟩,⟨(R u57 Z2490 57),Z7032,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3279⟩,⟨⟨(R Z829 u72 72),Z4614,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u27 Z1572 27),Z5214,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2694 u120 120),(R (R (R (R Z7413 u21 21) u34 34) u85 85) u98 98),(R Z2694 u120 120),(R Z2694 u120 120)⟩,Z3550⟩⟩,⟨⟨⟨Z182,Z3860,Z182,Z182⟩,⟨Z1109,(R (R Z4794 u8 8) u72 72),Z1109,Z1109⟩,⟨(R u37 Z1973 37),(R Z5747 u120 120),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z2931 121),Z7679,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u91 Z546 91),Z4104,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R Z1249 u120 120),(R (R (R Z4879 u8 8) u72 72) u120 120),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z2388,Z6880,Z2388,Z2388⟩,(R u46 Z3178 46)⟩,⟨⟨Z747,Z4368,Z747,Z747⟩,⟨Z1507,(R Z5105 u36 36),Z1507,Z1507⟩,⟨Z2574,(R (R Z7108 u34 34) u98 98),Z2574,Z2574⟩,Z3303⟩,⟨⟨Z922,Z4666,Z922,Z922⟩,⟨Z1623,(R (R Z5378 u36 36) u120 120),Z1623,Z1623⟩,⟨Z2755,(R (R Z7451 u34 34) u98 98),Z2755,Z2755⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3694,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z977 91),Z4728,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1653,(R Z5413 u120 120),Z1653,Z1653⟩,⟨Z2811,(R (R Z7529 u34 34) u98 98),Z2811,Z2811⟩⟩,⟨⟨(R Z295 u72 72),Z3891,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R Z1145 u85 85),(R (R (R Z4816 u8 8) u36 36) u72 72),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z2112,(R Z5813 u120 120),Z2112,Z2112⟩,⟨(R u121 Z2975 121),(R (R Z7768 u34 34) u98 98),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R Z616 u108 108),Z4164,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u91 Z1379 91),Z4943,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2435,(R (R Z6946 u21 21) u85 85),Z2435,Z2435⟩,Z3239⟩,⟨⟨Z776,(R Z4476 u36 36),Z776,Z776⟩,⟨Z1535,(R (R Z5153 u36 36) u120 120),Z1535,Z1535⟩,⟨(R (R Z2641 u99 99) u123 123),Z7318,(R (R Z2641 u99 99) u123 123),(R (R Z2641 u99 99) u123 123)⟩,Z3380⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3776,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1014,(R (R (R Z4758 u8 8) u36 36) u72 72),Z1014,Z1014⟩,⟨(R (R (R Z1868 u98 98) u99 99) u108 108),Z5480,(R (R (R Z1868 u98 98) u99 99) u108 108),(R (R (R Z1868 u98 98) u99 99) u108 108)⟩,⟨Z2861,(R (R Z7586 u21 21) u85 85),Z2861,Z2861⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R (R Z4006 u8 8) u72 72),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1194,(R (R Z4844 u8 8) u72 72),Z1194,Z1194⟩,⟨(R u44 Z2233 44),(R Z5863 u120 120),(R u44 Z2233 44),(R u44 Z2233 44)⟩,(R (R Z3099 u108 108) u123 123)⟩,⟨⟨Z673,Z4264,Z673,Z673⟩,⟨(R u27 Z1404 27),Z5039,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u44 Z2453 44),Z6979,(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3267⟩,⟨⟨Z804,Z4552,Z804,Z804⟩,⟨Z1551,Z5181,Z1551,Z1551⟩,⟨(R Z2668 u36 36),Z7349,(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3475⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3823,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1034,(R (R Z4777 u8 8) u72 72),Z1034,Z1034⟩,⟨(R u101 Z1934 101),(R Z5676 u120 120),(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨Z2877,(R (R Z7630 u21 21) u85 85),Z2877,Z2877⟩⟩,⟨⟨(R u74 Z506 74),(R (R (R Z4036 u8 8) u72 72) u120 120),(R u74 Z506 74),(R u74 Z506 74)⟩,⟨Z1216,(R (R (R Z4862 u8 8) u36 36) u72 72),Z1216,Z1216⟩,⟨(R Z2325 u110 110),(R (R Z6806 u21 21) u85 85),(R Z2325 u110 110),(R Z2325 u110 110)⟩,(R u121 Z3142 121)⟩,⟨⟨(R u74 Z708 74),Z4322,(R u74 Z708 74),(R u74 Z708 74)⟩,⟨Z1476,Z5088,Z1476,Z1476⟩,⟨(R u121 Z2523 121),Z7056,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3283⟩,⟨⟨(R (R Z878 u85 85) u89 89),Z4632,(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,⟨(R u91 Z1586 91),Z5283,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2699 u120 120),(R (R Z7422 u21 21) u85 85),(R Z2699 u120 120),(R Z2699 u120 120)⟩,Z3566⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3866,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1113,(R (R Z4798 u8 8) u72 72),Z1113,Z1113⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R Z5764 u36 36) u120 120),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R u121 Z2940 121),(R (R Z7693 u34 34) u98 98),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u91 Z555 91),Z4124,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R (R Z1253 u72 72) u120 120),(R (R Z4886 u8 8) u72 72),(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨Z2403,(R (R Z6891 u34 34) u98 98),Z2403,Z2403⟩,Z3193⟩,⟨⟨Z755,Z4404,Z755,Z755⟩,⟨Z1511,Z5113,Z1511,Z1511⟩,⟨Z2585,(R (R Z7132 u34 34) u98 98),Z2585,Z2585⟩,(R Z3312 u120 120)⟩,⟨⟨Z929,Z4676,Z929,Z929⟩,⟨Z1631,Z5385,Z1631,Z1631⟩,⟨Z2768,(R (R (R (R Z7491 u21 21) u34 34) u85 85) u98 98),Z2768,Z2768⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3743,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z985,(R (R Z4738 u8 8) u72 72),Z985,Z985⟩,⟨Z1657,Z5441,Z1657,Z1657⟩,⟨Z2824,Z7564,Z2824,Z2824⟩⟩,⟨⟨Z300,(R (R Z3980 u8 8) u72 72),Z300,Z300⟩,⟨Z1158,(R (R Z4826 u8 8) u72 72),Z1158,Z1158⟩,⟨(R u44 (R u35 Z2172 35) 44),Z5820,(R u44 (R u35 Z2172 35) 44),(R u44 (R u35 Z2172 35) 44)⟩,⟨(R u121 Z2979 121),Z7814,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z642,Z4178,Z642,Z642⟩,⟨(R u91 Z1388 91),Z4959,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u46 Z2439 46),Z6956,(R u46 Z2439 46),(R u46 Z2439 46)⟩,Z3246⟩,⟨⟨Z781,Z4512,Z781,Z781⟩,⟨Z1539,Z5162,Z1539,Z1539⟩,⟨(R (R Z2646 u99 99) u123 123),(R (R (R (R Z7322 u21 21) u34 34) u85 85) u98 98),(R (R Z2646 u99 99) u123 123),(R (R Z2646 u99 99) u123 123)⟩,Z3386⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3786,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1019,(R (R Z4762 u8 8) u72 72),Z1019,Z1019⟩,⟨(R u37 Z1885 37),Z5491,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2865,(R (R (R (R Z7593 u21 21) u34 34) u85 85) u98 98),Z2865,Z2865⟩⟩,⟨⟨(R u74 Z488 74),(R (R Z4014 u8 8) u72 72),(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R Z1198 u85 85),(R (R Z4848 u8 8) u72 72),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u44 Z2242 44),(R Z5869 u120 120),(R u44 Z2242 44),(R u44 Z2242 44)⟩,(R (R Z3103 u108 108) u123 123)⟩,⟨⟨(R u46 Z680 46),Z4284,(R u46 Z680 46),(R u46 Z680 46)⟩,⟨(R u91 Z1424 91),Z5067,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2470,Z6990,Z2470,Z2470⟩,Z3271⟩,⟨⟨Z813,(R Z4584 u36 36),Z813,Z813⟩,⟨(R u27 Z1558 27),Z5185,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2677,(R (R Z7359 u34 34) u98 98),Z2677,Z2677⟩,Z3512⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3829,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1038,(R (R Z4783 u8 8) u72 72),Z1038,Z1038⟩,⟨(R u37 (R u35 Z1959 35) 37),Z5700,(R u37 (R u35 Z1959 35) 37),(R u37 (R u35 Z1959 35) 37)⟩,⟨Z2881,Z7640,Z2881,Z2881⟩⟩,⟨⟨(R u74 Z510 74),(R (R Z4044 u8 8) u72 72),(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R Z1225 u8 8),(R (R (R Z4866 u8 8) u36 36) u72 72),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u46 Z2345 46),(R (R Z6819 u34 34) u98 98),(R u46 Z2345 46),(R u46 Z2345 46)⟩,(R u121 Z3150 121)⟩,⟨⟨(R Z721 u110 110),Z4344,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R Z1496 u89 89),Z5095,(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨Z2541,Z7071,Z2541,Z2541⟩,Z3290⟩,⟨⟨Z898,Z4640,Z898,Z898⟩,⟨(R u91 Z1596 91),Z5318,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u101 Z2729 101),Z7431,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3574⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3875,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1133,(R (R (R Z4803 u8 8) u36 36) u72 72),Z1133,Z1133⟩,⟨Z2048,(R Z5776 u36 36),Z2048,Z2048⟩,⟨(R u57 Z2947 57),Z7728,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z565,Z4132,Z565,Z565⟩,⟨(R (R Z1331 u10 10) u25 25),(R (R (R Z4890 u8 8) u72 72) u120 120),(R (R Z1331 u10 10) u25 25),(R (R Z1331 u10 10) u25 25)⟩,⟨Z2411,(R (R Z6922 u34 34) u98 98),Z2411,Z2411⟩,Z3202⟩,⟨⟨Z760,Z4416,Z760,Z760⟩,⟨Z1518,Z5132,Z1518,Z1518⟩,⟨(R Z2591 u98 98),(R (R Z7136 u34 34) u98 98),(R Z2591 u98 98),(R Z2591 u98 98)⟩,Z3326⟩,⟨⟨Z933,Z4692,Z933,Z933⟩,⟨Z1640,Z5389,Z1640,Z1640⟩,⟨(R Z2777 u38 38),(R (R Z7498 u21 21) u85 85),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3663,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u27 Z945 27),(R Z4710 u120 120),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1646,(R Z5404 u120 120),Z1646,Z1646⟩,⟨Z2797,Z7509,Z2797,Z2797⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3881,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1138,(R (R (R Z4809 u8 8) u72 72) u120 120),Z1138,Z1138⟩,⟨(R (R (R Z2062 u72 72) u103 103) u120 120),Z5789,(R (R (R Z2062 u72 72) u103 103) u120 120),(R (R (R Z2062 u72 72) u103 103) u120 120)⟩,⟨(R u57 Z2952 57),(R (R Z7761 u34 34) u98 98),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u74 Z592 74),(R Z4150 u36 36),(R u74 Z592 74),(R u74 Z592 74)⟩,⟨Z1351,(R (R Z4896 u8 8) u72 72),Z1351,Z1351⟩,⟨Z2424,(R (R Z6933 u21 21) u85 85),Z2424,Z2424⟩,(R Z3209 u110 110)⟩,⟨⟨Z768,Z4448,Z768,Z768⟩,⟨Z1527,Z5145,Z1527,Z1527⟩,⟨(R u35 Z2600 35),(R (R Z7297 u34 34) u98 98),(R u35 Z2600 35),(R u35 Z2600 35)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3752,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1003,(R (R Z4749 u8 8) u72 72),Z1003,Z1003⟩,⟨(R (R u35 (R Z1787 u33 33) 35) u36 36),(R Z5467 u36 36),(R (R u35 (R Z1787 u33 33) 35) u36 36),(R (R u35 (R Z1787 u33 33) 35) u36 36)⟩,⟨Z2850,(R (R Z7576 u21 21) u85 85),Z2850,Z2850⟩⟩,⟨⟨Z343,(R (R Z3990 u8 8) u72 72),Z343,Z343⟩,⟨(R Z1174 u21 21),(R (R (R Z4834 u8 8) u72 72) u120 120),(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R (R (R Z2220 u99 99) u108 108) u123 123),(R Z5849 u120 120),(R (R (R Z2220 u99 99) u108 108) u123 123),(R (R (R Z2220 u99 99) u108 108) u123 123)⟩,⟨Z3052,Z7851,Z3052,Z3052⟩⟩,⟨⟨Z660,Z4224,Z660,Z660⟩,⟨(R u27 Z1396 27),(R (R Z5017 u36 36) u120 120),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2445,(R (R Z6966 u21 21) u85 85),Z2445,Z2445⟩,(R Z3259 u123 123)⟩,⟨⟨Z790,Z4532,Z790,Z790⟩,⟨Z1544,Z5171,Z1544,Z1544⟩,⟨Z2652,(R (R Z7331 u21 21) u85 85),Z2652,Z2652⟩,Z3446⟩⟩,⟨⟨⟨(R u35 (R u1 Z92 1) 35),Z3809,(R u35 (R u1 Z92 1) 35),(R u35 (R u1 Z92 1) 35)⟩,⟨Z1027,(R (R Z4767 u8 8) u72 72),Z1027,Z1027⟩,⟨(R u101 Z1893 101),(R Z5538 u120 120),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2870,(R (R Z7610 u21 21) u85 85),Z2870,Z2870⟩⟩,⟨⟨(R u74 Z497 74),(R (R Z4022 u8 8) u72 72),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1203,(R (R Z4853 u8 8) u72 72),Z1203,Z1203⟩,⟨(R u46 (R u37 Z2285 37) 46),(R (R Z6738 u34 34) u98 98),(R u46 (R u37 Z2285 37) 46),(R u46 (R u37 Z2285 37) 46)⟩,(R u57 Z3116 57)⟩,⟨⟨(R u46 Z691 46),(R Z4300 u120 120),(R u46 Z691 46),(R u46 Z691 46)⟩,⟨(R u91 Z1429 91),(R Z5078 u36 36),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R (R Z2484 u108 108) u110 110),(R (R Z7000 u34 34) u98 98),(R (R Z2484 u108 108) u110 110),(R (R Z2484 u108 108) u110 110)⟩,Z3276⟩,⟨⟨(R Z824 u72 72),(R Z4608 u120 120),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u27 Z1566 27),Z5191,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2688,(R (R Z7401 u34 34) u98 98),Z2688,Z2688⟩,Z3542⟩⟩,⟨⟨⟨Z175,Z3854,Z175,Z175⟩,⟨Z1106,(R (R Z4788 u8 8) u72 72),Z1106,Z1106⟩,⟨(R u37 (R u35 Z1970 35) 37),(R Z5734 u120 120),(R u37 (R u35 Z1970 35) 37),(R u37 (R u35 Z1970 35) 37)⟩,⟨(R u57 Z2916 57),(R (R Z7650 u34 34) u98 98),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u27 Z531 27),Z4080,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1232,(R (R Z4874 u8 8) u72 72),Z1232,Z1232⟩,⟨(R u46 (R Z2354 u38 38) 46),(R (R Z6846 u34 34) u98 98),(R u46 (R Z2354 u38 38) 46),(R u46 (R Z2354 u38 38) 46)⟩,Z3173⟩,⟨⟨Z733,Z4360,Z733,Z733⟩,⟨Z1502,Z5100,Z1502,Z1502⟩,⟨(R Z2567 u34 34),(R (R (R (R Z7097 u21 21) u34 34) u85 85) u98 98),(R Z2567 u34 34),(R Z2567 u34 34)⟩,Z3297⟩,⟨⟨Z914,(R Z4660 u120 120),Z914,Z914⟩,⟨Z1620,Z5367,Z1620,Z1620⟩,⟨(R Z2748 u85 85),(R (R Z7448 u34 34) u98 98),(R Z2748 u85 85),(R Z2748 u85 85)⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3689,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u91 Z970 91),(R Z4720 u120 120),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1650,Z5410,Z1650,Z1650⟩,⟨(R Z2803 u120 120),(R (R Z7523 u34 34) u98 98),(R Z2803 u120 120),(R Z2803 u120 120)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3886,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R Z1142 u85 85),(R (R Z4813 u8 8) u72 72),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u121 Z2100 121),Z5808,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z2956 57),(R (R Z7765 u34 34) u98 98),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u74 Z603 74),Z4158,(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R u27 Z1364 27),(R (R Z4901 u8 8) u72 72),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R Z2432 u103 103),Z6942,(R Z2432 u103 103),(R Z2432 u103 103)⟩,(R Z3233 u59 59)⟩,⟨⟨Z773,Z4464,Z773,Z773⟩,⟨Z1531,(R Z5150 u36 36),Z1531,Z1531⟩,⟨Z2621,Z7309,Z2621,Z2621⟩,Z3375⟩⟩,⟨⟨⟨Z35,Z3757,Z35,Z35⟩,⟨Z1011,(R (R Z4754 u8 8) u72 72),Z1011,Z1011⟩,⟨(R (R (R Z1865 u98 98) u99 99) u108 108),Z5474,(R (R (R Z1865 u98 98) u99 99) u108 108),(R (R (R Z1865 u98 98) u99 99) u108 108)⟩,⟨(R (R Z2857 u103 103) u120 120),(R (R Z7583 u21 21) u85 85),(R (R Z2857 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z4000 u8 8) u72 72),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1183,(R (R Z4838 u8 8) u72 72),Z1183,Z1183⟩,⟨(R u44 Z2227 44),Z5855,(R u44 Z2227 44),(R u44 Z2227 44)⟩,Z3089⟩,⟨⟨Z669,Z4254,Z669,Z669⟩,⟨(R u27 Z1401 27),Z5029,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u46 Z2449 46),(R (R Z6970 u21 21) u85 85),(R u46 Z2449 46),(R u46 Z2449 46)⟩,Z3264⟩,⟨⟨(R Z801 u8 8),Z4544,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1548,Z5178,Z1548,Z1548⟩,⟨Z2660,Z7340,Z2660,Z2660⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3816,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1031,(R (R Z4773 u8 8) u72 72),Z1031,Z1031⟩,⟨(R u101 Z1902 101),Z5586,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2874,(R (R Z7626 u21 21) u85 85),Z2874,Z2874⟩⟩,⟨⟨(R u74 Z501 74),(R (R Z4030 u8 8) u72 72),(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1210,(R (R Z4857 u8 8) u72 72),Z1210,Z1210⟩,⟨(R u101 Z2317 101),Z6776,(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u121 Z3136 121)⟩,⟨⟨(R u74 Z702 74),Z4312,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R (R Z1469 u21 21) u25 25),Z5085,(R (R Z1469 u21 21) u25 25),(R (R Z1469 u21 21) u25 25)⟩,⟨(R u57 Z2499 57),Z7033,(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3280⟩,⟨⟨(R u65 Z859 65),Z4616,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u91 Z1580 91),Z5233,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2695 u120 120),(R (R Z7415 u21 21) u85 85),(R Z2695 u120 120),(R Z2695 u120 120)⟩,Z3551⟩⟩,⟨⟨⟨Z187,Z3861,Z187,Z187⟩,⟨Z1110,(R (R (R Z4795 u8 8) u72 72) u120 120),Z1110,Z1110⟩,⟨(R u37 Z1974 37),(R Z5748 u120 120),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2932 121),Z7680,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u91 Z548 91),(R Z4108 u120 120),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R (R Z1250 u72 72) u120 120),(R (R Z4881 u8 8) u72 72),(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨Z2389,Z6881,Z2389,Z2389⟩,Z3180⟩,⟨⟨Z752,Z4380,Z752,Z752⟩,⟨Z1508,Z5109,Z1508,Z1508⟩,⟨Z2578,Z7113,Z2578,Z2578⟩,Z3306⟩,⟨⟨Z924,Z4668,Z924,Z924⟩,⟨Z1626,(R Z5379 u36 36),Z1626,Z1626⟩,⟨Z2762,(R (R Z7452 u34 34) u98 98),Z2762,Z2762⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3696,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u91 Z979 91),Z4730,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1654,Z5417,Z1654,Z1654⟩,⟨Z2813,(R (R Z7530 u34 34) u98 98),Z2813,Z2813⟩⟩,⟨⟨(R Z296 u72 72),(R (R Z3974 u8 8) u72 72),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R Z1146 u85 85),(R (R Z4819 u8 8) u72 72),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z2117,Z5814,Z2117,Z2117⟩,⟨(R u121 Z2976 121),Z7808,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z618,Z4168,Z618,Z618⟩,⟨(R u91 Z1380 91),Z4944,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u46 (R u44 Z2436 44) 46),Z6947,(R u46 (R u44 Z2436 44) 46),(R u46 (R u44 Z2436 44) 46)⟩,Z3240⟩,⟨⟨Z777,(R Z4500 u120 120),Z777,Z777⟩,⟨Z1536,(R Z5155 u36 36),Z1536,Z1536⟩,⟨(R Z2642 u123 123),Z7319,(R Z2642 u123 123),(R Z2642 u123 123)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3780,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1015,(R (R Z4759 u8 8) u72 72),Z1015,Z1015⟩,⟨(R (R Z1869 u99 99) u108 108),(R Z5484 u120 120),(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨Z2862,(R (R Z7587 u21 21) u85 85),Z2862,Z2862⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R (R Z4008 u8 8) u72 72),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R Z1195 u85 85),(R (R (R Z4845 u8 8) u72 72) u120 120),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u44 Z2235 44),(R Z5864 u120 120),(R u44 Z2235 44),(R u44 Z2235 44)⟩,(R Z3100 u123 123)⟩,⟨⟨Z674,Z4272,Z674,Z674⟩,⟨(R u91 Z1421 91),Z5041,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u44 Z2454 44),(R (R Z6982 u34 34) u98 98),(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3268⟩,⟨⟨Z806,(R Z4568 u36 36),Z806,Z806⟩,⟨Z1552,Z5182,Z1552,Z1552⟩,⟨(R Z2672 u36 36),Z7351,(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3508⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3824,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1035,(R (R (R Z4780 u8 8) u72 72) u120 120),Z1035,Z1035⟩,⟨(R u101 Z1935 101),Z5677,(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨Z2878,(R (R Z7631 u21 21) u85 85),Z2878,Z2878⟩⟩,⟨⟨(R u74 Z507 74),(R (R Z4038 u8 8) u72 72),(R u74 Z507 74),(R u74 Z507 74)⟩,⟨Z1219,(R (R (R Z4863 u8 8) u36 36) u72 72),Z1219,Z1219⟩,⟨(R u46 Z2332 46),(R (R (R (R Z6808 u21 21) u34 34) u85 85) u98 98),(R u46 Z2332 46),(R u46 Z2332 46)⟩,(R u121 Z3143 121)⟩,⟨⟨(R u74 Z709 74),Z4324,(R u74 Z709 74),(R u74 Z709 74)⟩,⟨Z1483,Z5090,Z1483,Z1483⟩,⟨(R u121 Z2529 121),Z7057,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3284⟩,⟨⟨Z883,(R Z4633 u120 120),Z883,Z883⟩,⟨(R u91 Z1590 91),Z5305,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2700,(R (R Z7424 u34 34) u98 98),Z2700,Z2700⟩,Z3568⟩⟩,⟨⟨⟨Z191,Z3868,Z191,Z191⟩,⟨Z1114,(R (R Z4799 u8 8) u72 72),Z1114,Z1114⟩,⟨(R (R (R Z2034 u8 8) u36 36) u38 38),(R Z5765 u36 36),(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R (R Z2034 u8 8) u36 36) u38 38)⟩,⟨(R u121 Z2942 121),(R (R Z7694 u34 34) u98 98),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u91 Z557 91),Z4126,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1307,(R (R Z4887 u8 8) u72 72),Z1307,Z1307⟩,⟨Z2404,Z6917,Z2404,Z2404⟩,Z3195⟩,⟨⟨Z757,(R Z4406 u120 120),Z757,Z757⟩,⟨Z1513,(R Z5128 u36 36),Z1513,Z1513⟩,⟨(R Z2588 u98 98),(R (R Z7133 u34 34) u98 98),(R Z2588 u98 98),(R Z2588 u98 98)⟩,(R Z3314 u120 120)⟩,⟨⟨Z930,(R Z4680 u120 120),Z930,Z930⟩,⟨Z1634,(R Z5386 u120 120),Z1634,Z1634⟩,⟨Z2771,(R (R Z7493 u21 21) u85 85),Z2771,Z2771⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3745,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z989,(R (R Z4740 u8 8) u72 72),Z989,Z989⟩,⟨Z1658,Z5443,Z1658,Z1658⟩,⟨Z2827,(R (R Z7567 u21 21) u85 85),Z2827,Z2827⟩⟩,⟨⟨(R Z321 u8 8),(R (R Z3982 u8 8) u72 72),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1167,(R (R Z4827 u8 8) u72 72),Z1167,Z1167⟩,⟨(R u44 (R u35 Z2175 35) 44),(R Z5839 u120 120),(R u44 (R u35 Z2175 35) 44),(R u44 (R u35 Z2175 35) 44)⟩,⟨(R u121 Z2980 121),Z7843,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z643,Z4180,Z643,Z643⟩,⟨(R u91 Z1390 91),(R Z4962 u120 120),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u44 Z2440 44),(R (R Z6959 u21 21) u85 85),(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3247⟩,⟨⟨Z783,Z4520,Z783,Z783⟩,⟨Z1540,Z5163,Z1540,Z1540⟩,⟨Z2647,(R (R Z7327 u21 21) u85 85),Z2647,Z2647⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3787,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1021,(R (R Z4763 u8 8) u72 72),Z1021,Z1021⟩,⟨(R (R u37 (R Z1888 u33 33) 37) u38 38),Z5492,(R (R u37 (R Z1888 u33 33) 37) u38 38),(R (R u37 (R Z1888 u33 33) 37) u38 38)⟩,⟨Z2866,(R (R (R (R Z7594 u21 21) u34 34) u85 85) u98 98),Z2866,Z2866⟩⟩,⟨⟨(R u74 Z489 74),(R (R Z4016 u8 8) u72 72),(R u74 Z489 74),(R u74 Z489 74)⟩,⟨Z1199,(R (R (R Z4849 u8 8) u36 36) u72 72),Z1199,Z1199⟩,⟨(R u44 (R Z2248 u36 36) 44),(R Z5870 u120 120),(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,Z3105⟩,⟨⟨(R u46 Z681 46),Z4286,(R u46 Z681 46),(R u46 Z681 46)⟩,⟨(R u91 Z1425 91),(R Z5069 u120 120),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2471,(R (R Z6996 u34 34) u98 98),Z2471,Z2471⟩,Z3272⟩,⟨⟨Z815,(R Z4588 u36 36),Z815,Z815⟩,⟨(R u27 Z1559 27),(R Z5187 u120 120),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2681,(R (R Z7360 u34 34) u98 98),Z2681,Z2681⟩,Z3536⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3830,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1039,(R (R Z4784 u8 8) u72 72),Z1039,Z1039⟩,⟨(R u37 Z1960 37),(R Z5703 u120 120),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2882,(R (R Z7644 u34 34) u98 98),Z2882,Z2882⟩⟩,⟨⟨(R u74 Z511 74),(R (R Z4046 u8 8) u72 72),(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R Z1226 u8 8),(R (R Z4869 u8 8) u72 72),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R u46 Z2348 46),(R (R Z6829 u34 34) u98 98),(R u46 Z2348 46),(R u46 Z2348 46)⟩,Z3155⟩,⟨⟨Z724,Z4348,Z724,Z724⟩,⟨(R (R Z1498 u85 85) u89 89),Z5096,(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,⟨Z2554,(R (R Z7072 u34 34) u98 98),Z2554,Z2554⟩,Z3291⟩,⟨⟨Z901,Z4644,Z901,Z901⟩,⟨(R u91 Z1597 91),Z5331,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u101 Z2732 101),(R (R Z7434 u34 34) u98 98),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3575⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3876,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1134,(R (R Z4804 u8 8) u72 72),Z1134,Z1134⟩,⟨(R (R Z2058 u103 103) u120 120),(R (R Z5779 u36 36) u120 120),(R (R Z2058 u103 103) u120 120),(R (R Z2058 u103 103) u120 120)⟩,⟨(R u57 Z2948 57),(R (R Z7744 u34 34) u98 98),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z570,Z4140,Z570,Z570⟩,⟨Z1344,(R (R Z4891 u8 8) u72 72),Z1344,Z1344⟩,⟨Z2412,Z6927,Z2412,Z2412⟩,(R Z3205 u110 110)⟩,⟨⟨Z761,Z4420,Z761,Z761⟩,⟨Z1519,(R Z5134 u120 120),Z1519,Z1519⟩,⟨(R Z2592 u98 98),Z7168,(R Z2592 u98 98),(R Z2592 u98 98)⟩,Z3339⟩,⟨⟨Z934,(R Z4696 u120 120),Z934,Z934⟩,⟨Z1641,Z5390,Z1641,Z1641⟩,⟨(R Z2778 u38 38),(R (R Z7499 u21 21) u85 85),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3665,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u27 Z954 27),(R Z4712 u120 120),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1647,Z5405,Z1647,Z1647⟩,⟨(R Z2800 u120 120),(R (R Z7512 u34 34) u98 98),(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨Z247,Z3882,Z247,Z247⟩,⟨Z1139,(R (R Z4810 u8 8) u72 72),Z1139,Z1139⟩,⟨(R u57 Z2067 57),Z5793,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 Z2953 57),(R (R Z7762 u34 34) u98 98),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u74 Z593 74),(R Z4152 u36 36),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u74 Z1352 74),(R (R (R Z4898 u8 8) u72 72) u120 120),(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2427,Z6934,Z2427,Z2427⟩,(R Z3210 u110 110)⟩,⟨⟨Z770,Z4452,Z770,Z770⟩,⟨Z1528,Z5146,Z1528,Z1528⟩,⟨(R u35 Z2604 35),Z7303,(R u35 Z2604 35),(R u35 Z2604 35)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3753,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1005,(R (R Z4751 u8 8) u72 72),Z1005,Z1005⟩,⟨(R (R u35 (R Z1788 u33 33) 35) u36 36),(R (R Z5469 u36 36) u120 120),(R (R u35 (R Z1788 u33 33) 35) u36 36),(R (R u35 (R Z1788 u33 33) 35) u36 36)⟩,⟨(R (R Z2853 u103 103) u120 120),(R (R Z7577 u21 21) u85 85),(R (R Z2853 u103 103) u120 120),(R (R Z2853 u103 103) u120 120)⟩⟩,⟨⟨(R Z347 u72 72),(R (R Z3992 u8 8) u72 72),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1180,(R (R Z4835 u8 8) u72 72),Z1180,Z1180⟩,⟨(R (R (R Z2221 u99 99) u108 108) u123 123),Z5852,(R (R (R Z2221 u99 99) u108 108) u123 123),(R (R (R Z2221 u99 99) u108 108) u123 123)⟩,⟨(R u44 Z3069 44),Z7852,(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨Z665,(R Z4240 u120 120),Z665,Z665⟩,⟨(R u27 Z1398 27),Z5021,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u46 (R u44 Z2446 44) 46),(R (R Z6967 u21 21) u85 85),(R u46 (R u44 Z2446 44) 46),(R u46 (R u44 Z2446 44) 46)⟩,(R Z3260 u123 123)⟩,⟨⟨Z793,Z4536,Z793,Z793⟩,⟨Z1545,(R Z5174 u120 120),Z1545,Z1545⟩,⟨Z2654,Z7332,Z2654,Z2654⟩,Z3463⟩⟩,⟨⟨⟨(R u35 (R u1 Z101 1) 35),Z3810,(R u35 (R u1 Z101 1) 35),(R u35 (R u1 Z101 1) 35)⟩,⟨Z1028,(R (R Z4768 u8 8) u72 72),Z1028,Z1028⟩,⟨(R u101 Z1898 101),Z5556,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2871,(R (R Z7623 u21 21) u85 85),Z2871,Z2871⟩⟩,⟨⟨(R u74 Z498 74),(R (R Z4024 u8 8) u72 72),(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1205,(R (R Z4854 u8 8) u72 72),Z1205,Z1205⟩,⟨(R u37 Z2291 37),(R (R Z6766 u21 21) u85 85),(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u57 Z3118 57)⟩,⟨⟨(R u74 Z698 74),Z4302,(R u74 Z698 74),(R u74 Z698 74)⟩,⟨(R u91 Z1430 91),Z5082,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R (R Z2487 u108 108) u110 110),Z7029,(R (R Z2487 u108 108) u110 110),(R (R Z2487 u108 108) u110 110)⟩,Z3277⟩,⟨⟨(R Z827 u72 72),Z4610,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u27 Z1570 27),Z5192,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2689,(R (R Z7411 u21 21) u85 85),Z2689,Z2689⟩,Z3545⟩⟩,⟨⟨⟨Z176,Z3858,Z176,Z176⟩,⟨Z1107,(R (R (R Z4789 u8 8) u36 36) u72 72),Z1107,Z1107⟩,⟨(R u37 (R u35 Z1971 35) 37),Z5736,(R u37 (R u35 Z1971 35) 37),(R u37 (R u35 Z1971 35) 37)⟩,⟨(R u57 Z2923 57),(R (R Z7651 u34 34) u98 98),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R u91 Z541 91),Z4088,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1238,(R (R Z4875 u8 8) u72 72),Z1238,Z1238⟩,⟨(R u46 (R Z2355 u38 38) 46),(R (R Z6847 u34 34) u98 98),(R u46 (R Z2355 u38 38) 46),(R u46 (R Z2355 u38 38) 46)⟩,(R u46 Z3174 46)⟩,⟨⟨Z737,Z4362,Z737,Z737⟩,⟨Z1504,Z5101,Z1504,Z1504⟩,⟨Z2568,(R (R Z7103 u21 21) u85 85),Z2568,Z2568⟩,Z3300⟩,⟨⟨Z918,Z4662,Z918,Z918⟩,⟨Z1621,(R Z5376 u36 36),Z1621,Z1621⟩,⟨Z2753,(R (R Z7449 u34 34) u98 98),Z2753,Z2753⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3690,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u91 Z971 91),Z4724,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1651,Z5411,Z1651,Z1651⟩,⟨(R Z2805 u120 120),(R (R Z7526 u34 34) u98 98),(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨(R Z272 u38 38),Z3888,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R Z1143 u85 85),(R (R Z4814 u8 8) u72 72),(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u121 Z2106 121),(R Z5811 u120 120),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2973 121),(R (R Z7766 u34 34) u98 98),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u74 Z605 74),Z4160,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u27 Z1371 27),(R (R Z4902 u8 8) u72 72),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R Z2433 u103 103),Z6944,(R Z2433 u103 103),(R Z2433 u103 103)⟩,(R Z3234 u59 59)⟩,⟨⟨Z774,Z4468,Z774,Z774⟩,⟨Z1533,(R Z5151 u36 36),Z1533,Z1533⟩,⟨Z2624,(R (R Z7310 u34 34) u98 98),Z2624,Z2624⟩,Z3376⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3763,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1012,(R (R Z4756 u8 8) u72 72),Z1012,Z1012⟩,⟨(R (R (R Z1866 u98 98) u99 99) u108 108),Z5478,(R (R (R Z1866 u98 98) u99 99) u108 108),(R (R (R Z1866 u98 98) u99 99) u108 108)⟩,⟨(R Z2858 u103 103),(R (R Z7584 u21 21) u85 85),(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4002 u8 8) u72 72),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1184,(R (R Z4842 u8 8) u72 72),Z1184,Z1184⟩,⟨(R u44 Z2229 44),Z5856,(R u44 Z2229 44),(R u44 Z2229 44)⟩,Z3093⟩,⟨⟨Z670,Z4256,Z670,Z670⟩,⟨(R u27 Z1402 27),Z5033,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u46 Z2450 46),Z6971,(R u46 Z2450 46),(R u46 Z2450 46)⟩,Z3265⟩,⟨⟨(R Z802 u8 8),Z4548,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1549,(R Z5179 u120 120),Z1549,Z1549⟩,⟨Z2662,Z7341,Z2662,Z2662⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3817,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1032,(R (R Z4775 u8 8) u72 72),Z1032,Z1032⟩,⟨(R u101 Z1903 101),(R (R Z5668 u36 36) u120 120),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2875,(R (R Z7627 u21 21) u85 85),Z2875,Z2875⟩⟩,⟨⟨(R u74 Z503 74),(R (R Z4032 u8 8) u72 72),(R u74 Z503 74),(R u74 Z503 74)⟩,⟨Z1212,(R (R Z4858 u8 8) u72 72),Z1212,Z1212⟩,⟨(R u101 Z2320 101),(R (R Z6793 u21 21) u85 85),(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u121 Z3137 121)⟩,⟨⟨(R u74 Z703 74),Z4314,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R Z1470 u25 25),Z5086,(R Z1470 u25 25),(R Z1470 u25 25)⟩,⟨(R u121 Z2516 121),Z7034,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3281⟩,⟨⟨(R u65 Z866 65),Z4620,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u91 Z1584 91),(R (R Z5273 u36 36) u120 120),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2696 u120 120),(R (R Z7419 u21 21) u85 85),(R Z2696 u120 120),(R Z2696 u120 120)⟩,Z3563⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3862,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1111,(R (R Z4796 u8 8) u72 72),Z1111,Z1111⟩,⟨Z2011,Z5750,Z2011,Z2011⟩,⟨(R u121 Z2933 121),Z7682,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u91 Z550 91),Z4112,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R (R Z1251 u72 72) u120 120),(R (R Z4882 u8 8) u72 72),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z2392,Z6882,Z2392,Z2392⟩,Z3186⟩,⟨⟨Z753,Z4388,Z753,Z753⟩,⟨Z1509,(R Z5111 u120 120),Z1509,Z1509⟩,⟨Z2580,Z7115,Z2580,Z2580⟩,Z3309⟩,⟨⟨Z925,Z4670,Z925,Z925⟩,⟨Z1627,Z5382,Z1627,Z1627⟩,⟨Z2764,Z7485,Z2764,Z2764⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3727,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u91 Z980 91),Z4732,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1655,Z5431,Z1655,Z1655⟩,⟨Z2815,Z7558,Z2815,Z2815⟩⟩,⟨⟨(R Z297 u72 72),(R (R Z3976 u8 8) u72 72),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1147,(R (R (R Z4822 u8 8) u72 72) u120 120),Z1147,Z1147⟩,⟨(R (R (R Z2164 u98 98) u108 108) u110 110),Z5815,(R (R (R Z2164 u98 98) u108 108) u110 110),(R (R (R Z2164 u98 98) u108 108) u110 110)⟩,⟨(R u121 Z2977 121),Z7811,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z621,(R Z4174 u120 120),Z621,Z621⟩,⟨(R u91 Z1381 91),Z4945,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u46 Z2437 46),Z6948,(R u46 Z2437 46),(R u46 Z2437 46)⟩,Z3241⟩,⟨⟨Z778,Z4504,Z778,Z778⟩,⟨Z1537,Z5159,Z1537,Z1537⟩,⟨(R (R Z2644 u99 99) u123 123),(R (R Z7320 u21 21) u85 85),(R (R Z2644 u99 99) u123 123),(R (R Z2644 u99 99) u123 123)⟩,Z3384⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3783,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1016,(R (R Z4760 u8 8) u72 72),Z1016,Z1016⟩,⟨(R (R Z1870 u98 98) u108 108),Z5486,(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,⟨Z2863,(R (R (R (R Z7589 u21 21) u34 34) u85 85) u98 98),Z2863,Z2863⟩⟩,⟨⟨(R u65 Z450 65),(R (R (R Z4010 u8 8) u36 36) u72 72),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1196 u85 85),(R (R Z4846 u8 8) u72 72),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u44 Z2236 44),Z5866,(R u44 Z2236 44),(R u44 Z2236 44)⟩,(R (R Z3101 u108 108) u123 123)⟩,⟨⟨(R u46 Z675 46),Z4278,(R u46 Z675 46),(R u46 Z675 46)⟩,⟨(R u91 Z1422 91),Z5065,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2455,Z6988,Z2455,Z2455⟩,Z3269⟩,⟨⟨Z807,(R Z4572 u36 36),Z807,Z807⟩,⟨Z1553,(R Z5183 u120 120),Z1553,Z1553⟩,⟨Z2675,(R (R Z7357 u34 34) u98 98),Z2675,Z2675⟩,Z3509⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3826,(R Z139 u99 99),(R Z139 u99 99)⟩,⟨Z1036,(R (R Z4781 u8 8) u72 72),Z1036,Z1036⟩,⟨(R u101 Z1941 101),Z5678,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2879,(R (R Z7633 u34 34) u98 98),Z2879,Z2879⟩⟩,⟨⟨(R u74 Z508 74),(R (R Z4040 u8 8) u72 72),(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R Z1222 u8 8),(R (R (R (R Z4864 u8 8) u36 36) u72 72) u120 120),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u46 Z2341 46),(R (R Z6814 u21 21) u85 85),(R u46 Z2341 46),(R u46 Z2341 46)⟩,(R u121 Z3144 121)⟩,⟨⟨Z711,Z4328,Z711,Z711⟩,⟨(R (R Z1494 u85 85) u89 89),(R Z5092 u36 36),(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,⟨(R u121 Z2532 121),(R (R Z7058 u34 34) u98 98),(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3285⟩,⟨⟨Z894,(R Z4636 u120 120),Z894,Z894⟩,⟨(R u91 Z1591 91),(R Z5308 u120 120),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u37 Z2703 37),Z7426,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3570⟩⟩,⟨⟨⟨(R Z192 u72 72),Z3873,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1115,(R (R Z4801 u8 8) u72 72),Z1115,Z1115⟩,⟨(R (R Z2035 u8 8) u38 38),(R Z5774 u36 36),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R Z7695 u34 34) u98 98),(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩⟩,⟨⟨(R u91 Z558 91),Z4128,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R Z1329 u25 25),(R (R Z4888 u8 8) u72 72),(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨Z2406,Z6920,Z2406,Z2406⟩,Z3197⟩,⟨⟨Z758,(R Z4408 u120 120),Z758,Z758⟩,⟨Z1514,Z5129,Z1514,Z1514⟩,⟨Z2589,(R (R Z7134 u34 34) u98 98),Z2589,Z2589⟩,(R Z3315 u120 120)⟩,⟨⟨Z931,Z4684,Z931,Z931⟩,⟨Z1635,Z5387,Z1635,Z1635⟩,⟨(R Z2774 u38 38),(R (R Z7496 u21 21) u85 85),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3746,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z999,(R (R (R Z4741 u8 8) u36 36) u72 72),Z999,Z999⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5445,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2829,(R (R (R (R Z7568 u21 21) u34 34) u85 85) u98 98),Z2829,Z2829⟩⟩,⟨⟨(R Z322 u8 8),(R (R Z3984 u8 8) u72 72),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1168,(R (R (R Z4828 u8 8) u36 36) u72 72),Z1168,Z1168⟩,⟨(R u44 (R u35 Z2179 35) 44),(R Z5843 u120 120),(R u44 (R u35 Z2179 35) 44),(R u44 (R u35 Z2179 35) 44)⟩,⟨(R u121 Z2981 121),Z7844,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z645,Z4182,Z645,Z645⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z4963,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨(R u44 Z2441 44),(R (R Z6960 u21 21) u85 85),(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3251⟩,⟨⟨Z784,Z4524,Z784,Z784⟩,⟨Z1541,Z5165,Z1541,Z1541⟩,⟨Z2648,(R (R Z7328 u21 21) u85 85),Z2648,Z2648⟩,Z3390⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3792,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1022,(R (R (R Z4764 u8 8) u72 72) u120 120),Z1022,Z1022⟩,⟨(R u101 Z1890 101),(R Z5503 u120 120),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2867,(R (R (R (R Z7595 u21 21) u34 34) u85 85) u98 98),Z2867,Z2867⟩⟩,⟨⟨(R u74 Z491 74),(R (R Z4018 u8 8) u72 72),(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R Z1200 u85 85),(R (R Z4850 u8 8) u72 72),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2276,(R Z5871 u120 120),Z2276,Z2276⟩,(R u57 Z3106 57)⟩,⟨⟨Z685,Z4292,Z685,Z685⟩,⟨(R u91 Z1426 91),Z5072,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2481,(R (R Z6997 u34 34) u98 98),Z2481,Z2481⟩,Z3273⟩,⟨⟨Z816,Z4592,Z816,Z816⟩,⟨(R u27 Z1560 27),(R Z5188 u120 120),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2682,(R (R Z7361 u34 34) u98 98),Z2682,Z2682⟩,Z3538⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3832,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1040,(R (R Z4785 u8 8) u72 72),Z1040,Z1040⟩,⟨(R u37 Z1961 37),Z5705,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2884,(R (R Z7647 u34 34) u98 98),Z2884,Z2884⟩⟩,⟨⟨Z512,(R (R Z4048 u8 8) u72 72),Z512,Z512⟩,⟨(R Z1227 u8 8),(R (R Z4870 u8 8) u72 72),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u46 (R Z2350 u38 38) 46),(R (R Z6843 u34 34) u98 98),(R u46 (R Z2350 u38 38) 46),(R u46 (R Z2350 u38 38) 46)⟩,Z3158⟩,⟨⟨Z726,Z4352,Z726,Z726⟩,⟨(R (R Z1499 u85 85) u89 89),Z5097,(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,⟨(R Z2562 u34 34),(R (R Z7082 u21 21) u85 85),(R Z2562 u34 34),(R Z2562 u34 34)⟩,Z3293⟩,⟨⟨Z910,Z4648,Z910,Z910⟩,⟨(R u91 Z1598 91),Z5338,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u101 Z2734 101),Z7440,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3579⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3877,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1135,(R (R Z4805 u8 8) u72 72),Z1135,Z1135⟩,⟨(R (R Z2059 u72 72) u103 103),(R Z5780 u36 36),(R (R Z2059 u72 72) u103 103),(R (R Z2059 u72 72) u103 103)⟩,⟨(R u57 Z2949 57),(R (R Z7745 u34 34) u98 98),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u44 Z574 44),Z4142,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u74 Z1345 74),(R (R Z4892 u8 8) u72 72),(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨Z2414,Z6928,Z2414,Z2414⟩,Z3206⟩,⟨⟨Z763,Z4424,Z763,Z763⟩,⟨Z1520,Z5135,Z1520,Z1520⟩,⟨(R Z2593 u98 98),Z7293,(R Z2593 u98 98),(R Z2593 u98 98)⟩,Z3341⟩,⟨⟨Z935,Z4700,Z935,Z935⟩,⟨Z1642,Z5394,Z1642,Z1642⟩,⟨Z2784,Z7501,Z2784,Z2784⟩,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3666,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u91 Z964 91),(R Z4716 u120 120),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1648,(R Z5408 u120 120),Z1648,Z1648⟩,⟨(R Z2801 u120 120),Z7519,(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3883,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1140,(R (R Z4811 u8 8) u72 72),Z1140,Z1140⟩,⟨(R u121 Z2093 121),Z5799,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2954 57),(R (R Z7763 u34 34) u98 98),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z596,Z4154,Z596,Z596⟩,⟨(R u74 Z1353 74),(R (R (R Z4899 u8 8) u72 72) u120 120),(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R Z2429 u103 103),Z6935,(R Z2429 u103 103),(R Z2429 u103 103)⟩,Z3211⟩,⟨⟨Z771,(R Z4456 u120 120),Z771,Z771⟩,⟨Z1529,Z5147,Z1529,Z1529⟩,⟨(R u35 Z2606 35),Z7304,(R u35 Z2606 35),(R u35 Z2606 35)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3754,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1007,(R (R Z4752 u8 8) u72 72),Z1007,Z1007⟩,⟨(R u35 (R Z1791 u33 33) 35),(R Z5470 u36 36),(R u35 (R Z1791 u33 33) 35),(R u35 (R Z1791 u33 33) 35)⟩,⟨(R (R Z2855 u103 103) u120 120),(R (R (R (R Z7578 u21 21) u34 34) u85 85) u98 98),(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z3996 u8 8) u72 72),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1181,(R (R Z4836 u8 8) u72 72),Z1181,Z1181⟩,⟨(R u44 Z2224 44),(R Z5853 u120 120),(R u44 Z2224 44),(R u44 Z2224 44)⟩,(R u44 Z3072 44)⟩,⟨⟨Z666,Z4244,Z666,Z666⟩,⟨(R u27 Z1399 27),Z5022,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u46 (R u44 Z2447 44) 46),(R (R Z6968 u21 21) u85 85),(R u46 (R u44 Z2447 44) 46),(R u46 (R u44 Z2447 44) 46)⟩,(R Z3262 u123 123)⟩,⟨⟨Z796,(R Z4540 u120 120),Z796,Z796⟩,⟨Z1546,Z5176,Z1546,Z1546⟩,⟨Z2656,(R (R Z7333 u34 34) u98 98),Z2656,Z2656⟩,Z3465⟩⟩,⟨⟨⟨(R u35 (R u1 Z103 1) 35),Z3811,(R u35 (R u1 Z103 1) 35),(R u35 (R u1 Z103 1) 35)⟩,⟨Z1029,(R (R Z4769 u8 8) u72 72),Z1029,Z1029⟩,⟨(R u101 Z1899 101),(R Z5568 u120 120),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2872,(R (R Z7624 u21 21) u85 85),Z2872,Z2872⟩⟩,⟨⟨(R u74 Z499 74),(R (R Z4026 u8 8) u72 72),(R u74 Z499 74),(R u74 Z499 74)⟩,⟨Z1206,(R (R (R Z4855 u8 8) u72 72) u120 120),Z1206,Z1206⟩,⟨(R u101 Z2313 101),Z6768,(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u57 Z3123 57)⟩,⟨⟨Z699,Z4304,Z699,Z699⟩,⟨Z1446,Z5083,Z1446,Z1446⟩,⟨Z2488,Z7031,Z2488,Z2488⟩,Z3278⟩,⟨⟨(R Z828 u72 72),Z4612,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u27 Z1571 27),Z5213,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2693,(R (R Z7412 u21 21) u85 85),Z2693,Z2693⟩,Z3546⟩⟩,⟨⟨⟨Z181,Z3859,Z181,Z181⟩,⟨Z1108,(R (R Z4793 u8 8) u72 72),Z1108,Z1108⟩,⟨(R u37 Z1972 37),Z5737,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R (R u57 (R Z2929 u25 25) 57) u59 59),Z7665,(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩⟩,⟨⟨(R u91 Z544 91),Z4092,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1248 u72 72),(R (R Z4876 u8 8) u72 72),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2382,Z6876,Z2382,Z2382⟩,(R u46 Z3177 46)⟩,⟨⟨Z739,Z4364,Z739,Z739⟩,⟨Z1505,Z5103,Z1505,Z1505⟩,⟨Z2571,Z7107,Z2571,Z2571⟩,Z3302⟩,⟨⟨Z920,Z4664,Z920,Z920⟩,⟨Z1622,(R Z5377 u36 36),Z1622,Z1622⟩,⟨Z2754,(R (R Z7450 u34 34) u98 98),Z2754,Z2754⟩,Z3603⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3691,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z973 91),Z4726,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1652,(R Z5412 u120 120),Z1652,Z1652⟩,⟨Z2806,(R (R Z7528 u34 34) u98 98),Z2806,Z2806⟩⟩,⟨⟨(R Z294 u72 72),Z3890,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R Z1144 u85 85),(R (R Z4815 u8 8) u72 72),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u121 Z2109 121),(R Z5812 u120 120),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2974 121),(R (R Z7767 u34 34) u98 98),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z608,Z4162,Z608,Z608⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R Z4903 u8 8) u72 72),(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨(R Z2434 u103 103),Z6945,(R Z2434 u103 103),(R Z2434 u103 103)⟩,(R Z3236 u59 59)⟩,⟨⟨Z775,Z4472,Z775,Z775⟩,⟨Z1534,(R Z5152 u36 36),Z1534,Z1534⟩,⟨Z2627,Z7317,Z2627,Z2627⟩,Z3378⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3775,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1013,(R (R Z4757 u8 8) u72 72),Z1013,Z1013⟩,⟨(R (R Z1867 u98 98) u99 99),Z5479,(R (R Z1867 u98 98) u99 99),(R (R Z1867 u98 98) u99 99)⟩,⟨Z2860,(R (R Z7585 u21 21) u85 85),Z2860,Z2860⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R (R Z4004 u8 8) u72 72),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1193,(R (R Z4843 u8 8) u72 72),Z1193,Z1193⟩,⟨(R u44 Z2230 44),(R Z5857 u120 120),(R u44 Z2230 44),(R u44 Z2230 44)⟩,Z3096⟩,⟨⟨Z671,Z4258,Z671,Z671⟩,⟨(R u27 Z1403 27),(R Z5038 u120 120),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u46 Z2451 46),(R (R Z6972 u34 34) u98 98),(R u46 Z2451 46),(R u46 Z2451 46)⟩,Z3266⟩,⟨⟨(R Z803 u8 8),Z4550,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1550,Z5180,Z1550,Z1550⟩,⟨Z2665,(R (R Z7343 u34 34) u98 98),Z2665,Z2665⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3820,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1033,(R (R Z4776 u8 8) u72 72),Z1033,Z1033⟩,⟨(R (R u101 Z1904 101) u103 103),(R Z5670 u36 36),(R (R u101 Z1904 101) u103 103),(R (R u101 Z1904 101) u103 103)⟩,⟨Z2876,(R (R Z7629 u21 21) u85 85),Z2876,Z2876⟩⟩,⟨⟨(R u74 Z504 74),(R (R (R Z4034 u8 8) u72 72) u120 120),(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1214,(R (R (R Z4861 u8 8) u36 36) u72 72),Z1214,Z1214⟩,⟨(R u101 Z2322 101),(R (R Z6796 u34 34) u98 98),(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u121 Z3138 121)⟩,⟨⟨Z705,Z4320,Z705,Z705⟩,⟨(R (R Z1473 u21 21) u25 25),Z5087,(R (R Z1473 u21 21) u25 25),(R (R Z1473 u21 21) u25 25)⟩,⟨(R u121 Z2519 121),Z7036,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3282⟩,⟨⟨(R u65 Z872 65),Z4624,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u91 Z1585 91),(R Z5281 u120 120),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2698 u120 120),(R (R Z7420 u21 21) u85 85),(R Z2698 u120 120),(R Z2698 u120 120)⟩,Z3564⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3864,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1112,(R (R Z4797 u8 8) u72 72),Z1112,Z1112⟩,⟨(R (R Z2032 u36 36) u38 38),(R (R Z5757 u36 36) u120 120),(R (R Z2032 u36 36) u38 38),(R (R Z2032 u36 36) u38 38)⟩,⟨(R u121 Z2939 121),(R (R Z7692 u34 34) u98 98),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u91 Z554 91),Z4122,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R (R Z1252 u72 72) u120 120),(R (R (R Z4885 u8 8) u72 72) u120 120),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨Z2401,(R (R Z6888 u21 21) u85 85),Z2401,Z2401⟩,Z3188⟩,⟨⟨Z754,Z4392,Z754,Z754⟩,⟨Z1510,Z5112,Z1510,Z1510⟩,⟨Z2582,(R (R Z7118 u34 34) u98 98),Z2582,Z2582⟩,(R Z3311 u120 120)⟩,⟨⟨Z927,Z4672,Z927,Z927⟩,⟨Z1628,Z5383,Z1628,Z1628⟩,⟨Z2766,(R (R Z7489 u21 21) u85 85),Z2766,Z2766⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3742,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z982 91),(R (R Z4735 u8 8) u72 72),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1656,Z5432,Z1656,Z1656⟩,⟨Z2819,Z7559,Z2819,Z2819⟩⟩,⟨⟨Z298,(R (R Z3978 u8 8) u72 72),Z298,Z298⟩,⟨Z1148,(R (R Z4824 u8 8) u72 72),Z1148,Z1148⟩,⟨Z2170,Z5816,Z2170,Z2170⟩,⟨(R u121 Z2978 121),Z7813,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z640,(R Z4176 u120 120),Z640,Z640⟩,⟨(R u91 Z1387 91),Z4957,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u46 Z2438 46),(R (R Z6949 u34 34) u98 98),(R u46 Z2438 46),(R u46 Z2438 46)⟩,Z3245⟩,⟨⟨Z780,Z4506,Z780,Z780⟩,⟨Z1538,(R Z5161 u120 120),Z1538,Z1538⟩,⟨(R (R Z2645 u99 99) u123 123),(R (R Z7321 u21 21) u85 85),(R (R Z2645 u99 99) u123 123),(R (R Z2645 u99 99) u123 123)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3784,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1018,(R (R Z4761 u8 8) u72 72),Z1018,Z1018⟩,⟨(R u37 Z1879 37),(R Z5490 u120 120),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2864,(R (R (R (R Z7592 u21 21) u34 34) u85 85) u98 98),Z2864,Z2864⟩⟩,⟨⟨(R u74 Z486 74),(R (R (R Z4012 u8 8) u36 36) u72 72),(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R Z1197 u85 85),(R (R Z4847 u8 8) u72 72),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u44 Z2239 44),Z5868,(R u44 Z2239 44),(R u44 Z2239 44)⟩,(R (R Z3102 u108 108) u123 123)⟩,⟨⟨Z679,Z4280,Z679,Z679⟩,⟨(R u91 Z1423 91),Z5066,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2469,Z6989,Z2469,Z2469⟩,Z3270⟩,⟨⟨Z809,(R (R Z4576 u36 36) u120 120),Z809,Z809⟩,⟨(R u27 Z1554 27),Z5184,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2676,(R (R Z7358 u34 34) u98 98),Z2676,Z2676⟩,Z3510⟩⟩,⟨⟨⟨Z141,Z3828,Z141,Z141⟩,⟨Z1037,(R (R Z4782 u8 8) u72 72),Z1037,Z1037⟩,⟨(R (R Z1957 u98 98) u110 110),Z5693,(R (R Z1957 u98 98) u110 110),(R (R Z1957 u98 98) u110 110)⟩,⟨Z2880,Z7638,Z2880,Z2880⟩⟩,⟨⟨(R u74 Z509 74),(R (R Z4042 u8 8) u72 72),(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R Z1224 u8 8),(R (R (R Z4865 u8 8) u36 36) u72 72),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u46 Z2342 46),(R (R Z6816 u21 21) u85 85),(R u46 Z2342 46),(R u46 Z2342 46)⟩,(R u121 Z3149 121)⟩,⟨⟨(R u74 Z714 74),Z4336,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R (R Z1495 u85 85) u89 89),Z5093,(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,⟨Z2537,(R (R Z7069 u21 21) u85 85),Z2537,Z2537⟩,Z3288⟩,⟨⟨Z896,Z4638,Z896,Z896⟩,⟨(R u91 Z1592 91),Z5312,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2722 u21 21),Z7429,(R Z2722 u21 21),(R Z2722 u21 21)⟩,Z3572⟩⟩,⟨⟨⟨(R Z193 u72 72),Z3874,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1132,(R (R Z4802 u8 8) u72 72),Z1132,Z1132⟩,⟨(R (R Z2036 u8 8) u36 36),(R (R Z5775 u36 36) u120 120),(R (R Z2036 u8 8) u36 36),(R (R Z2036 u8 8) u36 36)⟩,⟨Z2946,(R (R Z7696 u34 34) u98 98),Z2946,Z2946⟩⟩,⟨⟨Z560,Z4130,Z560,Z560⟩,⟨(R (R Z1330 u10 10) u25 25),(R (R Z4889 u8 8) u72 72),(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,⟨Z2409,Z6921,Z2409,Z2409⟩,Z3199⟩,⟨⟨Z759,Z4412,Z759,Z759⟩,⟨Z1515,Z5131,Z1515,Z1515⟩,⟨(R Z2590 u98 98),(R (R Z7135 u34 34) u98 98),(R Z2590 u98 98),(R Z2590 u98 98)⟩,(R Z3316 u120 120)⟩,⟨⟨Z932,Z4688,Z932,Z932⟩,⟨Z1636,Z5388,Z1636,Z1636⟩,⟨(R Z2776 u38 38),(R (R Z7497 u21 21) u85 85),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3749,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1001,(R (R (R Z4747 u8 8) u72 72) u120 120),Z1001,Z1001⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5452,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2830,(R (R Z7570 u21 21) u85 85),Z2830,Z2830⟩⟩,⟨⟨(R Z323 u8 8),(R (R Z3986 u8 8) u72 72),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R Z1170 u21 21),(R (R Z4832 u8 8) u72 72),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R (R (R Z2217 u99 99) u108 108) u123 123),Z5845,(R (R (R Z2217 u99 99) u108 108) u123 123),(R (R (R Z2217 u99 99) u108 108) u123 123)⟩,⟨(R u121 Z2982 121),Z7846,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z647,Z4184,Z647,Z647⟩,⟨Z1394,Z4988,Z1394,Z1394⟩,⟨(R u44 Z2442 44),(R (R (R (R Z6961 u21 21) u34 34) u85 85) u98 98),(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3257⟩,⟨⟨Z787,Z4526,Z787,Z787⟩,⟨Z1542,(R Z5168 u120 120),Z1542,Z1542⟩,⟨Z2649,(R (R Z7329 u21 21) u85 85),Z2649,Z2649⟩,Z3441⟩⟩,⟨⟨⟨Z88,Z3799,Z88,Z88⟩,⟨Z1025,(R (R Z4765 u8 8) u72 72),Z1025,Z1025⟩,⟨(R u101 Z1891 101),Z5508,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2868,(R (R (R (R Z7596 u21 21) u34 34) u85 85) u98 98),Z2868,Z2868⟩⟩,⟨⟨(R u74 Z492 74),(R (R Z4020 u8 8) u72 72),(R u74 Z492 74),(R u74 Z492 74)⟩,⟨Z1201,(R (R Z4851 u8 8) u72 72),Z1201,Z1201⟩,⟨(R u46 (R u37 Z2278 37) 46),(R (R Z6718 u21 21) u85 85),(R u46 (R u37 Z2278 37) 46),(R u46 (R u37 Z2278 37) 46)⟩,(R u57 Z3110 57)⟩,⟨⟨(R u46 Z686 46),Z4296,(R u46 Z686 46),(R u46 Z686 46)⟩,⟨(R u91 Z1427 91),Z5073,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R (R Z2482 u108 108) u110 110),(R (R Z6998 u34 34) u98 98),(R (R Z2482 u108 108) u110 110),(R (R Z2482 u108 108) u110 110)⟩,Z3274⟩,⟨⟨Z819,Z4594,Z819,Z819⟩,⟨(R u27 Z1564 27),(R Z5189 u120 120),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2683,Z7393,Z2683,Z2683⟩,Z3539⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3833,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨Z1041,(R (R Z4786 u8 8) u72 72),Z1041,Z1041⟩,⟨(R u37 Z1962 37),Z5707,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2885,(R (R Z7648 u34 34) u98 98),Z2885,Z2885⟩⟩,⟨⟨(R u27 Z518 27),Z4050,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1228,(R (R Z4871 u8 8) u72 72),Z1228,Z1228⟩,⟨(R u46 (R Z2351 u38 38) 46),(R (R Z6844 u34 34) u98 98),(R u46 (R Z2351 u38 38) 46),(R u46 (R Z2351 u38 38) 46)⟩,Z3160⟩,⟨⟨Z728,(R Z4354 u120 120),Z728,Z728⟩,⟨Z1500,(R Z5098 u120 120),Z1500,Z1500⟩,⟨Z2563,(R (R Z7085 u34 34) u98 98),Z2563,Z2563⟩,Z3294⟩,⟨⟨Z911,Z4652,Z911,Z911⟩,⟨Z1603,Z5354,Z1603,Z1603⟩,⟨(R u101 Z2738 101),Z7442,(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3589⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3879,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1136,(R (R Z4806 u8 8) u72 72),Z1136,Z1136⟩,⟨(R (R (R Z2060 u72 72) u103 103) u120 120),(R (R Z5783 u36 36) u120 120),(R (R (R Z2060 u72 72) u103 103) u120 120),(R (R (R Z2060 u72 72) u103 103) u120 120)⟩,⟨(R u57 Z2950 57),(R (R Z7759 u34 34) u98 98),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u44 Z583 44),Z4144,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u74 Z1347 74),(R (R (R Z4894 u8 8) u72 72) u120 120),(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2415,Z6930,Z2415,Z2415⟩,(R Z3207 u110 110)⟩,⟨⟨Z764,Z4428,Z764,Z764⟩,⟨Z1524,Z5136,Z1524,Z1524⟩,⟨Z2594,(R (R Z7294 u21 21) u85 85),Z2594,Z2594⟩,Z3351⟩,⟨⟨Z936,Z4704,Z936,Z936⟩,⟨Z1643,Z5400,Z1643,Z1643⟩,⟨Z2788,(R (R Z7502 u34 34) u98 98),Z2788,Z2788⟩,Z3651⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29098 ok29098)

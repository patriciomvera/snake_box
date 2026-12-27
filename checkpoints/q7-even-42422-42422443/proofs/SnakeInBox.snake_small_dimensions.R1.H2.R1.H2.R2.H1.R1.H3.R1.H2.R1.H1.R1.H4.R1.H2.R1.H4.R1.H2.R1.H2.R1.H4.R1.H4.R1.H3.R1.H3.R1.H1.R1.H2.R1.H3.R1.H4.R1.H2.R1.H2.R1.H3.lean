import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit112466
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
def fstPort (b : Bool) : Nat := if b then 0 else 52
def sndPort (b : Bool) : Nat := if b then 3 else 56
def common (b : Bool) : List Nat := if b then [1,2] else [48,60]
def exclL (b : Bool) : List Nat := if b then [4,8,16,32] else [20,36,53,54]
def exclR (b : Bool) : List Nat := if b then [7,11,19,35] else [24,40,57,58]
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
    (degree : ∀ p ∈ [0,3,52,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit112466
namespace Q7.Orbit112466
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

end Q7.Orbit112466
namespace Cert112466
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
end Cert112466
namespace Cert112466
open Q7.Orbit112466
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,3,52,56]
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
  if b then [13,14,21,22,25,26,28,31,37,38,41,42,44,47,49,50,55,59,61,62]
  else [5,6,9,10,12,15,17,18,23,27,29,30,33,34,39,43,45,46,51,63]
def which (s t x : Nat) := if x = 1 ∨ x = 48 then s else t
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
end Cert112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 3 52 56 = [1,1,2,4,6,6] := by decide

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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,3,52,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit112466
open Q7.Orbit112466 Cert112466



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
private def s18712 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1144046255204073500) (lf 90117) (lf 90117)) (node (lf 31339638464533) (lf 124805710831654) (lf 31339638464533) (lf 31339638464533)) (node (lf 15101321433) (lf 990876590349172756) (lf 15101321433) (lf 15101321433)) (lf 3522871)) (node (node (lf 1812062219) (lf 117653515976756) (lf 1812062219) (lf 1812062219)) (node (lf 13490512069) (lf 124805710135328) (lf 13490512069) (lf 13490512069)) (node (lf 893003) (lf 120956614082586) (lf 893003) (lf 893003)) (lf 3457393)) (node (node (lf 14429659287) (lf 119854821228598) (lf 14429659287) (lf 14429659287)) (node (lf 12396716465226405969936) (lf 1130517868833275972) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 958547) (lf 990906278371524646) (lf 958547) (lf 958547)) (lf 125353251864628)) (node (node (lf 96218610196643) (lf 139646433460282) (lf 96218610196643) (lf 96218610196643)) (node (lf 9076798001593970114710) (lf 972854491231813644) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 115457101795695841518534718) (lf 8926494840))) (node (node (node (lf 1204363) (lf 1008901980485500974) (lf 1204363) (lf 1204363)) (node (lf 94300641405253634983526424) (lf 1022431474152505358) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 130307766132933) (lf 972858889278455828) (lf 130307766132933) (lf 130307766132933)) (lf 3178821)) (node (node (lf 13758505101) (lf 1008918473160097844) (lf 13758505101) (lf 13758505101)) (node (lf 1663171) (lf 138003608223776) (lf 1663171) (lf 1663171)) (node (lf 1958091) (lf 3758489632) (lf 1958091) (lf 1958091)) (lf 3441021)) (node (node (lf 118757524684948) (lf 1144040757645852726) (lf 118757524684948) (lf 118757524684948)) (node (lf 1728707) (lf 1022439175163199568) (lf 1728707) (lf 1728707)) (node (lf 2023603) (lf 8560289157077627813956) (lf 2023603) (lf 2023603)) (lf 9060712502)) (node (node (lf 3825606697) (lf 1008923972597448790) (lf 3825606697) (lf 3825606697)) (node (lf 12765696388194831515674) (lf 999876089398820876) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3260681) (lf 8321925148))) (node (node (node (lf 1105927) (lf 918829989548884014) (lf 1105927) (lf 1105927)) (node (lf 8338874188302428700867) (lf 1130525562193559572) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 135805324288167) (lf 990906277163565076) (lf 135805324288167) (lf 135805324288167)) (lf 3178841)) (node (node (lf 3288473613) (lf 1144037459110920244) (lf 3288473613) (lf 3288473613)) (node (lf 121509793800333) (lf 124809335062566) (lf 121509793800333) (lf 121509793800333)) (node (lf 1941733) (lf 127550328651808) (lf 1941733) (lf 1941733)) (lf 9060139036)) (node (node (lf 14899429526) (lf 981902372551442490) (lf 14899429526) (lf 14899429526)) (node (lf 16443482261) (lf 990869992742436876) (lf 16443482261) (lf 16443482261)) (lf 8121147479) (lf 1035940071326973957)) (node (node (lf 1400973) (lf 1080983765390327898) (lf 1400973) (lf 1400973)) (node (lf 53332690034775) (lf 990906276626694156) (lf 53332690034775) (lf 53332690034775)) (lf 3277077) (lf 125351036928028))) (node (node (node (lf 1253511) (lf 8486511175887282241582) (lf 1253511) (lf 1253511)) (node (lf 14430036163) (lf 1130525562327777302) (lf 14430036163) (lf 14430036163)) (node (lf 66527500738601) (lf 999881586956959766) (lf 66527500738601) (lf 66527500738601)) (lf 3490145)) (node (node (lf 12013723795) (lf 8053538870) (lf 12013723795) (lf 12013723795)) (node (lf 14966907023) (lf 124807857881144) (lf 14966907023) (lf 14966907023)) (node (lf 1958063) (lf 120957285302308) (lf 1958063) (lf 1958063)) (lf 139646903238684)) (node (node (lf 12013854883) (lf 123153356161082) (lf 12013854883) (lf 12013854883)) (node (lf 65427317907479) (lf 990874390789013516) (lf 65427317907479) (lf 65427317907479)) (lf 1024123) (lf 1080987063388209157)) (node (node (lf 96218677297294) (lf 123153624793184) (lf 96218677297294) (lf 96218677297294)) (node (lf 1827035) (lf 1044913185855111182) (lf 1827035) (lf 1827035)) (lf 3260709) (lf 1026943867054456860)))) (node (node (node (node (lf 548871) (lf 95661404356654) (lf 548871) (lf 548871)) (node (lf 31339772796951) (lf 124803965386764) (lf 31339772796951) (lf 31339772796951)) (node (lf 15101272273) (lf 81368021467156) (lf 15101272273) (lf 15101272273)) (lf 3277113)) (node (node (lf 13624254603) (lf 8053506100) (lf 13624254603) (lf 13624254603)) (node (lf 14027399365) (lf 16844783648) (lf 14027399365) (lf 14027399365)) (node (lf 909355) (lf 90164114522144) (lf 909355) (lf 909355)) (lf 3539315)) (node (node (lf 1677910037) (lf 1035951066443415606) (lf 1677910037) (lf 1677910037)) (node (lf 16174948557) (lf 1130525565414785092) (lf 16174948557) (lf 16174948557)) (node (lf 974899) (lf 936856480001851440) (lf 974899) (lf 974899)) (lf 139646903238708)) (node (node (lf 8486285992611741450374) (lf 8855446073854818779212) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12691792317210438467608) (lf 738667308863750156) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 2089185) (lf 963865983540641820))) (node (node (node (lf 1597587) (lf 95665565122606) (lf 1597587) (lf 1597587)) (node (lf 11585104751532957843482) (lf 124804502126612) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 128108474179749) (lf 882786895388934164) (lf 128108474179749) (lf 128108474179749)) (lf 3342661)) (node (node (lf 9961448974183116652550) (lf 1035945568885194804) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 14698504331) (lf 124805576065060) (lf 14698504331) (lf 14698504331)) (node (lf 2056395) (lf 14764343328) (lf 2056395) (lf 2056395)) (lf 3359103)) (node (node (lf 14698111115) (lf 8322482230) (lf 14698111115) (lf 14698111115)) (node (lf 14430134419) (lf 1022439175700070488) (lf 14430134419) (lf 14430134419)) (lf 9224480056518695862450) (lf 112155286781957)) (node (node (lf 15637749927) (lf 1035945570361720918) (lf 15637749927) (lf 15637749927)) (node (lf 121510733373595) (lf 972854491232010252) (lf 121510733373595) (lf 121510733373595)) (lf 3244301) (lf 117653515976732))) (node (node (node (lf 581639) (lf 8265105211006091182126) (lf 581639) (lf 581639)) (node (lf 11953832472922519257092) (lf 1022408384944848918) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 9076870068535266394278) (lf 82466593570838) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3342681)) (node (node (lf 5436219409) (lf 131949449314356) (lf 5436219409) (lf 5436219409)) (node (lf 8707800064226900869260) (lf 16844783664) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8523751535) (lf 1044942872669356064) (lf 8523751535) (lf 8523751535)) (lf 117656804573212)) (node (node (lf 53328528777241) (lf 117655797940282) (lf 53328528777241) (lf 53328528777241)) (node (lf 1098997070428668052) (lf 666609714423037964) (lf 1098997070428668052) (lf 1098997070428668052)) (lf 8523800631) (lf 112159112495180)) (node (node (lf 1941645) (lf 1144034160576233562) (lf 1941645) (lf 1941645)) (node (lf 1576312652513886294) (lf 6124985643284297842702) (lf 1576312652513886294) (lf 1576312652513886294)) (lf 3211543) (lf 139646432919580))) (node (node (node (lf 1646725) (lf 9371954891426951331886) (lf 1646725) (lf 1646725)) (node (lf 8486466154191170060422) (lf 124804904976410) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 128108608659657) (lf 8191237156723686408214) (lf 128108608659657) (lf 128108608659657)) (lf 3424613)) (node (node (lf 7748434236364146507923) (lf 112158508154934) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 999913480043151502) (lf 15235514424) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 13577312605488510992432) (lf 1044925280483213348) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 95666437570606)) (node (node (lf 10773132748219717271556) (lf 125352379449402) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 122610110881943) (lf 693631312187310092) (lf 122610110881943) (lf 122610110881943)) (lf 2089211) (lf 1080989263820882020)) (node (node (lf 62125695688745) (lf 1035953266943115364) (lf 62125695688745) (lf 62125695688745)) (node (lf 17114587351) (lf 8191102044336818536462) (lf 17114587351) (lf 17114587351)) (lf 3309863) (lf 123153624596508)))) (node (node (node (node (lf 286739) (lf 1026916379263402030) (lf 286739) (lf 286739)) (node (lf 34638307581975) (lf 1022435872064864268) (lf 34638307581975) (lf 34638307581975)) (node (lf 1876195) (lf 999880487445200916) (lf 1876195) (lf 1876195)) (lf 3440955)) (node (node (lf 7453250302387237781643) (lf 117653516009524) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 15638077641) (lf 138001863180320) (lf 15638077641) (lf 15638077641)) (node (lf 109412288176133264657432618) (lf 1044925280483049504) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3424633)) (node (node (lf 3825410069) (lf 1144037459110920246) (lf 3825410069) (lf 3825410069)) (node (lf 132506252353741) (lf 1022435875957178438) (lf 132506252353741) (lf 132506252353741)) (node (lf 111830139851395718072385586) (lf 999917870841004080) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 119855693643830)) (node (node (lf 1384489) (lf 1026932873280389196) (lf 1384489) (lf 1384489)) (node (lf 14564384921) (lf 747674508118507532) (lf 14564384921) (lf 14564384921)) (lf 3227907) (lf 95665565057052))) (node (node (node (lf 106501) (lf 981880382318657582) (lf 106501) (lf 106501)) (node (lf 69823216705591) (lf 124804502323220) (lf 69823216705591) (lf 69823216705591)) (node (lf 9003074083391570215076) (lf 882786895388983316) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3457357)) (node (node (lf 11745222795) (lf 1144031961552699444) (lf 11745222795) (lf 11745222795)) (node (lf 44535388872717) (lf 1130517866685792292) (lf 44535388872717) (lf 44535388872717)) (node (lf 8389533805) (lf 118753161838624) (lf 8389533805) (lf 8389533805)) (lf 3473791)) (node (node (lf 15944730714125) (lf 981896874993221690) (lf 15944730714125) (lf 15944730714125)) (node (lf 14564352197) (lf 138003609256030) (lf 14564352197) (lf 14564352197)) (lf 8121131061) (lf 125353251864634)) (node (node (lf 3959775267) (lf 117656066654294) (lf 3959775267) (lf 3959775267)) (node (lf 9224362949183415074970) (lf 882782497342472204) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3162383) (lf 131948911968284))) (node (node (node (lf 1630343) (lf 963865986091106350) (lf 1630343) (lf 1630343)) (node (lf 15369543875) (lf 1022424877619511318) (lf 15369543875) (lf 15369543875)) (node (lf 66527500755045) (lf 972859988789952534) (lf 66527500755045) (lf 66527500755045)) (lf 3473755)) (node (node (lf 114358941237388) (lf 139646433460276) (lf 114358941237388) (lf 114358941237388)) (node (lf 14027415751) (lf 124808529051696) (lf 14027415751) (lf 14027415751)) (node (lf 8523735087) (lf 972891874627551264) (lf 8523735087) (lf 8523735087)) (lf 126450682527751)) (node (node (lf 1297089471455625232) (lf 1035947767908483130) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 48934106587207) (lf 7969660049559096819724) (lf 48934106587207) (lf 48934106587207)) (lf 17114783975) (lf 1080981565829988359)) (node (node (lf 34637904994347) (lf 1026943868396666976) (lf 34637904994347) (lf 34637904994347)) (node (lf 15101321435) (lf 6124994650483552600078) (lf 15101321435) (lf 15101321435)) (lf 3490077) (lf 1144026463994478620))) (node (node (node (lf 1384601) (lf 1035923580129165358) (lf 1384601) (lf 1384601)) (node (lf 5973286983) (lf 1130517866014703642) (lf 5973286983) (lf 5973286983)) (node (lf 1080992019110461640) (lf 8191327228716233981974) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3424615)) (node (node (lf 10182836929063844724740) (lf 1080981565829988406) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1071978770662473870) (lf 124807723647038) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 16175194321) (lf 91263626313766) (lf 16175194321) (lf 16175194321)) (lf 1026916381478387758)) (node (node (lf 15369314469) (lf 126451891093562) (lf 15369314469) (lf 15369314469)) (node (lf 118211661586583) (lf 8191048000041778364428) (lf 118211661586583) (lf 118211661586583)) (lf 208915598884980) (lf 125353252061284)) (node (node (lf 1369155862660497424) (lf 1080990362460094566) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 53332690018337) (lf 7231799298206673846292) (lf 53332690018337) (lf 53332690018337)) (lf 3211569) (lf 125352379449372)))) (node (node (node (node (lf 1204357) (lf 95665833541678) (lf 1204357) (lf 1204357)) (node (lf 93696104730988573316399126) (lf 124804099473422) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1876069) (lf 8560027921910960783380) (lf 1876069) (lf 1876069)) (lf 3211583)) (node (node (lf 81000833945388945089052676) (lf 8053538868) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1679563) (lf 124809065988128) (lf 1679563) (lf 1679563)) (node (lf 1941707) (lf 891803990382395424) (lf 1941707) (lf 1941707)) (lf 3219847)) (node (node (lf 5973155865) (lf 125352647884854) (lf 5973155865) (lf 5973155865)) (node (lf 5839151171) (lf 1022435876628267088) (lf 5839151171) (lf 5839151171)) (node (lf 2007251) (lf 120960238354488) (lf 2007251) (lf 2007251)) (lf 126452763508790)) (node (node (lf 7046766631) (lf 981902374564741206) (lf 7046766631) (lf 7046766631)) (node (lf 52232909840411) (lf 891789696731316236) (lf 52232909840411) (lf 52232909840411)) (lf 3383707) (lf 3892740124))) (node (node (node (lf 1155205) (lf 95665565155374) (lf 1155205) (lf 1155205)) (node (lf 1597507) (lf 1130517865612050452) (lf 1597507) (lf 1597507)) (node (lf 108203214782563847118798886) (lf 1044916484390240276) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3293521)) (node (node (lf 2214731791) (lf 1144034160575987764) (lf 2214731791) (lf 2214731791)) (node (lf 121509793849485) (lf 124805710282790) (lf 121509793849485) (lf 121509793849485)) (node (lf 16175177957) (lf 108856349278240) (lf 16175177957) (lf 16175177957)) (lf 95666437472284)) (node (node (lf 14966546583) (lf 1080976068271767610) (lf 14966546583) (lf 14966546583)) (node (lf 14832836757) (lf 6124958620587021942796) (lf 14832836757) (lf 14832836757)) (lf 2007269) (lf 139646903238714)) (node (node (lf 1400971) (lf 1008926171620704346) (lf 1400971) (lf 1400971)) (node (lf 14832853197) (lf 1044912086343729164) (lf 14832853197) (lf 14832853197)) (lf 3293455) (lf 112155286781980))) (node (node (node (lf 598033) (lf 8855419035764380090414) (lf 598033) (lf 598033)) (node (lf 1630279) (lf 1022435872735952918) (lf 1630279) (lf 1630279)) (node (lf 66528037642341) (lf 7231871356900223533078) (lf 66528037642341) (lf 66528037642341)) (lf 3277151)) (node (node (lf 1812127763) (lf 123151745237046) (lf 1812127763) (lf 1812127763)) (node (lf 14966988943) (lf 124809468690480) (lf 14966988943) (lf 14966988943)) (node (lf 1958119) (lf 122060555403296) (lf 1958119) (lf 1958119)) (lf 8053293063)) (node (node (lf 11208532131) (lf 1144034160575987770) (lf 11208532131) (lf 11208532131)) (node (lf 48934106488855) (lf 675616912067182604) (lf 48934106488855) (lf 48934106488855)) (lf 66527500640313) (lf 1080983766262743130)) (node (node (lf 34637904994319) (lf 1035951067919859808) (lf 34637904994319) (lf 34637904994319)) (node (lf 1843423) (lf 78069486583822) (lf 1843423) (lf 1843423)) (lf 3277089) (lf 117655797940252))) (node (node (node (lf 1138699) (lf 9372026949020989390894) (lf 1138699) (lf 1138699)) (node (lf 7047028805) (lf 1130525562596212762) (lf 7047028805) (lf 7047028805)) (node (lf 1080992019110232232) (lf 84666153697306) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3457387)) (node (node (lf 10256632912558071889926) (lf 1008926169741606966) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 62127843418129) (lf 16846127166) (lf 62127843418129) (lf 62127843418129)) (node (lf 16175145169) (lf 936839987327385638) (lf 16175145169) (lf 16175145169)) (lf 95666438078510)) (node (node (lf 56628540203047) (lf 131949717749818) (lf 56628540203047) (lf 56628540203047)) (node (lf 8191327264458147414166) (lf 76969572302860) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 14093884496544902529118) (lf 126452159528965)) (node (node (lf 3959857203) (lf 131949717815408) (lf 3959857203) (lf 3959857203)) (node (lf 1585320401457315872) (lf 693635709696950292) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3326257) (lf 126452159528988))))) (node (node (node (node (node (lf 90119) (lf 8322482204) (lf 90119) (lf 90119)) (node (lf 11363716797751741530148) (lf 124807724097604) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 123709890961617) (lf 8191048004439824875540) (lf 123709890961617) (lf 123709890961617)) (lf 3178809)) (node (node (lf 9597722763) (lf 123151745204276) (lf 9597722763) (lf 9597722763)) (node (lf 14027399367) (lf 15234105376) (lf 14027399367) (lf 14027399367)) (node (lf 892971) (lf 999883785980084250) (lf 892971) (lf 892971)) (lf 3482023)) (node (node (lf 14429642899) (lf 119855089664054) (lf 14429642899) (lf 14429642899)) (node (lf 12396716473473078755344) (lf 1022435875822960708) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 958515) (lf 8191327237512327004198) (lf 958515) (lf 958515)) (lf 131950321729588)) (node (node (lf 127005338443943) (lf 963882478497087564) (lf 127005338443943) (lf 127005338443943)) (node (lf 1777753) (lf 120955674558476) (lf 1777753) (lf 1777753)) (lf 17114783983) (lf 139646903238780))) (node (node (node (lf 1335435) (lf 1026916379263418414) (lf 1335435) (lf 1335435)) (node (lf 11511308765289750265880) (lf 1022435872199081998) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 130307766132901) (lf 120956211560468) (lf 130307766132901) (lf 130307766132901)) (lf 3195205)) (node (node (lf 918813498284261508) (lf 1144026463994478644) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1794251) (lf 127558583386144) (lf 1794251) (lf 1794251)) (node (lf 1958059) (lf 4161142816) (lf 1958059) (lf 1958059)) (lf 3473789)) (node (node (lf 1269787) (lf 131949449314358) (lf 1269787) (lf 1269787)) (node (lf 1728659) (lf 1130525566220091472) (lf 1728659) (lf 1728659)) (node (lf 2056419) (lf 990906280519008326) (lf 2056419) (lf 2056419)) (lf 139646432886789)) (node (node (lf 7046832169) (lf 9371954913417183887446) (lf 7046832169) (lf 7046832169)) (node (lf 104576584825607806998102042) (lf 1044912086343614476) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3293449) (lf 139646432870428))) (node (node (node (lf 122887) (lf 918829989817319470) (lf 122887) (lf 122887)) (node (lf 1613893) (lf 1044959918052671508) (lf 1613893) (lf 1613893)) (node (lf 128108608413863) (lf 8560226080294565445652) (lf 128108608413863) (lf 128108608413863)) (lf 3227993)) (node (node (lf 5435957261) (lf 1035953265466703924) (lf 5435957261) (lf 5435957261)) (node (lf 130306960629901) (lf 1022439172344627238) (lf 130306960629901) (lf 130306960629901)) (node (lf 1941709) (lf 891820483057057824) (lf 1941709) (lf 1941709)) (lf 3892543493)) (node (node (lf 14899429518) (lf 1008923970718318650) (lf 14899429518) (lf 14899429518)) (node (lf 1098999269854691524) (lf 666609712812425228) (lf 1098999269854691524) (lf 1098999269854691524)) (lf 8121147447) (lf 1035940073407561804)) (node (node (lf 1351821) (lf 1080983765658763354) (lf 1351821) (lf 1351821)) (node (lf 69825498701915) (lf 8560226075896518934540) (lf 69825498701915) (lf 69825498701915)) (lf 3293461) (lf 131948912001052))) (node (node (node (lf 1384583) (lf 8855446057362144362542) (lf 1384583) (lf 1384583)) (node (lf 15503777987) (lf 1044959918186889238) (lf 15503777987) (lf 15503777987)) (node (lf 66528037642313) (lf 936831191234314262) (lf 66528037642313) (lf 66528037642313)) (lf 3514795)) (node (node (lf 14161207443) (lf 8321974326) (lf 14161207443) (lf 14161207443)) (node (lf 16040648847) (lf 124808529051704) (lf 16040648847) (lf 16040648847)) (node (lf 1974385) (lf 1044925280483147812) (lf 1974385) (lf 1974385)) (lf 139646432673799)) (node (node (lf 12013887651) (lf 123153624596538) (lf 12013887651) (lf 12013887651)) (node (lf 103367511432038939215151126) (lf 8191029985643268849676) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1040507) (lf 1080987063388209159)) (node (node (lf 130853629149350) (lf 1144037459111116896) (lf 130853629149350) (lf 130853629149350)) (node (lf 17114587355) (lf 747675606690611214) (lf 17114587355) (lf 17114587355)) (lf 3309861) (lf 1035951066443415580)))) (node (node (node (node (lf 155659) (lf 963865983540690990) (lf 155659) (lf 155659)) (node (lf 34638441930791) (lf 124803965452300) (lf 34638441930791) (lf 34638441930791)) (node (lf 1013431976714764496) (lf 936830091722489876) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3309881)) (node (node (lf 10403045515) (lf 8321941556) (lf 10403045515) (lf 10403045515)) (node (lf 14564270277) (lf 15234220064) (lf 14564270277) (lf 14564270277)) (node (lf 811083) (lf 936838887815544864) (lf 811083) (lf 811083)) (lf 3252619)) (node (node (lf 2214797335) (lf 1080987063388209206) (lf 2214797335) (lf 2214797335)) (node (lf 16175079633) (lf 1044959921273897028) (lf 16175079633) (lf 16175079633)) (node (lf 811091) (lf 1044942872669356080) (lf 811091) (lf 811091)) (lf 8925954102)) (node (node (lf 1035920284480454790) (lf 1008918474770874444) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 12691900407449987383320) (lf 7969732107153134878732) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 1974497) (lf 1008901980485435420))) (node (node (node (lf 1597603) (lf 95665833558062) (lf 1597603) (lf 1597603)) (node (lf 11585104749883086422042) (lf 137998641659924) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 9003074085041039229124) (lf 936830091722686484) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3162439)) (node (node (lf 1215997189231337478) (lf 1080981565829988404) (lf 1215997189231337478) (lf 1215997189231337478)) (node (lf 1679437) (lf 1022424878559035428) (lf 1679437) (lf 1679437)) (node (lf 1663147) (lf 127550328537120) (lf 1663147) (lf 1663147)) (lf 3383707)) (node (node (lf 119857170497674) (lf 139646433427510) (lf 119857170497674) (lf 119857170497674)) (node (lf 14698569923) (lf 1130525566756962392) (lf 14698569923) (lf 14698569923)) (lf 2007157) (lf 112159112134714)) (node (node (lf 15637749925) (lf 1080981566367072342) (lf 15637749925) (lf 15637749925)) (node (lf 9224371956933029675210) (lf 120955674755084) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3260685) (lf 119852807667740))) (node (node (node (lf 1171591) (lf 8486466139891008454702) (lf 1171591) (lf 1171591)) (node (lf 11953940561512800755716) (lf 124804636475414) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 9076870067985174806694) (lf 82467130441750) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3359067)) (node (node (lf 9731956877) (lf 131949717749812) (lf 9731956877) (lf 9731956877)) (node (lf 8707854109071898132620) (lf 16844832816) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7584210991) (lf 936857579513495584) (lf 7584210991) (lf 7584210991)) (lf 125351036682247)) (node (node (lf 53328528777233) (lf 117656066375738) (lf 53328528777233) (lf 53328528777233)) (node (lf 1098999269451923604) (lf 666609714825691148) (lf 1098999269451923604) (lf 1098999269451923604)) (lf 7986798679) (lf 112159112527948)) (node (node (lf 129753781928076) (lf 1144034160576266330) (lf 129753781928076) (lf 129753781928076)) (node (lf 1576329145255452762) (lf 666610814337318926) (lf 1576329145255452762) (lf 1576329145255452762)) (lf 3227927) (lf 963882476215304220))) (node (node (node (lf 1253521) (lf 1026916380605972526) (lf 1253521) (lf 1253521)) (node (lf 1646665) (lf 1022424877887946778) (lf 1646665) (lf 1646665)) (node (lf 132506789404841) (lf 8191246163922941165590) (lf 132506789404841) (lf 132506789404841)) (lf 3457381)) (node (node (lf 29139004465171) (lf 1144026463994478646) (lf 29139004465171) (lf 29139004465171)) (node (lf 1071971074081079438) (lf 16846127160) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 13577312605488242360368) (lf 8560226089090658467876) (lf 13577312605488242360368) (lf 13577312605488242360368)) (lf 918829990421299246)) (node (node (lf 10773348921001831055364) (lf 125352647884858) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 135804250415303) (lf 693631312589963276) (lf 135804250415303) (lf 135804250415303)) (lf 2056411) (lf 1080989262411497479)) (node (node (lf 62125695688721) (lf 9371981942711529554020) (lf 62125695688721) (lf 62125695688721)) (node (lf 2089183) (lf 936826793187737614) (lf 2089183) (lf 2089183)) (lf 3457327) (lf 1144037459110920220)))) (node (node (node (node (lf 548883) (lf 1035923578652360750) (lf 548883) (lf 548883)) (node (lf 93696104730989123407855654) (lf 124809334849548) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1892579) (lf 1044916484389994516) (lf 1892579) (lf 1892579)) (lf 3473723)) (node (node (lf 1155085) (lf 123151745237044) (lf 1155085) (lf 1155085)) (node (lf 15638143177) (lf 124807857881120) (lf 15638143177) (lf 15638143177)) (node (lf 1958125) (lf 91262686642208) (lf 1958125) (lf 1958125)) (lf 3449251)) (node (node (lf 5972893717) (lf 1035953265466703926) (lf 5972893717) (lf 5972893717)) (node (lf 8855446076609772716176) (lf 124809335324742) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 2023669) (lf 1044957166320730160) (lf 2023669) (lf 2023669)) (lf 123154228576310)) (node (node (lf 2751782949) (lf 1035940072535146572) (lf 2751782949) (lf 2751782949)) (node (lf 15101272217) (lf 7231871351402665394188) (lf 15101272217) (lf 15101272217)) (lf 3416479) (lf 95665833492508))) (node (node (node (lf 172037) (lf 1008901980485533742) (lf 172037) (lf 172037)) (node (lf 69823216705583) (lf 1022424877485293588) (lf 69823216705583) (lf 69823216705583)) (node (lf 1892455) (lf 936830091722735636) (lf 1892455) (lf 1892455)) (lf 3211601)) (node (node (lf 1171595) (lf 1008926169741606964) (lf 1171595) (lf 1171595)) (node (lf 12249124496039062568972) (lf 124809335046180) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7584194637) (lf 14764408864) (lf 7584194637) (lf 7584194637)) (lf 3506559)) (node (node (lf 18143888187405) (lf 1008918473160097850) (lf 18143888187405) (lf 18143888187405)) (node (lf 14832787653) (lf 127558584336488) (lf 14832787653) (lf 14832787653)) (lf 8389566565) (lf 126452763508794)) (node (node (lf 3959775243) (lf 1144031961553010774) (lf 3959775243) (lf 3959775243)) (node (lf 9224371956382669815962) (lf 936825693676224524) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3211535) (lf 8053506076))) (node (node (node (lf 598023) (lf 9371909855430677545006) (lf 598023) (lf 598023)) (node (lf 13758963909) (lf 1022425977131155478) (lf 13758963909) (lf 13758963909)) (node (lf 66528037642343) (lf 120956345647126) (lf 66528037642343) (lf 66528037642343)) (lf 3490139)) (node (node (lf 1204243) (lf 112155286782006) (lf 1204243) (lf 1204243)) (node (lf 14966988999) (lf 138002668585008) (lf 14966988999) (lf 14966988999)) (node (lf 1974511) (lf 120960238354464) (lf 1974511) (lf 1974511)) (lf 126452897726492)) (node (node (lf 10625756950164750401552) (lf 1080983764853276730) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 48934106587159) (lf 990873291277369356) (lf 48934106587159) (lf 48934106587159)) (lf 17114783959) (lf 117656670634070)) (node (node (lf 34637904994343) (lf 9371972933313251541088) (lf 34637904994343) (lf 34637904994343)) (node (lf 15101321435) (lf 8191029986742780477454) (lf 15101321435) (lf 15101321435)) (lf 3178785) (lf 981902372551442460))) (node (node (node (lf 1646745) (lf 9371981913024715604014) (lf 1646745) (lf 1646745)) (node (lf 7047028807) (lf 1022435873004388378) (lf 7047028807) (lf 7047028807)) (node (lf 1080992019110461608) (lf 999920073622405142) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3457383)) (node (node (lf 10182836931263069331460) (lf 117655797940278) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 1712209) (lf 124807857881150) (lf 1712209) (lf 1712209)) (node (lf 16175177961) (lf 936839987327336486) (lf 16175177961) (lf 16175177961)) (lf 1035923578652311557)) (node (node (lf 1026913085091496068) (lf 126452159529018) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 122609976533143) (lf 738667307118886924) (lf 122609976533143) (lf 122609976533143)) (lf 208915598884972) (lf 1080990361923141637)) (node (node (lf 11216124826914795094032) (lf 1080990362728530022) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 53332689952801) (lf 7969669061156398088212) (lf 53332689952801) (lf 53332689952801)) (lf 3244337) (lf 1144039658134208540)))) (node (node (node (node (lf 1597573) (lf 1144009971319865390) (lf 1597573) (lf 1597573)) (node (lf 31339772813353) (lf 1022408384407977998) (lf 31339772813353) (lf 31339772813353)) (node (lf 57731139018789) (lf 747678906165018644) (lf 57731139018789) (lf 57731139018789)) (lf 3277119)) (node (node (lf 9887797105876965343236) (lf 8321974324) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 13758980291) (lf 138003205521440) (lf 13758980291) (lf 13758980291)) (node (lf 1941675) (lf 936839987327189024) (lf 1941675) (lf 1941675)) (lf 3375485)) (node (node (lf 10268893333) (lf 1144039658134208566) (lf 10268893333) (lf 10268893333)) (node (lf 5839151123) (lf 1130522267685158992) (lf 5839151123) (lf 5839151123)) (node (lf 2056439) (lf 1044949469739221048) (lf 2056439) (lf 2056439)) (lf 131950321729590)) (node (node (lf 3288670245) (lf 9371927891819419615318) (lf 3288670245) (lf 3288670245)) (node (lf 12765696389844703002698) (lf 936825693676109836) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3178761) (lf 126450682724380))) (node (node (node (lf 1220741) (lf 95665833590830) (lf 1220741) (lf 1220741)) (node (lf 4765294659) (lf 1022435872601735188) (lf 4765294659) (lf 4765294659)) (node (lf 108203214755541699262988326) (lf 8560172037099036901396) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3342673)) (node (node (lf 3288473615) (lf 1080987063388209204) (lf 3288473615) (lf 3288473615)) (node (lf 121510062301381) (lf 124805710331942) (lf 121510062301381) (lf 121510062301381)) (node (lf 16175177933) (lf 114354578505760) (lf 16175177933) (lf 16175177933)) (lf 95666571690012)) (node (node (lf 14966546575) (lf 112158239719482) (lf 14966546575) (lf 14966546575)) (node (lf 14564237461) (lf 639588116121894924) (lf 14564237461) (lf 14564237461)) (lf 2023543) (lf 963882479369502796)) (node (node (lf 11745452195) (lf 9371954915616207143002) (lf 11745452195) (lf 11745452195)) (node (lf 15101305037) (lf 8560172032700990390284) (lf 15101305037) (lf 15101305037)) (lf 3178773) (lf 117653516009500))) (node (node (node (lf 598041) (lf 981880384332185646) (lf 598041) (lf 598041)) (node (lf 12027664485213765386246) (lf 124809334931478) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 62129454227529) (lf 7305658333195195957270) (lf 62129454227529) (lf 62129454227529)) (lf 3318163)) (node (node (lf 10134659219) (lf 125351036928054) (lf 10134659219) (lf 10134659219)) (node (lf 14966939847) (lf 138003608223792) (lf 14966939847) (lf 14966939847)) (node (lf 16040911023) (lf 127558113624096) (lf 16040911023) (lf 16040911023)) (lf 9060679708)) (node (node (lf 11476967587) (lf 1026943867054456890) (lf 11476967587) (lf 11476967587)) (node (lf 52232641470535) (lf 6124994649384040972300) (lf 52232641470535) (lf 52232641470535)) (lf 13872496543863466164312) (lf 119855693889626)) (node (node (lf 61027123601455) (lf 9371981940512506298464) (lf 61027123601455) (lf 61027123601455)) (node (lf 14967070935) (lf 936826793187606542) (lf 14967070935) (lf 14967070935)) (lf 3178789) (lf 1144031961552699420))) (node (node (node (lf 1006739467) (lf 95665834098734) (lf 1006739467) (lf 1006739467)) (node (lf 5973352521) (lf 1044959918455324698) (lf 5973352521) (lf 5973352521)) (node (lf 1080992018976014504) (lf 84666556350490) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3539307)) (node (node (lf 10256777027746147745798) (lf 1026940568519524406) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 62128917192777) (lf 127558583386174) (lf 62128917192777) (lf 62128917192777)) (node (lf 1085498367919587536) (lf 972868784883220518) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 95666438111278)) (node (node (lf 88858040197222780681601030) (lf 1144046255204073530) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 9076798002144061571222) (lf 76969974956044) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 14093884496544902529086) (lf 1144040757645852677)) (node (node (lf 3557187603) (lf 1144046255204139120) (lf 3557187603) (lf 3557187603)) (node (lf 1585320401054597152) (lf 693635710233821204) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3424565) (lf 1144040757645852700))))) (node (node (node (node (node (lf 155655) (lf 139646433427484) (lf 155655) (lf 155655)) (node (lf 11363716797751741530132) (lf 124803965255692) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 15101305049) (lf 81367081943060) (lf 15101305049) (lf 15101305049)) (lf 3211577)) (node (node (lf 10403029131) (lf 126450682740788) (lf 10403029131) (lf 10403029131)) (node (lf 14564270279) (lf 16844718112) (lf 14564270279) (lf 14564270279)) (node (lf 909411) (lf 8560036932408750424090) (lf 909411) (lf 909411)) (lf 3359091)) (node (node (lf 963853893275631750) (lf 1144034160575987766) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 101553901350691461164236816) (lf 124809335308356) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 974947) (lf 14764408880) (lf 974947) (lf 974947)) (lf 8926462004)) (node (node (lf 127005338427555) (lf 9371909871923351961676) (lf 127005338427555) (lf 127005338427555)) (node (lf 66526963769431) (lf 999876089398689804) (lf 66526963769431) (lf 66526963769431)) (lf 1148555360443678942) (lf 95661135872028))) (node (node (node (lf 1597579) (lf 1035923578652377134) (lf 1597579) (lf 1597579)) (node (lf 11585104751532957909034) (lf 124809334865934) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 134705812644037) (lf 999880487445331988) (lf 134705812644037) (lf 134705812644037)) (lf 3227973)) (node (node (lf 1171471) (lf 981902372551442484) (lf 1171471) (lf 1171471)) (node (lf 1663115) (lf 124805575999524) (lf 1663115) (lf 1663115)) (node (lf 1859787) (lf 114354578391072) (lf 1859787) (lf 1859787)) (lf 3506557)) (node (node (lf 50031738724379) (lf 131949717749814) (lf 50031738724379) (lf 50031738724379)) (node (lf 14698602707) (lf 1044959922079203408) (lf 14698602707) (lf 14698602707)) (node (lf 1859795) (lf 1044956073788506192) (lf 1859795) (lf 1859795)) (lf 139646903238710)) (node (node (lf 7046897705) (lf 9371972927815693402198) (lf 7046897705) (lf 7046897705)) (node (lf 122610379350219) (lf 76969975152652) (lf 122610379350219) (lf 122610379350219)) (lf 3326217) (lf 3892756508))) (node (node (node (lf 188423) (lf 9371864819434403758126) (lf 188423) (lf 188423)) (node (lf 55530236715075) (lf 124804636344342) (lf 55530236715075) (lf 55530236715075)) (node (lf 135805189808295) (lf 999920073488187412) (lf 135805189808295) (lf 135805189808295)) (lf 3277145)) (node (node (lf 3288604689) (lf 1080989262411497524) (lf 3288604689) (lf 3288604689)) (node (lf 8707854109071898132676) (lf 1044959919260631078) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1957999) (lf 936856480001851424) (lf 1957999) (lf 1957999)) (lf 3892543495)) (node (node (lf 14899396750) (lf 1035945568885194810) (lf 14899396750) (lf 14899396750)) (node (lf 990910679371776148) (lf 6051198665889813790732) (lf 990910679371776148) (lf 990910679371776148)) (lf 8523800679) (lf 1080976069681348684)) (node (node (lf 1941669) (lf 9372026973210245202010) (lf 1941669) (lf 1941669)) (node (lf 69825498701911) (lf 999920072951316492) (lf 69825498701911) (lf 69825498701911)) (lf 3326229) (lf 8053538844))) (node (node (node (lf 1646727) (lf 1008901982096457774) (lf 1646727) (lf 1646727)) (node (lf 127008023044291) (lf 1022408385213284378) (lf 127008023044291) (lf 127008023044291)) (node (lf 66528037642281) (lf 936831191234363414) (lf 66528037642281) (lf 66528037642281)) (lf 3375461)) (node (node (lf 12013756563) (lf 139646432919606) (lf 12013756563) (lf 12013756563)) (node (lf 16040845455) (lf 138002668585016) (lf 16040845455) (lf 16040845455)) (node (lf 62129454063665) (lf 936838887815708708) (lf 62129454063665) (lf 62129454063665)) (lf 139647037456412)) (node (node (lf 8338730055520019054755) (lf 1144037459110920250) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 119311441748167) (lf 8559964867118130970636) (lf 119311441748167) (lf 119311441748167)) (lf 1007707) (lf 123153624596485)) (node (node (lf 130853629149326) (lf 1144037459111149664) (lf 130853629149326) (lf 130853629149326)) (node (lf 17114587351) (lf 7305658328797149446158) (lf 17114587351) (lf 17114587351)) (lf 3211559) (lf 1080987063388209180)))) (node (node (node (node (lf 286731) (lf 981880382318608430) (lf 286731) (lf 286731)) (node (lf 34638441930775) (lf 1022424876948422668) (lf 34638441930775) (lf 34638441930775)) (node (lf 827491) (lf 972858889278324756) (lf 827491) (lf 827491)) (lf 3359035)) (node (node (lf 11476885643) (lf 139646432886836) (lf 11476885643) (lf 11476885643)) (node (lf 15638012101) (lf 16844832800) (lf 15638012101) (lf 15638012101)) (node (lf 811051) (lf 972867685371379744) (lf 811051) (lf 811051)) (lf 3375481)) (node (node (lf 3825410071) (lf 123153356161078) (lf 3825410071) (lf 3825410071)) (node (lf 15101206673) (lf 1022431477910601798) (lf 15101206673) (lf 15101206673)) (node (lf 811059) (lf 120960238354480) (lf 811059) (lf 811059)) (lf 117653515976709)) (node (node (lf 1035923583082487942) (lf 9371954907919625748556) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 15101272279) (lf 8191093036038052151308) (lf 15101272279) (lf 15101272279)) (lf 17047617760) (lf 1035923578652311580))) (node (node (node (lf 7158066364012550996100) (lf 1144009971319881774) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 94905178124557991190806554) (lf 124804502257684) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 9003074085041039229092) (lf 972858889278521364) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3211591)) (node (node (lf 11745239183) (lf 117655797940276) (lf 11745239183) (lf 11745239183)) (node (lf 44535388921925) (lf 1022425978070679588) (lf 44535388921925) (lf 44535388921925)) (node (lf 9224444023323630321834) (lf 4161208352) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3408255)) (node (node (lf 18143888236565) (lf 139646433460278) (lf 18143888236565) (lf 18143888236565)) (node (lf 14698569875) (lf 1044959922616074328) (lf 14698569875) (lf 14698569875)) (lf 8389599349) (lf 112155286781959)) (node (node (lf 1400875) (lf 1080981566635507798) (lf 1400875) (lf 1400875)) (node (lf 9224371956933029675162) (lf 999876089398886412) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3293453) (lf 123151745204252))) (node (node (node (lf 1237127) (lf 8855401021365870575662) (lf 1237127) (lf 1237127)) (node (lf 13758931139) (lf 137998776008726) (lf 13758931139) (lf 13758931139)) (node (lf 1908841) (lf 82467533094934) (lf 1908841) (lf 1908841)) (lf 3391835)) (node (node (lf 14026940559) (lf 8322482228) (lf 14026940559) (lf 14026940559)) (node (lf 8707854107422429315212) (lf 124807723647024) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8523735143) (lf 972886377069330464) (lf 8523735143) (lf 8523735143)) (lf 125353386082332)) (node (node (lf 1297054836503805968) (lf 1144031961552699450) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 1098999269854576788) (lf 7231790286609372577804) (lf 1098999269854576788) (lf 1098999269854576788)) (lf 7986798647) (lf 981902375437156438)) (node (node (lf 1433647) (lf 8486529217773582450784) (lf 1433647) (lf 1433647)) (node (lf 1576329145255452758) (lf 7969660050658608447502) (lf 1576329145255452758) (lf 1576329145255452758)) (lf 3277079) (lf 1008918473160097820))) (node (node (node (lf 1384593) (lf 9371972905825460846638) (lf 1384593) (lf 1384593)) (node (lf 4899528773) (lf 1022425977399590938) (lf 4899528773) (lf 4899528773)) (node (lf 132506789388489) (lf 990906277297782806) (lf 132506789388489) (lf 132506789388489)) (lf 3359079)) (node (node (lf 83417800140907063963435012) (lf 981902372551442486) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1071978771065159822) (lf 138003608223800) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 13577312604388730732592) (lf 91263223595046) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 963865986695086126)) (node (node (lf 11342749859) (lf 1144039658134208570) (lf 11342749859) (lf 11342749859)) (node (lf 119311441649815) (lf 7674539165976971395084) (lf 119311441649815) (lf 119311441649815)) (lf 1711436586065756268) (lf 125352379449349)) (node (node (lf 1369121227842846736) (lf 125352648048740) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 1843297) (lf 675621310113693716) (lf 1843297) (lf 1843297)) (lf 3522863) (lf 1035953265466703900)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1080959575597154350) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 93696104730989123407855638) (lf 138003474382860) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1859779) (lf 7231862348601457147924) (lf 1859779) (lf 1859779)) (lf 3506491)) (node (node (lf 42333143965709) (lf 126450682773556) (lf 42333143965709) (lf 42333143965709)) (node (lf 1663051) (lf 124808529051680) (lf 1663051) (lf 1663051)) (node (lf 1941731) (lf 91263223513120) (lf 1941731) (lf 1941731)) (lf 3473785)) (node (node (lf 3825475609) (lf 1080989262411497526) (lf 3825475609) (lf 3825475609)) (node (lf 1728595) (lf 1130525565549002822) (lf 1728595) (lf 1728595)) (node (lf 2056437) (lf 114354578505784) (lf 2056437) (lf 2056437)) (lf 125353251864630)) (node (node (lf 3288670247) (lf 1144026463994839116) (lf 3288670247) (lf 3288670247)) (node (lf 1008925627905540248) (lf 7305658327697637818380) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3514795) (lf 1144009971319816220))) (node (node (node (lf 303109) (lf 1026916379263451182) (lf 303109) (lf 303109)) (node (lf 69823216672815) (lf 1022425976996937748) (lf 69823216672815) (lf 69823216672815)) (node (lf 57731273252903) (lf 972858889278570516) (lf 57731273252903) (lf 57731273252903)) (lf 3244369)) (node (node (lf 1433743) (lf 119854821228596) (lf 1433743) (lf 1433743)) (node (lf 121510062301387) (lf 1044959919126413348) (lf 121510062301387) (lf 121510062301387)) (node (lf 8389501029) (lf 127550328602656) (lf 8389501029) (lf 8389501029)) (lf 3539327)) (node (node (lf 1279038238836817932) (lf 1026932871938015290) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 14832836805) (lf 5460875833932270125068) (lf 14832836805) (lf 14832836805)) (lf 8389566517) (lf 126452897726522)) (node (node (lf 1433771) (lf 8412724223781565628506) (lf 1433771) (lf 1433771)) (node (lf 15101305051) (lf 972854491232059404) (lf 15101305051) (lf 15101305051)) (lf 3244303) (lf 8321941532))) (node (node (node (lf 598021) (lf 8265123225404600696878) (lf 598021) (lf 598021)) (node (lf 15369609413) (lf 1022431474689376278) (lf 15369609413) (lf 15369609413)) (node (lf 62129454243913) (lf 1044917583901622294) (lf 62129454243913) (lf 62129454243913)) (lf 3539291)) (node (node (lf 1543675923) (lf 117653516009526) (lf 1543675923) (lf 1543675923)) (node (lf 16040730823) (lf 124809065988144) (lf 16040730823) (lf 16040730823)) (node (lf 16175194287) (lf 1044949469739221024) (lf 16175194287) (lf 16175194287)) (lf 131948911755271)) (node (node (lf 1335331) (lf 119854821228602) (lf 1335331) (lf 1335331)) (node (lf 52232775721031) (lf 8191020978444014092300) (lf 52232775721031) (lf 52232775721031)) (lf 16577781975) (lf 1026940570734198874)) (node (node (lf 26941189316623) (lf 8855473106447699329120) (lf 26941189316623) (lf 26941189316623)) (node (lf 15101321431) (lf 747675606019473422) (lf 15101321431) (lf 15101321431)) (lf 3211553) (lf 1008923970718318620))) (node (node (node (lf 1646761) (lf 1080959576134516782) (lf 1646761) (lf 1646761)) (node (lf 5436416069) (lf 124809334964250) (lf 5436416069) (lf 5436416069)) (node (lf 8855486620552901755048) (lf 8560289131788860375062) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3539303)) (node (node (lf 83572884127876) (lf 117656066375734) (lf 83572884127876) (lf 83572884127876)) (node (lf 62127843418185) (lf 124808529051710) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507057856721) (lf 120957419585574) (lf 132507057856721) (lf 132507057856721)) (lf 1080959577006932014)) (node (node (lf 1368103) (lf 1144040757645852730) (lf 1368103) (lf 1368103)) (node (lf 135804116066455) (lf 747674506507845644) (lf 135804116066455) (lf 135804116066455)) (lf 1711436586065756268) (lf 126451891093509)) (node (node (lf 1369155862660448272) (lf 126452159676518) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 53332287299617) (lf 990874391325884436) (lf 53332287299617) (lf 53332287299617)) (lf 3260721) (lf 1080990361923141660)))) (node (node (node (node (lf 1138823) (lf 963865983540707374) (lf 1138823) (lf 1138823)) (node (lf 66524279136309) (lf 124804099604494) (lf 66524279136309) (lf 66524279136309)) (node (lf 107598678076773038304280644) (lf 7231871355800711905300) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3350935)) (node (node (lf 9887797112474236461060) (lf 139646432919604) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 14698520779) (lf 15235514400) (lf 14698520779) (lf 14698520779)) (node (lf 1958115) (lf 972868784883023904) (lf 1958115) (lf 1958115)) (lf 3391869)) (node (node (lf 14563877015) (lf 126451891093558) (lf 14563877015) (lf 14563877015)) (node (lf 1761491) (lf 124809335406672) (lf 1761491) (lf 1761491)) (node (lf 2023651) (lf 999917870841004088) (lf 2023651) (lf 2023651)) (lf 131948911968263)) (node (node (lf 3825541157) (lf 8412724221582542372950) (lf 3825541157) (lf 3825541157)) (node (lf 12765696389844703002650) (lf 972854491231944716) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3211529) (lf 131948911951900))) (node (node (node (lf 1351813) (lf 1144009971319914542) (lf 1351813) (lf 1351813)) (node (lf 13356277955) (lf 124809334915092) (lf 13356277955) (lf 13356277955)) (node (lf 108203214782563297027211302) (lf 7969885233938512265236) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3424599)) (node (node (lf 5435957263) (lf 123153356161076) (lf 5435957263) (lf 5435957263)) (node (lf 114912724033677) (lf 1022424878693253158) (lf 114912724033677) (lf 114912724033677)) (node (lf 1974509) (lf 118753161887776) (lf 1974509) (lf 1974509)) (lf 3489890311)) (node (node (lf 14966513807) (lf 112158508154938) (lf 14966513807) (lf 14966513807)) (node (lf 16443482309) (lf 639588117061419020) (lf 16443482309) (lf 16443482309)) (lf 8523817079) (lf 981896877879017548)) (node (node (lf 11745452171) (lf 9371972930014716657754) (lf 11745452171) (lf 11745452171)) (node (lf 123160135155916) (lf 7969885229540465754124) (lf 123160135155916) (lf 123160135155916)) (lf 3195157) (lf 119852807700508))) (node (node (node (lf 598057) (lf 981880384600621102) (lf 598057) (lf 598057)) (node (lf 98531217821732469624815622) (lf 138003474464790) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 62129454227497) (lf 7674593214670058078230) (lf 62129454227497) (lf 62129454227497)) (lf 3375457)) (node (node (lf 10403094675) (lf 126450682773558) (lf 10403094675) (lf 10403094675)) (node (lf 13624729743) (lf 127558583386160) (lf 13624729743) (lf 13624729743)) (node (lf 2089199) (lf 1044957166320730144) (lf 2089199) (lf 2089199)) (lf 9060712476)) (node (node (lf 12013838499) (lf 1035951066443415610) (lf 12013838499) (lf 12013838499)) (node (lf 52232641470487) (lf 675616913140924428) (lf 52232641470487) (lf 52232641470487)) (lf 13872496543863466164280) (lf 1144034161046044762)) (node (node (lf 91277957943849737030778894) (lf 1080987063925211232) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14967070935) (lf 972855590743441422) (lf 14967070935) (lf 14967070935)) (lf 3195173) (lf 119854821228572))) (node (node (node (lf 1812045835) (lf 1144009971320422446) (lf 1812045835) (lf 1812045835)) (node (lf 7047094345) (lf 124805575901216) (lf 7047094345) (lf 7047094345)) (node (lf 909421) (lf 936833390257373210) (lf 909421) (lf 909421)) (lf 3285391)) (node (node (lf 84023517546404981246148614) (lf 1035947767908483126) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12396716473473078755400) (lf 1022425980218163268) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 974965) (lf 999890383050096678) (lf 974965) (lf 974965)) (lf 1144009971790233646)) (node (node (lf 88859811084653856798556166) (lf 8322482234) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 9076770979996205891734) (lf 891789696731185164) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 14093884496544902398014) (lf 1144046255673950320)) (node (node (lf 3959873587) (lf 1144046255204171888) (lf 3959873587) (lf 3959873587)) (node (lf 15101321437) (lf 693635710636474388) (lf 15101321437) (lf 15101321437)) (lf 3408183) (lf 131949449314332))))) (node (node (node (node (node (lf 286727) (lf 139646433460252) (lf 286727) (lf 286727)) (node (lf 31339772796967) (lf 1022407284762116108) (lf 31339772796967) (lf 31339772796967)) (node (lf 15101305041) (lf 81367618813972) (lf 15101305041) (lf 15101305041)) (lf 3227961)) (node (node (lf 11476770955) (lf 131948911968308) (lf 11476770955) (lf 11476770955)) (node (lf 15638012103) (lf 15234170912) (lf 15638012103) (lf 15638012103)) (node (lf 909387) (lf 8560262112390119358490) (lf 909387) (lf 909387)) (lf 3424627)) (node (node (lf 1253401) (lf 1026943867054456886) (lf 1253401) (lf 1253401)) (node (lf 15101206733) (lf 1022439174357893188) (lf 15101206733) (lf 15101206733)) (node (lf 974931) (lf 127550328602672) (lf 974931) (lf 974931)) (lf 8926494772)) (node (node (lf 783718705347707014) (lf 8412724216084984234060) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 66526963769417) (lf 1044912086343483404) (lf 66526963769417) (lf 66526963769417)) (lf 2089201) (lf 95661404307484))) (node (node (node (lf 1335443) (lf 1080959575597170734) (lf 1335443) (lf 1335443)) (node (lf 11585104751532957909018) (lf 1044959917650018318) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 134705812644005) (lf 1044916484390125588) (lf 134705812644005) (lf 134705812644005)) (lf 3260741)) (node (node (lf 1215980696489771014) (lf 1008923970718318644) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 14698504387) (lf 137999715532836) (lf 14698504387) (lf 14698504387)) (node (lf 1859755) (lf 118753161773088) (lf 1859755) (lf 1859755)) (lf 3539325)) (node (node (lf 14698111123) (lf 1144046255204073526) (lf 14698111123) (lf 14698111123)) (node (lf 14430134467) (lf 124809335472216) (lf 14430134467) (lf 14430134467)) (node (lf 1859763) (lf 1044957174105440350) (lf 1859763) (lf 1859763)) (lf 139646432886791)) (node (node (lf 11342766245) (lf 8855473100950141190230) (lf 11342766245) (lf 11342766245)) (node (lf 122610379350171) (lf 936825693676175372) (lf 122610379350171) (lf 122610379350171)) (lf 3195149) (lf 112155286749212))) (node (node (node (lf 319495) (lf 8043744282121173909550) (lf 319495) (lf 319495)) (node (lf 55530505183301) (lf 137998775877654) (lf 55530505183301) (lf 55530505183301)) (node (lf 9076870068535266394310) (lf 747680004065984534) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3293529)) (node (node (lf 5436088337) (lf 126452159529012) (lf 5436088337) (lf 5436088337)) (node (lf 8117504253868195217548) (lf 15234170928) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7584211047) (lf 972885277557686304) (lf 7584211047) (lf 7584211047)) (lf 9060171804)) (node (node (lf 122056126677134) (lf 1080981565829988410) (lf 122056126677134) (lf 122056126677134)) (node (lf 1098999269854691476) (lf 666609713886167052) (lf 1098999269854691476) (lf 1098999269854691476)) (lf 8523800663) (lf 1080976068271767559)) (node (node (lf 15906152589) (lf 119855089909850) (lf 15906152589) (lf 15906152589)) (node (lf 69825364451415) (lf 8560289126291302236172) (lf 69825364451415) (lf 69825364451415)) (lf 3162391) (lf 8321974300))) (node (node (node (lf 1253509) (lf 1008901982364893230) (lf 1253509) (lf 1253509)) (node (lf 15503909063) (lf 124804904910874) (lf 15503909063) (lf 15503909063)) (node (lf 132506789404901) (lf 7305793441184017317910) (lf 132506789404901) (lf 132506789404901)) (lf 3391845)) (node (node (lf 14161240211) (lf 1008918473160097846) (lf 14161240211) (lf 14161240211)) (node (lf 1071978771065159878) (lf 124809065988152) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 13577312605488510992464) (lf 120957285367844) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 95666437521454)) (node (node (lf 1351717) (lf 1035953265466703930) (lf 1351717) (lf 1351717)) (node (lf 122610110881991) (lf 693631311650439180) (lf 122610110881991) (lf 122610110881991)) (lf 1007675) (lf 1035953265466703877)) (node (node (lf 130853629116558) (lf 1035953266674679908) (lf 130853629116558) (lf 130853629116558)) (node (lf 1827031) (lf 7969741115451901263886) (lf 1827031) (lf 1827031)) (lf 3227943) (lf 123153356161052)))) (node (node (node (node (lf 548875) (lf 1008901980485484590) (lf 548875) (lf 548875)) (node (lf 31339772698647) (lf 1022431474018287628) (lf 31339772698647) (lf 31339772698647)) (node (lf 843875) (lf 120956211429396) (lf 843875) (lf 843875)) (lf 3391803)) (node (node (lf 13624369291) (lf 112155286782004) (lf 13624369291) (lf 13624369291)) (node (lf 14564335817) (lf 124807723647008) (lf 14564335817) (lf 14564335817)) (node (lf 614443) (lf 120957285204000) (lf 614443) (lf 614443)) (lf 3408249)) (node (node (lf 2214797333) (lf 123153624596534) (lf 2214797333) (lf 2214797333)) (node (lf 16174948497) (lf 1130517868967493702) (lf 16174948497) (lf 16174948497)) (node (lf 679987) (lf 1044949469739221040) (lf 679987) (lf 679987)) (lf 117656670355510)) (node (node (lf 1035923583015338118) (lf 8486529206778466173004) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14564384969) (lf 8560027917512914272268) (lf 14564384969) (lf 14564384969)) (lf 3195139) (lf 1080959575597105180))) (node (node (node (lf 1089541) (lf 963865983540740142) (lf 1089541) (lf 1089541)) (node (lf 34638576148527) (lf 137998641790996) (lf 34638576148527) (lf 34638576148527)) (node (lf 9003056068993060733092) (lf 120956211626004) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3260743)) (node (node (lf 1187983) (lf 117656066375732) (lf 1187983) (lf 1187983)) (node (lf 44535388921869) (lf 1022431475628900388) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584194661) (lf 114354578456608) (lf 7584194661) (lf 7584194661)) (lf 3441023)) (node (node (lf 18143888236557) (lf 963882476215304250) (lf 18143888236557) (lf 18143888236557)) (node (lf 14832836819) (lf 124809469722718) (lf 14832836819) (lf 14832836819)) (lf 8121131109) (lf 117656670355514)) (node (node (lf 3959808043) (lf 9372026971011221946454) (lf 3959808043) (lf 3959808043)) (node (lf 9224371956933029609626) (lf 1044912086343680012) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3326221) (lf 126450682740764))) (node (node (node (lf 1368199) (lf 963865985822670894) (lf 1368199) (lf 1368199)) (node (lf 125907840311491) (lf 124804636540950) (lf 125907840311491) (lf 125907840311491)) (node (lf 62129454243941) (lf 936831191234117654) (lf 62129454243941) (lf 62129454243941)) (lf 3440987)) (node (node (lf 14026940557) (lf 139646433427508) (lf 14026940557) (lf 14026940557)) (node (lf 8707854109071898083468) (lf 124807857881136) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7449927727) (lf 1044943972181000224) (lf 7449927727) (lf 7449927727)) (lf 126450682527749)) (node (node (lf 10625756950164750401552) (lf 1008926169741606970) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 1761367) (lf 7674512144379207122956) (lf 1761367) (lf 1761367)) (lf 7986667575) (lf 1026938371710943318)) (node (node (lf 26941189349415) (lf 8855464099248444571744) (lf 26941189349415) (lf 26941189349415)) (node (lf 123710025195735) (lf 990873291411587086) (lf 123710025195735) (lf 123710025195735)) (lf 3293463) (lf 112158239719452))) (node (node (node (lf 1646737) (lf 1035923579860729902) (lf 1646737) (lf 1646737)) (node (lf 5436416071) (lf 1022431474957811738) (lf 5436416071) (lf 5436416071)) (node (lf 132506789388457) (lf 8191291199919214952470) (lf 132506789388457) (lf 132506789388457)) (lf 3408231)) (node (node (lf 10182728842672787832836) (lf 1008923970718318646) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1071978771065127054) (lf 127558583386168) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 16175194345) (lf 1044926379994775590) (lf 16175194345) (lf 16175194345)) (lf 981880385204600878)) (node (node (lf 15369281699) (lf 1080990361923141690) (lf 15369281699) (lf 15369281699)) (node (lf 135804250415255) (lf 990876589812301836) (lf 135804250415255) (lf 135804250415255)) (lf 1711436586065756268) (lf 125352379449351)) (node (node (lf 1369155862660497448) (lf 1144039658134405220) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 53332690018385) (lf 675621311724306452) (lf 53332690018385) (lf 53332690018385)) (lf 3178801) (lf 1080989262411497500)))) (node (node (node (node (lf 1138821) (lf 95665565106222) (lf 1138821) (lf 1138821)) (node (lf 93696104703966975552176150) (lf 1044959917515800588) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1859747) (lf 990882087907393556) (lf 1859747) (lf 1859747)) (lf 3522875)) (node (node (lf 9887580933094851559428) (lf 131948912001076) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 6107537483) (lf 138002668584992) (lf 6107537483) (lf 6107537483)) (node (lf 2056429) (lf 91263626166304) (lf 2056429) (lf 2056429)) (lf 3187075)) (node (node (lf 5972959257) (lf 125352379449398) (lf 5972959257) (lf 5972959257)) (node (lf 6107619411) (lf 1044959921408114758) (lf 6107619411) (lf 6107619411)) (node (lf 2007267) (lf 936856480001851448) (lf 2007267) (lf 2007267)) (lf 126450682740741)) (node (node (lf 3825541159) (lf 1144026463994871884) (lf 3825541159) (lf 3825541159)) (node (lf 1794139) (lf 76969975087116) (lf 1794139) (lf 1794139)) (lf 3547567) (lf 3624304668))) (node (node (node (lf 565253) (lf 1035923578652409902) (lf 565253) (lf 565253)) (node (lf 1432213954964668462) (lf 1022431474555158548) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 108203214782563847118798918) (lf 120956211675156) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3260753)) (node (node (lf 1140973581) (lf 119855089664052) (lf 1140973581) (lf 1140973581)) (node (lf 121509793849541) (lf 124805710217254) (lf 121509793849541) (lf 121509793849541)) (node (lf 8389501005) (lf 107756703432736) (lf 8389501005) (lf 8389501005)) (lf 119855693643783)) (node (node (lf 10403111055) (lf 1035940071326974010) (lf 10403111055) (lf 10403111055)) (node (lf 16443482329) (lf 639588115048153100) (lf 16443482329) (lf 16443482329)) (lf 7852564533) (lf 8926494778)) (node (node (lf 1400995) (lf 8855446081551400173658) (lf 1400995) (lf 1400995)) (node (lf 123709890977997) (lf 120955674804236) (lf 123709890977997) (lf 123709890977997)) (lf 3260687) (lf 139646432886812))) (node (node (node (lf 204817) (lf 8486484154289517969454) (lf 204817) (lf 204817)) (node (lf 8412634141899923931268) (lf 1130517865746268182) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 62129454243881) (lf 8191093041535610290198) (lf 62129454243881) (lf 62129454243881)) (lf 3162463)) (node (node (lf 1812111379) (lf 119852807700534) (lf 1812111379) (lf 1812111379)) (node (lf 14027382927) (lf 15235514416) (lf 14027382927) (lf 14027382927)) (node (lf 17114718439) (lf 1044953867785797664) (lf 17114718439) (lf 17114718439)) (lf 131950455947292)) (node (node (lf 2617548835) (lf 119855089664058) (lf 2617548835) (lf 2617548835)) (node (lf 52232775720983) (lf 8559955859918876213260) (lf 52232775720983) (lf 52232775720983)) (lf 139654554501334) (lf 1035947767908483077)) (node (node (lf 61026184060967) (lf 1035951067651424352) (lf 61026184060967) (lf 61026184060967)) (node (lf 15101321431) (lf 78068547059726) (lf 15101321431) (lf 15101321431)) (lf 3244321) (lf 1035945568885194780))) (node (node (node (lf 7379454317793767374980) (lf 1080959576402952238) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 5973286981) (lf 138003474497562) (lf 5973286981) (lf 5973286981)) (node (lf 1049465172316979368) (lf 84665616826394) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3359083)) (node (node (lf 1237015) (lf 1144031961552699446) (lf 1237015) (lf 1237015)) (node (lf 62128917192781) (lf 138002668585022) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175177937) (lf 1044926379994841126) (lf 16175177937) (lf 16175177937)) (lf 1080959575597105159)) (node (node (lf 56628003282983) (lf 131949449314362) (lf 56628003282983) (lf 56628003282983)) (node (lf 9076798002144061571270) (lf 76969035431948) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 2089087) (lf 126451891093511)) (node (node (lf 3691421747) (lf 1144040757646032998) (lf 3691421747) (lf 3691421747)) (node (lf 1585320401457315920) (lf 8559964871516177481748) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3309873) (lf 126451891093532)))) (node (node (node (node (lf 1204359) (lf 981880382318624814) (lf 1204359) (lf 1204359)) (node (lf 11511025036863824265240) (lf 1022424877082640398) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 107598678076771388835266596) (lf 81368021598228) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3547567)) (node (node (lf 13758472331) (lf 981896874993221684) (lf 13758472331) (lf 13758472331)) (node (lf 13758980235) (lf 16846127136) (lf 13758980235) (lf 13758980235)) (node (lf 2056431) (lf 1044926379994693664) (lf 2056431) (lf 2056431)) (lf 3416479)) (node (node (lf 14563877013) (lf 126452159529014) (lf 14563877013) (lf 14563877013)) (node (lf 1794259) (lf 138003474939984) (lf 1794259) (lf 1794259)) (node (lf 2023635) (lf 999917870841004094) (lf 2023635) (lf 2023635)) (lf 8926462006)) (node (node (lf 7046766629) (lf 8855446079352376918102) (lf 7046766629) (lf 7046766629)) (node (lf 12765696389844702937114) (lf 120955674689548) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3227913) (lf 8053489692))) (node (node (node (lf 1613957) (lf 7896125293534955274286) (lf 1613957) (lf 1613957)) (node (lf 13624713411) (lf 138003474448404) (lf 13624713411) (lf 13624713411)) (node (lf 135805324288199) (lf 8560181044298291658772) (lf 135805324288199) (lf 135805324288199)) (lf 3490135)) (node (node (lf 2214731789) (lf 123153624596532) (lf 2214731789) (lf 2214731789)) (node (lf 121510062301325) (lf 1022425978204897318) (lf 121510062301325) (lf 121510062301325)) (node (lf 15906676941) (lf 14764458016) (lf 15906676941) (lf 15906676941)) (lf 3624108037)) (node (node (lf 10335993998) (lf 1144026463994478650) (lf 10335993998) (lf 10335993998)) (node (lf 14832672917) (lf 7969633027961332547596) (lf 14832672917) (lf 14832672917)) (lf 8121147495) (lf 1026932874152804428)) (node (node (lf 1400997) (lf 1035947769384976474) (lf 1400997) (lf 1400997)) (node (lf 1826911) (lf 8560181039900245147660) (lf 1826911) (lf 1826911)) (lf 3227925) (lf 123151745237020))) (node (node (node (lf 79791760605869320014184452) (lf 9371927869829187059758) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 14430052551) (lf 1022439171270885398) (lf 14430052551) (lf 14430052551)) (node (lf 66527500738633) (lf 8191102048734865047574) (lf 66527500738633) (lf 66527500738633)) (lf 3408225)) (node (node (lf 10403111059) (lf 131948912001078) (lf 10403111059) (lf 10403111059)) (node (lf 14966939791) (lf 124807723647032) (lf 14966939791) (lf 14966939791)) (node (lf 17114718383) (lf 90163711967268) (lf 17114718383) (lf 17114718383)) (lf 139646432673797)) (node (node (lf 11476983971) (lf 1080987063388209210) (lf 11476983971) (lf 11476983971)) (node (lf 52232641372183) (lf 7969669056758351577100) (lf 52232641372183) (lf 52232641372183)) (lf 13872496543863466033208) (lf 1035951066443415557)) (node (node (lf 96218744414351) (lf 1080987064193646688) (lf 96218744414351) (lf 96218744414351)) (node (lf 17114587355) (lf 120955808776206) (lf 17114587355) (lf 17114587355)) (lf 3227941) (lf 1144034160575987740))) (node (node (node (lf 5033271307) (lf 1144009971320455214) (lf 5033271307) (lf 5033271307)) (node (lf 7047159881) (lf 137999715434528) (lf 7047159881) (lf 7047159881)) (node (lf 893027) (lf 972862187813208090) (lf 893027) (lf 893027)) (lf 3408241)) (node (node (lf 10256777044238889312262) (lf 1080983764853276726) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 12396644407632368042000) (lf 1022431477776384068) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 958563) (lf 8560181054193896308774) (lf 958563) (lf 958563)) (lf 112159112134708)) (node (node (lf 88859811120682653817520134) (lf 139646433427514) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 9076798002144061472918) (lf 936825693675978764) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 14093884496544365527102) (lf 1144046255204073479)) (node (node (lf 12013813906) (lf 139646433460344) (lf 12013813906) (lf 12013813906)) (node (lf 123710025179345) (lf 7674539170375017906196) (lf 123710025179345) (lf 123710025179345)) (lf 3424567) (lf 131949717749788))))))
set_option maxRecDepth 524288 in
private def p18712 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x198c31f45d18cc6174232dc6830cf1195e34186808c531a4c34845fb8d2617ea30ec61d0c51192630e86488c77187431d45f78cb617da2f4c65b0bd1178e32d85e28b1f1a642c746238d32188a2d2c6970cad144634485108b471a1428844918cf6124202fc5a500bd16762d1805e8b37167402f45918b36017a00ac5910029163e2c780148c2f185c30f86b50b0108962b38224845b159c11642278ace089a115c567045515ce2b085729a57158469545818ac616021cfc565073d0e8e2b283a2873715941cd439d8aca0e721d0c5650741107e206841e9b670c246d94d79834e35e26c7c56b1b1d35c62b58d709ad706a46b54d61807635820c3c04f030d062e027818a831f013c0c7426980a209a22c2c5690b090636027818c875f15ac1d743ad8ad60eb21d9c56b07650eae2b583aa814700e40514165882e0592120c415048103d601d80f48897104c2254105809a0412216c411085910be208842e8893104c22444478826111a0b9c03d02e5095e01f8256886310442184de38ac2378a61bc561186d0ec62b583b0865314a40748090864f0c9c194802c8123129c25280911b21133626684389bc715942b38956986f15942b189ca976f2edc61b8133197d2dbe096813316dd36ce269829905d92f166228133178915d62b085748ccb34a43324d7b846608bc392469d881e133c2a68d7a87f70fec6d9869c9af705e421c456f8ac215ba6bbc1111aed34c629984b51afd31de63b8c0502622dda678c17919e115c62b08570987306bc698457b862e0f1c1ce456f8ade35ec2bd4c31878e15e25d8cc39177204cc660460d807600e401f8c31196e04cc5d845758aea18321b2c3650a5137862b381af045e08926eccdd900bd377e02f8dd9013919ae341866a814f010c0534ddd899a10da2cfc68b0b3e017a6dfcdbf00bd371602f8dc502d119a633486930d41376e1b3836d0289190632085c78d2e171a6e7cdcf0b9516f634c85bc9bb3169c2ce4dd78bae054a2dcc5f70cb616e26eac0d501f5374e4f289b9078e26826e3c8e31b8e24b26e8c1f903fa222a2ffc6930bfd1a1e34986870a21190e34586428b631a5c2d84dcf8d16175a6e6c6730c25372e117892c8b4f1a642d34dc98462371e119882a9b8b17742ce45fd8c1e17f26e1c38b0b43017c2d086449b7f36fc2cf4dc18c8636fe34586348bbf1a2c2ef4dbd819a01da1a6c19b02d10d161a28519069936ee30b861f0ca936e62b382311aa118f6349863c9a77159c0928d3a9b0b187c30b46738d0619ca354c567046236122bdc6a90c1a158c2bd8509044936de6a5869a9b6b0c5c1e0839a9b671a7c32f4db18a8a13342bc4d93854612b2330c6611b2536be14c82c49b5b0a3403b43b1853a0c7c1dc83b09b5717646d4c5a100bd181e34586068c17196c3054363862e0d8a6d3c5990af1361e26485788cf319e4248464d897a0a8c6cf45938b261a722ccc5650d521ab42cc85930d3619346c384810ae514062b28297096e14026d2c0b505d9368e12a82c48c971aac3254d938aca0e7c1ce84871b2515fe2b1857e9aa315242be46618ac21aa435685990b261a6c3268d508b2b1654330437f8aee1632190c321064600b21bcc37f0a3e0de26d0c4d10ac6152411a857a9b3f134c2564d9d854a0a84016456d8ac615b42f68d9b8ac61514266857a887b103c21e4d99882613641338555089519de2cc86770921365e248869b0d5619da329c5950ca5365634f864c853f0a7c14d802c9a8f351c3264d938a0e15e26c8c415082e00b26c7c32507ba0eca318c6a30d0618c26c6c4e90d3a1a7c33f45018d5a164c32686a90b321a6c2b685010735362e2648d898ac615ea2f6cd7b0d51165e2cb85ec8ce31a4c3384d878aca0e6c28085709b0b07f41124d83835e07f41164d81896235fe2b0856c8af3158c2bc4d7d8c9635ee355869a8bd71a0c2f546b18bd61a0c3584d79809e061c26d8d549aef088c02f86090b4319f42d04d75807a069c0ac81729ae716f434c85d49ae30c941d64d6d817e0532666cd6d199a09bc6684d6f9ade335c13e8cd09adf09fc13d8cd49adb09c413d8cca9ad7110c1438d5c8313013c0da81b7031135a665c8273198135966b28cc904ea33526b3ca9304de2a52661ccc3199e09b46644cc384e609e46614d6584fa09e46624d6389b20a642564d5d809e35726b0c0dd01e9357e0da84c3053a12b26aec18b005609a26adc4f906253566028828700ed355e20985690aa214a22eec6990bb935560d3804f02b2062a315c6970c5515d62cc869b0ae9354e2b0860d0c2a16642ca869b0ca635461ce839f0a0212042ba4d3b8456143c1d0447f88fe15d434d85990c1a1a14112848d0a2111fe23f84830a22089434386930c210f4618f83b50ad60f4469d4d4f89c20bc26a6c127025200b26a5c6ab0c1935262b181fd0a9208b4699857a9a7f34fc1fb4d478b261ab269bc56b07c20c7c69b447388e60eca6a2c2610059350e05a81e49a83158c11984d1035e15fc6998228885710442154d3f9a52197269ec56b064a0f6c69dc2a3075534e62b5832507b634de15183b29a6b104412a84309a671ab4307c69f0c1d34c60fc82249a5f0a3423c4d2d8ac6192c32685990b261a6c356856d08fa15e2695c52d096e15ba694c6ab0d5111ce195832d005911c6238807508e5) (ReplayFast.packedGroup 6 0x3cc73d816889eb0db40824311862210ce66082790833179465b431180da059c0b18cbd04d6179465b826d04ea32e465d80cd17b20c4420c85db03aa325c65f8443066e391c21884f508f1106665b8275197609b465c806d02ce0174135816b02ae325c2218e4708f214e427a84308623179465b8275197603345ec826d197209ac20c82471c8e10cc2218c9702ae0c422edc0590bb616c473b4e4780da0c3c23a4d5b867232fa32cc0f3040232b22f2c1631ce632f22dfc0971c8e03ba210c52901ca31ea0b1c16304e232e413d8cbb05a60b5c0a2416384e232e413d8cbb02c60cce16b8bd882c709dc65b827b197632fc15d816300f201ec7348b7a82c7058c2da8059014d058e13f8cc104ee32dc1388cb9047a09ac13d8cbb197e0aec12b84291912106402e85bf0bbe058c2218c9702ae05aa0b1ccbf04ee32dc1358271197208f413d8cbb05760cfc604827f1982095c210833d066600fc028805b15162a3434582d106ea0b54256852901c2058c0168087011a2dec63d80d7026203ba2dbc5b70cb10c4602c805d03aa01ec0be809b0b4e17920adc15b197a09dc65b827b197609ac035827f198209c465c823d062239e40ad8cbd04ee32dc135827b197609fc66080711ab60c2412a84749ab7056c65e827b197609ac188827f198201ac6ad4e799cf20c4c2338256884b0214051431182b632f413b8cb706220ccc65f431182b632f413d8cbb04e232e4135827f198209dc65b8e7d00e20c441a3815b197a09ec2038cba862308f42128257062211ea73ec15b197a09dc65b833f197d39ee2f185c282b7056c6b5ccbb04ea0e4a0bfc20f02ae05fa6b4c07b014e02642d385b282b7056c201ccc104f20e4e7398cb682b70e4c1c8811f181232b408e8c4d00d60184033807104d62a2c54684f9062611e423d829909b212fc12a8539086212b465b8d6902b609b45ec8cb9080635ac1a58079064139e615d8cbe9ad309ac18482d7197235a4136847b085232da73bc07b015139d602d80590cfa17342db80a700f201ec5bd80a3057e0b0465d8275196d100e1358403057e0aec5bd8cb704da32e416b8bd900f639d4038811d023e31346568c091ad6099c23c4e7597b209ac73a83949ad7016c02c80d5014e16d42e580f9041e35ac64b4e7580f6016c02c834f06da313405385b50b9619f419c8c089ce70cd465f4e718a0a1434737cd891cdb34cc1124e6b810e39a606780a29ccf0a8c1f083b29ccb0c9c72a83771a8b040c6a24d8d9b1a35fa6d6c03f1b59398e1e38e109cc3150c2a088f49cbf19a420e4e5d817602e465240818102029a72dc0c7017a2f5a181c033006e00d460a42fd85fa01641814e5984f62c9272bc53f0a5a157434a868f0ce6164c21b847d1afd3956193837a8d170a043454e538c521aba728c15702d1393e2f68e249c9b17b42b945c98b7a1722725c4d10b01392629685709c8f16ac2e04e458a7a15f2721c4b70ae539062838487073538fe26c855504ce111a71ec29308f538ee29f86869c73120c1154e37836a079271ac1b5095938ce6ce84ac9c4304947104e0f89b2383a718c48b0735262625b89889c5f13742c24e2d810600b2715c5351afd38a62a785431355389e29a8d2d0cc1389629a85709c47168c34d4dab9b560532710cd53044d387e03782569c3b01ac1894e1b838a12b270cc4c10861385e2408d7e9c2b07e41154e139b7e0c02708c53d0a5a197a1dbc29d076d383e13382e69c1719741fc465f9a5a0e6c24084871c15197632f865d0b2634a46bf847d0af13836329839c9c1738242bc43ff853a12fc12a8deb07fe0b12704c5ed1afd36d61dc831f1bd636d412a8293072a047c1a54e079afe36dc1134e0589ae154422584471c0706a423d4e018352061a6ffcd95073537f6124861d00bd37ee297841c9bf318dc3464df7889a156a6fac5930d1d37ce29784510ab937c60f281e70376062a2fbc5f70b3937be6a8839e9b6b12fc6da4ded8b3a17dc0f94deb863e0ee412a83429bd3171c2c84da3860e0a6425f83bb1b45379e25f8da29bcb0a5c33c4ddf87720c7c1d54ddd896e35fa6eac4bf0a7236d612a842a9afb35f42b84d49835e35226c1c52d0d5712dc3558d519afa35fa6a4cd7f1a7736dc1144c3986ce0e52355c3170d3f0a5c1cd43b7876e0eaa34cc59d0d2f17dc0fa4693870a156a348c1af04590ba625082e88d1708f413446898062377a23fc56108fd1a1614b8d3a88e715ac239468384623522266c40f09991a062b38c388cfb01146ea467b881e37722bdc5630af519e62b28db4869b00d41a6466d845e360a333c5631aa110ee207843a8453159c114441d881a1072076c03301d910de207843682d700d40b54169806a05a2124c0370491026e018809a812f00c404b40998062026204ec031013903f602280fc81f7011407d40ff808a03fa07cc04501f103c601980f08153010c05440ab808602aa0bec04702f905fe023817e82f7011c0bd40f3806603ca125c037049503be01980ee84bb012412e425b8092096a2bec5630af910e620784388cc71a7c33345a38d56168a31bc6ab0cd9189e33e86268bc319f42f045ab8cfa16aa2fac67d0be916de33e85b68c5f19f431b46258cfa18ba00ac68b0029187e34586248bcf1a2c2f345cb8d16172a2dfc68b0b7d180630f86008c7f)) (q (ReplayFast.packedGroup 6 0x3be60b78164883f1a8c335841e9def12c47154683835e1a0a199c10906650d3625c842c81cf039c1a64d3580f63bda25fc4bf1a693bde05b80989deb01246d74ec3819e3b0a779c0491d8918962e6862504b53bc614382689ddf3a040b94eed8582028a2d7c5af02993bae06182b101310f962a983e51c5d182e30585ce9dd301ec773c0b7014d054e2ea81529ab3020c06580a282bb06ac6ac415b81b6041200fc04902b5006600c801f00ed00760ae81fe802f005c00e80769dcb01146d5423f847e095a771c049047637f2177c10f05dd3b86073831f0255021e043808909593b7e01981530baa175c2de859f000a03ba762c0331d893b7618e838081cb0a3c0724edb84da08ec12d82490c4618b276cc52d1afd0b7616e82e309590176146805c9daf011c76ac59d1da7182c10f4ed1833a083410f4ecf86b2298a219c0bf08653b360458d9094df29cc1fa8a6e9d9702e4510432384d60c8c7604ec989ca2a52763c10901aa03e24c9c44f13253b067608b0b04ea2c920b4c01102d13b166d485c101dd025e03e80968647101c1914ec3857e028a760c27d04f22bfa757c1571b891f9e75787e69d7f3a64191828f06913af624e84a505cd3aee59283f516593a762728e9c96532ca456e819515892ca60d18199156d0d9e142836696432ca458c83f116412ca61fa83f316513ae651d83f5146d3ade547812d14d53ad654a812d14dd3ace2728ad68fdf104420987ee8fef042c0878a59023628ea320c0fb0c820e223f7c7f70fde39fe22984590fd9046e08d8e7e9d6316c405445af8b5e174a757c41108261f8c22887e09d5b2ba42ac8b269d57273c4e6845913a9273e2288453139d3aa608580fa9d4f01240228a5281eb028c01080f48feb1474292837d05a60dea3f7c41108261fd422887ee9d4b02bc1764ea3963a0fd45934ea18822105c0d581729d3f0f0418b839c86cf104c20a836704d13a760ea8dec9d370aec14482569d1700ec7454ab5956a290c1008aee8fef104420987f18fe21ff422787f68497017c30e824a9d330a2406782bd06253a5e509813314793a5654e8a13026604bc51e8e7314e90c8e06783229d27167c73d45f78bee07b2748c129024e3642747c49d094a012c02882f09d1b2a1c53e8201145107ee07581fb04093a2e06e80851b213a2632a8d85044d3a1e264853d1b1116862d083889d0b124c24d81e482c305840ff4e839aea3a06260842a89eb047427a4e7f81b603d273ec2a305d90dc61b883750a5139ee2eb81509cf3036c08d81049c03112c70084469ceb10c40d5842a9ce7047c6b04c4d8a5e3132735c5491b1139a61a482c1068d391e2a383170cbd38d66bf8df59bea156a0c3c027030d18de31b869a9c671a8c32b84e69bbf095425f8cb69baf099c2aa83769863151c6184daf8b3e375a6d6c4590ab5358e2098d629b1b18a42ad4d358a7234d26b8c3cf1ae135ae1e783b68be3169c2f84bd997b2156a6adcd890912089265cc6530d4a15ca65bc3071b5d325e25885728cff0f3c1bb46638cc619fa635cbd90ab9313622c841c97b3198c347460d84aa0d2a300c69d02f219d4300821881c708040b440e181c60384294430d8532138418645e5830a176e26d81e2859f124c25082c8858f0b3c24c82c685870b0c15c84ac848f09b411d80ef048e09222e4c4c1085916be2e380f8887f02fc018804501aa166c2de8422886704cc04e4423826603ba177c0d7025a03ba174c2e905dd1086024804518d5106626b85848807092430e85ae872711e4198c071072901ae035839486470afc189417b81f200440bd429d853a377a186c4c31c69091e30e85c482c712c46c6415b84e6167a00dc01b1945039620483128037058c65e801b06610336072805b810a04aa00dc163197a35ac0b18cbd02b609ac00d82d305aa0b5c6d98307072a0dac02ac5850b19006e00d8b7b05aa0b445458a8d1cd60724256401b80aa006c644803d02b609ac123801f086606ac03b805b17b2033465d82750831016e00f826b007a056c0d580770126058c65e80a501a20cc41918c0902c632f40ad826b15162a34186836b00b632fc098833708410d360728528861b007c01e81ab061a01da123c163197a091c201433381aa03ba02dc163197a016c1a7836d189a035407785c90cf9091e0b18cbd048e0cdc65f424782c632f41238331997209b41c9424780aa058c65e815b04d6091c28f843f06d61a2c1ca840506950c361868394848f006c64481ab02c632f45458a8d048e32dc19884290a520c460ae8172848f006c64481ab007a01445458a8d04ea32ec1238173084606fc16a8e32848f006c6448163197a2a2c546815d0a520cbc65f4245834e061a02ec42908f5006e00d8c0900ab058c6ad8cbc8037058c65e8cbf00360cd465b401b84da09d465c8cbb06660c4421985e5197e006c64b815700b20154029805d00f607542ed834d02d603ac1228247002a16a404d401b82c632f40ad826b009e06a403b801b0c1a09b413a8cb91976110c134834f06da0b5c6268e7517b116b602d805900ba05a42f185c30b5a03b432cc00b012d17962df85e5197209b420c45bf80b6016400680110b7d1796188843302b601442f28dad196e016c72385c10cb1391e02c805d0b56178404e824702d5179602d805d0352325c65681570402) (ReplayFast.packedGroup 6 0xf944ba84c51b422372262c52d1c110986130896f0992132c4ba8cbd106d0986130883709a2009e2c389748047008c013812a84c302d42628e36837b02d41f382a31a9a09846a7415f87ce02d40f281e1028e057c0de8d450b7d179e7298c308327064c757417b8b96179c0bd4fa1876a102a334c6691a6135ce6b980f29c8f03547624db58786391a1ffcdb50a720ffa7a9c4bb1ea512461f084909daf00d476b4f7988ce375266cc10f1d892f165e28cd89b9b37846e68f6e9e9f07f47bc8de08c9f15447a7448d8c9e19543438d85091a08aa7cfc30905cd3e760af818e918b114c22888c49f3702d46a74f99898e139a7cbc22f10353e5622c87f29bc307f46f04f93835e08927c1c5551f053e4622682f31e093e3e11e82569d0314e474040af815e03427c6c31f04293e2e26484e68be317c40f64f1587da16326c9c56b1b2539c66ac82ec9b5b0494113417d871a0f5c0be43ff87fe0a72320c3e71bad173e2988f148a2314bc6d642158246399a102c28b069507ee121834a82af08c40fe85430a2239c431485ff0bf61904737816b0f26206410e85311e2a08140fd8203042a084c2af819902120e140ab85cf01f505ae05a84e11c6d055e0ab816a8a23144432088bf07a21904288854303fa39bc45b8f8b024604946d287929f17144432083d1116e150c0fe8231044e36147c486b51d0e36e46cd83bf1f160c741c68dd7118d3e2e2c589ac89ab06d426a81e29f13361435a86150ca60c5c1e38581090e0e8a3d0c8b7024a1e82320c5430a5a3c42288c5310a2105f618e8dd682d717a42f1817d1be605aa288c543046207f42888e710c5217fc2fd821d1e2a08142af821501aa042413f83530c813e160928f268917049424541ef832a07ba7c1c26707013d8626984bb1ec13c460fe82311e2235fc7c18f849f0f17cc0f6468389a21a0a7c2cf111e3d3e0e34d84891a961aa27c0c1af0ae93dfe7888f1f091215d62ba82248cc711643314f2f89ae15447974e23881a388c6984f7d809a012c09f4f7b843a37e27bcc1790c2217fc1094f7788a6150c33886291e7a082c2ae4e318d421a6c343864b1c611a76229866d1b9a1a727bac1e1035237c2783c4c91e0d3dce6aa81e297b311645ec8c4c9ee306a40c64f6f82f23cf27b6c53d1b0d351e2bd8d471861023e047812a9ed707e429e8e6f846613440d78e6e87371a1c327839a9e8f3d1c115442b897210aa127c24f0481133622884cc9a7734ec2b84f69835e08aa4e6c45913993d9e0fc8e231c55196e257865a9ecb0f7c7174f6384b20bc27b0c30909f514462b185109ebf02d46d94f5d89a236227adc4c909623c7a3f0c7e91a621f826afc56b09aa357a7acc0b5028939c63088f588a2339c428886871b0a3d663578d5a9ce312347384f57814a0772790c4d51e413d5625d803f00723d4a796c4bb06123cb27a9c30905320b224c3c4b7130d3d461f58e2e9e6b023c79a4e0184ca38027a7c4d7088d32f62a984df19793d361f58418997b0fa42c24c35807e00f42184bb5976a32f40998c349c77103c71d4f4b889a13ea7a4c4a50a513c8e1ec8f229e8f12343434f4582622e0a791c3071e453d0e027805108953d0625581ca9e57131c7954f3f8d4215c279ec4c708a614fc21c4f3b88a614fc2ae4f33881e3cca248c2a3092102b605680d09e7314fc21b4f37864a14a26c9c4e11b253cd6073812a8cc7313433184e689170e8424586869e67152c343444989ae15442244f31883211c2797c17508913cb614c82ca9bf305e46fc4f2b88a613a2794c45913e93c9e14b83a09e4b12bc22c8c4d0cc613a2791c299092139d62268167085909960288265005937fe026804b028911e673a8479085537e629f84c708a610e46fc855c9a5f10b469784309b4b0f6405a8142892313846d243af852e124432d8d850ca21a121d6cc31062e0f1c6ff86ac865b02bc174426384c60b9a195c3ad075e0cb4154802c854f0cac15383aa9e4306d425e84ac8a6f14dc22c8f149ad70c946b54def852e37ba78fce091b113c767158db70d013c5610e85430ab93b7e0878ede9ccb0f9c7324f0789623c52769c19d1da53b8e1368ee29e0709fc7834ed182163b4221fc10b087d0e4e14983928c0315343004e71890a39c21ffc3bb07fd36d629c8db49cd713247354f0184fe3c0a05ec1111e01020605e80809e37030404d4f19822e1fda211c10f084535a605b8d689e1f06740714df38a7e37ca758c5511e1d0dbe08e836e885306ac214405d83560172728c1931ca131362578c4c9cbb02dc73b4e5b817a39726f5c0c91cb535e629c8dea899b1514266467d821219f233dc5450cf519b62b3866c83e702ec0f98eb10bdd10662a8841882b305646bc4f1789c2078a78ace091cd50e7e092839e9b7736ec1154f139a8e1602788c47d090639ba787c3e908313c364928979045e21da1b7c36f020910be29c842e888306a422084769e17134c27d8f0989320bb2214c42902e53c1e0d281190b3d3c1625e84fa9e0704642ac838a8c3f00dc30f859f001209222dfc4a309560bc22d6c5bf0b593c0610080f29dff033c15f84249c0b381423845fd8bea1762047c08f011a12b2122c159048908662698299097612b20f3c1fd043217f4112406b80de01aa0f0c1e70946078277ec40f098e19da77dc4c30589))) (q (q (ReplayFast.packedGroup 6 0x246c2278175087227c433744cf925a104448d8533093a085425389f703c620b42098921099e113469886a30d4219cc3148abb0b1613e4488892b0a7e156c21c81d315a20fd45414abb8826104423842158822085448d892d0a66104c490892b08a214fc55d84710b1613e44888d3115162bd435083f51b192aee20982151242104448d845115f5085610a849d094e350a4f5c03b082e105404580dd005908564f5881b03ee1e5441e887f082221b425a85330a4a35fc34d8d4b1b5a089c10a885e93ef104c20b81a903150e661cc84fe93d7104c20b81cd031e27dc4f58413004d27ae4f58413082e07340c789f782f22aea4f5c1fd082610444f589f71a8a3e4a439c411082621cc436845110f932de013817910792df65be827f04fa2c625bece5916592a961398271165927ee20884151d35107e25a8533083e34c24fccf97113927c62c98d3093c70a4c354406f80de01b435449e1833a068455249dd834203140fa42bd857a095a4ebc413082a0db413449d18776095a2a5c54b0871270605982ec9357032c03b498b83f2080a2f0ceb31665088611085e11ca125de5518ec91505002e005842292eb037c7664961817e043c099814c928b0a3c6de449389263c22491c3171cc521d625b852d08a638cc6ee465b8a26146432d48378a5a20da3fec06500c20e5227ac4d70aa23d0a195c285051e0b9a153c2a71a9a0caa0aec03d02b90b465be8b5909ea2e020f2c1e5094a12ac24c838d076a0c94168465b809a01441c042d185a20d1c1a285390cb519fe18382c685a30e342b5811b1f420b441bc465b871a35c46b58325047e01cc1408d610cfe0d1a16ac4c3196d0b4616a82d1095917ae1f381408a9b25dc2a68f150cb515362a681230ff915362a689c107be0f942f54613864a0a8c69f45eb89ba15344e082a302d621d40d78923045e38a433686130bd619cc4a2841913e12516267817903ba10f40528f628ffb15344e087fd05460ecc28f8f648ffb15341ef89c08a9b27e43fe86530d4a15323fec977128a196c3fe812507ca3a7c4d549458ffa196c4fd8977128a19844fc494592ee196c4fd83c30ca61acc6dc8922919307dc18b8f328cb7143432d87fc8adf13442b748658a8e3e2232dc86513f20f444e08977024a196c1188922917b38e4715465b92ee05ac43a81af0cb608a2432c58913f5196e6db854d8ae214d4464450d8a1a27822a2c28304d1143643289610a1a15342b9450d8a8a12c4286454d8d36352c6f9450d8b0e2772285c56b1e920eca0b0c54d1e9d0386209855504ce13647c18529089603840b042a5854a02cc1784505881a196a27fc40d096a365c698447f8a1613fc282850d08fd1aa6209841108ed151645e886512c207e435484b513a212dc4c58e5313ba278c73785451ef2275a486c9750d351aa64f18961128a278c4b08ddf091224343548e6d9b0a1a9c2b94ddf93c615cc34d8d291bbe36222b7c56f1cee140c7364e779b1213f42b74e5393c6243426484b112c208c42a48e4d1b1138461188e6a9be737844864d5b83fa15241188d5a836b06d46f94261862e0f1c1304e09896e38aa6f9c4df03c521960b588649be302140164ddf8a9224326c9c56b1e6d185e28785070466185c3484d519aa235fa6c1c141011605126a8cdb70455353e14c8f9e9a8b36dc69846938a821a4a334c49305cd107625a8669083934fe26c82671f0604dc17849ed84b219ee228867a899b1a8c35086730c5213341058df292eb34a46d0497382ae240a1d6c297075919fe28c85130cfd25c60ab87b492df14f47b68e530a21259e71f80268cc304941e18660905320a4118883892bb1e446d087b292a30f6417445e18bc218224a2c231121924de2a48f1091bb08d4783489585460eca41bc53f0962114c71a463789623cf431b8d7e8af70f1c789857a8e6b18a4288473388a6113c4f646ab9eda0bdc69f46778342384a262c4dd05cd10b6142826887a737b40d081a30ab90ede25b850709fa354434f43ab8b6a39da0afc3c50a8e361a013c97302be2574013894507560e144b843ab92e6057c4ae83ab12ea009c4a28547078a0edc1fb82f307a61a6c26243d392e6057c4ae83ab12ea009c4a28547078a192c6948579090e134433c8837092225421dbc6770cb90eae4b983b709620eaa1dbc8dd12e214b401389450a82057c4ae83851afe1a84314855f043a22521d5c58712dd057e0af858912e9079618f83b50755057e0f2893702be254418f83d3076d057e0138945078e0c5c0af89670a6609862a3865e83cb07941e8895083cb057c4b38533004e25140c0c3c70d55057e013894502be0ed44a88317078e38444b8415f804e25141e88951078e377c49b8d8312e1009e13083e712e6009c4b783e503ca25d44ae897111ba1524258852d02be24dc14e8d7f12a21a6c1e18d291b0d057e29684b111ba0bdc69586a31e0e195c11a84e7106e113422c80b503c23a144b38d550a7210b2013c02711ba152426983e704c21ccc39a8d450d5a36842bc8837016a057c7ba8df103c23c2c0c0830b037a25741e189509a8b25cc2c984c59c4a22520ddc1bb1b2507964b78973096225cc262883703ca19de296897083cb0f944ba856304c235fc34d864b07a2254405a84e11e46369449b8123052e0e842858677035a0792262c97312e2) (ReplayFast.packedGroup 6 0x1c9a4cec15b1d4d0e2e08b80c71d4636a43228ead07150bfe0528005057a0bfc1d5c0c716390bfe00282ff057a0eac599492194ea04b451e43ab963a127424a84fb0755036e02680da85ff104420a8005051a095c15580a5057a3a8c2098b27022e2484345834f163a09ec17f8dc1071124865898b2704e201240528117000a0a3415e8ea31d422acc01a86a903223a4a48ac5fd03d921ce06280bf141120f65528b1104fe2c5a3d4c049008e2afa393c0350062281a2e1c0c71d9513fe5968ecf162d0eae75685e10a99064e3d481570f7503f6208841301f9029600284ff000a029450c83ab0e4e0a343548a871506068454a80c914520444019841508220a3412b804b007e129424a8417035206ac5408a7d1d1a011c0c98a99066a0b2c041802d01a603c42e085c31b523b4c6b3820f13ae29120c9c04715060324514803304f6064a393ca9d15462a1c27f83351532156424e849512ee13ec2a646c7858235622a2c5450a191af614089d08cc712bc33146978d8e1b6c0ab86c08c730a2431c82568cdf04247234639855635a221cc5250822105428b825705160d1a048c9fb007e127425285250a4e104c028868b01220bb419f837301d10af6208841505120af220ec5330839029621c80a5000a127425284ff05d916de2088415010a0b0470f8eec812f013406f80968873001421c84ff93f62a7221cc0a5000a1274252841305d60f9c34543ab867e2a721cbc49d05d9004614289d6800b2c1454780050022101c57f4011800a0fb41fe8011160d0df628e8525009a01441be40ed809638b2002c0ed07c200120f9c1d903e50d5608f828f072900165478b0509fe2bc41aa80051466104420983bd06720afc5818a0d006202fc2c3847116161fbc0978a6b099e287c56f8acd0086076478183aa86ab0d545818aff08720e5c286443989fe104420984390b0e11c221ccb0b06aa10e22a2c41108263aaa27fc58d160a00145198339077a2c0c1848aff072e13fc56f40db81b6364227fc00514662c1419c8b03077a0c2457f827b0556138c56680c903420c1434b863888732c0c2ac8ade87933564175439787ea2a3a1aac00514660ce458240fd89f211c2076cb05000a28cc19c80ed160e2c0c1f88a8e81db2c1c07680fd16060d540028a330a3a1494293851708720e5c2858eff141a133c1e48a1e899f012c4f54355869e0d540eb8afc87932c1c77485b7079110e607e85250a3a2c1c0768439000a28cc08d837a88732c0c20881d715fa0d544ce89a1077a0afc1578167083d0abe25384950395075e20984150a8903f60028339146503b60768aff160e001451983ef01f903b60768a8e839f036c01d804d1b221274252808305d903b60028a3301da045c07e40ed95fe031c0028a3302a2175c32180ed01fb0ce458140ed95fe2c1c0028a3304f60e2426780ed01b62942076cb07000a28cc01d849d094a133c528804d13823642008c0c7000a28cc19c8b03022e09ec0a885d70c860014519811b14a2133c1c4400595be04440768005159a03f45068039039e2a3c75b80c5010a2c1477f8aff00222c1c1f98af102a23a3c2eb8d910c0e037c10f820d14a1004607680051d6e03f45068a8f160a3bfc56680c515be073c088813914a2035400880f081fb03b40028133151d03b641e8ade800b1c9c57f8adf0222001452880d501fa28340e780ed0cde00420e7cadf0402070c55540fd800a294406a80450e4e2bfc56f81110066280c24e8411092a030c00880ed04022aac6ba8ea1159a2af45858ec109f6083c2728689122a37b449282af03ae073c27f401181aa011457f8adf022200cc20984150b7617042e38da904d63b041378afd04d20d3c07e820f13ee2af2002c72715fe2b7c088803308721af42e0866f000a287c021859b0bba0044555820102d203b204bc417082a00e46f840118e4e2bfc3378439000a287c566804315be044401984111aea3a8455e8e9d161500163938aff0cde10e40268adf022200cc2088acd000a2aac01e897514d635d47508abd1616070c21d8a0d0b4e025a002c6bd0b821c9c57f866f08722b7c0888033040203b400280111b891af63938aff0cde00cc3938aff08722b7c0888da9008e2af456f84111aea2aac10086bc887309ac13d826f08722c0a393ca8f0e4e0314566472795be0444393814c907b0684566472795be175c2ec85f5017a2aac56f8acd0342044401984111d4235d45858abd003e07b457e81d505ae287a05ec5d50b7a02f204bc0c1012d1c8e2de82ee8cdf032456644cf869e104c20a835706be2c0c2168afc8877011c0cc859a815702ac0bd85b48873275c57e43d38172031450e439988a2113c2a64215825a36aa0edc3d3042a104c20b816b031e0e6441e8cb7157208340ed8a48873308541e9816b045e10e44fc887f08220e6469886a10c52173c43e443982d621ca1ccc96d045e21b20edcab714020f4c10a851d0a4a149c2088517045e07440ed81d9130225b450d8137027a29942858ac3073225621e9c4cf0826248439187270822246c20b892d0a6610e449584510a7e2bbc56e866f02ea063c0e68d3115461a8c3508115018a19cc31483d3087609c42ad4439925a104c49084111236113c33784390a7e24aa337c4cf15ba085424e84a703c62b140e9882c8873104c49084c70822)) (q (ReplayFast.packedGroup 6 0xcd414685c1163a2b5c52d83f3008a2cbc1b38b1304de0a246d4428d81e6029404c810f0066001400f833508222c7456b8a5b07e6011406a8b2f01e20d9c589826f051236a42e68ec715d208041078ab31aea2b02144c411082e06440cd8173156509ae07980a50132043c0198005003e0cd419d8411082e17542ec81531d2e01ec15e8097163a296c1f98045165e0d9c589826f1b5206440b98ab303362b5a0a9c005003e026405285bd05de0cd419d84390556002c19981530316025c52d418b800a007c19a8a7482a7001400f8335142503ce079818b000a007c19a833b08720c24183854481e70294002801f06760cd40c582bd1d2e21cc04c810f04d6054c0528005003e0cec19a8e9710e602640878439055616f400580f3141608047508a0684d70294002801f06760cd40c582bd1d2e21cc04c810f08720aac50b81530017169c2de800a831709ac146818b01220a220c5c27d03150a26165828901323b7c05242cb84d60a2424a8005003e0cd419d8439094a0b2c0528099021e00cc155807b163a025c13e8ad70bc2296c0d18305008a36fa146c005003e0cd4599426b8822104c2388005003e0a2c208841309c611dc031807104d50a2605280c7018a2b42135c005003e0cd419d8439055609ac31a82fd163909ae002801f094a0a2c24e826b05ce10041f3839484d71254002801f066a0cec21c84a505960a2c01f849d08261a2c1b389d7069e0bb40418d9101a6296c2e58ea90149062e002818b003d095e1378da883170cd458e40db857a007c19a83ab01490266002801f06760cd451e407b800a007c19a833b1242029200fc00500f6007c1468411082a095c1608093894e125435481ab0395002e005809880fb127425283c880bf04b4144401f800a01ec4fd8b7d014a104420a8f1900fa007c02f8b2d164a285c75d80c7067e0b04521825700660a0458b80490b42166c27f85bd012e0bbc53d405f800a01ec03e801f014a3c644fd8b7d0822105419f805f15ce2b8c5058a3107ea031c160803304ae0a0457080490b42166c1ac85bd149e0bbc04b8a6880bf001403d89fb067e036c03e801f014a3c645be805f0086062c04983f5141e1b1c510405f80f6001419f89fb014a09ac58c8a3b1422031c2db805f0b361c8c537426b80f6001419f89fb014a156413583f51d72283c16085b71ab23ad453785c30513035c762426b80f6001419f89fb014a017c28680c70b860eec6ac8a0e81b712742088495082600cc51d855909f6036a0c5c00500f601f400f84110826010c04985590a1a1dbc3bb858b0731024e50886c71445017e03d80a5000a166c02f85bd0c923c0451d8a1105de16dc539407d80fa02460d181a5158d01f60c88413082e2bbc0cb818b1589007e03e80a5017e001403d89fb16fa007c048833f1dbe290a048c0a5000a04cc19f8a42803f01ec0528005003e0244099833f14610246002807b13f6007c03e80a5017e00c478c8b7d01223bd4570401f80fa029478c800500f627ec5be801f01260cfc51d4093814a02fc0188005082210542ac850d0d7a0cfc6e180491469007e03e80a5017e00c478c800500f627ec5be81330122007c2ac86d91b5d007e00f8b108123104420a828104ae0eec3f3407d814a3c64002807b13f62df42098b211d7601f475c809115ce069400f8b110d160dcc21f8a58803f06940528133017e00c4024801f0b3616a42de865908450246052800500f627ec75d807d1d7204cc59080bf00623c645be803f07ea2b8c0d2809101262c34024859b0b7a1274252833314aa01344ba82ea8127029400284130d160dcc21f8a5481230294099800500f627ec59080bf012629bc1358b0d05c20242135c0d71de501f6002833f00f70bfc509826b00fa0294144814b0a4a145c1a38031025e2c9c5998ae914ea133c512804300f63c0c2da8ee6851301f42928517068e02941c58031017e04bc5938a75022e133c5128ae9008609ac599827f0ab206946e1426b814a01f42928517000a09ac1448347025e29d42678a2500f62ba405f8411082a095c15589f71d422b5c56089e103aa17c478d438b85fe284a06dc77507321db203ec26b01fa029403e811708221054002826b0512095c15582ff0826105c439843b0316064450980db0fea1a2c41e8ea70d11036e05282ff04d6104420a80050512095c03e85170876284c2098d550e4e105c0c58191031e21cc08b82ab0a4a0d1c01f80db00f202c404c8645071510ee17f8a131652029417f887300fa045c2088415000a09ac14482570556149428b8347082610ec3fa868b107a1ea4344443b814a02fc0188117000a00fc06d80790132169c5998ac104fe10ea1c5c38b1bb1191620884150512095c20980430d961b44513844f06121b521c5c27f0716289a31cc1a303422bba1c5c411082a18e4002407d84d6001414485250a2e0d1c208841504ae0aac17f8a11014a02fc03e85a70baa3c646b680a480fb026469a807d1446133c539426b964e029458e80c7000a104420a849505fe12941658257050209ac751811707160e2432289c114262c4c0188049133a36a24e0c0050822105424a84a50596095c1468b328717029458e80050822105424a82ff094a0b2c12b8281051a09ac03a807308722ccc1c5899d834a2ba21c5c34f133a104420b838b02e6) (q (ReplayFast.packedGroup 6 0x367419381030701084e0198031168503fe31485ff0a8608742e78213089a3cba014c197041e088c30580fe804b0094014812a858f130c0dc809f03950af630a8d850ca61a9c1d084810ae50ab61068ec6851b00dc15882751bf9058e296816283d337846db8d2a82fb14b42a6406797c2075464f402f805e05ac03386fd0e7206bc3c181e903f205f43be84b10dc238ac34d8d4b0456048c0928d370eb90a2614c803e850f12c412dc22f1e3907a601780670e11074618b83a082fb07440be802f03d205ac12d87710de21cc47aa8de10e7e36143538e0883d3161c39241d1805e05ac0e885870df907460be802f0b0e1e0c39c84b51af63c720bec02f0b0e1c22076c133025a2d9a052c565075d026660f8b970266328a01fc4c3059100f61008ba4807707e4737402f805e1e0401787370a7a00ec0178e6f03f21c1a01dc16b005e1bea01cc233069500be01782ff09c60dfa017c03b007200fc0528345050e00ec01f80a5068a0e0c0178099058e0b2c0be82ff099200f43a4852d057a25bc226842f0e7d029604c82c7059600bc17f84c907761cf439d80a50a8e369a04cc02f0a7202641dd83370e920a3439f409987a214e429582ff007600fc1a28099070603b46c0417d807200fc33f80a481db0bfc350869b0c5234a40be853d0a2203b47b6417d85fe13243a98c310eb500be17f802f02fa14ac6c0417d805e0bfc26482c702fa0eb46c0852d0eb505f61658ddd0a5a1d4a017c2ff0d3634a4017852b09fa0b2c1638d8b03a208cc0f4872e805f00bc29c84c1186900be017817c83d30bfc6d084c905c1074617f84c902d61bb41d686ee82fb1a6c69486a30cae19ac17f84b10992158c0b586e70e021c1422c8c4d1d0e13a427382ad03a21412017c3ed06b214e40be83d10d4218a4351865705fe12c426484e302d600bc377875b0d6e0dcc144853d069e13a4273855b0aba07a40f582f5023216820bec3590a7205f434d8d290d4218a417f816b1b421bc429b86f882fb0bfc26483ad06b214e428c85130d4619cc387838d02fa0f541bb82590e3e1c5433d871886b31a6c69482ff099205ac165835886e71a6c69482ff099205ac1b94359858e0d641b9c6ef0e9a368417043598d3634a417f84c902d60eb43768da10e1d0bfe17f87030a6a0d646ee869b1a5205ac37a8da10e350bfe17f838b09a20dcc1ac84b71e3e14f42a4871e85ff14cc29a82fe87170dcc1ac816b0dce14d425e84b7007200f437481cb03f206b42ba4373897a0d6425b816b007200f41b982330dce07e4715869b0396192c6a581ad0d721a141158f8d0ddd0dce0b586e9046a1c2a1acc16b06b23d5437586ff06e608cc395437384b61cfc25a816b0dd63c743954359807a1d1438184bf0ed212d41b983590a7a15321b9c16b0dea08d438d43598a6a05ac37a84d11e3d0d2e0d7856e85ff096c38042fd9b0e0bae2f68d80820b04140a242e3808a19ba170c5470af230c41e2871107a21c4a165c03b007e0c741c68348858f00ec01f831f076a0d2a15ec53d007600fc1a2809906960e0c39d831f0ab6179c39e428d8a5e00ec01f8345076a1cf43a58923096a35fc39d86a3063a19cc1a4817d07aa144c3a189ed06ed080e10e81f704050a2e1ed86131a7103ee12c817501f50a263ac84590ea90a1e20482c684b700f401f853900d312e421840678b123d44033803b007e01a4289825a850730345c0826b826231fa12dc51f0aa60e541a441df896e37ba0eec5130a3e0d2a0ebc19f04f210fa0e3ce890739062e6078f451901054e08a8c2c81f702d42df8f1681db1d3c1e38754814b1cec1e3873c813300ec01f838d0689025e0768b63012e011c62f8421098612f4260815318ea029414180fb18de02643a340a5812e1304261804317a610847c78c69014a10840238c5f012e12f4260815318ea130c0768b6301320ac43a340ed812e010c5e9804718be108416b8c6f0986071c25e84c118ae054c63a809901da1daa0a9c1a9050e110c23a40fb85060a0463782b118d103ce48a815081db106c63480db85023e3a052c2d718dd02662728c60812f10840238c5f0132110c63a8a6100862f4c04b8267088a297c16e81ad05c60b5c6378c6109f6139437b87510e3a153c0528e2f0efd02960218047046a13440ee86b10b010266210804718be025c530804317a6297c7ce82dc812f010c5e9804718be10845308a5f03be0b7204ac10b0b5d01ee2e787a480af13ec02a4021803e01ec02b8021003e3bfc54e402180ae008402c813e8043020400f805700423b0c54e4081803e01ee54a80c91505016601c8417082a03b202bc07b0182016404087f503ae2b3c52580c115aa0d64002823b016e287404184cf00ae299a041c0050486149428b83488103020403d405980f60164040c0c3003e2a5202cc00500f6030405b8a1d05ae2b3c11d8a4b00b20b6456c835f04b63b6c31680950b7a2b5c1998339145901ee00f8a0480af036402b80590c4a03ea00fc0c5018e0f4c4398ad101063b0c56b4005800a029400f80db10e5007e0528099021e001400f8335067609ac03d8e97029901ee002801f0132029415e80f3012e062c17785c100f6054c2d983350516275c5898049023a01340878033007e2c7413780811b5228940c889aa81e7001415e80f3014a02640878033003e) (ReplayFast.packedGroup 6 0x9e4125466b8092011c62d4665808e010c5e8461d87e60fd468841538226054a232cc05192632ac0cc866488bb187428641098222043c0848c4a88af119422e845713cd17b668782791a11030e5ae8ba117320d7c2f640b9817202fc0638b9a81732ddc0618ca4816f02e45eb80b716ed19966528cab189209f41714661822a042c5f7462f86be3b6a313c04b019601da310ce5b1bd62faa30ec453139902e605f80b916750d766558c2706ba2e8a276c293072913ae276847d09d5181669885331cbd171e05d8bda8503014414080768b7703145fb8c19187630fc085819b068916b65c380c10b5916de05d80c1166d16b66488c55170e066c2d682e28afb09cc171436184fe09cc61e435d821e35cc4b042ef83a607645e442479cba2f8210dcc1305c6315206bc1af1aa1017e10d805f152e2a7c302856b07da0ce451580d7148e0cd45488275077a0aac33e85cd0c5e15a42c684e306020324542421b80be035c52383ed0ad62a8454b8a9f077a12a424b8605066a0b242b48515069e0f141e0835d06c216cc4e581c3086226f42db837281af017c54b860507da12a424f866b05cd017e2b5856907da15f4087805f07e20fcc3328b1b077a0cd41558b01043629c409680d705de091c2dd8b0f0b8e17142f68a5706da1f4c1e187da8b8b0f141e087de8437017c1f9866507e22c6c2b583ed066a0ef42548497059215f4042812b01be295c572866115ee087c10081c31561017e2be810f0ad612a424b83ed1646031c1fa8b2b16620ef419a82ab16120b2413a805f162a0d1411d82490c4218742e385c505de29e4042812b01a6037c0788a611d8e086c576405f8cd619ba004c10f05de017c2e080090c4e0922337cb2304ea0aac063810f006615a404b8aed0b1a138c33b8ada8afb15f45918a4107ea2cac19c8b308afb0fc41f9866516360ce451c457b8afa15ea335c28506da199e08e83948ccb0fcc58f466183422b4a32fc2310466207a302caa107de2a6a301c04700862f522eec049008e32620cbc1971a0a066c6734197833a0684670416982d2065c0d1819519ed065e0b48ced0332341a0b4c197034a068467740f9833a083476886030c0a171c2ee816901f1182e44888b10466202a10fc109041a0ab4305821e81570754055422196ea2d0c5ac8b7916e6042410781970402088232cc157100119260ab854c8c8b0934016463782f20dfa31ac6a11b0118c608081208c5b114c1a846258822130425646179a9634a46ad46138ae214b428645f1863a0e3c1a4402f809600ba089c113022e046460345ed81aa3aa22f3c5611ecd17865fe8c7b02662daa2e1c7a70fa208c43dc45bf845e1eda2dbc1f903fa22322dac849078e2152190c1af064107de0fc81f68b6725341e089588b5f04c40978c088b372d545d68201171907de0fb88d88b03013c0d480768aff0f0c1ce86ad1b6115f62be83c3078a22922bec8b3078e229a2bdc8c111720f04458456f846a1e1a2b6c7df0f7a08c43d54565816a3a122aec55d12ca244411788688abb1574419823511b1157611982311041107e0928d46873f06746bb403d826600f45c44019995a32241008c08802f005c00c812a873b183c6ca8125073e0e74247841e8aa7134c73e4537835e08cc114452b8a520d0c121800486a3150433886291c7610dc1a8855a8a0f08742a1855e8a0b01cc70e44b389660bdc7cc44fd896e32e46f2446788ce10aa102c205068d13a60db8ef8890b08340a88dcf075d0e6e24384850735100e77582b1080512be25783c31c190f2627e8507079113861e184af0afa15fc3298e408157065405543db854634f41ed8eff1ce113361198e4a845b07f4092822c895f0f0c3598e450d4a15f42bf866709fa11f46bf89288907046476a4481824a34ea23ac30f1d490c866f281251b7509061908240858300c401a80370066305c5a282c118290ace1598778883f143c11542b3806200dc20f8741096e11d4159875688eb12043b98037000a15ac15184830d36352c790802708ea1bca241c41f1c861d0220fc4830eae12043b98309053200d401b83b91bce107a241c4810ee6009c2c585870ebe1dec3ba83c30a7a14b469686610d9d107e20f87668903138c0138773096239b423a816b0de50ace14b85730c620aca23acde10e2d00be0178944854f00bc15341bd805e06f2239c02f1c01112e0178d4c84cb00bc1324445805e3a42221c02f1cc910ee0178e54865300bc1944439805e367214fc02f053d0c860178320885f00bc6c84423805e11ca016c02f005901de0178076884313441d543d3905208d411988e083f714940fd8004879f12d42978d31099a15b21e4cd7d0739039603580e4875f043407c42578092095a005c0bf0015025606c809483cb0f3c0f243ab8a8e15ea1b9c53306e506161f38184871714d44c5438189a2185a1bfc52d0c6d05861178160812f011404b437783363b5a1b9c5611c450d662b28e30869714bc5ec4345806e3b8a193c3c30cbd095e0638256844b164c30781f91c56120c11242ff921a3772172cf6d0cca3132170c117022a157a16fc2e505be12b20bdc0c503a605ec7c341c5838a06fc16e417b83a606540bd42158066031410a40bd822204cc05e8d6c859712bc258891884470444100821e830b00bc270855504ce112c7cd82a5030a))))) (q (q (q (ReplayFast.packedGroup 6 0x19c40d18cdf033e341a004cb6f180204bc5a940038016101400c806b09c60cdc19c832f00063afc19a81c30382072470c83031c7a0024042842505560ae41dc80cd0256355c06f82f50212003c24e851d06460ccc2c2836700fd003e2b480e70b0612b2004c00b080a138c00c8335066e000c0e18e191c7a07240e08339065e3afc04d82ab05720274209849d0a3a0014191833305ea161400f8367001e043c004834514d902762b484dd0959026e0058405000601ac19783bd01460aa41ef83b280ff008475380051b520d14007860915e62ab45708a53007b080476840038016101400184d708260cd419b856909c6106401e8403098210c40df86cf074a358c1de406181da2fe201fcb6902662fea01ec419066a193c16982db007e1544030401980ea0cc2007c005146a28c408a834480070fac26e85850a3a002c19b84e307d6000c19a840507263a0417a829d1bc6130c15583390ad20e0c00c82f3051e0ad41ca830d0d9e12b40388107023a06b40c4814102460094047826901a60274007803d0b7603c42e085ab08662efc5dd8b650c5e2f1a01ec6850cfe1adc45a88ad1132222418b82bd1bc1003e00785bb007a04cc22b8960807b2efc5dd8b650c5e166a007c66108b615f4342845d08aa052c25885730b3e36a434d86a50b5217cc2e685950ba20fdc00780bd0079003e2ce85e90b3e16a409a809b001e01fc6fe8efd02fd02f621980c303da074c5ca8b930c5e2d6a04ec09d199e332462a862f19b90276342845d09620fec2b94097825a04bc5ab40198016000c19a828880070fac001849d0a3a1612001c00b066e138c202832f07d60ef419a83931d020bd406480b90672116c2b484dd054639f419583b3098a1b3c09b839504d2042403882391aba0064001820b017a19f44898453122d000e22d8003012e02745ab8c3b17ee0114146409d88ba13941f98c24812f02740998bb916ca2e3c5d780d501f1000e00182fb012d035609980eb178e2d945d783f3090902762be845d09ca04cc1f98ba0803304242e38d650032082c6528c8b0a5232bc1bb8c9a8033042420d8665008a03546d485c10b9a03c4156801880c33d941de4029898211e2005c58909ba0fac0058061023e0d541ca8285065600a4174406180160fac2718f510a26147c2a881dd040a3a6434582a1098a00a614c8d5880170fac005811f02b635840a0400b87d613742b484e3070607ec01482ab0532130c186832b059a12b41ca8255049a06e40db807100c2041c08e847b005a061c224868b048613742b486cf1c5e14ec072857d0b5a0d74062814d0baa169c005809d16ad03962248bc5176e03940b7834b042219bc077416f81de19bc1658211125219f430240ef96c204cc5fa40e5976e112465480e5069608443358c5281cb2edc01a86610442030407286d9199e31541af88f281cb11546598c0f191e314c337839e8053138c07283eb0aee0e0c7a885130a42147c29d855103ba08141c9868b072a13140388061020e047424c8295095608fc697816f1aaa10e405c84df02d2034c07481230052086c0a685d50b7a03bc171850d0f9a1fa43df878b03d21eb2014c16901722f143708029074219dc1f9846318822f0421f8c6c874305442e985d90b4a0f2c1e683170742194432a86731b0a1b9c01389090cda2182373c4c708a620dc21b8d250eca095a014c50d07e634646918c6d1a020d7c01446e199b632a42728cd28da31164229898e8afb138c36841098afa042236cccc10cd63152368ce7f0fe11b3e0df8e1a8d9704c45bf44df8832137c7b942e385c63102363c0851dc11af60998b408807100c79845c98a72172235cc4991e811ade27188c508b2230a120c241005914a62948c0a8d6304447624689896238cc77b46858e663ca44f4467f9022116440b4529995e080464540498092011c0218be488b700cc01b803116990c4677783110a51032620480e4817302e4064426f84de09d4633410982122fb40868c0688af002c2ea4403852611ec702807108b50bd6271847108ad053e0c8818d02d1000e06384e308e2053c2ea85d70b4e000c22a827505ea02745dd40038b3e011c022800316b6100c62c44578346115c6838671834619c2199c4e3082611c44bb41d7808e011462340b9818a02e2064c0b9019203045bf40bd83ae310c5e180bd19d5025e06383f3012e36aa005c5bd00160ccc5b2435d86ba341c6718201184d00d6019803500622d122d6cc91196a32ac60982010b5919f62278459123919de33b8d2485c70fcc17d8c4505c631ca33bc3f31a4d03fe07f86108b7716ec613445b850a30e222ac45b08c611544f341fb8a2e07ea105c20b1a2a31941078cf8842324644898837122d082e1088c6304163172108c20d042233ca337c20d042233d2335c20d04223252332cc4909ca31520bfcc2917e230740bf8c1485db011433242a189ba0bb417482a104d11986022866a8c43031431045c78cde302a232c5c70c41086e10d84648afb043c330421b8436332c6278c0b0afa335210dc4e50435171e06485c68347068c0cd81a10cf633a22f6c6770bd919c633d86708437086c1378cce8a53105c294467b9d0605a233bc27504fa342a338c19d034a338a337cc0509ca304a20dcca109ca32d20ebcc631856346c68b8ce503ae2e9a125c0350836) (ReplayFast.packedGroup 6 0x35fc35186a10d3619cc6a5841913aa103c4ef895f0a5a15842a087610ec6048c06b88bb1ce607e45e2868704560cd418c831b091206bc0d981b11d0200544e785f31a2607bc2a540d7881e22ec0fc868704560d6c24481af087a218c0ba81b4810b02141d340bb827e0b640a0409b9bea3922042c0d70b1a12f4042812f0382026c1d880bb03f6037c10c845514ed037e042858d097a035c097809b076214341c180de825f002474a8355023e046c276813f02820f6c09782de8137356409f811d09a6026a06bc3350b1a0214286838301ae0ec47a981c3097e037c4d189e512ca23044dd89d30a8207e418b837281bf30dc29e845d01be268445f89b91ba614c40fc8317024a0e6c6a340df8a7a14b41dc40d7810a34dc1de40bb86aa0cec08f80bb0589026e1668394810b035c091858d0a1a39cc0fd81f11e5a1b1c0428205134627944b288c113a6150429681f9081a12d46a885e7035e0c5c4348d5f137502160f880d71ce607ec091858d0ffa143404286c7040a026c09580df08ba14f41e982ad0a7a14b421886130af21a6c244847d090e192c6a8850f03f20e8c45941f19ce6163406b812309c601ac2868383084a03245db829513ca25944c688c10a5a392405f84b703f21a846a88629035e141c11b81f10bea186a14ac1230a1a14f4215845d052a0f32215c0d71ce607ec2c687fd01350ee672486a10c5237dc7b042959a8200ec2bd40d78246143406b83b9186e0a544d189e512ca26ec46085410a5a392418b81f90d420af47a3429581ae0ee4011858d097a0cd419b8019085605cc0e18eef0822119c27c8557052910ae28680d70772117409182c70256037c215445d9286258c491894e8857143429e83b907a635041e6c16b07990f4e1df857b1eb200ec1e940d7866a0cdc091858d0ffa14341de856b088a0ea4790806908ba27944b288c110d214b41e581f901ad01a6215806909de1b3a22ec7fd077a11141d4858d0ad63c84091850d08ba258c49988330a5a0bfc46c445d88ba22fc40783cb0071117629e853103f200ec43383cb1aa206b4197429b84660a6c34044318d5a16642c98d3113690dde2668d3306ed0a7e6c286a7192d04b62f085af16f604b45a5420f8a4a14742184131980e2de40988c7883ab3d746998536820f0a7c4f240a383aa04cc1074089853a10940518089020d10c629384450a1502ee2768430801f02ec00744578962393222ac9bb024a259221fccb3181e080464744398a2e149c292852a82df036c0b78280886711bc23680768863126425084fa8837011c0218be8873f074c0ca85f684e309c41cf4403857e017c16143fb896226221edc49b094613ea1d7c20d075d0f4e2da8868829b02140a643cd9092219c4918854879712d44c343b3926626340ab88e6874f0bbc28643a58a6a0e860fc8d50873f09fc667439783b2074c5f341939246064a04ac0c701290dde119869086bf064c3ec435d819e1092181c7c70606200a199c86d104620d40ab886a866325f443d868312510c8e2a3854911dd026e2b582a307c2026c191432f8ad61932156c2ad12c503c627880f0865721ec119897c864712f46cf424b800a092c1a28aac859f21fc6e5898081570b1c055417f82fe153214ac295059e3cd2097ca77153e04bc50a431f984a04cc5d040ef81de314a0bfc7c30cb21ec204fc09f015503360668bde818b2774062817e861b274c4ad8157120d0c0e4b8880685f72594460891113b60ad443442ad855a279217ac96312ca009c46c83cf12b50bc61788c11170a04c464142ef8fd61eb40ab87be841f083c0e981d91671083e1078b3c83ab0bbc60d81d517950bc61788c03025e2d52178c133025a2dc2174c90f043a22fa078c4f7095900760ff801d01e10b8e35c81cb0372090216dc963083a256a166c293051e13ea060c4d305e102fe05f8ca901822e0a05fc0c5017e2e7a164c00504f209b458b42b5843a0582156c157121d0aa625284451b1d0a9e4a988591bc223fa150c4b700710a7e4b188670d06243a14dcd3309990a5624b84a905910976315825c81b30364754428d853213120dec1bd1a71054e08781528513134c23a422387b634e20cec19d0445093e14d824e850b134c6a740e187ce0382126c4c710e908fe2aa847282e328fc0b88a9e805b05146ff80df005908e606280c71a19088624f84a905e107b62dc81ec84370f94271858c842312941cb400b8cf6002a107c1d5172104d628e851b026906260c486b90cd1081629c860c83bb1b7c35f81570d8500f65588a5715ca2bdc01e8a3883470f4c0d1897f045e24aa0d1c3d310f9067e5158a4715122a340758a7e83171a5c372415b8da2056a0c4c6b90396128c1734187823605020bfc5fd02a105c60968a7682df05c42e4415b932626420a6c0dd0255041e18f83b2816f041c05b403f807e04bc0968b4881ab05345ff80d518f905360a680d5025e2d3a0a6c6cb181503960728cba826b130c0e084ac80c3018463b4107818a16da078c1b7039503b6310846481d7080410f40e7851e0c4a004c009031503965d981331865003e086800e81930324654406180c203b40978b4681ab04b40998b6c819b1af45e740c9973e04cc61140c3892a129416240bd892a129416640ab853e1914120409d874e0ef204dc1b7054d003e10780aa8017)) (q (ReplayFast.packedGroup 6 0x5ac05d89b3116226144a68853040e12dc0fc81af1aa2048c0928d37133502ee01c816b0456041405d88b909fa228a05dc039031a04141f683bd09a6389429a86a10d361a943148d4b0b2a0af41c28693089a3c1417983f7077e16cc0fc8f69024602ec0b28142857b2654167897e845705ac0ed832f1a6e048c115889d058a2342115c1ad05fe0e1429882bd03f208ac3088d850c521a9c283857112590af6298893f130234ac350862905790bfe4ca89ff027e25fc25b83a085d30fb42bd88a51122202c3058125070212ba16fc941108e3dac4cc429b8a8e0a6c01d841f10b50a6e14d895484d309a44a541df9132077c40b406b80d625f2167c1f913920c8443e4105930227fc08289ca858b233c451881b03d2223215ec50711c90ab678a8038852b151c0b083ad083e24f20b0c16112ad09a641782ff11a904c60988e9e831b21fc42f84fd108905966ac811b001103060258051018101d622784b2805706dc01586cf02ca063403a806d04d20c4c1734261985e32cc0998baa81ff215c40f8859101a03fc42d4235938e240c4df822d8a623dea114c81d109a212c7bb884e840f14b429a88ac827f233c29a89fe807300542c4816b007204fc00a8981107613444a583d912fa0f444ab83c7062e162c61889790d5a365434f893d060e368c1dd896b08160e0c4b7413f802a162400a8039027d07c66e482ce82fb112c211413f82d605f418383bb05323bec12183d9060e0eec6d183d10816162c1c1813f024a081c0f88204840f26cc4ff89ef13fa15041a541f186621a0c73089250696246209fc13f138d05f61e8817d040a21fa0bec17d035e04fc0f889b3125a0b3c103822c83e3055c0f8413f92e6272a082c1251366265c4688541062e04fc0824217824a08cc268853d00760eac45742078c2a194c0928865020a265a0f8c8f5125a20ac48180d78466035a0bec9b113fe21ec4e3832b01af04942104039802a162401c40a58a5a156a01cc207002a00e4052897b124e26bc1e889c5024a0c5c15e8de102d621e2052c039002a029400a894d11ca153c1ec80d7060e368c1dd896d081634c41c1897f0e6a1a8206bc01507a225641ec8c970d36253418b893f0c963c9c091897f11ca050c0a08d591cf2227410e803e814b035c47b80a502d6214a052c3d11336049425881af099608bc6a4847f0a66029411440d782d60f440be81f101ae068a0f8c3d101ae272443e81af042d05f61e883d9105a24140d7831702fa0f444828125105a325c15e86a10d363da4314864b0a123c9c47583071b460eec48d840b070614440d1417d87a2085c4824039802a00e40be83d1052905f60be864911e107be11981f082fb0f440be893704c223fa01cc015007207bc46a89490a5a3c1c11a816b105d07be156816b03dd0ab61e884c90a6614b44b489551b460a6e1d6893a83df0f4413088d711ba20c201cc1ef096200e464b869b0c2e05ac40e41ef87a213242a3841f053614b4480823103dd0a6e264841f0a8e3d6c0b5865e852b15344a3892312a503ee26384531e7a03ec21b425b8d3607e40928d4b1ed108a64d28da31309085e18b8125057a08a2103c58b00290816415815710f507c6118882683df115c6c540d78a5a39240fe854f0d36035c6a58de110bd058645b803b10b9035e34d864b0d42158418b848a80d7233414d887a802b005403587d50f7e035c3f48f4d0fc6131c3d681fd0ace1434296845306a218d2035c0150b0e01aa097cf3b040e0d4207fc4530b9d02162c7861880d7021400a816b0a1a03fc097806a81ff258c45f8867121e0ba40b08dd1045e03fc6f0412f8a5a12c46c086a10d3617fc314864b1a9604bc4a18893106623644a78541062e07dc10e85cf1bf2141c1ac844d004e0d5c2248175042d04be09781f1024a07bc6a88849091e07420f8c8551bc223e20f7c1af1bc2354409288f882c3258c43389d902c2243a042c0150a1a0f8c04283e3083207bc23e81f112be277c45d886304b6242a0f8c4cb098e21820f7c3e3053a07bc44988bf1142203c0f4888283df0f8c20c829d0a6207dc0f888331092218c43388610ace3bdc22981ee83e307c44af89df12160fec12d41f183ee14c40f888d91ef6009a0f8c1f113b2373448741f18ace14c477b83fb04b61a84477862d1211077e11981d4802b00541d341678a6a077a09fc1f90a6204c62b3848c820b0c5c7c240df8a3a10e200ac16b002a20cc4b289430a8e258c449855d1c9e3d7200ac0df020a24444d1858d002a143409f813113a614e430986a10bf618a4460821d0b9e0e2c2268167069904c6296854f03fa159c2068d310d4217fc31486871182153c10e850706a604c410b413f8a5a24440fe88690aba06bc0f48481076626ec09f8d7913a507be1a886a0827f06bc25a8f8d1aa104160b58104826305d426a410586461574082812f83f207f444141059cde3dfc29a880e81bf0ab428640b599fa0d5c67d4085816a0a7469b8491024e14140824015802a021400180d78b0e1f9201fc03f02610056042850d000600542c3806b92be26dc092806a802b34dc04281230006143400a858700d7378c4cf89df12be26dc2a0852d11760c5c0fc806b1aa60d6445e406b862e0efc20c89d51e663cfa00ac085000601ac28683e30b0e0a740448419133e277c1c9852d07f6) (q (ReplayFast.packedGroup 6 0x32aa04bc0a301e500d60a98113035900a605c85910b4216c40538164800f046c0158101020601340a1803f031a001c2aa8029037e00d405680b10bb6179426d81831aea0994223846900ed00d61228d9880531ae470740078236018406a812d028600ac080810301ee01341f6802906ea001c05780b304be110c0b68076800f09641f6834f006a369403080b903460544003403588e213040e581b90169001e0d080d5000e03cc06281d309ca025c6424007806a068406a8d6f01c6001c02e415180c2068406a80b91ee2063c0aa80e302a203142eb84e50c86025c643827b0711038e6b780e305a209ac60640e3871215643238c911826178c071405d8d3202ec2728cd68053068405c81891aaa00a40e680f3042633342ee85f6805335541a781a302ce017423884270be200a20b3c167006600c410982b316ae114c06241678342059c6b785dd073e168464e418d822606320b3c15101e603142ec81d309ca095c67f412182621634202816100560de40288121038207240a28d830282059c28d851d05b907161dd8d58824300ac0b081310b1a10147ac81411b0604ac06e81210212034c1bc805102ce147428d814501720fb405781c504be005c0c881c701f62ed4075848517e604cc5af40eb981a32340758c50838f0504011837900a2360c0b38555031e04ac06e851d0a3e146c2898109028a02e41bc83ed069e0eec1a480af038a0a040b78035032211340e3827b01760e240eb86431cf5071e072820b0346371c72486a30cae071c2588f8b09ce132c41641c791be07bc49341ad9962063608881151819059659f816517b9059e011843b020604aa0b2c133179905861f3802a827f1434460888302ae224a098c3e500550496433882110c2087472b40ff82360ce41bd40fb996230b40998ba8817709ec2d040b5836e110a04dc347056e0d2201dc1ed015100ae01d83eb0056026c45788ad1102161c10385431e9a22ac6c088a90d460dfc339817901f6202a04dc02b007600e41f5858702d63d34717851f0136233444588cb1032231c44d869d024622543d0409b816a0e14296809b096220dc4428813004e08bc0d781fd0ae9026e44b88150136221a05ac54d1112205c05d8898813737846db8e4880d70c5c1e08358805700ec1f5858702d63d34717851f005602d4712806b01361a6c09181251a9622544768847050e0a9a05ac9ad129623d44d888511b9a26a204dc5351c4a1a8434d8d4b00d607e47b48229044d01ae4a48027105e235431b894680570fac2c3816b1e9a38bc29d8039005601ac0fc80b501fe14c404d885d046a270a07fc9c710f624a418b83c1024a08bc0e3406b9bc6009c0358979107625f411688e280d714d471286a101fe0e1403540ff92aa232447040b58a6a389404d86a10d3618a46a580ff054e378448088fd00eb0e1441b402b820a0fac717851f1cce0a8c7a6816b0b0e00e40918e2f0a42147429d83ed09ba15a4367802b031e04c403a80b51c4a04fc49288771e1a27cc10e8cf0827f07e409f86950d1e195c3078f6910e2210c22984b2827f14c41c285070d26114c48f40b58a620e140fc86a10d3618a46a585070d263da44128453104d01d62b4854d000601d443d892913ea06bc0bc822f016a079a03ac1f90a6a389425886a31aa2195c0d681af0c4a21bc420807510d504c60138131070a14c4035897910763dec471406b8a62389441b86a100d6237a098c97d1276153417b84c70d1211341cc85c912d1035e1c280c18a62141a05dc29f1bc1026e18b81f9024a04c2035c6290a0d00ee04d82ad09a600e40b580bb1ec21134082806b05d20b7c1e180c10a7a085c01d81251c4e2142060c9491362213c0fc82331c4101ae25e854700d6077c06088b71136035c40c40c1878a151c491852d02ca0634266880c80d70f142a3806b0a621a4c347868d1b2a34a42bc8487027e19e40b0406b878a151c03585351b6a255401d885a817705ac26980390176030417482df040a0f0c29e8217007604944288167107d085e417894b09a2369a060c4bd0a8e03040ef818d045622dc10b88188457248c44f82a11019077e44c81df024a22d2060c3c50a8e158c0608531027e058414a831709a20e6c0fc883a81830f142a3806b053614d42688db510b502ee0b5803905460f8469b80c10246111419781ad017608ac45788910c16081c69d422b9a6e048c102853d0a6208ac0fc803b10a220fc25b8d50845714c4134892e840b25244d889830542213a05dc12907c20a8c0608445065e06dc0be812302d6134c2a383c50176077c0c6820510320ddc266850302c908161c283c50a8e134c29681650cba35046d883f710260bcc131418d878a151c44d88090a5a13440b2857881770f142a383e105460304222832f035a048c0b584bd09a602ec298813f02ca15e42688205107505961c286af0d6618a42ca86931f220fda09fc531070a0f142a38e250cba1a841fb862905e63d2c34940bb80d6389434d8d291a9615e42688e151071026e156803902d602ec7b0844d020a026c4d988b1129a214c4cd825b1c49026e04d88d1119e39242a083850a5a37d204dc09b03f204fc2a083850a62156c34785930ae2272c1e0839c827f27244ff813f062e0f04092857107920d6204dc97f130215041c28531013504161f0829c8177) (ReplayFast.packedGroup 6 0xfc66c869914590166002826d04ea2c32029c41100a6104c6d887ed0fc61f5c3fc83f70a8e14cc32e40538d5a1acc2c9859507ee1f82025c03f000a00dc04e8139055601fa01fc10f007d012600282430a3a149429184110a2e0c4201fc1151461006e00d8004805b00b44f0819b155100c601887f7153100f6002827504ee2c6201dcb2f163a0fcc54e4035839e147424e84a50a4a104c20a837b1de20b9a018c119022e2a1a016c9e1158d00ae02380451491008e24e8495004500a603280630d5100960128a87021a2912012c10b022a293a011c369059a199a00ec3451525006e13682771621005e036807101e9003604f83bc8013086c0014007877a3d4c19f8f2c800300ac0008d3d002e00240b08025004600ac0038001001a138c13080c9017e06845db802d03ea04dc04585f301de04ac2e580d3075d005e015800900b6040c003800102c2003406981fb0382070c0148109032e025c6ac82190612017c056400d82360374739814d063a0de401d837b0686146c28e84d31e5a036c25c808e801305840038001005605040a181030236002402c80091ab207040b88218800300ac00080b5001a000469c802a801b001c000802b0b160ef400683e7050a0db42f5400d800e162c1de82ab001a13e4015800109c6005c03080b901aa00d401f801d00360f9c178401d834207d42fc863b060a031413d828280370fcc1f78282802f00040158d39000e003427984ef0002162c01583bd063a020c73485130a2a0b0c04381b71efa110a006c001005634e40584001800e00ac00b856b064a0f741d4800102360ce46b0834101fe0cfc03980710a3a1554006806908ed00360158379000e12f40a284d305ae13ea000c0170752012c000800d066a0cdc015800709e613bc09383dd0ad637fc15484ad0d9e06dc17181ff015d0036003800109e613e4277804b002e0ea4094802b07ba0c942b58083095a06dc006801b08520622006c1b700560d24289865b08850006003804b002e0ea4015807900020cd419b84bd0252049c1ee856b001a37fc0a282a905ae09040db80f0801b049c026836f055200746c94001800e01e427880310096005c1d48129024e00ac1ee83250ad6020c0788f21036e08fc006833d003600041bc401b80a208f422540018056053c01a8243024e0f740ff818f010615ac09180070b16138c098804d026e0dc422580b70002094401e8053009207d434c85ef0b62006c051833300ba0d8413f827302662ef202ecbb1083a07c441d401b84e2006c0b28b81072e3972006c1b7031e048c003858b09c604c40158e81069200ec09b80b7037e00f40a78053014e00d422d81f50d3217cc2f785df0b620174051808d02ca03ec0548e5d001a2d447878b8a80bb01745c38067048d01e600384d31e09014e04c807900a5029e02380430836180c1f88be680a7328405381a280973bfc00b8031000e00ac1ee8d590aa500f609f81f70a1a157408382f5061a14bc1e58e068063005c01583dd0539005e003858b077a005c19f814d1ea5005e01580070b1600c419a83bd026202c427784f91ea611341c78391066a0ef425d82ab0246138c15c8017009604ec09b80cb0c4e04240e181c10b0210cc09a819108d60b040f18edd04b200f420180050042028406681f5016617cc029861e819b2b441f98ad88167008400281f50d3217cc13a8607041628dc571819d155d02865228a29150e2a2c746821e807b143409f855d05f60bd429e81d50249005e155834f1bb603b40e180a1038200a402d80170582160409c80d303220bb4084803d095a00141a28ae115262bcc5298acf01a22afa01ec109033e00f45658aa7145e2b24526820101f100f60fa86990be6181c2e5803d1d5209ba058c0070b16026e7b083bc8067138c6618699150a2a0c078403182c2026a000c033006200045a58b3503e62d1a04dc0070b160ef4155802b063a048c27181311bfe18c4058837b06f200ec29d85551cd20d2404d82430576094c12a8289017201dc7b08f5f03221134220815d058202cc06680e50416371c20e891311f6246c2bf88da819b00d4066861d07e60fd46388d031a3a347c068c20d02f5033601a81d71c26006c13d80eb01f502ce286813f0aba0bec16d810703ee14c47bf40b1826e001c2c58db3077902361f8827f04ee348203cc31f07e230840998b9c80bb09fc13c8cc6800f02cc01581e5000d00ee289851906f5001e059802b07ae00ec0c3800700560f5c01d80090162050c1838d58807704c42c680b100560f5c204803b0236023201dc02b07ae02c4204813101a2001c06482610342008c01280bf005a04dc02e402d976e00b4066807903b200ea068c35d060e163205ac11b0bd502c605880b382621632058c00700560f5c1c6840a815f0dac1b240ad95d62be411c848514b9025e629843f1966303c10f8cbe800f04c400384070b1902360a2805d85ae0de2014c1450286040c02d400782c204c42c681210056040c003805b038a050a003c121023600ac08081030262163420283ed02c20d3c05c8007026e04ac0688079006a0234057824512a205740b483bb02de116c056809700ba00a2056c45b0bda02b202ec0970c0635bc02e40af9c6e05640f0408d811a124c0e540298c0633446628277005102b6014804700862f8a053cca70ab2)))) (q (q (ReplayFast.packedGroup 6 0x436e818b0052161c36b4029809e00a40da86ba80531b6c27a86d30c6e1b02011ce3f052636640d4855509b23d0c18e8f83023a01dc196831d1f06047471f855509b23d0c1498d99035201dc187802f1c7a088429c80e0800716241f280150b0e000c00087c3000605ac000802b0b0e15347a683e5004600a442689a7056a22aa015c5870ffd00a62c380030a9a0e1401180290b0e000c2a6852d1e7d00a6000862901821e72011c0010b0e1ec4001c16b00420f947a680230006247448f84b10a5a35fc3508629000200a2001c00300021eca001c3e509ba3d347a8851f0056132c00183eb0a42114c01988f50e420e1401b86950ce6195c01a8f3d1e7212cc165817504b223a4274828d054a093c14c82f302fa13ac48181d3006100de3498531111500d622986730cae3ce425984e704b223a4179828c8067114c26584b10a5a0dfc6c08163106e011c0e981770d4207ac1c283871e3a18a438684831e7500ae01388d511c601d447040239e9a00ac011802708a63dbc0bc86730d2a173c1bf889a8047008c01540318782347a011c3eb005a3d3401180010ff1008e0fe822f004500b60fe822f035e132c34e84531ede05e409186010cea03dc2cb8f57028d00ae00087c510060a1c01240298f361ebc06b87d6804b00043cf4023896214b47c0402180020042003c0070815007e00087ca803b055c3cb401b8ca6165431f8e9f07f20fdc04a8362803319b43db401180221e5400c878680230f942c387911e9a004200cc78502ae1e4200bc52d1c69002e00587950b7e1f22005c00b0f4a08cc3c24013889a114c4b340118f261e3c3c4878d00221e12002c005037500360fe87b6800f0eec003400b846215ba003c58b0b12001c004c00102fd001e2c4800700020c0a003c58900020ed400387dd0fbe14b46c0869b1a5215b4743400780020fb4003834f07ae0c74006852d1b021a8434d8d2903ba00240098dd70015002600487d08017002c3fd400d900a1ecc3cf8535001a3c1a003c001000e00640c98017052e14b46c0869b0c961f6c0e881231b4a1e540f487b680331f4449187ca802f1eec49187c8800f201400383c70fb1004e2968d810d4218a43518657096220dc1bf824d1e563cec023819505f2003a003c7cf000e2012008c52d1b021a843148561098e114c097837e801f046405d400d8f8a08c43d9400b9d0e1ebc7088f77004d00263e785c31d0d001e28083b71b0d00160038a9d0012002c291800701be1ff41a7802900a20b240268021009e01040038005006e296c5608b131666042c0cc823b086a09742c840098012002c0038005006e090c54e801f03f6047c0068b3304f2003c15580c3017a0a3c1aa80cf1d160d3c03b8a750322004452d8045021637a406c4011869e001c00280111db62c4a007c007001207ec08f800f051e004c003800f000a00240fd811f001a2ccc13c8a9d003e002c01b8ad701220abc5748115002e01b40d380e71582138c0238698802f104420b81728027033c00b8076801f001c00481fb000e2c7408f800d153a002c002800f00760d9c5898013056201f45094013800a08ec0038b1d166609e400f84110826056c12486230c660c02007c0071666127424a84fb0a8900360038a9d003e1044209847100de0a4c4f18ad709c616040c88ae9158204540068007000a09b413a8b13163a0b5c0088a25001e296a006c0071582011c56b8005006e1a62005c00908120024209841508023af41c6842c8013148c06f80078002001c20884130dba1b6c36686d3001214b4698853f08a20e0c6fa400986fa00a4028804d0822104c36486db0d9a1b4c22884fe800f003402d80090026002c02e80068017016c00680090a3a0ce4005849d092a015c0048035001b002428b820f00b60024006809b0027147424e80548017033c005400d801a020c1498092801b070c01680090826104423884e301fa016c002803701060a4c354806d0352006404483bd058e000421780d302060284084802b007e02cc13a8ad08017002402d82bf01120ef2004c009067200240068001093a125400984fb05a6006c0188495093a13ec2718005006e090c25284a70a2e046c00580211d4e00cc34c8ee51495004e004800d09c6000407e803d00623a8401680fd0102001401b811b13ee00ac34c8dab1505003600080050486104420984710fde2b74551863915de04540068ec105a60b22006c01f000a00dc7728a631b56010c09e8a268013020c1b3800d0592016c0008005006e104c004809d02720aac01080251d4e00746aa8b291bfa0d140098ae10d6228d200ecea7004a00841648005006e00b4125807f1545002602d8083001a0d9c16480010a3a127429285270a46125428b801d001213ec01181c305b20ca2004c58d0fde01240048a4315ba2a8c5778a7b03221b540888214803b016c000808306ce0e0c1df849d0a4a129c29384950396007427d802305e60afc07483bd00be0f7c02981da803b16343f78009156a1e72006c05b01060a4c3548411082611c40118025004206ac00c819106ce001407e8059001a027402582ab00390036293805b093a14942538495082e03a4006405f80b612742538495082e00360e5800d0156088a02dc407080a016a02ec517041d016e041811b01060ff40a084cf042100fe0028037003e) (ReplayFast.packedGroup 5 0xf6400380170f92003c3dc87c70f8a14b40028015071a0f4401b81810f79003e002800f005a1f22007c005002a3c8c00884d107b21f1429e87c70a5a1b14361829d0776368c3de82d50f82090c25a80230f861164172834b1e4a198c01f83c7034207ac0074023800a00d200bc02d000b00943e287c70aee008c3dc8d2b0d3634a400b83c3078a1ef401b828b004e366c002800a8047008c3e240178f8a14f42bc8db109a2009c0088029006e005c3e283850a7a1f1c29686c50d8634ac350865d0c521a4c1fc83f70abe09f406382e1034a36aa00bc0170047008c00e86ad0b261abc314802f0065008e2bb81050f7a008c27040338f823754226807a805f34c43e3402382d6002a010c4c9075a1ef41e880410029007e4ae8804803700ec402401791a624f4001893f0a92006c49a8533002e008c4998021126200bc013828b003e01240af402f927a000c017893e8047000c49f893d0046009c017c01b126a0f3c49d4023802e138c00d802f1c7e366401982911c05005e001893f127a24ec00d89350a921ca43968023003e00bc4998385078a1ee425a85331c1605240a580170cba117c2308e1307ed00be1f680390f71008e49d8939003624d4001893f127a0f9c0178931008e14cc2a48327079e0c54011402f851600ba010c3c305f9006e49d84c1111e14e400d86af000624fc6d0816b0041012649e853305d5011e2c58932808b14e400d400d900e0034402401b8c5217ec2e78e75003500ae258802a8087000c2c6402f879e009a002c02f0aca0012020c3c5070a1aaa019c3d50066001a01fcc6b1bf500f6000801c8077173c3db402580061f2200ec79900061e8c00e8024806b162c00a403182d60042016c5890029006e298820280333e544024015802a0e9c1f4801b00221efc00c87e51d6214343f1802d0f59006e1d38cbd00290066286858705dd0036296800d0d26113401d801b003234da00dc52d001a1a4c226803b0a820e142af87df0b8a35fc35086a500d618f401a801a801b14b43478d950b2600343ef8e170cf100363e4868f0b2634ac3e8868d006214b42b08541069e0ffc3f9840d001a168a018c52d070a150418b87df006200f42af4031862e1f7c1c285410062029401ec68f0b2634ac08287d080631134018803b896e12d43e88dd50fe500c618b87df1a6e0c6418d850f0f92048c29686e30dbe1e8c10e8031074a381c11b81b10366021200cc1230a5a35fc34d87c91a9605ac00c80108063048c01887c8806f0d7c00187da806b08241b14023804e008c320403387aa008e1338022806306bc1d2402980520612017c029037900ae7198ed88053)) (q (ReplayFast.packedGroup 2 0x3c2c58015000e000c006400f800e000c4008805100e007477b86a1001e00642608011808a1eda007c003000e201c00e8ef70d4218a400d4007800a05ac00882330a8e13446c486ad00060c0c112801c800b001400a87c70f8a003c3dc80170f92001c179830b0f8613240158013004200da003c005002a) (q (ReplayFast.packedGroup 1 0x1a046c286a70d6a00240038303000a073400586811b0a1ad43538611003e34c47b580110fe5002677b88071cd61ed2003c4bd001216240214003806e) (ReplayFast.packedGroup 0 0x401e800307ca00c400281cd0016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18712 : (runProg 6 (evenMask 217) (s18712,get4 s18712 0) p18712).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1138 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3943 := (m.poolC true [44] [1, 2] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [18] [48, 60] 1 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h46 h64 h78 h79 h86 h91 h94 h95 h96 h103 h106 h124 h128
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u22 := (R u86 Z1076 86)
  have u30 := (R u94 Z1500 94)
  have u93 := (R u96 (R u94 (R u86 Z1528 86) 94) 96)
  have u90 := (R u96 (R u94 (R u86 Z1537 86) 94) 96)
  have u126 := (R u96 (R u94 (R u86 Z1541 86) 94) 96)
  have u32 := (R u96 Z1606 96)
  have u92 := (R u128 (R u96 (R u94 Z1645 94) 96) 128)
  have u88 := (R u128 (R u96 (R u94 Z1647 94) 96) 128)
  have u80 := (R u128 (R u96 (R u94 Z1648 94) 96) 128)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s18712 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4900 u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1302,Z5903,Z1302,Z1302⟩,⟨(R u128 Z2486 128),(R Z7064 u46 46),(R u128 Z2486 128),(R u128 Z2486 128)⟩,Z3579⟩,⟨⟨(R u1 Z186 1),(R (R Z5318 u90 90) u91 91),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u68 Z1848 68),(R Z6298 u80 80),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2724 53),(R (R Z7303 u46 46) u80 80),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3829⟩,⟨⟨(R u79 Z526 79),(R (R Z5485 u91 91) u124 124),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R Z2053 u39 39),Z6608,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u57 Z2917 57),(R Z7619 u46 46),(R u57 Z2917 57),(R u57 Z2917 57)⟩,(R Z4290 u90 90)⟩,⟨⟨Z944,(R (R Z5586 u93 93) u126 126),Z944,Z944⟩,⟨Z2241,(R Z6788 u80 80),Z2241,Z2241⟩,Z3237,(R (R Z4722 u124 124) u126 126)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z5215 u91 91),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1418,Z6078,Z1418,Z1418⟩,⟨Z2598,(R Z7113 u88 88),Z2598,Z2598⟩,Z3632⟩,⟨⟨(R u86 Z270 86),(R Z5356 u90 90),(R u86 Z270 86),(R u86 Z270 86)⟩,⟨(R u117 (R u103 Z1909 103) 117),(R Z6340 u80 80),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u117 Z2744 117),(R (R (R Z7423 u80 80) u88 88) u92 92),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3876⟩,⟨⟨(R (R Z595 u80 80) u92 92),(R Z5502 u91 91),(R (R Z595 u80 80) u92 92),(R (R Z595 u80 80) u92 92)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6662,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 Z2938 121),Z7815,(R u121 Z2938 121),(R u121 Z2938 121)⟩,(R (R Z4364 u91 91) u126 126)⟩,⟨⟨(R u4 Z987 4),(R Z5800 u126 126),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z2320 u46 46),(R Z6826 u88 88),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3355,(R (R (R Z4797 u78 78) u90 90) u126 126)⟩⟩,⟨⟨⟨Z88,(R Z5255 u124 124),Z88,Z88⟩,⟨Z1706,Z6160,Z1706,Z1706⟩,⟨Z2648,(R Z7159 u46 46),Z2648,Z2648⟩,Z3725⟩,⟨⟨(R u4 Z346 4),(R Z5402 u90 90),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1968,(R Z6434 u46 46),Z1968,Z1968⟩,⟨(R u117 (R u86 Z2786 86) 117),(R (R Z7459 u80 80) u95 95),(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩,(R (R Z3992 u78 78) u91 91)⟩,⟨⟨(R (R (R u79 Z754 79) u80 80) u95 95),(R Z5551 u93 93),(R (R (R u79 Z754 79) u80 80) u95 95),(R (R (R u79 Z754 79) u80 80) u95 95)⟩,⟨(R u106 Z2181 106),(R Z6727 u46 46),(R u106 Z2181 106),(R u106 Z2181 106)⟩,(R u57 Z3002 57),Z4493⟩,⟨⟨(R u94 (R u86 Z1110 86) 94),(R Z5832 u124 124),(R u94 (R u86 Z1110 86) 94),(R u94 (R u86 Z1110 86) 94)⟩,⟨Z2402,(R Z6870 u46 46),Z2402,Z2402⟩,Z3417,(R (R Z4820 u78 78) u93 93)⟩⟩,⟨⟨⟨(R u68 Z161 68),Z5293,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u103 Z1802 103),Z6224,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2681,(R Z7235 u88 88),Z2681,Z2681⟩,Z3762⟩,⟨⟨(R u65 Z427 65),(R (R (R Z5428 u91 91) u93 93) u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u103 Z2021 103),(R Z6506 u92 92),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u117 (R u103 Z2848 103) 117),(R (R Z7508 u46 46) u88 88),(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩,(R Z4046 u78 78)⟩,⟨⟨(R u65 Z851 65),(R (R Z5569 u93 93) u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2208,(R Z6760 u46 46),Z2208,Z2208⟩,(R u57 (R u53 Z3110 53) 57),Z4657⟩,⟨⟨(R (R Z1176 u88 88) u95 95),(R (R Z5850 u124 124) u126 126),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨(R u103 (R u79 Z2442 79) 103),(R Z6944 u80 80),(R u103 (R u79 Z2442 79) 103),(R u103 (R u79 Z2442 79) 103)⟩,Z3493,(R Z4883 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z5194 u90 90) u93 93),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1344,(R Z5982 u88 88),Z1344,Z1344⟩,⟨(R u128 Z2497 128),(R (R Z7073 u80 80) u95 95),(R u128 Z2497 128),(R u128 Z2497 128)⟩,Z3585⟩,⟨⟨(R u65 Z208 65),(R (R (R Z5324 u90 90) u91 91) u124 124),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u68 Z1857 68),(R (R Z6308 u80 80) u92 92),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2729 53),(R (R Z7402 u80 80) u95 95),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3841⟩,⟨⟨(R u4 Z548 4),(R Z5489 u91 91),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u103 Z2059 103),Z6620,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u57 Z2922 57),(R Z7661 u88 88),(R u57 Z2922 57),(R u57 Z2922 57)⟩,(R Z4310 u90 90)⟩,⟨⟨Z966,Z5689,Z966,Z966⟩,⟨(R Z2264 u42 42),(R Z6797 u95 95),(R Z2264 u42 42),(R Z2264 u42 42)⟩,(R u128 (R u96 Z3300 96) 128),(R Z4775 u78 78)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5219 u91 91) u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1471 u30 30),(R Z6110 u80 80),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2602,(R Z7120 u92 92),Z2602,Z2602⟩,Z3641⟩,⟨⟨(R Z304 u39 39),(R Z5385 u90 90),(R Z304 u39 39),(R Z304 u39 39)⟩,⟨(R u117 Z1917 117),(R Z6358 u92 92),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2749 117),(R (R (R Z7430 u46 46) u80 80) u88 88),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3880⟩,⟨⟨(R u79 Z640 79),(R (R (R Z5506 u91 91) u124 124) u126 126),(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R u121 Z2125 121),Z6678,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z2945 121),(R Z4373 u93 93)⟩,⟨⟨(R u68 Z1006 68),(R Z5809 u126 126),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2330,(R Z6834 u92 92),Z2330,Z2330⟩,Z3375,(R (R Z4804 u78 78) u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z5278,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z1734 u42 42),Z6182,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2661,(R (R Z7190 u80 80) u88 88),Z2661,Z2661⟩,Z3732⟩,⟨⟨(R u4 Z353 4),(R (R Z5412 u90 90) u124 124),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1973,(R (R Z6452 u88 88) u92 92),Z1973,Z1973⟩,⟨(R u53 Z2808 53),(R Z7466 u80 80),(R u53 Z2808 53),(R u53 Z2808 53)⟩,(R Z4016 u78 78)⟩,⟨⟨Z771,(R (R Z5556 u93 93) u124 124),Z771,Z771⟩,⟨(R u106 Z2186 106),(R Z6737 u92 92),(R u106 Z2186 106),(R u106 Z2186 106)⟩,(R u57 Z3012 57),(R Z4502 u124 124)⟩,⟨⟨(R u94 (R u86 Z1122 86) 94),(R Z5836 u124 124),(R u94 (R u86 Z1122 86) 94),(R u94 (R u86 Z1122 86) 94)⟩,⟨(R (R Z2423 u15 15) u39 39),Z6888,(R (R Z2423 u15 15) u39 39),(R (R Z2423 u15 15) u39 39)⟩,Z3424,(R (R Z4825 u78 78) u93 93)⟩⟩,⟨⟨⟨(R u68 Z167 68),Z5297,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1815,(R Z6250 u92 92),Z1815,Z1815⟩,⟨Z2695,Z7269,Z2695,Z2695⟩,Z3778⟩,⟨⟨Z436,(R (R Z5452 u91 91) u126 126),Z436,Z436⟩,⟨(R u103 Z2025 103),(R (R Z6518 u46 46) u92 92),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R Z2881 u64 64),(R Z7520 u92 92),(R Z2881 u64 64),(R Z2881 u64 64)⟩,(R Z4198 u93 93)⟩,⟨⟨(R Z885 u22 22),(R (R Z5574 u93 93) u124 124),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z2222,(R Z6768 u92 92),Z2222,Z2222⟩,(R u121 (R u117 Z3142 117) 121),Z4678⟩,⟨⟨Z1189,(R Z5855 u126 126),Z1189,Z1189⟩,⟨(R u79 Z2446 79),Z6968,(R u79 Z2446 79),(R u79 Z2446 79)⟩,Z3505,(R (R Z4887 u78 78) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5202 u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1358,Z6010,Z1358,Z1358⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7079 u80 80),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3593⟩,⟨⟨Z225,(R (R Z5331 u90 90) u93 93),Z225,Z225⟩,⟨(R u68 Z1863 68),(R Z6320 u80 80),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2736 53),(R Z7409 u80 80),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3860⟩,⟨⟨(R u4 Z560 4),(R Z5493 u91 91),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z2070,Z6634,Z2070,Z2070⟩,⟨(R u57 Z2929 57),(R Z7679 u88 88),(R u57 Z2929 57),(R u57 Z2929 57)⟩,(R Z4338 u91 91)⟩,⟨⟨Z970,(R Z5695 u124 124),Z970,Z970⟩,⟨(R u106 Z2272 106),(R Z6809 u95 95),(R u106 Z2272 106),(R u106 Z2272 106)⟩,Z3321,(R (R Z4781 u78 78) u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z5227 u93 93),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1566,(R Z6126 u92 92),Z1566,Z1566⟩,⟨Z2611,(R Z7137 u95 95),Z2611,Z2611⟩,Z3675⟩,⟨⟨(R u79 Z321 79),(R Z5389 u90 90),(R u79 Z321 79),(R u79 Z321 79)⟩,⟨Z1937,Z6380,Z1937,Z1937⟩,⟨(R u53 Z2755 53),(R (R Z7439 u80 80) u92 92),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3884⟩,⟨⟨Z657,(R Z5524 u93 93),Z657,Z657⟩,⟨(R u106 Z2164 106),(R Z6692 u46 46),(R u106 Z2164 106),(R u106 Z2164 106)⟩,(R u57 Z2950 57),(R Z4398 u93 93)⟩,⟨⟨(R u53 Z1041 53),(R (R Z5814 u124 124) u126 126),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2346,(R Z6848 u95 95),Z2346,Z2346⟩,Z3382,(R (R Z4809 u78 78) u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z5283 u126 126),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u106 Z1746 106),Z6202,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2668,(R Z7197 u80 80),Z2668,Z2668⟩,Z3738⟩,⟨⟨(R (R Z384 u80 80) u88 88),(R (R Z5417 u90 90) u126 126),(R (R Z384 u80 80) u88 88),(R (R Z384 u80 80) u88 88)⟩,⟨(R u103 Z2004 103),(R Z6470 u88 88),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u53 Z2821 53),(R Z7474 u80 80),(R u53 Z2821 53),(R u53 Z2821 53)⟩,(R Z4031 u78 78)⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R Z5561 u93 93),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z2191,Z6743,Z2191,Z2191⟩,(R u121 Z3036 121),Z4607⟩,⟨⟨Z1131,(R Z5840 u124 124),Z1131,Z1131⟩,⟨(R u103 Z2429 103),Z6904,(R u103 Z2429 103),(R u103 Z2429 103)⟩,Z3456,(R Z4848 u78 78)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z5305 u126 126),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u4 Z1827 4),Z6272,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R Z2713 u124 124),Z7284,(R Z2713 u124 124),(R Z2713 u124 124)⟩,Z3787⟩,⟨⟨(R Z464 u42 42),(R Z5477 u91 91),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u103 Z2029 103),(R Z6570 u95 95),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u128 Z2893 128),(R (R Z7579 u92 92) u95 95),(R u128 Z2893 128),(R u128 Z2893 128)⟩,Z4230⟩,⟨⟨(R u86 Z903 86),(R (R Z5578 u93 93) u124 124),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨Z2230,Z6776,Z2230,Z2230⟩,(R (R (R Z3181 u30 30) u46 46) u64 64),(R Z4686 u126 126)⟩,⟨⟨(R (R Z1206 u22 22) u32 32),(R Z5863 u124 124),(R (R Z1206 u22 22) u32 32),(R (R Z1206 u22 22) u32 32)⟩,⟨Z2461,Z7045,Z2461,Z2461⟩,Z3546,(R (R Z4891 u78 78) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5206 u90 90) u126 126),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1367,(R Z6042 u80 80),Z1367,Z1367⟩,⟨Z2560,Z7093,Z2560,Z2560⟩,Z3608⟩,⟨⟨Z250,(R (R (R Z5337 u90 90) u93 93) u124 124),Z250,Z250⟩,⟨(R u117 (R u103 Z1900 103) 117),(R Z6330 u80 80),(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u117 Z2740 117),(R Z7416 u80 80),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3868⟩,⟨⟨(R u4 Z566 4),(R (R Z5497 u91 91) u126 126),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u57 Z2097 57),Z6654,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2933 121),(R (R Z7719 u46 46) u92 92),(R u121 Z2933 121),(R u121 Z2933 121)⟩,(R Z4350 u91 91)⟩,⟨⟨(R u4 Z980 4),(R Z5793 u124 124),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2310,(R Z6822 u88 88),Z2310,Z2310⟩,Z3341,(R (R (R Z4785 u78 78) u90 90) u93 93)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z5232 u93 93) u124 124),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1659,Z6148,Z1659,Z1659⟩,⟨Z2635,(R Z7143 u95 95),Z2635,Z2635⟩,Z3694⟩,⟨⟨(R u4 Z339 4),(R Z5396 u90 90),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1959,(R Z6406 u92 92),Z1959,Z1959⟩,⟨(R u117 Z2780 117),(R (R Z7454 u80 80) u95 95),(R u117 Z2780 117),(R u117 Z2780 117)⟩,(R Z3982 u78 78)⟩,⟨⟨(R u79 Z744 79),(R Z5528 u93 93),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u106 Z2175 106),Z6718,(R u106 Z2175 106),(R u106 Z2175 106)⟩,(R u121 (R u106 Z2980 106) 121),(R Z4418 u93 93)⟩,⟨⟨(R u117 (R u86 Z1059 86) 117),(R Z5821 u126 126),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨(R u106 Z2379 106),(R Z6854 u95 95),(R u106 Z2379 106),(R u106 Z2379 106)⟩,Z3388,(R (R Z4814 u78 78) u93 93)⟩⟩,⟨⟨⟨(R u4 Z154 4),Z5288,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1765,Z6214,Z1765,Z1765⟩,⟨Z2677,Z7219,Z2677,Z2677⟩,Z3754⟩,⟨⟨(R u1 Z398 1),(R (R Z5424 u91 91) u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u103 Z2012 103),(R Z6482 u88 88),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u117 (R u103 Z2844 103) 117),(R (R Z7483 u46 46) u80 80),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩,(R (R Z4039 u78 78) u124 124)⟩,⟨⟨(R u65 Z840 65),(R Z5565 u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2198,(R Z6749 u80 80),Z2198,Z2198⟩,Z3072,Z4634⟩,⟨⟨Z1137,(R Z5845 u126 126),Z1137,Z1137⟩,⟨(R u103 (R u79 Z2436 79) 103),(R (R Z6937 u80 80) u95 95),(R u103 (R u79 Z2436 79) 103),(R u103 (R u79 Z2436 79) 103)⟩,Z3472,(R (R Z4873 u78 78) u124 124)⟩⟩,⟨⟨⟨Z175,Z5309,Z175,Z175⟩,⟨(R u4 Z1834 4),Z6284,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R Z2717 u124 124),(R (R Z7296 u80 80) u92 92),(R Z2717 u124 124),(R Z2717 u124 124)⟩,Z3806⟩,⟨⟨(R Z514 u15 15),(R Z5481 u91 91),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z2046,(R (R Z6588 u46 46) u95 95),Z2046,Z2046⟩,⟨(R u128 Z2902 128),(R Z7599 u95 95),(R u128 Z2902 128),(R u128 Z2902 128)⟩,(R Z4242 u124 124)⟩,⟨⟨Z935,(R (R Z5582 u93 93) u126 126),Z935,Z935⟩,⟨Z2237,(R (R Z6782 u80 80) u92 92),Z2237,Z2237⟩,(R Z3232 u64 64),(R Z4701 u126 126)⟩,⟨⟨(R u57 Z1242 57),(R (R Z5869 u124 124) u126 126),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z7056 u88 88),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3551,(R (R Z4896 u78 78) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R (R Z4901 u78 78) u124 124) u126 126),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1310 u30 30),Z5923,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2491,Z7065,Z2491,Z2491⟩,Z3581⟩,⟨⟨(R u65 Z202 65),(R (R Z5320 u90 90) u91 91),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u68 Z1851 68),(R (R Z6302 u80 80) u88 88),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2725 53),(R Z7304 u80 80),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3830⟩,⟨⟨(R u79 Z532 79),(R (R Z5486 u91 91) u126 126),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R Z2054 u39 39),Z6610,(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨(R u57 Z2918 57),Z7624,(R u57 Z2918 57),(R u57 Z2918 57)⟩,(R Z4298 u90 90)⟩,⟨⟨Z950,(R Z5677 u124 124),Z950,Z950⟩,⟨Z2242,(R (R Z6789 u46 46) u80 80),Z2242,Z2242⟩,(R u128 Z3242 128),(R Z4730 u126 126)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5216 u91 91),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1419 u32 32),Z6082,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2599,(R (R Z7114 u46 46) u88 88),Z2599,Z2599⟩,Z3633⟩,⟨⟨(R Z276 u78 78),(R Z5362 u90 90),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u117 (R u103 Z1911 103) 117),(R Z6342 u80 80),(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u117 Z2745 117),(R (R (R Z7425 u80 80) u88 88) u95 95),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3877⟩,⟨⟨Z599,(R (R Z5503 u91 91) u124 124),Z599,Z599⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6664,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u121 Z2939 121),(R Z7819 u46 46),(R u121 Z2939 121),(R u121 Z2939 121)⟩,(R Z4365 u91 91)⟩,⟨⟨(R u4 Z989 4),Z5801,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2321,(R Z6827 u88 88),Z2321,Z2321⟩,Z3357,(R (R Z4798 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z5256 u126 126),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1712,Z6162,Z1712,Z1712⟩,⟨Z2649,Z7161,Z2649,Z2649⟩,Z3727⟩,⟨⟨(R u4 Z347 4),(R Z5403 u90 90),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1970,Z6438,Z1970,Z1970⟩,⟨(R u117 (R u86 Z2789 86) 117),(R Z7461 u80 80),(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩,(R (R Z3993 u78 78) u93 93)⟩,⟨⟨(R (R (R u79 Z755 79) u80 80) u95 95),(R Z5552 u93 93),(R (R (R u79 Z755 79) u80 80) u95 95),(R (R (R u79 Z755 79) u80 80) u95 95)⟩,⟨(R u106 Z2183 106),(R Z6733 u80 80),(R u106 Z2183 106),(R u106 Z2183 106)⟩,(R u57 Z3003 57),Z4494⟩,⟨⟨(R u94 (R u86 Z1119 86) 94),(R Z5833 u126 126),(R u94 (R u86 Z1119 86) 94),(R u94 (R u86 Z1119 86) 94)⟩,⟨Z2404,Z6872,Z2404,Z2404⟩,Z3418,(R (R Z4822 u78 78) u93 93)⟩⟩,⟨⟨⟨(R u68 Z162 68),Z5294,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u103 Z1803 103),Z6226,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2683,(R Z7242 u92 92),Z2683,Z2683⟩,Z3763⟩,⟨⟨(R u65 Z428 65),(R (R (R Z5429 u91 91) u93 93) u126 126),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u103 Z2022 103),(R Z6510 u92 92),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2859,(R Z7510 u88 88),Z2859,Z2859⟩,(R Z4047 u78 78)⟩,⟨⟨(R u65 Z854 65),(R (R Z5570 u93 93) u126 126),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z2212,Z6761,Z2212,Z2212⟩,(R u57 (R u53 Z3116 53) 57),Z4659⟩,⟨⟨(R (R Z1177 u88 88) u95 95),(R Z5851 u124 124),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨(R u79 Z2443 79),(R Z6959 u88 88),(R u79 Z2443 79),(R u79 Z2443 79)⟩,Z3495,(R Z4884 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5199 u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1346,(R Z5986 u92 92),Z1346,Z1346⟩,⟨(R Z2502 u80 80),(R Z7076 u80 80),(R Z2502 u80 80),(R Z2502 u80 80)⟩,Z3586⟩,⟨⟨(R u65 Z212 65),(R (R (R Z5325 u90 90) u91 91) u126 126),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u68 Z1859 68),(R (R Z6314 u80 80) u95 95),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2731 53),(R Z7405 u80 80),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3854⟩,⟨⟨(R u4 Z551 4),(R Z5490 u91 91),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u103 Z2064 103),Z6622,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u57 Z2926 57),(R Z7665 u88 88),(R u57 Z2926 57),(R u57 Z2926 57)⟩,(R (R Z4314 u91 91) u93 93)⟩,⟨⟨(R Z967 u91 91),(R Z5690 u124 124),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R Z2268 u42 42),Z6801,(R Z2268 u42 42),(R Z2268 u42 42)⟩,(R u128 (R u96 Z3310 96) 128),(R Z4777 u78 78)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5220 u91 91) u126 126),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1472 u30 30),(R Z6112 u80 80),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2607,(R Z7122 u92 92),Z2607,Z2607⟩,Z3642⟩,⟨⟨(R (R Z306 u15 15) u39 39),(R Z5386 u90 90),(R (R Z306 u15 15) u39 39),(R (R Z306 u15 15) u39 39)⟩,⟨Z1924,Z6370,Z1924,Z1924⟩,⟨(R u117 Z2751 117),(R (R Z7432 u80 80) u88 88),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3881⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R (R Z5507 u91 91) u124 124),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨(R u121 Z2126 121),Z6680,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z2946,(R Z4374 u93 93)⟩,⟨⟨(R u68 Z1012 68),(R Z5811 u124 124),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2342,(R (R Z6835 u46 46) u92 92),Z2342,Z2342⟩,Z3376,(R (R Z4805 u78 78) u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z5280,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1738 u42 42),(R Z6186 u88 88),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2665,(R (R Z7191 u80 80) u92 92),Z2665,Z2665⟩,Z3733⟩,⟨⟨(R u68 Z361 68),(R (R Z5413 u90 90) u126 126),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1974,(R (R Z6460 u88 88) u95 95),Z1974,Z1974⟩,⟨(R u53 Z2810 53),(R Z7468 u80 80),(R u53 Z2810 53),(R u53 Z2810 53)⟩,(R Z4027 u78 78)⟩,⟨⟨Z773,(R (R Z5557 u93 93) u126 126),Z773,Z773⟩,⟨(R u106 Z2187 106),(R Z6739 u95 95),(R u106 Z2187 106),(R u106 Z2187 106)⟩,(R u57 Z3013 57),(R Z4506 u126 126)⟩,⟨⟨(R (R u86 Z1125 86) u88 88),(R Z5837 u126 126),(R (R u86 Z1125 86) u88 88),(R (R u86 Z1125 86) u88 88)⟩,⟨(R (R Z2425 u15 15) u39 39),(R Z6892 u95 95),(R (R Z2425 u15 15) u39 39),(R (R Z2425 u15 15) u39 39)⟩,Z3425,(R Z4840 u78 78)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z5300 u124 124),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1818,Z6262,Z1818,Z1818⟩,⟨Z2699,Z7275,Z2699,Z2699⟩,Z3780⟩,⟨⟨Z446,(R Z5453 u91 91),Z446,Z446⟩,⟨(R u103 Z2026 103),(R (R Z6520 u46 46) u92 92),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R Z2884 u64 64),Z7555,(R Z2884 u64 64),(R Z2884 u64 64)⟩,Z4206⟩,⟨⟨(R Z887 u22 22),(R (R Z5575 u93 93) u126 126),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2223,(R Z6770 u95 95),Z2223,Z2223⟩,(R u121 (R u117 Z3148 117) 121),Z4679⟩,⟨⟨Z1192,Z5856,Z1192,Z1192⟩,⟨(R u103 (R u79 Z2447 79) 103),(R Z6976 u88 88),(R u103 (R u79 Z2447 79) 103),(R u103 (R u79 Z2447 79) 103)⟩,Z3540,(R Z4888 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5203 u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1363,(R Z6014 u46 46),Z1363,Z1363⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7080 u80 80),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3594⟩,⟨⟨Z228,(R (R Z5333 u90 90) u93 93),Z228,Z228⟩,⟨(R u68 Z1864 68),(R Z6322 u80 80),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2737 117),(R (R Z7411 u80 80) u88 88),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3861⟩,⟨⟨(R u4 Z561 4),(R Z5494 u91 91),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z2082,(R Z6638 u46 46),Z2082,Z2082⟩,⟨(R u121 Z2930 121),(R Z7685 u88 88),(R u121 Z2930 121),(R u121 Z2930 121)⟩,(R Z4342 u91 91)⟩,⟨⟨(R u4 Z973 4),(R Z5699 u124 124),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u106 Z2281 106),Z6810,(R u106 Z2281 106),(R u106 Z2281 106)⟩,Z3331,(R (R Z4782 u78 78) u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z5228 u93 93),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1568,Z6138,Z1568,Z1568⟩,⟨Z2613,(R Z7139 u95 95),Z2613,Z2613⟩,Z3690⟩,⟨⟨(R u103 (R u79 Z322 79) 103),(R Z5390 u90 90),(R u103 (R u79 Z322 79) 103),(R u103 (R u79 Z322 79) 103)⟩,⟨(R Z1949 u46 46),(R Z6386 u46 46),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2756 53),(R (R (R Z7440 u46 46) u80 80) u92 92),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3885⟩,⟨⟨Z663,(R Z5525 u93 93),Z663,Z663⟩,⟨(R u106 Z2167 106),(R Z6694 u46 46),(R u106 Z2167 106),(R u106 Z2167 106)⟩,(R u57 Z2951 57),(R Z4402 u93 93)⟩,⟨⟨(R u53 Z1043 53),(R Z5816 u126 126),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2347,(R Z6850 u95 95),Z2347,Z2347⟩,Z3384,(R (R (R Z4810 u78 78) u91 91) u124 124)⟩⟩,⟨⟨⟨(R u4 Z147 4),Z5284,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u106 Z1749 106),Z6206,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2671,(R (R Z7198 u46 46) u80 80),Z2671,Z2671⟩,Z3739⟩,⟨⟨Z387,(R (R Z5419 u91 91) u93 93),Z387,Z387⟩,⟨(R u103 Z2008 103),(R Z6472 u88 88),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u117 (R u103 Z2835 103) 117),(R (R Z7475 u46 46) u80 80),(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩,(R Z4032 u78 78)⟩,⟨⟨(R Z784 u32 32),(R Z5562 u93 93),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z2193,(R Z6744 u46 46),Z2193,Z2193⟩,(R u121 Z3037 121),(R Z4610 u124 124)⟩,⟨⟨Z1134,Z5842,Z1134,Z1134⟩,⟨(R u79 Z2431 79),Z6914,(R u79 Z2431 79),(R u79 Z2431 79)⟩,Z3469,(R Z4868 u78 78)⟩⟩,⟨⟨⟨(R u68 Z172 68),Z5306,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u4 Z1828 4),Z6274,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R Z2714 u124 124),(R Z7287 u46 46),(R Z2714 u124 124),(R Z2714 u124 124)⟩,Z3789⟩,⟨⟨(R Z466 u42 42),(R (R Z5478 u91 91) u124 124),(R Z466 u42 42),(R Z466 u42 42)⟩,⟨Z2030,(R Z6574 u95 95),Z2030,Z2030⟩,⟨(R u128 Z2896 128),(R Z7582 u92 92),(R u128 Z2896 128),(R u128 Z2896 128)⟩,Z4233⟩,⟨⟨(R Z914 u90 90),(R (R Z5579 u93 93) u126 126),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z2233,(R Z6779 u80 80),Z2233,Z2233⟩,(R (R (R Z3182 u30 30) u46 46) u64 64),Z4693⟩,⟨⟨(R Z1207 u32 32),(R Z5864 u126 126),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2463,Z7048,Z2463,Z2463⟩,Z3547,(R Z4893 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5207 u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1396,Z6050,Z1396,Z1396⟩,⟨Z2576,(R Z7098 u95 95),Z2576,Z2576⟩,Z3610⟩,⟨⟨(R Z251 u22 22),(R (R (R Z5338 u90 90) u93 93) u126 126),(R Z251 u22 22),(R Z251 u22 22)⟩,⟨(R u117 Z1903 117),(R Z6332 u80 80),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2741 117),(R Z7417 u80 80),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3873⟩,⟨⟨(R u68 Z574 68),(R Z5498 u91 91),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u57 Z2099 57),Z6656,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2935 121),(R Z7721 u92 92),(R u121 Z2935 121),(R u121 Z2935 121)⟩,(R Z4354 u91 91)⟩,⟨⟨(R u4 Z982 4),Z5795,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z2316 u46 46),(R Z6823 u88 88),(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3351,(R (R Z4794 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z5233 u93 93) u126 126),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u1 Z1663 1),Z6150,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2637,Z7150,Z2637,Z2637⟩,Z3696⟩,⟨⟨(R u4 Z340 4),(R Z5399 u90 90),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1961,(R Z6414 u95 95),Z1961,Z1961⟩,⟨(R u117 Z2782 117),(R (R Z7455 u80 80) u95 95),(R u117 Z2782 117),(R u117 Z2782 117)⟩,(R Z3984 u78 78)⟩,⟨⟨(R u79 Z746 79),(R (R Z5529 u93 93) u124 124),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u106 Z2177 106),(R Z6719 u88 88),(R u106 Z2177 106),(R u106 Z2177 106)⟩,Z2999,Z4478⟩,⟨⟨(R u117 Z1062 117),Z5822,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u106 Z2385 106),Z6861,(R u106 Z2385 106),(R u106 Z2385 106)⟩,Z3412,(R (R Z4817 u78 78) u93 93)⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z5289 u124 124),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R Z1787 u39 39),(R Z6218 u46 46),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2678,Z7220,Z2678,Z2678⟩,Z3756⟩,⟨⟨(R u65 Z415 65),(R (R Z5425 u91 91) u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u103 Z2014 103),(R Z6484 u88 88),(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R u117 Z2845 117),(R (R Z7484 u46 46) u80 80),(R u117 Z2845 117),(R u117 Z2845 117)⟩,(R (R Z4040 u78 78) u124 124)⟩,⟨⟨(R u65 Z843 65),(R Z5566 u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2200,Z6751,Z2200,Z2200⟩,(R Z3073 u64 64),(R Z4638 u124 124)⟩,⟨⟨Z1138,Z5846,Z1138,Z1138⟩,⟨(R u103 Z2438 103),(R Z6940 u80 80),(R u103 Z2438 103),(R u103 Z2438 103)⟩,Z3488,(R Z4875 u78 78)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z5310 u124 124) u126 126),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u4 Z1836 4),Z6286,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R Z2718 u124 124),(R (R Z7298 u80 80) u95 95),(R Z2718 u124 124),(R Z2718 u124 124)⟩,Z3809⟩,⟨⟨(R Z515 u15 15),(R Z5482 u91 91),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z2047,(R Z6594 u95 95),Z2047,Z2047⟩,⟨(R Z2908 u88 88),(R Z7600 u95 95),(R Z2908 u88 88),(R Z2908 u88 88)⟩,(R Z4246 u126 126)⟩,⟨⟨Z938,(R Z5583 u93 93),Z938,Z938⟩,⟨Z2238,(R (R Z6784 u80 80) u95 95),Z2238,Z2238⟩,(R Z3233 u64 64),Z4705⟩,⟨⟨(R u57 Z1245 57),(R Z5870 u124 124),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z7057 u92 92),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3566,(R Z4897 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4902 u78 78) u124 124),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1311 u30 30),(R Z5970 u80 80),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R u128 Z2492 128),(R (R Z7070 u80 80) u88 88),(R u128 Z2492 128),(R u128 Z2492 128)⟩,Z3582⟩,⟨⟨(R u65 Z206 65),(R (R Z5322 u90 90) u91 91),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u68 Z1853 68),(R (R Z6304 u80 80) u88 88),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2726 53),Z7330,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3833⟩,⟨⟨(R Z543 u91 91),(R Z5487 u91 91),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z2056,(R Z6614 u46 46),Z2056,Z2056⟩,⟨(R u57 Z2920 57),(R (R (R Z7639 u46 46) u88 88) u92 92),(R u57 Z2920 57),(R u57 Z2920 57)⟩,(R (R Z4302 u90 90) u124 124)⟩,⟨⟨Z956,Z5679,Z956,Z956⟩,⟨Z2248,(R Z6790 u80 80),Z2248,Z2248⟩,(R Z3263 u95 95),(R (R Z4769 u78 78) u91 91)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5217 u91 91),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1469 u30 30),(R Z6086 u46 46),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2600,(R Z7115 u88 88),Z2600,Z2600⟩,Z3635⟩,⟨⟨Z281,(R Z5382 u90 90),Z281,Z281⟩,⟨(R u117 (R u103 Z1913 103) 117),(R Z6354 u88 88),(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u117 Z2747 117),(R (R Z7428 u80 80) u88 88),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3878⟩,⟨⟨Z609,(R (R Z5504 u91 91) u126 126),Z609,Z609⟩,⟨(R u121 Z2121 121),Z6666,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2942 121),(R Z7838 u46 46),(R u121 Z2942 121),(R u121 Z2942 121)⟩,(R Z4366 u91 91)⟩,⟨⟨(R u4 Z990 4),Z5806,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2323,(R (R Z6830 u92 92) u95 95),Z2323,Z2323⟩,Z3359,(R (R (R Z4799 u78 78) u91 91) u93 93)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z5257,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1715,(R Z6174 u80 80),Z1715,Z1715⟩,⟨Z2659,(R Z7167 u46 46),Z2659,Z2659⟩,Z3729⟩,⟨⟨(R u4 Z351 4),(R Z5404 u90 90),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1971,Z6442,Z1971,Z1971⟩,⟨Z2806,(R Z7462 u80 80),Z2806,Z2806⟩,(R (R Z3995 u78 78) u93 93)⟩,⟨⟨(R (R (R u79 Z756 79) u80 80) u95 95),(R Z5554 u93 93),(R (R (R u79 Z756 79) u80 80) u95 95),(R (R (R u79 Z756 79) u80 80) u95 95)⟩,⟨(R u106 Z2184 106),Z6734,(R u106 Z2184 106),(R u106 Z2184 106)⟩,(R u57 Z3010 57),Z4498⟩,⟨⟨(R u94 (R u86 Z1120 86) 94),Z5834,(R u94 (R u86 Z1120 86) 94),(R u94 (R u86 Z1120 86) 94)⟩,⟨Z2407,(R Z6878 u46 46),Z2407,Z2407⟩,Z3420,(R (R (R Z4823 u78 78) u93 93) u124 124)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z5295 u124 124),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1805,Z6242,Z1805,Z1805⟩,⟨Z2684,(R Z7259 u95 95),Z2684,Z2684⟩,Z3775⟩,⟨⟨(R u65 Z430 65),(R (R Z5430 u91 91) u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u103 Z2023 103),(R Z6512 u92 92),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2878,(R Z7516 u92 92),Z2878,Z2878⟩,(R Z4048 u78 78)⟩,⟨⟨Z859,(R Z5571 u93 93),Z859,Z859⟩,⟨Z2217,Z6762,Z2217,Z2217⟩,(R u57 (R u53 Z3122 53) 57),(R Z4665 u126 126)⟩,⟨⟨(R (R Z1179 u88 88) u95 95),(R Z5852 u126 126),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨(R u103 Z2444 103),Z6964,(R u103 Z2444 103),(R u103 Z2444 103)⟩,Z3500,(R Z4885 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z5200 u90 90),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1347,Z5998,Z1347,Z1347⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7077 u80 80),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3589⟩,⟨⟨(R u65 Z218 65),(R (R Z5326 u90 90) u91 91),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u68 Z1860 68),(R (R Z6316 u80 80) u95 95),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2732 53),(R Z7406 u80 80),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3858⟩,⟨⟨(R u4 Z554 4),(R (R Z5491 u91 91) u124 124),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u103 Z2065 103),Z6630,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u57 Z2927 57),(R (R Z7674 u46 46) u88 88),(R u57 Z2927 57),(R u57 Z2927 57)⟩,(R Z4333 u91 91)⟩,⟨⟨(R Z968 u91 91),Z5692,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u106 Z2269 106),Z6803,(R u106 Z2269 106),(R u106 Z2269 106)⟩,(R u128 (R (R Z3311 u124 124) u126 126) 128),(R Z4779 u78 78)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5221 u91 91),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1473,(R Z6122 u88 88),Z1473,Z1473⟩,⟨Z2608,(R Z7123 u92 92),Z2608,Z2608⟩,Z3644⟩,⟨⟨(R u79 Z315 79),(R (R Z5387 u90 90) u124 124),(R u79 Z315 79),(R u79 Z315 79)⟩,⟨Z1925,Z6374,Z1925,Z1925⟩,⟨(R u117 Z2752 117),(R (R (R Z7435 u80 80) u92 92) u95 95),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3882⟩,⟨⟨Z653,(R (R Z5508 u91 91) u126 126),Z653,Z653⟩,⟨(R u121 Z2128 121),Z6682,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u57 Z2947 57),(R Z4375 u93 93)⟩,⟨⟨Z1023,(R Z5812 u126 126),Z1023,Z1023⟩,⟨Z2344,(R Z6836 u92 92),Z2344,Z2344⟩,Z3378,(R (R Z4806 u78 78) u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z5281,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u106 Z1743 106),(R Z6188 u88 88),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2666,(R (R Z7193 u80 80) u95 95),Z2666,Z2666⟩,Z3735⟩,⟨⟨(R u68 Z367 68),(R (R (R Z5415 u90 90) u124 124) u126 126),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1975,(R Z6462 u88 88),Z1975,Z1975⟩,⟨(R u53 Z2817 53),(R Z7469 u80 80),(R u53 Z2817 53),(R u53 Z2817 53)⟩,(R Z4028 u78 78)⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R Z5558 u93 93),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨(R u106 Z2188 106),Z6740,(R u106 Z2188 106),(R u106 Z2188 106)⟩,(R u57 Z3014 57),Z4590⟩,⟨⟨Z1129,Z5838,Z1129,Z1129⟩,⟨(R (R Z2426 u15 15) u39 39),Z6896,(R (R Z2426 u15 15) u39 39),(R (R Z2426 u15 15) u39 39)⟩,Z3427,(R Z4842 u78 78)⟩⟩,⟨⟨⟨(R u68 Z169 68),Z5302,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u4 Z1822 4),Z6266,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2704,(R Z7279 u46 46),Z2704,Z2704⟩,Z3784⟩,⟨⟨Z461,(R Z5473 u91 91),Z461,Z461⟩,⟨(R u103 Z2027 103),(R Z6524 u92 92),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R Z2885 u64 64),(R (R Z7567 u88 88) u92 92),(R Z2885 u64 64),(R Z2885 u64 64)⟩,Z4218⟩,⟨⟨(R u86 Z891 86),(R Z5576 u93 93),(R u86 Z891 86),(R u86 Z891 86)⟩,⟨Z2224,Z6773,Z2224,Z2224⟩,(R (R Z3179 u46 46) u64 64),(R Z4681 u124 124)⟩,⟨⟨(R (R Z1203 u22 22) u32 32),(R (R Z5860 u124 124) u126 126),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨Z2454,(R Z7038 u80 80),Z2454,Z2454⟩,Z3543,(R Z4889 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5204 u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1364,(R Z6016 u46 46),Z1364,Z1364⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7087,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3595⟩,⟨⟨Z243,(R (R Z5335 u90 90) u93 93),Z243,Z243⟩,⟨Z1871,(R Z6326 u80 80),Z1871,Z1871⟩,⟨(R u117 Z2738 117),(R (R Z7412 u80 80) u92 92),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3862⟩,⟨⟨(R u4 Z563 4),(R Z5495 u91 91),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z2083,Z6644,Z2083,Z2083⟩,⟨(R u121 Z2931 121),(R (R Z7699 u92 92) u95 95),(R u121 Z2931 121),(R u121 Z2931 121)⟩,(R Z4346 u91 91)⟩,⟨⟨(R u4 Z976 4),(R Z5706 u124 124),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z2293 u124 124),Z6811,(R Z2293 u124 124),(R Z2293 u124 124)⟩,Z3337,(R Z4783 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z5229 u93 93),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1571,Z6142,Z1571,Z1571⟩,⟨Z2623,(R Z7140 u95 95),Z2623,Z2623⟩,Z3691⟩,⟨⟨(R u103 (R u79 Z327 79) 103),(R (R Z5394 u90 90) u124 124),(R u103 (R u79 Z327 79) 103),(R u103 (R u79 Z327 79) 103)⟩,⟨Z1952,Z6394,Z1952,Z1952⟩,⟨(R u53 Z2758 53),(R (R Z7442 u80 80) u92 92),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3886⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5526 u93 93),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u106 Z2173 106),Z6713,(R u106 Z2173 106),(R u106 Z2173 106)⟩,(R u57 Z2953 57),(R Z4404 u93 93)⟩,⟨⟨(R u117 (R u86 Z1053 86) 117),Z5817,(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨(R u106 Z2375 106),(R Z6851 u95 95),(R u106 Z2375 106),(R u106 Z2375 106)⟩,Z3385,(R (R (R Z4811 u78 78) u91 91) u126 126)⟩⟩,⟨⟨⟨(R u4 Z151 4),Z5285,(R u4 Z151 4),(R u4 Z151 4)⟩,⟨(R u106 Z1755 106),Z6210,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2672,(R Z7200 u80 80),Z2672,Z2672⟩,Z3741⟩,⟨⟨(R u1 Z389 1),(R (R Z5422 u91 91) u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u103 Z2009 103),(R Z6474 u88 88),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u117 Z2836 117),(R Z7477 u80 80),(R u117 Z2836 117),(R u117 Z2836 117)⟩,(R Z4035 u78 78)⟩,⟨⟨Z811,(R (R Z5563 u93 93) u124 124),Z811,Z811⟩,⟨Z2194,Z6745,Z2194,Z2194⟩,(R u121 Z3039 121),Z4626⟩,⟨⟨Z1135,Z5843,Z1135,Z1135⟩,⟨(R u103 Z2432 103),(R Z6933 u80 80),(R u103 Z2432 103),(R u103 Z2432 103)⟩,Z3470,(R Z4869 u78 78)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z5307 u124 124),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u4 Z1831 4),(R Z6278 u46 46),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2715,Z7290,Z2715,Z2715⟩,Z3792⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R Z5479 u91 91) u126 126),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z2042,(R Z6578 u95 95),Z2042,Z2042⟩,⟨Z2897,(R (R Z7584 u46 46) u92 92),Z2897,Z2897⟩,Z4238⟩,⟨⟨Z917,(R Z5580 u93 93),Z917,Z917⟩,⟨Z2235,(R Z6780 u80 80),Z2235,Z2235⟩,(R (R Z3183 u30 30) u46 46),(R Z4697 u124 124)⟩,⟨⟨(R (R Z1208 u22 22) u32 32),(R (R Z5866 u124 124) u126 126),(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨Z2472,(R Z7049 u46 46),Z2472,Z2472⟩,Z3548,(R Z4894 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5213 u91 91),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1398,(R Z6054 u88 88),Z1398,Z1398⟩,⟨Z2581,Z7099,Z2581,Z2581⟩,Z3613⟩,⟨⟨(R Z254 u22 22),(R (R Z5339 u90 90) u93 93),(R Z254 u22 22),(R Z254 u22 22)⟩,⟨(R u117 Z1905 117),(R (R Z6334 u46 46) u80 80),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2742 117),(R Z7418 u80 80),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3874⟩,⟨⟨(R u68 Z581 68),(R (R Z5500 u91 91) u124 124),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z6658 u46 46),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 Z2936 121),(R Z7724 u92 92),(R u121 Z2936 121),(R u121 Z2936 121)⟩,(R Z4355 u91 91)⟩,⟨⟨(R u4 Z984 4),Z5796,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z2318 u46 46),(R Z6824 u88 88),(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3352,(R (R Z4795 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z5234 u93 93),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u65 Z1689 65),(R Z6154 u46 46),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2639,Z7153,Z2639,Z2639⟩,Z3719⟩,⟨⟨(R u4 Z341 4),(R (R Z5400 u90 90) u124 124),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1963,Z6418,Z1963,Z1963⟩,⟨(R u117 (R u86 Z2783 86) 117),(R (R Z7456 u80 80) u95 95),(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩,(R (R Z3987 u78 78) u90 90)⟩,⟨⟨(R u79 Z749 79),(R (R Z5530 u93 93) u126 126),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u106 Z2179 106),(R Z6722 u95 95),(R u106 Z2179 106),(R u106 Z2179 106)⟩,(R u57 Z3000 57),Z4482⟩,⟨⟨(R u117 Z1065 117),Z5827,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R (R Z2398 u78 78) u126 126),Z6864,(R (R Z2398 u78 78) u126 126),(R (R Z2398 u78 78) u126 126)⟩,Z3413,(R (R Z4818 u78 78) u93 93)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z5290 u126 126),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1789,(R Z6220 u46 46),Z1789,Z1789⟩,⟨Z2679,Z7221,Z2679,Z2679⟩,Z3758⟩,⟨⟨(R u65 Z418 65),(R (R Z5426 u91 91) u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u103 Z2016 103),(R Z6486 u88 88),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u117 (R u103 Z2846 103) 117),(R Z7486 u80 80),(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩,(R (R Z4044 u78 78) u126 126)⟩,⟨⟨(R u65 Z845 65),(R Z5567 u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2202,(R Z6752 u88 88),Z2202,Z2202⟩,(R Z3074 u64 64),Z4646⟩,⟨⟨Z1155,(R Z5847 u124 124),Z1155,Z1155⟩,⟨(R u79 Z2440 79),(R Z6941 u80 80),(R u79 Z2440 79),(R u79 Z2440 79)⟩,Z3489,(R (R Z4880 u78 78) u124 124)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z5311 u124 124),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u4 Z1837 4),(R Z6294 u80 80),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2721 53),(R Z7301 u80 80),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3823⟩,⟨⟨Z517,(R Z5483 u91 91),Z517,Z517⟩,⟨(R Z2051 u39 39),Z6602,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R u57 Z2914 57),(R Z7602 u95 95),(R u57 Z2914 57),(R u57 Z2914 57)⟩,Z4250⟩,⟨⟨Z940,(R (R (R Z5584 u93 93) u124 124) u126 126),Z940,Z940⟩,⟨Z2239,(R Z6786 u80 80),Z2239,Z2239⟩,(R Z3234 u64 64),Z4718⟩,⟨⟨(R u57 Z1248 57),(R Z5871 u126 126),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u128 Z2483 128),(R Z7059 u95 95),(R u128 Z2483 128),(R u128 Z2483 128)⟩,Z3574,(R (R Z4898 u78 78) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4903 u78 78) u126 126),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1343,Z5974,Z1343,Z1343⟩,⟨(R u128 Z2494 128),(R (R Z7071 u80 80) u92 92),(R u128 Z2494 128),(R u128 Z2494 128)⟩,Z3583⟩,⟨⟨(R u65 Z207 65),(R (R Z5323 u90 90) u91 91),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u68 Z1854 68),(R (R Z6306 u80 80) u92 92),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2728 53),Z7390,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3837⟩,⟨⟨Z546,(R Z5488 u91 91),Z546,Z546⟩,⟨(R u103 Z2058 103),Z6618,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u57 Z2921 57),(R (R Z7641 u88 88) u92 92),(R u57 Z2921 57),(R u57 Z2921 57)⟩,(R (R Z4306 u90 90) u126 126)⟩,⟨⟨(R Z964 u91 91),Z5687,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z2259,(R Z6791 u80 80),Z2259,Z2259⟩,(R u128 (R u96 Z3299 96) 128),(R (R Z4770 u78 78) u93 93)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5218 u91 91),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1470 u30 30),Z6094,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2601,(R Z7116 u88 88),Z2601,Z2601⟩,Z3637⟩,⟨⟨(R (R Z303 u15 15) u39 39),(R Z5383 u90 90),(R (R Z303 u15 15) u39 39),(R (R Z303 u15 15) u39 39)⟩,⟨(R u117 Z1914 117),(R Z6356 u88 88),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2748 117),(R (R Z7429 u80 80) u88 88),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3879⟩,⟨⟨(R u79 Z638 79),(R Z5505 u91 91),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u121 Z2123 121),(R Z6674 u46 46),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2943 121),(R Z7849 u46 46),(R u121 Z2943 121),(R u121 Z2943 121)⟩,(R Z4367 u91 91)⟩,⟨⟨(R u68 Z999 68),Z5807,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2325,(R Z6833 u92 92),Z2325,Z2325⟩,Z3373,(R (R Z4801 u78 78) u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z5277,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1724,(R Z6176 u80 80),Z1724,Z1724⟩,⟨Z2660,(R Z7189 u80 80),Z2660,Z2660⟩,Z3730⟩,⟨⟨(R u4 Z352 4),(R (R Z5410 u90 90) u126 126),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1972,(R (R Z6450 u88 88) u92 92),Z1972,Z1972⟩,⟨(R u53 Z2807 53),(R Z7463 u80 80),(R u53 Z2807 53),(R u53 Z2807 53)⟩,(R (R Z3996 u78 78) u93 93)⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R Z5555 u93 93),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R u106 Z2185 106),(R Z6736 u88 88),(R u106 Z2185 106),(R u106 Z2185 106)⟩,(R u57 Z3011 57),Z4499⟩,⟨⟨(R u86 Z1121 86),(R (R Z5835 u124 124) u126 126),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z2413,Z6881,Z2413,Z2413⟩,Z3422,(R (R (R Z4824 u78 78) u93 93) u126 126)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z5296 u126 126),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u103 Z1808 103),(R Z6246 u88 88),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2693,Z7265,Z2693,Z2693⟩,Z3776⟩,⟨⟨(R u65 Z431 65),(R Z5447 u91 91),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u103 Z2024 103),(R Z6514 u92 92),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R Z2880 u64 64),(R (R Z7518 u46 46) u92 92),(R Z2880 u64 64),(R Z2880 u64 64)⟩,(R Z4190 u90 90)⟩,⟨⟨Z864,(R Z5572 u93 93),Z864,Z864⟩,⟨Z2220,(R Z6767 u88 88),Z2220,Z2220⟩,(R u57 (R u53 Z3123 53) 57),Z4673⟩,⟨⟨(R (R Z1180 u88 88) u95 95),(R Z5854 u124 124),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨(R u103 (R u79 Z2445 79) 103),Z6966,(R u103 (R u79 Z2445 79) 103),(R u103 (R u79 Z2445 79) 103)⟩,Z3501,(R (R Z4886 u78 78) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5201 u90 90),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1349,Z6006,Z1349,Z1349⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z7078 u46 46) u80 80),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3591⟩,⟨⟨(R u65 Z219 65),(R (R Z5328 u90 90) u93 93),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u68 Z1862 68),(R Z6318 u80 80),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2735 53),(R (R Z7407 u46 46) u80 80),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3859⟩,⟨⟨(R u4 Z557 4),(R (R Z5492 u91 91) u126 126),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u103 Z2066 103),Z6632,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u57 Z2928 57),(R Z7676 u88 88),(R u57 Z2928 57),(R u57 Z2928 57)⟩,(R Z4334 u91 91)⟩,⟨⟨(R Z969 u91 91),Z5693,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u106 Z2270 106),Z6804,(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3319,(R Z4780 u78 78)⟩⟩,⟨⟨⟨Z35,(R Z5226 u93 93),Z35,Z35⟩,⟨Z1564,(R Z6124 u88 88),Z1564,Z1564⟩,⟨Z2610,(R (R Z7124 u46 46) u92 92),Z2610,Z2610⟩,Z3647⟩,⟨⟨(R u103 (R u79 Z316 79) 103),(R (R Z5388 u90 90) u126 126),(R u103 (R u79 Z316 79) 103),(R u103 (R u79 Z316 79) 103)⟩,⟨Z1928,Z6378,Z1928,Z1928⟩,⟨(R u53 Z2754 53),(R (R Z7438 u80 80) u92 92),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3883⟩,⟨⟨Z654,(R Z5523 u93 93),Z654,Z654⟩,⟨(R u106 Z2163 106),(R Z6690 u46 46),(R u106 Z2163 106),(R u106 Z2163 106)⟩,(R u57 Z2948 57),(R Z4386 u93 93)⟩,⟨⟨(R u53 Z1038 53),Z5813,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2345,(R Z6837 u92 92),Z2345,Z2345⟩,Z3380,(R (R Z4808 u78 78) u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z5282 u124 124),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1744,(R Z6190 u92 92),Z1744,Z1744⟩,⟨Z2667,(R Z7196 u80 80),Z2667,Z2667⟩,Z3737⟩,⟨⟨(R u68 Z373 68),(R (R Z5416 u90 90) u124 124),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1976,(R Z6466 u88 88),Z1976,Z1976⟩,⟨(R u53 Z2819 53),(R Z7472 u80 80),(R u53 Z2819 53),(R u53 Z2819 53)⟩,(R Z4029 u78 78)⟩,⟨⟨(R Z780 u15 15),(R Z5559 u93 93),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z2189,Z6742,Z2189,Z2189⟩,(R u57 Z3015 57),Z4598⟩,⟨⟨Z1130,Z5839,Z1130,Z1130⟩,⟨Z2428,(R Z6897 u46 46),Z2428,Z2428⟩,Z3428,(R (R Z4846 u78 78) u124 124)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z5304 u124 124),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u4 Z1825 4),Z6270,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2705,Z7280,Z2705,Z2705⟩,Z3786⟩,⟨⟨(R Z462 u42 42),(R Z5474 u91 91),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u103 Z2028 103),(R Z6526 u92 92),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u128 Z2890 128),(R Z7576 u88 88),(R u128 Z2890 128),(R u128 Z2890 128)⟩,Z4222⟩,⟨⟨(R u86 Z897 86),(R Z5577 u93 93),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨Z2225,(R Z6775 u46 46),Z2225,Z2225⟩,(R (R Z3180 u30 30) u64 64),(R Z4683 u124 124)⟩,⟨⟨(R (R Z1204 u22 22) u32 32),(R Z5862 u126 126),(R (R Z1204 u22 22) u32 32),(R (R Z1204 u22 22) u32 32)⟩,⟨Z2459,(R Z7042 u92 92),Z2459,Z2459⟩,Z3545,(R Z4890 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5205 u90 90) u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1365,Z6022,Z1365,Z1365⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7091 u46 46),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3596⟩,⟨⟨(R Z249 u22 22),(R (R Z5336 u90 90) u93 93),(R Z249 u22 22),(R Z249 u22 22)⟩,⟨(R u53 Z1879 53),(R Z6328 u80 80),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2739 117),(R (R Z7414 u80 80) u95 95),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3866⟩,⟨⟨(R u4 Z564 4),(R (R Z5496 u91 91) u124 124),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u57 Z2095 57),Z6646,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2932 121),(R Z7706 u92 92),(R u121 Z2932 121),(R u121 Z2932 121)⟩,(R Z4349 u91 91)⟩,⟨⟨(R u4 Z978 4),(R Z5707 u126 126),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2295,(R (R Z6820 u88 88) u95 95),Z2295,Z2295⟩,Z3339,(R (R (R Z4784 u78 78) u90 90) u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z5230 u93 93),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R (R Z1578 u15 15) u32 32),Z6146,(R (R Z1578 u15 15) u32 32),(R (R Z1578 u15 15) u32 32)⟩,⟨Z2634,(R (R Z7141 u46 46) u95 95),Z2634,Z2634⟩,Z3692⟩,⟨⟨(R u4 Z335 4),(R (R Z5395 u90 90) u126 126),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1955,(R Z6402 u88 88),Z1955,Z1955⟩,⟨(R u53 Z2761 53),(R (R Z7453 u80 80) u95 95),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3943⟩,⟨⟨(R u79 Z742 79),(R Z5527 u93 93),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u106 Z2174 106),(R Z6716 u80 80),(R u106 Z2174 106),(R u106 Z2174 106)⟩,(R u57 Z2955 57),(R (R Z4414 u93 93) u126 126)⟩,⟨⟨(R u117 (R u86 Z1056 86) 117),Z5819,(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨Z2376,(R (R Z6852 u46 46) u95 95),Z2376,Z2376⟩,Z3386,(R (R Z4812 u78 78) u91 91)⟩⟩,⟨⟨⟨(R u4 Z152 4),Z5287,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1761,Z6212,Z1761,Z1761⟩,⟨Z2673,Z7212,Z2673,Z2673⟩,Z3750⟩,⟨⟨(R u1 Z392 1),(R (R Z5423 u91 91) u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u103 Z2010 103),(R (R Z6478 u46 46) u88 88),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u117 Z2843 117),(R Z7481 u80 80),(R u117 Z2843 117),(R u117 Z2843 117)⟩,(R Z4036 u78 78)⟩,⟨⟨(R u1 Z814 1),(R (R Z5564 u93 93) u126 126),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2196,Z6746,Z2196,Z2196⟩,(R (R Z3050 u91 91) u124 124),Z4629⟩,⟨⟨Z1136,(R Z5844 u124 124),Z1136,Z1136⟩,⟨(R u79 Z2434 79),(R (R Z6934 u80 80) u88 88),(R u79 Z2434 79),(R u79 Z2434 79)⟩,Z3471,(R Z4871 u78 78)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z5308 u126 126),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u4 Z1833 4),(R Z6280 u46 46),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R Z2716 u124 124),(R (R Z7295 u80 80) u88 88),(R Z2716 u124 124),(R Z2716 u124 124)⟩,Z3801⟩,⟨⟨Z493,(R Z5480 u91 91),Z493,Z493⟩,⟨Z2044,(R Z6580 u95 95),Z2044,Z2044⟩,⟨(R u128 Z2899 128),(R Z7586 u92 92),(R u128 Z2899 128),(R u128 Z2899 128)⟩,Z4239⟩,⟨⟨Z924,(R (R Z5581 u93 93) u124 124),Z924,Z924⟩,⟨Z2236,(R (R Z6781 u80 80) u88 88),Z2236,Z2236⟩,Z3211,(R Z4699 u124 124)⟩,⟨⟨(R u57 Z1239 57),(R Z5868 u126 126),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2475 u46 46) u64 64),Z7051,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3550,(R (R Z4895 u78 78) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5214 u91 91),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1415 u32 32),Z6070,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2585,(R (R Z7109 u88 88) u95 95),Z2585,Z2585⟩,Z3620⟩,⟨⟨(R u86 Z264 86),(R Z5355 u90 90),(R u86 Z264 86),(R u86 Z264 86)⟩,⟨(R u117 Z1907 117),(R (R Z6336 u46 46) u80 80),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2743 117),(R Z7421 u80 80),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3875⟩,⟨⟨(R u68 Z587 68),(R (R Z5501 u91 91) u126 126),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z6660 u46 46),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u121 Z2937 121),(R Z7788 u95 95),(R u121 Z2937 121),(R u121 Z2937 121)⟩,(R (R Z4358 u91 91) u124 124)⟩,⟨⟨(R u4 Z986 4),Z5798,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z2319 u46 46),(R (R Z6825 u46 46) u88 88),(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3353,(R (R (R Z4796 u78 78) u90 90) u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z5249,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u65 Z1692 65),(R Z6156 u46 46),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2647,Z7156,Z2647,Z2647⟩,Z3722⟩,⟨⟨(R u4 Z345 4),(R (R Z5401 u90 90) u126 126),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1965,Z6422,Z1965,Z1965⟩,⟨(R u117 Z2785 117),(R (R (R Z7457 u46 46) u80 80) u95 95),(R u117 Z2785 117),(R u117 Z2785 117)⟩,(R (R Z3989 u78 78) u91 91)⟩,⟨⟨(R (R (R u79 Z752 79) u80 80) u95 95),(R Z5531 u93 93),(R (R (R u79 Z752 79) u80 80) u95 95),(R (R (R u79 Z752 79) u80 80) u95 95)⟩,⟨(R u106 Z2180 106),Z6726,(R u106 Z2180 106),(R u106 Z2180 106)⟩,(R u57 Z3001 57),Z4490⟩,⟨⟨(R u94 (R u86 Z1107 86) 94),(R Z5830 u126 126),(R u94 (R u86 Z1107 86) 94),(R u94 (R u86 Z1107 86) 94)⟩,⟨Z2401,Z6867,Z2401,Z2401⟩,Z3415,(R (R Z4819 u78 78) u93 93)⟩⟩,⟨⟨⟨(R u4 Z158 4),Z5291,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u103 Z1796 103),Z6222,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2680,Z7224,Z2680,Z2680⟩,Z3759⟩,⟨⟨(R u65 Z424 65),(R (R Z5427 u91 91) u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u103 Z2018 103),(R Z6502 u92 92),(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u117 Z2847 117),(R (R Z7501 u88 88) u92 92),(R u117 Z2847 117),(R u117 Z2847 117)⟩,(R Z4045 u78 78)⟩,⟨⟨(R u65 Z849 65),(R Z5568 u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2207,Z6759,Z2207,Z2207⟩,(R Z3075 u64 64),Z4653⟩,⟨⟨Z1167,(R Z5848 u126 126),Z1167,Z1167⟩,⟨(R u103 Z2441 103),(R (R Z6942 u46 46) u80 80),(R u103 Z2441 103),(R u103 Z2441 103)⟩,Z3491,(R Z4882 u78 78)⟩⟩,⟨⟨⟨(R u1 Z182 1),(R Z5312 u126 126),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨(R u4 Z1838 4),(R Z6296 u80 80),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2722 53),(R Z7302 u80 80),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3827⟩,⟨⟨(R Z518 u15 15),(R Z5484 u91 91),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R Z2052 u39 39),Z6606,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u57 Z2916 57),Z7616,(R u57 Z2916 57),(R u57 Z2916 57)⟩,(R Z4266 u90 90)⟩,⟨⟨Z941,(R (R Z5585 u93 93) u124 124),Z941,Z941⟩,⟨Z2240,(R Z6787 u80 80),Z2240,Z2240⟩,(R Z3235 u64 64),Z4719⟩,⟨⟨(R (R (R Z1282 u90 90) u91 91) u93 93),(R (R Z5872 u124 124) u126 126),(R (R (R Z1282 u90 90) u91 91) u93 93),(R (R (R Z1282 u90 90) u91 91) u93 93)⟩,⟨Z2485,Z7062,Z2485,Z2485⟩,Z3575,(R (R Z4899 u78 78) u126 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18712 ok18712)
